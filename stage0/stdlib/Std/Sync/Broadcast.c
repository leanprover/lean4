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
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___closed__0_value;
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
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
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___redArg___closed__0_value)}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__5___closed__0 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__5___closed__0_value;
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
default: 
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
default: 
{
uint64_t v___x_142_; 
v___x_142_ = 2ULL;
return v___x_142_;
}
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
default: 
{
lean_object* v___x_155_; 
v___x_155_ = ((lean_object*)(l_Std_instToStringBroadcastError___lam__0___closed__2));
return v___x_155_;
}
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
if (lean_obj_tag(v___x_170_) == 0)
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
default: 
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
if (lean_obj_tag(v_r_498_) == 0)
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
if (lean_obj_tag(v_t_535_) == 0)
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
if (lean_obj_tag(v_l_539_) == 0)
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
if (lean_obj_tag(v_l_568_) == 0)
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
if (lean_obj_tag(v_r_569_) == 0)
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
if (lean_obj_tag(v_l_631_) == 0)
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
if (lean_obj_tag(v_r_660_) == 0)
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
if (lean_obj_tag(v_r_540_) == 0)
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
if (lean_obj_tag(v_l_707_) == 0)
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
v___x_721_ = lean_nat_add(v___y_718_, v___y_720_);
lean_dec(v___y_720_);
lean_dec(v___y_718_);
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
lean_ctor_set(v___x_701_, 3, v___y_719_);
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
lean_ctor_set(v_reuseFailAlloc_726_, 3, v___y_719_);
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
if (lean_obj_tag(v_r_708_) == 0)
{
lean_object* v_size_735_; 
v_size_735_ = lean_ctor_get(v_r_708_, 0);
lean_inc(v_size_735_);
v___y_718_ = v___x_734_;
v___y_719_ = v___x_733_;
v___y_720_ = v_size_735_;
goto v___jp_717_;
}
else
{
lean_object* v___x_736_; 
v___x_736_ = lean_unsigned_to_nat(0u);
v___y_718_ = v___x_734_;
v___y_719_ = v___x_733_;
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
if (lean_obj_tag(v_l_771_) == 0)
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
if (lean_obj_tag(v_r_788_) == 0)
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
if (lean_obj_tag(v___x_857_) == 0)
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
if (lean_obj_tag(v_receivers_957_) == 0)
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
if (lean_obj_tag(v_receivers_1096_) == 0)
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
if (lean_obj_tag(v_receivers_1184_) == 0)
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
if (lean_obj_tag(v_receivers_1227_) == 0)
{
lean_object* v___x_1228_; 
lean_dec_ref_known(v_receivers_1227_, 5);
v___x_1228_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27___redArg(v_v_1220_, v___y_1222_);
if (lean_obj_tag(v___x_1228_) == 0)
{
lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v_producers_1231_; lean_object* v_waiters_1232_; lean_object* v_capacity_1233_; lean_object* v_size_1234_; lean_object* v_buffer_1235_; lean_object* v_write_1236_; lean_object* v_read_1237_; lean_object* v_receivers_1238_; lean_object* v_nextId_1239_; uint8_t v_closed_1240_; lean_object* v_pos_1241_; lean_object* v___x_1243_; uint8_t v_isShared_1244_; uint8_t v_isSharedCheck_1253_; 
v___x_1229_ = lean_io_promise_new();
v___x_1230_ = lean_st_ref_take(v___y_1222_);
v_producers_1231_ = lean_ctor_get(v___x_1230_, 0);
v_waiters_1232_ = lean_ctor_get(v___x_1230_, 1);
v_capacity_1233_ = lean_ctor_get(v___x_1230_, 2);
v_size_1234_ = lean_ctor_get(v___x_1230_, 3);
v_buffer_1235_ = lean_ctor_get(v___x_1230_, 4);
v_write_1236_ = lean_ctor_get(v___x_1230_, 5);
v_read_1237_ = lean_ctor_get(v___x_1230_, 6);
v_receivers_1238_ = lean_ctor_get(v___x_1230_, 7);
v_nextId_1239_ = lean_ctor_get(v___x_1230_, 8);
v_closed_1240_ = lean_ctor_get_uint8(v___x_1230_, sizeof(void*)*10);
v_pos_1241_ = lean_ctor_get(v___x_1230_, 9);
v_isSharedCheck_1253_ = !lean_is_exclusive(v___x_1230_);
if (v_isSharedCheck_1253_ == 0)
{
v___x_1243_ = v___x_1230_;
v_isShared_1244_ = v_isSharedCheck_1253_;
goto v_resetjp_1242_;
}
else
{
lean_inc(v_pos_1241_);
lean_inc(v_nextId_1239_);
lean_inc(v_receivers_1238_);
lean_inc(v_read_1237_);
lean_inc(v_write_1236_);
lean_inc(v_buffer_1235_);
lean_inc(v_size_1234_);
lean_inc(v_capacity_1233_);
lean_inc(v_waiters_1232_);
lean_inc(v_producers_1231_);
lean_dec(v___x_1230_);
v___x_1243_ = lean_box(0);
v_isShared_1244_ = v_isSharedCheck_1253_;
goto v_resetjp_1242_;
}
v_resetjp_1242_:
{
lean_object* v___x_1245_; lean_object* v___x_1247_; 
lean_inc(v___x_1229_);
v___x_1245_ = l_Std_Queue_enqueue___redArg(v___x_1229_, v_producers_1231_);
if (v_isShared_1244_ == 0)
{
lean_ctor_set(v___x_1243_, 0, v___x_1245_);
v___x_1247_ = v___x_1243_;
goto v_reusejp_1246_;
}
else
{
lean_object* v_reuseFailAlloc_1252_; 
v_reuseFailAlloc_1252_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_1252_, 0, v___x_1245_);
lean_ctor_set(v_reuseFailAlloc_1252_, 1, v_waiters_1232_);
lean_ctor_set(v_reuseFailAlloc_1252_, 2, v_capacity_1233_);
lean_ctor_set(v_reuseFailAlloc_1252_, 3, v_size_1234_);
lean_ctor_set(v_reuseFailAlloc_1252_, 4, v_buffer_1235_);
lean_ctor_set(v_reuseFailAlloc_1252_, 5, v_write_1236_);
lean_ctor_set(v_reuseFailAlloc_1252_, 6, v_read_1237_);
lean_ctor_set(v_reuseFailAlloc_1252_, 7, v_receivers_1238_);
lean_ctor_set(v_reuseFailAlloc_1252_, 8, v_nextId_1239_);
lean_ctor_set(v_reuseFailAlloc_1252_, 9, v_pos_1241_);
lean_ctor_set_uint8(v_reuseFailAlloc_1252_, sizeof(void*)*10, v_closed_1240_);
v___x_1247_ = v_reuseFailAlloc_1252_;
goto v_reusejp_1246_;
}
v_reusejp_1246_:
{
lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; 
v___x_1248_ = lean_st_ref_put(v___y_1222_, v___x_1247_);
v___x_1249_ = lean_io_promise_result_opt(v___x_1229_);
lean_dec(v___x_1229_);
v___x_1250_ = lean_unsigned_to_nat(0u);
v___x_1251_ = lean_io_bind_task(v___x_1249_, v___f_1221_, v___x_1250_, v_closed_1225_);
return v___x_1251_;
}
}
}
else
{
lean_object* v_val_1254_; lean_object* v___x_1256_; uint8_t v_isShared_1257_; uint8_t v_isSharedCheck_1262_; 
lean_dec_ref(v___f_1221_);
v_val_1254_ = lean_ctor_get(v___x_1228_, 0);
v_isSharedCheck_1262_ = !lean_is_exclusive(v___x_1228_);
if (v_isSharedCheck_1262_ == 0)
{
v___x_1256_ = v___x_1228_;
v_isShared_1257_ = v_isSharedCheck_1262_;
goto v_resetjp_1255_;
}
else
{
lean_inc(v_val_1254_);
lean_dec(v___x_1228_);
v___x_1256_ = lean_box(0);
v_isShared_1257_ = v_isSharedCheck_1262_;
goto v_resetjp_1255_;
}
v_resetjp_1255_:
{
lean_object* v___x_1259_; 
if (v_isShared_1257_ == 0)
{
v___x_1259_ = v___x_1256_;
goto v_reusejp_1258_;
}
else
{
lean_object* v_reuseFailAlloc_1261_; 
v_reuseFailAlloc_1261_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1261_, 0, v_val_1254_);
v___x_1259_ = v_reuseFailAlloc_1261_;
goto v_reusejp_1258_;
}
v_reusejp_1258_:
{
lean_object* v___x_1260_; 
v___x_1260_ = lean_task_pure(v___x_1259_);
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
if (lean_obj_tag(v_res_1272_) == 0)
{
lean_dec(v_v_1271_);
lean_dec_ref(v_ch_1270_);
goto v___jp_1274_;
}
else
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
if (lean_obj_tag(v_r_1310_) == 0)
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
uint8_t v___x_2113__boxed_1366_; size_t v_sz_boxed_1367_; size_t v_i_boxed_1368_; lean_object* v_res_1369_; 
v___x_2113__boxed_1366_ = lean_unbox(v___x_1360_);
v_sz_boxed_1367_ = lean_unbox_usize(v_sz_1362_);
lean_dec(v_sz_1362_);
v_i_boxed_1368_ = lean_unbox_usize(v_i_1363_);
lean_dec(v_i_1363_);
v_res_1369_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__1___redArg(v___x_2113__boxed_1366_, v_as_1361_, v_sz_boxed_1367_, v_i_boxed_1368_, v_b_1364_);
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
uint8_t v___x_2135__boxed_1390_; size_t v_sz_boxed_1391_; size_t v_i_boxed_1392_; lean_object* v_res_1393_; 
v___x_2135__boxed_1390_ = lean_unbox(v___x_1384_);
v_sz_boxed_1391_ = lean_unbox_usize(v_sz_1386_);
lean_dec(v_sz_1386_);
v_i_boxed_1392_ = lean_unbox_usize(v_i_1387_);
lean_dec(v_i_1387_);
v_res_1393_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__0___redArg(v___x_2135__boxed_1390_, v_as_1385_, v_sz_boxed_1391_, v_i_boxed_1392_, v_b_1388_);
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
if (lean_obj_tag(v___x_1415_) == 0)
{
lean_object* v___x_1416_; size_t v_sz_1417_; lean_object* v___x_1418_; 
lean_dec_ref_known(v___x_1415_, 1);
v___x_1416_ = l_Std_Queue_toArray___redArg(v_producers_1398_);
v_sz_1417_ = lean_array_size(v___x_1416_);
v___x_1418_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__1___redArg(v_closed_1397_, v___x_1416_, v_sz_1417_, v___x_1414_, v___x_1412_);
lean_dec_ref(v___x_1416_);
if (lean_obj_tag(v___x_1418_) == 0)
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
uint8_t v___x_2237__boxed_1473_; size_t v_sz_boxed_1474_; size_t v_i_boxed_1475_; lean_object* v_res_1476_; 
v___x_2237__boxed_1473_ = lean_unbox(v___x_1466_);
v_sz_boxed_1474_ = lean_unbox_usize(v_sz_1468_);
lean_dec(v_sz_1468_);
v_i_boxed_1475_ = lean_unbox_usize(v_i_1469_);
lean_dec(v_i_1469_);
v_res_1476_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__0(v_00_u03b1_1465_, v___x_2237__boxed_1473_, v_as_1467_, v_sz_boxed_1474_, v_i_boxed_1475_, v_b_1470_, v___y_1471_);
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
uint8_t v___x_2248__boxed_1494_; size_t v_sz_boxed_1495_; size_t v_i_boxed_1496_; lean_object* v_res_1497_; 
v___x_2248__boxed_1494_ = lean_unbox(v___x_1487_);
v_sz_boxed_1495_ = lean_unbox_usize(v_sz_1489_);
lean_dec(v_sz_1489_);
v_i_boxed_1496_ = lean_unbox_usize(v_i_1490_);
lean_dec(v_i_1490_);
v_res_1497_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__1(v_00_u03b1_1486_, v___x_2248__boxed_1494_, v_as_1488_, v_sz_boxed_1495_, v_i_boxed_1496_, v_b_1491_, v___y_1492_);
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
if (lean_obj_tag(v_fst_1645_) == 0)
{
lean_object* v_toPure_1646_; lean_object* v___x_1647_; 
lean_dec_ref(v_a_1644_);
lean_dec(v_inst_1643_);
lean_dec_ref(v_a_1640_);
lean_dec(v_toBind_1639_);
lean_dec(v_inst_1638_);
v_toPure_1646_ = lean_ctor_get(v_toApplicative_1637_, 1);
lean_inc(v_toPure_1646_);
lean_dec_ref(v_toApplicative_1637_);
v___x_1647_ = lean_apply_2(v_toPure_1646_, lean_box(0), v_fst_1645_);
return v___x_1647_;
}
else
{
lean_object* v_snd_1648_; lean_object* v___f_1649_; lean_object* v___f_1650_; uint8_t v___x_1651_; 
v_snd_1648_ = lean_ctor_get(v_a_1644_, 1);
lean_inc(v_snd_1648_);
lean_dec_ref(v_a_1644_);
v___f_1649_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1649_, 0, v_toApplicative_1637_);
lean_closure_set(v___f_1649_, 1, v_fst_1645_);
lean_inc_ref(v___f_1649_);
lean_inc(v_toBind_1639_);
lean_inc(v_inst_1638_);
v___f_1650_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__1___boxed), 6, 3);
lean_closure_set(v___f_1650_, 0, v_inst_1638_);
lean_closure_set(v___f_1650_, 1, v_toBind_1639_);
lean_closure_set(v___f_1650_, 2, v___f_1649_);
v___x_1651_ = lean_unbox(v_snd_1648_);
lean_dec(v_snd_1648_);
if (v___x_1651_ == 0)
{
lean_object* v___x_1652_; lean_object* v___x_1653_; 
lean_dec_ref(v___f_1650_);
lean_dec(v_inst_1643_);
v___x_1652_ = lean_box(0);
v___x_1653_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__1(v_inst_1638_, v_toBind_1639_, v___f_1649_, v___x_1652_, v_a_1640_, v_a_1641_);
return v___x_1653_;
}
else
{
lean_object* v___x_1654_; lean_object* v_producers_1655_; lean_object* v_waiters_1656_; lean_object* v_capacity_1657_; lean_object* v_size_1658_; lean_object* v_buffer_1659_; lean_object* v_write_1660_; lean_object* v_read_1661_; lean_object* v_receivers_1662_; lean_object* v_nextId_1663_; uint8_t v_closed_1664_; lean_object* v_pos_1665_; lean_object* v___x_1666_; 
v___x_1654_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_dequeue___redArg(v_a_1640_);
v_producers_1655_ = lean_ctor_get(v___x_1654_, 0);
v_waiters_1656_ = lean_ctor_get(v___x_1654_, 1);
v_capacity_1657_ = lean_ctor_get(v___x_1654_, 2);
v_size_1658_ = lean_ctor_get(v___x_1654_, 3);
v_buffer_1659_ = lean_ctor_get(v___x_1654_, 4);
v_write_1660_ = lean_ctor_get(v___x_1654_, 5);
v_read_1661_ = lean_ctor_get(v___x_1654_, 6);
v_receivers_1662_ = lean_ctor_get(v___x_1654_, 7);
v_nextId_1663_ = lean_ctor_get(v___x_1654_, 8);
v_closed_1664_ = lean_ctor_get_uint8(v___x_1654_, sizeof(void*)*10);
v_pos_1665_ = lean_ctor_get(v___x_1654_, 9);
lean_inc_ref(v_producers_1655_);
v___x_1666_ = l_Std_Queue_dequeue_x3f___redArg(v_producers_1655_);
if (lean_obj_tag(v___x_1666_) == 0)
{
lean_object* v___x_1667_; lean_object* v___x_1668_; 
lean_dec_ref(v___f_1650_);
lean_dec(v_inst_1643_);
v___x_1667_ = lean_box(0);
v___x_1668_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__1(v_inst_1638_, v_toBind_1639_, v___f_1649_, v___x_1667_, v___x_1654_, v_a_1641_);
return v___x_1668_;
}
else
{
lean_object* v_val_1669_; lean_object* v_fst_1670_; lean_object* v_snd_1671_; lean_object* v___x_1672_; lean_object* v___f_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; 
lean_inc(v_pos_1665_);
lean_inc(v_nextId_1663_);
lean_inc(v_receivers_1662_);
lean_inc(v_read_1661_);
lean_inc(v_write_1660_);
lean_inc_ref(v_buffer_1659_);
lean_inc(v_size_1658_);
lean_inc(v_capacity_1657_);
lean_inc_ref(v_waiters_1656_);
lean_dec_ref(v___x_1654_);
lean_dec_ref(v___f_1649_);
lean_dec(v_inst_1638_);
v_val_1669_ = lean_ctor_get(v___x_1666_, 0);
lean_inc(v_val_1669_);
lean_dec_ref_known(v___x_1666_, 1);
v_fst_1670_ = lean_ctor_get(v_val_1669_, 0);
lean_inc(v_fst_1670_);
v_snd_1671_ = lean_ctor_get(v_val_1669_, 1);
lean_inc(v_snd_1671_);
lean_dec(v_val_1669_);
v___x_1672_ = lean_box(v_closed_1664_);
lean_inc(v_a_1641_);
v___f_1673_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__2___boxed), 14, 13);
lean_closure_set(v___f_1673_, 0, v_snd_1671_);
lean_closure_set(v___f_1673_, 1, v_waiters_1656_);
lean_closure_set(v___f_1673_, 2, v_capacity_1657_);
lean_closure_set(v___f_1673_, 3, v_size_1658_);
lean_closure_set(v___f_1673_, 4, v_buffer_1659_);
lean_closure_set(v___f_1673_, 5, v_write_1660_);
lean_closure_set(v___f_1673_, 6, v_read_1661_);
lean_closure_set(v___f_1673_, 7, v_receivers_1662_);
lean_closure_set(v___f_1673_, 8, v_nextId_1663_);
lean_closure_set(v___f_1673_, 9, v___x_1672_);
lean_closure_set(v___f_1673_, 10, v_pos_1665_);
lean_closure_set(v___f_1673_, 11, v___f_1650_);
lean_closure_set(v___f_1673_, 12, v_a_1641_);
v___x_1674_ = lean_box(v___x_1642_);
v___x_1675_ = lean_alloc_closure((void*)(l_IO_Promise_resolve___boxed), 4, 3);
lean_closure_set(v___x_1675_, 0, lean_box(0));
lean_closure_set(v___x_1675_, 1, v___x_1674_);
lean_closure_set(v___x_1675_, 2, v_fst_1670_);
v___x_1676_ = lean_apply_2(v_inst_1643_, lean_box(0), v___x_1675_);
v___x_1677_ = lean_apply_4(v_toBind_1639_, lean_box(0), lean_box(0), v___x_1676_, v___f_1673_);
return v___x_1677_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__3___boxed(lean_object* v_toApplicative_1678_, lean_object* v_inst_1679_, lean_object* v_toBind_1680_, lean_object* v_a_1681_, lean_object* v_a_1682_, lean_object* v___x_1683_, lean_object* v_inst_1684_, lean_object* v_a_1685_){
_start:
{
uint8_t v___x_787__boxed_1686_; lean_object* v_res_1687_; 
v___x_787__boxed_1686_ = lean_unbox(v___x_1683_);
v_res_1687_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__3(v_toApplicative_1678_, v_inst_1679_, v_toBind_1680_, v_a_1681_, v_a_1682_, v___x_787__boxed_1686_, v_inst_1684_, v_a_1685_);
lean_dec(v_a_1682_);
return v_res_1687_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__4(lean_object* v_inst_1688_, lean_object* v_next_1689_, lean_object* v_toBind_1690_, lean_object* v___f_1691_, lean_object* v_a_1692_){
_start:
{
lean_object* v___x_1693_; lean_object* v___x_1694_; 
v___x_1693_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___redArg(v_inst_1688_, v_a_1692_, v_next_1689_);
v___x_1694_ = lean_apply_4(v_toBind_1690_, lean_box(0), lean_box(0), v___x_1693_, v___f_1691_);
return v___x_1694_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__5(lean_object* v_a_1695_, lean_object* v_toApplicative_1696_, lean_object* v_inst_1697_, lean_object* v_toBind_1698_, lean_object* v_a_1699_, lean_object* v_inst_1700_, lean_object* v_next_1701_, lean_object* v_inst_1702_, uint8_t v_a_1703_){
_start:
{
if (v_a_1703_ == 0)
{
lean_object* v_capacity_1704_; uint8_t v___x_1705_; lean_object* v___x_1706_; lean_object* v___f_1707_; lean_object* v___f_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; 
v_capacity_1704_ = lean_ctor_get(v_a_1695_, 2);
lean_inc(v_capacity_1704_);
v___x_1705_ = 1;
v___x_1706_ = lean_box(v___x_1705_);
lean_inc(v_a_1699_);
lean_inc_n(v_toBind_1698_, 2);
lean_inc_n(v_inst_1697_, 2);
v___f_1707_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__3___boxed), 8, 7);
lean_closure_set(v___f_1707_, 0, v_toApplicative_1696_);
lean_closure_set(v___f_1707_, 1, v_inst_1697_);
lean_closure_set(v___f_1707_, 2, v_toBind_1698_);
lean_closure_set(v___f_1707_, 3, v_a_1695_);
lean_closure_set(v___f_1707_, 4, v_a_1699_);
lean_closure_set(v___f_1707_, 5, v___x_1706_);
lean_closure_set(v___f_1707_, 6, v_inst_1700_);
lean_inc(v_next_1701_);
v___f_1708_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__4), 5, 4);
lean_closure_set(v___f_1708_, 0, v_inst_1697_);
lean_closure_set(v___f_1708_, 1, v_next_1701_);
lean_closure_set(v___f_1708_, 2, v_toBind_1698_);
lean_closure_set(v___f_1708_, 3, v___f_1707_);
v___x_1709_ = lean_nat_mod(v_next_1701_, v_capacity_1704_);
lean_dec(v_capacity_1704_);
lean_dec(v_next_1701_);
v___x_1710_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___redArg(v_inst_1702_, v_inst_1697_, v___x_1709_, v_a_1699_);
v___x_1711_ = lean_apply_4(v_toBind_1698_, lean_box(0), lean_box(0), v___x_1710_, v___f_1708_);
return v___x_1711_;
}
else
{
lean_object* v_toPure_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; 
lean_dec_ref(v_inst_1702_);
lean_dec(v_next_1701_);
lean_dec(v_inst_1700_);
lean_dec(v_toBind_1698_);
lean_dec(v_inst_1697_);
lean_dec_ref(v_a_1695_);
v_toPure_1712_ = lean_ctor_get(v_toApplicative_1696_, 1);
lean_inc(v_toPure_1712_);
lean_dec_ref(v_toApplicative_1696_);
v___x_1713_ = lean_box(0);
v___x_1714_ = lean_apply_2(v_toPure_1712_, lean_box(0), v___x_1713_);
return v___x_1714_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__5___boxed(lean_object* v_a_1715_, lean_object* v_toApplicative_1716_, lean_object* v_inst_1717_, lean_object* v_toBind_1718_, lean_object* v_a_1719_, lean_object* v_inst_1720_, lean_object* v_next_1721_, lean_object* v_inst_1722_, lean_object* v_a_1723_){
_start:
{
uint8_t v_a_boxed_1724_; lean_object* v_res_1725_; 
v_a_boxed_1724_ = lean_unbox(v_a_1723_);
v_res_1725_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__5(v_a_1715_, v_toApplicative_1716_, v_inst_1717_, v_toBind_1718_, v_a_1719_, v_inst_1720_, v_next_1721_, v_inst_1722_, v_a_boxed_1724_);
lean_dec(v_a_1719_);
return v_res_1725_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__6(lean_object* v_toApplicative_1726_, lean_object* v_inst_1727_, lean_object* v_toBind_1728_, lean_object* v_a_1729_, lean_object* v_inst_1730_, lean_object* v_next_1731_, lean_object* v_inst_1732_, lean_object* v_a_1733_){
_start:
{
lean_object* v___f_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; 
lean_inc_ref(v_inst_1732_);
lean_inc(v_a_1729_);
lean_inc(v_toBind_1728_);
lean_inc(v_inst_1727_);
v___f_1734_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__5___boxed), 9, 8);
lean_closure_set(v___f_1734_, 0, v_a_1733_);
lean_closure_set(v___f_1734_, 1, v_toApplicative_1726_);
lean_closure_set(v___f_1734_, 2, v_inst_1727_);
lean_closure_set(v___f_1734_, 3, v_toBind_1728_);
lean_closure_set(v___f_1734_, 4, v_a_1729_);
lean_closure_set(v___f_1734_, 5, v_inst_1730_);
lean_closure_set(v___f_1734_, 6, v_next_1731_);
lean_closure_set(v___f_1734_, 7, v_inst_1732_);
v___x_1735_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___redArg(v_inst_1732_, v_inst_1727_, v_a_1729_);
v___x_1736_ = lean_apply_4(v_toBind_1728_, lean_box(0), lean_box(0), v___x_1735_, v___f_1734_);
return v___x_1736_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__6___boxed(lean_object* v_toApplicative_1737_, lean_object* v_inst_1738_, lean_object* v_toBind_1739_, lean_object* v_a_1740_, lean_object* v_inst_1741_, lean_object* v_next_1742_, lean_object* v_inst_1743_, lean_object* v_a_1744_){
_start:
{
lean_object* v_res_1745_; 
v_res_1745_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__6(v_toApplicative_1737_, v_inst_1738_, v_toBind_1739_, v_a_1740_, v_inst_1741_, v_next_1742_, v_inst_1743_, v_a_1744_);
lean_dec(v_a_1740_);
return v_res_1745_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg(lean_object* v_inst_1746_, lean_object* v_inst_1747_, lean_object* v_inst_1748_, lean_object* v_next_1749_, lean_object* v_a_1750_){
_start:
{
lean_object* v_toApplicative_1751_; lean_object* v_toBind_1752_; lean_object* v___f_1753_; lean_object* v___x_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; 
v_toApplicative_1751_ = lean_ctor_get(v_inst_1746_, 0);
lean_inc_ref(v_toApplicative_1751_);
v_toBind_1752_ = lean_ctor_get(v_inst_1746_, 1);
lean_inc_n(v_toBind_1752_, 2);
lean_inc_n(v_a_1750_, 2);
lean_inc(v_inst_1747_);
v___f_1753_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__6___boxed), 8, 7);
lean_closure_set(v___f_1753_, 0, v_toApplicative_1751_);
lean_closure_set(v___f_1753_, 1, v_inst_1747_);
lean_closure_set(v___f_1753_, 2, v_toBind_1752_);
lean_closure_set(v___f_1753_, 3, v_a_1750_);
lean_closure_set(v___f_1753_, 4, v_inst_1748_);
lean_closure_set(v___f_1753_, 5, v_next_1749_);
lean_closure_set(v___f_1753_, 6, v_inst_1746_);
v___x_1754_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1754_, 0, lean_box(0));
lean_closure_set(v___x_1754_, 1, lean_box(0));
lean_closure_set(v___x_1754_, 2, v_a_1750_);
v___x_1755_ = lean_apply_2(v_inst_1747_, lean_box(0), v___x_1754_);
v___x_1756_ = lean_apply_4(v_toBind_1752_, lean_box(0), lean_box(0), v___x_1755_, v___f_1753_);
return v___x_1756_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___boxed(lean_object* v_inst_1757_, lean_object* v_inst_1758_, lean_object* v_inst_1759_, lean_object* v_next_1760_, lean_object* v_a_1761_){
_start:
{
lean_object* v_res_1762_; 
v_res_1762_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg(v_inst_1757_, v_inst_1758_, v_inst_1759_, v_next_1760_, v_a_1761_);
lean_dec(v_a_1761_);
return v_res_1762_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition(lean_object* v_m_1763_, lean_object* v_00_u03b1_1764_, lean_object* v_inst_1765_, lean_object* v_inst_1766_, lean_object* v_inst_1767_, lean_object* v_next_1768_, lean_object* v_a_1769_){
_start:
{
lean_object* v___x_1770_; 
v___x_1770_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg(v_inst_1765_, v_inst_1766_, v_inst_1767_, v_next_1768_, v_a_1769_);
return v___x_1770_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___boxed(lean_object* v_m_1771_, lean_object* v_00_u03b1_1772_, lean_object* v_inst_1773_, lean_object* v_inst_1774_, lean_object* v_inst_1775_, lean_object* v_next_1776_, lean_object* v_a_1777_){
_start:
{
lean_object* v_res_1778_; 
v_res_1778_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition(v_m_1771_, v_00_u03b1_1772_, v_inst_1773_, v_inst_1774_, v_inst_1775_, v_next_1776_, v_a_1777_);
lean_dec(v_a_1777_);
return v_res_1778_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1___redArg(lean_object* v_place_1779_, lean_object* v_a_1780_){
_start:
{
lean_object* v___x_1782_; lean_object* v_capacity_1783_; lean_object* v_buffer_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; 
v___x_1782_ = lean_st_ref_get(v_a_1780_);
v_capacity_1783_ = lean_ctor_get(v___x_1782_, 2);
lean_inc(v_capacity_1783_);
v_buffer_1784_ = lean_ctor_get(v___x_1782_, 4);
lean_inc_ref(v_buffer_1784_);
lean_dec(v___x_1782_);
v___x_1785_ = lean_nat_mod(v_place_1779_, v_capacity_1783_);
lean_dec(v_capacity_1783_);
v___x_1786_ = lean_array_fget(v_buffer_1784_, v___x_1785_);
lean_dec(v___x_1785_);
lean_dec_ref(v_buffer_1784_);
v___x_1787_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1787_, 0, v___x_1786_);
return v___x_1787_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1___redArg___boxed(lean_object* v_place_1788_, lean_object* v_a_1789_, lean_object* v___y_1790_){
_start:
{
lean_object* v_res_1791_; 
v_res_1791_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1___redArg(v_place_1788_, v_a_1789_);
lean_dec(v_a_1789_);
lean_dec(v_place_1788_);
return v_res_1791_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0___redArg(lean_object* v_a_1792_){
_start:
{
lean_object* v___x_1794_; lean_object* v_size_1795_; lean_object* v___x_1796_; uint8_t v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; 
v___x_1794_ = lean_st_ref_get(v_a_1792_);
v_size_1795_ = lean_ctor_get(v___x_1794_, 3);
lean_inc(v_size_1795_);
lean_dec(v___x_1794_);
v___x_1796_ = lean_unsigned_to_nat(0u);
v___x_1797_ = lean_nat_dec_eq(v_size_1795_, v___x_1796_);
lean_dec(v_size_1795_);
v___x_1798_ = lean_box(v___x_1797_);
v___x_1799_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1799_, 0, v___x_1798_);
return v___x_1799_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0___redArg___boxed(lean_object* v_a_1800_, lean_object* v___y_1801_){
_start:
{
lean_object* v_res_1802_; 
v_res_1802_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0___redArg(v_a_1800_);
lean_dec(v_a_1800_);
return v_res_1802_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2___redArg(lean_object* v_slot_1803_, lean_object* v_next_1804_){
_start:
{
lean_object* v___x_1806_; lean_object* v_fst_1808_; lean_object* v_snd_1809_; lean_object* v_value_1812_; lean_object* v_pos_1813_; lean_object* v_remaining_1814_; uint8_t v___x_1815_; 
v___x_1806_ = lean_st_ref_take(v_slot_1803_);
v_value_1812_ = lean_ctor_get(v___x_1806_, 0);
v_pos_1813_ = lean_ctor_get(v___x_1806_, 1);
v_remaining_1814_ = lean_ctor_get(v___x_1806_, 2);
v___x_1815_ = lean_nat_dec_eq(v_next_1804_, v_pos_1813_);
if (v___x_1815_ == 0)
{
lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; 
v___x_1816_ = lean_box(0);
v___x_1817_ = lean_box(v___x_1815_);
v___x_1818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1818_, 0, v___x_1816_);
lean_ctor_set(v___x_1818_, 1, v___x_1817_);
v_fst_1808_ = v___x_1818_;
v_snd_1809_ = v___x_1806_;
goto v___jp_1807_;
}
else
{
lean_object* v___x_1820_; uint8_t v_isShared_1821_; uint8_t v_isSharedCheck_1837_; 
lean_inc(v_remaining_1814_);
lean_inc(v_pos_1813_);
lean_inc(v_value_1812_);
v_isSharedCheck_1837_ = !lean_is_exclusive(v___x_1806_);
if (v_isSharedCheck_1837_ == 0)
{
lean_object* v_unused_1838_; lean_object* v_unused_1839_; lean_object* v_unused_1840_; 
v_unused_1838_ = lean_ctor_get(v___x_1806_, 2);
lean_dec(v_unused_1838_);
v_unused_1839_ = lean_ctor_get(v___x_1806_, 1);
lean_dec(v_unused_1839_);
v_unused_1840_ = lean_ctor_get(v___x_1806_, 0);
lean_dec(v_unused_1840_);
v___x_1820_ = v___x_1806_;
v_isShared_1821_ = v_isSharedCheck_1837_;
goto v_resetjp_1819_;
}
else
{
lean_dec(v___x_1806_);
v___x_1820_ = lean_box(0);
v_isShared_1821_ = v_isSharedCheck_1837_;
goto v_resetjp_1819_;
}
v_resetjp_1819_:
{
lean_object* v___x_1822_; uint8_t v___x_1823_; 
v___x_1822_ = lean_unsigned_to_nat(1u);
v___x_1823_ = lean_nat_dec_eq(v_remaining_1814_, v___x_1822_);
if (v___x_1823_ == 0)
{
lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1828_; 
v___x_1824_ = lean_box(v___x_1823_);
lean_inc(v_value_1812_);
v___x_1825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1825_, 0, v_value_1812_);
lean_ctor_set(v___x_1825_, 1, v___x_1824_);
v___x_1826_ = lean_nat_sub(v_remaining_1814_, v___x_1822_);
lean_dec(v_remaining_1814_);
if (v_isShared_1821_ == 0)
{
lean_ctor_set(v___x_1820_, 2, v___x_1826_);
v___x_1828_ = v___x_1820_;
goto v_reusejp_1827_;
}
else
{
lean_object* v_reuseFailAlloc_1829_; 
v_reuseFailAlloc_1829_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1829_, 0, v_value_1812_);
lean_ctor_set(v_reuseFailAlloc_1829_, 1, v_pos_1813_);
lean_ctor_set(v_reuseFailAlloc_1829_, 2, v___x_1826_);
v___x_1828_ = v_reuseFailAlloc_1829_;
goto v_reusejp_1827_;
}
v_reusejp_1827_:
{
v_fst_1808_ = v___x_1825_;
v_snd_1809_ = v___x_1828_;
goto v___jp_1807_;
}
}
else
{
lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; lean_object* v___x_1833_; lean_object* v___x_1835_; 
lean_dec(v_remaining_1814_);
v___x_1830_ = lean_box(v___x_1815_);
v___x_1831_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1831_, 0, v_value_1812_);
lean_ctor_set(v___x_1831_, 1, v___x_1830_);
v___x_1832_ = lean_box(0);
v___x_1833_ = lean_unsigned_to_nat(0u);
if (v_isShared_1821_ == 0)
{
lean_ctor_set(v___x_1820_, 2, v___x_1833_);
lean_ctor_set(v___x_1820_, 0, v___x_1832_);
v___x_1835_ = v___x_1820_;
goto v_reusejp_1834_;
}
else
{
lean_object* v_reuseFailAlloc_1836_; 
v_reuseFailAlloc_1836_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1836_, 0, v___x_1832_);
lean_ctor_set(v_reuseFailAlloc_1836_, 1, v_pos_1813_);
lean_ctor_set(v_reuseFailAlloc_1836_, 2, v___x_1833_);
v___x_1835_ = v_reuseFailAlloc_1836_;
goto v_reusejp_1834_;
}
v_reusejp_1834_:
{
v_fst_1808_ = v___x_1831_;
v_snd_1809_ = v___x_1835_;
goto v___jp_1807_;
}
}
}
}
v___jp_1807_:
{
lean_object* v___x_1810_; lean_object* v___x_1811_; 
v___x_1810_ = lean_st_ref_put(v_slot_1803_, v_snd_1809_);
v___x_1811_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1811_, 0, v_fst_1808_);
return v___x_1811_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2___redArg___boxed(lean_object* v_slot_1841_, lean_object* v_next_1842_, lean_object* v___y_1843_){
_start:
{
lean_object* v_res_1844_; 
v_res_1844_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2___redArg(v_slot_1841_, v_next_1842_);
lean_dec(v_next_1842_);
lean_dec(v_slot_1841_);
return v_res_1844_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0___redArg(lean_object* v_next_1845_, lean_object* v_a_1846_){
_start:
{
lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v_a_1850_; lean_object* v___x_1852_; uint8_t v_isShared_1853_; uint8_t v_isSharedCheck_1922_; 
v___x_1848_ = lean_st_ref_get(v_a_1846_);
v___x_1849_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0___redArg(v_a_1846_);
v_a_1850_ = lean_ctor_get(v___x_1849_, 0);
v_isSharedCheck_1922_ = !lean_is_exclusive(v___x_1849_);
if (v_isSharedCheck_1922_ == 0)
{
v___x_1852_ = v___x_1849_;
v_isShared_1853_ = v_isSharedCheck_1922_;
goto v_resetjp_1851_;
}
else
{
lean_inc(v_a_1850_);
lean_dec(v___x_1849_);
v___x_1852_ = lean_box(0);
v_isShared_1853_ = v_isSharedCheck_1922_;
goto v_resetjp_1851_;
}
v_resetjp_1851_:
{
uint8_t v___x_1854_; 
v___x_1854_ = lean_unbox(v_a_1850_);
lean_dec(v_a_1850_);
if (v___x_1854_ == 0)
{
lean_object* v_capacity_1855_; uint8_t v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v_a_1859_; lean_object* v___x_1861_; uint8_t v_isShared_1862_; uint8_t v_isSharedCheck_1917_; 
lean_del_object(v___x_1852_);
v_capacity_1855_ = lean_ctor_get(v___x_1848_, 2);
v___x_1856_ = 1;
v___x_1857_ = lean_nat_mod(v_next_1845_, v_capacity_1855_);
v___x_1858_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1___redArg(v___x_1857_, v_a_1846_);
lean_dec(v___x_1857_);
v_a_1859_ = lean_ctor_get(v___x_1858_, 0);
v_isSharedCheck_1917_ = !lean_is_exclusive(v___x_1858_);
if (v_isSharedCheck_1917_ == 0)
{
v___x_1861_ = v___x_1858_;
v_isShared_1862_ = v_isSharedCheck_1917_;
goto v_resetjp_1860_;
}
else
{
lean_inc(v_a_1859_);
lean_dec(v___x_1858_);
v___x_1861_ = lean_box(0);
v_isShared_1862_ = v_isSharedCheck_1917_;
goto v_resetjp_1860_;
}
v_resetjp_1860_:
{
lean_object* v___x_1863_; lean_object* v_a_1864_; lean_object* v___x_1866_; uint8_t v_isShared_1867_; uint8_t v_isSharedCheck_1916_; 
v___x_1863_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2___redArg(v_a_1859_, v_next_1845_);
lean_dec(v_a_1859_);
v_a_1864_ = lean_ctor_get(v___x_1863_, 0);
v_isSharedCheck_1916_ = !lean_is_exclusive(v___x_1863_);
if (v_isSharedCheck_1916_ == 0)
{
v___x_1866_ = v___x_1863_;
v_isShared_1867_ = v_isSharedCheck_1916_;
goto v_resetjp_1865_;
}
else
{
lean_inc(v_a_1864_);
lean_dec(v___x_1863_);
v___x_1866_ = lean_box(0);
v_isShared_1867_ = v_isSharedCheck_1916_;
goto v_resetjp_1865_;
}
v_resetjp_1865_:
{
lean_object* v_fst_1868_; lean_object* v_snd_1869_; lean_object* v_st_1871_; lean_object* v___y_1872_; 
v_fst_1868_ = lean_ctor_get(v_a_1864_, 0);
lean_inc(v_fst_1868_);
v_snd_1869_ = lean_ctor_get(v_a_1864_, 1);
lean_inc(v_snd_1869_);
lean_dec(v_a_1864_);
if (lean_obj_tag(v_fst_1868_) == 0)
{
lean_object* v___x_1878_; 
lean_dec(v_snd_1869_);
lean_del_object(v___x_1866_);
lean_dec(v___x_1848_);
if (v_isShared_1862_ == 0)
{
lean_ctor_set(v___x_1861_, 0, v_fst_1868_);
v___x_1878_ = v___x_1861_;
goto v_reusejp_1877_;
}
else
{
lean_object* v_reuseFailAlloc_1879_; 
v_reuseFailAlloc_1879_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1879_, 0, v_fst_1868_);
v___x_1878_ = v_reuseFailAlloc_1879_;
goto v_reusejp_1877_;
}
v_reusejp_1877_:
{
return v___x_1878_;
}
}
else
{
uint8_t v___x_1880_; 
lean_del_object(v___x_1861_);
v___x_1880_ = lean_unbox(v_snd_1869_);
lean_dec(v_snd_1869_);
if (v___x_1880_ == 0)
{
v_st_1871_ = v___x_1848_;
v___y_1872_ = v_a_1846_;
goto v___jp_1870_;
}
else
{
lean_object* v___x_1881_; lean_object* v_producers_1882_; lean_object* v_waiters_1883_; lean_object* v_capacity_1884_; lean_object* v_size_1885_; lean_object* v_buffer_1886_; lean_object* v_write_1887_; lean_object* v_read_1888_; lean_object* v_receivers_1889_; lean_object* v_nextId_1890_; uint8_t v_closed_1891_; lean_object* v_pos_1892_; lean_object* v___x_1893_; 
v___x_1881_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_dequeue___redArg(v___x_1848_);
v_producers_1882_ = lean_ctor_get(v___x_1881_, 0);
v_waiters_1883_ = lean_ctor_get(v___x_1881_, 1);
v_capacity_1884_ = lean_ctor_get(v___x_1881_, 2);
v_size_1885_ = lean_ctor_get(v___x_1881_, 3);
v_buffer_1886_ = lean_ctor_get(v___x_1881_, 4);
v_write_1887_ = lean_ctor_get(v___x_1881_, 5);
v_read_1888_ = lean_ctor_get(v___x_1881_, 6);
v_receivers_1889_ = lean_ctor_get(v___x_1881_, 7);
v_nextId_1890_ = lean_ctor_get(v___x_1881_, 8);
v_closed_1891_ = lean_ctor_get_uint8(v___x_1881_, sizeof(void*)*10);
v_pos_1892_ = lean_ctor_get(v___x_1881_, 9);
lean_inc_ref(v_producers_1882_);
v___x_1893_ = l_Std_Queue_dequeue_x3f___redArg(v_producers_1882_);
if (lean_obj_tag(v___x_1893_) == 0)
{
v_st_1871_ = v___x_1881_;
v___y_1872_ = v_a_1846_;
goto v___jp_1870_;
}
else
{
lean_object* v___x_1895_; uint8_t v_isShared_1896_; uint8_t v_isSharedCheck_1905_; 
lean_inc(v_pos_1892_);
lean_inc(v_nextId_1890_);
lean_inc(v_receivers_1889_);
lean_inc(v_read_1888_);
lean_inc(v_write_1887_);
lean_inc_ref(v_buffer_1886_);
lean_inc(v_size_1885_);
lean_inc(v_capacity_1884_);
lean_inc_ref(v_waiters_1883_);
v_isSharedCheck_1905_ = !lean_is_exclusive(v___x_1881_);
if (v_isSharedCheck_1905_ == 0)
{
lean_object* v_unused_1906_; lean_object* v_unused_1907_; lean_object* v_unused_1908_; lean_object* v_unused_1909_; lean_object* v_unused_1910_; lean_object* v_unused_1911_; lean_object* v_unused_1912_; lean_object* v_unused_1913_; lean_object* v_unused_1914_; lean_object* v_unused_1915_; 
v_unused_1906_ = lean_ctor_get(v___x_1881_, 9);
lean_dec(v_unused_1906_);
v_unused_1907_ = lean_ctor_get(v___x_1881_, 8);
lean_dec(v_unused_1907_);
v_unused_1908_ = lean_ctor_get(v___x_1881_, 7);
lean_dec(v_unused_1908_);
v_unused_1909_ = lean_ctor_get(v___x_1881_, 6);
lean_dec(v_unused_1909_);
v_unused_1910_ = lean_ctor_get(v___x_1881_, 5);
lean_dec(v_unused_1910_);
v_unused_1911_ = lean_ctor_get(v___x_1881_, 4);
lean_dec(v_unused_1911_);
v_unused_1912_ = lean_ctor_get(v___x_1881_, 3);
lean_dec(v_unused_1912_);
v_unused_1913_ = lean_ctor_get(v___x_1881_, 2);
lean_dec(v_unused_1913_);
v_unused_1914_ = lean_ctor_get(v___x_1881_, 1);
lean_dec(v_unused_1914_);
v_unused_1915_ = lean_ctor_get(v___x_1881_, 0);
lean_dec(v_unused_1915_);
v___x_1895_ = v___x_1881_;
v_isShared_1896_ = v_isSharedCheck_1905_;
goto v_resetjp_1894_;
}
else
{
lean_dec(v___x_1881_);
v___x_1895_ = lean_box(0);
v_isShared_1896_ = v_isSharedCheck_1905_;
goto v_resetjp_1894_;
}
v_resetjp_1894_:
{
lean_object* v_val_1897_; lean_object* v_fst_1898_; lean_object* v_snd_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1903_; 
v_val_1897_ = lean_ctor_get(v___x_1893_, 0);
lean_inc(v_val_1897_);
lean_dec_ref_known(v___x_1893_, 1);
v_fst_1898_ = lean_ctor_get(v_val_1897_, 0);
lean_inc(v_fst_1898_);
v_snd_1899_ = lean_ctor_get(v_val_1897_, 1);
lean_inc(v_snd_1899_);
lean_dec(v_val_1897_);
v___x_1900_ = lean_box(v___x_1856_);
v___x_1901_ = lean_io_promise_resolve(v___x_1900_, v_fst_1898_);
lean_dec(v_fst_1898_);
if (v_isShared_1896_ == 0)
{
lean_ctor_set(v___x_1895_, 0, v_snd_1899_);
v___x_1903_ = v___x_1895_;
goto v_reusejp_1902_;
}
else
{
lean_object* v_reuseFailAlloc_1904_; 
v_reuseFailAlloc_1904_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_1904_, 0, v_snd_1899_);
lean_ctor_set(v_reuseFailAlloc_1904_, 1, v_waiters_1883_);
lean_ctor_set(v_reuseFailAlloc_1904_, 2, v_capacity_1884_);
lean_ctor_set(v_reuseFailAlloc_1904_, 3, v_size_1885_);
lean_ctor_set(v_reuseFailAlloc_1904_, 4, v_buffer_1886_);
lean_ctor_set(v_reuseFailAlloc_1904_, 5, v_write_1887_);
lean_ctor_set(v_reuseFailAlloc_1904_, 6, v_read_1888_);
lean_ctor_set(v_reuseFailAlloc_1904_, 7, v_receivers_1889_);
lean_ctor_set(v_reuseFailAlloc_1904_, 8, v_nextId_1890_);
lean_ctor_set(v_reuseFailAlloc_1904_, 9, v_pos_1892_);
lean_ctor_set_uint8(v_reuseFailAlloc_1904_, sizeof(void*)*10, v_closed_1891_);
v___x_1903_ = v_reuseFailAlloc_1904_;
goto v_reusejp_1902_;
}
v_reusejp_1902_:
{
v_st_1871_ = v___x_1903_;
v___y_1872_ = v_a_1846_;
goto v___jp_1870_;
}
}
}
}
}
v___jp_1870_:
{
lean_object* v___x_1873_; lean_object* v___x_1875_; 
v___x_1873_ = lean_st_ref_swap(v___y_1872_, v_st_1871_);
lean_dec(v___x_1873_);
if (v_isShared_1867_ == 0)
{
lean_ctor_set(v___x_1866_, 0, v_fst_1868_);
v___x_1875_ = v___x_1866_;
goto v_reusejp_1874_;
}
else
{
lean_object* v_reuseFailAlloc_1876_; 
v_reuseFailAlloc_1876_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1876_, 0, v_fst_1868_);
v___x_1875_ = v_reuseFailAlloc_1876_;
goto v_reusejp_1874_;
}
v_reusejp_1874_:
{
return v___x_1875_;
}
}
}
}
}
else
{
lean_object* v___x_1918_; lean_object* v___x_1920_; 
lean_dec(v___x_1848_);
v___x_1918_ = lean_box(0);
if (v_isShared_1853_ == 0)
{
lean_ctor_set(v___x_1852_, 0, v___x_1918_);
v___x_1920_ = v___x_1852_;
goto v_reusejp_1919_;
}
else
{
lean_object* v_reuseFailAlloc_1921_; 
v_reuseFailAlloc_1921_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1921_, 0, v___x_1918_);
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
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0___redArg___boxed(lean_object* v_next_1923_, lean_object* v_a_1924_, lean_object* v___y_1925_){
_start:
{
lean_object* v_res_1926_; 
v_res_1926_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0___redArg(v_next_1923_, v_a_1924_);
lean_dec(v_a_1924_);
lean_dec(v_next_1923_);
return v_res_1926_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2___redArg(lean_object* v_a_1927_, lean_object* v___y_1928_){
_start:
{
lean_object* v_fst_1930_; lean_object* v_snd_1931_; lean_object* v___x_1933_; uint8_t v_isShared_1934_; uint8_t v_isSharedCheck_1968_; 
v_fst_1930_ = lean_ctor_get(v_a_1927_, 0);
v_snd_1931_ = lean_ctor_get(v_a_1927_, 1);
v_isSharedCheck_1968_ = !lean_is_exclusive(v_a_1927_);
if (v_isSharedCheck_1968_ == 0)
{
v___x_1933_ = v_a_1927_;
v_isShared_1934_ = v_isSharedCheck_1968_;
goto v_resetjp_1932_;
}
else
{
lean_inc(v_snd_1931_);
lean_inc(v_fst_1930_);
lean_dec(v_a_1927_);
v___x_1933_ = lean_box(0);
v_isShared_1934_ = v_isSharedCheck_1968_;
goto v_resetjp_1932_;
}
v_resetjp_1932_:
{
lean_object* v_size_1940_; lean_object* v_pos_1941_; uint8_t v___x_1942_; 
v_size_1940_ = lean_ctor_get(v_fst_1930_, 3);
v_pos_1941_ = lean_ctor_get(v_fst_1930_, 9);
v___x_1942_ = lean_nat_dec_lt(v_snd_1931_, v_pos_1941_);
if (v___x_1942_ == 0)
{
goto v___jp_1935_;
}
else
{
lean_object* v___x_1943_; uint8_t v___x_1944_; 
v___x_1943_ = lean_unsigned_to_nat(0u);
v___x_1944_ = lean_nat_dec_lt(v___x_1943_, v_size_1940_);
if (v___x_1944_ == 0)
{
goto v___jp_1935_;
}
else
{
lean_object* v___x_1945_; 
lean_del_object(v___x_1933_);
v___x_1945_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0___redArg(v_snd_1931_, v___y_1928_);
if (lean_obj_tag(v___x_1945_) == 0)
{
lean_object* v_a_1946_; lean_object* v___x_1948_; uint8_t v_isShared_1949_; uint8_t v_isSharedCheck_1959_; 
v_a_1946_ = lean_ctor_get(v___x_1945_, 0);
v_isSharedCheck_1959_ = !lean_is_exclusive(v___x_1945_);
if (v_isSharedCheck_1959_ == 0)
{
v___x_1948_ = v___x_1945_;
v_isShared_1949_ = v_isSharedCheck_1959_;
goto v_resetjp_1947_;
}
else
{
lean_inc(v_a_1946_);
lean_dec(v___x_1945_);
v___x_1948_ = lean_box(0);
v_isShared_1949_ = v_isSharedCheck_1959_;
goto v_resetjp_1947_;
}
v_resetjp_1947_:
{
if (lean_obj_tag(v_a_1946_) == 0)
{
lean_object* v___x_1950_; lean_object* v___x_1952_; 
v___x_1950_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1950_, 0, v_fst_1930_);
lean_ctor_set(v___x_1950_, 1, v_snd_1931_);
if (v_isShared_1949_ == 0)
{
lean_ctor_set(v___x_1948_, 0, v___x_1950_);
v___x_1952_ = v___x_1948_;
goto v_reusejp_1951_;
}
else
{
lean_object* v_reuseFailAlloc_1953_; 
v_reuseFailAlloc_1953_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1953_, 0, v___x_1950_);
v___x_1952_ = v_reuseFailAlloc_1953_;
goto v_reusejp_1951_;
}
v_reusejp_1951_:
{
return v___x_1952_;
}
}
else
{
lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; 
lean_dec_ref_known(v_a_1946_, 1);
lean_del_object(v___x_1948_);
lean_dec(v_fst_1930_);
v___x_1954_ = lean_st_ref_get(v___y_1928_);
v___x_1955_ = lean_unsigned_to_nat(1u);
v___x_1956_ = lean_nat_add(v_snd_1931_, v___x_1955_);
lean_dec(v_snd_1931_);
v___x_1957_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1957_, 0, v___x_1954_);
lean_ctor_set(v___x_1957_, 1, v___x_1956_);
v_a_1927_ = v___x_1957_;
goto _start;
}
}
}
else
{
lean_object* v_a_1960_; lean_object* v___x_1962_; uint8_t v_isShared_1963_; uint8_t v_isSharedCheck_1967_; 
lean_dec(v_snd_1931_);
lean_dec(v_fst_1930_);
v_a_1960_ = lean_ctor_get(v___x_1945_, 0);
v_isSharedCheck_1967_ = !lean_is_exclusive(v___x_1945_);
if (v_isSharedCheck_1967_ == 0)
{
v___x_1962_ = v___x_1945_;
v_isShared_1963_ = v_isSharedCheck_1967_;
goto v_resetjp_1961_;
}
else
{
lean_inc(v_a_1960_);
lean_dec(v___x_1945_);
v___x_1962_ = lean_box(0);
v_isShared_1963_ = v_isSharedCheck_1967_;
goto v_resetjp_1961_;
}
v_resetjp_1961_:
{
lean_object* v___x_1965_; 
if (v_isShared_1963_ == 0)
{
v___x_1965_ = v___x_1962_;
goto v_reusejp_1964_;
}
else
{
lean_object* v_reuseFailAlloc_1966_; 
v_reuseFailAlloc_1966_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1966_, 0, v_a_1960_);
v___x_1965_ = v_reuseFailAlloc_1966_;
goto v_reusejp_1964_;
}
v_reusejp_1964_:
{
return v___x_1965_;
}
}
}
}
}
v___jp_1935_:
{
lean_object* v___x_1937_; 
if (v_isShared_1934_ == 0)
{
v___x_1937_ = v___x_1933_;
goto v_reusejp_1936_;
}
else
{
lean_object* v_reuseFailAlloc_1939_; 
v_reuseFailAlloc_1939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1939_, 0, v_fst_1930_);
lean_ctor_set(v_reuseFailAlloc_1939_, 1, v_snd_1931_);
v___x_1937_ = v_reuseFailAlloc_1939_;
goto v_reusejp_1936_;
}
v_reusejp_1936_:
{
lean_object* v___x_1938_; 
v___x_1938_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1938_, 0, v___x_1937_);
return v___x_1938_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2___redArg___boxed(lean_object* v_a_1969_, lean_object* v___y_1970_, lean_object* v___y_1971_){
_start:
{
lean_object* v_res_1972_; 
v_res_1972_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2___redArg(v_a_1969_, v___y_1970_);
lean_dec(v___y_1970_);
return v_res_1972_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(lean_object* v_t_1973_, lean_object* v_k_1974_){
_start:
{
if (lean_obj_tag(v_t_1973_) == 0)
{
lean_object* v_k_1975_; lean_object* v_v_1976_; lean_object* v_l_1977_; lean_object* v_r_1978_; uint8_t v___x_1979_; 
v_k_1975_ = lean_ctor_get(v_t_1973_, 1);
v_v_1976_ = lean_ctor_get(v_t_1973_, 2);
v_l_1977_ = lean_ctor_get(v_t_1973_, 3);
v_r_1978_ = lean_ctor_get(v_t_1973_, 4);
v___x_1979_ = lean_nat_dec_lt(v_k_1974_, v_k_1975_);
if (v___x_1979_ == 0)
{
uint8_t v___x_1980_; 
v___x_1980_ = lean_nat_dec_eq(v_k_1974_, v_k_1975_);
if (v___x_1980_ == 0)
{
v_t_1973_ = v_r_1978_;
goto _start;
}
else
{
lean_object* v___x_1982_; 
lean_inc(v_v_1976_);
v___x_1982_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1982_, 0, v_v_1976_);
return v___x_1982_;
}
}
else
{
v_t_1973_ = v_l_1977_;
goto _start;
}
}
else
{
lean_object* v___x_1984_; 
v___x_1984_ = lean_box(0);
return v___x_1984_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg___boxed(lean_object* v_t_1985_, lean_object* v_k_1986_){
_start:
{
lean_object* v_res_1987_; 
v_res_1987_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(v_t_1985_, v_k_1986_);
lean_dec(v_k_1986_);
lean_dec(v_t_1985_);
return v_res_1987_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___redArg(lean_object* v_k_1988_, lean_object* v_t_1989_){
_start:
{
if (lean_obj_tag(v_t_1989_) == 0)
{
lean_object* v_k_1990_; lean_object* v_v_1991_; lean_object* v_l_1992_; lean_object* v_r_1993_; lean_object* v___x_1995_; uint8_t v_isShared_1996_; uint8_t v_isSharedCheck_2648_; 
v_k_1990_ = lean_ctor_get(v_t_1989_, 1);
v_v_1991_ = lean_ctor_get(v_t_1989_, 2);
v_l_1992_ = lean_ctor_get(v_t_1989_, 3);
v_r_1993_ = lean_ctor_get(v_t_1989_, 4);
v_isSharedCheck_2648_ = !lean_is_exclusive(v_t_1989_);
if (v_isSharedCheck_2648_ == 0)
{
lean_object* v_unused_2649_; 
v_unused_2649_ = lean_ctor_get(v_t_1989_, 0);
lean_dec(v_unused_2649_);
v___x_1995_ = v_t_1989_;
v_isShared_1996_ = v_isSharedCheck_2648_;
goto v_resetjp_1994_;
}
else
{
lean_inc(v_r_1993_);
lean_inc(v_l_1992_);
lean_inc(v_v_1991_);
lean_inc(v_k_1990_);
lean_dec(v_t_1989_);
v___x_1995_ = lean_box(0);
v_isShared_1996_ = v_isSharedCheck_2648_;
goto v_resetjp_1994_;
}
v_resetjp_1994_:
{
uint8_t v___x_1997_; 
v___x_1997_ = lean_nat_dec_lt(v_k_1988_, v_k_1990_);
if (v___x_1997_ == 0)
{
uint8_t v___x_1998_; 
v___x_1998_ = lean_nat_dec_eq(v_k_1988_, v_k_1990_);
if (v___x_1998_ == 0)
{
lean_object* v_impl_1999_; lean_object* v___x_2000_; 
v_impl_1999_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___redArg(v_k_1988_, v_r_1993_);
v___x_2000_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_1999_) == 0)
{
if (lean_obj_tag(v_l_1992_) == 0)
{
lean_object* v_size_2001_; lean_object* v_size_2002_; lean_object* v_k_2003_; lean_object* v_v_2004_; lean_object* v_l_2005_; lean_object* v_r_2006_; lean_object* v___x_2007_; lean_object* v___x_2008_; uint8_t v___x_2009_; 
v_size_2001_ = lean_ctor_get(v_impl_1999_, 0);
v_size_2002_ = lean_ctor_get(v_l_1992_, 0);
v_k_2003_ = lean_ctor_get(v_l_1992_, 1);
v_v_2004_ = lean_ctor_get(v_l_1992_, 2);
v_l_2005_ = lean_ctor_get(v_l_1992_, 3);
v_r_2006_ = lean_ctor_get(v_l_1992_, 4);
lean_inc(v_r_2006_);
v___x_2007_ = lean_unsigned_to_nat(3u);
v___x_2008_ = lean_nat_mul(v___x_2007_, v_size_2001_);
v___x_2009_ = lean_nat_dec_lt(v___x_2008_, v_size_2002_);
lean_dec(v___x_2008_);
if (v___x_2009_ == 0)
{
lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2013_; 
lean_dec(v_r_2006_);
v___x_2010_ = lean_nat_add(v___x_2000_, v_size_2002_);
v___x_2011_ = lean_nat_add(v___x_2010_, v_size_2001_);
lean_dec(v___x_2010_);
if (v_isShared_1996_ == 0)
{
lean_ctor_set(v___x_1995_, 4, v_impl_1999_);
lean_ctor_set(v___x_1995_, 0, v___x_2011_);
v___x_2013_ = v___x_1995_;
goto v_reusejp_2012_;
}
else
{
lean_object* v_reuseFailAlloc_2014_; 
v_reuseFailAlloc_2014_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2014_, 0, v___x_2011_);
lean_ctor_set(v_reuseFailAlloc_2014_, 1, v_k_1990_);
lean_ctor_set(v_reuseFailAlloc_2014_, 2, v_v_1991_);
lean_ctor_set(v_reuseFailAlloc_2014_, 3, v_l_1992_);
lean_ctor_set(v_reuseFailAlloc_2014_, 4, v_impl_1999_);
v___x_2013_ = v_reuseFailAlloc_2014_;
goto v_reusejp_2012_;
}
v_reusejp_2012_:
{
return v___x_2013_;
}
}
else
{
lean_object* v___x_2016_; uint8_t v_isShared_2017_; uint8_t v_isSharedCheck_2080_; 
lean_inc(v_l_2005_);
lean_inc(v_v_2004_);
lean_inc(v_k_2003_);
lean_inc(v_size_2002_);
v_isSharedCheck_2080_ = !lean_is_exclusive(v_l_1992_);
if (v_isSharedCheck_2080_ == 0)
{
lean_object* v_unused_2081_; lean_object* v_unused_2082_; lean_object* v_unused_2083_; lean_object* v_unused_2084_; lean_object* v_unused_2085_; 
v_unused_2081_ = lean_ctor_get(v_l_1992_, 4);
lean_dec(v_unused_2081_);
v_unused_2082_ = lean_ctor_get(v_l_1992_, 3);
lean_dec(v_unused_2082_);
v_unused_2083_ = lean_ctor_get(v_l_1992_, 2);
lean_dec(v_unused_2083_);
v_unused_2084_ = lean_ctor_get(v_l_1992_, 1);
lean_dec(v_unused_2084_);
v_unused_2085_ = lean_ctor_get(v_l_1992_, 0);
lean_dec(v_unused_2085_);
v___x_2016_ = v_l_1992_;
v_isShared_2017_ = v_isSharedCheck_2080_;
goto v_resetjp_2015_;
}
else
{
lean_dec(v_l_1992_);
v___x_2016_ = lean_box(0);
v_isShared_2017_ = v_isSharedCheck_2080_;
goto v_resetjp_2015_;
}
v_resetjp_2015_:
{
lean_object* v_size_2018_; lean_object* v_size_2019_; lean_object* v_k_2020_; lean_object* v_v_2021_; lean_object* v_l_2022_; lean_object* v_r_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; uint8_t v___x_2026_; 
v_size_2018_ = lean_ctor_get(v_l_2005_, 0);
v_size_2019_ = lean_ctor_get(v_r_2006_, 0);
v_k_2020_ = lean_ctor_get(v_r_2006_, 1);
v_v_2021_ = lean_ctor_get(v_r_2006_, 2);
v_l_2022_ = lean_ctor_get(v_r_2006_, 3);
v_r_2023_ = lean_ctor_get(v_r_2006_, 4);
v___x_2024_ = lean_unsigned_to_nat(2u);
v___x_2025_ = lean_nat_mul(v___x_2024_, v_size_2018_);
v___x_2026_ = lean_nat_dec_lt(v_size_2019_, v___x_2025_);
lean_dec(v___x_2025_);
if (v___x_2026_ == 0)
{
lean_object* v___x_2028_; uint8_t v_isShared_2029_; uint8_t v_isSharedCheck_2055_; 
lean_inc(v_r_2023_);
lean_inc(v_l_2022_);
lean_inc(v_v_2021_);
lean_inc(v_k_2020_);
v_isSharedCheck_2055_ = !lean_is_exclusive(v_r_2006_);
if (v_isSharedCheck_2055_ == 0)
{
lean_object* v_unused_2056_; lean_object* v_unused_2057_; lean_object* v_unused_2058_; lean_object* v_unused_2059_; lean_object* v_unused_2060_; 
v_unused_2056_ = lean_ctor_get(v_r_2006_, 4);
lean_dec(v_unused_2056_);
v_unused_2057_ = lean_ctor_get(v_r_2006_, 3);
lean_dec(v_unused_2057_);
v_unused_2058_ = lean_ctor_get(v_r_2006_, 2);
lean_dec(v_unused_2058_);
v_unused_2059_ = lean_ctor_get(v_r_2006_, 1);
lean_dec(v_unused_2059_);
v_unused_2060_ = lean_ctor_get(v_r_2006_, 0);
lean_dec(v_unused_2060_);
v___x_2028_ = v_r_2006_;
v_isShared_2029_ = v_isSharedCheck_2055_;
goto v_resetjp_2027_;
}
else
{
lean_dec(v_r_2006_);
v___x_2028_ = lean_box(0);
v_isShared_2029_ = v_isSharedCheck_2055_;
goto v_resetjp_2027_;
}
v_resetjp_2027_:
{
lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___y_2033_; lean_object* v___y_2034_; lean_object* v___y_2035_; lean_object* v___x_2043_; lean_object* v___y_2045_; 
v___x_2030_ = lean_nat_add(v___x_2000_, v_size_2002_);
lean_dec(v_size_2002_);
v___x_2031_ = lean_nat_add(v___x_2030_, v_size_2001_);
lean_dec(v___x_2030_);
v___x_2043_ = lean_nat_add(v___x_2000_, v_size_2018_);
if (lean_obj_tag(v_l_2022_) == 0)
{
lean_object* v_size_2053_; 
v_size_2053_ = lean_ctor_get(v_l_2022_, 0);
lean_inc(v_size_2053_);
v___y_2045_ = v_size_2053_;
goto v___jp_2044_;
}
else
{
lean_object* v___x_2054_; 
v___x_2054_ = lean_unsigned_to_nat(0u);
v___y_2045_ = v___x_2054_;
goto v___jp_2044_;
}
v___jp_2032_:
{
lean_object* v___x_2036_; lean_object* v___x_2038_; 
v___x_2036_ = lean_nat_add(v___y_2034_, v___y_2035_);
lean_dec(v___y_2035_);
lean_dec(v___y_2034_);
if (v_isShared_2029_ == 0)
{
lean_ctor_set(v___x_2028_, 4, v_impl_1999_);
lean_ctor_set(v___x_2028_, 3, v_r_2023_);
lean_ctor_set(v___x_2028_, 2, v_v_1991_);
lean_ctor_set(v___x_2028_, 1, v_k_1990_);
lean_ctor_set(v___x_2028_, 0, v___x_2036_);
v___x_2038_ = v___x_2028_;
goto v_reusejp_2037_;
}
else
{
lean_object* v_reuseFailAlloc_2042_; 
v_reuseFailAlloc_2042_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2042_, 0, v___x_2036_);
lean_ctor_set(v_reuseFailAlloc_2042_, 1, v_k_1990_);
lean_ctor_set(v_reuseFailAlloc_2042_, 2, v_v_1991_);
lean_ctor_set(v_reuseFailAlloc_2042_, 3, v_r_2023_);
lean_ctor_set(v_reuseFailAlloc_2042_, 4, v_impl_1999_);
v___x_2038_ = v_reuseFailAlloc_2042_;
goto v_reusejp_2037_;
}
v_reusejp_2037_:
{
lean_object* v___x_2040_; 
if (v_isShared_2017_ == 0)
{
lean_ctor_set(v___x_2016_, 4, v___x_2038_);
lean_ctor_set(v___x_2016_, 3, v___y_2033_);
lean_ctor_set(v___x_2016_, 2, v_v_2021_);
lean_ctor_set(v___x_2016_, 1, v_k_2020_);
lean_ctor_set(v___x_2016_, 0, v___x_2031_);
v___x_2040_ = v___x_2016_;
goto v_reusejp_2039_;
}
else
{
lean_object* v_reuseFailAlloc_2041_; 
v_reuseFailAlloc_2041_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2041_, 0, v___x_2031_);
lean_ctor_set(v_reuseFailAlloc_2041_, 1, v_k_2020_);
lean_ctor_set(v_reuseFailAlloc_2041_, 2, v_v_2021_);
lean_ctor_set(v_reuseFailAlloc_2041_, 3, v___y_2033_);
lean_ctor_set(v_reuseFailAlloc_2041_, 4, v___x_2038_);
v___x_2040_ = v_reuseFailAlloc_2041_;
goto v_reusejp_2039_;
}
v_reusejp_2039_:
{
return v___x_2040_;
}
}
}
v___jp_2044_:
{
lean_object* v___x_2046_; lean_object* v___x_2048_; 
v___x_2046_ = lean_nat_add(v___x_2043_, v___y_2045_);
lean_dec(v___y_2045_);
lean_dec(v___x_2043_);
if (v_isShared_1996_ == 0)
{
lean_ctor_set(v___x_1995_, 4, v_l_2022_);
lean_ctor_set(v___x_1995_, 3, v_l_2005_);
lean_ctor_set(v___x_1995_, 2, v_v_2004_);
lean_ctor_set(v___x_1995_, 1, v_k_2003_);
lean_ctor_set(v___x_1995_, 0, v___x_2046_);
v___x_2048_ = v___x_1995_;
goto v_reusejp_2047_;
}
else
{
lean_object* v_reuseFailAlloc_2052_; 
v_reuseFailAlloc_2052_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2052_, 0, v___x_2046_);
lean_ctor_set(v_reuseFailAlloc_2052_, 1, v_k_2003_);
lean_ctor_set(v_reuseFailAlloc_2052_, 2, v_v_2004_);
lean_ctor_set(v_reuseFailAlloc_2052_, 3, v_l_2005_);
lean_ctor_set(v_reuseFailAlloc_2052_, 4, v_l_2022_);
v___x_2048_ = v_reuseFailAlloc_2052_;
goto v_reusejp_2047_;
}
v_reusejp_2047_:
{
lean_object* v___x_2049_; 
v___x_2049_ = lean_nat_add(v___x_2000_, v_size_2001_);
if (lean_obj_tag(v_r_2023_) == 0)
{
lean_object* v_size_2050_; 
v_size_2050_ = lean_ctor_get(v_r_2023_, 0);
lean_inc(v_size_2050_);
v___y_2033_ = v___x_2048_;
v___y_2034_ = v___x_2049_;
v___y_2035_ = v_size_2050_;
goto v___jp_2032_;
}
else
{
lean_object* v___x_2051_; 
v___x_2051_ = lean_unsigned_to_nat(0u);
v___y_2033_ = v___x_2048_;
v___y_2034_ = v___x_2049_;
v___y_2035_ = v___x_2051_;
goto v___jp_2032_;
}
}
}
}
}
else
{
lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2066_; 
lean_del_object(v___x_1995_);
v___x_2061_ = lean_nat_add(v___x_2000_, v_size_2002_);
lean_dec(v_size_2002_);
v___x_2062_ = lean_nat_add(v___x_2061_, v_size_2001_);
lean_dec(v___x_2061_);
v___x_2063_ = lean_nat_add(v___x_2000_, v_size_2001_);
v___x_2064_ = lean_nat_add(v___x_2063_, v_size_2019_);
lean_dec(v___x_2063_);
lean_inc_ref(v_impl_1999_);
if (v_isShared_2017_ == 0)
{
lean_ctor_set(v___x_2016_, 4, v_impl_1999_);
lean_ctor_set(v___x_2016_, 3, v_r_2006_);
lean_ctor_set(v___x_2016_, 2, v_v_1991_);
lean_ctor_set(v___x_2016_, 1, v_k_1990_);
lean_ctor_set(v___x_2016_, 0, v___x_2064_);
v___x_2066_ = v___x_2016_;
goto v_reusejp_2065_;
}
else
{
lean_object* v_reuseFailAlloc_2079_; 
v_reuseFailAlloc_2079_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2079_, 0, v___x_2064_);
lean_ctor_set(v_reuseFailAlloc_2079_, 1, v_k_1990_);
lean_ctor_set(v_reuseFailAlloc_2079_, 2, v_v_1991_);
lean_ctor_set(v_reuseFailAlloc_2079_, 3, v_r_2006_);
lean_ctor_set(v_reuseFailAlloc_2079_, 4, v_impl_1999_);
v___x_2066_ = v_reuseFailAlloc_2079_;
goto v_reusejp_2065_;
}
v_reusejp_2065_:
{
lean_object* v___x_2068_; uint8_t v_isShared_2069_; uint8_t v_isSharedCheck_2073_; 
v_isSharedCheck_2073_ = !lean_is_exclusive(v_impl_1999_);
if (v_isSharedCheck_2073_ == 0)
{
lean_object* v_unused_2074_; lean_object* v_unused_2075_; lean_object* v_unused_2076_; lean_object* v_unused_2077_; lean_object* v_unused_2078_; 
v_unused_2074_ = lean_ctor_get(v_impl_1999_, 4);
lean_dec(v_unused_2074_);
v_unused_2075_ = lean_ctor_get(v_impl_1999_, 3);
lean_dec(v_unused_2075_);
v_unused_2076_ = lean_ctor_get(v_impl_1999_, 2);
lean_dec(v_unused_2076_);
v_unused_2077_ = lean_ctor_get(v_impl_1999_, 1);
lean_dec(v_unused_2077_);
v_unused_2078_ = lean_ctor_get(v_impl_1999_, 0);
lean_dec(v_unused_2078_);
v___x_2068_ = v_impl_1999_;
v_isShared_2069_ = v_isSharedCheck_2073_;
goto v_resetjp_2067_;
}
else
{
lean_dec(v_impl_1999_);
v___x_2068_ = lean_box(0);
v_isShared_2069_ = v_isSharedCheck_2073_;
goto v_resetjp_2067_;
}
v_resetjp_2067_:
{
lean_object* v___x_2071_; 
if (v_isShared_2069_ == 0)
{
lean_ctor_set(v___x_2068_, 4, v___x_2066_);
lean_ctor_set(v___x_2068_, 3, v_l_2005_);
lean_ctor_set(v___x_2068_, 2, v_v_2004_);
lean_ctor_set(v___x_2068_, 1, v_k_2003_);
lean_ctor_set(v___x_2068_, 0, v___x_2062_);
v___x_2071_ = v___x_2068_;
goto v_reusejp_2070_;
}
else
{
lean_object* v_reuseFailAlloc_2072_; 
v_reuseFailAlloc_2072_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2072_, 0, v___x_2062_);
lean_ctor_set(v_reuseFailAlloc_2072_, 1, v_k_2003_);
lean_ctor_set(v_reuseFailAlloc_2072_, 2, v_v_2004_);
lean_ctor_set(v_reuseFailAlloc_2072_, 3, v_l_2005_);
lean_ctor_set(v_reuseFailAlloc_2072_, 4, v___x_2066_);
v___x_2071_ = v_reuseFailAlloc_2072_;
goto v_reusejp_2070_;
}
v_reusejp_2070_:
{
return v___x_2071_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_2086_; lean_object* v___x_2087_; lean_object* v___x_2089_; 
v_size_2086_ = lean_ctor_get(v_impl_1999_, 0);
v___x_2087_ = lean_nat_add(v___x_2000_, v_size_2086_);
if (v_isShared_1996_ == 0)
{
lean_ctor_set(v___x_1995_, 4, v_impl_1999_);
lean_ctor_set(v___x_1995_, 0, v___x_2087_);
v___x_2089_ = v___x_1995_;
goto v_reusejp_2088_;
}
else
{
lean_object* v_reuseFailAlloc_2090_; 
v_reuseFailAlloc_2090_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2090_, 0, v___x_2087_);
lean_ctor_set(v_reuseFailAlloc_2090_, 1, v_k_1990_);
lean_ctor_set(v_reuseFailAlloc_2090_, 2, v_v_1991_);
lean_ctor_set(v_reuseFailAlloc_2090_, 3, v_l_1992_);
lean_ctor_set(v_reuseFailAlloc_2090_, 4, v_impl_1999_);
v___x_2089_ = v_reuseFailAlloc_2090_;
goto v_reusejp_2088_;
}
v_reusejp_2088_:
{
return v___x_2089_;
}
}
}
else
{
if (lean_obj_tag(v_l_1992_) == 0)
{
lean_object* v_l_2091_; 
v_l_2091_ = lean_ctor_get(v_l_1992_, 3);
if (lean_obj_tag(v_l_2091_) == 0)
{
lean_object* v_r_2092_; 
lean_inc_ref(v_l_2091_);
v_r_2092_ = lean_ctor_get(v_l_1992_, 4);
lean_inc(v_r_2092_);
if (lean_obj_tag(v_r_2092_) == 0)
{
lean_object* v_size_2093_; lean_object* v_k_2094_; lean_object* v_v_2095_; lean_object* v___x_2097_; uint8_t v_isShared_2098_; uint8_t v_isSharedCheck_2108_; 
v_size_2093_ = lean_ctor_get(v_l_1992_, 0);
v_k_2094_ = lean_ctor_get(v_l_1992_, 1);
v_v_2095_ = lean_ctor_get(v_l_1992_, 2);
v_isSharedCheck_2108_ = !lean_is_exclusive(v_l_1992_);
if (v_isSharedCheck_2108_ == 0)
{
lean_object* v_unused_2109_; lean_object* v_unused_2110_; 
v_unused_2109_ = lean_ctor_get(v_l_1992_, 4);
lean_dec(v_unused_2109_);
v_unused_2110_ = lean_ctor_get(v_l_1992_, 3);
lean_dec(v_unused_2110_);
v___x_2097_ = v_l_1992_;
v_isShared_2098_ = v_isSharedCheck_2108_;
goto v_resetjp_2096_;
}
else
{
lean_inc(v_v_2095_);
lean_inc(v_k_2094_);
lean_inc(v_size_2093_);
lean_dec(v_l_1992_);
v___x_2097_ = lean_box(0);
v_isShared_2098_ = v_isSharedCheck_2108_;
goto v_resetjp_2096_;
}
v_resetjp_2096_:
{
lean_object* v_size_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v___x_2103_; 
v_size_2099_ = lean_ctor_get(v_r_2092_, 0);
v___x_2100_ = lean_nat_add(v___x_2000_, v_size_2093_);
lean_dec(v_size_2093_);
v___x_2101_ = lean_nat_add(v___x_2000_, v_size_2099_);
if (v_isShared_2098_ == 0)
{
lean_ctor_set(v___x_2097_, 4, v_impl_1999_);
lean_ctor_set(v___x_2097_, 3, v_r_2092_);
lean_ctor_set(v___x_2097_, 2, v_v_1991_);
lean_ctor_set(v___x_2097_, 1, v_k_1990_);
lean_ctor_set(v___x_2097_, 0, v___x_2101_);
v___x_2103_ = v___x_2097_;
goto v_reusejp_2102_;
}
else
{
lean_object* v_reuseFailAlloc_2107_; 
v_reuseFailAlloc_2107_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2107_, 0, v___x_2101_);
lean_ctor_set(v_reuseFailAlloc_2107_, 1, v_k_1990_);
lean_ctor_set(v_reuseFailAlloc_2107_, 2, v_v_1991_);
lean_ctor_set(v_reuseFailAlloc_2107_, 3, v_r_2092_);
lean_ctor_set(v_reuseFailAlloc_2107_, 4, v_impl_1999_);
v___x_2103_ = v_reuseFailAlloc_2107_;
goto v_reusejp_2102_;
}
v_reusejp_2102_:
{
lean_object* v___x_2105_; 
if (v_isShared_1996_ == 0)
{
lean_ctor_set(v___x_1995_, 4, v___x_2103_);
lean_ctor_set(v___x_1995_, 3, v_l_2091_);
lean_ctor_set(v___x_1995_, 2, v_v_2095_);
lean_ctor_set(v___x_1995_, 1, v_k_2094_);
lean_ctor_set(v___x_1995_, 0, v___x_2100_);
v___x_2105_ = v___x_1995_;
goto v_reusejp_2104_;
}
else
{
lean_object* v_reuseFailAlloc_2106_; 
v_reuseFailAlloc_2106_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2106_, 0, v___x_2100_);
lean_ctor_set(v_reuseFailAlloc_2106_, 1, v_k_2094_);
lean_ctor_set(v_reuseFailAlloc_2106_, 2, v_v_2095_);
lean_ctor_set(v_reuseFailAlloc_2106_, 3, v_l_2091_);
lean_ctor_set(v_reuseFailAlloc_2106_, 4, v___x_2103_);
v___x_2105_ = v_reuseFailAlloc_2106_;
goto v_reusejp_2104_;
}
v_reusejp_2104_:
{
return v___x_2105_;
}
}
}
}
else
{
lean_object* v_k_2111_; lean_object* v_v_2112_; lean_object* v___x_2114_; uint8_t v_isShared_2115_; uint8_t v_isSharedCheck_2123_; 
v_k_2111_ = lean_ctor_get(v_l_1992_, 1);
v_v_2112_ = lean_ctor_get(v_l_1992_, 2);
v_isSharedCheck_2123_ = !lean_is_exclusive(v_l_1992_);
if (v_isSharedCheck_2123_ == 0)
{
lean_object* v_unused_2124_; lean_object* v_unused_2125_; lean_object* v_unused_2126_; 
v_unused_2124_ = lean_ctor_get(v_l_1992_, 4);
lean_dec(v_unused_2124_);
v_unused_2125_ = lean_ctor_get(v_l_1992_, 3);
lean_dec(v_unused_2125_);
v_unused_2126_ = lean_ctor_get(v_l_1992_, 0);
lean_dec(v_unused_2126_);
v___x_2114_ = v_l_1992_;
v_isShared_2115_ = v_isSharedCheck_2123_;
goto v_resetjp_2113_;
}
else
{
lean_inc(v_v_2112_);
lean_inc(v_k_2111_);
lean_dec(v_l_1992_);
v___x_2114_ = lean_box(0);
v_isShared_2115_ = v_isSharedCheck_2123_;
goto v_resetjp_2113_;
}
v_resetjp_2113_:
{
lean_object* v___x_2116_; lean_object* v___x_2118_; 
v___x_2116_ = lean_unsigned_to_nat(3u);
if (v_isShared_2115_ == 0)
{
lean_ctor_set(v___x_2114_, 3, v_r_2092_);
lean_ctor_set(v___x_2114_, 2, v_v_1991_);
lean_ctor_set(v___x_2114_, 1, v_k_1990_);
lean_ctor_set(v___x_2114_, 0, v___x_2000_);
v___x_2118_ = v___x_2114_;
goto v_reusejp_2117_;
}
else
{
lean_object* v_reuseFailAlloc_2122_; 
v_reuseFailAlloc_2122_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2122_, 0, v___x_2000_);
lean_ctor_set(v_reuseFailAlloc_2122_, 1, v_k_1990_);
lean_ctor_set(v_reuseFailAlloc_2122_, 2, v_v_1991_);
lean_ctor_set(v_reuseFailAlloc_2122_, 3, v_r_2092_);
lean_ctor_set(v_reuseFailAlloc_2122_, 4, v_r_2092_);
v___x_2118_ = v_reuseFailAlloc_2122_;
goto v_reusejp_2117_;
}
v_reusejp_2117_:
{
lean_object* v___x_2120_; 
if (v_isShared_1996_ == 0)
{
lean_ctor_set(v___x_1995_, 4, v___x_2118_);
lean_ctor_set(v___x_1995_, 3, v_l_2091_);
lean_ctor_set(v___x_1995_, 2, v_v_2112_);
lean_ctor_set(v___x_1995_, 1, v_k_2111_);
lean_ctor_set(v___x_1995_, 0, v___x_2116_);
v___x_2120_ = v___x_1995_;
goto v_reusejp_2119_;
}
else
{
lean_object* v_reuseFailAlloc_2121_; 
v_reuseFailAlloc_2121_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2121_, 0, v___x_2116_);
lean_ctor_set(v_reuseFailAlloc_2121_, 1, v_k_2111_);
lean_ctor_set(v_reuseFailAlloc_2121_, 2, v_v_2112_);
lean_ctor_set(v_reuseFailAlloc_2121_, 3, v_l_2091_);
lean_ctor_set(v_reuseFailAlloc_2121_, 4, v___x_2118_);
v___x_2120_ = v_reuseFailAlloc_2121_;
goto v_reusejp_2119_;
}
v_reusejp_2119_:
{
return v___x_2120_;
}
}
}
}
}
else
{
lean_object* v_r_2127_; 
v_r_2127_ = lean_ctor_get(v_l_1992_, 4);
lean_inc(v_r_2127_);
if (lean_obj_tag(v_r_2127_) == 0)
{
lean_object* v_k_2128_; lean_object* v_v_2129_; lean_object* v___x_2131_; uint8_t v_isShared_2132_; uint8_t v_isSharedCheck_2152_; 
lean_inc(v_l_2091_);
v_k_2128_ = lean_ctor_get(v_l_1992_, 1);
v_v_2129_ = lean_ctor_get(v_l_1992_, 2);
v_isSharedCheck_2152_ = !lean_is_exclusive(v_l_1992_);
if (v_isSharedCheck_2152_ == 0)
{
lean_object* v_unused_2153_; lean_object* v_unused_2154_; lean_object* v_unused_2155_; 
v_unused_2153_ = lean_ctor_get(v_l_1992_, 4);
lean_dec(v_unused_2153_);
v_unused_2154_ = lean_ctor_get(v_l_1992_, 3);
lean_dec(v_unused_2154_);
v_unused_2155_ = lean_ctor_get(v_l_1992_, 0);
lean_dec(v_unused_2155_);
v___x_2131_ = v_l_1992_;
v_isShared_2132_ = v_isSharedCheck_2152_;
goto v_resetjp_2130_;
}
else
{
lean_inc(v_v_2129_);
lean_inc(v_k_2128_);
lean_dec(v_l_1992_);
v___x_2131_ = lean_box(0);
v_isShared_2132_ = v_isSharedCheck_2152_;
goto v_resetjp_2130_;
}
v_resetjp_2130_:
{
lean_object* v_k_2133_; lean_object* v_v_2134_; lean_object* v___x_2136_; uint8_t v_isShared_2137_; uint8_t v_isSharedCheck_2148_; 
v_k_2133_ = lean_ctor_get(v_r_2127_, 1);
v_v_2134_ = lean_ctor_get(v_r_2127_, 2);
v_isSharedCheck_2148_ = !lean_is_exclusive(v_r_2127_);
if (v_isSharedCheck_2148_ == 0)
{
lean_object* v_unused_2149_; lean_object* v_unused_2150_; lean_object* v_unused_2151_; 
v_unused_2149_ = lean_ctor_get(v_r_2127_, 4);
lean_dec(v_unused_2149_);
v_unused_2150_ = lean_ctor_get(v_r_2127_, 3);
lean_dec(v_unused_2150_);
v_unused_2151_ = lean_ctor_get(v_r_2127_, 0);
lean_dec(v_unused_2151_);
v___x_2136_ = v_r_2127_;
v_isShared_2137_ = v_isSharedCheck_2148_;
goto v_resetjp_2135_;
}
else
{
lean_inc(v_v_2134_);
lean_inc(v_k_2133_);
lean_dec(v_r_2127_);
v___x_2136_ = lean_box(0);
v_isShared_2137_ = v_isSharedCheck_2148_;
goto v_resetjp_2135_;
}
v_resetjp_2135_:
{
lean_object* v___x_2138_; lean_object* v___x_2140_; 
v___x_2138_ = lean_unsigned_to_nat(3u);
if (v_isShared_2137_ == 0)
{
lean_ctor_set(v___x_2136_, 4, v_l_2091_);
lean_ctor_set(v___x_2136_, 3, v_l_2091_);
lean_ctor_set(v___x_2136_, 2, v_v_2129_);
lean_ctor_set(v___x_2136_, 1, v_k_2128_);
lean_ctor_set(v___x_2136_, 0, v___x_2000_);
v___x_2140_ = v___x_2136_;
goto v_reusejp_2139_;
}
else
{
lean_object* v_reuseFailAlloc_2147_; 
v_reuseFailAlloc_2147_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2147_, 0, v___x_2000_);
lean_ctor_set(v_reuseFailAlloc_2147_, 1, v_k_2128_);
lean_ctor_set(v_reuseFailAlloc_2147_, 2, v_v_2129_);
lean_ctor_set(v_reuseFailAlloc_2147_, 3, v_l_2091_);
lean_ctor_set(v_reuseFailAlloc_2147_, 4, v_l_2091_);
v___x_2140_ = v_reuseFailAlloc_2147_;
goto v_reusejp_2139_;
}
v_reusejp_2139_:
{
lean_object* v___x_2142_; 
if (v_isShared_2132_ == 0)
{
lean_ctor_set(v___x_2131_, 4, v_l_2091_);
lean_ctor_set(v___x_2131_, 2, v_v_1991_);
lean_ctor_set(v___x_2131_, 1, v_k_1990_);
lean_ctor_set(v___x_2131_, 0, v___x_2000_);
v___x_2142_ = v___x_2131_;
goto v_reusejp_2141_;
}
else
{
lean_object* v_reuseFailAlloc_2146_; 
v_reuseFailAlloc_2146_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2146_, 0, v___x_2000_);
lean_ctor_set(v_reuseFailAlloc_2146_, 1, v_k_1990_);
lean_ctor_set(v_reuseFailAlloc_2146_, 2, v_v_1991_);
lean_ctor_set(v_reuseFailAlloc_2146_, 3, v_l_2091_);
lean_ctor_set(v_reuseFailAlloc_2146_, 4, v_l_2091_);
v___x_2142_ = v_reuseFailAlloc_2146_;
goto v_reusejp_2141_;
}
v_reusejp_2141_:
{
lean_object* v___x_2144_; 
if (v_isShared_1996_ == 0)
{
lean_ctor_set(v___x_1995_, 4, v___x_2142_);
lean_ctor_set(v___x_1995_, 3, v___x_2140_);
lean_ctor_set(v___x_1995_, 2, v_v_2134_);
lean_ctor_set(v___x_1995_, 1, v_k_2133_);
lean_ctor_set(v___x_1995_, 0, v___x_2138_);
v___x_2144_ = v___x_1995_;
goto v_reusejp_2143_;
}
else
{
lean_object* v_reuseFailAlloc_2145_; 
v_reuseFailAlloc_2145_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2145_, 0, v___x_2138_);
lean_ctor_set(v_reuseFailAlloc_2145_, 1, v_k_2133_);
lean_ctor_set(v_reuseFailAlloc_2145_, 2, v_v_2134_);
lean_ctor_set(v_reuseFailAlloc_2145_, 3, v___x_2140_);
lean_ctor_set(v_reuseFailAlloc_2145_, 4, v___x_2142_);
v___x_2144_ = v_reuseFailAlloc_2145_;
goto v_reusejp_2143_;
}
v_reusejp_2143_:
{
return v___x_2144_;
}
}
}
}
}
}
else
{
lean_object* v___x_2156_; lean_object* v___x_2158_; 
v___x_2156_ = lean_unsigned_to_nat(2u);
if (v_isShared_1996_ == 0)
{
lean_ctor_set(v___x_1995_, 4, v_r_2127_);
lean_ctor_set(v___x_1995_, 0, v___x_2156_);
v___x_2158_ = v___x_1995_;
goto v_reusejp_2157_;
}
else
{
lean_object* v_reuseFailAlloc_2159_; 
v_reuseFailAlloc_2159_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2159_, 0, v___x_2156_);
lean_ctor_set(v_reuseFailAlloc_2159_, 1, v_k_1990_);
lean_ctor_set(v_reuseFailAlloc_2159_, 2, v_v_1991_);
lean_ctor_set(v_reuseFailAlloc_2159_, 3, v_l_1992_);
lean_ctor_set(v_reuseFailAlloc_2159_, 4, v_r_2127_);
v___x_2158_ = v_reuseFailAlloc_2159_;
goto v_reusejp_2157_;
}
v_reusejp_2157_:
{
return v___x_2158_;
}
}
}
}
else
{
lean_object* v___x_2161_; 
if (v_isShared_1996_ == 0)
{
lean_ctor_set(v___x_1995_, 4, v_l_1992_);
lean_ctor_set(v___x_1995_, 0, v___x_2000_);
v___x_2161_ = v___x_1995_;
goto v_reusejp_2160_;
}
else
{
lean_object* v_reuseFailAlloc_2162_; 
v_reuseFailAlloc_2162_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2162_, 0, v___x_2000_);
lean_ctor_set(v_reuseFailAlloc_2162_, 1, v_k_1990_);
lean_ctor_set(v_reuseFailAlloc_2162_, 2, v_v_1991_);
lean_ctor_set(v_reuseFailAlloc_2162_, 3, v_l_1992_);
lean_ctor_set(v_reuseFailAlloc_2162_, 4, v_l_1992_);
v___x_2161_ = v_reuseFailAlloc_2162_;
goto v_reusejp_2160_;
}
v_reusejp_2160_:
{
return v___x_2161_;
}
}
}
}
else
{
lean_del_object(v___x_1995_);
lean_dec(v_v_1991_);
lean_dec(v_k_1990_);
if (lean_obj_tag(v_l_1992_) == 0)
{
if (lean_obj_tag(v_r_1993_) == 0)
{
lean_object* v_size_2163_; lean_object* v_k_2164_; lean_object* v_v_2165_; lean_object* v_l_2166_; lean_object* v_r_2167_; lean_object* v_size_2168_; lean_object* v_k_2169_; lean_object* v_v_2170_; lean_object* v_l_2171_; lean_object* v_r_2172_; lean_object* v___x_2173_; uint8_t v___x_2174_; 
v_size_2163_ = lean_ctor_get(v_l_1992_, 0);
v_k_2164_ = lean_ctor_get(v_l_1992_, 1);
v_v_2165_ = lean_ctor_get(v_l_1992_, 2);
v_l_2166_ = lean_ctor_get(v_l_1992_, 3);
v_r_2167_ = lean_ctor_get(v_l_1992_, 4);
lean_inc(v_r_2167_);
v_size_2168_ = lean_ctor_get(v_r_1993_, 0);
v_k_2169_ = lean_ctor_get(v_r_1993_, 1);
v_v_2170_ = lean_ctor_get(v_r_1993_, 2);
v_l_2171_ = lean_ctor_get(v_r_1993_, 3);
lean_inc(v_l_2171_);
v_r_2172_ = lean_ctor_get(v_r_1993_, 4);
v___x_2173_ = lean_unsigned_to_nat(1u);
v___x_2174_ = lean_nat_dec_lt(v_size_2163_, v_size_2168_);
if (v___x_2174_ == 0)
{
lean_object* v___x_2176_; uint8_t v_isShared_2177_; uint8_t v_isSharedCheck_2310_; 
lean_inc(v_l_2166_);
lean_inc(v_v_2165_);
lean_inc(v_k_2164_);
v_isSharedCheck_2310_ = !lean_is_exclusive(v_l_1992_);
if (v_isSharedCheck_2310_ == 0)
{
lean_object* v_unused_2311_; lean_object* v_unused_2312_; lean_object* v_unused_2313_; lean_object* v_unused_2314_; lean_object* v_unused_2315_; 
v_unused_2311_ = lean_ctor_get(v_l_1992_, 4);
lean_dec(v_unused_2311_);
v_unused_2312_ = lean_ctor_get(v_l_1992_, 3);
lean_dec(v_unused_2312_);
v_unused_2313_ = lean_ctor_get(v_l_1992_, 2);
lean_dec(v_unused_2313_);
v_unused_2314_ = lean_ctor_get(v_l_1992_, 1);
lean_dec(v_unused_2314_);
v_unused_2315_ = lean_ctor_get(v_l_1992_, 0);
lean_dec(v_unused_2315_);
v___x_2176_ = v_l_1992_;
v_isShared_2177_ = v_isSharedCheck_2310_;
goto v_resetjp_2175_;
}
else
{
lean_dec(v_l_1992_);
v___x_2176_ = lean_box(0);
v_isShared_2177_ = v_isSharedCheck_2310_;
goto v_resetjp_2175_;
}
v_resetjp_2175_:
{
lean_object* v___x_2178_; lean_object* v_tree_2179_; 
v___x_2178_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_2164_, v_v_2165_, v_l_2166_, v_r_2167_);
v_tree_2179_ = lean_ctor_get(v___x_2178_, 2);
if (lean_obj_tag(v_tree_2179_) == 0)
{
lean_object* v_k_2180_; lean_object* v_v_2181_; lean_object* v_size_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; uint8_t v___x_2185_; 
lean_inc_ref(v_tree_2179_);
v_k_2180_ = lean_ctor_get(v___x_2178_, 0);
lean_inc(v_k_2180_);
v_v_2181_ = lean_ctor_get(v___x_2178_, 1);
lean_inc(v_v_2181_);
lean_dec_ref(v___x_2178_);
v_size_2182_ = lean_ctor_get(v_tree_2179_, 0);
v___x_2183_ = lean_unsigned_to_nat(3u);
v___x_2184_ = lean_nat_mul(v___x_2183_, v_size_2182_);
v___x_2185_ = lean_nat_dec_lt(v___x_2184_, v_size_2168_);
lean_dec(v___x_2184_);
if (v___x_2185_ == 0)
{
lean_object* v___x_2186_; lean_object* v___x_2187_; lean_object* v___x_2189_; 
lean_dec(v_l_2171_);
v___x_2186_ = lean_nat_add(v___x_2173_, v_size_2182_);
v___x_2187_ = lean_nat_add(v___x_2186_, v_size_2168_);
lean_dec(v___x_2186_);
if (v_isShared_2177_ == 0)
{
lean_ctor_set(v___x_2176_, 4, v_r_1993_);
lean_ctor_set(v___x_2176_, 3, v_tree_2179_);
lean_ctor_set(v___x_2176_, 2, v_v_2181_);
lean_ctor_set(v___x_2176_, 1, v_k_2180_);
lean_ctor_set(v___x_2176_, 0, v___x_2187_);
v___x_2189_ = v___x_2176_;
goto v_reusejp_2188_;
}
else
{
lean_object* v_reuseFailAlloc_2190_; 
v_reuseFailAlloc_2190_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2190_, 0, v___x_2187_);
lean_ctor_set(v_reuseFailAlloc_2190_, 1, v_k_2180_);
lean_ctor_set(v_reuseFailAlloc_2190_, 2, v_v_2181_);
lean_ctor_set(v_reuseFailAlloc_2190_, 3, v_tree_2179_);
lean_ctor_set(v_reuseFailAlloc_2190_, 4, v_r_1993_);
v___x_2189_ = v_reuseFailAlloc_2190_;
goto v_reusejp_2188_;
}
v_reusejp_2188_:
{
return v___x_2189_;
}
}
else
{
lean_object* v___x_2192_; uint8_t v_isShared_2193_; uint8_t v_isSharedCheck_2245_; 
lean_inc(v_r_2172_);
lean_inc(v_v_2170_);
lean_inc(v_k_2169_);
lean_inc(v_size_2168_);
v_isSharedCheck_2245_ = !lean_is_exclusive(v_r_1993_);
if (v_isSharedCheck_2245_ == 0)
{
lean_object* v_unused_2246_; lean_object* v_unused_2247_; lean_object* v_unused_2248_; lean_object* v_unused_2249_; lean_object* v_unused_2250_; 
v_unused_2246_ = lean_ctor_get(v_r_1993_, 4);
lean_dec(v_unused_2246_);
v_unused_2247_ = lean_ctor_get(v_r_1993_, 3);
lean_dec(v_unused_2247_);
v_unused_2248_ = lean_ctor_get(v_r_1993_, 2);
lean_dec(v_unused_2248_);
v_unused_2249_ = lean_ctor_get(v_r_1993_, 1);
lean_dec(v_unused_2249_);
v_unused_2250_ = lean_ctor_get(v_r_1993_, 0);
lean_dec(v_unused_2250_);
v___x_2192_ = v_r_1993_;
v_isShared_2193_ = v_isSharedCheck_2245_;
goto v_resetjp_2191_;
}
else
{
lean_dec(v_r_1993_);
v___x_2192_ = lean_box(0);
v_isShared_2193_ = v_isSharedCheck_2245_;
goto v_resetjp_2191_;
}
v_resetjp_2191_:
{
lean_object* v_size_2194_; lean_object* v_k_2195_; lean_object* v_v_2196_; lean_object* v_l_2197_; lean_object* v_r_2198_; lean_object* v_size_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; uint8_t v___x_2202_; 
v_size_2194_ = lean_ctor_get(v_l_2171_, 0);
v_k_2195_ = lean_ctor_get(v_l_2171_, 1);
v_v_2196_ = lean_ctor_get(v_l_2171_, 2);
v_l_2197_ = lean_ctor_get(v_l_2171_, 3);
v_r_2198_ = lean_ctor_get(v_l_2171_, 4);
v_size_2199_ = lean_ctor_get(v_r_2172_, 0);
v___x_2200_ = lean_unsigned_to_nat(2u);
v___x_2201_ = lean_nat_mul(v___x_2200_, v_size_2199_);
v___x_2202_ = lean_nat_dec_lt(v_size_2194_, v___x_2201_);
lean_dec(v___x_2201_);
if (v___x_2202_ == 0)
{
lean_object* v___x_2204_; uint8_t v_isShared_2205_; uint8_t v_isSharedCheck_2230_; 
lean_inc(v_r_2198_);
lean_inc(v_l_2197_);
lean_inc(v_v_2196_);
lean_inc(v_k_2195_);
v_isSharedCheck_2230_ = !lean_is_exclusive(v_l_2171_);
if (v_isSharedCheck_2230_ == 0)
{
lean_object* v_unused_2231_; lean_object* v_unused_2232_; lean_object* v_unused_2233_; lean_object* v_unused_2234_; lean_object* v_unused_2235_; 
v_unused_2231_ = lean_ctor_get(v_l_2171_, 4);
lean_dec(v_unused_2231_);
v_unused_2232_ = lean_ctor_get(v_l_2171_, 3);
lean_dec(v_unused_2232_);
v_unused_2233_ = lean_ctor_get(v_l_2171_, 2);
lean_dec(v_unused_2233_);
v_unused_2234_ = lean_ctor_get(v_l_2171_, 1);
lean_dec(v_unused_2234_);
v_unused_2235_ = lean_ctor_get(v_l_2171_, 0);
lean_dec(v_unused_2235_);
v___x_2204_ = v_l_2171_;
v_isShared_2205_ = v_isSharedCheck_2230_;
goto v_resetjp_2203_;
}
else
{
lean_dec(v_l_2171_);
v___x_2204_ = lean_box(0);
v_isShared_2205_ = v_isSharedCheck_2230_;
goto v_resetjp_2203_;
}
v_resetjp_2203_:
{
lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___y_2209_; lean_object* v___y_2210_; lean_object* v___y_2211_; lean_object* v___y_2220_; 
v___x_2206_ = lean_nat_add(v___x_2173_, v_size_2182_);
v___x_2207_ = lean_nat_add(v___x_2206_, v_size_2168_);
lean_dec(v_size_2168_);
if (lean_obj_tag(v_l_2197_) == 0)
{
lean_object* v_size_2228_; 
v_size_2228_ = lean_ctor_get(v_l_2197_, 0);
lean_inc(v_size_2228_);
v___y_2220_ = v_size_2228_;
goto v___jp_2219_;
}
else
{
lean_object* v___x_2229_; 
v___x_2229_ = lean_unsigned_to_nat(0u);
v___y_2220_ = v___x_2229_;
goto v___jp_2219_;
}
v___jp_2208_:
{
lean_object* v___x_2212_; lean_object* v___x_2214_; 
v___x_2212_ = lean_nat_add(v___y_2210_, v___y_2211_);
lean_dec(v___y_2211_);
lean_dec(v___y_2210_);
if (v_isShared_2205_ == 0)
{
lean_ctor_set(v___x_2204_, 4, v_r_2172_);
lean_ctor_set(v___x_2204_, 3, v_r_2198_);
lean_ctor_set(v___x_2204_, 2, v_v_2170_);
lean_ctor_set(v___x_2204_, 1, v_k_2169_);
lean_ctor_set(v___x_2204_, 0, v___x_2212_);
v___x_2214_ = v___x_2204_;
goto v_reusejp_2213_;
}
else
{
lean_object* v_reuseFailAlloc_2218_; 
v_reuseFailAlloc_2218_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2218_, 0, v___x_2212_);
lean_ctor_set(v_reuseFailAlloc_2218_, 1, v_k_2169_);
lean_ctor_set(v_reuseFailAlloc_2218_, 2, v_v_2170_);
lean_ctor_set(v_reuseFailAlloc_2218_, 3, v_r_2198_);
lean_ctor_set(v_reuseFailAlloc_2218_, 4, v_r_2172_);
v___x_2214_ = v_reuseFailAlloc_2218_;
goto v_reusejp_2213_;
}
v_reusejp_2213_:
{
lean_object* v___x_2216_; 
if (v_isShared_2193_ == 0)
{
lean_ctor_set(v___x_2192_, 4, v___x_2214_);
lean_ctor_set(v___x_2192_, 3, v___y_2209_);
lean_ctor_set(v___x_2192_, 2, v_v_2196_);
lean_ctor_set(v___x_2192_, 1, v_k_2195_);
lean_ctor_set(v___x_2192_, 0, v___x_2207_);
v___x_2216_ = v___x_2192_;
goto v_reusejp_2215_;
}
else
{
lean_object* v_reuseFailAlloc_2217_; 
v_reuseFailAlloc_2217_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2217_, 0, v___x_2207_);
lean_ctor_set(v_reuseFailAlloc_2217_, 1, v_k_2195_);
lean_ctor_set(v_reuseFailAlloc_2217_, 2, v_v_2196_);
lean_ctor_set(v_reuseFailAlloc_2217_, 3, v___y_2209_);
lean_ctor_set(v_reuseFailAlloc_2217_, 4, v___x_2214_);
v___x_2216_ = v_reuseFailAlloc_2217_;
goto v_reusejp_2215_;
}
v_reusejp_2215_:
{
return v___x_2216_;
}
}
}
v___jp_2219_:
{
lean_object* v___x_2221_; lean_object* v___x_2223_; 
v___x_2221_ = lean_nat_add(v___x_2206_, v___y_2220_);
lean_dec(v___y_2220_);
lean_dec(v___x_2206_);
if (v_isShared_2177_ == 0)
{
lean_ctor_set(v___x_2176_, 4, v_l_2197_);
lean_ctor_set(v___x_2176_, 3, v_tree_2179_);
lean_ctor_set(v___x_2176_, 2, v_v_2181_);
lean_ctor_set(v___x_2176_, 1, v_k_2180_);
lean_ctor_set(v___x_2176_, 0, v___x_2221_);
v___x_2223_ = v___x_2176_;
goto v_reusejp_2222_;
}
else
{
lean_object* v_reuseFailAlloc_2227_; 
v_reuseFailAlloc_2227_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2227_, 0, v___x_2221_);
lean_ctor_set(v_reuseFailAlloc_2227_, 1, v_k_2180_);
lean_ctor_set(v_reuseFailAlloc_2227_, 2, v_v_2181_);
lean_ctor_set(v_reuseFailAlloc_2227_, 3, v_tree_2179_);
lean_ctor_set(v_reuseFailAlloc_2227_, 4, v_l_2197_);
v___x_2223_ = v_reuseFailAlloc_2227_;
goto v_reusejp_2222_;
}
v_reusejp_2222_:
{
lean_object* v___x_2224_; 
v___x_2224_ = lean_nat_add(v___x_2173_, v_size_2199_);
if (lean_obj_tag(v_r_2198_) == 0)
{
lean_object* v_size_2225_; 
v_size_2225_ = lean_ctor_get(v_r_2198_, 0);
lean_inc(v_size_2225_);
v___y_2209_ = v___x_2223_;
v___y_2210_ = v___x_2224_;
v___y_2211_ = v_size_2225_;
goto v___jp_2208_;
}
else
{
lean_object* v___x_2226_; 
v___x_2226_ = lean_unsigned_to_nat(0u);
v___y_2209_ = v___x_2223_;
v___y_2210_ = v___x_2224_;
v___y_2211_ = v___x_2226_;
goto v___jp_2208_;
}
}
}
}
}
else
{
lean_object* v___x_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___x_2240_; 
v___x_2236_ = lean_nat_add(v___x_2173_, v_size_2182_);
v___x_2237_ = lean_nat_add(v___x_2236_, v_size_2168_);
lean_dec(v_size_2168_);
v___x_2238_ = lean_nat_add(v___x_2236_, v_size_2194_);
lean_dec(v___x_2236_);
if (v_isShared_2193_ == 0)
{
lean_ctor_set(v___x_2192_, 4, v_l_2171_);
lean_ctor_set(v___x_2192_, 3, v_tree_2179_);
lean_ctor_set(v___x_2192_, 2, v_v_2181_);
lean_ctor_set(v___x_2192_, 1, v_k_2180_);
lean_ctor_set(v___x_2192_, 0, v___x_2238_);
v___x_2240_ = v___x_2192_;
goto v_reusejp_2239_;
}
else
{
lean_object* v_reuseFailAlloc_2244_; 
v_reuseFailAlloc_2244_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2244_, 0, v___x_2238_);
lean_ctor_set(v_reuseFailAlloc_2244_, 1, v_k_2180_);
lean_ctor_set(v_reuseFailAlloc_2244_, 2, v_v_2181_);
lean_ctor_set(v_reuseFailAlloc_2244_, 3, v_tree_2179_);
lean_ctor_set(v_reuseFailAlloc_2244_, 4, v_l_2171_);
v___x_2240_ = v_reuseFailAlloc_2244_;
goto v_reusejp_2239_;
}
v_reusejp_2239_:
{
lean_object* v___x_2242_; 
if (v_isShared_2177_ == 0)
{
lean_ctor_set(v___x_2176_, 4, v_r_2172_);
lean_ctor_set(v___x_2176_, 3, v___x_2240_);
lean_ctor_set(v___x_2176_, 2, v_v_2170_);
lean_ctor_set(v___x_2176_, 1, v_k_2169_);
lean_ctor_set(v___x_2176_, 0, v___x_2237_);
v___x_2242_ = v___x_2176_;
goto v_reusejp_2241_;
}
else
{
lean_object* v_reuseFailAlloc_2243_; 
v_reuseFailAlloc_2243_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2243_, 0, v___x_2237_);
lean_ctor_set(v_reuseFailAlloc_2243_, 1, v_k_2169_);
lean_ctor_set(v_reuseFailAlloc_2243_, 2, v_v_2170_);
lean_ctor_set(v_reuseFailAlloc_2243_, 3, v___x_2240_);
lean_ctor_set(v_reuseFailAlloc_2243_, 4, v_r_2172_);
v___x_2242_ = v_reuseFailAlloc_2243_;
goto v_reusejp_2241_;
}
v_reusejp_2241_:
{
return v___x_2242_;
}
}
}
}
}
}
else
{
lean_object* v___x_2252_; uint8_t v_isShared_2253_; uint8_t v_isSharedCheck_2304_; 
lean_inc(v_r_2172_);
lean_inc(v_v_2170_);
lean_inc(v_k_2169_);
lean_inc(v_size_2168_);
v_isSharedCheck_2304_ = !lean_is_exclusive(v_r_1993_);
if (v_isSharedCheck_2304_ == 0)
{
lean_object* v_unused_2305_; lean_object* v_unused_2306_; lean_object* v_unused_2307_; lean_object* v_unused_2308_; lean_object* v_unused_2309_; 
v_unused_2305_ = lean_ctor_get(v_r_1993_, 4);
lean_dec(v_unused_2305_);
v_unused_2306_ = lean_ctor_get(v_r_1993_, 3);
lean_dec(v_unused_2306_);
v_unused_2307_ = lean_ctor_get(v_r_1993_, 2);
lean_dec(v_unused_2307_);
v_unused_2308_ = lean_ctor_get(v_r_1993_, 1);
lean_dec(v_unused_2308_);
v_unused_2309_ = lean_ctor_get(v_r_1993_, 0);
lean_dec(v_unused_2309_);
v___x_2252_ = v_r_1993_;
v_isShared_2253_ = v_isSharedCheck_2304_;
goto v_resetjp_2251_;
}
else
{
lean_dec(v_r_1993_);
v___x_2252_ = lean_box(0);
v_isShared_2253_ = v_isSharedCheck_2304_;
goto v_resetjp_2251_;
}
v_resetjp_2251_:
{
if (lean_obj_tag(v_l_2171_) == 0)
{
if (lean_obj_tag(v_r_2172_) == 0)
{
lean_object* v_k_2254_; lean_object* v_v_2255_; lean_object* v_size_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2260_; 
lean_inc(v_tree_2179_);
v_k_2254_ = lean_ctor_get(v___x_2178_, 0);
lean_inc(v_k_2254_);
v_v_2255_ = lean_ctor_get(v___x_2178_, 1);
lean_inc(v_v_2255_);
lean_dec_ref(v___x_2178_);
v_size_2256_ = lean_ctor_get(v_l_2171_, 0);
v___x_2257_ = lean_nat_add(v___x_2173_, v_size_2168_);
lean_dec(v_size_2168_);
v___x_2258_ = lean_nat_add(v___x_2173_, v_size_2256_);
if (v_isShared_2253_ == 0)
{
lean_ctor_set(v___x_2252_, 4, v_l_2171_);
lean_ctor_set(v___x_2252_, 3, v_tree_2179_);
lean_ctor_set(v___x_2252_, 2, v_v_2255_);
lean_ctor_set(v___x_2252_, 1, v_k_2254_);
lean_ctor_set(v___x_2252_, 0, v___x_2258_);
v___x_2260_ = v___x_2252_;
goto v_reusejp_2259_;
}
else
{
lean_object* v_reuseFailAlloc_2264_; 
v_reuseFailAlloc_2264_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2264_, 0, v___x_2258_);
lean_ctor_set(v_reuseFailAlloc_2264_, 1, v_k_2254_);
lean_ctor_set(v_reuseFailAlloc_2264_, 2, v_v_2255_);
lean_ctor_set(v_reuseFailAlloc_2264_, 3, v_tree_2179_);
lean_ctor_set(v_reuseFailAlloc_2264_, 4, v_l_2171_);
v___x_2260_ = v_reuseFailAlloc_2264_;
goto v_reusejp_2259_;
}
v_reusejp_2259_:
{
lean_object* v___x_2262_; 
if (v_isShared_2177_ == 0)
{
lean_ctor_set(v___x_2176_, 4, v_r_2172_);
lean_ctor_set(v___x_2176_, 3, v___x_2260_);
lean_ctor_set(v___x_2176_, 2, v_v_2170_);
lean_ctor_set(v___x_2176_, 1, v_k_2169_);
lean_ctor_set(v___x_2176_, 0, v___x_2257_);
v___x_2262_ = v___x_2176_;
goto v_reusejp_2261_;
}
else
{
lean_object* v_reuseFailAlloc_2263_; 
v_reuseFailAlloc_2263_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2263_, 0, v___x_2257_);
lean_ctor_set(v_reuseFailAlloc_2263_, 1, v_k_2169_);
lean_ctor_set(v_reuseFailAlloc_2263_, 2, v_v_2170_);
lean_ctor_set(v_reuseFailAlloc_2263_, 3, v___x_2260_);
lean_ctor_set(v_reuseFailAlloc_2263_, 4, v_r_2172_);
v___x_2262_ = v_reuseFailAlloc_2263_;
goto v_reusejp_2261_;
}
v_reusejp_2261_:
{
return v___x_2262_;
}
}
}
else
{
lean_object* v_k_2265_; lean_object* v_v_2266_; lean_object* v_k_2267_; lean_object* v_v_2268_; lean_object* v___x_2270_; uint8_t v_isShared_2271_; uint8_t v_isSharedCheck_2282_; 
lean_dec(v_size_2168_);
v_k_2265_ = lean_ctor_get(v___x_2178_, 0);
lean_inc(v_k_2265_);
v_v_2266_ = lean_ctor_get(v___x_2178_, 1);
lean_inc(v_v_2266_);
lean_dec_ref(v___x_2178_);
v_k_2267_ = lean_ctor_get(v_l_2171_, 1);
v_v_2268_ = lean_ctor_get(v_l_2171_, 2);
v_isSharedCheck_2282_ = !lean_is_exclusive(v_l_2171_);
if (v_isSharedCheck_2282_ == 0)
{
lean_object* v_unused_2283_; lean_object* v_unused_2284_; lean_object* v_unused_2285_; 
v_unused_2283_ = lean_ctor_get(v_l_2171_, 4);
lean_dec(v_unused_2283_);
v_unused_2284_ = lean_ctor_get(v_l_2171_, 3);
lean_dec(v_unused_2284_);
v_unused_2285_ = lean_ctor_get(v_l_2171_, 0);
lean_dec(v_unused_2285_);
v___x_2270_ = v_l_2171_;
v_isShared_2271_ = v_isSharedCheck_2282_;
goto v_resetjp_2269_;
}
else
{
lean_inc(v_v_2268_);
lean_inc(v_k_2267_);
lean_dec(v_l_2171_);
v___x_2270_ = lean_box(0);
v_isShared_2271_ = v_isSharedCheck_2282_;
goto v_resetjp_2269_;
}
v_resetjp_2269_:
{
lean_object* v___x_2272_; lean_object* v___x_2274_; 
v___x_2272_ = lean_unsigned_to_nat(3u);
if (v_isShared_2271_ == 0)
{
lean_ctor_set(v___x_2270_, 4, v_r_2172_);
lean_ctor_set(v___x_2270_, 3, v_r_2172_);
lean_ctor_set(v___x_2270_, 2, v_v_2266_);
lean_ctor_set(v___x_2270_, 1, v_k_2265_);
lean_ctor_set(v___x_2270_, 0, v___x_2173_);
v___x_2274_ = v___x_2270_;
goto v_reusejp_2273_;
}
else
{
lean_object* v_reuseFailAlloc_2281_; 
v_reuseFailAlloc_2281_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2281_, 0, v___x_2173_);
lean_ctor_set(v_reuseFailAlloc_2281_, 1, v_k_2265_);
lean_ctor_set(v_reuseFailAlloc_2281_, 2, v_v_2266_);
lean_ctor_set(v_reuseFailAlloc_2281_, 3, v_r_2172_);
lean_ctor_set(v_reuseFailAlloc_2281_, 4, v_r_2172_);
v___x_2274_ = v_reuseFailAlloc_2281_;
goto v_reusejp_2273_;
}
v_reusejp_2273_:
{
lean_object* v___x_2276_; 
if (v_isShared_2253_ == 0)
{
lean_ctor_set(v___x_2252_, 3, v_r_2172_);
lean_ctor_set(v___x_2252_, 0, v___x_2173_);
v___x_2276_ = v___x_2252_;
goto v_reusejp_2275_;
}
else
{
lean_object* v_reuseFailAlloc_2280_; 
v_reuseFailAlloc_2280_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2280_, 0, v___x_2173_);
lean_ctor_set(v_reuseFailAlloc_2280_, 1, v_k_2169_);
lean_ctor_set(v_reuseFailAlloc_2280_, 2, v_v_2170_);
lean_ctor_set(v_reuseFailAlloc_2280_, 3, v_r_2172_);
lean_ctor_set(v_reuseFailAlloc_2280_, 4, v_r_2172_);
v___x_2276_ = v_reuseFailAlloc_2280_;
goto v_reusejp_2275_;
}
v_reusejp_2275_:
{
lean_object* v___x_2278_; 
if (v_isShared_2177_ == 0)
{
lean_ctor_set(v___x_2176_, 4, v___x_2276_);
lean_ctor_set(v___x_2176_, 3, v___x_2274_);
lean_ctor_set(v___x_2176_, 2, v_v_2268_);
lean_ctor_set(v___x_2176_, 1, v_k_2267_);
lean_ctor_set(v___x_2176_, 0, v___x_2272_);
v___x_2278_ = v___x_2176_;
goto v_reusejp_2277_;
}
else
{
lean_object* v_reuseFailAlloc_2279_; 
v_reuseFailAlloc_2279_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2279_, 0, v___x_2272_);
lean_ctor_set(v_reuseFailAlloc_2279_, 1, v_k_2267_);
lean_ctor_set(v_reuseFailAlloc_2279_, 2, v_v_2268_);
lean_ctor_set(v_reuseFailAlloc_2279_, 3, v___x_2274_);
lean_ctor_set(v_reuseFailAlloc_2279_, 4, v___x_2276_);
v___x_2278_ = v_reuseFailAlloc_2279_;
goto v_reusejp_2277_;
}
v_reusejp_2277_:
{
return v___x_2278_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_2172_) == 0)
{
lean_object* v_k_2286_; lean_object* v_v_2287_; lean_object* v___x_2288_; lean_object* v___x_2290_; 
lean_dec(v_size_2168_);
v_k_2286_ = lean_ctor_get(v___x_2178_, 0);
lean_inc(v_k_2286_);
v_v_2287_ = lean_ctor_get(v___x_2178_, 1);
lean_inc(v_v_2287_);
lean_dec_ref(v___x_2178_);
v___x_2288_ = lean_unsigned_to_nat(3u);
if (v_isShared_2253_ == 0)
{
lean_ctor_set(v___x_2252_, 4, v_l_2171_);
lean_ctor_set(v___x_2252_, 2, v_v_2287_);
lean_ctor_set(v___x_2252_, 1, v_k_2286_);
lean_ctor_set(v___x_2252_, 0, v___x_2173_);
v___x_2290_ = v___x_2252_;
goto v_reusejp_2289_;
}
else
{
lean_object* v_reuseFailAlloc_2294_; 
v_reuseFailAlloc_2294_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2294_, 0, v___x_2173_);
lean_ctor_set(v_reuseFailAlloc_2294_, 1, v_k_2286_);
lean_ctor_set(v_reuseFailAlloc_2294_, 2, v_v_2287_);
lean_ctor_set(v_reuseFailAlloc_2294_, 3, v_l_2171_);
lean_ctor_set(v_reuseFailAlloc_2294_, 4, v_l_2171_);
v___x_2290_ = v_reuseFailAlloc_2294_;
goto v_reusejp_2289_;
}
v_reusejp_2289_:
{
lean_object* v___x_2292_; 
if (v_isShared_2177_ == 0)
{
lean_ctor_set(v___x_2176_, 4, v_r_2172_);
lean_ctor_set(v___x_2176_, 3, v___x_2290_);
lean_ctor_set(v___x_2176_, 2, v_v_2170_);
lean_ctor_set(v___x_2176_, 1, v_k_2169_);
lean_ctor_set(v___x_2176_, 0, v___x_2288_);
v___x_2292_ = v___x_2176_;
goto v_reusejp_2291_;
}
else
{
lean_object* v_reuseFailAlloc_2293_; 
v_reuseFailAlloc_2293_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2293_, 0, v___x_2288_);
lean_ctor_set(v_reuseFailAlloc_2293_, 1, v_k_2169_);
lean_ctor_set(v_reuseFailAlloc_2293_, 2, v_v_2170_);
lean_ctor_set(v_reuseFailAlloc_2293_, 3, v___x_2290_);
lean_ctor_set(v_reuseFailAlloc_2293_, 4, v_r_2172_);
v___x_2292_ = v_reuseFailAlloc_2293_;
goto v_reusejp_2291_;
}
v_reusejp_2291_:
{
return v___x_2292_;
}
}
}
else
{
lean_object* v_k_2295_; lean_object* v_v_2296_; lean_object* v___x_2298_; 
v_k_2295_ = lean_ctor_get(v___x_2178_, 0);
lean_inc(v_k_2295_);
v_v_2296_ = lean_ctor_get(v___x_2178_, 1);
lean_inc(v_v_2296_);
lean_dec_ref(v___x_2178_);
if (v_isShared_2253_ == 0)
{
lean_ctor_set(v___x_2252_, 3, v_r_2172_);
v___x_2298_ = v___x_2252_;
goto v_reusejp_2297_;
}
else
{
lean_object* v_reuseFailAlloc_2303_; 
v_reuseFailAlloc_2303_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2303_, 0, v_size_2168_);
lean_ctor_set(v_reuseFailAlloc_2303_, 1, v_k_2169_);
lean_ctor_set(v_reuseFailAlloc_2303_, 2, v_v_2170_);
lean_ctor_set(v_reuseFailAlloc_2303_, 3, v_r_2172_);
lean_ctor_set(v_reuseFailAlloc_2303_, 4, v_r_2172_);
v___x_2298_ = v_reuseFailAlloc_2303_;
goto v_reusejp_2297_;
}
v_reusejp_2297_:
{
lean_object* v___x_2299_; lean_object* v___x_2301_; 
v___x_2299_ = lean_unsigned_to_nat(2u);
if (v_isShared_2177_ == 0)
{
lean_ctor_set(v___x_2176_, 4, v___x_2298_);
lean_ctor_set(v___x_2176_, 3, v_r_2172_);
lean_ctor_set(v___x_2176_, 2, v_v_2296_);
lean_ctor_set(v___x_2176_, 1, v_k_2295_);
lean_ctor_set(v___x_2176_, 0, v___x_2299_);
v___x_2301_ = v___x_2176_;
goto v_reusejp_2300_;
}
else
{
lean_object* v_reuseFailAlloc_2302_; 
v_reuseFailAlloc_2302_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2302_, 0, v___x_2299_);
lean_ctor_set(v_reuseFailAlloc_2302_, 1, v_k_2295_);
lean_ctor_set(v_reuseFailAlloc_2302_, 2, v_v_2296_);
lean_ctor_set(v_reuseFailAlloc_2302_, 3, v_r_2172_);
lean_ctor_set(v_reuseFailAlloc_2302_, 4, v___x_2298_);
v___x_2301_ = v_reuseFailAlloc_2302_;
goto v_reusejp_2300_;
}
v_reusejp_2300_:
{
return v___x_2301_;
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
lean_object* v___x_2317_; uint8_t v_isShared_2318_; uint8_t v_isSharedCheck_2468_; 
lean_inc(v_r_2172_);
lean_inc(v_v_2170_);
lean_inc(v_k_2169_);
v_isSharedCheck_2468_ = !lean_is_exclusive(v_r_1993_);
if (v_isSharedCheck_2468_ == 0)
{
lean_object* v_unused_2469_; lean_object* v_unused_2470_; lean_object* v_unused_2471_; lean_object* v_unused_2472_; lean_object* v_unused_2473_; 
v_unused_2469_ = lean_ctor_get(v_r_1993_, 4);
lean_dec(v_unused_2469_);
v_unused_2470_ = lean_ctor_get(v_r_1993_, 3);
lean_dec(v_unused_2470_);
v_unused_2471_ = lean_ctor_get(v_r_1993_, 2);
lean_dec(v_unused_2471_);
v_unused_2472_ = lean_ctor_get(v_r_1993_, 1);
lean_dec(v_unused_2472_);
v_unused_2473_ = lean_ctor_get(v_r_1993_, 0);
lean_dec(v_unused_2473_);
v___x_2317_ = v_r_1993_;
v_isShared_2318_ = v_isSharedCheck_2468_;
goto v_resetjp_2316_;
}
else
{
lean_dec(v_r_1993_);
v___x_2317_ = lean_box(0);
v_isShared_2318_ = v_isSharedCheck_2468_;
goto v_resetjp_2316_;
}
v_resetjp_2316_:
{
lean_object* v___x_2319_; lean_object* v_tree_2320_; 
v___x_2319_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_2169_, v_v_2170_, v_l_2171_, v_r_2172_);
v_tree_2320_ = lean_ctor_get(v___x_2319_, 2);
lean_inc(v_tree_2320_);
if (lean_obj_tag(v_tree_2320_) == 0)
{
lean_object* v_k_2321_; lean_object* v_v_2322_; lean_object* v_size_2323_; lean_object* v___x_2324_; lean_object* v___x_2325_; uint8_t v___x_2326_; 
v_k_2321_ = lean_ctor_get(v___x_2319_, 0);
lean_inc(v_k_2321_);
v_v_2322_ = lean_ctor_get(v___x_2319_, 1);
lean_inc(v_v_2322_);
lean_dec_ref(v___x_2319_);
v_size_2323_ = lean_ctor_get(v_tree_2320_, 0);
v___x_2324_ = lean_unsigned_to_nat(3u);
v___x_2325_ = lean_nat_mul(v___x_2324_, v_size_2323_);
v___x_2326_ = lean_nat_dec_lt(v___x_2325_, v_size_2163_);
lean_dec(v___x_2325_);
if (v___x_2326_ == 0)
{
lean_object* v___x_2327_; lean_object* v___x_2328_; lean_object* v___x_2330_; 
lean_dec(v_r_2167_);
v___x_2327_ = lean_nat_add(v___x_2173_, v_size_2163_);
v___x_2328_ = lean_nat_add(v___x_2327_, v_size_2323_);
lean_dec(v___x_2327_);
if (v_isShared_2318_ == 0)
{
lean_ctor_set(v___x_2317_, 4, v_tree_2320_);
lean_ctor_set(v___x_2317_, 3, v_l_1992_);
lean_ctor_set(v___x_2317_, 2, v_v_2322_);
lean_ctor_set(v___x_2317_, 1, v_k_2321_);
lean_ctor_set(v___x_2317_, 0, v___x_2328_);
v___x_2330_ = v___x_2317_;
goto v_reusejp_2329_;
}
else
{
lean_object* v_reuseFailAlloc_2331_; 
v_reuseFailAlloc_2331_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2331_, 0, v___x_2328_);
lean_ctor_set(v_reuseFailAlloc_2331_, 1, v_k_2321_);
lean_ctor_set(v_reuseFailAlloc_2331_, 2, v_v_2322_);
lean_ctor_set(v_reuseFailAlloc_2331_, 3, v_l_1992_);
lean_ctor_set(v_reuseFailAlloc_2331_, 4, v_tree_2320_);
v___x_2330_ = v_reuseFailAlloc_2331_;
goto v_reusejp_2329_;
}
v_reusejp_2329_:
{
return v___x_2330_;
}
}
else
{
lean_object* v___x_2333_; uint8_t v_isShared_2334_; uint8_t v_isSharedCheck_2397_; 
lean_inc(v_l_2166_);
lean_inc(v_v_2165_);
lean_inc(v_k_2164_);
lean_inc(v_size_2163_);
v_isSharedCheck_2397_ = !lean_is_exclusive(v_l_1992_);
if (v_isSharedCheck_2397_ == 0)
{
lean_object* v_unused_2398_; lean_object* v_unused_2399_; lean_object* v_unused_2400_; lean_object* v_unused_2401_; lean_object* v_unused_2402_; 
v_unused_2398_ = lean_ctor_get(v_l_1992_, 4);
lean_dec(v_unused_2398_);
v_unused_2399_ = lean_ctor_get(v_l_1992_, 3);
lean_dec(v_unused_2399_);
v_unused_2400_ = lean_ctor_get(v_l_1992_, 2);
lean_dec(v_unused_2400_);
v_unused_2401_ = lean_ctor_get(v_l_1992_, 1);
lean_dec(v_unused_2401_);
v_unused_2402_ = lean_ctor_get(v_l_1992_, 0);
lean_dec(v_unused_2402_);
v___x_2333_ = v_l_1992_;
v_isShared_2334_ = v_isSharedCheck_2397_;
goto v_resetjp_2332_;
}
else
{
lean_dec(v_l_1992_);
v___x_2333_ = lean_box(0);
v_isShared_2334_ = v_isSharedCheck_2397_;
goto v_resetjp_2332_;
}
v_resetjp_2332_:
{
lean_object* v_size_2335_; lean_object* v_size_2336_; lean_object* v_k_2337_; lean_object* v_v_2338_; lean_object* v_l_2339_; lean_object* v_r_2340_; lean_object* v___x_2341_; lean_object* v___x_2342_; uint8_t v___x_2343_; 
v_size_2335_ = lean_ctor_get(v_l_2166_, 0);
v_size_2336_ = lean_ctor_get(v_r_2167_, 0);
v_k_2337_ = lean_ctor_get(v_r_2167_, 1);
v_v_2338_ = lean_ctor_get(v_r_2167_, 2);
v_l_2339_ = lean_ctor_get(v_r_2167_, 3);
v_r_2340_ = lean_ctor_get(v_r_2167_, 4);
v___x_2341_ = lean_unsigned_to_nat(2u);
v___x_2342_ = lean_nat_mul(v___x_2341_, v_size_2335_);
v___x_2343_ = lean_nat_dec_lt(v_size_2336_, v___x_2342_);
lean_dec(v___x_2342_);
if (v___x_2343_ == 0)
{
lean_object* v___x_2345_; uint8_t v_isShared_2346_; uint8_t v_isSharedCheck_2381_; 
lean_inc(v_r_2340_);
lean_inc(v_l_2339_);
lean_inc(v_v_2338_);
lean_inc(v_k_2337_);
lean_del_object(v___x_2333_);
v_isSharedCheck_2381_ = !lean_is_exclusive(v_r_2167_);
if (v_isSharedCheck_2381_ == 0)
{
lean_object* v_unused_2382_; lean_object* v_unused_2383_; lean_object* v_unused_2384_; lean_object* v_unused_2385_; lean_object* v_unused_2386_; 
v_unused_2382_ = lean_ctor_get(v_r_2167_, 4);
lean_dec(v_unused_2382_);
v_unused_2383_ = lean_ctor_get(v_r_2167_, 3);
lean_dec(v_unused_2383_);
v_unused_2384_ = lean_ctor_get(v_r_2167_, 2);
lean_dec(v_unused_2384_);
v_unused_2385_ = lean_ctor_get(v_r_2167_, 1);
lean_dec(v_unused_2385_);
v_unused_2386_ = lean_ctor_get(v_r_2167_, 0);
lean_dec(v_unused_2386_);
v___x_2345_ = v_r_2167_;
v_isShared_2346_ = v_isSharedCheck_2381_;
goto v_resetjp_2344_;
}
else
{
lean_dec(v_r_2167_);
v___x_2345_ = lean_box(0);
v_isShared_2346_ = v_isSharedCheck_2381_;
goto v_resetjp_2344_;
}
v_resetjp_2344_:
{
lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v___y_2350_; lean_object* v___y_2351_; lean_object* v___y_2352_; lean_object* v___x_2369_; lean_object* v___y_2371_; 
v___x_2347_ = lean_nat_add(v___x_2173_, v_size_2163_);
lean_dec(v_size_2163_);
v___x_2348_ = lean_nat_add(v___x_2347_, v_size_2323_);
lean_dec(v___x_2347_);
v___x_2369_ = lean_nat_add(v___x_2173_, v_size_2335_);
if (lean_obj_tag(v_l_2339_) == 0)
{
lean_object* v_size_2379_; 
v_size_2379_ = lean_ctor_get(v_l_2339_, 0);
lean_inc(v_size_2379_);
v___y_2371_ = v_size_2379_;
goto v___jp_2370_;
}
else
{
lean_object* v___x_2380_; 
v___x_2380_ = lean_unsigned_to_nat(0u);
v___y_2371_ = v___x_2380_;
goto v___jp_2370_;
}
v___jp_2349_:
{
lean_object* v___x_2353_; lean_object* v___x_2355_; 
v___x_2353_ = lean_nat_add(v___y_2351_, v___y_2352_);
lean_dec(v___y_2352_);
lean_dec(v___y_2351_);
lean_inc_ref(v_tree_2320_);
if (v_isShared_2346_ == 0)
{
lean_ctor_set(v___x_2345_, 4, v_tree_2320_);
lean_ctor_set(v___x_2345_, 3, v_r_2340_);
lean_ctor_set(v___x_2345_, 2, v_v_2322_);
lean_ctor_set(v___x_2345_, 1, v_k_2321_);
lean_ctor_set(v___x_2345_, 0, v___x_2353_);
v___x_2355_ = v___x_2345_;
goto v_reusejp_2354_;
}
else
{
lean_object* v_reuseFailAlloc_2368_; 
v_reuseFailAlloc_2368_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2368_, 0, v___x_2353_);
lean_ctor_set(v_reuseFailAlloc_2368_, 1, v_k_2321_);
lean_ctor_set(v_reuseFailAlloc_2368_, 2, v_v_2322_);
lean_ctor_set(v_reuseFailAlloc_2368_, 3, v_r_2340_);
lean_ctor_set(v_reuseFailAlloc_2368_, 4, v_tree_2320_);
v___x_2355_ = v_reuseFailAlloc_2368_;
goto v_reusejp_2354_;
}
v_reusejp_2354_:
{
lean_object* v___x_2357_; uint8_t v_isShared_2358_; uint8_t v_isSharedCheck_2362_; 
v_isSharedCheck_2362_ = !lean_is_exclusive(v_tree_2320_);
if (v_isSharedCheck_2362_ == 0)
{
lean_object* v_unused_2363_; lean_object* v_unused_2364_; lean_object* v_unused_2365_; lean_object* v_unused_2366_; lean_object* v_unused_2367_; 
v_unused_2363_ = lean_ctor_get(v_tree_2320_, 4);
lean_dec(v_unused_2363_);
v_unused_2364_ = lean_ctor_get(v_tree_2320_, 3);
lean_dec(v_unused_2364_);
v_unused_2365_ = lean_ctor_get(v_tree_2320_, 2);
lean_dec(v_unused_2365_);
v_unused_2366_ = lean_ctor_get(v_tree_2320_, 1);
lean_dec(v_unused_2366_);
v_unused_2367_ = lean_ctor_get(v_tree_2320_, 0);
lean_dec(v_unused_2367_);
v___x_2357_ = v_tree_2320_;
v_isShared_2358_ = v_isSharedCheck_2362_;
goto v_resetjp_2356_;
}
else
{
lean_dec(v_tree_2320_);
v___x_2357_ = lean_box(0);
v_isShared_2358_ = v_isSharedCheck_2362_;
goto v_resetjp_2356_;
}
v_resetjp_2356_:
{
lean_object* v___x_2360_; 
if (v_isShared_2358_ == 0)
{
lean_ctor_set(v___x_2357_, 4, v___x_2355_);
lean_ctor_set(v___x_2357_, 3, v___y_2350_);
lean_ctor_set(v___x_2357_, 2, v_v_2338_);
lean_ctor_set(v___x_2357_, 1, v_k_2337_);
lean_ctor_set(v___x_2357_, 0, v___x_2348_);
v___x_2360_ = v___x_2357_;
goto v_reusejp_2359_;
}
else
{
lean_object* v_reuseFailAlloc_2361_; 
v_reuseFailAlloc_2361_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2361_, 0, v___x_2348_);
lean_ctor_set(v_reuseFailAlloc_2361_, 1, v_k_2337_);
lean_ctor_set(v_reuseFailAlloc_2361_, 2, v_v_2338_);
lean_ctor_set(v_reuseFailAlloc_2361_, 3, v___y_2350_);
lean_ctor_set(v_reuseFailAlloc_2361_, 4, v___x_2355_);
v___x_2360_ = v_reuseFailAlloc_2361_;
goto v_reusejp_2359_;
}
v_reusejp_2359_:
{
return v___x_2360_;
}
}
}
}
v___jp_2370_:
{
lean_object* v___x_2372_; lean_object* v___x_2374_; 
v___x_2372_ = lean_nat_add(v___x_2369_, v___y_2371_);
lean_dec(v___y_2371_);
lean_dec(v___x_2369_);
if (v_isShared_2318_ == 0)
{
lean_ctor_set(v___x_2317_, 4, v_l_2339_);
lean_ctor_set(v___x_2317_, 3, v_l_2166_);
lean_ctor_set(v___x_2317_, 2, v_v_2165_);
lean_ctor_set(v___x_2317_, 1, v_k_2164_);
lean_ctor_set(v___x_2317_, 0, v___x_2372_);
v___x_2374_ = v___x_2317_;
goto v_reusejp_2373_;
}
else
{
lean_object* v_reuseFailAlloc_2378_; 
v_reuseFailAlloc_2378_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2378_, 0, v___x_2372_);
lean_ctor_set(v_reuseFailAlloc_2378_, 1, v_k_2164_);
lean_ctor_set(v_reuseFailAlloc_2378_, 2, v_v_2165_);
lean_ctor_set(v_reuseFailAlloc_2378_, 3, v_l_2166_);
lean_ctor_set(v_reuseFailAlloc_2378_, 4, v_l_2339_);
v___x_2374_ = v_reuseFailAlloc_2378_;
goto v_reusejp_2373_;
}
v_reusejp_2373_:
{
lean_object* v___x_2375_; 
v___x_2375_ = lean_nat_add(v___x_2173_, v_size_2323_);
if (lean_obj_tag(v_r_2340_) == 0)
{
lean_object* v_size_2376_; 
v_size_2376_ = lean_ctor_get(v_r_2340_, 0);
lean_inc(v_size_2376_);
v___y_2350_ = v___x_2374_;
v___y_2351_ = v___x_2375_;
v___y_2352_ = v_size_2376_;
goto v___jp_2349_;
}
else
{
lean_object* v___x_2377_; 
v___x_2377_ = lean_unsigned_to_nat(0u);
v___y_2350_ = v___x_2374_;
v___y_2351_ = v___x_2375_;
v___y_2352_ = v___x_2377_;
goto v___jp_2349_;
}
}
}
}
}
else
{
lean_object* v___x_2387_; lean_object* v___x_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2392_; 
v___x_2387_ = lean_nat_add(v___x_2173_, v_size_2163_);
lean_dec(v_size_2163_);
v___x_2388_ = lean_nat_add(v___x_2387_, v_size_2323_);
lean_dec(v___x_2387_);
v___x_2389_ = lean_nat_add(v___x_2173_, v_size_2323_);
v___x_2390_ = lean_nat_add(v___x_2389_, v_size_2336_);
lean_dec(v___x_2389_);
if (v_isShared_2318_ == 0)
{
lean_ctor_set(v___x_2317_, 4, v_tree_2320_);
lean_ctor_set(v___x_2317_, 3, v_r_2167_);
lean_ctor_set(v___x_2317_, 2, v_v_2322_);
lean_ctor_set(v___x_2317_, 1, v_k_2321_);
lean_ctor_set(v___x_2317_, 0, v___x_2390_);
v___x_2392_ = v___x_2317_;
goto v_reusejp_2391_;
}
else
{
lean_object* v_reuseFailAlloc_2396_; 
v_reuseFailAlloc_2396_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2396_, 0, v___x_2390_);
lean_ctor_set(v_reuseFailAlloc_2396_, 1, v_k_2321_);
lean_ctor_set(v_reuseFailAlloc_2396_, 2, v_v_2322_);
lean_ctor_set(v_reuseFailAlloc_2396_, 3, v_r_2167_);
lean_ctor_set(v_reuseFailAlloc_2396_, 4, v_tree_2320_);
v___x_2392_ = v_reuseFailAlloc_2396_;
goto v_reusejp_2391_;
}
v_reusejp_2391_:
{
lean_object* v___x_2394_; 
if (v_isShared_2334_ == 0)
{
lean_ctor_set(v___x_2333_, 4, v___x_2392_);
lean_ctor_set(v___x_2333_, 0, v___x_2388_);
v___x_2394_ = v___x_2333_;
goto v_reusejp_2393_;
}
else
{
lean_object* v_reuseFailAlloc_2395_; 
v_reuseFailAlloc_2395_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2395_, 0, v___x_2388_);
lean_ctor_set(v_reuseFailAlloc_2395_, 1, v_k_2164_);
lean_ctor_set(v_reuseFailAlloc_2395_, 2, v_v_2165_);
lean_ctor_set(v_reuseFailAlloc_2395_, 3, v_l_2166_);
lean_ctor_set(v_reuseFailAlloc_2395_, 4, v___x_2392_);
v___x_2394_ = v_reuseFailAlloc_2395_;
goto v_reusejp_2393_;
}
v_reusejp_2393_:
{
return v___x_2394_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_l_2166_) == 0)
{
lean_object* v___x_2404_; uint8_t v_isShared_2405_; uint8_t v_isSharedCheck_2426_; 
lean_inc_ref(v_l_2166_);
lean_inc(v_v_2165_);
lean_inc(v_k_2164_);
lean_inc(v_size_2163_);
v_isSharedCheck_2426_ = !lean_is_exclusive(v_l_1992_);
if (v_isSharedCheck_2426_ == 0)
{
lean_object* v_unused_2427_; lean_object* v_unused_2428_; lean_object* v_unused_2429_; lean_object* v_unused_2430_; lean_object* v_unused_2431_; 
v_unused_2427_ = lean_ctor_get(v_l_1992_, 4);
lean_dec(v_unused_2427_);
v_unused_2428_ = lean_ctor_get(v_l_1992_, 3);
lean_dec(v_unused_2428_);
v_unused_2429_ = lean_ctor_get(v_l_1992_, 2);
lean_dec(v_unused_2429_);
v_unused_2430_ = lean_ctor_get(v_l_1992_, 1);
lean_dec(v_unused_2430_);
v_unused_2431_ = lean_ctor_get(v_l_1992_, 0);
lean_dec(v_unused_2431_);
v___x_2404_ = v_l_1992_;
v_isShared_2405_ = v_isSharedCheck_2426_;
goto v_resetjp_2403_;
}
else
{
lean_dec(v_l_1992_);
v___x_2404_ = lean_box(0);
v_isShared_2405_ = v_isSharedCheck_2426_;
goto v_resetjp_2403_;
}
v_resetjp_2403_:
{
if (lean_obj_tag(v_r_2167_) == 0)
{
lean_object* v_k_2406_; lean_object* v_v_2407_; lean_object* v_size_2408_; lean_object* v___x_2409_; lean_object* v___x_2410_; lean_object* v___x_2412_; 
v_k_2406_ = lean_ctor_get(v___x_2319_, 0);
lean_inc(v_k_2406_);
v_v_2407_ = lean_ctor_get(v___x_2319_, 1);
lean_inc(v_v_2407_);
lean_dec_ref(v___x_2319_);
v_size_2408_ = lean_ctor_get(v_r_2167_, 0);
v___x_2409_ = lean_nat_add(v___x_2173_, v_size_2163_);
lean_dec(v_size_2163_);
v___x_2410_ = lean_nat_add(v___x_2173_, v_size_2408_);
if (v_isShared_2318_ == 0)
{
lean_ctor_set(v___x_2317_, 4, v_tree_2320_);
lean_ctor_set(v___x_2317_, 3, v_r_2167_);
lean_ctor_set(v___x_2317_, 2, v_v_2407_);
lean_ctor_set(v___x_2317_, 1, v_k_2406_);
lean_ctor_set(v___x_2317_, 0, v___x_2410_);
v___x_2412_ = v___x_2317_;
goto v_reusejp_2411_;
}
else
{
lean_object* v_reuseFailAlloc_2416_; 
v_reuseFailAlloc_2416_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2416_, 0, v___x_2410_);
lean_ctor_set(v_reuseFailAlloc_2416_, 1, v_k_2406_);
lean_ctor_set(v_reuseFailAlloc_2416_, 2, v_v_2407_);
lean_ctor_set(v_reuseFailAlloc_2416_, 3, v_r_2167_);
lean_ctor_set(v_reuseFailAlloc_2416_, 4, v_tree_2320_);
v___x_2412_ = v_reuseFailAlloc_2416_;
goto v_reusejp_2411_;
}
v_reusejp_2411_:
{
lean_object* v___x_2414_; 
if (v_isShared_2405_ == 0)
{
lean_ctor_set(v___x_2404_, 4, v___x_2412_);
lean_ctor_set(v___x_2404_, 0, v___x_2409_);
v___x_2414_ = v___x_2404_;
goto v_reusejp_2413_;
}
else
{
lean_object* v_reuseFailAlloc_2415_; 
v_reuseFailAlloc_2415_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2415_, 0, v___x_2409_);
lean_ctor_set(v_reuseFailAlloc_2415_, 1, v_k_2164_);
lean_ctor_set(v_reuseFailAlloc_2415_, 2, v_v_2165_);
lean_ctor_set(v_reuseFailAlloc_2415_, 3, v_l_2166_);
lean_ctor_set(v_reuseFailAlloc_2415_, 4, v___x_2412_);
v___x_2414_ = v_reuseFailAlloc_2415_;
goto v_reusejp_2413_;
}
v_reusejp_2413_:
{
return v___x_2414_;
}
}
}
else
{
lean_object* v_k_2417_; lean_object* v_v_2418_; lean_object* v___x_2419_; lean_object* v___x_2421_; 
lean_dec(v_size_2163_);
v_k_2417_ = lean_ctor_get(v___x_2319_, 0);
lean_inc(v_k_2417_);
v_v_2418_ = lean_ctor_get(v___x_2319_, 1);
lean_inc(v_v_2418_);
lean_dec_ref(v___x_2319_);
v___x_2419_ = lean_unsigned_to_nat(3u);
if (v_isShared_2318_ == 0)
{
lean_ctor_set(v___x_2317_, 4, v_r_2167_);
lean_ctor_set(v___x_2317_, 3, v_r_2167_);
lean_ctor_set(v___x_2317_, 2, v_v_2418_);
lean_ctor_set(v___x_2317_, 1, v_k_2417_);
lean_ctor_set(v___x_2317_, 0, v___x_2173_);
v___x_2421_ = v___x_2317_;
goto v_reusejp_2420_;
}
else
{
lean_object* v_reuseFailAlloc_2425_; 
v_reuseFailAlloc_2425_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2425_, 0, v___x_2173_);
lean_ctor_set(v_reuseFailAlloc_2425_, 1, v_k_2417_);
lean_ctor_set(v_reuseFailAlloc_2425_, 2, v_v_2418_);
lean_ctor_set(v_reuseFailAlloc_2425_, 3, v_r_2167_);
lean_ctor_set(v_reuseFailAlloc_2425_, 4, v_r_2167_);
v___x_2421_ = v_reuseFailAlloc_2425_;
goto v_reusejp_2420_;
}
v_reusejp_2420_:
{
lean_object* v___x_2423_; 
if (v_isShared_2405_ == 0)
{
lean_ctor_set(v___x_2404_, 4, v___x_2421_);
lean_ctor_set(v___x_2404_, 0, v___x_2419_);
v___x_2423_ = v___x_2404_;
goto v_reusejp_2422_;
}
else
{
lean_object* v_reuseFailAlloc_2424_; 
v_reuseFailAlloc_2424_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2424_, 0, v___x_2419_);
lean_ctor_set(v_reuseFailAlloc_2424_, 1, v_k_2164_);
lean_ctor_set(v_reuseFailAlloc_2424_, 2, v_v_2165_);
lean_ctor_set(v_reuseFailAlloc_2424_, 3, v_l_2166_);
lean_ctor_set(v_reuseFailAlloc_2424_, 4, v___x_2421_);
v___x_2423_ = v_reuseFailAlloc_2424_;
goto v_reusejp_2422_;
}
v_reusejp_2422_:
{
return v___x_2423_;
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_2167_) == 0)
{
lean_object* v___x_2433_; uint8_t v_isShared_2434_; uint8_t v_isSharedCheck_2456_; 
lean_inc(v_l_2166_);
lean_inc(v_v_2165_);
lean_inc(v_k_2164_);
v_isSharedCheck_2456_ = !lean_is_exclusive(v_l_1992_);
if (v_isSharedCheck_2456_ == 0)
{
lean_object* v_unused_2457_; lean_object* v_unused_2458_; lean_object* v_unused_2459_; lean_object* v_unused_2460_; lean_object* v_unused_2461_; 
v_unused_2457_ = lean_ctor_get(v_l_1992_, 4);
lean_dec(v_unused_2457_);
v_unused_2458_ = lean_ctor_get(v_l_1992_, 3);
lean_dec(v_unused_2458_);
v_unused_2459_ = lean_ctor_get(v_l_1992_, 2);
lean_dec(v_unused_2459_);
v_unused_2460_ = lean_ctor_get(v_l_1992_, 1);
lean_dec(v_unused_2460_);
v_unused_2461_ = lean_ctor_get(v_l_1992_, 0);
lean_dec(v_unused_2461_);
v___x_2433_ = v_l_1992_;
v_isShared_2434_ = v_isSharedCheck_2456_;
goto v_resetjp_2432_;
}
else
{
lean_dec(v_l_1992_);
v___x_2433_ = lean_box(0);
v_isShared_2434_ = v_isSharedCheck_2456_;
goto v_resetjp_2432_;
}
v_resetjp_2432_:
{
lean_object* v_k_2435_; lean_object* v_v_2436_; lean_object* v_k_2437_; lean_object* v_v_2438_; lean_object* v___x_2440_; uint8_t v_isShared_2441_; uint8_t v_isSharedCheck_2452_; 
v_k_2435_ = lean_ctor_get(v___x_2319_, 0);
lean_inc(v_k_2435_);
v_v_2436_ = lean_ctor_get(v___x_2319_, 1);
lean_inc(v_v_2436_);
lean_dec_ref(v___x_2319_);
v_k_2437_ = lean_ctor_get(v_r_2167_, 1);
v_v_2438_ = lean_ctor_get(v_r_2167_, 2);
v_isSharedCheck_2452_ = !lean_is_exclusive(v_r_2167_);
if (v_isSharedCheck_2452_ == 0)
{
lean_object* v_unused_2453_; lean_object* v_unused_2454_; lean_object* v_unused_2455_; 
v_unused_2453_ = lean_ctor_get(v_r_2167_, 4);
lean_dec(v_unused_2453_);
v_unused_2454_ = lean_ctor_get(v_r_2167_, 3);
lean_dec(v_unused_2454_);
v_unused_2455_ = lean_ctor_get(v_r_2167_, 0);
lean_dec(v_unused_2455_);
v___x_2440_ = v_r_2167_;
v_isShared_2441_ = v_isSharedCheck_2452_;
goto v_resetjp_2439_;
}
else
{
lean_inc(v_v_2438_);
lean_inc(v_k_2437_);
lean_dec(v_r_2167_);
v___x_2440_ = lean_box(0);
v_isShared_2441_ = v_isSharedCheck_2452_;
goto v_resetjp_2439_;
}
v_resetjp_2439_:
{
lean_object* v___x_2442_; lean_object* v___x_2444_; 
v___x_2442_ = lean_unsigned_to_nat(3u);
if (v_isShared_2441_ == 0)
{
lean_ctor_set(v___x_2440_, 4, v_l_2166_);
lean_ctor_set(v___x_2440_, 3, v_l_2166_);
lean_ctor_set(v___x_2440_, 2, v_v_2165_);
lean_ctor_set(v___x_2440_, 1, v_k_2164_);
lean_ctor_set(v___x_2440_, 0, v___x_2173_);
v___x_2444_ = v___x_2440_;
goto v_reusejp_2443_;
}
else
{
lean_object* v_reuseFailAlloc_2451_; 
v_reuseFailAlloc_2451_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2451_, 0, v___x_2173_);
lean_ctor_set(v_reuseFailAlloc_2451_, 1, v_k_2164_);
lean_ctor_set(v_reuseFailAlloc_2451_, 2, v_v_2165_);
lean_ctor_set(v_reuseFailAlloc_2451_, 3, v_l_2166_);
lean_ctor_set(v_reuseFailAlloc_2451_, 4, v_l_2166_);
v___x_2444_ = v_reuseFailAlloc_2451_;
goto v_reusejp_2443_;
}
v_reusejp_2443_:
{
lean_object* v___x_2446_; 
if (v_isShared_2318_ == 0)
{
lean_ctor_set(v___x_2317_, 4, v_l_2166_);
lean_ctor_set(v___x_2317_, 3, v_l_2166_);
lean_ctor_set(v___x_2317_, 2, v_v_2436_);
lean_ctor_set(v___x_2317_, 1, v_k_2435_);
lean_ctor_set(v___x_2317_, 0, v___x_2173_);
v___x_2446_ = v___x_2317_;
goto v_reusejp_2445_;
}
else
{
lean_object* v_reuseFailAlloc_2450_; 
v_reuseFailAlloc_2450_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2450_, 0, v___x_2173_);
lean_ctor_set(v_reuseFailAlloc_2450_, 1, v_k_2435_);
lean_ctor_set(v_reuseFailAlloc_2450_, 2, v_v_2436_);
lean_ctor_set(v_reuseFailAlloc_2450_, 3, v_l_2166_);
lean_ctor_set(v_reuseFailAlloc_2450_, 4, v_l_2166_);
v___x_2446_ = v_reuseFailAlloc_2450_;
goto v_reusejp_2445_;
}
v_reusejp_2445_:
{
lean_object* v___x_2448_; 
if (v_isShared_2434_ == 0)
{
lean_ctor_set(v___x_2433_, 4, v___x_2446_);
lean_ctor_set(v___x_2433_, 3, v___x_2444_);
lean_ctor_set(v___x_2433_, 2, v_v_2438_);
lean_ctor_set(v___x_2433_, 1, v_k_2437_);
lean_ctor_set(v___x_2433_, 0, v___x_2442_);
v___x_2448_ = v___x_2433_;
goto v_reusejp_2447_;
}
else
{
lean_object* v_reuseFailAlloc_2449_; 
v_reuseFailAlloc_2449_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2449_, 0, v___x_2442_);
lean_ctor_set(v_reuseFailAlloc_2449_, 1, v_k_2437_);
lean_ctor_set(v_reuseFailAlloc_2449_, 2, v_v_2438_);
lean_ctor_set(v_reuseFailAlloc_2449_, 3, v___x_2444_);
lean_ctor_set(v_reuseFailAlloc_2449_, 4, v___x_2446_);
v___x_2448_ = v_reuseFailAlloc_2449_;
goto v_reusejp_2447_;
}
v_reusejp_2447_:
{
return v___x_2448_;
}
}
}
}
}
}
else
{
lean_object* v_k_2462_; lean_object* v_v_2463_; lean_object* v___x_2464_; lean_object* v___x_2466_; 
v_k_2462_ = lean_ctor_get(v___x_2319_, 0);
lean_inc(v_k_2462_);
v_v_2463_ = lean_ctor_get(v___x_2319_, 1);
lean_inc(v_v_2463_);
lean_dec_ref(v___x_2319_);
v___x_2464_ = lean_unsigned_to_nat(2u);
if (v_isShared_2318_ == 0)
{
lean_ctor_set(v___x_2317_, 4, v_r_2167_);
lean_ctor_set(v___x_2317_, 3, v_l_1992_);
lean_ctor_set(v___x_2317_, 2, v_v_2463_);
lean_ctor_set(v___x_2317_, 1, v_k_2462_);
lean_ctor_set(v___x_2317_, 0, v___x_2464_);
v___x_2466_ = v___x_2317_;
goto v_reusejp_2465_;
}
else
{
lean_object* v_reuseFailAlloc_2467_; 
v_reuseFailAlloc_2467_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2467_, 0, v___x_2464_);
lean_ctor_set(v_reuseFailAlloc_2467_, 1, v_k_2462_);
lean_ctor_set(v_reuseFailAlloc_2467_, 2, v_v_2463_);
lean_ctor_set(v_reuseFailAlloc_2467_, 3, v_l_1992_);
lean_ctor_set(v_reuseFailAlloc_2467_, 4, v_r_2167_);
v___x_2466_ = v_reuseFailAlloc_2467_;
goto v_reusejp_2465_;
}
v_reusejp_2465_:
{
return v___x_2466_;
}
}
}
}
}
}
}
else
{
return v_l_1992_;
}
}
else
{
return v_r_1993_;
}
}
}
else
{
lean_object* v_impl_2474_; lean_object* v___x_2475_; 
v_impl_2474_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___redArg(v_k_1988_, v_l_1992_);
v___x_2475_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_2474_) == 0)
{
if (lean_obj_tag(v_r_1993_) == 0)
{
lean_object* v_size_2476_; lean_object* v_size_2477_; lean_object* v_k_2478_; lean_object* v_v_2479_; lean_object* v_l_2480_; lean_object* v_r_2481_; lean_object* v___x_2482_; lean_object* v___x_2483_; uint8_t v___x_2484_; 
v_size_2476_ = lean_ctor_get(v_impl_2474_, 0);
v_size_2477_ = lean_ctor_get(v_r_1993_, 0);
v_k_2478_ = lean_ctor_get(v_r_1993_, 1);
v_v_2479_ = lean_ctor_get(v_r_1993_, 2);
v_l_2480_ = lean_ctor_get(v_r_1993_, 3);
lean_inc(v_l_2480_);
v_r_2481_ = lean_ctor_get(v_r_1993_, 4);
v___x_2482_ = lean_unsigned_to_nat(3u);
v___x_2483_ = lean_nat_mul(v___x_2482_, v_size_2476_);
v___x_2484_ = lean_nat_dec_lt(v___x_2483_, v_size_2477_);
lean_dec(v___x_2483_);
if (v___x_2484_ == 0)
{
lean_object* v___x_2485_; lean_object* v___x_2486_; lean_object* v___x_2488_; 
lean_dec(v_l_2480_);
v___x_2485_ = lean_nat_add(v___x_2475_, v_size_2476_);
v___x_2486_ = lean_nat_add(v___x_2485_, v_size_2477_);
lean_dec(v___x_2485_);
if (v_isShared_1996_ == 0)
{
lean_ctor_set(v___x_1995_, 3, v_impl_2474_);
lean_ctor_set(v___x_1995_, 0, v___x_2486_);
v___x_2488_ = v___x_1995_;
goto v_reusejp_2487_;
}
else
{
lean_object* v_reuseFailAlloc_2489_; 
v_reuseFailAlloc_2489_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2489_, 0, v___x_2486_);
lean_ctor_set(v_reuseFailAlloc_2489_, 1, v_k_1990_);
lean_ctor_set(v_reuseFailAlloc_2489_, 2, v_v_1991_);
lean_ctor_set(v_reuseFailAlloc_2489_, 3, v_impl_2474_);
lean_ctor_set(v_reuseFailAlloc_2489_, 4, v_r_1993_);
v___x_2488_ = v_reuseFailAlloc_2489_;
goto v_reusejp_2487_;
}
v_reusejp_2487_:
{
return v___x_2488_;
}
}
else
{
lean_object* v___x_2491_; uint8_t v_isShared_2492_; uint8_t v_isSharedCheck_2553_; 
lean_inc(v_r_2481_);
lean_inc(v_v_2479_);
lean_inc(v_k_2478_);
lean_inc(v_size_2477_);
v_isSharedCheck_2553_ = !lean_is_exclusive(v_r_1993_);
if (v_isSharedCheck_2553_ == 0)
{
lean_object* v_unused_2554_; lean_object* v_unused_2555_; lean_object* v_unused_2556_; lean_object* v_unused_2557_; lean_object* v_unused_2558_; 
v_unused_2554_ = lean_ctor_get(v_r_1993_, 4);
lean_dec(v_unused_2554_);
v_unused_2555_ = lean_ctor_get(v_r_1993_, 3);
lean_dec(v_unused_2555_);
v_unused_2556_ = lean_ctor_get(v_r_1993_, 2);
lean_dec(v_unused_2556_);
v_unused_2557_ = lean_ctor_get(v_r_1993_, 1);
lean_dec(v_unused_2557_);
v_unused_2558_ = lean_ctor_get(v_r_1993_, 0);
lean_dec(v_unused_2558_);
v___x_2491_ = v_r_1993_;
v_isShared_2492_ = v_isSharedCheck_2553_;
goto v_resetjp_2490_;
}
else
{
lean_dec(v_r_1993_);
v___x_2491_ = lean_box(0);
v_isShared_2492_ = v_isSharedCheck_2553_;
goto v_resetjp_2490_;
}
v_resetjp_2490_:
{
lean_object* v_size_2493_; lean_object* v_k_2494_; lean_object* v_v_2495_; lean_object* v_l_2496_; lean_object* v_r_2497_; lean_object* v_size_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; uint8_t v___x_2501_; 
v_size_2493_ = lean_ctor_get(v_l_2480_, 0);
v_k_2494_ = lean_ctor_get(v_l_2480_, 1);
v_v_2495_ = lean_ctor_get(v_l_2480_, 2);
v_l_2496_ = lean_ctor_get(v_l_2480_, 3);
v_r_2497_ = lean_ctor_get(v_l_2480_, 4);
v_size_2498_ = lean_ctor_get(v_r_2481_, 0);
v___x_2499_ = lean_unsigned_to_nat(2u);
v___x_2500_ = lean_nat_mul(v___x_2499_, v_size_2498_);
v___x_2501_ = lean_nat_dec_lt(v_size_2493_, v___x_2500_);
lean_dec(v___x_2500_);
if (v___x_2501_ == 0)
{
lean_object* v___x_2503_; uint8_t v_isShared_2504_; uint8_t v_isSharedCheck_2529_; 
lean_inc(v_r_2497_);
lean_inc(v_l_2496_);
lean_inc(v_v_2495_);
lean_inc(v_k_2494_);
v_isSharedCheck_2529_ = !lean_is_exclusive(v_l_2480_);
if (v_isSharedCheck_2529_ == 0)
{
lean_object* v_unused_2530_; lean_object* v_unused_2531_; lean_object* v_unused_2532_; lean_object* v_unused_2533_; lean_object* v_unused_2534_; 
v_unused_2530_ = lean_ctor_get(v_l_2480_, 4);
lean_dec(v_unused_2530_);
v_unused_2531_ = lean_ctor_get(v_l_2480_, 3);
lean_dec(v_unused_2531_);
v_unused_2532_ = lean_ctor_get(v_l_2480_, 2);
lean_dec(v_unused_2532_);
v_unused_2533_ = lean_ctor_get(v_l_2480_, 1);
lean_dec(v_unused_2533_);
v_unused_2534_ = lean_ctor_get(v_l_2480_, 0);
lean_dec(v_unused_2534_);
v___x_2503_ = v_l_2480_;
v_isShared_2504_ = v_isSharedCheck_2529_;
goto v_resetjp_2502_;
}
else
{
lean_dec(v_l_2480_);
v___x_2503_ = lean_box(0);
v_isShared_2504_ = v_isSharedCheck_2529_;
goto v_resetjp_2502_;
}
v_resetjp_2502_:
{
lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___y_2508_; lean_object* v___y_2509_; lean_object* v___y_2510_; lean_object* v___y_2519_; 
v___x_2505_ = lean_nat_add(v___x_2475_, v_size_2476_);
v___x_2506_ = lean_nat_add(v___x_2505_, v_size_2477_);
lean_dec(v_size_2477_);
if (lean_obj_tag(v_l_2496_) == 0)
{
lean_object* v_size_2527_; 
v_size_2527_ = lean_ctor_get(v_l_2496_, 0);
lean_inc(v_size_2527_);
v___y_2519_ = v_size_2527_;
goto v___jp_2518_;
}
else
{
lean_object* v___x_2528_; 
v___x_2528_ = lean_unsigned_to_nat(0u);
v___y_2519_ = v___x_2528_;
goto v___jp_2518_;
}
v___jp_2507_:
{
lean_object* v___x_2511_; lean_object* v___x_2513_; 
v___x_2511_ = lean_nat_add(v___y_2508_, v___y_2510_);
lean_dec(v___y_2510_);
lean_dec(v___y_2508_);
if (v_isShared_2504_ == 0)
{
lean_ctor_set(v___x_2503_, 4, v_r_2481_);
lean_ctor_set(v___x_2503_, 3, v_r_2497_);
lean_ctor_set(v___x_2503_, 2, v_v_2479_);
lean_ctor_set(v___x_2503_, 1, v_k_2478_);
lean_ctor_set(v___x_2503_, 0, v___x_2511_);
v___x_2513_ = v___x_2503_;
goto v_reusejp_2512_;
}
else
{
lean_object* v_reuseFailAlloc_2517_; 
v_reuseFailAlloc_2517_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2517_, 0, v___x_2511_);
lean_ctor_set(v_reuseFailAlloc_2517_, 1, v_k_2478_);
lean_ctor_set(v_reuseFailAlloc_2517_, 2, v_v_2479_);
lean_ctor_set(v_reuseFailAlloc_2517_, 3, v_r_2497_);
lean_ctor_set(v_reuseFailAlloc_2517_, 4, v_r_2481_);
v___x_2513_ = v_reuseFailAlloc_2517_;
goto v_reusejp_2512_;
}
v_reusejp_2512_:
{
lean_object* v___x_2515_; 
if (v_isShared_2492_ == 0)
{
lean_ctor_set(v___x_2491_, 4, v___x_2513_);
lean_ctor_set(v___x_2491_, 3, v___y_2509_);
lean_ctor_set(v___x_2491_, 2, v_v_2495_);
lean_ctor_set(v___x_2491_, 1, v_k_2494_);
lean_ctor_set(v___x_2491_, 0, v___x_2506_);
v___x_2515_ = v___x_2491_;
goto v_reusejp_2514_;
}
else
{
lean_object* v_reuseFailAlloc_2516_; 
v_reuseFailAlloc_2516_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2516_, 0, v___x_2506_);
lean_ctor_set(v_reuseFailAlloc_2516_, 1, v_k_2494_);
lean_ctor_set(v_reuseFailAlloc_2516_, 2, v_v_2495_);
lean_ctor_set(v_reuseFailAlloc_2516_, 3, v___y_2509_);
lean_ctor_set(v_reuseFailAlloc_2516_, 4, v___x_2513_);
v___x_2515_ = v_reuseFailAlloc_2516_;
goto v_reusejp_2514_;
}
v_reusejp_2514_:
{
return v___x_2515_;
}
}
}
v___jp_2518_:
{
lean_object* v___x_2520_; lean_object* v___x_2522_; 
v___x_2520_ = lean_nat_add(v___x_2505_, v___y_2519_);
lean_dec(v___y_2519_);
lean_dec(v___x_2505_);
if (v_isShared_1996_ == 0)
{
lean_ctor_set(v___x_1995_, 4, v_l_2496_);
lean_ctor_set(v___x_1995_, 3, v_impl_2474_);
lean_ctor_set(v___x_1995_, 0, v___x_2520_);
v___x_2522_ = v___x_1995_;
goto v_reusejp_2521_;
}
else
{
lean_object* v_reuseFailAlloc_2526_; 
v_reuseFailAlloc_2526_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2526_, 0, v___x_2520_);
lean_ctor_set(v_reuseFailAlloc_2526_, 1, v_k_1990_);
lean_ctor_set(v_reuseFailAlloc_2526_, 2, v_v_1991_);
lean_ctor_set(v_reuseFailAlloc_2526_, 3, v_impl_2474_);
lean_ctor_set(v_reuseFailAlloc_2526_, 4, v_l_2496_);
v___x_2522_ = v_reuseFailAlloc_2526_;
goto v_reusejp_2521_;
}
v_reusejp_2521_:
{
lean_object* v___x_2523_; 
v___x_2523_ = lean_nat_add(v___x_2475_, v_size_2498_);
if (lean_obj_tag(v_r_2497_) == 0)
{
lean_object* v_size_2524_; 
v_size_2524_ = lean_ctor_get(v_r_2497_, 0);
lean_inc(v_size_2524_);
v___y_2508_ = v___x_2523_;
v___y_2509_ = v___x_2522_;
v___y_2510_ = v_size_2524_;
goto v___jp_2507_;
}
else
{
lean_object* v___x_2525_; 
v___x_2525_ = lean_unsigned_to_nat(0u);
v___y_2508_ = v___x_2523_;
v___y_2509_ = v___x_2522_;
v___y_2510_ = v___x_2525_;
goto v___jp_2507_;
}
}
}
}
}
else
{
lean_object* v___x_2535_; lean_object* v___x_2536_; lean_object* v___x_2537_; lean_object* v___x_2539_; 
lean_del_object(v___x_1995_);
v___x_2535_ = lean_nat_add(v___x_2475_, v_size_2476_);
v___x_2536_ = lean_nat_add(v___x_2535_, v_size_2477_);
lean_dec(v_size_2477_);
v___x_2537_ = lean_nat_add(v___x_2535_, v_size_2493_);
lean_dec(v___x_2535_);
lean_inc_ref(v_impl_2474_);
if (v_isShared_2492_ == 0)
{
lean_ctor_set(v___x_2491_, 4, v_l_2480_);
lean_ctor_set(v___x_2491_, 3, v_impl_2474_);
lean_ctor_set(v___x_2491_, 2, v_v_1991_);
lean_ctor_set(v___x_2491_, 1, v_k_1990_);
lean_ctor_set(v___x_2491_, 0, v___x_2537_);
v___x_2539_ = v___x_2491_;
goto v_reusejp_2538_;
}
else
{
lean_object* v_reuseFailAlloc_2552_; 
v_reuseFailAlloc_2552_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2552_, 0, v___x_2537_);
lean_ctor_set(v_reuseFailAlloc_2552_, 1, v_k_1990_);
lean_ctor_set(v_reuseFailAlloc_2552_, 2, v_v_1991_);
lean_ctor_set(v_reuseFailAlloc_2552_, 3, v_impl_2474_);
lean_ctor_set(v_reuseFailAlloc_2552_, 4, v_l_2480_);
v___x_2539_ = v_reuseFailAlloc_2552_;
goto v_reusejp_2538_;
}
v_reusejp_2538_:
{
lean_object* v___x_2541_; uint8_t v_isShared_2542_; uint8_t v_isSharedCheck_2546_; 
v_isSharedCheck_2546_ = !lean_is_exclusive(v_impl_2474_);
if (v_isSharedCheck_2546_ == 0)
{
lean_object* v_unused_2547_; lean_object* v_unused_2548_; lean_object* v_unused_2549_; lean_object* v_unused_2550_; lean_object* v_unused_2551_; 
v_unused_2547_ = lean_ctor_get(v_impl_2474_, 4);
lean_dec(v_unused_2547_);
v_unused_2548_ = lean_ctor_get(v_impl_2474_, 3);
lean_dec(v_unused_2548_);
v_unused_2549_ = lean_ctor_get(v_impl_2474_, 2);
lean_dec(v_unused_2549_);
v_unused_2550_ = lean_ctor_get(v_impl_2474_, 1);
lean_dec(v_unused_2550_);
v_unused_2551_ = lean_ctor_get(v_impl_2474_, 0);
lean_dec(v_unused_2551_);
v___x_2541_ = v_impl_2474_;
v_isShared_2542_ = v_isSharedCheck_2546_;
goto v_resetjp_2540_;
}
else
{
lean_dec(v_impl_2474_);
v___x_2541_ = lean_box(0);
v_isShared_2542_ = v_isSharedCheck_2546_;
goto v_resetjp_2540_;
}
v_resetjp_2540_:
{
lean_object* v___x_2544_; 
if (v_isShared_2542_ == 0)
{
lean_ctor_set(v___x_2541_, 4, v_r_2481_);
lean_ctor_set(v___x_2541_, 3, v___x_2539_);
lean_ctor_set(v___x_2541_, 2, v_v_2479_);
lean_ctor_set(v___x_2541_, 1, v_k_2478_);
lean_ctor_set(v___x_2541_, 0, v___x_2536_);
v___x_2544_ = v___x_2541_;
goto v_reusejp_2543_;
}
else
{
lean_object* v_reuseFailAlloc_2545_; 
v_reuseFailAlloc_2545_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2545_, 0, v___x_2536_);
lean_ctor_set(v_reuseFailAlloc_2545_, 1, v_k_2478_);
lean_ctor_set(v_reuseFailAlloc_2545_, 2, v_v_2479_);
lean_ctor_set(v_reuseFailAlloc_2545_, 3, v___x_2539_);
lean_ctor_set(v_reuseFailAlloc_2545_, 4, v_r_2481_);
v___x_2544_ = v_reuseFailAlloc_2545_;
goto v_reusejp_2543_;
}
v_reusejp_2543_:
{
return v___x_2544_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_2559_; lean_object* v___x_2560_; lean_object* v___x_2562_; 
v_size_2559_ = lean_ctor_get(v_impl_2474_, 0);
v___x_2560_ = lean_nat_add(v___x_2475_, v_size_2559_);
if (v_isShared_1996_ == 0)
{
lean_ctor_set(v___x_1995_, 3, v_impl_2474_);
lean_ctor_set(v___x_1995_, 0, v___x_2560_);
v___x_2562_ = v___x_1995_;
goto v_reusejp_2561_;
}
else
{
lean_object* v_reuseFailAlloc_2563_; 
v_reuseFailAlloc_2563_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2563_, 0, v___x_2560_);
lean_ctor_set(v_reuseFailAlloc_2563_, 1, v_k_1990_);
lean_ctor_set(v_reuseFailAlloc_2563_, 2, v_v_1991_);
lean_ctor_set(v_reuseFailAlloc_2563_, 3, v_impl_2474_);
lean_ctor_set(v_reuseFailAlloc_2563_, 4, v_r_1993_);
v___x_2562_ = v_reuseFailAlloc_2563_;
goto v_reusejp_2561_;
}
v_reusejp_2561_:
{
return v___x_2562_;
}
}
}
else
{
if (lean_obj_tag(v_r_1993_) == 0)
{
lean_object* v_l_2564_; 
v_l_2564_ = lean_ctor_get(v_r_1993_, 3);
lean_inc(v_l_2564_);
if (lean_obj_tag(v_l_2564_) == 0)
{
lean_object* v_r_2565_; 
v_r_2565_ = lean_ctor_get(v_r_1993_, 4);
lean_inc(v_r_2565_);
if (lean_obj_tag(v_r_2565_) == 0)
{
lean_object* v_size_2566_; lean_object* v_k_2567_; lean_object* v_v_2568_; lean_object* v___x_2570_; uint8_t v_isShared_2571_; uint8_t v_isSharedCheck_2581_; 
v_size_2566_ = lean_ctor_get(v_r_1993_, 0);
v_k_2567_ = lean_ctor_get(v_r_1993_, 1);
v_v_2568_ = lean_ctor_get(v_r_1993_, 2);
v_isSharedCheck_2581_ = !lean_is_exclusive(v_r_1993_);
if (v_isSharedCheck_2581_ == 0)
{
lean_object* v_unused_2582_; lean_object* v_unused_2583_; 
v_unused_2582_ = lean_ctor_get(v_r_1993_, 4);
lean_dec(v_unused_2582_);
v_unused_2583_ = lean_ctor_get(v_r_1993_, 3);
lean_dec(v_unused_2583_);
v___x_2570_ = v_r_1993_;
v_isShared_2571_ = v_isSharedCheck_2581_;
goto v_resetjp_2569_;
}
else
{
lean_inc(v_v_2568_);
lean_inc(v_k_2567_);
lean_inc(v_size_2566_);
lean_dec(v_r_1993_);
v___x_2570_ = lean_box(0);
v_isShared_2571_ = v_isSharedCheck_2581_;
goto v_resetjp_2569_;
}
v_resetjp_2569_:
{
lean_object* v_size_2572_; lean_object* v___x_2573_; lean_object* v___x_2574_; lean_object* v___x_2576_; 
v_size_2572_ = lean_ctor_get(v_l_2564_, 0);
v___x_2573_ = lean_nat_add(v___x_2475_, v_size_2566_);
lean_dec(v_size_2566_);
v___x_2574_ = lean_nat_add(v___x_2475_, v_size_2572_);
if (v_isShared_2571_ == 0)
{
lean_ctor_set(v___x_2570_, 4, v_l_2564_);
lean_ctor_set(v___x_2570_, 3, v_impl_2474_);
lean_ctor_set(v___x_2570_, 2, v_v_1991_);
lean_ctor_set(v___x_2570_, 1, v_k_1990_);
lean_ctor_set(v___x_2570_, 0, v___x_2574_);
v___x_2576_ = v___x_2570_;
goto v_reusejp_2575_;
}
else
{
lean_object* v_reuseFailAlloc_2580_; 
v_reuseFailAlloc_2580_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2580_, 0, v___x_2574_);
lean_ctor_set(v_reuseFailAlloc_2580_, 1, v_k_1990_);
lean_ctor_set(v_reuseFailAlloc_2580_, 2, v_v_1991_);
lean_ctor_set(v_reuseFailAlloc_2580_, 3, v_impl_2474_);
lean_ctor_set(v_reuseFailAlloc_2580_, 4, v_l_2564_);
v___x_2576_ = v_reuseFailAlloc_2580_;
goto v_reusejp_2575_;
}
v_reusejp_2575_:
{
lean_object* v___x_2578_; 
if (v_isShared_1996_ == 0)
{
lean_ctor_set(v___x_1995_, 4, v_r_2565_);
lean_ctor_set(v___x_1995_, 3, v___x_2576_);
lean_ctor_set(v___x_1995_, 2, v_v_2568_);
lean_ctor_set(v___x_1995_, 1, v_k_2567_);
lean_ctor_set(v___x_1995_, 0, v___x_2573_);
v___x_2578_ = v___x_1995_;
goto v_reusejp_2577_;
}
else
{
lean_object* v_reuseFailAlloc_2579_; 
v_reuseFailAlloc_2579_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2579_, 0, v___x_2573_);
lean_ctor_set(v_reuseFailAlloc_2579_, 1, v_k_2567_);
lean_ctor_set(v_reuseFailAlloc_2579_, 2, v_v_2568_);
lean_ctor_set(v_reuseFailAlloc_2579_, 3, v___x_2576_);
lean_ctor_set(v_reuseFailAlloc_2579_, 4, v_r_2565_);
v___x_2578_ = v_reuseFailAlloc_2579_;
goto v_reusejp_2577_;
}
v_reusejp_2577_:
{
return v___x_2578_;
}
}
}
}
else
{
lean_object* v_k_2584_; lean_object* v_v_2585_; lean_object* v___x_2587_; uint8_t v_isShared_2588_; uint8_t v_isSharedCheck_2608_; 
v_k_2584_ = lean_ctor_get(v_r_1993_, 1);
v_v_2585_ = lean_ctor_get(v_r_1993_, 2);
v_isSharedCheck_2608_ = !lean_is_exclusive(v_r_1993_);
if (v_isSharedCheck_2608_ == 0)
{
lean_object* v_unused_2609_; lean_object* v_unused_2610_; lean_object* v_unused_2611_; 
v_unused_2609_ = lean_ctor_get(v_r_1993_, 4);
lean_dec(v_unused_2609_);
v_unused_2610_ = lean_ctor_get(v_r_1993_, 3);
lean_dec(v_unused_2610_);
v_unused_2611_ = lean_ctor_get(v_r_1993_, 0);
lean_dec(v_unused_2611_);
v___x_2587_ = v_r_1993_;
v_isShared_2588_ = v_isSharedCheck_2608_;
goto v_resetjp_2586_;
}
else
{
lean_inc(v_v_2585_);
lean_inc(v_k_2584_);
lean_dec(v_r_1993_);
v___x_2587_ = lean_box(0);
v_isShared_2588_ = v_isSharedCheck_2608_;
goto v_resetjp_2586_;
}
v_resetjp_2586_:
{
lean_object* v_k_2589_; lean_object* v_v_2590_; lean_object* v___x_2592_; uint8_t v_isShared_2593_; uint8_t v_isSharedCheck_2604_; 
v_k_2589_ = lean_ctor_get(v_l_2564_, 1);
v_v_2590_ = lean_ctor_get(v_l_2564_, 2);
v_isSharedCheck_2604_ = !lean_is_exclusive(v_l_2564_);
if (v_isSharedCheck_2604_ == 0)
{
lean_object* v_unused_2605_; lean_object* v_unused_2606_; lean_object* v_unused_2607_; 
v_unused_2605_ = lean_ctor_get(v_l_2564_, 4);
lean_dec(v_unused_2605_);
v_unused_2606_ = lean_ctor_get(v_l_2564_, 3);
lean_dec(v_unused_2606_);
v_unused_2607_ = lean_ctor_get(v_l_2564_, 0);
lean_dec(v_unused_2607_);
v___x_2592_ = v_l_2564_;
v_isShared_2593_ = v_isSharedCheck_2604_;
goto v_resetjp_2591_;
}
else
{
lean_inc(v_v_2590_);
lean_inc(v_k_2589_);
lean_dec(v_l_2564_);
v___x_2592_ = lean_box(0);
v_isShared_2593_ = v_isSharedCheck_2604_;
goto v_resetjp_2591_;
}
v_resetjp_2591_:
{
lean_object* v___x_2594_; lean_object* v___x_2596_; 
v___x_2594_ = lean_unsigned_to_nat(3u);
if (v_isShared_2593_ == 0)
{
lean_ctor_set(v___x_2592_, 4, v_r_2565_);
lean_ctor_set(v___x_2592_, 3, v_r_2565_);
lean_ctor_set(v___x_2592_, 2, v_v_1991_);
lean_ctor_set(v___x_2592_, 1, v_k_1990_);
lean_ctor_set(v___x_2592_, 0, v___x_2475_);
v___x_2596_ = v___x_2592_;
goto v_reusejp_2595_;
}
else
{
lean_object* v_reuseFailAlloc_2603_; 
v_reuseFailAlloc_2603_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2603_, 0, v___x_2475_);
lean_ctor_set(v_reuseFailAlloc_2603_, 1, v_k_1990_);
lean_ctor_set(v_reuseFailAlloc_2603_, 2, v_v_1991_);
lean_ctor_set(v_reuseFailAlloc_2603_, 3, v_r_2565_);
lean_ctor_set(v_reuseFailAlloc_2603_, 4, v_r_2565_);
v___x_2596_ = v_reuseFailAlloc_2603_;
goto v_reusejp_2595_;
}
v_reusejp_2595_:
{
lean_object* v___x_2598_; 
if (v_isShared_2588_ == 0)
{
lean_ctor_set(v___x_2587_, 3, v_r_2565_);
lean_ctor_set(v___x_2587_, 0, v___x_2475_);
v___x_2598_ = v___x_2587_;
goto v_reusejp_2597_;
}
else
{
lean_object* v_reuseFailAlloc_2602_; 
v_reuseFailAlloc_2602_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2602_, 0, v___x_2475_);
lean_ctor_set(v_reuseFailAlloc_2602_, 1, v_k_2584_);
lean_ctor_set(v_reuseFailAlloc_2602_, 2, v_v_2585_);
lean_ctor_set(v_reuseFailAlloc_2602_, 3, v_r_2565_);
lean_ctor_set(v_reuseFailAlloc_2602_, 4, v_r_2565_);
v___x_2598_ = v_reuseFailAlloc_2602_;
goto v_reusejp_2597_;
}
v_reusejp_2597_:
{
lean_object* v___x_2600_; 
if (v_isShared_1996_ == 0)
{
lean_ctor_set(v___x_1995_, 4, v___x_2598_);
lean_ctor_set(v___x_1995_, 3, v___x_2596_);
lean_ctor_set(v___x_1995_, 2, v_v_2590_);
lean_ctor_set(v___x_1995_, 1, v_k_2589_);
lean_ctor_set(v___x_1995_, 0, v___x_2594_);
v___x_2600_ = v___x_1995_;
goto v_reusejp_2599_;
}
else
{
lean_object* v_reuseFailAlloc_2601_; 
v_reuseFailAlloc_2601_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2601_, 0, v___x_2594_);
lean_ctor_set(v_reuseFailAlloc_2601_, 1, v_k_2589_);
lean_ctor_set(v_reuseFailAlloc_2601_, 2, v_v_2590_);
lean_ctor_set(v_reuseFailAlloc_2601_, 3, v___x_2596_);
lean_ctor_set(v_reuseFailAlloc_2601_, 4, v___x_2598_);
v___x_2600_ = v_reuseFailAlloc_2601_;
goto v_reusejp_2599_;
}
v_reusejp_2599_:
{
return v___x_2600_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_2612_; 
v_r_2612_ = lean_ctor_get(v_r_1993_, 4);
lean_inc(v_r_2612_);
if (lean_obj_tag(v_r_2612_) == 0)
{
lean_object* v_k_2613_; lean_object* v_v_2614_; lean_object* v___x_2616_; uint8_t v_isShared_2617_; uint8_t v_isSharedCheck_2625_; 
v_k_2613_ = lean_ctor_get(v_r_1993_, 1);
v_v_2614_ = lean_ctor_get(v_r_1993_, 2);
v_isSharedCheck_2625_ = !lean_is_exclusive(v_r_1993_);
if (v_isSharedCheck_2625_ == 0)
{
lean_object* v_unused_2626_; lean_object* v_unused_2627_; lean_object* v_unused_2628_; 
v_unused_2626_ = lean_ctor_get(v_r_1993_, 4);
lean_dec(v_unused_2626_);
v_unused_2627_ = lean_ctor_get(v_r_1993_, 3);
lean_dec(v_unused_2627_);
v_unused_2628_ = lean_ctor_get(v_r_1993_, 0);
lean_dec(v_unused_2628_);
v___x_2616_ = v_r_1993_;
v_isShared_2617_ = v_isSharedCheck_2625_;
goto v_resetjp_2615_;
}
else
{
lean_inc(v_v_2614_);
lean_inc(v_k_2613_);
lean_dec(v_r_1993_);
v___x_2616_ = lean_box(0);
v_isShared_2617_ = v_isSharedCheck_2625_;
goto v_resetjp_2615_;
}
v_resetjp_2615_:
{
lean_object* v___x_2618_; lean_object* v___x_2620_; 
v___x_2618_ = lean_unsigned_to_nat(3u);
if (v_isShared_2617_ == 0)
{
lean_ctor_set(v___x_2616_, 4, v_l_2564_);
lean_ctor_set(v___x_2616_, 2, v_v_1991_);
lean_ctor_set(v___x_2616_, 1, v_k_1990_);
lean_ctor_set(v___x_2616_, 0, v___x_2475_);
v___x_2620_ = v___x_2616_;
goto v_reusejp_2619_;
}
else
{
lean_object* v_reuseFailAlloc_2624_; 
v_reuseFailAlloc_2624_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2624_, 0, v___x_2475_);
lean_ctor_set(v_reuseFailAlloc_2624_, 1, v_k_1990_);
lean_ctor_set(v_reuseFailAlloc_2624_, 2, v_v_1991_);
lean_ctor_set(v_reuseFailAlloc_2624_, 3, v_l_2564_);
lean_ctor_set(v_reuseFailAlloc_2624_, 4, v_l_2564_);
v___x_2620_ = v_reuseFailAlloc_2624_;
goto v_reusejp_2619_;
}
v_reusejp_2619_:
{
lean_object* v___x_2622_; 
if (v_isShared_1996_ == 0)
{
lean_ctor_set(v___x_1995_, 4, v_r_2612_);
lean_ctor_set(v___x_1995_, 3, v___x_2620_);
lean_ctor_set(v___x_1995_, 2, v_v_2614_);
lean_ctor_set(v___x_1995_, 1, v_k_2613_);
lean_ctor_set(v___x_1995_, 0, v___x_2618_);
v___x_2622_ = v___x_1995_;
goto v_reusejp_2621_;
}
else
{
lean_object* v_reuseFailAlloc_2623_; 
v_reuseFailAlloc_2623_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2623_, 0, v___x_2618_);
lean_ctor_set(v_reuseFailAlloc_2623_, 1, v_k_2613_);
lean_ctor_set(v_reuseFailAlloc_2623_, 2, v_v_2614_);
lean_ctor_set(v_reuseFailAlloc_2623_, 3, v___x_2620_);
lean_ctor_set(v_reuseFailAlloc_2623_, 4, v_r_2612_);
v___x_2622_ = v_reuseFailAlloc_2623_;
goto v_reusejp_2621_;
}
v_reusejp_2621_:
{
return v___x_2622_;
}
}
}
}
else
{
lean_object* v_size_2629_; lean_object* v_k_2630_; lean_object* v_v_2631_; lean_object* v___x_2633_; uint8_t v_isShared_2634_; uint8_t v_isSharedCheck_2642_; 
v_size_2629_ = lean_ctor_get(v_r_1993_, 0);
v_k_2630_ = lean_ctor_get(v_r_1993_, 1);
v_v_2631_ = lean_ctor_get(v_r_1993_, 2);
v_isSharedCheck_2642_ = !lean_is_exclusive(v_r_1993_);
if (v_isSharedCheck_2642_ == 0)
{
lean_object* v_unused_2643_; lean_object* v_unused_2644_; 
v_unused_2643_ = lean_ctor_get(v_r_1993_, 4);
lean_dec(v_unused_2643_);
v_unused_2644_ = lean_ctor_get(v_r_1993_, 3);
lean_dec(v_unused_2644_);
v___x_2633_ = v_r_1993_;
v_isShared_2634_ = v_isSharedCheck_2642_;
goto v_resetjp_2632_;
}
else
{
lean_inc(v_v_2631_);
lean_inc(v_k_2630_);
lean_inc(v_size_2629_);
lean_dec(v_r_1993_);
v___x_2633_ = lean_box(0);
v_isShared_2634_ = v_isSharedCheck_2642_;
goto v_resetjp_2632_;
}
v_resetjp_2632_:
{
lean_object* v___x_2636_; 
if (v_isShared_2634_ == 0)
{
lean_ctor_set(v___x_2633_, 3, v_r_2612_);
v___x_2636_ = v___x_2633_;
goto v_reusejp_2635_;
}
else
{
lean_object* v_reuseFailAlloc_2641_; 
v_reuseFailAlloc_2641_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2641_, 0, v_size_2629_);
lean_ctor_set(v_reuseFailAlloc_2641_, 1, v_k_2630_);
lean_ctor_set(v_reuseFailAlloc_2641_, 2, v_v_2631_);
lean_ctor_set(v_reuseFailAlloc_2641_, 3, v_r_2612_);
lean_ctor_set(v_reuseFailAlloc_2641_, 4, v_r_2612_);
v___x_2636_ = v_reuseFailAlloc_2641_;
goto v_reusejp_2635_;
}
v_reusejp_2635_:
{
lean_object* v___x_2637_; lean_object* v___x_2639_; 
v___x_2637_ = lean_unsigned_to_nat(2u);
if (v_isShared_1996_ == 0)
{
lean_ctor_set(v___x_1995_, 4, v___x_2636_);
lean_ctor_set(v___x_1995_, 3, v_r_2612_);
lean_ctor_set(v___x_1995_, 0, v___x_2637_);
v___x_2639_ = v___x_1995_;
goto v_reusejp_2638_;
}
else
{
lean_object* v_reuseFailAlloc_2640_; 
v_reuseFailAlloc_2640_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2640_, 0, v___x_2637_);
lean_ctor_set(v_reuseFailAlloc_2640_, 1, v_k_1990_);
lean_ctor_set(v_reuseFailAlloc_2640_, 2, v_v_1991_);
lean_ctor_set(v_reuseFailAlloc_2640_, 3, v_r_2612_);
lean_ctor_set(v_reuseFailAlloc_2640_, 4, v___x_2636_);
v___x_2639_ = v_reuseFailAlloc_2640_;
goto v_reusejp_2638_;
}
v_reusejp_2638_:
{
return v___x_2639_;
}
}
}
}
}
}
else
{
lean_object* v___x_2646_; 
if (v_isShared_1996_ == 0)
{
lean_ctor_set(v___x_1995_, 3, v_r_1993_);
lean_ctor_set(v___x_1995_, 0, v___x_2475_);
v___x_2646_ = v___x_1995_;
goto v_reusejp_2645_;
}
else
{
lean_object* v_reuseFailAlloc_2647_; 
v_reuseFailAlloc_2647_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2647_, 0, v___x_2475_);
lean_ctor_set(v_reuseFailAlloc_2647_, 1, v_k_1990_);
lean_ctor_set(v_reuseFailAlloc_2647_, 2, v_v_1991_);
lean_ctor_set(v_reuseFailAlloc_2647_, 3, v_r_1993_);
lean_ctor_set(v_reuseFailAlloc_2647_, 4, v_r_1993_);
v___x_2646_ = v_reuseFailAlloc_2647_;
goto v_reusejp_2645_;
}
v_reusejp_2645_:
{
return v___x_2646_;
}
}
}
}
}
}
else
{
return v_t_1989_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___redArg___boxed(lean_object* v_k_2650_, lean_object* v_t_2651_){
_start:
{
lean_object* v_res_2652_; 
v_res_2652_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___redArg(v_k_2650_, v_t_2651_);
lean_dec(v_k_2650_);
return v_res_2652_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0(lean_object* v_id_2658_, lean_object* v___y_2659_){
_start:
{
lean_object* v___x_2661_; lean_object* v_receivers_2662_; lean_object* v___x_2663_; 
v___x_2661_ = lean_st_ref_get(v___y_2659_);
v_receivers_2662_ = lean_ctor_get(v___x_2661_, 7);
v___x_2663_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(v_receivers_2662_, v_id_2658_);
if (lean_obj_tag(v___x_2663_) == 0)
{
lean_object* v___x_2664_; lean_object* v___x_2665_; 
lean_dec(v___x_2661_);
v___x_2664_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___closed__0));
v___x_2665_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2665_, 0, v___x_2664_);
return v___x_2665_;
}
else
{
lean_object* v_val_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; 
v_val_2666_ = lean_ctor_get(v___x_2663_, 0);
lean_inc(v_val_2666_);
lean_dec_ref_known(v___x_2663_, 1);
v___x_2667_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2667_, 0, v___x_2661_);
lean_ctor_set(v___x_2667_, 1, v_val_2666_);
v___x_2668_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2___redArg(v___x_2667_, v___y_2659_);
if (lean_obj_tag(v___x_2668_) == 0)
{
lean_object* v_a_2669_; lean_object* v___x_2671_; uint8_t v_isShared_2672_; uint8_t v_isSharedCheck_2698_; 
v_a_2669_ = lean_ctor_get(v___x_2668_, 0);
v_isSharedCheck_2698_ = !lean_is_exclusive(v___x_2668_);
if (v_isSharedCheck_2698_ == 0)
{
v___x_2671_ = v___x_2668_;
v_isShared_2672_ = v_isSharedCheck_2698_;
goto v_resetjp_2670_;
}
else
{
lean_inc(v_a_2669_);
lean_dec(v___x_2668_);
v___x_2671_ = lean_box(0);
v_isShared_2672_ = v_isSharedCheck_2698_;
goto v_resetjp_2670_;
}
v_resetjp_2670_:
{
lean_object* v_fst_2673_; lean_object* v_producers_2674_; lean_object* v_waiters_2675_; lean_object* v_capacity_2676_; lean_object* v_size_2677_; lean_object* v_buffer_2678_; lean_object* v_write_2679_; lean_object* v_read_2680_; lean_object* v_receivers_2681_; lean_object* v_nextId_2682_; uint8_t v_closed_2683_; lean_object* v_pos_2684_; lean_object* v___x_2686_; uint8_t v_isShared_2687_; uint8_t v_isSharedCheck_2697_; 
v_fst_2673_ = lean_ctor_get(v_a_2669_, 0);
lean_inc(v_fst_2673_);
lean_dec(v_a_2669_);
v_producers_2674_ = lean_ctor_get(v_fst_2673_, 0);
v_waiters_2675_ = lean_ctor_get(v_fst_2673_, 1);
v_capacity_2676_ = lean_ctor_get(v_fst_2673_, 2);
v_size_2677_ = lean_ctor_get(v_fst_2673_, 3);
v_buffer_2678_ = lean_ctor_get(v_fst_2673_, 4);
v_write_2679_ = lean_ctor_get(v_fst_2673_, 5);
v_read_2680_ = lean_ctor_get(v_fst_2673_, 6);
v_receivers_2681_ = lean_ctor_get(v_fst_2673_, 7);
v_nextId_2682_ = lean_ctor_get(v_fst_2673_, 8);
v_closed_2683_ = lean_ctor_get_uint8(v_fst_2673_, sizeof(void*)*10);
v_pos_2684_ = lean_ctor_get(v_fst_2673_, 9);
v_isSharedCheck_2697_ = !lean_is_exclusive(v_fst_2673_);
if (v_isSharedCheck_2697_ == 0)
{
v___x_2686_ = v_fst_2673_;
v_isShared_2687_ = v_isSharedCheck_2697_;
goto v_resetjp_2685_;
}
else
{
lean_inc(v_pos_2684_);
lean_inc(v_nextId_2682_);
lean_inc(v_receivers_2681_);
lean_inc(v_read_2680_);
lean_inc(v_write_2679_);
lean_inc(v_buffer_2678_);
lean_inc(v_size_2677_);
lean_inc(v_capacity_2676_);
lean_inc(v_waiters_2675_);
lean_inc(v_producers_2674_);
lean_dec(v_fst_2673_);
v___x_2686_ = lean_box(0);
v_isShared_2687_ = v_isSharedCheck_2697_;
goto v_resetjp_2685_;
}
v_resetjp_2685_:
{
lean_object* v___x_2688_; lean_object* v___x_2690_; 
v___x_2688_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___redArg(v_id_2658_, v_receivers_2681_);
if (v_isShared_2687_ == 0)
{
lean_ctor_set(v___x_2686_, 7, v___x_2688_);
v___x_2690_ = v___x_2686_;
goto v_reusejp_2689_;
}
else
{
lean_object* v_reuseFailAlloc_2696_; 
v_reuseFailAlloc_2696_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_2696_, 0, v_producers_2674_);
lean_ctor_set(v_reuseFailAlloc_2696_, 1, v_waiters_2675_);
lean_ctor_set(v_reuseFailAlloc_2696_, 2, v_capacity_2676_);
lean_ctor_set(v_reuseFailAlloc_2696_, 3, v_size_2677_);
lean_ctor_set(v_reuseFailAlloc_2696_, 4, v_buffer_2678_);
lean_ctor_set(v_reuseFailAlloc_2696_, 5, v_write_2679_);
lean_ctor_set(v_reuseFailAlloc_2696_, 6, v_read_2680_);
lean_ctor_set(v_reuseFailAlloc_2696_, 7, v___x_2688_);
lean_ctor_set(v_reuseFailAlloc_2696_, 8, v_nextId_2682_);
lean_ctor_set(v_reuseFailAlloc_2696_, 9, v_pos_2684_);
lean_ctor_set_uint8(v_reuseFailAlloc_2696_, sizeof(void*)*10, v_closed_2683_);
v___x_2690_ = v_reuseFailAlloc_2696_;
goto v_reusejp_2689_;
}
v_reusejp_2689_:
{
lean_object* v___x_2691_; lean_object* v___x_2692_; lean_object* v___x_2694_; 
v___x_2691_ = lean_st_ref_swap(v___y_2659_, v___x_2690_);
lean_dec(v___x_2691_);
v___x_2692_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___closed__1));
if (v_isShared_2672_ == 0)
{
lean_ctor_set(v___x_2671_, 0, v___x_2692_);
v___x_2694_ = v___x_2671_;
goto v_reusejp_2693_;
}
else
{
lean_object* v_reuseFailAlloc_2695_; 
v_reuseFailAlloc_2695_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2695_, 0, v___x_2692_);
v___x_2694_ = v_reuseFailAlloc_2695_;
goto v_reusejp_2693_;
}
v_reusejp_2693_:
{
return v___x_2694_;
}
}
}
}
}
else
{
lean_object* v_a_2699_; lean_object* v___x_2701_; uint8_t v_isShared_2702_; uint8_t v_isSharedCheck_2706_; 
v_a_2699_ = lean_ctor_get(v___x_2668_, 0);
v_isSharedCheck_2706_ = !lean_is_exclusive(v___x_2668_);
if (v_isSharedCheck_2706_ == 0)
{
v___x_2701_ = v___x_2668_;
v_isShared_2702_ = v_isSharedCheck_2706_;
goto v_resetjp_2700_;
}
else
{
lean_inc(v_a_2699_);
lean_dec(v___x_2668_);
v___x_2701_ = lean_box(0);
v_isShared_2702_ = v_isSharedCheck_2706_;
goto v_resetjp_2700_;
}
v_resetjp_2700_:
{
lean_object* v___x_2704_; 
if (v_isShared_2702_ == 0)
{
v___x_2704_ = v___x_2701_;
goto v_reusejp_2703_;
}
else
{
lean_object* v_reuseFailAlloc_2705_; 
v_reuseFailAlloc_2705_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2705_, 0, v_a_2699_);
v___x_2704_ = v_reuseFailAlloc_2705_;
goto v_reusejp_2703_;
}
v_reusejp_2703_:
{
return v___x_2704_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___boxed(lean_object* v_id_2707_, lean_object* v___y_2708_, lean_object* v___y_2709_){
_start:
{
lean_object* v_res_2710_; 
v_res_2710_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0(v_id_2707_, v___y_2708_);
lean_dec(v___y_2708_);
lean_dec(v_id_2707_);
return v_res_2710_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg(lean_object* v_bd_2711_){
_start:
{
lean_object* v_state_2713_; lean_object* v_id_2714_; lean_object* v___f_2715_; lean_object* v___x_2716_; 
v_state_2713_ = lean_ctor_get(v_bd_2711_, 0);
lean_inc_ref(v_state_2713_);
v_id_2714_ = lean_ctor_get(v_bd_2711_, 1);
lean_inc(v_id_2714_);
lean_dec_ref(v_bd_2711_);
v___f_2715_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2715_, 0, v_id_2714_);
v___x_2716_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1___redArg(v_state_2713_, v___f_2715_);
if (lean_obj_tag(v___x_2716_) == 0)
{
lean_object* v_a_2717_; lean_object* v___x_2719_; uint8_t v_isShared_2720_; uint8_t v_isSharedCheck_2741_; 
v_a_2717_ = lean_ctor_get(v___x_2716_, 0);
v_isSharedCheck_2741_ = !lean_is_exclusive(v___x_2716_);
if (v_isSharedCheck_2741_ == 0)
{
v___x_2719_ = v___x_2716_;
v_isShared_2720_ = v_isSharedCheck_2741_;
goto v_resetjp_2718_;
}
else
{
lean_inc(v_a_2717_);
lean_dec(v___x_2716_);
v___x_2719_ = lean_box(0);
v_isShared_2720_ = v_isSharedCheck_2741_;
goto v_resetjp_2718_;
}
v_resetjp_2718_:
{
lean_object* v___y_2722_; 
if (lean_obj_tag(v_a_2717_) == 0)
{
lean_object* v_a_2727_; uint8_t v___x_2728_; 
v_a_2727_ = lean_ctor_get(v_a_2717_, 0);
lean_inc(v_a_2727_);
lean_dec_ref_known(v_a_2717_, 1);
v___x_2728_ = lean_unbox(v_a_2727_);
lean_dec(v_a_2727_);
switch(v___x_2728_)
{
case 0:
{
lean_object* v___x_2729_; 
v___x_2729_ = ((lean_object*)(l_Std_instToStringBroadcastError___lam__0___closed__0));
v___y_2722_ = v___x_2729_;
goto v___jp_2721_;
}
case 1:
{
lean_object* v___x_2730_; 
v___x_2730_ = ((lean_object*)(l_Std_instToStringBroadcastError___lam__0___closed__1));
v___y_2722_ = v___x_2730_;
goto v___jp_2721_;
}
default: 
{
lean_object* v___x_2731_; 
v___x_2731_ = ((lean_object*)(l_Std_instToStringBroadcastError___lam__0___closed__2));
v___y_2722_ = v___x_2731_;
goto v___jp_2721_;
}
}
}
else
{
lean_object* v___x_2733_; uint8_t v_isShared_2734_; uint8_t v_isSharedCheck_2739_; 
lean_del_object(v___x_2719_);
v_isSharedCheck_2739_ = !lean_is_exclusive(v_a_2717_);
if (v_isSharedCheck_2739_ == 0)
{
lean_object* v_unused_2740_; 
v_unused_2740_ = lean_ctor_get(v_a_2717_, 0);
lean_dec(v_unused_2740_);
v___x_2733_ = v_a_2717_;
v_isShared_2734_ = v_isSharedCheck_2739_;
goto v_resetjp_2732_;
}
else
{
lean_dec(v_a_2717_);
v___x_2733_ = lean_box(0);
v_isShared_2734_ = v_isSharedCheck_2739_;
goto v_resetjp_2732_;
}
v_resetjp_2732_:
{
lean_object* v___x_2735_; lean_object* v___x_2737_; 
v___x_2735_ = lean_box(0);
if (v_isShared_2734_ == 0)
{
lean_ctor_set_tag(v___x_2733_, 0);
lean_ctor_set(v___x_2733_, 0, v___x_2735_);
v___x_2737_ = v___x_2733_;
goto v_reusejp_2736_;
}
else
{
lean_object* v_reuseFailAlloc_2738_; 
v_reuseFailAlloc_2738_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2738_, 0, v___x_2735_);
v___x_2737_ = v_reuseFailAlloc_2738_;
goto v_reusejp_2736_;
}
v_reusejp_2736_:
{
return v___x_2737_;
}
}
}
v___jp_2721_:
{
lean_object* v___x_2723_; lean_object* v___x_2725_; 
lean_inc_ref(v___y_2722_);
v___x_2723_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_2723_, 0, v___y_2722_);
if (v_isShared_2720_ == 0)
{
lean_ctor_set_tag(v___x_2719_, 1);
lean_ctor_set(v___x_2719_, 0, v___x_2723_);
v___x_2725_ = v___x_2719_;
goto v_reusejp_2724_;
}
else
{
lean_object* v_reuseFailAlloc_2726_; 
v_reuseFailAlloc_2726_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2726_, 0, v___x_2723_);
v___x_2725_ = v_reuseFailAlloc_2726_;
goto v_reusejp_2724_;
}
v_reusejp_2724_:
{
return v___x_2725_;
}
}
}
}
else
{
lean_object* v_a_2742_; lean_object* v___x_2744_; uint8_t v_isShared_2745_; uint8_t v_isSharedCheck_2749_; 
v_a_2742_ = lean_ctor_get(v___x_2716_, 0);
v_isSharedCheck_2749_ = !lean_is_exclusive(v___x_2716_);
if (v_isSharedCheck_2749_ == 0)
{
v___x_2744_ = v___x_2716_;
v_isShared_2745_ = v_isSharedCheck_2749_;
goto v_resetjp_2743_;
}
else
{
lean_inc(v_a_2742_);
lean_dec(v___x_2716_);
v___x_2744_ = lean_box(0);
v_isShared_2745_ = v_isSharedCheck_2749_;
goto v_resetjp_2743_;
}
v_resetjp_2743_:
{
lean_object* v___x_2747_; 
if (v_isShared_2745_ == 0)
{
v___x_2747_ = v___x_2744_;
goto v_reusejp_2746_;
}
else
{
lean_object* v_reuseFailAlloc_2748_; 
v_reuseFailAlloc_2748_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2748_, 0, v_a_2742_);
v___x_2747_ = v_reuseFailAlloc_2748_;
goto v_reusejp_2746_;
}
v_reusejp_2746_:
{
return v___x_2747_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___boxed(lean_object* v_bd_2750_, lean_object* v_a_2751_){
_start:
{
lean_object* v_res_2752_; 
v_res_2752_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg(v_bd_2750_);
return v_res_2752_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe(lean_object* v_00_u03b1_2753_, lean_object* v_bd_2754_){
_start:
{
lean_object* v___x_2756_; 
v___x_2756_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg(v_bd_2754_);
return v___x_2756_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___boxed(lean_object* v_00_u03b1_2757_, lean_object* v_bd_2758_, lean_object* v_a_2759_){
_start:
{
lean_object* v_res_2760_; 
v_res_2760_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe(v_00_u03b1_2757_, v_bd_2758_);
return v_res_2760_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0(lean_object* v_00_u03b1_2761_, lean_object* v_a_2762_){
_start:
{
lean_object* v___x_2764_; 
v___x_2764_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0___redArg(v_a_2762_);
return v___x_2764_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2765_, lean_object* v_a_2766_, lean_object* v___y_2767_){
_start:
{
lean_object* v_res_2768_; 
v_res_2768_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0(v_00_u03b1_2765_, v_a_2766_);
lean_dec(v_a_2766_);
return v_res_2768_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1(lean_object* v_00_u03b1_2769_, lean_object* v_place_2770_, lean_object* v_a_2771_){
_start:
{
lean_object* v___x_2773_; 
v___x_2773_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1___redArg(v_place_2770_, v_a_2771_);
return v___x_2773_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1___boxed(lean_object* v_00_u03b1_2774_, lean_object* v_place_2775_, lean_object* v_a_2776_, lean_object* v___y_2777_){
_start:
{
lean_object* v_res_2778_; 
v_res_2778_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1(v_00_u03b1_2774_, v_place_2775_, v_a_2776_);
lean_dec(v_a_2776_);
lean_dec(v_place_2775_);
return v_res_2778_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2(lean_object* v_00_u03b1_2779_, lean_object* v_slot_2780_, lean_object* v_next_2781_, lean_object* v_a_2782_){
_start:
{
lean_object* v___x_2784_; 
v___x_2784_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2___redArg(v_slot_2780_, v_next_2781_);
return v___x_2784_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2___boxed(lean_object* v_00_u03b1_2785_, lean_object* v_slot_2786_, lean_object* v_next_2787_, lean_object* v_a_2788_, lean_object* v___y_2789_){
_start:
{
lean_object* v_res_2790_; 
v_res_2790_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2(v_00_u03b1_2785_, v_slot_2786_, v_next_2787_, v_a_2788_);
lean_dec(v_a_2788_);
lean_dec(v_next_2787_);
lean_dec(v_slot_2786_);
return v_res_2790_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0(lean_object* v_00_u03b1_2791_, lean_object* v_next_2792_, lean_object* v_a_2793_){
_start:
{
lean_object* v___x_2795_; 
v___x_2795_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0___redArg(v_next_2792_, v_a_2793_);
return v___x_2795_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0___boxed(lean_object* v_00_u03b1_2796_, lean_object* v_next_2797_, lean_object* v_a_2798_, lean_object* v___y_2799_){
_start:
{
lean_object* v_res_2800_; 
v_res_2800_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0(v_00_u03b1_2796_, v_next_2797_, v_a_2798_);
lean_dec(v_a_2798_);
lean_dec(v_next_2797_);
return v_res_2800_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1(lean_object* v_00_u03b4_2801_, lean_object* v_t_2802_, lean_object* v_k_2803_){
_start:
{
lean_object* v___x_2804_; 
v___x_2804_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(v_t_2802_, v_k_2803_);
return v___x_2804_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___boxed(lean_object* v_00_u03b4_2805_, lean_object* v_t_2806_, lean_object* v_k_2807_){
_start:
{
lean_object* v_res_2808_; 
v_res_2808_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1(v_00_u03b4_2805_, v_t_2806_, v_k_2807_);
lean_dec(v_k_2807_);
lean_dec(v_t_2806_);
return v_res_2808_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2(lean_object* v_00_u03b1_2809_, lean_object* v_inst_2810_, lean_object* v_a_2811_, lean_object* v___y_2812_){
_start:
{
lean_object* v___x_2814_; 
v___x_2814_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2___redArg(v_a_2811_, v___y_2812_);
return v___x_2814_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2___boxed(lean_object* v_00_u03b1_2815_, lean_object* v_inst_2816_, lean_object* v_a_2817_, lean_object* v___y_2818_, lean_object* v___y_2819_){
_start:
{
lean_object* v_res_2820_; 
v_res_2820_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2(v_00_u03b1_2815_, v_inst_2816_, v_a_2817_, v___y_2818_);
lean_dec(v___y_2818_);
return v_res_2820_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3(lean_object* v_00_u03b2_2821_, lean_object* v_k_2822_, lean_object* v_t_2823_, lean_object* v_h_2824_){
_start:
{
lean_object* v___x_2825_; 
v___x_2825_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___redArg(v_k_2822_, v_t_2823_);
return v___x_2825_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___boxed(lean_object* v_00_u03b2_2826_, lean_object* v_k_2827_, lean_object* v_t_2828_, lean_object* v_h_2829_){
_start:
{
lean_object* v_res_2830_; 
v_res_2830_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3(v_00_u03b2_2826_, v_k_2827_, v_t_2828_, v_h_2829_);
lean_dec(v_k_2827_);
return v_res_2830_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__0(lean_object* v_x_2831_, lean_object* v_y_2832_){
_start:
{
uint8_t v___x_2833_; 
v___x_2833_ = lean_nat_dec_lt(v_x_2831_, v_y_2832_);
if (v___x_2833_ == 0)
{
uint8_t v___x_2834_; 
v___x_2834_ = lean_nat_dec_eq(v_x_2831_, v_y_2832_);
if (v___x_2834_ == 0)
{
uint8_t v___x_2835_; 
v___x_2835_ = 2;
return v___x_2835_;
}
else
{
uint8_t v___x_2836_; 
v___x_2836_ = 1;
return v___x_2836_;
}
}
else
{
uint8_t v___x_2837_; 
v___x_2837_ = 0;
return v___x_2837_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__0___boxed(lean_object* v_x_2838_, lean_object* v_y_2839_){
_start:
{
uint8_t v_res_2840_; lean_object* v_r_2841_; 
v_res_2840_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__0(v_x_2838_, v_y_2839_);
lean_dec(v_y_2839_);
lean_dec(v_x_2838_);
v_r_2841_ = lean_box(v_res_2840_);
return v_r_2841_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__1(lean_object* v_x_2842_){
_start:
{
lean_object* v___x_2843_; lean_object* v___x_2844_; 
v___x_2843_ = lean_unsigned_to_nat(1u);
v___x_2844_ = lean_nat_add(v_x_2842_, v___x_2843_);
return v___x_2844_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__1___boxed(lean_object* v_x_2845_){
_start:
{
lean_object* v_res_2846_; 
v_res_2846_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__1(v_x_2845_);
lean_dec(v_x_2845_);
return v_res_2846_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__3(lean_object* v___f_2847_, lean_object* v_receiverId_2848_, lean_object* v___f_2849_, lean_object* v_receivers_2850_, lean_object* v_s_2851_){
_start:
{
lean_object* v_producers_2852_; lean_object* v_waiters_2853_; lean_object* v_capacity_2854_; lean_object* v_size_2855_; lean_object* v_buffer_2856_; lean_object* v_write_2857_; lean_object* v_read_2858_; lean_object* v_nextId_2859_; uint8_t v_closed_2860_; lean_object* v_pos_2861_; lean_object* v___x_2863_; uint8_t v_isShared_2864_; uint8_t v_isSharedCheck_2871_; 
v_producers_2852_ = lean_ctor_get(v_s_2851_, 0);
v_waiters_2853_ = lean_ctor_get(v_s_2851_, 1);
v_capacity_2854_ = lean_ctor_get(v_s_2851_, 2);
v_size_2855_ = lean_ctor_get(v_s_2851_, 3);
v_buffer_2856_ = lean_ctor_get(v_s_2851_, 4);
v_write_2857_ = lean_ctor_get(v_s_2851_, 5);
v_read_2858_ = lean_ctor_get(v_s_2851_, 6);
v_nextId_2859_ = lean_ctor_get(v_s_2851_, 8);
v_closed_2860_ = lean_ctor_get_uint8(v_s_2851_, sizeof(void*)*10);
v_pos_2861_ = lean_ctor_get(v_s_2851_, 9);
v_isSharedCheck_2871_ = !lean_is_exclusive(v_s_2851_);
if (v_isSharedCheck_2871_ == 0)
{
lean_object* v_unused_2872_; 
v_unused_2872_ = lean_ctor_get(v_s_2851_, 7);
lean_dec(v_unused_2872_);
v___x_2863_ = v_s_2851_;
v_isShared_2864_ = v_isSharedCheck_2871_;
goto v_resetjp_2862_;
}
else
{
lean_inc(v_pos_2861_);
lean_inc(v_nextId_2859_);
lean_inc(v_read_2858_);
lean_inc(v_write_2857_);
lean_inc(v_buffer_2856_);
lean_inc(v_size_2855_);
lean_inc(v_capacity_2854_);
lean_inc(v_waiters_2853_);
lean_inc(v_producers_2852_);
lean_dec(v_s_2851_);
v___x_2863_ = lean_box(0);
v_isShared_2864_ = v_isSharedCheck_2871_;
goto v_resetjp_2862_;
}
v_resetjp_2862_:
{
lean_object* v___x_2865_; lean_object* v___x_2866_; lean_object* v___x_2868_; 
v___x_2865_ = lean_box(0);
v___x_2866_ = l_Std_DTreeMap_Internal_Impl_Const_modify___redArg(v___f_2847_, v_receiverId_2848_, v___f_2849_, v_receivers_2850_);
if (v_isShared_2864_ == 0)
{
lean_ctor_set(v___x_2863_, 7, v___x_2866_);
v___x_2868_ = v___x_2863_;
goto v_reusejp_2867_;
}
else
{
lean_object* v_reuseFailAlloc_2870_; 
v_reuseFailAlloc_2870_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_2870_, 0, v_producers_2852_);
lean_ctor_set(v_reuseFailAlloc_2870_, 1, v_waiters_2853_);
lean_ctor_set(v_reuseFailAlloc_2870_, 2, v_capacity_2854_);
lean_ctor_set(v_reuseFailAlloc_2870_, 3, v_size_2855_);
lean_ctor_set(v_reuseFailAlloc_2870_, 4, v_buffer_2856_);
lean_ctor_set(v_reuseFailAlloc_2870_, 5, v_write_2857_);
lean_ctor_set(v_reuseFailAlloc_2870_, 6, v_read_2858_);
lean_ctor_set(v_reuseFailAlloc_2870_, 7, v___x_2866_);
lean_ctor_set(v_reuseFailAlloc_2870_, 8, v_nextId_2859_);
lean_ctor_set(v_reuseFailAlloc_2870_, 9, v_pos_2861_);
lean_ctor_set_uint8(v_reuseFailAlloc_2870_, sizeof(void*)*10, v_closed_2860_);
v___x_2868_ = v_reuseFailAlloc_2870_;
goto v_reusejp_2867_;
}
v_reusejp_2867_:
{
lean_object* v___x_2869_; 
v___x_2869_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2869_, 0, v___x_2865_);
lean_ctor_set(v___x_2869_, 1, v___x_2868_);
return v___x_2869_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__2(lean_object* v_toApplicative_2873_, lean_object* v_a_2874_, lean_object* v_a_2875_){
_start:
{
lean_object* v_toPure_2876_; lean_object* v___x_2877_; 
v_toPure_2876_ = lean_ctor_get(v_toApplicative_2873_, 1);
lean_inc(v_toPure_2876_);
lean_dec_ref(v_toApplicative_2873_);
v___x_2877_ = lean_apply_2(v_toPure_2876_, lean_box(0), v_a_2874_);
return v___x_2877_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__4(lean_object* v_toApplicative_2878_, lean_object* v_a_2879_, lean_object* v___f_2880_, lean_object* v_inst_2881_, lean_object* v_toBind_2882_, lean_object* v_a_2883_){
_start:
{
if (lean_obj_tag(v_a_2883_) == 0)
{
lean_object* v_toPure_2884_; lean_object* v___x_2885_; 
lean_dec(v_toBind_2882_);
lean_dec(v_inst_2881_);
lean_dec_ref(v___f_2880_);
v_toPure_2884_ = lean_ctor_get(v_toApplicative_2878_, 1);
lean_inc(v_toPure_2884_);
lean_dec_ref(v_toApplicative_2878_);
v___x_2885_ = lean_apply_2(v_toPure_2884_, lean_box(0), v_a_2883_);
return v___x_2885_;
}
else
{
lean_object* v___f_2886_; lean_object* v___x_2887_; lean_object* v___x_2888_; lean_object* v___x_2889_; 
v___f_2886_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__2), 3, 2);
lean_closure_set(v___f_2886_, 0, v_toApplicative_2878_);
lean_closure_set(v___f_2886_, 1, v_a_2883_);
lean_inc(v_a_2879_);
v___x_2887_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_modifyGetUnsafe___boxed), 6, 5);
lean_closure_set(v___x_2887_, 0, lean_box(0));
lean_closure_set(v___x_2887_, 1, lean_box(0));
lean_closure_set(v___x_2887_, 2, lean_box(0));
lean_closure_set(v___x_2887_, 3, v_a_2879_);
lean_closure_set(v___x_2887_, 4, v___f_2880_);
v___x_2888_ = lean_apply_2(v_inst_2881_, lean_box(0), v___x_2887_);
v___x_2889_ = lean_apply_4(v_toBind_2882_, lean_box(0), lean_box(0), v___x_2888_, v___f_2886_);
return v___x_2889_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__4___boxed(lean_object* v_toApplicative_2890_, lean_object* v_a_2891_, lean_object* v___f_2892_, lean_object* v_inst_2893_, lean_object* v_toBind_2894_, lean_object* v_a_2895_){
_start:
{
lean_object* v_res_2896_; 
v_res_2896_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__4(v_toApplicative_2890_, v_a_2891_, v___f_2892_, v_inst_2893_, v_toBind_2894_, v_a_2895_);
lean_dec(v_a_2891_);
return v_res_2896_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__5(lean_object* v___f_2897_, lean_object* v_receiverId_2898_, lean_object* v_toApplicative_2899_, lean_object* v___f_2900_, lean_object* v___f_2901_, lean_object* v_a_2902_, lean_object* v_inst_2903_, lean_object* v_toBind_2904_, lean_object* v_inst_2905_, lean_object* v_inst_2906_, lean_object* v_a_2907_){
_start:
{
lean_object* v_receivers_2908_; lean_object* v___x_2909_; 
v_receivers_2908_ = lean_ctor_get(v_a_2907_, 7);
lean_inc_n(v_receivers_2908_, 2);
lean_dec_ref(v_a_2907_);
lean_inc(v_receiverId_2898_);
v___x_2909_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___f_2897_, v_receivers_2908_, v_receiverId_2898_);
if (lean_obj_tag(v___x_2909_) == 0)
{
lean_object* v_toPure_2910_; lean_object* v___x_2911_; lean_object* v___x_2912_; 
lean_dec(v_receivers_2908_);
lean_dec(v_inst_2906_);
lean_dec_ref(v_inst_2905_);
lean_dec(v_toBind_2904_);
lean_dec(v_inst_2903_);
lean_dec_ref(v___f_2901_);
lean_dec_ref(v___f_2900_);
lean_dec(v_receiverId_2898_);
v_toPure_2910_ = lean_ctor_get(v_toApplicative_2899_, 1);
lean_inc(v_toPure_2910_);
lean_dec_ref(v_toApplicative_2899_);
v___x_2911_ = lean_box(0);
v___x_2912_ = lean_apply_2(v_toPure_2910_, lean_box(0), v___x_2911_);
return v___x_2912_;
}
else
{
lean_object* v_val_2913_; lean_object* v___f_2914_; lean_object* v___f_2915_; lean_object* v___x_2916_; lean_object* v___x_2917_; 
v_val_2913_ = lean_ctor_get(v___x_2909_, 0);
lean_inc(v_val_2913_);
lean_dec_ref_known(v___x_2909_, 1);
v___f_2914_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__3), 5, 4);
lean_closure_set(v___f_2914_, 0, v___f_2900_);
lean_closure_set(v___f_2914_, 1, v_receiverId_2898_);
lean_closure_set(v___f_2914_, 2, v___f_2901_);
lean_closure_set(v___f_2914_, 3, v_receivers_2908_);
lean_inc(v_toBind_2904_);
lean_inc(v_inst_2903_);
lean_inc(v_a_2902_);
v___f_2915_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__4___boxed), 6, 5);
lean_closure_set(v___f_2915_, 0, v_toApplicative_2899_);
lean_closure_set(v___f_2915_, 1, v_a_2902_);
lean_closure_set(v___f_2915_, 2, v___f_2914_);
lean_closure_set(v___f_2915_, 3, v_inst_2903_);
lean_closure_set(v___f_2915_, 4, v_toBind_2904_);
v___x_2916_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg(v_inst_2905_, v_inst_2903_, v_inst_2906_, v_val_2913_, v_a_2902_);
v___x_2917_ = lean_apply_4(v_toBind_2904_, lean_box(0), lean_box(0), v___x_2916_, v___f_2915_);
return v___x_2917_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__5___boxed(lean_object* v___f_2918_, lean_object* v_receiverId_2919_, lean_object* v_toApplicative_2920_, lean_object* v___f_2921_, lean_object* v___f_2922_, lean_object* v_a_2923_, lean_object* v_inst_2924_, lean_object* v_toBind_2925_, lean_object* v_inst_2926_, lean_object* v_inst_2927_, lean_object* v_a_2928_){
_start:
{
lean_object* v_res_2929_; 
v_res_2929_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__5(v___f_2918_, v_receiverId_2919_, v_toApplicative_2920_, v___f_2921_, v___f_2922_, v_a_2923_, v_inst_2924_, v_toBind_2925_, v_inst_2926_, v_inst_2927_, v_a_2928_);
lean_dec(v_a_2923_);
return v_res_2929_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg(lean_object* v_inst_2932_, lean_object* v_inst_2933_, lean_object* v_inst_2934_, lean_object* v_receiverId_2935_, lean_object* v_a_2936_){
_start:
{
lean_object* v_toApplicative_2937_; lean_object* v_toBind_2938_; lean_object* v___f_2939_; lean_object* v___f_2940_; lean_object* v___f_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; 
v_toApplicative_2937_ = lean_ctor_get(v_inst_2932_, 0);
lean_inc_ref(v_toApplicative_2937_);
v_toBind_2938_ = lean_ctor_get(v_inst_2932_, 1);
lean_inc_n(v_toBind_2938_, 2);
v___f_2939_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___closed__0));
v___f_2940_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___closed__1));
lean_inc(v_inst_2933_);
lean_inc_n(v_a_2936_, 2);
v___f_2941_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__5___boxed), 11, 10);
lean_closure_set(v___f_2941_, 0, v___f_2939_);
lean_closure_set(v___f_2941_, 1, v_receiverId_2935_);
lean_closure_set(v___f_2941_, 2, v_toApplicative_2937_);
lean_closure_set(v___f_2941_, 3, v___f_2939_);
lean_closure_set(v___f_2941_, 4, v___f_2940_);
lean_closure_set(v___f_2941_, 5, v_a_2936_);
lean_closure_set(v___f_2941_, 6, v_inst_2933_);
lean_closure_set(v___f_2941_, 7, v_toBind_2938_);
lean_closure_set(v___f_2941_, 8, v_inst_2932_);
lean_closure_set(v___f_2941_, 9, v_inst_2934_);
v___x_2942_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_2942_, 0, lean_box(0));
lean_closure_set(v___x_2942_, 1, lean_box(0));
lean_closure_set(v___x_2942_, 2, v_a_2936_);
v___x_2943_ = lean_apply_2(v_inst_2933_, lean_box(0), v___x_2942_);
v___x_2944_ = lean_apply_4(v_toBind_2938_, lean_box(0), lean_box(0), v___x_2943_, v___f_2941_);
return v___x_2944_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___boxed(lean_object* v_inst_2945_, lean_object* v_inst_2946_, lean_object* v_inst_2947_, lean_object* v_receiverId_2948_, lean_object* v_a_2949_){
_start:
{
lean_object* v_res_2950_; 
v_res_2950_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg(v_inst_2945_, v_inst_2946_, v_inst_2947_, v_receiverId_2948_, v_a_2949_);
lean_dec(v_a_2949_);
return v_res_2950_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27(lean_object* v_m_2951_, lean_object* v_00_u03b1_2952_, lean_object* v_inst_2953_, lean_object* v_inst_2954_, lean_object* v_inst_2955_, lean_object* v_receiverId_2956_, lean_object* v_a_2957_){
_start:
{
lean_object* v___x_2958_; 
v___x_2958_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg(v_inst_2953_, v_inst_2954_, v_inst_2955_, v_receiverId_2956_, v_a_2957_);
return v___x_2958_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___boxed(lean_object* v_m_2959_, lean_object* v_00_u03b1_2960_, lean_object* v_inst_2961_, lean_object* v_inst_2962_, lean_object* v_inst_2963_, lean_object* v_receiverId_2964_, lean_object* v_a_2965_){
_start:
{
lean_object* v_res_2966_; 
v_res_2966_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27(v_m_2959_, v_00_u03b1_2960_, v_inst_2961_, v_inst_2962_, v_inst_2963_, v_receiverId_2964_, v_a_2965_);
lean_dec(v_a_2965_);
return v_res_2966_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__1(lean_object* v_k_2967_, lean_object* v_t_2968_){
_start:
{
if (lean_obj_tag(v_t_2968_) == 0)
{
lean_object* v_size_2969_; lean_object* v_k_2970_; lean_object* v_v_2971_; lean_object* v_l_2972_; lean_object* v_r_2973_; lean_object* v___x_2975_; uint8_t v_isShared_2976_; uint8_t v_isSharedCheck_2992_; 
v_size_2969_ = lean_ctor_get(v_t_2968_, 0);
v_k_2970_ = lean_ctor_get(v_t_2968_, 1);
v_v_2971_ = lean_ctor_get(v_t_2968_, 2);
v_l_2972_ = lean_ctor_get(v_t_2968_, 3);
v_r_2973_ = lean_ctor_get(v_t_2968_, 4);
v_isSharedCheck_2992_ = !lean_is_exclusive(v_t_2968_);
if (v_isSharedCheck_2992_ == 0)
{
v___x_2975_ = v_t_2968_;
v_isShared_2976_ = v_isSharedCheck_2992_;
goto v_resetjp_2974_;
}
else
{
lean_inc(v_r_2973_);
lean_inc(v_l_2972_);
lean_inc(v_v_2971_);
lean_inc(v_k_2970_);
lean_inc(v_size_2969_);
lean_dec(v_t_2968_);
v___x_2975_ = lean_box(0);
v_isShared_2976_ = v_isSharedCheck_2992_;
goto v_resetjp_2974_;
}
v_resetjp_2974_:
{
uint8_t v___x_2977_; 
v___x_2977_ = lean_nat_dec_lt(v_k_2967_, v_k_2970_);
if (v___x_2977_ == 0)
{
uint8_t v___x_2978_; 
v___x_2978_ = lean_nat_dec_eq(v_k_2967_, v_k_2970_);
if (v___x_2978_ == 0)
{
lean_object* v___x_2979_; lean_object* v___x_2981_; 
v___x_2979_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__1(v_k_2967_, v_r_2973_);
if (v_isShared_2976_ == 0)
{
lean_ctor_set(v___x_2975_, 4, v___x_2979_);
v___x_2981_ = v___x_2975_;
goto v_reusejp_2980_;
}
else
{
lean_object* v_reuseFailAlloc_2982_; 
v_reuseFailAlloc_2982_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2982_, 0, v_size_2969_);
lean_ctor_set(v_reuseFailAlloc_2982_, 1, v_k_2970_);
lean_ctor_set(v_reuseFailAlloc_2982_, 2, v_v_2971_);
lean_ctor_set(v_reuseFailAlloc_2982_, 3, v_l_2972_);
lean_ctor_set(v_reuseFailAlloc_2982_, 4, v___x_2979_);
v___x_2981_ = v_reuseFailAlloc_2982_;
goto v_reusejp_2980_;
}
v_reusejp_2980_:
{
return v___x_2981_;
}
}
else
{
lean_object* v___x_2983_; lean_object* v___x_2984_; lean_object* v___x_2986_; 
lean_dec(v_k_2970_);
v___x_2983_ = lean_unsigned_to_nat(1u);
v___x_2984_ = lean_nat_add(v_v_2971_, v___x_2983_);
lean_dec(v_v_2971_);
if (v_isShared_2976_ == 0)
{
lean_ctor_set(v___x_2975_, 2, v___x_2984_);
lean_ctor_set(v___x_2975_, 1, v_k_2967_);
v___x_2986_ = v___x_2975_;
goto v_reusejp_2985_;
}
else
{
lean_object* v_reuseFailAlloc_2987_; 
v_reuseFailAlloc_2987_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2987_, 0, v_size_2969_);
lean_ctor_set(v_reuseFailAlloc_2987_, 1, v_k_2967_);
lean_ctor_set(v_reuseFailAlloc_2987_, 2, v___x_2984_);
lean_ctor_set(v_reuseFailAlloc_2987_, 3, v_l_2972_);
lean_ctor_set(v_reuseFailAlloc_2987_, 4, v_r_2973_);
v___x_2986_ = v_reuseFailAlloc_2987_;
goto v_reusejp_2985_;
}
v_reusejp_2985_:
{
return v___x_2986_;
}
}
}
else
{
lean_object* v___x_2988_; lean_object* v___x_2990_; 
v___x_2988_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__1(v_k_2967_, v_l_2972_);
if (v_isShared_2976_ == 0)
{
lean_ctor_set(v___x_2975_, 3, v___x_2988_);
v___x_2990_ = v___x_2975_;
goto v_reusejp_2989_;
}
else
{
lean_object* v_reuseFailAlloc_2991_; 
v_reuseFailAlloc_2991_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2991_, 0, v_size_2969_);
lean_ctor_set(v_reuseFailAlloc_2991_, 1, v_k_2970_);
lean_ctor_set(v_reuseFailAlloc_2991_, 2, v_v_2971_);
lean_ctor_set(v_reuseFailAlloc_2991_, 3, v___x_2988_);
lean_ctor_set(v_reuseFailAlloc_2991_, 4, v_r_2973_);
v___x_2990_ = v_reuseFailAlloc_2991_;
goto v_reusejp_2989_;
}
v_reusejp_2989_:
{
return v___x_2990_;
}
}
}
}
else
{
lean_dec(v_k_2967_);
return v_t_2968_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__3___redArg(lean_object* v_slot_2993_, lean_object* v_next_2994_){
_start:
{
lean_object* v___x_2996_; lean_object* v_fst_2998_; lean_object* v_snd_2999_; lean_object* v_value_3001_; lean_object* v_pos_3002_; lean_object* v_remaining_3003_; uint8_t v___x_3004_; 
v___x_2996_ = lean_st_ref_take(v_slot_2993_);
v_value_3001_ = lean_ctor_get(v___x_2996_, 0);
v_pos_3002_ = lean_ctor_get(v___x_2996_, 1);
v_remaining_3003_ = lean_ctor_get(v___x_2996_, 2);
v___x_3004_ = lean_nat_dec_eq(v_next_2994_, v_pos_3002_);
if (v___x_3004_ == 0)
{
lean_object* v___x_3005_; lean_object* v___x_3006_; lean_object* v___x_3007_; 
v___x_3005_ = lean_box(0);
v___x_3006_ = lean_box(v___x_3004_);
v___x_3007_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3007_, 0, v___x_3005_);
lean_ctor_set(v___x_3007_, 1, v___x_3006_);
v_fst_2998_ = v___x_3007_;
v_snd_2999_ = v___x_2996_;
goto v___jp_2997_;
}
else
{
lean_object* v___x_3009_; uint8_t v_isShared_3010_; uint8_t v_isSharedCheck_3026_; 
lean_inc(v_remaining_3003_);
lean_inc(v_pos_3002_);
lean_inc(v_value_3001_);
v_isSharedCheck_3026_ = !lean_is_exclusive(v___x_2996_);
if (v_isSharedCheck_3026_ == 0)
{
lean_object* v_unused_3027_; lean_object* v_unused_3028_; lean_object* v_unused_3029_; 
v_unused_3027_ = lean_ctor_get(v___x_2996_, 2);
lean_dec(v_unused_3027_);
v_unused_3028_ = lean_ctor_get(v___x_2996_, 1);
lean_dec(v_unused_3028_);
v_unused_3029_ = lean_ctor_get(v___x_2996_, 0);
lean_dec(v_unused_3029_);
v___x_3009_ = v___x_2996_;
v_isShared_3010_ = v_isSharedCheck_3026_;
goto v_resetjp_3008_;
}
else
{
lean_dec(v___x_2996_);
v___x_3009_ = lean_box(0);
v_isShared_3010_ = v_isSharedCheck_3026_;
goto v_resetjp_3008_;
}
v_resetjp_3008_:
{
lean_object* v___x_3011_; uint8_t v___x_3012_; 
v___x_3011_ = lean_unsigned_to_nat(1u);
v___x_3012_ = lean_nat_dec_eq(v_remaining_3003_, v___x_3011_);
if (v___x_3012_ == 0)
{
lean_object* v___x_3013_; lean_object* v___x_3014_; lean_object* v___x_3015_; lean_object* v___x_3017_; 
v___x_3013_ = lean_box(v___x_3012_);
lean_inc(v_value_3001_);
v___x_3014_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3014_, 0, v_value_3001_);
lean_ctor_set(v___x_3014_, 1, v___x_3013_);
v___x_3015_ = lean_nat_sub(v_remaining_3003_, v___x_3011_);
lean_dec(v_remaining_3003_);
if (v_isShared_3010_ == 0)
{
lean_ctor_set(v___x_3009_, 2, v___x_3015_);
v___x_3017_ = v___x_3009_;
goto v_reusejp_3016_;
}
else
{
lean_object* v_reuseFailAlloc_3018_; 
v_reuseFailAlloc_3018_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3018_, 0, v_value_3001_);
lean_ctor_set(v_reuseFailAlloc_3018_, 1, v_pos_3002_);
lean_ctor_set(v_reuseFailAlloc_3018_, 2, v___x_3015_);
v___x_3017_ = v_reuseFailAlloc_3018_;
goto v_reusejp_3016_;
}
v_reusejp_3016_:
{
v_fst_2998_ = v___x_3014_;
v_snd_2999_ = v___x_3017_;
goto v___jp_2997_;
}
}
else
{
lean_object* v___x_3019_; lean_object* v___x_3020_; lean_object* v___x_3021_; lean_object* v___x_3022_; lean_object* v___x_3024_; 
lean_dec(v_remaining_3003_);
v___x_3019_ = lean_box(v___x_3004_);
v___x_3020_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3020_, 0, v_value_3001_);
lean_ctor_set(v___x_3020_, 1, v___x_3019_);
v___x_3021_ = lean_box(0);
v___x_3022_ = lean_unsigned_to_nat(0u);
if (v_isShared_3010_ == 0)
{
lean_ctor_set(v___x_3009_, 2, v___x_3022_);
lean_ctor_set(v___x_3009_, 0, v___x_3021_);
v___x_3024_ = v___x_3009_;
goto v_reusejp_3023_;
}
else
{
lean_object* v_reuseFailAlloc_3025_; 
v_reuseFailAlloc_3025_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3025_, 0, v___x_3021_);
lean_ctor_set(v_reuseFailAlloc_3025_, 1, v_pos_3002_);
lean_ctor_set(v_reuseFailAlloc_3025_, 2, v___x_3022_);
v___x_3024_ = v_reuseFailAlloc_3025_;
goto v_reusejp_3023_;
}
v_reusejp_3023_:
{
v_fst_2998_ = v___x_3020_;
v_snd_2999_ = v___x_3024_;
goto v___jp_2997_;
}
}
}
}
v___jp_2997_:
{
lean_object* v___x_3000_; 
v___x_3000_ = lean_st_ref_put(v_slot_2993_, v_snd_2999_);
return v_fst_2998_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__3___redArg___boxed(lean_object* v_slot_3030_, lean_object* v_next_3031_, lean_object* v___y_3032_){
_start:
{
lean_object* v_res_3033_; 
v_res_3033_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__3___redArg(v_slot_3030_, v_next_3031_);
lean_dec(v_next_3031_);
lean_dec(v_slot_3030_);
return v_res_3033_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__1___redArg(lean_object* v_a_3034_){
_start:
{
lean_object* v___x_3036_; lean_object* v_size_3037_; lean_object* v___x_3038_; uint8_t v___x_3039_; 
v___x_3036_ = lean_st_ref_get(v_a_3034_);
v_size_3037_ = lean_ctor_get(v___x_3036_, 3);
lean_inc(v_size_3037_);
lean_dec(v___x_3036_);
v___x_3038_ = lean_unsigned_to_nat(0u);
v___x_3039_ = lean_nat_dec_eq(v_size_3037_, v___x_3038_);
lean_dec(v_size_3037_);
return v___x_3039_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_a_3040_, lean_object* v___y_3041_){
_start:
{
uint8_t v_res_3042_; lean_object* v_r_3043_; 
v_res_3042_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__1___redArg(v_a_3040_);
lean_dec(v_a_3040_);
v_r_3043_ = lean_box(v_res_3042_);
return v_r_3043_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__2___redArg(lean_object* v_place_3044_, lean_object* v_a_3045_){
_start:
{
lean_object* v___x_3047_; lean_object* v_capacity_3048_; lean_object* v_buffer_3049_; lean_object* v___x_3050_; lean_object* v___x_3051_; 
v___x_3047_ = lean_st_ref_get(v_a_3045_);
v_capacity_3048_ = lean_ctor_get(v___x_3047_, 2);
lean_inc(v_capacity_3048_);
v_buffer_3049_ = lean_ctor_get(v___x_3047_, 4);
lean_inc_ref(v_buffer_3049_);
lean_dec(v___x_3047_);
v___x_3050_ = lean_nat_mod(v_place_3044_, v_capacity_3048_);
lean_dec(v_capacity_3048_);
v___x_3051_ = lean_array_fget(v_buffer_3049_, v___x_3050_);
lean_dec(v___x_3050_);
lean_dec_ref(v_buffer_3049_);
return v___x_3051_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_place_3052_, lean_object* v_a_3053_, lean_object* v___y_3054_){
_start:
{
lean_object* v_res_3055_; 
v_res_3055_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__2___redArg(v_place_3052_, v_a_3053_);
lean_dec(v_a_3053_);
lean_dec(v_place_3052_);
return v_res_3055_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0___redArg(lean_object* v_next_3056_, lean_object* v_a_3057_){
_start:
{
lean_object* v___x_3059_; uint8_t v___x_3060_; 
v___x_3059_ = lean_st_ref_get(v_a_3057_);
v___x_3060_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__1___redArg(v_a_3057_);
if (v___x_3060_ == 0)
{
lean_object* v_capacity_3061_; uint8_t v___x_3062_; lean_object* v___x_3063_; lean_object* v___x_3064_; lean_object* v___x_3065_; lean_object* v_fst_3066_; lean_object* v_snd_3067_; lean_object* v_st_3069_; lean_object* v___y_3070_; 
v_capacity_3061_ = lean_ctor_get(v___x_3059_, 2);
v___x_3062_ = 1;
v___x_3063_ = lean_nat_mod(v_next_3056_, v_capacity_3061_);
v___x_3064_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__2___redArg(v___x_3063_, v_a_3057_);
lean_dec(v___x_3063_);
v___x_3065_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__3___redArg(v___x_3064_, v_next_3056_);
lean_dec(v___x_3064_);
v_fst_3066_ = lean_ctor_get(v___x_3065_, 0);
lean_inc(v_fst_3066_);
v_snd_3067_ = lean_ctor_get(v___x_3065_, 1);
lean_inc(v_snd_3067_);
lean_dec_ref(v___x_3065_);
if (lean_obj_tag(v_fst_3066_) == 0)
{
lean_dec(v_snd_3067_);
lean_dec(v___x_3059_);
return v_fst_3066_;
}
else
{
uint8_t v___x_3072_; 
v___x_3072_ = lean_unbox(v_snd_3067_);
lean_dec(v_snd_3067_);
if (v___x_3072_ == 0)
{
v_st_3069_ = v___x_3059_;
v___y_3070_ = v_a_3057_;
goto v___jp_3068_;
}
else
{
lean_object* v___x_3073_; lean_object* v_producers_3074_; lean_object* v_waiters_3075_; lean_object* v_capacity_3076_; lean_object* v_size_3077_; lean_object* v_buffer_3078_; lean_object* v_write_3079_; lean_object* v_read_3080_; lean_object* v_receivers_3081_; lean_object* v_nextId_3082_; uint8_t v_closed_3083_; lean_object* v_pos_3084_; lean_object* v___x_3085_; 
v___x_3073_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_dequeue___redArg(v___x_3059_);
v_producers_3074_ = lean_ctor_get(v___x_3073_, 0);
v_waiters_3075_ = lean_ctor_get(v___x_3073_, 1);
v_capacity_3076_ = lean_ctor_get(v___x_3073_, 2);
v_size_3077_ = lean_ctor_get(v___x_3073_, 3);
v_buffer_3078_ = lean_ctor_get(v___x_3073_, 4);
v_write_3079_ = lean_ctor_get(v___x_3073_, 5);
v_read_3080_ = lean_ctor_get(v___x_3073_, 6);
v_receivers_3081_ = lean_ctor_get(v___x_3073_, 7);
v_nextId_3082_ = lean_ctor_get(v___x_3073_, 8);
v_closed_3083_ = lean_ctor_get_uint8(v___x_3073_, sizeof(void*)*10);
v_pos_3084_ = lean_ctor_get(v___x_3073_, 9);
lean_inc_ref(v_producers_3074_);
v___x_3085_ = l_Std_Queue_dequeue_x3f___redArg(v_producers_3074_);
if (lean_obj_tag(v___x_3085_) == 0)
{
v_st_3069_ = v___x_3073_;
v___y_3070_ = v_a_3057_;
goto v___jp_3068_;
}
else
{
lean_object* v___x_3087_; uint8_t v_isShared_3088_; uint8_t v_isSharedCheck_3097_; 
lean_inc(v_pos_3084_);
lean_inc(v_nextId_3082_);
lean_inc(v_receivers_3081_);
lean_inc(v_read_3080_);
lean_inc(v_write_3079_);
lean_inc_ref(v_buffer_3078_);
lean_inc(v_size_3077_);
lean_inc(v_capacity_3076_);
lean_inc_ref(v_waiters_3075_);
v_isSharedCheck_3097_ = !lean_is_exclusive(v___x_3073_);
if (v_isSharedCheck_3097_ == 0)
{
lean_object* v_unused_3098_; lean_object* v_unused_3099_; lean_object* v_unused_3100_; lean_object* v_unused_3101_; lean_object* v_unused_3102_; lean_object* v_unused_3103_; lean_object* v_unused_3104_; lean_object* v_unused_3105_; lean_object* v_unused_3106_; lean_object* v_unused_3107_; 
v_unused_3098_ = lean_ctor_get(v___x_3073_, 9);
lean_dec(v_unused_3098_);
v_unused_3099_ = lean_ctor_get(v___x_3073_, 8);
lean_dec(v_unused_3099_);
v_unused_3100_ = lean_ctor_get(v___x_3073_, 7);
lean_dec(v_unused_3100_);
v_unused_3101_ = lean_ctor_get(v___x_3073_, 6);
lean_dec(v_unused_3101_);
v_unused_3102_ = lean_ctor_get(v___x_3073_, 5);
lean_dec(v_unused_3102_);
v_unused_3103_ = lean_ctor_get(v___x_3073_, 4);
lean_dec(v_unused_3103_);
v_unused_3104_ = lean_ctor_get(v___x_3073_, 3);
lean_dec(v_unused_3104_);
v_unused_3105_ = lean_ctor_get(v___x_3073_, 2);
lean_dec(v_unused_3105_);
v_unused_3106_ = lean_ctor_get(v___x_3073_, 1);
lean_dec(v_unused_3106_);
v_unused_3107_ = lean_ctor_get(v___x_3073_, 0);
lean_dec(v_unused_3107_);
v___x_3087_ = v___x_3073_;
v_isShared_3088_ = v_isSharedCheck_3097_;
goto v_resetjp_3086_;
}
else
{
lean_dec(v___x_3073_);
v___x_3087_ = lean_box(0);
v_isShared_3088_ = v_isSharedCheck_3097_;
goto v_resetjp_3086_;
}
v_resetjp_3086_:
{
lean_object* v_val_3089_; lean_object* v_fst_3090_; lean_object* v_snd_3091_; lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3095_; 
v_val_3089_ = lean_ctor_get(v___x_3085_, 0);
lean_inc(v_val_3089_);
lean_dec_ref_known(v___x_3085_, 1);
v_fst_3090_ = lean_ctor_get(v_val_3089_, 0);
lean_inc(v_fst_3090_);
v_snd_3091_ = lean_ctor_get(v_val_3089_, 1);
lean_inc(v_snd_3091_);
lean_dec(v_val_3089_);
v___x_3092_ = lean_box(v___x_3062_);
v___x_3093_ = lean_io_promise_resolve(v___x_3092_, v_fst_3090_);
lean_dec(v_fst_3090_);
if (v_isShared_3088_ == 0)
{
lean_ctor_set(v___x_3087_, 0, v_snd_3091_);
v___x_3095_ = v___x_3087_;
goto v_reusejp_3094_;
}
else
{
lean_object* v_reuseFailAlloc_3096_; 
v_reuseFailAlloc_3096_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_3096_, 0, v_snd_3091_);
lean_ctor_set(v_reuseFailAlloc_3096_, 1, v_waiters_3075_);
lean_ctor_set(v_reuseFailAlloc_3096_, 2, v_capacity_3076_);
lean_ctor_set(v_reuseFailAlloc_3096_, 3, v_size_3077_);
lean_ctor_set(v_reuseFailAlloc_3096_, 4, v_buffer_3078_);
lean_ctor_set(v_reuseFailAlloc_3096_, 5, v_write_3079_);
lean_ctor_set(v_reuseFailAlloc_3096_, 6, v_read_3080_);
lean_ctor_set(v_reuseFailAlloc_3096_, 7, v_receivers_3081_);
lean_ctor_set(v_reuseFailAlloc_3096_, 8, v_nextId_3082_);
lean_ctor_set(v_reuseFailAlloc_3096_, 9, v_pos_3084_);
lean_ctor_set_uint8(v_reuseFailAlloc_3096_, sizeof(void*)*10, v_closed_3083_);
v___x_3095_ = v_reuseFailAlloc_3096_;
goto v_reusejp_3094_;
}
v_reusejp_3094_:
{
v_st_3069_ = v___x_3095_;
v___y_3070_ = v_a_3057_;
goto v___jp_3068_;
}
}
}
}
}
v___jp_3068_:
{
lean_object* v___x_3071_; 
v___x_3071_ = lean_st_ref_swap(v___y_3070_, v_st_3069_);
lean_dec(v___x_3071_);
return v_fst_3066_;
}
}
else
{
lean_object* v___x_3108_; 
lean_dec(v___x_3059_);
v___x_3108_ = lean_box(0);
return v___x_3108_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0___redArg___boxed(lean_object* v_next_3109_, lean_object* v_a_3110_, lean_object* v___y_3111_){
_start:
{
lean_object* v_res_3112_; 
v_res_3112_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0___redArg(v_next_3109_, v_a_3110_);
lean_dec(v_a_3110_);
lean_dec(v_next_3109_);
return v_res_3112_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0___redArg(lean_object* v_receiverId_3113_, lean_object* v_a_3114_){
_start:
{
lean_object* v___x_3116_; lean_object* v_receivers_3117_; lean_object* v___x_3118_; 
v___x_3116_ = lean_st_ref_get(v_a_3114_);
v_receivers_3117_ = lean_ctor_get(v___x_3116_, 7);
lean_inc(v_receivers_3117_);
lean_dec(v___x_3116_);
v___x_3118_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(v_receivers_3117_, v_receiverId_3113_);
if (lean_obj_tag(v___x_3118_) == 0)
{
lean_object* v___x_3119_; 
lean_dec(v_receivers_3117_);
lean_dec(v_receiverId_3113_);
v___x_3119_ = lean_box(0);
return v___x_3119_;
}
else
{
lean_object* v_val_3120_; lean_object* v___x_3121_; 
v_val_3120_ = lean_ctor_get(v___x_3118_, 0);
lean_inc(v_val_3120_);
lean_dec_ref_known(v___x_3118_, 1);
v___x_3121_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0___redArg(v_val_3120_, v_a_3114_);
lean_dec(v_val_3120_);
if (lean_obj_tag(v___x_3121_) == 0)
{
lean_dec(v_receivers_3117_);
lean_dec(v_receiverId_3113_);
return v___x_3121_;
}
else
{
lean_object* v___x_3122_; lean_object* v_producers_3123_; lean_object* v_waiters_3124_; lean_object* v_capacity_3125_; lean_object* v_size_3126_; lean_object* v_buffer_3127_; lean_object* v_write_3128_; lean_object* v_read_3129_; lean_object* v_nextId_3130_; uint8_t v_closed_3131_; lean_object* v_pos_3132_; lean_object* v___x_3134_; uint8_t v_isShared_3135_; uint8_t v_isSharedCheck_3141_; 
v___x_3122_ = lean_st_ref_take(v_a_3114_);
v_producers_3123_ = lean_ctor_get(v___x_3122_, 0);
v_waiters_3124_ = lean_ctor_get(v___x_3122_, 1);
v_capacity_3125_ = lean_ctor_get(v___x_3122_, 2);
v_size_3126_ = lean_ctor_get(v___x_3122_, 3);
v_buffer_3127_ = lean_ctor_get(v___x_3122_, 4);
v_write_3128_ = lean_ctor_get(v___x_3122_, 5);
v_read_3129_ = lean_ctor_get(v___x_3122_, 6);
v_nextId_3130_ = lean_ctor_get(v___x_3122_, 8);
v_closed_3131_ = lean_ctor_get_uint8(v___x_3122_, sizeof(void*)*10);
v_pos_3132_ = lean_ctor_get(v___x_3122_, 9);
v_isSharedCheck_3141_ = !lean_is_exclusive(v___x_3122_);
if (v_isSharedCheck_3141_ == 0)
{
lean_object* v_unused_3142_; 
v_unused_3142_ = lean_ctor_get(v___x_3122_, 7);
lean_dec(v_unused_3142_);
v___x_3134_ = v___x_3122_;
v_isShared_3135_ = v_isSharedCheck_3141_;
goto v_resetjp_3133_;
}
else
{
lean_inc(v_pos_3132_);
lean_inc(v_nextId_3130_);
lean_inc(v_read_3129_);
lean_inc(v_write_3128_);
lean_inc(v_buffer_3127_);
lean_inc(v_size_3126_);
lean_inc(v_capacity_3125_);
lean_inc(v_waiters_3124_);
lean_inc(v_producers_3123_);
lean_dec(v___x_3122_);
v___x_3134_ = lean_box(0);
v_isShared_3135_ = v_isSharedCheck_3141_;
goto v_resetjp_3133_;
}
v_resetjp_3133_:
{
lean_object* v___x_3136_; lean_object* v___x_3138_; 
v___x_3136_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__1(v_receiverId_3113_, v_receivers_3117_);
if (v_isShared_3135_ == 0)
{
lean_ctor_set(v___x_3134_, 7, v___x_3136_);
v___x_3138_ = v___x_3134_;
goto v_reusejp_3137_;
}
else
{
lean_object* v_reuseFailAlloc_3140_; 
v_reuseFailAlloc_3140_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_3140_, 0, v_producers_3123_);
lean_ctor_set(v_reuseFailAlloc_3140_, 1, v_waiters_3124_);
lean_ctor_set(v_reuseFailAlloc_3140_, 2, v_capacity_3125_);
lean_ctor_set(v_reuseFailAlloc_3140_, 3, v_size_3126_);
lean_ctor_set(v_reuseFailAlloc_3140_, 4, v_buffer_3127_);
lean_ctor_set(v_reuseFailAlloc_3140_, 5, v_write_3128_);
lean_ctor_set(v_reuseFailAlloc_3140_, 6, v_read_3129_);
lean_ctor_set(v_reuseFailAlloc_3140_, 7, v___x_3136_);
lean_ctor_set(v_reuseFailAlloc_3140_, 8, v_nextId_3130_);
lean_ctor_set(v_reuseFailAlloc_3140_, 9, v_pos_3132_);
lean_ctor_set_uint8(v_reuseFailAlloc_3140_, sizeof(void*)*10, v_closed_3131_);
v___x_3138_ = v_reuseFailAlloc_3140_;
goto v_reusejp_3137_;
}
v_reusejp_3137_:
{
lean_object* v___x_3139_; 
v___x_3139_ = lean_st_ref_put(v_a_3114_, v___x_3138_);
return v___x_3121_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0___redArg___boxed(lean_object* v_receiverId_3143_, lean_object* v_a_3144_, lean_object* v___y_3145_){
_start:
{
lean_object* v_res_3146_; 
v_res_3146_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0___redArg(v_receiverId_3143_, v_a_3144_);
lean_dec(v_a_3144_);
return v_res_3146_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg___lam__0(lean_object* v_id_3147_, lean_object* v___y_3148_){
_start:
{
lean_object* v___x_3150_; 
v___x_3150_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0___redArg(v_id_3147_, v___y_3148_);
return v___x_3150_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg___lam__0___boxed(lean_object* v_id_3151_, lean_object* v___y_3152_, lean_object* v___y_3153_){
_start:
{
lean_object* v_res_3154_; 
v_res_3154_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg___lam__0(v_id_3151_, v___y_3152_);
lean_dec(v___y_3152_);
return v_res_3154_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg(lean_object* v_ch_3155_){
_start:
{
lean_object* v_state_3157_; lean_object* v_id_3158_; lean_object* v___f_3159_; lean_object* v___x_3160_; 
v_state_3157_ = lean_ctor_get(v_ch_3155_, 0);
lean_inc_ref(v_state_3157_);
v_id_3158_ = lean_ctor_get(v_ch_3155_, 1);
lean_inc(v_id_3158_);
lean_dec_ref(v_ch_3155_);
v___f_3159_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3159_, 0, v_id_3158_);
v___x_3160_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0___redArg(v_state_3157_, v___f_3159_);
return v___x_3160_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg___boxed(lean_object* v_ch_3161_, lean_object* v_a_3162_){
_start:
{
lean_object* v_res_3163_; 
v_res_3163_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg(v_ch_3161_);
return v_res_3163_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv(lean_object* v_00_u03b1_3164_, lean_object* v_ch_3165_){
_start:
{
lean_object* v___x_3167_; 
v___x_3167_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg(v_ch_3165_);
return v___x_3167_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___boxed(lean_object* v_00_u03b1_3168_, lean_object* v_ch_3169_, lean_object* v_a_3170_){
_start:
{
lean_object* v_res_3171_; 
v_res_3171_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv(v_00_u03b1_3168_, v_ch_3169_);
return v_res_3171_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0(lean_object* v_00_u03b1_3172_, lean_object* v_receiverId_3173_, lean_object* v_a_3174_){
_start:
{
lean_object* v___x_3176_; 
v___x_3176_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0___redArg(v_receiverId_3173_, v_a_3174_);
return v___x_3176_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0___boxed(lean_object* v_00_u03b1_3177_, lean_object* v_receiverId_3178_, lean_object* v_a_3179_, lean_object* v___y_3180_){
_start:
{
lean_object* v_res_3181_; 
v_res_3181_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0(v_00_u03b1_3177_, v_receiverId_3178_, v_a_3179_);
lean_dec(v_a_3179_);
return v_res_3181_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3182_, lean_object* v_a_3183_){
_start:
{
uint8_t v___x_3185_; 
v___x_3185_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__1___redArg(v_a_3183_);
return v___x_3185_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_3186_, lean_object* v_a_3187_, lean_object* v___y_3188_){
_start:
{
uint8_t v_res_3189_; lean_object* v_r_3190_; 
v_res_3189_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__1(v_00_u03b1_3186_, v_a_3187_);
lean_dec(v_a_3187_);
v_r_3190_ = lean_box(v_res_3189_);
return v_r_3190_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3191_, lean_object* v_place_3192_, lean_object* v_a_3193_){
_start:
{
lean_object* v___x_3195_; 
v___x_3195_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__2___redArg(v_place_3192_, v_a_3193_);
return v___x_3195_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3196_, lean_object* v_place_3197_, lean_object* v_a_3198_, lean_object* v___y_3199_){
_start:
{
lean_object* v_res_3200_; 
v_res_3200_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__2(v_00_u03b1_3196_, v_place_3197_, v_a_3198_);
lean_dec(v_a_3198_);
lean_dec(v_place_3197_);
return v_res_3200_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__3(lean_object* v_00_u03b1_3201_, lean_object* v_slot_3202_, lean_object* v_next_3203_, lean_object* v_a_3204_){
_start:
{
lean_object* v___x_3206_; 
v___x_3206_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__3___redArg(v_slot_3202_, v_next_3203_);
return v___x_3206_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__3___boxed(lean_object* v_00_u03b1_3207_, lean_object* v_slot_3208_, lean_object* v_next_3209_, lean_object* v_a_3210_, lean_object* v___y_3211_){
_start:
{
lean_object* v_res_3212_; 
v_res_3212_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__3(v_00_u03b1_3207_, v_slot_3208_, v_next_3209_, v_a_3210_);
lean_dec(v_a_3210_);
lean_dec(v_next_3209_);
lean_dec(v_slot_3208_);
return v_res_3212_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0(lean_object* v_00_u03b1_3213_, lean_object* v_next_3214_, lean_object* v_a_3215_){
_start:
{
lean_object* v___x_3217_; 
v___x_3217_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0___redArg(v_next_3214_, v_a_3215_);
return v___x_3217_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0___boxed(lean_object* v_00_u03b1_3218_, lean_object* v_next_3219_, lean_object* v_a_3220_, lean_object* v___y_3221_){
_start:
{
lean_object* v_res_3222_; 
v_res_3222_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0(v_00_u03b1_3218_, v_next_3219_, v_a_3220_);
lean_dec(v_a_3220_);
lean_dec(v_next_3219_);
return v_res_3222_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv_spec__0___redArg(lean_object* v_k_3223_, lean_object* v_t_3224_){
_start:
{
if (lean_obj_tag(v_t_3224_) == 0)
{
lean_object* v_k_3225_; lean_object* v_l_3226_; lean_object* v_r_3227_; uint8_t v___x_3228_; 
v_k_3225_ = lean_ctor_get(v_t_3224_, 1);
v_l_3226_ = lean_ctor_get(v_t_3224_, 3);
v_r_3227_ = lean_ctor_get(v_t_3224_, 4);
v___x_3228_ = lean_nat_dec_lt(v_k_3223_, v_k_3225_);
if (v___x_3228_ == 0)
{
uint8_t v___x_3229_; 
v___x_3229_ = lean_nat_dec_eq(v_k_3223_, v_k_3225_);
if (v___x_3229_ == 0)
{
v_t_3224_ = v_r_3227_;
goto _start;
}
else
{
return v___x_3229_;
}
}
else
{
v_t_3224_ = v_l_3226_;
goto _start;
}
}
else
{
uint8_t v___x_3232_; 
v___x_3232_ = 0;
return v___x_3232_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv_spec__0___redArg___boxed(lean_object* v_k_3233_, lean_object* v_t_3234_){
_start:
{
uint8_t v_res_3235_; lean_object* v_r_3236_; 
v_res_3235_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv_spec__0___redArg(v_k_3233_, v_t_3234_);
lean_dec(v_t_3234_);
lean_dec(v_k_3233_);
v_r_3236_ = lean_box(v_res_3235_);
return v_r_3236_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___closed__0(void){
_start:
{
lean_object* v___x_3237_; lean_object* v___x_3238_; 
v___x_3237_ = lean_box(0);
v___x_3238_ = lean_task_pure(v___x_3237_);
return v___x_3238_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__0(lean_object* v_val_3239_, lean_object* v_ch_3240_, lean_object* v_res_3241_){
_start:
{
if (lean_obj_tag(v_res_3241_) == 0)
{
lean_dec_ref(v_ch_3240_);
goto v___jp_3243_;
}
else
{
lean_object* v_val_3245_; uint8_t v___x_3246_; 
v_val_3245_ = lean_ctor_get(v_res_3241_, 0);
v___x_3246_ = lean_unbox(v_val_3245_);
if (v___x_3246_ == 0)
{
lean_dec_ref(v_ch_3240_);
goto v___jp_3243_;
}
else
{
lean_object* v___x_3247_; 
lean_dec(v_val_3239_);
v___x_3247_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg(v_ch_3240_);
return v___x_3247_;
}
}
v___jp_3243_:
{
lean_object* v___x_3244_; 
v___x_3244_ = lean_task_pure(v_val_3239_);
return v___x_3244_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__0___boxed(lean_object* v_val_3248_, lean_object* v_ch_3249_, lean_object* v_res_3250_, lean_object* v___y_3251_){
_start:
{
lean_object* v_res_3252_; 
v_res_3252_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__0(v_val_3248_, v_ch_3249_, v_res_3250_);
lean_dec(v_res_3250_);
return v_res_3252_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1(lean_object* v_id_3253_, lean_object* v_ch_3254_, lean_object* v___y_3255_){
_start:
{
lean_object* v___x_3257_; lean_object* v_receivers_3258_; uint8_t v___x_3259_; 
v___x_3257_ = lean_st_ref_get(v___y_3255_);
v_receivers_3258_ = lean_ctor_get(v___x_3257_, 7);
lean_inc(v_receivers_3258_);
lean_dec(v___x_3257_);
v___x_3259_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv_spec__0___redArg(v_id_3253_, v_receivers_3258_);
lean_dec(v_receivers_3258_);
if (v___x_3259_ == 0)
{
lean_object* v___x_3260_; 
lean_dec_ref(v_ch_3254_);
lean_dec(v_id_3253_);
v___x_3260_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___closed__0, &l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___closed__0_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___closed__0);
return v___x_3260_;
}
else
{
lean_object* v___x_3261_; 
v___x_3261_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0___redArg(v_id_3253_, v___y_3255_);
if (lean_obj_tag(v___x_3261_) == 0)
{
lean_object* v___f_3262_; lean_object* v___x_3263_; uint8_t v_closed_3264_; 
v___f_3262_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_3262_, 0, v___x_3261_);
lean_closure_set(v___f_3262_, 1, v_ch_3254_);
v___x_3263_ = lean_st_ref_get(v___y_3255_);
v_closed_3264_ = lean_ctor_get_uint8(v___x_3263_, sizeof(void*)*10);
lean_dec(v___x_3263_);
if (v_closed_3264_ == 0)
{
lean_object* v___x_3265_; lean_object* v___x_3266_; lean_object* v_producers_3267_; lean_object* v_waiters_3268_; lean_object* v_capacity_3269_; lean_object* v_size_3270_; lean_object* v_buffer_3271_; lean_object* v_write_3272_; lean_object* v_read_3273_; lean_object* v_receivers_3274_; lean_object* v_nextId_3275_; uint8_t v_closed_3276_; lean_object* v_pos_3277_; lean_object* v___x_3279_; uint8_t v_isShared_3280_; uint8_t v_isSharedCheck_3291_; 
v___x_3265_ = lean_io_promise_new();
v___x_3266_ = lean_st_ref_take(v___y_3255_);
v_producers_3267_ = lean_ctor_get(v___x_3266_, 0);
v_waiters_3268_ = lean_ctor_get(v___x_3266_, 1);
v_capacity_3269_ = lean_ctor_get(v___x_3266_, 2);
v_size_3270_ = lean_ctor_get(v___x_3266_, 3);
v_buffer_3271_ = lean_ctor_get(v___x_3266_, 4);
v_write_3272_ = lean_ctor_get(v___x_3266_, 5);
v_read_3273_ = lean_ctor_get(v___x_3266_, 6);
v_receivers_3274_ = lean_ctor_get(v___x_3266_, 7);
v_nextId_3275_ = lean_ctor_get(v___x_3266_, 8);
v_closed_3276_ = lean_ctor_get_uint8(v___x_3266_, sizeof(void*)*10);
v_pos_3277_ = lean_ctor_get(v___x_3266_, 9);
v_isSharedCheck_3291_ = !lean_is_exclusive(v___x_3266_);
if (v_isSharedCheck_3291_ == 0)
{
v___x_3279_ = v___x_3266_;
v_isShared_3280_ = v_isSharedCheck_3291_;
goto v_resetjp_3278_;
}
else
{
lean_inc(v_pos_3277_);
lean_inc(v_nextId_3275_);
lean_inc(v_receivers_3274_);
lean_inc(v_read_3273_);
lean_inc(v_write_3272_);
lean_inc(v_buffer_3271_);
lean_inc(v_size_3270_);
lean_inc(v_capacity_3269_);
lean_inc(v_waiters_3268_);
lean_inc(v_producers_3267_);
lean_dec(v___x_3266_);
v___x_3279_ = lean_box(0);
v_isShared_3280_ = v_isSharedCheck_3291_;
goto v_resetjp_3278_;
}
v_resetjp_3278_:
{
lean_object* v___x_3281_; lean_object* v___x_3282_; lean_object* v___x_3283_; lean_object* v___x_3285_; 
v___x_3281_ = lean_box(0);
lean_inc(v___x_3265_);
v___x_3282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3282_, 0, v___x_3265_);
lean_ctor_set(v___x_3282_, 1, v___x_3281_);
v___x_3283_ = l_Std_Queue_enqueue___redArg(v___x_3282_, v_waiters_3268_);
if (v_isShared_3280_ == 0)
{
lean_ctor_set(v___x_3279_, 1, v___x_3283_);
v___x_3285_ = v___x_3279_;
goto v_reusejp_3284_;
}
else
{
lean_object* v_reuseFailAlloc_3290_; 
v_reuseFailAlloc_3290_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_3290_, 0, v_producers_3267_);
lean_ctor_set(v_reuseFailAlloc_3290_, 1, v___x_3283_);
lean_ctor_set(v_reuseFailAlloc_3290_, 2, v_capacity_3269_);
lean_ctor_set(v_reuseFailAlloc_3290_, 3, v_size_3270_);
lean_ctor_set(v_reuseFailAlloc_3290_, 4, v_buffer_3271_);
lean_ctor_set(v_reuseFailAlloc_3290_, 5, v_write_3272_);
lean_ctor_set(v_reuseFailAlloc_3290_, 6, v_read_3273_);
lean_ctor_set(v_reuseFailAlloc_3290_, 7, v_receivers_3274_);
lean_ctor_set(v_reuseFailAlloc_3290_, 8, v_nextId_3275_);
lean_ctor_set(v_reuseFailAlloc_3290_, 9, v_pos_3277_);
lean_ctor_set_uint8(v_reuseFailAlloc_3290_, sizeof(void*)*10, v_closed_3276_);
v___x_3285_ = v_reuseFailAlloc_3290_;
goto v_reusejp_3284_;
}
v_reusejp_3284_:
{
lean_object* v___x_3286_; lean_object* v___x_3287_; lean_object* v___x_3288_; lean_object* v___x_3289_; 
v___x_3286_ = lean_st_ref_put(v___y_3255_, v___x_3285_);
v___x_3287_ = lean_io_promise_result_opt(v___x_3265_);
lean_dec(v___x_3265_);
v___x_3288_ = lean_unsigned_to_nat(0u);
v___x_3289_ = lean_io_bind_task(v___x_3287_, v___f_3262_, v___x_3288_, v_closed_3264_);
return v___x_3289_;
}
}
}
else
{
lean_object* v___x_3292_; 
lean_dec_ref(v___f_3262_);
v___x_3292_ = lean_task_pure(v___x_3261_);
return v___x_3292_;
}
}
else
{
lean_object* v___x_3293_; 
lean_dec_ref(v_ch_3254_);
v___x_3293_ = lean_task_pure(v___x_3261_);
return v___x_3293_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___boxed(lean_object* v_id_3294_, lean_object* v_ch_3295_, lean_object* v___y_3296_, lean_object* v___y_3297_){
_start:
{
lean_object* v_res_3298_; 
v_res_3298_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1(v_id_3294_, v_ch_3295_, v___y_3296_);
lean_dec(v___y_3296_);
return v_res_3298_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg(lean_object* v_ch_3299_){
_start:
{
lean_object* v_state_3301_; lean_object* v_id_3302_; lean_object* v___f_3303_; lean_object* v___x_3304_; 
v_state_3301_ = lean_ctor_get(v_ch_3299_, 0);
lean_inc_ref(v_state_3301_);
v_id_3302_ = lean_ctor_get(v_ch_3299_, 1);
lean_inc(v_id_3302_);
v___f_3303_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_3303_, 0, v_id_3302_);
lean_closure_set(v___f_3303_, 1, v_ch_3299_);
v___x_3304_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0___redArg(v_state_3301_, v___f_3303_);
return v___x_3304_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___boxed(lean_object* v_ch_3305_, lean_object* v_a_3306_){
_start:
{
lean_object* v_res_3307_; 
v_res_3307_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg(v_ch_3305_);
return v_res_3307_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv(lean_object* v_00_u03b1_3308_, lean_object* v_ch_3309_){
_start:
{
lean_object* v___x_3311_; 
v___x_3311_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg(v_ch_3309_);
return v___x_3311_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___boxed(lean_object* v_00_u03b1_3312_, lean_object* v_ch_3313_, lean_object* v_a_3314_){
_start:
{
lean_object* v_res_3315_; 
v_res_3315_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv(v_00_u03b1_3312_, v_ch_3313_);
return v_res_3315_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv_spec__0(lean_object* v_00_u03b2_3316_, lean_object* v_k_3317_, lean_object* v_t_3318_){
_start:
{
uint8_t v___x_3319_; 
v___x_3319_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv_spec__0___redArg(v_k_3317_, v_t_3318_);
return v___x_3319_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv_spec__0___boxed(lean_object* v_00_u03b2_3320_, lean_object* v_k_3321_, lean_object* v_t_3322_){
_start:
{
uint8_t v_res_3323_; lean_object* v_r_3324_; 
v_res_3323_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv_spec__0(v_00_u03b2_3320_, v_k_3321_, v_t_3322_);
lean_dec(v_t_3322_);
lean_dec(v_k_3321_);
v_r_3324_ = lean_box(v_res_3323_);
return v_r_3324_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_3325_; lean_object* v___x_3326_; 
v___x_3325_ = lean_box(0);
v___x_3326_ = lean_task_pure(v___x_3325_);
return v___x_3326_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___lam__0(lean_object* v_f_3327_, lean_object* v_ch_3328_, lean_object* v_prio_3329_, lean_object* v_x_3330_){
_start:
{
if (lean_obj_tag(v_x_3330_) == 0)
{
lean_object* v___x_3332_; 
lean_dec(v_prio_3329_);
lean_dec_ref(v_ch_3328_);
lean_dec_ref(v_f_3327_);
v___x_3332_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___lam__0___closed__0, &l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___lam__0___closed__0_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___lam__0___closed__0);
return v___x_3332_;
}
else
{
lean_object* v_val_3333_; lean_object* v___x_3334_; lean_object* v___x_3335_; 
v_val_3333_ = lean_ctor_get(v_x_3330_, 0);
lean_inc(v_val_3333_);
lean_dec_ref_known(v_x_3330_, 1);
lean_inc_ref(v_f_3327_);
v___x_3334_ = lean_apply_2(v_f_3327_, v_val_3333_, lean_box(0));
v___x_3335_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg(v_f_3327_, v_ch_3328_, v_prio_3329_);
return v___x_3335_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___lam__0___boxed(lean_object* v_f_3336_, lean_object* v_ch_3337_, lean_object* v_prio_3338_, lean_object* v_x_3339_, lean_object* v___y_3340_){
_start:
{
lean_object* v_res_3341_; 
v_res_3341_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___lam__0(v_f_3336_, v_ch_3337_, v_prio_3338_, v_x_3339_);
return v_res_3341_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg(lean_object* v_f_3342_, lean_object* v_ch_3343_, lean_object* v_prio_3344_){
_start:
{
lean_object* v___f_3346_; lean_object* v___x_3347_; uint8_t v___x_3348_; lean_object* v___x_3349_; 
lean_inc(v_prio_3344_);
lean_inc_ref(v_ch_3343_);
v___f_3346_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_3346_, 0, v_f_3342_);
lean_closure_set(v___f_3346_, 1, v_ch_3343_);
lean_closure_set(v___f_3346_, 2, v_prio_3344_);
v___x_3347_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg(v_ch_3343_);
v___x_3348_ = 0;
v___x_3349_ = lean_io_bind_task(v___x_3347_, v___f_3346_, v_prio_3344_, v___x_3348_);
return v___x_3349_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___boxed(lean_object* v_f_3350_, lean_object* v_ch_3351_, lean_object* v_prio_3352_, lean_object* v_a_3353_){
_start:
{
lean_object* v_res_3354_; 
v_res_3354_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg(v_f_3350_, v_ch_3351_, v_prio_3352_);
return v_res_3354_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync(lean_object* v_00_u03b1_3355_, lean_object* v_f_3356_, lean_object* v_ch_3357_, lean_object* v_prio_3358_){
_start:
{
lean_object* v___x_3360_; 
v___x_3360_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg(v_f_3356_, v_ch_3357_, v_prio_3358_);
return v___x_3360_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___boxed(lean_object* v_00_u03b1_3361_, lean_object* v_f_3362_, lean_object* v_ch_3363_, lean_object* v_prio_3364_, lean_object* v_a_3365_){
_start:
{
lean_object* v_res_3366_; 
v_res_3366_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync(v_00_u03b1_3361_, v_f_3362_, v_ch_3363_, v_prio_3364_);
return v_res_3366_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__1(lean_object* v_toApplicative_3367_, lean_object* v_val_3368_, lean_object* v_a_3369_){
_start:
{
lean_object* v_pos_3370_; lean_object* v_toPure_3371_; uint8_t v___x_3372_; lean_object* v___x_3373_; lean_object* v___x_3374_; 
v_pos_3370_ = lean_ctor_get(v_a_3369_, 1);
v_toPure_3371_ = lean_ctor_get(v_toApplicative_3367_, 1);
lean_inc(v_toPure_3371_);
lean_dec_ref(v_toApplicative_3367_);
v___x_3372_ = lean_nat_dec_eq(v_pos_3370_, v_val_3368_);
v___x_3373_ = lean_box(v___x_3372_);
v___x_3374_ = lean_apply_2(v_toPure_3371_, lean_box(0), v___x_3373_);
return v___x_3374_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__1___boxed(lean_object* v_toApplicative_3375_, lean_object* v_val_3376_, lean_object* v_a_3377_){
_start:
{
lean_object* v_res_3378_; 
v_res_3378_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__1(v_toApplicative_3375_, v_val_3376_, v_a_3377_);
lean_dec_ref(v_a_3377_);
lean_dec(v_val_3376_);
return v_res_3378_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__0(lean_object* v_inst_3379_, lean_object* v_toBind_3380_, lean_object* v___f_3381_, lean_object* v_a_3382_){
_start:
{
lean_object* v___x_3383_; lean_object* v___x_3384_; lean_object* v___x_3385_; 
v___x_3383_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_3383_, 0, lean_box(0));
lean_closure_set(v___x_3383_, 1, lean_box(0));
lean_closure_set(v___x_3383_, 2, v_a_3382_);
v___x_3384_ = lean_apply_2(v_inst_3379_, lean_box(0), v___x_3383_);
v___x_3385_ = lean_apply_4(v_toBind_3380_, lean_box(0), lean_box(0), v___x_3384_, v___f_3381_);
return v___x_3385_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__2(lean_object* v___f_3386_, lean_object* v_receiverId_3387_, lean_object* v_toApplicative_3388_, lean_object* v_inst_3389_, lean_object* v_toBind_3390_, lean_object* v_inst_3391_, lean_object* v_a_3392_, lean_object* v_a_3393_){
_start:
{
uint8_t v_closed_3394_; 
v_closed_3394_ = lean_ctor_get_uint8(v_a_3393_, sizeof(void*)*10);
if (v_closed_3394_ == 0)
{
lean_object* v_capacity_3395_; lean_object* v_size_3396_; lean_object* v_receivers_3397_; lean_object* v___x_3398_; 
v_capacity_3395_ = lean_ctor_get(v_a_3393_, 2);
lean_inc(v_capacity_3395_);
v_size_3396_ = lean_ctor_get(v_a_3393_, 3);
lean_inc(v_size_3396_);
v_receivers_3397_ = lean_ctor_get(v_a_3393_, 7);
lean_inc(v_receivers_3397_);
lean_dec_ref(v_a_3393_);
v___x_3398_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___f_3386_, v_receivers_3397_, v_receiverId_3387_);
if (lean_obj_tag(v___x_3398_) == 0)
{
lean_object* v_toPure_3399_; lean_object* v___x_3400_; lean_object* v___x_3401_; 
lean_dec(v_size_3396_);
lean_dec(v_capacity_3395_);
lean_dec_ref(v_inst_3391_);
lean_dec(v_toBind_3390_);
lean_dec(v_inst_3389_);
v_toPure_3399_ = lean_ctor_get(v_toApplicative_3388_, 1);
lean_inc(v_toPure_3399_);
lean_dec_ref(v_toApplicative_3388_);
v___x_3400_ = lean_box(v_closed_3394_);
v___x_3401_ = lean_apply_2(v_toPure_3399_, lean_box(0), v___x_3400_);
return v___x_3401_;
}
else
{
lean_object* v_val_3402_; lean_object* v___x_3403_; uint8_t v___x_3404_; 
v_val_3402_ = lean_ctor_get(v___x_3398_, 0);
lean_inc(v_val_3402_);
lean_dec_ref_known(v___x_3398_, 1);
v___x_3403_ = lean_unsigned_to_nat(0u);
v___x_3404_ = lean_nat_dec_eq(v_size_3396_, v___x_3403_);
lean_dec(v_size_3396_);
if (v___x_3404_ == 0)
{
lean_object* v___f_3405_; lean_object* v___f_3406_; lean_object* v___x_3407_; lean_object* v___x_3408_; lean_object* v___x_3409_; 
lean_inc(v_val_3402_);
v___f_3405_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_3405_, 0, v_toApplicative_3388_);
lean_closure_set(v___f_3405_, 1, v_val_3402_);
lean_inc(v_toBind_3390_);
lean_inc(v_inst_3389_);
v___f_3406_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__0), 4, 3);
lean_closure_set(v___f_3406_, 0, v_inst_3389_);
lean_closure_set(v___f_3406_, 1, v_toBind_3390_);
lean_closure_set(v___f_3406_, 2, v___f_3405_);
v___x_3407_ = lean_nat_mod(v_val_3402_, v_capacity_3395_);
lean_dec(v_capacity_3395_);
lean_dec(v_val_3402_);
v___x_3408_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___redArg(v_inst_3391_, v_inst_3389_, v___x_3407_, v_a_3392_);
v___x_3409_ = lean_apply_4(v_toBind_3390_, lean_box(0), lean_box(0), v___x_3408_, v___f_3406_);
return v___x_3409_;
}
else
{
lean_object* v_toPure_3410_; lean_object* v___x_3411_; lean_object* v___x_3412_; 
lean_dec(v_val_3402_);
lean_dec(v_capacity_3395_);
lean_dec_ref(v_inst_3391_);
lean_dec(v_toBind_3390_);
lean_dec(v_inst_3389_);
v_toPure_3410_ = lean_ctor_get(v_toApplicative_3388_, 1);
lean_inc(v_toPure_3410_);
lean_dec_ref(v_toApplicative_3388_);
v___x_3411_ = lean_box(v_closed_3394_);
v___x_3412_ = lean_apply_2(v_toPure_3410_, lean_box(0), v___x_3411_);
return v___x_3412_;
}
}
}
else
{
lean_object* v_toPure_3413_; lean_object* v___x_3414_; lean_object* v___x_3415_; 
lean_dec_ref(v_a_3393_);
lean_dec_ref(v_inst_3391_);
lean_dec(v_toBind_3390_);
lean_dec(v_inst_3389_);
lean_dec(v_receiverId_3387_);
lean_dec_ref(v___f_3386_);
v_toPure_3413_ = lean_ctor_get(v_toApplicative_3388_, 1);
lean_inc(v_toPure_3413_);
lean_dec_ref(v_toApplicative_3388_);
v___x_3414_ = lean_box(v_closed_3394_);
v___x_3415_ = lean_apply_2(v_toPure_3413_, lean_box(0), v___x_3414_);
return v___x_3415_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__2___boxed(lean_object* v___f_3416_, lean_object* v_receiverId_3417_, lean_object* v_toApplicative_3418_, lean_object* v_inst_3419_, lean_object* v_toBind_3420_, lean_object* v_inst_3421_, lean_object* v_a_3422_, lean_object* v_a_3423_){
_start:
{
lean_object* v_res_3424_; 
v_res_3424_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__2(v___f_3416_, v_receiverId_3417_, v_toApplicative_3418_, v_inst_3419_, v_toBind_3420_, v_inst_3421_, v_a_3422_, v_a_3423_);
lean_dec(v_a_3422_);
return v_res_3424_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg(lean_object* v_inst_3425_, lean_object* v_inst_3426_, lean_object* v_receiverId_3427_, lean_object* v_a_3428_){
_start:
{
lean_object* v_toApplicative_3429_; lean_object* v_toBind_3430_; lean_object* v___f_3431_; lean_object* v___f_3432_; lean_object* v___x_3433_; lean_object* v___x_3434_; lean_object* v___x_3435_; 
v_toApplicative_3429_ = lean_ctor_get(v_inst_3425_, 0);
lean_inc_ref(v_toApplicative_3429_);
v_toBind_3430_ = lean_ctor_get(v_inst_3425_, 1);
lean_inc_n(v_toBind_3430_, 2);
v___f_3431_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___closed__0));
lean_inc_n(v_a_3428_, 2);
lean_inc(v_inst_3426_);
v___f_3432_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__2___boxed), 8, 7);
lean_closure_set(v___f_3432_, 0, v___f_3431_);
lean_closure_set(v___f_3432_, 1, v_receiverId_3427_);
lean_closure_set(v___f_3432_, 2, v_toApplicative_3429_);
lean_closure_set(v___f_3432_, 3, v_inst_3426_);
lean_closure_set(v___f_3432_, 4, v_toBind_3430_);
lean_closure_set(v___f_3432_, 5, v_inst_3425_);
lean_closure_set(v___f_3432_, 6, v_a_3428_);
v___x_3433_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_3433_, 0, lean_box(0));
lean_closure_set(v___x_3433_, 1, lean_box(0));
lean_closure_set(v___x_3433_, 2, v_a_3428_);
v___x_3434_ = lean_apply_2(v_inst_3426_, lean_box(0), v___x_3433_);
v___x_3435_ = lean_apply_4(v_toBind_3430_, lean_box(0), lean_box(0), v___x_3434_, v___f_3432_);
return v___x_3435_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___boxed(lean_object* v_inst_3436_, lean_object* v_inst_3437_, lean_object* v_receiverId_3438_, lean_object* v_a_3439_){
_start:
{
lean_object* v_res_3440_; 
v_res_3440_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg(v_inst_3436_, v_inst_3437_, v_receiverId_3438_, v_a_3439_);
lean_dec(v_a_3439_);
return v_res_3440_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27(lean_object* v_m_3441_, lean_object* v_00_u03b1_3442_, lean_object* v_inst_3443_, lean_object* v_inst_3444_, lean_object* v_inst_3445_, lean_object* v_inst_3446_, lean_object* v_receiverId_3447_, lean_object* v_a_3448_){
_start:
{
lean_object* v_toApplicative_3449_; lean_object* v_toBind_3450_; lean_object* v___f_3451_; lean_object* v___f_3452_; lean_object* v___x_3453_; lean_object* v___x_3454_; lean_object* v___x_3455_; 
v_toApplicative_3449_ = lean_ctor_get(v_inst_3443_, 0);
lean_inc_ref(v_toApplicative_3449_);
v_toBind_3450_ = lean_ctor_get(v_inst_3443_, 1);
lean_inc_n(v_toBind_3450_, 2);
v___f_3451_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___closed__0));
lean_inc_n(v_a_3448_, 2);
lean_inc(v_inst_3444_);
v___f_3452_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__2___boxed), 8, 7);
lean_closure_set(v___f_3452_, 0, v___f_3451_);
lean_closure_set(v___f_3452_, 1, v_receiverId_3447_);
lean_closure_set(v___f_3452_, 2, v_toApplicative_3449_);
lean_closure_set(v___f_3452_, 3, v_inst_3444_);
lean_closure_set(v___f_3452_, 4, v_toBind_3450_);
lean_closure_set(v___f_3452_, 5, v_inst_3443_);
lean_closure_set(v___f_3452_, 6, v_a_3448_);
v___x_3453_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_3453_, 0, lean_box(0));
lean_closure_set(v___x_3453_, 1, lean_box(0));
lean_closure_set(v___x_3453_, 2, v_a_3448_);
v___x_3454_ = lean_apply_2(v_inst_3444_, lean_box(0), v___x_3453_);
v___x_3455_ = lean_apply_4(v_toBind_3450_, lean_box(0), lean_box(0), v___x_3454_, v___f_3452_);
return v___x_3455_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___boxed(lean_object* v_m_3456_, lean_object* v_00_u03b1_3457_, lean_object* v_inst_3458_, lean_object* v_inst_3459_, lean_object* v_inst_3460_, lean_object* v_inst_3461_, lean_object* v_receiverId_3462_, lean_object* v_a_3463_){
_start:
{
lean_object* v_res_3464_; 
v_res_3464_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27(v_m_3456_, v_00_u03b1_3457_, v_inst_3458_, v_inst_3459_, v_inst_3460_, v_inst_3461_, v_receiverId_3462_, v_a_3463_);
lean_dec(v_a_3463_);
lean_dec(v_inst_3461_);
lean_dec(v_inst_3460_);
return v_res_3464_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___redArg(lean_object* v_w_3467_, lean_object* v_lose_3468_){
_start:
{
lean_object* v_finished_3470_; lean_object* v_promise_3471_; lean_object* v___x_3472_; uint8_t v___y_3474_; uint8_t v___x_3482_; 
v_finished_3470_ = lean_ctor_get(v_w_3467_, 0);
v_promise_3471_ = lean_ctor_get(v_w_3467_, 1);
v___x_3472_ = lean_st_ref_take(v_finished_3470_);
v___x_3482_ = lean_unbox(v___x_3472_);
lean_dec(v___x_3472_);
if (v___x_3482_ == 0)
{
uint8_t v___x_3483_; 
v___x_3483_ = 1;
v___y_3474_ = v___x_3483_;
goto v___jp_3473_;
}
else
{
uint8_t v___x_3484_; 
v___x_3484_ = 0;
v___y_3474_ = v___x_3484_;
goto v___jp_3473_;
}
v___jp_3473_:
{
uint8_t v___x_3475_; lean_object* v___x_3476_; lean_object* v___x_3477_; 
v___x_3475_ = 1;
v___x_3476_ = lean_box(v___x_3475_);
v___x_3477_ = lean_st_ref_put(v_finished_3470_, v___x_3476_);
if (v___y_3474_ == 0)
{
lean_object* v___x_3478_; 
v___x_3478_ = lean_apply_1(v_lose_3468_, lean_box(0));
return v___x_3478_;
}
else
{
lean_object* v___x_3479_; lean_object* v___x_3480_; lean_object* v___x_3481_; 
lean_dec_ref(v_lose_3468_);
v___x_3479_ = ((lean_object*)(l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___redArg___closed__0));
v___x_3480_ = lean_io_promise_resolve(v___x_3479_, v_promise_3471_);
v___x_3481_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3481_, 0, v___x_3480_);
return v___x_3481_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___redArg___boxed(lean_object* v_w_3485_, lean_object* v_lose_3486_, lean_object* v___y_3487_){
_start:
{
lean_object* v_res_3488_; 
v_res_3488_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___redArg(v_w_3485_, v_lose_3486_);
lean_dec_ref(v_w_3485_);
return v_res_3488_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0(lean_object* v_00_u03b1_3489_, lean_object* v_w_3490_, lean_object* v_lose_3491_){
_start:
{
lean_object* v___x_3493_; 
v___x_3493_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___redArg(v_w_3490_, v_lose_3491_);
return v___x_3493_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___boxed(lean_object* v_00_u03b1_3494_, lean_object* v_w_3495_, lean_object* v_lose_3496_, lean_object* v___y_3497_){
_start:
{
lean_object* v_res_3498_; 
v_res_3498_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0(v_00_u03b1_3494_, v_w_3495_, v_lose_3496_);
lean_dec_ref(v_w_3495_);
return v_res_3498_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1___redArg(lean_object* v_receiverId_3499_, lean_object* v_a_3500_){
_start:
{
lean_object* v___x_3502_; lean_object* v_receivers_3503_; lean_object* v___x_3504_; 
v___x_3502_ = lean_st_ref_get(v_a_3500_);
v_receivers_3503_ = lean_ctor_get(v___x_3502_, 7);
lean_inc(v_receivers_3503_);
lean_dec(v___x_3502_);
v___x_3504_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(v_receivers_3503_, v_receiverId_3499_);
if (lean_obj_tag(v___x_3504_) == 0)
{
lean_object* v___x_3505_; lean_object* v___x_3506_; 
lean_dec(v_receivers_3503_);
lean_dec(v_receiverId_3499_);
v___x_3505_ = lean_box(0);
v___x_3506_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3506_, 0, v___x_3505_);
return v___x_3506_;
}
else
{
lean_object* v_val_3507_; lean_object* v___x_3508_; 
v_val_3507_ = lean_ctor_get(v___x_3504_, 0);
lean_inc(v_val_3507_);
lean_dec_ref_known(v___x_3504_, 1);
v___x_3508_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0___redArg(v_val_3507_, v_a_3500_);
lean_dec(v_val_3507_);
if (lean_obj_tag(v___x_3508_) == 0)
{
lean_object* v_a_3509_; 
v_a_3509_ = lean_ctor_get(v___x_3508_, 0);
if (lean_obj_tag(v_a_3509_) == 0)
{
lean_dec(v_receivers_3503_);
lean_dec(v_receiverId_3499_);
return v___x_3508_;
}
else
{
lean_object* v___x_3511_; uint8_t v_isShared_3512_; uint8_t v_isSharedCheck_3537_; 
lean_inc_ref(v_a_3509_);
v_isSharedCheck_3537_ = !lean_is_exclusive(v___x_3508_);
if (v_isSharedCheck_3537_ == 0)
{
lean_object* v_unused_3538_; 
v_unused_3538_ = lean_ctor_get(v___x_3508_, 0);
lean_dec(v_unused_3538_);
v___x_3511_ = v___x_3508_;
v_isShared_3512_ = v_isSharedCheck_3537_;
goto v_resetjp_3510_;
}
else
{
lean_dec(v___x_3508_);
v___x_3511_ = lean_box(0);
v_isShared_3512_ = v_isSharedCheck_3537_;
goto v_resetjp_3510_;
}
v_resetjp_3510_:
{
lean_object* v___x_3513_; lean_object* v_producers_3514_; lean_object* v_waiters_3515_; lean_object* v_capacity_3516_; lean_object* v_size_3517_; lean_object* v_buffer_3518_; lean_object* v_write_3519_; lean_object* v_read_3520_; lean_object* v_nextId_3521_; uint8_t v_closed_3522_; lean_object* v_pos_3523_; lean_object* v___x_3525_; uint8_t v_isShared_3526_; uint8_t v_isSharedCheck_3535_; 
v___x_3513_ = lean_st_ref_take(v_a_3500_);
v_producers_3514_ = lean_ctor_get(v___x_3513_, 0);
v_waiters_3515_ = lean_ctor_get(v___x_3513_, 1);
v_capacity_3516_ = lean_ctor_get(v___x_3513_, 2);
v_size_3517_ = lean_ctor_get(v___x_3513_, 3);
v_buffer_3518_ = lean_ctor_get(v___x_3513_, 4);
v_write_3519_ = lean_ctor_get(v___x_3513_, 5);
v_read_3520_ = lean_ctor_get(v___x_3513_, 6);
v_nextId_3521_ = lean_ctor_get(v___x_3513_, 8);
v_closed_3522_ = lean_ctor_get_uint8(v___x_3513_, sizeof(void*)*10);
v_pos_3523_ = lean_ctor_get(v___x_3513_, 9);
v_isSharedCheck_3535_ = !lean_is_exclusive(v___x_3513_);
if (v_isSharedCheck_3535_ == 0)
{
lean_object* v_unused_3536_; 
v_unused_3536_ = lean_ctor_get(v___x_3513_, 7);
lean_dec(v_unused_3536_);
v___x_3525_ = v___x_3513_;
v_isShared_3526_ = v_isSharedCheck_3535_;
goto v_resetjp_3524_;
}
else
{
lean_inc(v_pos_3523_);
lean_inc(v_nextId_3521_);
lean_inc(v_read_3520_);
lean_inc(v_write_3519_);
lean_inc(v_buffer_3518_);
lean_inc(v_size_3517_);
lean_inc(v_capacity_3516_);
lean_inc(v_waiters_3515_);
lean_inc(v_producers_3514_);
lean_dec(v___x_3513_);
v___x_3525_ = lean_box(0);
v_isShared_3526_ = v_isSharedCheck_3535_;
goto v_resetjp_3524_;
}
v_resetjp_3524_:
{
lean_object* v___x_3527_; lean_object* v___x_3529_; 
v___x_3527_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__1(v_receiverId_3499_, v_receivers_3503_);
if (v_isShared_3526_ == 0)
{
lean_ctor_set(v___x_3525_, 7, v___x_3527_);
v___x_3529_ = v___x_3525_;
goto v_reusejp_3528_;
}
else
{
lean_object* v_reuseFailAlloc_3534_; 
v_reuseFailAlloc_3534_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_3534_, 0, v_producers_3514_);
lean_ctor_set(v_reuseFailAlloc_3534_, 1, v_waiters_3515_);
lean_ctor_set(v_reuseFailAlloc_3534_, 2, v_capacity_3516_);
lean_ctor_set(v_reuseFailAlloc_3534_, 3, v_size_3517_);
lean_ctor_set(v_reuseFailAlloc_3534_, 4, v_buffer_3518_);
lean_ctor_set(v_reuseFailAlloc_3534_, 5, v_write_3519_);
lean_ctor_set(v_reuseFailAlloc_3534_, 6, v_read_3520_);
lean_ctor_set(v_reuseFailAlloc_3534_, 7, v___x_3527_);
lean_ctor_set(v_reuseFailAlloc_3534_, 8, v_nextId_3521_);
lean_ctor_set(v_reuseFailAlloc_3534_, 9, v_pos_3523_);
lean_ctor_set_uint8(v_reuseFailAlloc_3534_, sizeof(void*)*10, v_closed_3522_);
v___x_3529_ = v_reuseFailAlloc_3534_;
goto v_reusejp_3528_;
}
v_reusejp_3528_:
{
lean_object* v___x_3530_; lean_object* v___x_3532_; 
v___x_3530_ = lean_st_ref_put(v_a_3500_, v___x_3529_);
if (v_isShared_3512_ == 0)
{
v___x_3532_ = v___x_3511_;
goto v_reusejp_3531_;
}
else
{
lean_object* v_reuseFailAlloc_3533_; 
v_reuseFailAlloc_3533_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3533_, 0, v_a_3509_);
v___x_3532_ = v_reuseFailAlloc_3533_;
goto v_reusejp_3531_;
}
v_reusejp_3531_:
{
return v___x_3532_;
}
}
}
}
}
}
else
{
lean_dec(v_receivers_3503_);
lean_dec(v_receiverId_3499_);
return v___x_3508_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1___redArg___boxed(lean_object* v_receiverId_3539_, lean_object* v_a_3540_, lean_object* v___y_3541_){
_start:
{
lean_object* v_res_3542_; 
v_res_3542_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1___redArg(v_receiverId_3539_, v_a_3540_);
lean_dec(v_a_3540_);
return v_res_3542_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2___redArg(lean_object* v___x_3543_, lean_object* v_w_3544_, lean_object* v_lose_3545_, lean_object* v___y_3546_){
_start:
{
lean_object* v_finished_3548_; lean_object* v_promise_3549_; lean_object* v___x_3550_; uint8_t v___y_3552_; uint8_t v___x_3576_; 
v_finished_3548_ = lean_ctor_get(v_w_3544_, 0);
v_promise_3549_ = lean_ctor_get(v_w_3544_, 1);
v___x_3550_ = lean_st_ref_take(v_finished_3548_);
v___x_3576_ = lean_unbox(v___x_3550_);
lean_dec(v___x_3550_);
if (v___x_3576_ == 0)
{
uint8_t v___x_3577_; 
v___x_3577_ = 1;
v___y_3552_ = v___x_3577_;
goto v___jp_3551_;
}
else
{
uint8_t v___x_3578_; 
v___x_3578_ = 0;
v___y_3552_ = v___x_3578_;
goto v___jp_3551_;
}
v___jp_3551_:
{
uint8_t v___x_3553_; lean_object* v___x_3554_; lean_object* v___x_3555_; 
v___x_3553_ = 1;
v___x_3554_ = lean_box(v___x_3553_);
v___x_3555_ = lean_st_ref_put(v_finished_3548_, v___x_3554_);
if (v___y_3552_ == 0)
{
lean_object* v___x_3556_; 
lean_dec(v___x_3543_);
lean_inc(v___y_3546_);
v___x_3556_ = lean_apply_2(v_lose_3545_, v___y_3546_, lean_box(0));
return v___x_3556_;
}
else
{
lean_object* v___x_3557_; 
lean_dec_ref(v_lose_3545_);
v___x_3557_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1___redArg(v___x_3543_, v___y_3546_);
if (lean_obj_tag(v___x_3557_) == 0)
{
lean_object* v_a_3558_; lean_object* v___x_3560_; uint8_t v_isShared_3561_; uint8_t v_isSharedCheck_3567_; 
v_a_3558_ = lean_ctor_get(v___x_3557_, 0);
v_isSharedCheck_3567_ = !lean_is_exclusive(v___x_3557_);
if (v_isSharedCheck_3567_ == 0)
{
v___x_3560_ = v___x_3557_;
v_isShared_3561_ = v_isSharedCheck_3567_;
goto v_resetjp_3559_;
}
else
{
lean_inc(v_a_3558_);
lean_dec(v___x_3557_);
v___x_3560_ = lean_box(0);
v_isShared_3561_ = v_isSharedCheck_3567_;
goto v_resetjp_3559_;
}
v_resetjp_3559_:
{
lean_object* v___x_3562_; lean_object* v___x_3563_; lean_object* v___x_3565_; 
v___x_3562_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3562_, 0, v_a_3558_);
v___x_3563_ = lean_io_promise_resolve(v___x_3562_, v_promise_3549_);
if (v_isShared_3561_ == 0)
{
lean_ctor_set(v___x_3560_, 0, v___x_3563_);
v___x_3565_ = v___x_3560_;
goto v_reusejp_3564_;
}
else
{
lean_object* v_reuseFailAlloc_3566_; 
v_reuseFailAlloc_3566_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3566_, 0, v___x_3563_);
v___x_3565_ = v_reuseFailAlloc_3566_;
goto v_reusejp_3564_;
}
v_reusejp_3564_:
{
return v___x_3565_;
}
}
}
else
{
lean_object* v_a_3568_; lean_object* v___x_3570_; uint8_t v_isShared_3571_; uint8_t v_isSharedCheck_3575_; 
v_a_3568_ = lean_ctor_get(v___x_3557_, 0);
v_isSharedCheck_3575_ = !lean_is_exclusive(v___x_3557_);
if (v_isSharedCheck_3575_ == 0)
{
v___x_3570_ = v___x_3557_;
v_isShared_3571_ = v_isSharedCheck_3575_;
goto v_resetjp_3569_;
}
else
{
lean_inc(v_a_3568_);
lean_dec(v___x_3557_);
v___x_3570_ = lean_box(0);
v_isShared_3571_ = v_isSharedCheck_3575_;
goto v_resetjp_3569_;
}
v_resetjp_3569_:
{
lean_object* v___x_3573_; 
if (v_isShared_3571_ == 0)
{
v___x_3573_ = v___x_3570_;
goto v_reusejp_3572_;
}
else
{
lean_object* v_reuseFailAlloc_3574_; 
v_reuseFailAlloc_3574_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3574_, 0, v_a_3568_);
v___x_3573_ = v_reuseFailAlloc_3574_;
goto v_reusejp_3572_;
}
v_reusejp_3572_:
{
return v___x_3573_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2___redArg___boxed(lean_object* v___x_3579_, lean_object* v_w_3580_, lean_object* v_lose_3581_, lean_object* v___y_3582_, lean_object* v___y_3583_){
_start:
{
lean_object* v_res_3584_; 
v_res_3584_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2___redArg(v___x_3579_, v_w_3580_, v_lose_3581_, v___y_3582_);
lean_dec(v___y_3582_);
lean_dec_ref(v_w_3580_);
return v_res_3584_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2(lean_object* v_00_u03b1_3585_, lean_object* v___x_3586_, lean_object* v_w_3587_, lean_object* v_lose_3588_, lean_object* v___y_3589_){
_start:
{
lean_object* v___x_3591_; 
v___x_3591_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2___redArg(v___x_3586_, v_w_3587_, v_lose_3588_, v___y_3589_);
return v___x_3591_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2___boxed(lean_object* v_00_u03b1_3592_, lean_object* v___x_3593_, lean_object* v_w_3594_, lean_object* v_lose_3595_, lean_object* v___y_3596_, lean_object* v___y_3597_){
_start:
{
lean_object* v_res_3598_; 
v_res_3598_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2(v_00_u03b1_3592_, v___x_3593_, v_w_3594_, v_lose_3595_, v___y_3596_);
lean_dec(v___y_3596_);
lean_dec_ref(v_w_3594_);
return v_res_3598_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__0(lean_object* v___x_3599_){
_start:
{
lean_object* v___x_3601_; 
v___x_3601_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3601_, 0, v___x_3599_);
return v___x_3601_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__0___boxed(lean_object* v___x_3602_, lean_object* v___y_3603_){
_start:
{
lean_object* v_res_3604_; 
v_res_3604_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__0(v___x_3602_);
return v_res_3604_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__4(lean_object* v_id_3605_, lean_object* v___f_3606_, lean_object* v___y_3607_){
_start:
{
lean_object* v___x_3609_; uint8_t v_closed_3610_; 
v___x_3609_ = lean_st_ref_get(v___y_3607_);
v_closed_3610_ = lean_ctor_get_uint8(v___x_3609_, sizeof(void*)*10);
if (v_closed_3610_ == 0)
{
lean_object* v_capacity_3611_; lean_object* v_size_3612_; lean_object* v_receivers_3613_; lean_object* v___x_3614_; 
v_capacity_3611_ = lean_ctor_get(v___x_3609_, 2);
lean_inc(v_capacity_3611_);
v_size_3612_ = lean_ctor_get(v___x_3609_, 3);
lean_inc(v_size_3612_);
v_receivers_3613_ = lean_ctor_get(v___x_3609_, 7);
lean_inc(v_receivers_3613_);
lean_dec(v___x_3609_);
v___x_3614_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(v_receivers_3613_, v_id_3605_);
lean_dec(v_receivers_3613_);
if (lean_obj_tag(v___x_3614_) == 0)
{
lean_object* v___x_3615_; lean_object* v___x_3616_; 
lean_dec(v_size_3612_);
lean_dec(v_capacity_3611_);
v___x_3615_ = lean_box(v_closed_3610_);
lean_inc(v___y_3607_);
v___x_3616_ = lean_apply_3(v___f_3606_, v___x_3615_, v___y_3607_, lean_box(0));
return v___x_3616_;
}
else
{
lean_object* v_val_3617_; lean_object* v___x_3618_; uint8_t v___x_3619_; 
v_val_3617_ = lean_ctor_get(v___x_3614_, 0);
lean_inc(v_val_3617_);
lean_dec_ref_known(v___x_3614_, 1);
v___x_3618_ = lean_unsigned_to_nat(0u);
v___x_3619_ = lean_nat_dec_eq(v_size_3612_, v___x_3618_);
lean_dec(v_size_3612_);
if (v___x_3619_ == 0)
{
lean_object* v___x_3620_; lean_object* v___x_3621_; 
v___x_3620_ = lean_nat_mod(v_val_3617_, v_capacity_3611_);
lean_dec(v_capacity_3611_);
v___x_3621_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1___redArg(v___x_3620_, v___y_3607_);
lean_dec(v___x_3620_);
if (lean_obj_tag(v___x_3621_) == 0)
{
lean_object* v_a_3622_; lean_object* v___x_3623_; lean_object* v_pos_3624_; uint8_t v___x_3625_; lean_object* v___x_3626_; lean_object* v___x_3627_; 
v_a_3622_ = lean_ctor_get(v___x_3621_, 0);
lean_inc(v_a_3622_);
lean_dec_ref_known(v___x_3621_, 1);
v___x_3623_ = lean_st_ref_get(v_a_3622_);
lean_dec(v_a_3622_);
v_pos_3624_ = lean_ctor_get(v___x_3623_, 1);
lean_inc(v_pos_3624_);
lean_dec(v___x_3623_);
v___x_3625_ = lean_nat_dec_eq(v_pos_3624_, v_val_3617_);
lean_dec(v_val_3617_);
lean_dec(v_pos_3624_);
v___x_3626_ = lean_box(v___x_3625_);
lean_inc(v___y_3607_);
v___x_3627_ = lean_apply_3(v___f_3606_, v___x_3626_, v___y_3607_, lean_box(0));
return v___x_3627_;
}
else
{
lean_object* v_a_3628_; lean_object* v___x_3630_; uint8_t v_isShared_3631_; uint8_t v_isSharedCheck_3635_; 
lean_dec(v_val_3617_);
lean_dec_ref(v___f_3606_);
v_a_3628_ = lean_ctor_get(v___x_3621_, 0);
v_isSharedCheck_3635_ = !lean_is_exclusive(v___x_3621_);
if (v_isSharedCheck_3635_ == 0)
{
v___x_3630_ = v___x_3621_;
v_isShared_3631_ = v_isSharedCheck_3635_;
goto v_resetjp_3629_;
}
else
{
lean_inc(v_a_3628_);
lean_dec(v___x_3621_);
v___x_3630_ = lean_box(0);
v_isShared_3631_ = v_isSharedCheck_3635_;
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
lean_object* v_reuseFailAlloc_3634_; 
v_reuseFailAlloc_3634_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3634_, 0, v_a_3628_);
v___x_3633_ = v_reuseFailAlloc_3634_;
goto v_reusejp_3632_;
}
v_reusejp_3632_:
{
return v___x_3633_;
}
}
}
}
else
{
lean_object* v___x_3636_; lean_object* v___x_3637_; 
lean_dec(v_val_3617_);
lean_dec(v_capacity_3611_);
v___x_3636_ = lean_box(v_closed_3610_);
lean_inc(v___y_3607_);
v___x_3637_ = lean_apply_3(v___f_3606_, v___x_3636_, v___y_3607_, lean_box(0));
return v___x_3637_;
}
}
}
else
{
lean_object* v___x_3638_; lean_object* v___x_3639_; 
lean_dec(v___x_3609_);
v___x_3638_ = lean_box(v_closed_3610_);
lean_inc(v___y_3607_);
v___x_3639_ = lean_apply_3(v___f_3606_, v___x_3638_, v___y_3607_, lean_box(0));
return v___x_3639_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__4___boxed(lean_object* v_id_3640_, lean_object* v___f_3641_, lean_object* v___y_3642_, lean_object* v___y_3643_){
_start:
{
lean_object* v_res_3644_; 
v_res_3644_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__4(v_id_3640_, v___f_3641_, v___y_3642_);
lean_dec(v___y_3642_);
lean_dec(v_id_3640_);
return v_res_3644_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__2(uint8_t v_____do__lift_3645_, lean_object* v___y_3646_){
_start:
{
lean_object* v___x_3648_; lean_object* v_producers_3649_; lean_object* v_waiters_3650_; lean_object* v_capacity_3651_; lean_object* v_size_3652_; lean_object* v_buffer_3653_; lean_object* v_write_3654_; lean_object* v_read_3655_; lean_object* v_receivers_3656_; lean_object* v_nextId_3657_; uint8_t v_closed_3658_; lean_object* v_pos_3659_; lean_object* v___x_3661_; uint8_t v_isShared_3662_; uint8_t v_isSharedCheck_3682_; 
v___x_3648_ = lean_st_ref_get(v___y_3646_);
v_producers_3649_ = lean_ctor_get(v___x_3648_, 0);
v_waiters_3650_ = lean_ctor_get(v___x_3648_, 1);
v_capacity_3651_ = lean_ctor_get(v___x_3648_, 2);
v_size_3652_ = lean_ctor_get(v___x_3648_, 3);
v_buffer_3653_ = lean_ctor_get(v___x_3648_, 4);
v_write_3654_ = lean_ctor_get(v___x_3648_, 5);
v_read_3655_ = lean_ctor_get(v___x_3648_, 6);
v_receivers_3656_ = lean_ctor_get(v___x_3648_, 7);
v_nextId_3657_ = lean_ctor_get(v___x_3648_, 8);
v_closed_3658_ = lean_ctor_get_uint8(v___x_3648_, sizeof(void*)*10);
v_pos_3659_ = lean_ctor_get(v___x_3648_, 9);
v_isSharedCheck_3682_ = !lean_is_exclusive(v___x_3648_);
if (v_isSharedCheck_3682_ == 0)
{
v___x_3661_ = v___x_3648_;
v_isShared_3662_ = v_isSharedCheck_3682_;
goto v_resetjp_3660_;
}
else
{
lean_inc(v_pos_3659_);
lean_inc(v_nextId_3657_);
lean_inc(v_receivers_3656_);
lean_inc(v_read_3655_);
lean_inc(v_write_3654_);
lean_inc(v_buffer_3653_);
lean_inc(v_size_3652_);
lean_inc(v_capacity_3651_);
lean_inc(v_waiters_3650_);
lean_inc(v_producers_3649_);
lean_dec(v___x_3648_);
v___x_3661_ = lean_box(0);
v_isShared_3662_ = v_isSharedCheck_3682_;
goto v_resetjp_3660_;
}
v_resetjp_3660_:
{
lean_object* v___x_3663_; 
v___x_3663_ = l_Std_Queue_dequeue_x3f___redArg(v_waiters_3650_);
if (lean_obj_tag(v___x_3663_) == 0)
{
lean_object* v___x_3664_; lean_object* v___x_3665_; 
lean_del_object(v___x_3661_);
lean_dec(v_pos_3659_);
lean_dec(v_nextId_3657_);
lean_dec(v_receivers_3656_);
lean_dec(v_read_3655_);
lean_dec(v_write_3654_);
lean_dec_ref(v_buffer_3653_);
lean_dec(v_size_3652_);
lean_dec(v_capacity_3651_);
lean_dec_ref(v_producers_3649_);
v___x_3664_ = lean_box(0);
v___x_3665_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3665_, 0, v___x_3664_);
return v___x_3665_;
}
else
{
lean_object* v_val_3666_; lean_object* v___x_3668_; uint8_t v_isShared_3669_; uint8_t v_isSharedCheck_3681_; 
v_val_3666_ = lean_ctor_get(v___x_3663_, 0);
v_isSharedCheck_3681_ = !lean_is_exclusive(v___x_3663_);
if (v_isSharedCheck_3681_ == 0)
{
v___x_3668_ = v___x_3663_;
v_isShared_3669_ = v_isSharedCheck_3681_;
goto v_resetjp_3667_;
}
else
{
lean_inc(v_val_3666_);
lean_dec(v___x_3663_);
v___x_3668_ = lean_box(0);
v_isShared_3669_ = v_isSharedCheck_3681_;
goto v_resetjp_3667_;
}
v_resetjp_3667_:
{
lean_object* v_fst_3670_; lean_object* v_snd_3671_; lean_object* v___x_3672_; lean_object* v___x_3674_; 
v_fst_3670_ = lean_ctor_get(v_val_3666_, 0);
lean_inc(v_fst_3670_);
v_snd_3671_ = lean_ctor_get(v_val_3666_, 1);
lean_inc(v_snd_3671_);
lean_dec(v_val_3666_);
v___x_3672_ = l___private_Std_Sync_Broadcast_0__Std_Broadcast_Consumer_resolve___redArg(v_fst_3670_, v_____do__lift_3645_);
lean_dec(v_fst_3670_);
if (v_isShared_3662_ == 0)
{
lean_ctor_set(v___x_3661_, 1, v_snd_3671_);
v___x_3674_ = v___x_3661_;
goto v_reusejp_3673_;
}
else
{
lean_object* v_reuseFailAlloc_3680_; 
v_reuseFailAlloc_3680_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_3680_, 0, v_producers_3649_);
lean_ctor_set(v_reuseFailAlloc_3680_, 1, v_snd_3671_);
lean_ctor_set(v_reuseFailAlloc_3680_, 2, v_capacity_3651_);
lean_ctor_set(v_reuseFailAlloc_3680_, 3, v_size_3652_);
lean_ctor_set(v_reuseFailAlloc_3680_, 4, v_buffer_3653_);
lean_ctor_set(v_reuseFailAlloc_3680_, 5, v_write_3654_);
lean_ctor_set(v_reuseFailAlloc_3680_, 6, v_read_3655_);
lean_ctor_set(v_reuseFailAlloc_3680_, 7, v_receivers_3656_);
lean_ctor_set(v_reuseFailAlloc_3680_, 8, v_nextId_3657_);
lean_ctor_set(v_reuseFailAlloc_3680_, 9, v_pos_3659_);
lean_ctor_set_uint8(v_reuseFailAlloc_3680_, sizeof(void*)*10, v_closed_3658_);
v___x_3674_ = v_reuseFailAlloc_3680_;
goto v_reusejp_3673_;
}
v_reusejp_3673_:
{
lean_object* v___x_3675_; lean_object* v___x_3676_; lean_object* v___x_3678_; 
v___x_3675_ = lean_box(0);
v___x_3676_ = lean_st_ref_swap(v___y_3646_, v___x_3674_);
lean_dec(v___x_3676_);
if (v_isShared_3669_ == 0)
{
lean_ctor_set_tag(v___x_3668_, 0);
lean_ctor_set(v___x_3668_, 0, v___x_3675_);
v___x_3678_ = v___x_3668_;
goto v_reusejp_3677_;
}
else
{
lean_object* v_reuseFailAlloc_3679_; 
v_reuseFailAlloc_3679_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3679_, 0, v___x_3675_);
v___x_3678_ = v_reuseFailAlloc_3679_;
goto v_reusejp_3677_;
}
v_reusejp_3677_:
{
return v___x_3678_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__2___boxed(lean_object* v_____do__lift_3683_, lean_object* v___y_3684_, lean_object* v___y_3685_){
_start:
{
uint8_t v_____do__lift_3753__boxed_3686_; lean_object* v_res_3687_; 
v_____do__lift_3753__boxed_3686_ = lean_unbox(v_____do__lift_3683_);
v_res_3687_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__2(v_____do__lift_3753__boxed_3686_, v___y_3684_);
lean_dec(v___y_3684_);
return v_res_3687_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__3(lean_object* v_waiter_3688_, lean_object* v___f_3689_, lean_object* v_id_3690_, uint8_t v_____do__lift_3691_, lean_object* v___y_3692_){
_start:
{
if (v_____do__lift_3691_ == 0)
{
lean_object* v___x_3694_; lean_object* v___x_3695_; lean_object* v_producers_3696_; lean_object* v_waiters_3697_; lean_object* v_capacity_3698_; lean_object* v_size_3699_; lean_object* v_buffer_3700_; lean_object* v_write_3701_; lean_object* v_read_3702_; lean_object* v_receivers_3703_; lean_object* v_nextId_3704_; uint8_t v_closed_3705_; lean_object* v_pos_3706_; lean_object* v___x_3708_; uint8_t v_isShared_3709_; uint8_t v_isSharedCheck_3720_; 
lean_dec(v_id_3690_);
v___x_3694_ = lean_io_promise_new();
v___x_3695_ = lean_st_ref_take(v___y_3692_);
v_producers_3696_ = lean_ctor_get(v___x_3695_, 0);
v_waiters_3697_ = lean_ctor_get(v___x_3695_, 1);
v_capacity_3698_ = lean_ctor_get(v___x_3695_, 2);
v_size_3699_ = lean_ctor_get(v___x_3695_, 3);
v_buffer_3700_ = lean_ctor_get(v___x_3695_, 4);
v_write_3701_ = lean_ctor_get(v___x_3695_, 5);
v_read_3702_ = lean_ctor_get(v___x_3695_, 6);
v_receivers_3703_ = lean_ctor_get(v___x_3695_, 7);
v_nextId_3704_ = lean_ctor_get(v___x_3695_, 8);
v_closed_3705_ = lean_ctor_get_uint8(v___x_3695_, sizeof(void*)*10);
v_pos_3706_ = lean_ctor_get(v___x_3695_, 9);
v_isSharedCheck_3720_ = !lean_is_exclusive(v___x_3695_);
if (v_isSharedCheck_3720_ == 0)
{
v___x_3708_ = v___x_3695_;
v_isShared_3709_ = v_isSharedCheck_3720_;
goto v_resetjp_3707_;
}
else
{
lean_inc(v_pos_3706_);
lean_inc(v_nextId_3704_);
lean_inc(v_receivers_3703_);
lean_inc(v_read_3702_);
lean_inc(v_write_3701_);
lean_inc(v_buffer_3700_);
lean_inc(v_size_3699_);
lean_inc(v_capacity_3698_);
lean_inc(v_waiters_3697_);
lean_inc(v_producers_3696_);
lean_dec(v___x_3695_);
v___x_3708_ = lean_box(0);
v_isShared_3709_ = v_isSharedCheck_3720_;
goto v_resetjp_3707_;
}
v_resetjp_3707_:
{
lean_object* v___x_3710_; lean_object* v___x_3711_; lean_object* v___x_3712_; lean_object* v___x_3714_; 
v___x_3710_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3710_, 0, v_waiter_3688_);
lean_inc(v___x_3694_);
v___x_3711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3711_, 0, v___x_3694_);
lean_ctor_set(v___x_3711_, 1, v___x_3710_);
v___x_3712_ = l_Std_Queue_enqueue___redArg(v___x_3711_, v_waiters_3697_);
if (v_isShared_3709_ == 0)
{
lean_ctor_set(v___x_3708_, 1, v___x_3712_);
v___x_3714_ = v___x_3708_;
goto v_reusejp_3713_;
}
else
{
lean_object* v_reuseFailAlloc_3719_; 
v_reuseFailAlloc_3719_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_3719_, 0, v_producers_3696_);
lean_ctor_set(v_reuseFailAlloc_3719_, 1, v___x_3712_);
lean_ctor_set(v_reuseFailAlloc_3719_, 2, v_capacity_3698_);
lean_ctor_set(v_reuseFailAlloc_3719_, 3, v_size_3699_);
lean_ctor_set(v_reuseFailAlloc_3719_, 4, v_buffer_3700_);
lean_ctor_set(v_reuseFailAlloc_3719_, 5, v_write_3701_);
lean_ctor_set(v_reuseFailAlloc_3719_, 6, v_read_3702_);
lean_ctor_set(v_reuseFailAlloc_3719_, 7, v_receivers_3703_);
lean_ctor_set(v_reuseFailAlloc_3719_, 8, v_nextId_3704_);
lean_ctor_set(v_reuseFailAlloc_3719_, 9, v_pos_3706_);
lean_ctor_set_uint8(v_reuseFailAlloc_3719_, sizeof(void*)*10, v_closed_3705_);
v___x_3714_ = v_reuseFailAlloc_3719_;
goto v_reusejp_3713_;
}
v_reusejp_3713_:
{
lean_object* v___x_3715_; lean_object* v___x_3716_; lean_object* v___x_3717_; lean_object* v___x_3718_; 
v___x_3715_ = lean_st_ref_put(v___y_3692_, v___x_3714_);
v___x_3716_ = lean_io_promise_result_opt(v___x_3694_);
lean_dec(v___x_3694_);
v___x_3717_ = lean_unsigned_to_nat(0u);
v___x_3718_ = l_EIO_chainTask___redArg(v___x_3716_, v___f_3689_, v___x_3717_, v_____do__lift_3691_);
return v___x_3718_;
}
}
}
else
{
lean_object* v___x_3721_; lean_object* v_lose_3722_; lean_object* v___x_3723_; 
lean_dec_ref(v___f_3689_);
v___x_3721_ = lean_box(v_____do__lift_3691_);
v_lose_3722_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__2___boxed), 3, 1);
lean_closure_set(v_lose_3722_, 0, v___x_3721_);
v___x_3723_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2___redArg(v_id_3690_, v_waiter_3688_, v_lose_3722_, v___y_3692_);
lean_dec_ref(v_waiter_3688_);
return v___x_3723_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__3___boxed(lean_object* v_waiter_3724_, lean_object* v___f_3725_, lean_object* v_id_3726_, lean_object* v_____do__lift_3727_, lean_object* v___y_3728_, lean_object* v___y_3729_){
_start:
{
uint8_t v_____do__lift_3811__boxed_3730_; lean_object* v_res_3731_; 
v_____do__lift_3811__boxed_3730_ = lean_unbox(v_____do__lift_3727_);
v_res_3731_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__3(v_waiter_3724_, v___f_3725_, v_id_3726_, v_____do__lift_3811__boxed_3730_, v___y_3728_);
lean_dec(v___y_3728_);
return v_res_3731_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__1(lean_object* v_waiter_3734_, lean_object* v_ch_3735_, lean_object* v_res_x3f_3736_){
_start:
{
if (lean_obj_tag(v_res_x3f_3736_) == 0)
{
lean_object* v___x_3738_; lean_object* v___x_3739_; 
lean_dec_ref(v_ch_3735_);
lean_dec_ref(v_waiter_3734_);
v___x_3738_ = lean_box(0);
v___x_3739_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3739_, 0, v___x_3738_);
return v___x_3739_;
}
else
{
lean_object* v_val_3740_; uint8_t v___x_3741_; 
v_val_3740_ = lean_ctor_get(v_res_x3f_3736_, 0);
v___x_3741_ = lean_unbox(v_val_3740_);
if (v___x_3741_ == 0)
{
lean_object* v___f_3742_; lean_object* v___x_3743_; 
lean_dec_ref(v_ch_3735_);
v___f_3742_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__1___closed__0));
v___x_3743_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___redArg(v_waiter_3734_, v___f_3742_);
lean_dec_ref(v_waiter_3734_);
return v___x_3743_;
}
else
{
lean_object* v___x_3744_; 
v___x_3744_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg(v_ch_3735_, v_waiter_3734_);
return v___x_3744_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__1___boxed(lean_object* v_waiter_3745_, lean_object* v_ch_3746_, lean_object* v_res_x3f_3747_, lean_object* v___y_3748_){
_start:
{
lean_object* v_res_3749_; 
v_res_3749_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__1(v_waiter_3745_, v_ch_3746_, v_res_x3f_3747_);
lean_dec(v_res_x3f_3747_);
return v_res_3749_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg(lean_object* v_ch_3750_, lean_object* v_waiter_3751_){
_start:
{
lean_object* v_state_3753_; lean_object* v_id_3754_; lean_object* v___f_3755_; lean_object* v___f_3756_; lean_object* v___f_3757_; lean_object* v___x_3758_; 
v_state_3753_ = lean_ctor_get(v_ch_3750_, 0);
lean_inc_ref(v_state_3753_);
v_id_3754_ = lean_ctor_get(v_ch_3750_, 1);
lean_inc_n(v_id_3754_, 2);
lean_inc_ref(v_waiter_3751_);
v___f_3755_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_3755_, 0, v_waiter_3751_);
lean_closure_set(v___f_3755_, 1, v_ch_3750_);
v___f_3756_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__3___boxed), 6, 3);
lean_closure_set(v___f_3756_, 0, v_waiter_3751_);
lean_closure_set(v___f_3756_, 1, v___f_3755_);
lean_closure_set(v___f_3756_, 2, v_id_3754_);
v___f_3757_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__4___boxed), 4, 2);
lean_closure_set(v___f_3757_, 0, v_id_3754_);
lean_closure_set(v___f_3757_, 1, v___f_3756_);
v___x_3758_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1___redArg(v_state_3753_, v___f_3757_);
return v___x_3758_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___boxed(lean_object* v_ch_3759_, lean_object* v_waiter_3760_, lean_object* v_a_3761_){
_start:
{
lean_object* v_res_3762_; 
v_res_3762_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg(v_ch_3759_, v_waiter_3760_);
return v_res_3762_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux(lean_object* v_00_u03b1_3763_, lean_object* v_ch_3764_, lean_object* v_waiter_3765_){
_start:
{
lean_object* v___x_3767_; 
v___x_3767_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg(v_ch_3764_, v_waiter_3765_);
return v___x_3767_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___boxed(lean_object* v_00_u03b1_3768_, lean_object* v_ch_3769_, lean_object* v_waiter_3770_, lean_object* v_a_3771_){
_start:
{
lean_object* v_res_3772_; 
v_res_3772_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux(v_00_u03b1_3768_, v_ch_3769_, v_waiter_3770_);
return v_res_3772_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1(lean_object* v_00_u03b1_3773_, lean_object* v_receiverId_3774_, lean_object* v_a_3775_){
_start:
{
lean_object* v___x_3777_; 
v___x_3777_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1___redArg(v_receiverId_3774_, v_a_3775_);
return v___x_3777_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1___boxed(lean_object* v_00_u03b1_3778_, lean_object* v_receiverId_3779_, lean_object* v_a_3780_, lean_object* v___y_3781_){
_start:
{
lean_object* v_res_3782_; 
v_res_3782_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1(v_00_u03b1_3778_, v_receiverId_3779_, v_a_3780_);
lean_dec(v_a_3780_);
return v_res_3782_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg___lam__0(lean_object* v_place_3783_, lean_object* v_x_3784_){
_start:
{
if (lean_obj_tag(v_x_3784_) == 0)
{
lean_object* v_a_3786_; lean_object* v___x_3788_; uint8_t v_isShared_3789_; uint8_t v_isSharedCheck_3794_; 
v_a_3786_ = lean_ctor_get(v_x_3784_, 0);
v_isSharedCheck_3794_ = !lean_is_exclusive(v_x_3784_);
if (v_isSharedCheck_3794_ == 0)
{
v___x_3788_ = v_x_3784_;
v_isShared_3789_ = v_isSharedCheck_3794_;
goto v_resetjp_3787_;
}
else
{
lean_inc(v_a_3786_);
lean_dec(v_x_3784_);
v___x_3788_ = lean_box(0);
v_isShared_3789_ = v_isSharedCheck_3794_;
goto v_resetjp_3787_;
}
v_resetjp_3787_:
{
lean_object* v___x_3791_; 
if (v_isShared_3789_ == 0)
{
v___x_3791_ = v___x_3788_;
goto v_reusejp_3790_;
}
else
{
lean_object* v_reuseFailAlloc_3793_; 
v_reuseFailAlloc_3793_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3793_, 0, v_a_3786_);
v___x_3791_ = v_reuseFailAlloc_3793_;
goto v_reusejp_3790_;
}
v_reusejp_3790_:
{
lean_object* v___x_3792_; 
v___x_3792_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3792_, 0, v___x_3791_);
return v___x_3792_;
}
}
}
else
{
lean_object* v_a_3795_; lean_object* v___x_3797_; uint8_t v_isShared_3798_; uint8_t v_isSharedCheck_3807_; 
v_a_3795_ = lean_ctor_get(v_x_3784_, 0);
v_isSharedCheck_3807_ = !lean_is_exclusive(v_x_3784_);
if (v_isSharedCheck_3807_ == 0)
{
v___x_3797_ = v_x_3784_;
v_isShared_3798_ = v_isSharedCheck_3807_;
goto v_resetjp_3796_;
}
else
{
lean_inc(v_a_3795_);
lean_dec(v_x_3784_);
v___x_3797_ = lean_box(0);
v_isShared_3798_ = v_isSharedCheck_3807_;
goto v_resetjp_3796_;
}
v_resetjp_3796_:
{
lean_object* v_capacity_3799_; lean_object* v_buffer_3800_; lean_object* v___x_3801_; lean_object* v___x_3802_; lean_object* v___x_3804_; 
v_capacity_3799_ = lean_ctor_get(v_a_3795_, 2);
lean_inc(v_capacity_3799_);
v_buffer_3800_ = lean_ctor_get(v_a_3795_, 4);
lean_inc_ref(v_buffer_3800_);
lean_dec(v_a_3795_);
v___x_3801_ = lean_nat_mod(v_place_3783_, v_capacity_3799_);
lean_dec(v_capacity_3799_);
v___x_3802_ = lean_array_fget(v_buffer_3800_, v___x_3801_);
lean_dec(v___x_3801_);
lean_dec_ref(v_buffer_3800_);
if (v_isShared_3798_ == 0)
{
lean_ctor_set(v___x_3797_, 0, v___x_3802_);
v___x_3804_ = v___x_3797_;
goto v_reusejp_3803_;
}
else
{
lean_object* v_reuseFailAlloc_3806_; 
v_reuseFailAlloc_3806_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3806_, 0, v___x_3802_);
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
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg___lam__0___boxed(lean_object* v_place_3808_, lean_object* v_x_3809_, lean_object* v___y_3810_){
_start:
{
lean_object* v_res_3811_; 
v_res_3811_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg___lam__0(v_place_3808_, v_x_3809_);
lean_dec(v_place_3808_);
return v_res_3811_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg(lean_object* v_place_3812_, lean_object* v_a_3813_){
_start:
{
lean_object* v___f_3815_; lean_object* v___x_3816_; uint8_t v___x_3817_; lean_object* v___x_3818_; lean_object* v___x_3819_; lean_object* v___x_3820_; lean_object* v___x_3821_; 
v___f_3815_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3815_, 0, v_place_3812_);
v___x_3816_ = lean_unsigned_to_nat(0u);
v___x_3817_ = 0;
v___x_3818_ = lean_st_ref_get(v_a_3813_);
v___x_3819_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3819_, 0, v___x_3818_);
v___x_3820_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3820_, 0, v___x_3819_);
v___x_3821_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3816_, v___x_3817_, v___x_3820_, v___f_3815_);
return v___x_3821_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg___boxed(lean_object* v_place_3822_, lean_object* v_a_3823_, lean_object* v___y_3824_){
_start:
{
lean_object* v_res_3825_; 
v_res_3825_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg(v_place_3822_, v_a_3823_);
lean_dec(v_a_3823_);
return v_res_3825_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1(lean_object* v_00_u03b1_3826_, lean_object* v_place_3827_, lean_object* v_a_3828_){
_start:
{
lean_object* v___x_3830_; 
v___x_3830_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg(v_place_3827_, v_a_3828_);
return v___x_3830_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___boxed(lean_object* v_00_u03b1_3831_, lean_object* v_place_3832_, lean_object* v_a_3833_, lean_object* v___y_3834_){
_start:
{
lean_object* v_res_3835_; 
v_res_3835_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1(v_00_u03b1_3831_, v_place_3832_, v_a_3833_);
lean_dec(v_a_3833_);
return v_res_3835_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__0(lean_object* v___y_3836_){
_start:
{
if (lean_obj_tag(v___y_3836_) == 0)
{
lean_object* v_a_3837_; lean_object* v___x_3839_; uint8_t v_isShared_3840_; uint8_t v_isSharedCheck_3844_; 
v_a_3837_ = lean_ctor_get(v___y_3836_, 0);
v_isSharedCheck_3844_ = !lean_is_exclusive(v___y_3836_);
if (v_isSharedCheck_3844_ == 0)
{
v___x_3839_ = v___y_3836_;
v_isShared_3840_ = v_isSharedCheck_3844_;
goto v_resetjp_3838_;
}
else
{
lean_inc(v_a_3837_);
lean_dec(v___y_3836_);
v___x_3839_ = lean_box(0);
v_isShared_3840_ = v_isSharedCheck_3844_;
goto v_resetjp_3838_;
}
v_resetjp_3838_:
{
lean_object* v___x_3842_; 
if (v_isShared_3840_ == 0)
{
v___x_3842_ = v___x_3839_;
goto v_reusejp_3841_;
}
else
{
lean_object* v_reuseFailAlloc_3843_; 
v_reuseFailAlloc_3843_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3843_, 0, v_a_3837_);
v___x_3842_ = v_reuseFailAlloc_3843_;
goto v_reusejp_3841_;
}
v_reusejp_3841_:
{
return v___x_3842_;
}
}
}
else
{
lean_object* v_a_3845_; lean_object* v___x_3847_; uint8_t v_isShared_3848_; uint8_t v_isSharedCheck_3853_; 
v_a_3845_ = lean_ctor_get(v___y_3836_, 0);
v_isSharedCheck_3853_ = !lean_is_exclusive(v___y_3836_);
if (v_isSharedCheck_3853_ == 0)
{
v___x_3847_ = v___y_3836_;
v_isShared_3848_ = v_isSharedCheck_3853_;
goto v_resetjp_3846_;
}
else
{
lean_inc(v_a_3845_);
lean_dec(v___y_3836_);
v___x_3847_ = lean_box(0);
v_isShared_3848_ = v_isSharedCheck_3853_;
goto v_resetjp_3846_;
}
v_resetjp_3846_:
{
lean_object* v_fst_3849_; lean_object* v___x_3851_; 
v_fst_3849_ = lean_ctor_get(v_a_3845_, 0);
lean_inc(v_fst_3849_);
lean_dec(v_a_3845_);
if (v_isShared_3848_ == 0)
{
lean_ctor_set(v___x_3847_, 0, v_fst_3849_);
v___x_3851_ = v___x_3847_;
goto v_reusejp_3850_;
}
else
{
lean_object* v_reuseFailAlloc_3852_; 
v_reuseFailAlloc_3852_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3852_, 0, v_fst_3849_);
v___x_3851_ = v_reuseFailAlloc_3852_;
goto v_reusejp_3850_;
}
v_reusejp_3850_:
{
return v___x_3851_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__1(lean_object* v_mutex_3854_, lean_object* v_x_3855_){
_start:
{
lean_object* v___x_3857_; lean_object* v___x_3858_; lean_object* v___x_3859_; 
v___x_3857_ = lean_io_basemutex_unlock(v_mutex_3854_);
v___x_3858_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3858_, 0, v___x_3857_);
v___x_3859_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3859_, 0, v___x_3858_);
return v___x_3859_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__1___boxed(lean_object* v_mutex_3860_, lean_object* v_x_3861_, lean_object* v___y_3862_){
_start:
{
lean_object* v_res_3863_; 
v_res_3863_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__1(v_mutex_3860_, v_x_3861_);
lean_dec(v_x_3861_);
lean_dec(v_mutex_3860_);
return v_res_3863_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__2(lean_object* v_k_3864_, lean_object* v_ref_3865_, lean_object* v_x_3866_){
_start:
{
if (lean_obj_tag(v_x_3866_) == 0)
{
lean_object* v_a_3868_; lean_object* v___x_3870_; uint8_t v_isShared_3871_; uint8_t v_isSharedCheck_3876_; 
lean_dec(v_ref_3865_);
lean_dec_ref(v_k_3864_);
v_a_3868_ = lean_ctor_get(v_x_3866_, 0);
v_isSharedCheck_3876_ = !lean_is_exclusive(v_x_3866_);
if (v_isSharedCheck_3876_ == 0)
{
v___x_3870_ = v_x_3866_;
v_isShared_3871_ = v_isSharedCheck_3876_;
goto v_resetjp_3869_;
}
else
{
lean_inc(v_a_3868_);
lean_dec(v_x_3866_);
v___x_3870_ = lean_box(0);
v_isShared_3871_ = v_isSharedCheck_3876_;
goto v_resetjp_3869_;
}
v_resetjp_3869_:
{
lean_object* v___x_3873_; 
if (v_isShared_3871_ == 0)
{
v___x_3873_ = v___x_3870_;
goto v_reusejp_3872_;
}
else
{
lean_object* v_reuseFailAlloc_3875_; 
v_reuseFailAlloc_3875_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3875_, 0, v_a_3868_);
v___x_3873_ = v_reuseFailAlloc_3875_;
goto v_reusejp_3872_;
}
v_reusejp_3872_:
{
lean_object* v___x_3874_; 
v___x_3874_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3874_, 0, v___x_3873_);
return v___x_3874_;
}
}
}
else
{
lean_object* v___x_3877_; 
lean_dec_ref_known(v_x_3866_, 1);
v___x_3877_ = lean_apply_2(v_k_3864_, v_ref_3865_, lean_box(0));
return v___x_3877_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__2___boxed(lean_object* v_k_3878_, lean_object* v_ref_3879_, lean_object* v_x_3880_, lean_object* v___y_3881_){
_start:
{
lean_object* v_res_3882_; 
v_res_3882_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__2(v_k_3878_, v_ref_3879_, v_x_3880_);
return v_res_3882_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__3(lean_object* v_mutex_3883_, lean_object* v___f_3884_){
_start:
{
lean_object* v___x_3886_; uint8_t v___x_3887_; lean_object* v___x_3888_; lean_object* v___x_3889_; lean_object* v___x_3890_; lean_object* v___x_3891_; 
v___x_3886_ = lean_unsigned_to_nat(0u);
v___x_3887_ = 0;
v___x_3888_ = lean_io_basemutex_lock(v_mutex_3883_);
v___x_3889_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3889_, 0, v___x_3888_);
v___x_3890_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3890_, 0, v___x_3889_);
v___x_3891_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3886_, v___x_3887_, v___x_3890_, v___f_3884_);
return v___x_3891_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__3___boxed(lean_object* v_mutex_3892_, lean_object* v___f_3893_, lean_object* v___y_3894_){
_start:
{
lean_object* v_res_3895_; 
v_res_3895_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__3(v_mutex_3892_, v___f_3893_);
lean_dec(v_mutex_3892_);
return v_res_3895_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg(lean_object* v_mutex_3897_, lean_object* v_k_3898_){
_start:
{
lean_object* v_ref_3900_; lean_object* v_mutex_3901_; lean_object* v___f_3902_; lean_object* v___f_3903_; lean_object* v___f_3904_; lean_object* v___f_3905_; lean_object* v___x_3906_; uint8_t v___x_3907_; lean_object* v___x_3908_; lean_object* v___y_3910_; 
v_ref_3900_ = lean_ctor_get(v_mutex_3897_, 0);
lean_inc(v_ref_3900_);
v_mutex_3901_ = lean_ctor_get(v_mutex_3897_, 1);
lean_inc_n(v_mutex_3901_, 2);
lean_dec_ref(v_mutex_3897_);
v___f_3902_ = ((lean_object*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___closed__0));
v___f_3903_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_3903_, 0, v_mutex_3901_);
v___f_3904_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_3904_, 0, v_k_3898_);
lean_closure_set(v___f_3904_, 1, v_ref_3900_);
v___f_3905_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__3___boxed), 3, 2);
lean_closure_set(v___f_3905_, 0, v_mutex_3901_);
lean_closure_set(v___f_3905_, 1, v___f_3904_);
v___x_3906_ = lean_unsigned_to_nat(0u);
v___x_3907_ = 0;
v___x_3908_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___f_3905_, v___f_3903_, v___x_3906_, v___x_3907_);
if (lean_obj_tag(v___x_3908_) == 0)
{
lean_object* v_a_3912_; 
v_a_3912_ = lean_ctor_get(v___x_3908_, 0);
lean_inc(v_a_3912_);
lean_dec_ref_known(v___x_3908_, 1);
if (lean_obj_tag(v_a_3912_) == 0)
{
lean_object* v_a_3913_; lean_object* v___x_3915_; uint8_t v_isShared_3916_; uint8_t v_isSharedCheck_3920_; 
v_a_3913_ = lean_ctor_get(v_a_3912_, 0);
v_isSharedCheck_3920_ = !lean_is_exclusive(v_a_3912_);
if (v_isSharedCheck_3920_ == 0)
{
v___x_3915_ = v_a_3912_;
v_isShared_3916_ = v_isSharedCheck_3920_;
goto v_resetjp_3914_;
}
else
{
lean_inc(v_a_3913_);
lean_dec(v_a_3912_);
v___x_3915_ = lean_box(0);
v_isShared_3916_ = v_isSharedCheck_3920_;
goto v_resetjp_3914_;
}
v_resetjp_3914_:
{
lean_object* v___x_3918_; 
if (v_isShared_3916_ == 0)
{
v___x_3918_ = v___x_3915_;
goto v_reusejp_3917_;
}
else
{
lean_object* v_reuseFailAlloc_3919_; 
v_reuseFailAlloc_3919_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3919_, 0, v_a_3913_);
v___x_3918_ = v_reuseFailAlloc_3919_;
goto v_reusejp_3917_;
}
v_reusejp_3917_:
{
v___y_3910_ = v___x_3918_;
goto v___jp_3909_;
}
}
}
else
{
lean_object* v_a_3921_; lean_object* v___x_3923_; uint8_t v_isShared_3924_; uint8_t v_isSharedCheck_3929_; 
v_a_3921_ = lean_ctor_get(v_a_3912_, 0);
v_isSharedCheck_3929_ = !lean_is_exclusive(v_a_3912_);
if (v_isSharedCheck_3929_ == 0)
{
v___x_3923_ = v_a_3912_;
v_isShared_3924_ = v_isSharedCheck_3929_;
goto v_resetjp_3922_;
}
else
{
lean_inc(v_a_3921_);
lean_dec(v_a_3912_);
v___x_3923_ = lean_box(0);
v_isShared_3924_ = v_isSharedCheck_3929_;
goto v_resetjp_3922_;
}
v_resetjp_3922_:
{
lean_object* v_fst_3925_; lean_object* v___x_3927_; 
v_fst_3925_ = lean_ctor_get(v_a_3921_, 0);
lean_inc(v_fst_3925_);
lean_dec(v_a_3921_);
if (v_isShared_3924_ == 0)
{
lean_ctor_set(v___x_3923_, 0, v_fst_3925_);
v___x_3927_ = v___x_3923_;
goto v_reusejp_3926_;
}
else
{
lean_object* v_reuseFailAlloc_3928_; 
v_reuseFailAlloc_3928_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3928_, 0, v_fst_3925_);
v___x_3927_ = v_reuseFailAlloc_3928_;
goto v_reusejp_3926_;
}
v_reusejp_3926_:
{
v___y_3910_ = v___x_3927_;
goto v___jp_3909_;
}
}
}
}
else
{
lean_object* v_a_3930_; lean_object* v___x_3932_; uint8_t v_isShared_3933_; uint8_t v_isSharedCheck_3938_; 
v_a_3930_ = lean_ctor_get(v___x_3908_, 0);
v_isSharedCheck_3938_ = !lean_is_exclusive(v___x_3908_);
if (v_isSharedCheck_3938_ == 0)
{
v___x_3932_ = v___x_3908_;
v_isShared_3933_ = v_isSharedCheck_3938_;
goto v_resetjp_3931_;
}
else
{
lean_inc(v_a_3930_);
lean_dec(v___x_3908_);
v___x_3932_ = lean_box(0);
v_isShared_3933_ = v_isSharedCheck_3938_;
goto v_resetjp_3931_;
}
v_resetjp_3931_:
{
lean_object* v___x_3934_; lean_object* v___x_3936_; 
v___x_3934_ = lean_task_map(v___f_3902_, v_a_3930_, v___x_3906_, v___x_3907_);
if (v_isShared_3933_ == 0)
{
lean_ctor_set(v___x_3932_, 0, v___x_3934_);
v___x_3936_ = v___x_3932_;
goto v_reusejp_3935_;
}
else
{
lean_object* v_reuseFailAlloc_3937_; 
v_reuseFailAlloc_3937_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3937_, 0, v___x_3934_);
v___x_3936_ = v_reuseFailAlloc_3937_;
goto v_reusejp_3935_;
}
v_reusejp_3935_:
{
return v___x_3936_;
}
}
}
v___jp_3909_:
{
lean_object* v___x_3911_; 
v___x_3911_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3911_, 0, v___y_3910_);
return v___x_3911_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___boxed(lean_object* v_mutex_3939_, lean_object* v_k_3940_, lean_object* v___y_3941_){
_start:
{
lean_object* v_res_3942_; 
v_res_3942_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg(v_mutex_3939_, v_k_3940_);
return v_res_3942_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2(lean_object* v_00_u03b1_3943_, lean_object* v_00_u03b2_3944_, lean_object* v_mutex_3945_, lean_object* v_k_3946_){
_start:
{
lean_object* v___x_3948_; 
v___x_3948_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg(v_mutex_3945_, v_k_3946_);
return v___x_3948_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___boxed(lean_object* v_00_u03b1_3949_, lean_object* v_00_u03b2_3950_, lean_object* v_mutex_3951_, lean_object* v_k_3952_, lean_object* v___y_3953_){
_start:
{
lean_object* v_res_3954_; 
v_res_3954_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2(v_00_u03b1_3949_, v_00_u03b2_3950_, v_mutex_3951_, v_k_3952_);
return v_res_3954_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0(lean_object* v_producers_3959_, lean_object* v_capacity_3960_, lean_object* v_size_3961_, lean_object* v_buffer_3962_, lean_object* v_write_3963_, lean_object* v_read_3964_, lean_object* v_receivers_3965_, lean_object* v_nextId_3966_, uint8_t v_closed_3967_, lean_object* v_pos_3968_, lean_object* v___y_3969_, lean_object* v_x_3970_){
_start:
{
if (lean_obj_tag(v_x_3970_) == 0)
{
lean_object* v_a_3972_; lean_object* v___x_3974_; uint8_t v_isShared_3975_; uint8_t v_isSharedCheck_3980_; 
lean_dec(v_pos_3968_);
lean_dec(v_nextId_3966_);
lean_dec(v_receivers_3965_);
lean_dec(v_read_3964_);
lean_dec(v_write_3963_);
lean_dec_ref(v_buffer_3962_);
lean_dec(v_size_3961_);
lean_dec(v_capacity_3960_);
lean_dec_ref(v_producers_3959_);
v_a_3972_ = lean_ctor_get(v_x_3970_, 0);
v_isSharedCheck_3980_ = !lean_is_exclusive(v_x_3970_);
if (v_isSharedCheck_3980_ == 0)
{
v___x_3974_ = v_x_3970_;
v_isShared_3975_ = v_isSharedCheck_3980_;
goto v_resetjp_3973_;
}
else
{
lean_inc(v_a_3972_);
lean_dec(v_x_3970_);
v___x_3974_ = lean_box(0);
v_isShared_3975_ = v_isSharedCheck_3980_;
goto v_resetjp_3973_;
}
v_resetjp_3973_:
{
lean_object* v___x_3977_; 
if (v_isShared_3975_ == 0)
{
v___x_3977_ = v___x_3974_;
goto v_reusejp_3976_;
}
else
{
lean_object* v_reuseFailAlloc_3979_; 
v_reuseFailAlloc_3979_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3979_, 0, v_a_3972_);
v___x_3977_ = v_reuseFailAlloc_3979_;
goto v_reusejp_3976_;
}
v_reusejp_3976_:
{
lean_object* v___x_3978_; 
v___x_3978_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3978_, 0, v___x_3977_);
return v___x_3978_;
}
}
}
else
{
lean_object* v_a_3981_; lean_object* v___x_3982_; lean_object* v___x_3983_; lean_object* v___x_3984_; 
v_a_3981_ = lean_ctor_get(v_x_3970_, 0);
lean_inc(v_a_3981_);
lean_dec_ref_known(v_x_3970_, 1);
v___x_3982_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v___x_3982_, 0, v_producers_3959_);
lean_ctor_set(v___x_3982_, 1, v_a_3981_);
lean_ctor_set(v___x_3982_, 2, v_capacity_3960_);
lean_ctor_set(v___x_3982_, 3, v_size_3961_);
lean_ctor_set(v___x_3982_, 4, v_buffer_3962_);
lean_ctor_set(v___x_3982_, 5, v_write_3963_);
lean_ctor_set(v___x_3982_, 6, v_read_3964_);
lean_ctor_set(v___x_3982_, 7, v_receivers_3965_);
lean_ctor_set(v___x_3982_, 8, v_nextId_3966_);
lean_ctor_set(v___x_3982_, 9, v_pos_3968_);
lean_ctor_set_uint8(v___x_3982_, sizeof(void*)*10, v_closed_3967_);
v___x_3983_ = lean_st_ref_swap(v___y_3969_, v___x_3982_);
lean_dec(v___x_3983_);
v___x_3984_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___closed__1));
return v___x_3984_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___boxed(lean_object* v_producers_3985_, lean_object* v_capacity_3986_, lean_object* v_size_3987_, lean_object* v_buffer_3988_, lean_object* v_write_3989_, lean_object* v_read_3990_, lean_object* v_receivers_3991_, lean_object* v_nextId_3992_, lean_object* v_closed_3993_, lean_object* v_pos_3994_, lean_object* v___y_3995_, lean_object* v_x_3996_, lean_object* v___y_3997_){
_start:
{
uint8_t v_closed_boxed_3998_; lean_object* v_res_3999_; 
v_closed_boxed_3998_ = lean_unbox(v_closed_3993_);
v_res_3999_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0(v_producers_3985_, v_capacity_3986_, v_size_3987_, v_buffer_3988_, v_write_3989_, v_read_3990_, v_receivers_3991_, v_nextId_3992_, v_closed_boxed_3998_, v_pos_3994_, v___y_3995_, v_x_3996_);
lean_dec(v___y_3995_);
return v_res_3999_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__0(lean_object* v_x_4000_){
_start:
{
if (lean_obj_tag(v_x_4000_) == 0)
{
lean_object* v___x_4002_; 
v___x_4002_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4002_, 0, v_x_4000_);
return v___x_4002_;
}
else
{
lean_object* v_a_4003_; lean_object* v___x_4005_; uint8_t v_isShared_4006_; uint8_t v_isSharedCheck_4012_; 
v_a_4003_ = lean_ctor_get(v_x_4000_, 0);
v_isSharedCheck_4012_ = !lean_is_exclusive(v_x_4000_);
if (v_isSharedCheck_4012_ == 0)
{
v___x_4005_ = v_x_4000_;
v_isShared_4006_ = v_isSharedCheck_4012_;
goto v_resetjp_4004_;
}
else
{
lean_inc(v_a_4003_);
lean_dec(v_x_4000_);
v___x_4005_ = lean_box(0);
v_isShared_4006_ = v_isSharedCheck_4012_;
goto v_resetjp_4004_;
}
v_resetjp_4004_:
{
lean_object* v___x_4007_; lean_object* v___x_4009_; 
v___x_4007_ = l_List_reverse___redArg(v_a_4003_);
if (v_isShared_4006_ == 0)
{
lean_ctor_set(v___x_4005_, 0, v___x_4007_);
v___x_4009_ = v___x_4005_;
goto v_reusejp_4008_;
}
else
{
lean_object* v_reuseFailAlloc_4011_; 
v_reuseFailAlloc_4011_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4011_, 0, v___x_4007_);
v___x_4009_ = v_reuseFailAlloc_4011_;
goto v_reusejp_4008_;
}
v_reusejp_4008_:
{
lean_object* v___x_4010_; 
v___x_4010_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4010_, 0, v___x_4009_);
return v___x_4010_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__0___boxed(lean_object* v_x_4013_, lean_object* v___y_4014_){
_start:
{
lean_object* v_res_4015_; 
v_res_4015_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__0(v_x_4013_);
return v_res_4015_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__2(lean_object* v_a_4016_, lean_object* v___x_4017_, lean_object* v_x_4018_){
_start:
{
if (lean_obj_tag(v_x_4018_) == 0)
{
lean_object* v_a_4020_; lean_object* v___x_4022_; uint8_t v_isShared_4023_; uint8_t v_isSharedCheck_4028_; 
lean_dec(v___x_4017_);
lean_dec(v_a_4016_);
v_a_4020_ = lean_ctor_get(v_x_4018_, 0);
v_isSharedCheck_4028_ = !lean_is_exclusive(v_x_4018_);
if (v_isSharedCheck_4028_ == 0)
{
v___x_4022_ = v_x_4018_;
v_isShared_4023_ = v_isSharedCheck_4028_;
goto v_resetjp_4021_;
}
else
{
lean_inc(v_a_4020_);
lean_dec(v_x_4018_);
v___x_4022_ = lean_box(0);
v_isShared_4023_ = v_isSharedCheck_4028_;
goto v_resetjp_4021_;
}
v_resetjp_4021_:
{
lean_object* v___x_4025_; 
if (v_isShared_4023_ == 0)
{
v___x_4025_ = v___x_4022_;
goto v_reusejp_4024_;
}
else
{
lean_object* v_reuseFailAlloc_4027_; 
v_reuseFailAlloc_4027_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4027_, 0, v_a_4020_);
v___x_4025_ = v_reuseFailAlloc_4027_;
goto v_reusejp_4024_;
}
v_reusejp_4024_:
{
lean_object* v___x_4026_; 
v___x_4026_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4026_, 0, v___x_4025_);
return v___x_4026_;
}
}
}
else
{
lean_object* v_a_4029_; lean_object* v___x_4031_; uint8_t v_isShared_4032_; uint8_t v_isSharedCheck_4045_; 
v_a_4029_ = lean_ctor_get(v_x_4018_, 0);
v_isSharedCheck_4045_ = !lean_is_exclusive(v_x_4018_);
if (v_isSharedCheck_4045_ == 0)
{
v___x_4031_ = v_x_4018_;
v_isShared_4032_ = v_isSharedCheck_4045_;
goto v_resetjp_4030_;
}
else
{
lean_inc(v_a_4029_);
lean_dec(v_x_4018_);
v___x_4031_ = lean_box(0);
v_isShared_4032_ = v_isSharedCheck_4045_;
goto v_resetjp_4030_;
}
v_resetjp_4030_:
{
uint8_t v___x_4033_; 
v___x_4033_ = l_List_isEmpty___redArg(v_a_4016_);
if (v___x_4033_ == 0)
{
lean_object* v___x_4034_; lean_object* v___x_4036_; 
lean_dec(v___x_4017_);
v___x_4034_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4034_, 0, v_a_4029_);
lean_ctor_set(v___x_4034_, 1, v_a_4016_);
if (v_isShared_4032_ == 0)
{
lean_ctor_set(v___x_4031_, 0, v___x_4034_);
v___x_4036_ = v___x_4031_;
goto v_reusejp_4035_;
}
else
{
lean_object* v_reuseFailAlloc_4038_; 
v_reuseFailAlloc_4038_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4038_, 0, v___x_4034_);
v___x_4036_ = v_reuseFailAlloc_4038_;
goto v_reusejp_4035_;
}
v_reusejp_4035_:
{
lean_object* v___x_4037_; 
v___x_4037_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4037_, 0, v___x_4036_);
return v___x_4037_;
}
}
else
{
lean_object* v___x_4039_; lean_object* v___x_4040_; lean_object* v___x_4042_; 
lean_dec(v_a_4016_);
v___x_4039_ = l_List_reverse___redArg(v_a_4029_);
v___x_4040_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4040_, 0, v___x_4017_);
lean_ctor_set(v___x_4040_, 1, v___x_4039_);
if (v_isShared_4032_ == 0)
{
lean_ctor_set(v___x_4031_, 0, v___x_4040_);
v___x_4042_ = v___x_4031_;
goto v_reusejp_4041_;
}
else
{
lean_object* v_reuseFailAlloc_4044_; 
v_reuseFailAlloc_4044_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4044_, 0, v___x_4040_);
v___x_4042_ = v_reuseFailAlloc_4044_;
goto v_reusejp_4041_;
}
v_reusejp_4041_:
{
lean_object* v___x_4043_; 
v___x_4043_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4043_, 0, v___x_4042_);
return v___x_4043_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__2___boxed(lean_object* v_a_4046_, lean_object* v___x_4047_, lean_object* v_x_4048_, lean_object* v___y_4049_){
_start:
{
lean_object* v_res_4050_; 
v_res_4050_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__2(v_a_4046_, v___x_4047_, v_x_4048_);
return v_res_4050_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___lam__1(lean_object* v_x_4051_){
_start:
{
uint8_t v___y_4054_; 
if (lean_obj_tag(v_x_4051_) == 0)
{
lean_object* v___x_4058_; 
v___x_4058_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4058_, 0, v_x_4051_);
return v___x_4058_;
}
else
{
lean_object* v_a_4059_; uint8_t v___x_4060_; 
v_a_4059_ = lean_ctor_get(v_x_4051_, 0);
lean_inc(v_a_4059_);
lean_dec_ref_known(v_x_4051_, 1);
v___x_4060_ = lean_unbox(v_a_4059_);
lean_dec(v_a_4059_);
if (v___x_4060_ == 0)
{
uint8_t v___x_4061_; 
v___x_4061_ = 1;
v___y_4054_ = v___x_4061_;
goto v___jp_4053_;
}
else
{
uint8_t v___x_4062_; 
v___x_4062_ = 0;
v___y_4054_ = v___x_4062_;
goto v___jp_4053_;
}
}
v___jp_4053_:
{
lean_object* v___x_4055_; lean_object* v___x_4056_; lean_object* v___x_4057_; 
v___x_4055_ = lean_box(v___y_4054_);
v___x_4056_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4056_, 0, v___x_4055_);
v___x_4057_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4057_, 0, v___x_4056_);
return v___x_4057_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___lam__1___boxed(lean_object* v_x_4063_, lean_object* v___y_4064_){
_start:
{
lean_object* v_res_4065_; 
v_res_4065_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___lam__1(v_x_4063_);
return v_res_4065_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___lam__0___boxed(lean_object* v_tail_4066_, lean_object* v_x_4067_, lean_object* v_head_4068_, lean_object* v_x_4069_, lean_object* v___y_4070_){
_start:
{
lean_object* v_res_4071_; 
v_res_4071_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___lam__0(v_tail_4066_, v_x_4067_, v_head_4068_, v_x_4069_);
return v_res_4071_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg(lean_object* v_x_4078_, lean_object* v_x_4079_){
_start:
{
if (lean_obj_tag(v_x_4078_) == 0)
{
lean_object* v___x_4081_; lean_object* v___x_4082_; 
v___x_4081_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4081_, 0, v_x_4079_);
v___x_4082_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4082_, 0, v___x_4081_);
return v___x_4082_;
}
else
{
lean_object* v_head_4083_; lean_object* v_tail_4084_; lean_object* v_waiter_4085_; lean_object* v___f_4086_; lean_object* v___x_4087_; uint8_t v___x_4088_; 
v_head_4083_ = lean_ctor_get(v_x_4078_, 0);
lean_inc(v_head_4083_);
v_tail_4084_ = lean_ctor_get(v_x_4078_, 1);
lean_inc(v_tail_4084_);
lean_dec_ref_known(v_x_4078_, 2);
v_waiter_4085_ = lean_ctor_get(v_head_4083_, 1);
lean_inc(v_waiter_4085_);
v___f_4086_ = lean_alloc_closure((void*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_4086_, 0, v_tail_4084_);
lean_closure_set(v___f_4086_, 1, v_x_4079_);
lean_closure_set(v___f_4086_, 2, v_head_4083_);
v___x_4087_ = lean_unsigned_to_nat(0u);
v___x_4088_ = 0;
if (lean_obj_tag(v_waiter_4085_) == 0)
{
lean_object* v___x_4089_; lean_object* v___x_4090_; 
v___x_4089_ = ((lean_object*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___closed__1));
v___x_4090_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4087_, v___x_4088_, v___x_4089_, v___f_4086_);
return v___x_4090_;
}
else
{
lean_object* v_val_4091_; lean_object* v___x_4093_; uint8_t v_isShared_4094_; uint8_t v_isSharedCheck_4104_; 
v_val_4091_ = lean_ctor_get(v_waiter_4085_, 0);
v_isSharedCheck_4104_ = !lean_is_exclusive(v_waiter_4085_);
if (v_isSharedCheck_4104_ == 0)
{
v___x_4093_ = v_waiter_4085_;
v_isShared_4094_ = v_isSharedCheck_4104_;
goto v_resetjp_4092_;
}
else
{
lean_inc(v_val_4091_);
lean_dec(v_waiter_4085_);
v___x_4093_ = lean_box(0);
v_isShared_4094_ = v_isSharedCheck_4104_;
goto v_resetjp_4092_;
}
v_resetjp_4092_:
{
lean_object* v_finished_4095_; lean_object* v___f_4096_; lean_object* v___x_4097_; lean_object* v___x_4099_; 
v_finished_4095_ = lean_ctor_get(v_val_4091_, 0);
lean_inc(v_finished_4095_);
lean_dec(v_val_4091_);
v___f_4096_ = ((lean_object*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___closed__2));
v___x_4097_ = lean_st_ref_get(v_finished_4095_);
lean_dec(v_finished_4095_);
if (v_isShared_4094_ == 0)
{
lean_ctor_set(v___x_4093_, 0, v___x_4097_);
v___x_4099_ = v___x_4093_;
goto v_reusejp_4098_;
}
else
{
lean_object* v_reuseFailAlloc_4103_; 
v_reuseFailAlloc_4103_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4103_, 0, v___x_4097_);
v___x_4099_ = v_reuseFailAlloc_4103_;
goto v_reusejp_4098_;
}
v_reusejp_4098_:
{
lean_object* v___x_4100_; lean_object* v___x_4101_; lean_object* v___x_4102_; 
v___x_4100_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4100_, 0, v___x_4099_);
v___x_4101_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4087_, v___x_4088_, v___x_4100_, v___f_4096_);
v___x_4102_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4087_, v___x_4088_, v___x_4101_, v___f_4086_);
return v___x_4102_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___lam__0(lean_object* v_tail_4105_, lean_object* v_x_4106_, lean_object* v_head_4107_, lean_object* v_x_4108_){
_start:
{
if (lean_obj_tag(v_x_4108_) == 0)
{
lean_object* v_a_4110_; lean_object* v___x_4112_; uint8_t v_isShared_4113_; uint8_t v_isSharedCheck_4118_; 
lean_dec_ref(v_head_4107_);
lean_dec(v_x_4106_);
lean_dec(v_tail_4105_);
v_a_4110_ = lean_ctor_get(v_x_4108_, 0);
v_isSharedCheck_4118_ = !lean_is_exclusive(v_x_4108_);
if (v_isSharedCheck_4118_ == 0)
{
v___x_4112_ = v_x_4108_;
v_isShared_4113_ = v_isSharedCheck_4118_;
goto v_resetjp_4111_;
}
else
{
lean_inc(v_a_4110_);
lean_dec(v_x_4108_);
v___x_4112_ = lean_box(0);
v_isShared_4113_ = v_isSharedCheck_4118_;
goto v_resetjp_4111_;
}
v_resetjp_4111_:
{
lean_object* v___x_4115_; 
if (v_isShared_4113_ == 0)
{
v___x_4115_ = v___x_4112_;
goto v_reusejp_4114_;
}
else
{
lean_object* v_reuseFailAlloc_4117_; 
v_reuseFailAlloc_4117_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4117_, 0, v_a_4110_);
v___x_4115_ = v_reuseFailAlloc_4117_;
goto v_reusejp_4114_;
}
v_reusejp_4114_:
{
lean_object* v___x_4116_; 
v___x_4116_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4116_, 0, v___x_4115_);
return v___x_4116_;
}
}
}
else
{
lean_object* v_a_4119_; uint8_t v___x_4120_; 
v_a_4119_ = lean_ctor_get(v_x_4108_, 0);
lean_inc(v_a_4119_);
lean_dec_ref_known(v_x_4108_, 1);
v___x_4120_ = lean_unbox(v_a_4119_);
lean_dec(v_a_4119_);
if (v___x_4120_ == 0)
{
lean_object* v___x_4121_; 
lean_dec_ref(v_head_4107_);
v___x_4121_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg(v_tail_4105_, v_x_4106_);
return v___x_4121_;
}
else
{
lean_object* v___x_4122_; lean_object* v___x_4123_; 
v___x_4122_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4122_, 0, v_head_4107_);
lean_ctor_set(v___x_4122_, 1, v_x_4106_);
v___x_4123_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg(v_tail_4105_, v___x_4122_);
return v___x_4123_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___boxed(lean_object* v_x_4124_, lean_object* v_x_4125_, lean_object* v___y_4126_){
_start:
{
lean_object* v_res_4127_; 
v_res_4127_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg(v_x_4124_, v_x_4125_);
return v_res_4127_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__1(lean_object* v___x_4128_, lean_object* v_eList_4129_, lean_object* v___f_4130_, lean_object* v_x_4131_){
_start:
{
if (lean_obj_tag(v_x_4131_) == 0)
{
lean_object* v_a_4133_; lean_object* v___x_4135_; uint8_t v_isShared_4136_; uint8_t v_isSharedCheck_4141_; 
lean_dec_ref(v___f_4130_);
lean_dec(v_eList_4129_);
lean_dec(v___x_4128_);
v_a_4133_ = lean_ctor_get(v_x_4131_, 0);
v_isSharedCheck_4141_ = !lean_is_exclusive(v_x_4131_);
if (v_isSharedCheck_4141_ == 0)
{
v___x_4135_ = v_x_4131_;
v_isShared_4136_ = v_isSharedCheck_4141_;
goto v_resetjp_4134_;
}
else
{
lean_inc(v_a_4133_);
lean_dec(v_x_4131_);
v___x_4135_ = lean_box(0);
v_isShared_4136_ = v_isSharedCheck_4141_;
goto v_resetjp_4134_;
}
v_resetjp_4134_:
{
lean_object* v___x_4138_; 
if (v_isShared_4136_ == 0)
{
v___x_4138_ = v___x_4135_;
goto v_reusejp_4137_;
}
else
{
lean_object* v_reuseFailAlloc_4140_; 
v_reuseFailAlloc_4140_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4140_, 0, v_a_4133_);
v___x_4138_ = v_reuseFailAlloc_4140_;
goto v_reusejp_4137_;
}
v_reusejp_4137_:
{
lean_object* v___x_4139_; 
v___x_4139_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4139_, 0, v___x_4138_);
return v___x_4139_;
}
}
}
else
{
lean_object* v_a_4142_; lean_object* v___f_4143_; lean_object* v___x_4144_; uint8_t v___x_4145_; lean_object* v___x_4146_; lean_object* v___x_4147_; lean_object* v___x_4148_; 
v_a_4142_ = lean_ctor_get(v_x_4131_, 0);
lean_inc(v_a_4142_);
lean_dec_ref_known(v_x_4131_, 1);
lean_inc(v___x_4128_);
v___f_4143_ = lean_alloc_closure((void*)(l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_4143_, 0, v_a_4142_);
lean_closure_set(v___f_4143_, 1, v___x_4128_);
v___x_4144_ = lean_unsigned_to_nat(0u);
v___x_4145_ = 0;
v___x_4146_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg(v_eList_4129_, v___x_4128_);
v___x_4147_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4144_, v___x_4145_, v___x_4146_, v___f_4130_);
v___x_4148_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4144_, v___x_4145_, v___x_4147_, v___f_4143_);
return v___x_4148_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__1___boxed(lean_object* v___x_4149_, lean_object* v_eList_4150_, lean_object* v___f_4151_, lean_object* v_x_4152_, lean_object* v___y_4153_){
_start:
{
lean_object* v_res_4154_; 
v_res_4154_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__1(v___x_4149_, v_eList_4150_, v___f_4151_, v_x_4152_);
return v_res_4154_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg(lean_object* v_q_4156_, lean_object* v___y_4157_){
_start:
{
lean_object* v_eList_4159_; lean_object* v_dList_4160_; lean_object* v___f_4161_; lean_object* v___x_4162_; lean_object* v___f_4163_; lean_object* v___x_4164_; uint8_t v___x_4165_; lean_object* v___x_4166_; lean_object* v___x_4167_; lean_object* v___x_4168_; 
v_eList_4159_ = lean_ctor_get(v_q_4156_, 0);
lean_inc(v_eList_4159_);
v_dList_4160_ = lean_ctor_get(v_q_4156_, 1);
lean_inc(v_dList_4160_);
lean_dec_ref(v_q_4156_);
v___f_4161_ = ((lean_object*)(l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___closed__0));
v___x_4162_ = lean_box(0);
v___f_4163_ = lean_alloc_closure((void*)(l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__1___boxed), 5, 3);
lean_closure_set(v___f_4163_, 0, v___x_4162_);
lean_closure_set(v___f_4163_, 1, v_eList_4159_);
lean_closure_set(v___f_4163_, 2, v___f_4161_);
v___x_4164_ = lean_unsigned_to_nat(0u);
v___x_4165_ = 0;
v___x_4166_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg(v_dList_4160_, v___x_4162_);
v___x_4167_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4164_, v___x_4165_, v___x_4166_, v___f_4161_);
v___x_4168_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4164_, v___x_4165_, v___x_4167_, v___f_4163_);
return v___x_4168_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___boxed(lean_object* v_q_4169_, lean_object* v___y_4170_, lean_object* v___y_4171_){
_start:
{
lean_object* v_res_4172_; 
v_res_4172_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg(v_q_4169_, v___y_4170_);
lean_dec(v___y_4170_);
return v_res_4172_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__1(lean_object* v___y_4173_, lean_object* v_x_4174_){
_start:
{
if (lean_obj_tag(v_x_4174_) == 0)
{
lean_object* v_a_4176_; lean_object* v___x_4178_; uint8_t v_isShared_4179_; uint8_t v_isSharedCheck_4184_; 
v_a_4176_ = lean_ctor_get(v_x_4174_, 0);
v_isSharedCheck_4184_ = !lean_is_exclusive(v_x_4174_);
if (v_isSharedCheck_4184_ == 0)
{
v___x_4178_ = v_x_4174_;
v_isShared_4179_ = v_isSharedCheck_4184_;
goto v_resetjp_4177_;
}
else
{
lean_inc(v_a_4176_);
lean_dec(v_x_4174_);
v___x_4178_ = lean_box(0);
v_isShared_4179_ = v_isSharedCheck_4184_;
goto v_resetjp_4177_;
}
v_resetjp_4177_:
{
lean_object* v___x_4181_; 
if (v_isShared_4179_ == 0)
{
v___x_4181_ = v___x_4178_;
goto v_reusejp_4180_;
}
else
{
lean_object* v_reuseFailAlloc_4183_; 
v_reuseFailAlloc_4183_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4183_, 0, v_a_4176_);
v___x_4181_ = v_reuseFailAlloc_4183_;
goto v_reusejp_4180_;
}
v_reusejp_4180_:
{
lean_object* v___x_4182_; 
v___x_4182_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4182_, 0, v___x_4181_);
return v___x_4182_;
}
}
}
else
{
lean_object* v_a_4185_; lean_object* v_producers_4186_; lean_object* v_waiters_4187_; lean_object* v_capacity_4188_; lean_object* v_size_4189_; lean_object* v_buffer_4190_; lean_object* v_write_4191_; lean_object* v_read_4192_; lean_object* v_receivers_4193_; lean_object* v_nextId_4194_; uint8_t v_closed_4195_; lean_object* v_pos_4196_; lean_object* v___x_4197_; lean_object* v___f_4198_; lean_object* v___x_4199_; uint8_t v___x_4200_; lean_object* v___x_4201_; lean_object* v___x_4202_; 
v_a_4185_ = lean_ctor_get(v_x_4174_, 0);
lean_inc(v_a_4185_);
lean_dec_ref_known(v_x_4174_, 1);
v_producers_4186_ = lean_ctor_get(v_a_4185_, 0);
lean_inc_ref(v_producers_4186_);
v_waiters_4187_ = lean_ctor_get(v_a_4185_, 1);
lean_inc_ref(v_waiters_4187_);
v_capacity_4188_ = lean_ctor_get(v_a_4185_, 2);
lean_inc(v_capacity_4188_);
v_size_4189_ = lean_ctor_get(v_a_4185_, 3);
lean_inc(v_size_4189_);
v_buffer_4190_ = lean_ctor_get(v_a_4185_, 4);
lean_inc_ref(v_buffer_4190_);
v_write_4191_ = lean_ctor_get(v_a_4185_, 5);
lean_inc(v_write_4191_);
v_read_4192_ = lean_ctor_get(v_a_4185_, 6);
lean_inc(v_read_4192_);
v_receivers_4193_ = lean_ctor_get(v_a_4185_, 7);
lean_inc(v_receivers_4193_);
v_nextId_4194_ = lean_ctor_get(v_a_4185_, 8);
lean_inc(v_nextId_4194_);
v_closed_4195_ = lean_ctor_get_uint8(v_a_4185_, sizeof(void*)*10);
v_pos_4196_ = lean_ctor_get(v_a_4185_, 9);
lean_inc(v_pos_4196_);
lean_dec(v_a_4185_);
v___x_4197_ = lean_box(v_closed_4195_);
lean_inc(v___y_4173_);
v___f_4198_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___boxed), 13, 11);
lean_closure_set(v___f_4198_, 0, v_producers_4186_);
lean_closure_set(v___f_4198_, 1, v_capacity_4188_);
lean_closure_set(v___f_4198_, 2, v_size_4189_);
lean_closure_set(v___f_4198_, 3, v_buffer_4190_);
lean_closure_set(v___f_4198_, 4, v_write_4191_);
lean_closure_set(v___f_4198_, 5, v_read_4192_);
lean_closure_set(v___f_4198_, 6, v_receivers_4193_);
lean_closure_set(v___f_4198_, 7, v_nextId_4194_);
lean_closure_set(v___f_4198_, 8, v___x_4197_);
lean_closure_set(v___f_4198_, 9, v_pos_4196_);
lean_closure_set(v___f_4198_, 10, v___y_4173_);
v___x_4199_ = lean_unsigned_to_nat(0u);
v___x_4200_ = 0;
v___x_4201_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg(v_waiters_4187_, v___y_4173_);
v___x_4202_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4199_, v___x_4200_, v___x_4201_, v___f_4198_);
return v___x_4202_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__1___boxed(lean_object* v___y_4203_, lean_object* v_x_4204_, lean_object* v___y_4205_){
_start:
{
lean_object* v_res_4206_; 
v_res_4206_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__1(v___y_4203_, v_x_4204_);
lean_dec(v___y_4203_);
return v_res_4206_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__2(lean_object* v___y_4207_){
_start:
{
lean_object* v___f_4209_; lean_object* v___x_4210_; uint8_t v___x_4211_; lean_object* v___x_4212_; lean_object* v___x_4213_; lean_object* v___x_4214_; lean_object* v___x_4215_; 
lean_inc(v___y_4207_);
v___f_4209_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_4209_, 0, v___y_4207_);
v___x_4210_ = lean_unsigned_to_nat(0u);
v___x_4211_ = 0;
v___x_4212_ = lean_st_ref_get(v___y_4207_);
v___x_4213_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4213_, 0, v___x_4212_);
v___x_4214_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4214_, 0, v___x_4213_);
v___x_4215_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4210_, v___x_4211_, v___x_4214_, v___f_4209_);
return v___x_4215_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__2___boxed(lean_object* v___y_4216_, lean_object* v___y_4217_){
_start:
{
lean_object* v_res_4218_; 
v_res_4218_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__2(v___y_4216_);
lean_dec(v___y_4216_);
return v_res_4218_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__3(lean_object* v_ch_4219_, lean_object* v_waiter_4220_){
_start:
{
lean_object* v_val_4223_; lean_object* v___x_4225_; 
v___x_4225_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg(v_ch_4219_, v_waiter_4220_);
if (lean_obj_tag(v___x_4225_) == 0)
{
lean_object* v_a_4226_; lean_object* v___x_4228_; uint8_t v_isShared_4229_; uint8_t v_isSharedCheck_4233_; 
v_a_4226_ = lean_ctor_get(v___x_4225_, 0);
v_isSharedCheck_4233_ = !lean_is_exclusive(v___x_4225_);
if (v_isSharedCheck_4233_ == 0)
{
v___x_4228_ = v___x_4225_;
v_isShared_4229_ = v_isSharedCheck_4233_;
goto v_resetjp_4227_;
}
else
{
lean_inc(v_a_4226_);
lean_dec(v___x_4225_);
v___x_4228_ = lean_box(0);
v_isShared_4229_ = v_isSharedCheck_4233_;
goto v_resetjp_4227_;
}
v_resetjp_4227_:
{
lean_object* v___x_4231_; 
if (v_isShared_4229_ == 0)
{
lean_ctor_set_tag(v___x_4228_, 1);
v___x_4231_ = v___x_4228_;
goto v_reusejp_4230_;
}
else
{
lean_object* v_reuseFailAlloc_4232_; 
v_reuseFailAlloc_4232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4232_, 0, v_a_4226_);
v___x_4231_ = v_reuseFailAlloc_4232_;
goto v_reusejp_4230_;
}
v_reusejp_4230_:
{
v_val_4223_ = v___x_4231_;
goto v___jp_4222_;
}
}
}
else
{
lean_object* v_a_4234_; lean_object* v___x_4236_; uint8_t v_isShared_4237_; uint8_t v_isSharedCheck_4241_; 
v_a_4234_ = lean_ctor_get(v___x_4225_, 0);
v_isSharedCheck_4241_ = !lean_is_exclusive(v___x_4225_);
if (v_isSharedCheck_4241_ == 0)
{
v___x_4236_ = v___x_4225_;
v_isShared_4237_ = v_isSharedCheck_4241_;
goto v_resetjp_4235_;
}
else
{
lean_inc(v_a_4234_);
lean_dec(v___x_4225_);
v___x_4236_ = lean_box(0);
v_isShared_4237_ = v_isSharedCheck_4241_;
goto v_resetjp_4235_;
}
v_resetjp_4235_:
{
lean_object* v___x_4239_; 
if (v_isShared_4237_ == 0)
{
lean_ctor_set_tag(v___x_4236_, 0);
v___x_4239_ = v___x_4236_;
goto v_reusejp_4238_;
}
else
{
lean_object* v_reuseFailAlloc_4240_; 
v_reuseFailAlloc_4240_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4240_, 0, v_a_4234_);
v___x_4239_ = v_reuseFailAlloc_4240_;
goto v_reusejp_4238_;
}
v_reusejp_4238_:
{
v_val_4223_ = v___x_4239_;
goto v___jp_4222_;
}
}
}
v___jp_4222_:
{
lean_object* v___x_4224_; 
v___x_4224_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4224_, 0, v_val_4223_);
return v___x_4224_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__3___boxed(lean_object* v_ch_4242_, lean_object* v_waiter_4243_, lean_object* v___y_4244_){
_start:
{
lean_object* v_res_4245_; 
v_res_4245_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__3(v_ch_4242_, v_waiter_4243_);
return v_res_4245_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__4(lean_object* v_x_4246_){
_start:
{
if (lean_obj_tag(v_x_4246_) == 0)
{
lean_object* v_a_4248_; lean_object* v___x_4250_; uint8_t v_isShared_4251_; uint8_t v_isSharedCheck_4256_; 
v_a_4248_ = lean_ctor_get(v_x_4246_, 0);
v_isSharedCheck_4256_ = !lean_is_exclusive(v_x_4246_);
if (v_isSharedCheck_4256_ == 0)
{
v___x_4250_ = v_x_4246_;
v_isShared_4251_ = v_isSharedCheck_4256_;
goto v_resetjp_4249_;
}
else
{
lean_inc(v_a_4248_);
lean_dec(v_x_4246_);
v___x_4250_ = lean_box(0);
v_isShared_4251_ = v_isSharedCheck_4256_;
goto v_resetjp_4249_;
}
v_resetjp_4249_:
{
lean_object* v___x_4253_; 
if (v_isShared_4251_ == 0)
{
v___x_4253_ = v___x_4250_;
goto v_reusejp_4252_;
}
else
{
lean_object* v_reuseFailAlloc_4255_; 
v_reuseFailAlloc_4255_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4255_, 0, v_a_4248_);
v___x_4253_ = v_reuseFailAlloc_4255_;
goto v_reusejp_4252_;
}
v_reusejp_4252_:
{
lean_object* v___x_4254_; 
v___x_4254_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4254_, 0, v___x_4253_);
return v___x_4254_;
}
}
}
else
{
lean_object* v_a_4257_; lean_object* v___x_4259_; uint8_t v_isShared_4260_; uint8_t v_isSharedCheck_4266_; 
v_a_4257_ = lean_ctor_get(v_x_4246_, 0);
v_isSharedCheck_4266_ = !lean_is_exclusive(v_x_4246_);
if (v_isSharedCheck_4266_ == 0)
{
v___x_4259_ = v_x_4246_;
v_isShared_4260_ = v_isSharedCheck_4266_;
goto v_resetjp_4258_;
}
else
{
lean_inc(v_a_4257_);
lean_dec(v_x_4246_);
v___x_4259_ = lean_box(0);
v_isShared_4260_ = v_isSharedCheck_4266_;
goto v_resetjp_4258_;
}
v_resetjp_4258_:
{
lean_object* v___x_4261_; lean_object* v___x_4263_; 
v___x_4261_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4261_, 0, v_a_4257_);
if (v_isShared_4260_ == 0)
{
lean_ctor_set(v___x_4259_, 0, v___x_4261_);
v___x_4263_ = v___x_4259_;
goto v_reusejp_4262_;
}
else
{
lean_object* v_reuseFailAlloc_4265_; 
v_reuseFailAlloc_4265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4265_, 0, v___x_4261_);
v___x_4263_ = v_reuseFailAlloc_4265_;
goto v_reusejp_4262_;
}
v_reusejp_4262_:
{
lean_object* v___x_4264_; 
v___x_4264_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4264_, 0, v___x_4263_);
return v___x_4264_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__4___boxed(lean_object* v_x_4267_, lean_object* v___y_4268_){
_start:
{
lean_object* v_res_4269_; 
v_res_4269_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__4(v_x_4267_);
return v_res_4269_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__0(lean_object* v_x_4270_, lean_object* v_x_4271_){
_start:
{
if (lean_obj_tag(v_x_4271_) == 0)
{
lean_object* v_a_4273_; lean_object* v___x_4275_; uint8_t v_isShared_4276_; uint8_t v_isSharedCheck_4281_; 
lean_dec_ref(v_x_4270_);
v_a_4273_ = lean_ctor_get(v_x_4271_, 0);
v_isSharedCheck_4281_ = !lean_is_exclusive(v_x_4271_);
if (v_isSharedCheck_4281_ == 0)
{
v___x_4275_ = v_x_4271_;
v_isShared_4276_ = v_isSharedCheck_4281_;
goto v_resetjp_4274_;
}
else
{
lean_inc(v_a_4273_);
lean_dec(v_x_4271_);
v___x_4275_ = lean_box(0);
v_isShared_4276_ = v_isSharedCheck_4281_;
goto v_resetjp_4274_;
}
v_resetjp_4274_:
{
lean_object* v___x_4278_; 
if (v_isShared_4276_ == 0)
{
v___x_4278_ = v___x_4275_;
goto v_reusejp_4277_;
}
else
{
lean_object* v_reuseFailAlloc_4280_; 
v_reuseFailAlloc_4280_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4280_, 0, v_a_4273_);
v___x_4278_ = v_reuseFailAlloc_4280_;
goto v_reusejp_4277_;
}
v_reusejp_4277_:
{
lean_object* v___x_4279_; 
v___x_4279_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4279_, 0, v___x_4278_);
return v___x_4279_;
}
}
}
else
{
lean_object* v___x_4282_; 
lean_dec_ref_known(v_x_4271_, 1);
v___x_4282_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4282_, 0, v_x_4270_);
return v___x_4282_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__0___boxed(lean_object* v_x_4283_, lean_object* v_x_4284_, lean_object* v___y_4285_){
_start:
{
lean_object* v_res_4286_; 
v_res_4286_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__0(v_x_4283_, v_x_4284_);
return v_res_4286_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__1(lean_object* v_a_4287_, lean_object* v_receiverId_4288_, lean_object* v_receivers_4289_, lean_object* v_x_4290_){
_start:
{
if (lean_obj_tag(v_x_4290_) == 0)
{
lean_object* v___x_4292_; 
lean_dec(v_receivers_4289_);
lean_dec(v_receiverId_4288_);
v___x_4292_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4292_, 0, v_x_4290_);
return v___x_4292_;
}
else
{
lean_object* v_a_4293_; 
v_a_4293_ = lean_ctor_get(v_x_4290_, 0);
if (lean_obj_tag(v_a_4293_) == 0)
{
lean_object* v___x_4294_; 
lean_dec(v_receivers_4289_);
lean_dec(v_receiverId_4288_);
v___x_4294_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4294_, 0, v_x_4290_);
return v___x_4294_;
}
else
{
lean_object* v___f_4295_; lean_object* v___x_4296_; uint8_t v___x_4297_; lean_object* v___x_4298_; lean_object* v_producers_4299_; lean_object* v_waiters_4300_; lean_object* v_capacity_4301_; lean_object* v_size_4302_; lean_object* v_buffer_4303_; lean_object* v_write_4304_; lean_object* v_read_4305_; lean_object* v_nextId_4306_; uint8_t v_closed_4307_; lean_object* v_pos_4308_; lean_object* v___x_4310_; uint8_t v_isShared_4311_; uint8_t v_isSharedCheck_4319_; 
v___f_4295_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4295_, 0, v_x_4290_);
v___x_4296_ = lean_unsigned_to_nat(0u);
v___x_4297_ = 0;
v___x_4298_ = lean_st_ref_take(v_a_4287_);
v_producers_4299_ = lean_ctor_get(v___x_4298_, 0);
v_waiters_4300_ = lean_ctor_get(v___x_4298_, 1);
v_capacity_4301_ = lean_ctor_get(v___x_4298_, 2);
v_size_4302_ = lean_ctor_get(v___x_4298_, 3);
v_buffer_4303_ = lean_ctor_get(v___x_4298_, 4);
v_write_4304_ = lean_ctor_get(v___x_4298_, 5);
v_read_4305_ = lean_ctor_get(v___x_4298_, 6);
v_nextId_4306_ = lean_ctor_get(v___x_4298_, 8);
v_closed_4307_ = lean_ctor_get_uint8(v___x_4298_, sizeof(void*)*10);
v_pos_4308_ = lean_ctor_get(v___x_4298_, 9);
v_isSharedCheck_4319_ = !lean_is_exclusive(v___x_4298_);
if (v_isSharedCheck_4319_ == 0)
{
lean_object* v_unused_4320_; 
v_unused_4320_ = lean_ctor_get(v___x_4298_, 7);
lean_dec(v_unused_4320_);
v___x_4310_ = v___x_4298_;
v_isShared_4311_ = v_isSharedCheck_4319_;
goto v_resetjp_4309_;
}
else
{
lean_inc(v_pos_4308_);
lean_inc(v_nextId_4306_);
lean_inc(v_read_4305_);
lean_inc(v_write_4304_);
lean_inc(v_buffer_4303_);
lean_inc(v_size_4302_);
lean_inc(v_capacity_4301_);
lean_inc(v_waiters_4300_);
lean_inc(v_producers_4299_);
lean_dec(v___x_4298_);
v___x_4310_ = lean_box(0);
v_isShared_4311_ = v_isSharedCheck_4319_;
goto v_resetjp_4309_;
}
v_resetjp_4309_:
{
lean_object* v___x_4312_; lean_object* v___x_4314_; 
v___x_4312_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__1(v_receiverId_4288_, v_receivers_4289_);
if (v_isShared_4311_ == 0)
{
lean_ctor_set(v___x_4310_, 7, v___x_4312_);
v___x_4314_ = v___x_4310_;
goto v_reusejp_4313_;
}
else
{
lean_object* v_reuseFailAlloc_4318_; 
v_reuseFailAlloc_4318_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_4318_, 0, v_producers_4299_);
lean_ctor_set(v_reuseFailAlloc_4318_, 1, v_waiters_4300_);
lean_ctor_set(v_reuseFailAlloc_4318_, 2, v_capacity_4301_);
lean_ctor_set(v_reuseFailAlloc_4318_, 3, v_size_4302_);
lean_ctor_set(v_reuseFailAlloc_4318_, 4, v_buffer_4303_);
lean_ctor_set(v_reuseFailAlloc_4318_, 5, v_write_4304_);
lean_ctor_set(v_reuseFailAlloc_4318_, 6, v_read_4305_);
lean_ctor_set(v_reuseFailAlloc_4318_, 7, v___x_4312_);
lean_ctor_set(v_reuseFailAlloc_4318_, 8, v_nextId_4306_);
lean_ctor_set(v_reuseFailAlloc_4318_, 9, v_pos_4308_);
lean_ctor_set_uint8(v_reuseFailAlloc_4318_, sizeof(void*)*10, v_closed_4307_);
v___x_4314_ = v_reuseFailAlloc_4318_;
goto v_reusejp_4313_;
}
v_reusejp_4313_:
{
lean_object* v___x_4315_; lean_object* v___x_4316_; lean_object* v___x_4317_; 
v___x_4315_ = lean_st_ref_put(v_a_4287_, v___x_4314_);
v___x_4316_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___closed__1));
v___x_4317_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4296_, v___x_4297_, v___x_4316_, v___f_4295_);
return v___x_4317_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__1___boxed(lean_object* v_a_4321_, lean_object* v_receiverId_4322_, lean_object* v_receivers_4323_, lean_object* v_x_4324_, lean_object* v___y_4325_){
_start:
{
lean_object* v_res_4326_; 
v_res_4326_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__1(v_a_4321_, v_receiverId_4322_, v_receivers_4323_, v_x_4324_);
lean_dec(v_a_4321_);
return v_res_4326_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg___lam__0(lean_object* v_x_4327_){
_start:
{
if (lean_obj_tag(v_x_4327_) == 0)
{
lean_object* v_a_4329_; lean_object* v___x_4331_; uint8_t v_isShared_4332_; uint8_t v_isSharedCheck_4337_; 
v_a_4329_ = lean_ctor_get(v_x_4327_, 0);
v_isSharedCheck_4337_ = !lean_is_exclusive(v_x_4327_);
if (v_isSharedCheck_4337_ == 0)
{
v___x_4331_ = v_x_4327_;
v_isShared_4332_ = v_isSharedCheck_4337_;
goto v_resetjp_4330_;
}
else
{
lean_inc(v_a_4329_);
lean_dec(v_x_4327_);
v___x_4331_ = lean_box(0);
v_isShared_4332_ = v_isSharedCheck_4337_;
goto v_resetjp_4330_;
}
v_resetjp_4330_:
{
lean_object* v___x_4334_; 
if (v_isShared_4332_ == 0)
{
v___x_4334_ = v___x_4331_;
goto v_reusejp_4333_;
}
else
{
lean_object* v_reuseFailAlloc_4336_; 
v_reuseFailAlloc_4336_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4336_, 0, v_a_4329_);
v___x_4334_ = v_reuseFailAlloc_4336_;
goto v_reusejp_4333_;
}
v_reusejp_4333_:
{
lean_object* v___x_4335_; 
v___x_4335_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4335_, 0, v___x_4334_);
return v___x_4335_;
}
}
}
else
{
lean_object* v_a_4338_; lean_object* v___x_4340_; uint8_t v_isShared_4341_; uint8_t v_isSharedCheck_4350_; 
v_a_4338_ = lean_ctor_get(v_x_4327_, 0);
v_isSharedCheck_4350_ = !lean_is_exclusive(v_x_4327_);
if (v_isSharedCheck_4350_ == 0)
{
v___x_4340_ = v_x_4327_;
v_isShared_4341_ = v_isSharedCheck_4350_;
goto v_resetjp_4339_;
}
else
{
lean_inc(v_a_4338_);
lean_dec(v_x_4327_);
v___x_4340_ = lean_box(0);
v_isShared_4341_ = v_isSharedCheck_4350_;
goto v_resetjp_4339_;
}
v_resetjp_4339_:
{
lean_object* v_size_4342_; lean_object* v___x_4343_; uint8_t v___x_4344_; lean_object* v___x_4345_; lean_object* v___x_4347_; 
v_size_4342_ = lean_ctor_get(v_a_4338_, 3);
lean_inc(v_size_4342_);
lean_dec(v_a_4338_);
v___x_4343_ = lean_unsigned_to_nat(0u);
v___x_4344_ = lean_nat_dec_eq(v_size_4342_, v___x_4343_);
lean_dec(v_size_4342_);
v___x_4345_ = lean_box(v___x_4344_);
if (v_isShared_4341_ == 0)
{
lean_ctor_set(v___x_4340_, 0, v___x_4345_);
v___x_4347_ = v___x_4340_;
goto v_reusejp_4346_;
}
else
{
lean_object* v_reuseFailAlloc_4349_; 
v_reuseFailAlloc_4349_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4349_, 0, v___x_4345_);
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
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg___lam__0___boxed(lean_object* v_x_4351_, lean_object* v___y_4352_){
_start:
{
lean_object* v_res_4353_; 
v_res_4353_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg___lam__0(v_x_4351_);
return v_res_4353_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg(lean_object* v_a_4355_){
_start:
{
lean_object* v___f_4357_; lean_object* v___x_4358_; uint8_t v___x_4359_; lean_object* v___x_4360_; lean_object* v___x_4361_; lean_object* v___x_4362_; lean_object* v___x_4363_; 
v___f_4357_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg___closed__0));
v___x_4358_ = lean_unsigned_to_nat(0u);
v___x_4359_ = 0;
v___x_4360_ = lean_st_ref_get(v_a_4355_);
v___x_4361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4361_, 0, v___x_4360_);
v___x_4362_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4362_, 0, v___x_4361_);
v___x_4363_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4358_, v___x_4359_, v___x_4362_, v___f_4357_);
return v___x_4363_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg___boxed(lean_object* v_a_4364_, lean_object* v___y_4365_){
_start:
{
lean_object* v_res_4366_; 
v_res_4366_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg(v_a_4364_);
lean_dec(v_a_4364_);
return v_res_4366_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__3___redArg(lean_object* v_slot_4367_, lean_object* v_next_4368_){
_start:
{
lean_object* v___x_4370_; lean_object* v_fst_4372_; lean_object* v_snd_4373_; lean_object* v_value_4377_; lean_object* v_pos_4378_; lean_object* v_remaining_4379_; uint8_t v___x_4380_; 
v___x_4370_ = lean_st_ref_take(v_slot_4367_);
v_value_4377_ = lean_ctor_get(v___x_4370_, 0);
v_pos_4378_ = lean_ctor_get(v___x_4370_, 1);
v_remaining_4379_ = lean_ctor_get(v___x_4370_, 2);
v___x_4380_ = lean_nat_dec_eq(v_next_4368_, v_pos_4378_);
if (v___x_4380_ == 0)
{
lean_object* v___x_4381_; lean_object* v___x_4382_; lean_object* v___x_4383_; 
v___x_4381_ = lean_box(0);
v___x_4382_ = lean_box(v___x_4380_);
v___x_4383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4383_, 0, v___x_4381_);
lean_ctor_set(v___x_4383_, 1, v___x_4382_);
v_fst_4372_ = v___x_4383_;
v_snd_4373_ = v___x_4370_;
goto v___jp_4371_;
}
else
{
lean_object* v___x_4385_; uint8_t v_isShared_4386_; uint8_t v_isSharedCheck_4402_; 
lean_inc(v_remaining_4379_);
lean_inc(v_pos_4378_);
lean_inc(v_value_4377_);
v_isSharedCheck_4402_ = !lean_is_exclusive(v___x_4370_);
if (v_isSharedCheck_4402_ == 0)
{
lean_object* v_unused_4403_; lean_object* v_unused_4404_; lean_object* v_unused_4405_; 
v_unused_4403_ = lean_ctor_get(v___x_4370_, 2);
lean_dec(v_unused_4403_);
v_unused_4404_ = lean_ctor_get(v___x_4370_, 1);
lean_dec(v_unused_4404_);
v_unused_4405_ = lean_ctor_get(v___x_4370_, 0);
lean_dec(v_unused_4405_);
v___x_4385_ = v___x_4370_;
v_isShared_4386_ = v_isSharedCheck_4402_;
goto v_resetjp_4384_;
}
else
{
lean_dec(v___x_4370_);
v___x_4385_ = lean_box(0);
v_isShared_4386_ = v_isSharedCheck_4402_;
goto v_resetjp_4384_;
}
v_resetjp_4384_:
{
lean_object* v___x_4387_; uint8_t v___x_4388_; 
v___x_4387_ = lean_unsigned_to_nat(1u);
v___x_4388_ = lean_nat_dec_eq(v_remaining_4379_, v___x_4387_);
if (v___x_4388_ == 0)
{
lean_object* v___x_4389_; lean_object* v___x_4390_; lean_object* v___x_4391_; lean_object* v___x_4393_; 
v___x_4389_ = lean_box(v___x_4388_);
lean_inc(v_value_4377_);
v___x_4390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4390_, 0, v_value_4377_);
lean_ctor_set(v___x_4390_, 1, v___x_4389_);
v___x_4391_ = lean_nat_sub(v_remaining_4379_, v___x_4387_);
lean_dec(v_remaining_4379_);
if (v_isShared_4386_ == 0)
{
lean_ctor_set(v___x_4385_, 2, v___x_4391_);
v___x_4393_ = v___x_4385_;
goto v_reusejp_4392_;
}
else
{
lean_object* v_reuseFailAlloc_4394_; 
v_reuseFailAlloc_4394_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4394_, 0, v_value_4377_);
lean_ctor_set(v_reuseFailAlloc_4394_, 1, v_pos_4378_);
lean_ctor_set(v_reuseFailAlloc_4394_, 2, v___x_4391_);
v___x_4393_ = v_reuseFailAlloc_4394_;
goto v_reusejp_4392_;
}
v_reusejp_4392_:
{
v_fst_4372_ = v___x_4390_;
v_snd_4373_ = v___x_4393_;
goto v___jp_4371_;
}
}
else
{
lean_object* v___x_4395_; lean_object* v___x_4396_; lean_object* v___x_4397_; lean_object* v___x_4398_; lean_object* v___x_4400_; 
lean_dec(v_remaining_4379_);
v___x_4395_ = lean_box(v___x_4380_);
v___x_4396_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4396_, 0, v_value_4377_);
lean_ctor_set(v___x_4396_, 1, v___x_4395_);
v___x_4397_ = lean_box(0);
v___x_4398_ = lean_unsigned_to_nat(0u);
if (v_isShared_4386_ == 0)
{
lean_ctor_set(v___x_4385_, 2, v___x_4398_);
lean_ctor_set(v___x_4385_, 0, v___x_4397_);
v___x_4400_ = v___x_4385_;
goto v_reusejp_4399_;
}
else
{
lean_object* v_reuseFailAlloc_4401_; 
v_reuseFailAlloc_4401_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4401_, 0, v___x_4397_);
lean_ctor_set(v_reuseFailAlloc_4401_, 1, v_pos_4378_);
lean_ctor_set(v_reuseFailAlloc_4401_, 2, v___x_4398_);
v___x_4400_ = v_reuseFailAlloc_4401_;
goto v_reusejp_4399_;
}
v_reusejp_4399_:
{
v_fst_4372_ = v___x_4396_;
v_snd_4373_ = v___x_4400_;
goto v___jp_4371_;
}
}
}
}
v___jp_4371_:
{
lean_object* v___x_4374_; lean_object* v___x_4375_; lean_object* v___x_4376_; 
v___x_4374_ = lean_st_ref_put(v_slot_4367_, v_snd_4373_);
v___x_4375_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4375_, 0, v_fst_4372_);
v___x_4376_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4376_, 0, v___x_4375_);
return v___x_4376_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__3___redArg___boxed(lean_object* v_slot_4406_, lean_object* v_next_4407_, lean_object* v___y_4408_){
_start:
{
lean_object* v_res_4409_; 
v_res_4409_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__3___redArg(v_slot_4406_, v_next_4407_);
lean_dec(v_next_4407_);
lean_dec(v_slot_4406_);
return v_res_4409_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__4(lean_object* v_next_4410_, uint8_t v_a_4411_, lean_object* v___f_4412_, lean_object* v_x_4413_){
_start:
{
if (lean_obj_tag(v_x_4413_) == 0)
{
lean_object* v_a_4415_; lean_object* v___x_4417_; uint8_t v_isShared_4418_; uint8_t v_isSharedCheck_4423_; 
lean_dec_ref(v___f_4412_);
v_a_4415_ = lean_ctor_get(v_x_4413_, 0);
v_isSharedCheck_4423_ = !lean_is_exclusive(v_x_4413_);
if (v_isSharedCheck_4423_ == 0)
{
v___x_4417_ = v_x_4413_;
v_isShared_4418_ = v_isSharedCheck_4423_;
goto v_resetjp_4416_;
}
else
{
lean_inc(v_a_4415_);
lean_dec(v_x_4413_);
v___x_4417_ = lean_box(0);
v_isShared_4418_ = v_isSharedCheck_4423_;
goto v_resetjp_4416_;
}
v_resetjp_4416_:
{
lean_object* v___x_4420_; 
if (v_isShared_4418_ == 0)
{
v___x_4420_ = v___x_4417_;
goto v_reusejp_4419_;
}
else
{
lean_object* v_reuseFailAlloc_4422_; 
v_reuseFailAlloc_4422_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4422_, 0, v_a_4415_);
v___x_4420_ = v_reuseFailAlloc_4422_;
goto v_reusejp_4419_;
}
v_reusejp_4419_:
{
lean_object* v___x_4421_; 
v___x_4421_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4421_, 0, v___x_4420_);
return v___x_4421_;
}
}
}
else
{
lean_object* v_a_4424_; lean_object* v___x_4425_; lean_object* v___x_4426_; lean_object* v___x_4427_; 
v_a_4424_ = lean_ctor_get(v_x_4413_, 0);
lean_inc(v_a_4424_);
lean_dec_ref_known(v_x_4413_, 1);
v___x_4425_ = lean_unsigned_to_nat(0u);
v___x_4426_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__3___redArg(v_a_4424_, v_next_4410_);
lean_dec(v_a_4424_);
v___x_4427_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4425_, v_a_4411_, v___x_4426_, v___f_4412_);
return v___x_4427_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__4___boxed(lean_object* v_next_4428_, lean_object* v_a_4429_, lean_object* v___f_4430_, lean_object* v_x_4431_, lean_object* v___y_4432_){
_start:
{
uint8_t v_a_12012__boxed_4433_; lean_object* v_res_4434_; 
v_a_12012__boxed_4433_ = lean_unbox(v_a_4429_);
v_res_4434_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__4(v_next_4428_, v_a_12012__boxed_4433_, v___f_4430_, v_x_4431_);
lean_dec(v_next_4428_);
return v_res_4434_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__1(uint8_t v_a_4435_, lean_object* v___f_4436_, lean_object* v_____r_4437_, lean_object* v_st_4438_, lean_object* v___y_4439_){
_start:
{
lean_object* v___x_4441_; lean_object* v___x_4442_; lean_object* v___x_4443_; lean_object* v___x_4444_; 
v___x_4441_ = lean_unsigned_to_nat(0u);
v___x_4442_ = lean_st_ref_swap(v___y_4439_, v_st_4438_);
lean_dec(v___x_4442_);
v___x_4443_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___closed__1));
v___x_4444_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4441_, v_a_4435_, v___x_4443_, v___f_4436_);
return v___x_4444_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__1___boxed(lean_object* v_a_4445_, lean_object* v___f_4446_, lean_object* v_____r_4447_, lean_object* v_st_4448_, lean_object* v___y_4449_, lean_object* v___y_4450_){
_start:
{
uint8_t v_a_12054__boxed_4451_; lean_object* v_res_4452_; 
v_a_12054__boxed_4451_ = lean_unbox(v_a_4445_);
v_res_4452_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__1(v_a_12054__boxed_4451_, v___f_4446_, v_____r_4447_, v_st_4448_, v___y_4449_);
lean_dec(v___y_4449_);
return v_res_4452_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__2(lean_object* v_snd_4453_, lean_object* v_waiters_4454_, lean_object* v_capacity_4455_, lean_object* v_size_4456_, lean_object* v_buffer_4457_, lean_object* v_write_4458_, lean_object* v_read_4459_, lean_object* v_receivers_4460_, lean_object* v_nextId_4461_, uint8_t v_closed_4462_, lean_object* v_pos_4463_, lean_object* v___f_4464_, lean_object* v_a_4465_, lean_object* v_x_4466_){
_start:
{
if (lean_obj_tag(v_x_4466_) == 0)
{
lean_object* v_a_4468_; lean_object* v___x_4470_; uint8_t v_isShared_4471_; uint8_t v_isSharedCheck_4476_; 
lean_dec_ref(v___f_4464_);
lean_dec(v_pos_4463_);
lean_dec(v_nextId_4461_);
lean_dec(v_receivers_4460_);
lean_dec(v_read_4459_);
lean_dec(v_write_4458_);
lean_dec_ref(v_buffer_4457_);
lean_dec(v_size_4456_);
lean_dec(v_capacity_4455_);
lean_dec_ref(v_waiters_4454_);
lean_dec_ref(v_snd_4453_);
v_a_4468_ = lean_ctor_get(v_x_4466_, 0);
v_isSharedCheck_4476_ = !lean_is_exclusive(v_x_4466_);
if (v_isSharedCheck_4476_ == 0)
{
v___x_4470_ = v_x_4466_;
v_isShared_4471_ = v_isSharedCheck_4476_;
goto v_resetjp_4469_;
}
else
{
lean_inc(v_a_4468_);
lean_dec(v_x_4466_);
v___x_4470_ = lean_box(0);
v_isShared_4471_ = v_isSharedCheck_4476_;
goto v_resetjp_4469_;
}
v_resetjp_4469_:
{
lean_object* v___x_4473_; 
if (v_isShared_4471_ == 0)
{
v___x_4473_ = v___x_4470_;
goto v_reusejp_4472_;
}
else
{
lean_object* v_reuseFailAlloc_4475_; 
v_reuseFailAlloc_4475_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4475_, 0, v_a_4468_);
v___x_4473_ = v_reuseFailAlloc_4475_;
goto v_reusejp_4472_;
}
v_reusejp_4472_:
{
lean_object* v___x_4474_; 
v___x_4474_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4474_, 0, v___x_4473_);
return v___x_4474_;
}
}
}
else
{
lean_object* v___x_4477_; lean_object* v___x_4478_; lean_object* v___x_4479_; 
lean_dec_ref_known(v_x_4466_, 1);
v___x_4477_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v___x_4477_, 0, v_snd_4453_);
lean_ctor_set(v___x_4477_, 1, v_waiters_4454_);
lean_ctor_set(v___x_4477_, 2, v_capacity_4455_);
lean_ctor_set(v___x_4477_, 3, v_size_4456_);
lean_ctor_set(v___x_4477_, 4, v_buffer_4457_);
lean_ctor_set(v___x_4477_, 5, v_write_4458_);
lean_ctor_set(v___x_4477_, 6, v_read_4459_);
lean_ctor_set(v___x_4477_, 7, v_receivers_4460_);
lean_ctor_set(v___x_4477_, 8, v_nextId_4461_);
lean_ctor_set(v___x_4477_, 9, v_pos_4463_);
lean_ctor_set_uint8(v___x_4477_, sizeof(void*)*10, v_closed_4462_);
v___x_4478_ = lean_box(0);
lean_inc(v_a_4465_);
v___x_4479_ = lean_apply_4(v___f_4464_, v___x_4478_, v___x_4477_, v_a_4465_, lean_box(0));
return v___x_4479_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__2___boxed(lean_object* v_snd_4480_, lean_object* v_waiters_4481_, lean_object* v_capacity_4482_, lean_object* v_size_4483_, lean_object* v_buffer_4484_, lean_object* v_write_4485_, lean_object* v_read_4486_, lean_object* v_receivers_4487_, lean_object* v_nextId_4488_, lean_object* v_closed_4489_, lean_object* v_pos_4490_, lean_object* v___f_4491_, lean_object* v_a_4492_, lean_object* v_x_4493_, lean_object* v___y_4494_){
_start:
{
uint8_t v_closed_boxed_4495_; lean_object* v_res_4496_; 
v_closed_boxed_4495_ = lean_unbox(v_closed_4489_);
v_res_4496_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__2(v_snd_4480_, v_waiters_4481_, v_capacity_4482_, v_size_4483_, v_buffer_4484_, v_write_4485_, v_read_4486_, v_receivers_4487_, v_nextId_4488_, v_closed_boxed_4495_, v_pos_4490_, v___f_4491_, v_a_4492_, v_x_4493_);
lean_dec(v_a_4492_);
return v_res_4496_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__0(lean_object* v_fst_4497_, lean_object* v_x_4498_){
_start:
{
if (lean_obj_tag(v_x_4498_) == 0)
{
lean_object* v_a_4500_; lean_object* v___x_4502_; uint8_t v_isShared_4503_; uint8_t v_isSharedCheck_4508_; 
lean_dec(v_fst_4497_);
v_a_4500_ = lean_ctor_get(v_x_4498_, 0);
v_isSharedCheck_4508_ = !lean_is_exclusive(v_x_4498_);
if (v_isSharedCheck_4508_ == 0)
{
v___x_4502_ = v_x_4498_;
v_isShared_4503_ = v_isSharedCheck_4508_;
goto v_resetjp_4501_;
}
else
{
lean_inc(v_a_4500_);
lean_dec(v_x_4498_);
v___x_4502_ = lean_box(0);
v_isShared_4503_ = v_isSharedCheck_4508_;
goto v_resetjp_4501_;
}
v_resetjp_4501_:
{
lean_object* v___x_4505_; 
if (v_isShared_4503_ == 0)
{
v___x_4505_ = v___x_4502_;
goto v_reusejp_4504_;
}
else
{
lean_object* v_reuseFailAlloc_4507_; 
v_reuseFailAlloc_4507_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4507_, 0, v_a_4500_);
v___x_4505_ = v_reuseFailAlloc_4507_;
goto v_reusejp_4504_;
}
v_reusejp_4504_:
{
lean_object* v___x_4506_; 
v___x_4506_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4506_, 0, v___x_4505_);
return v___x_4506_;
}
}
}
else
{
lean_object* v___x_4510_; uint8_t v_isShared_4511_; uint8_t v_isSharedCheck_4516_; 
v_isSharedCheck_4516_ = !lean_is_exclusive(v_x_4498_);
if (v_isSharedCheck_4516_ == 0)
{
lean_object* v_unused_4517_; 
v_unused_4517_ = lean_ctor_get(v_x_4498_, 0);
lean_dec(v_unused_4517_);
v___x_4510_ = v_x_4498_;
v_isShared_4511_ = v_isSharedCheck_4516_;
goto v_resetjp_4509_;
}
else
{
lean_dec(v_x_4498_);
v___x_4510_ = lean_box(0);
v_isShared_4511_ = v_isSharedCheck_4516_;
goto v_resetjp_4509_;
}
v_resetjp_4509_:
{
lean_object* v___x_4513_; 
if (v_isShared_4511_ == 0)
{
lean_ctor_set(v___x_4510_, 0, v_fst_4497_);
v___x_4513_ = v___x_4510_;
goto v_reusejp_4512_;
}
else
{
lean_object* v_reuseFailAlloc_4515_; 
v_reuseFailAlloc_4515_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4515_, 0, v_fst_4497_);
v___x_4513_ = v_reuseFailAlloc_4515_;
goto v_reusejp_4512_;
}
v_reusejp_4512_:
{
lean_object* v___x_4514_; 
v___x_4514_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4514_, 0, v___x_4513_);
return v___x_4514_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_fst_4518_, lean_object* v_x_4519_, lean_object* v___y_4520_){
_start:
{
lean_object* v_res_4521_; 
v_res_4521_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__0(v_fst_4518_, v_x_4519_);
return v_res_4521_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__3(uint8_t v_a_4522_, lean_object* v_a_4523_, lean_object* v_a_4524_, uint8_t v___x_4525_, lean_object* v_x_4526_){
_start:
{
if (lean_obj_tag(v_x_4526_) == 0)
{
lean_object* v_a_4528_; lean_object* v___x_4530_; uint8_t v_isShared_4531_; uint8_t v_isSharedCheck_4536_; 
lean_dec_ref(v_a_4523_);
v_a_4528_ = lean_ctor_get(v_x_4526_, 0);
v_isSharedCheck_4536_ = !lean_is_exclusive(v_x_4526_);
if (v_isSharedCheck_4536_ == 0)
{
v___x_4530_ = v_x_4526_;
v_isShared_4531_ = v_isSharedCheck_4536_;
goto v_resetjp_4529_;
}
else
{
lean_inc(v_a_4528_);
lean_dec(v_x_4526_);
v___x_4530_ = lean_box(0);
v_isShared_4531_ = v_isSharedCheck_4536_;
goto v_resetjp_4529_;
}
v_resetjp_4529_:
{
lean_object* v___x_4533_; 
if (v_isShared_4531_ == 0)
{
v___x_4533_ = v___x_4530_;
goto v_reusejp_4532_;
}
else
{
lean_object* v_reuseFailAlloc_4535_; 
v_reuseFailAlloc_4535_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4535_, 0, v_a_4528_);
v___x_4533_ = v_reuseFailAlloc_4535_;
goto v_reusejp_4532_;
}
v_reusejp_4532_:
{
lean_object* v___x_4534_; 
v___x_4534_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4534_, 0, v___x_4533_);
return v___x_4534_;
}
}
}
else
{
lean_object* v_a_4537_; lean_object* v___x_4539_; uint8_t v_isShared_4540_; uint8_t v_isSharedCheck_4587_; 
v_a_4537_ = lean_ctor_get(v_x_4526_, 0);
v_isSharedCheck_4587_ = !lean_is_exclusive(v_x_4526_);
if (v_isSharedCheck_4587_ == 0)
{
v___x_4539_ = v_x_4526_;
v_isShared_4540_ = v_isSharedCheck_4587_;
goto v_resetjp_4538_;
}
else
{
lean_inc(v_a_4537_);
lean_dec(v_x_4526_);
v___x_4539_ = lean_box(0);
v_isShared_4540_ = v_isSharedCheck_4587_;
goto v_resetjp_4538_;
}
v_resetjp_4538_:
{
lean_object* v_fst_4541_; 
v_fst_4541_ = lean_ctor_get(v_a_4537_, 0);
lean_inc(v_fst_4541_);
if (lean_obj_tag(v_fst_4541_) == 0)
{
lean_object* v___x_4543_; 
lean_dec(v_a_4537_);
lean_dec_ref(v_a_4523_);
if (v_isShared_4540_ == 0)
{
lean_ctor_set(v___x_4539_, 0, v_fst_4541_);
v___x_4543_ = v___x_4539_;
goto v_reusejp_4542_;
}
else
{
lean_object* v_reuseFailAlloc_4545_; 
v_reuseFailAlloc_4545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4545_, 0, v_fst_4541_);
v___x_4543_ = v_reuseFailAlloc_4545_;
goto v_reusejp_4542_;
}
v_reusejp_4542_:
{
lean_object* v___x_4544_; 
v___x_4544_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4544_, 0, v___x_4543_);
return v___x_4544_;
}
}
else
{
lean_object* v_snd_4546_; lean_object* v___f_4547_; lean_object* v___x_4548_; lean_object* v___f_4549_; uint8_t v___x_4550_; 
v_snd_4546_ = lean_ctor_get(v_a_4537_, 1);
lean_inc(v_snd_4546_);
lean_dec(v_a_4537_);
v___f_4547_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4547_, 0, v_fst_4541_);
v___x_4548_ = lean_box(v_a_4522_);
lean_inc_ref(v___f_4547_);
v___f_4549_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__1___boxed), 6, 2);
lean_closure_set(v___f_4549_, 0, v___x_4548_);
lean_closure_set(v___f_4549_, 1, v___f_4547_);
v___x_4550_ = lean_unbox(v_snd_4546_);
lean_dec(v_snd_4546_);
if (v___x_4550_ == 0)
{
lean_object* v___x_4551_; lean_object* v___x_4552_; 
lean_dec_ref(v___f_4549_);
lean_del_object(v___x_4539_);
v___x_4551_ = lean_box(0);
v___x_4552_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__1(v_a_4522_, v___f_4547_, v___x_4551_, v_a_4523_, v_a_4524_);
return v___x_4552_;
}
else
{
lean_object* v___x_4553_; lean_object* v_producers_4554_; lean_object* v_waiters_4555_; lean_object* v_capacity_4556_; lean_object* v_size_4557_; lean_object* v_buffer_4558_; lean_object* v_write_4559_; lean_object* v_read_4560_; lean_object* v_receivers_4561_; lean_object* v_nextId_4562_; uint8_t v_closed_4563_; lean_object* v_pos_4564_; lean_object* v___x_4565_; 
v___x_4553_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_dequeue___redArg(v_a_4523_);
v_producers_4554_ = lean_ctor_get(v___x_4553_, 0);
v_waiters_4555_ = lean_ctor_get(v___x_4553_, 1);
v_capacity_4556_ = lean_ctor_get(v___x_4553_, 2);
v_size_4557_ = lean_ctor_get(v___x_4553_, 3);
v_buffer_4558_ = lean_ctor_get(v___x_4553_, 4);
v_write_4559_ = lean_ctor_get(v___x_4553_, 5);
v_read_4560_ = lean_ctor_get(v___x_4553_, 6);
v_receivers_4561_ = lean_ctor_get(v___x_4553_, 7);
v_nextId_4562_ = lean_ctor_get(v___x_4553_, 8);
v_closed_4563_ = lean_ctor_get_uint8(v___x_4553_, sizeof(void*)*10);
v_pos_4564_ = lean_ctor_get(v___x_4553_, 9);
lean_inc_ref(v_producers_4554_);
v___x_4565_ = l_Std_Queue_dequeue_x3f___redArg(v_producers_4554_);
if (lean_obj_tag(v___x_4565_) == 0)
{
lean_object* v___x_4566_; lean_object* v___x_4567_; 
lean_dec_ref(v___f_4549_);
lean_del_object(v___x_4539_);
v___x_4566_ = lean_box(0);
v___x_4567_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__1(v_a_4522_, v___f_4547_, v___x_4566_, v___x_4553_, v_a_4524_);
return v___x_4567_;
}
else
{
lean_object* v_val_4568_; lean_object* v___x_4570_; uint8_t v_isShared_4571_; uint8_t v_isSharedCheck_4586_; 
lean_inc(v_pos_4564_);
lean_inc(v_nextId_4562_);
lean_inc(v_receivers_4561_);
lean_inc(v_read_4560_);
lean_inc(v_write_4559_);
lean_inc_ref(v_buffer_4558_);
lean_inc(v_size_4557_);
lean_inc(v_capacity_4556_);
lean_inc_ref(v_waiters_4555_);
lean_dec_ref(v___x_4553_);
lean_dec_ref(v___f_4547_);
v_val_4568_ = lean_ctor_get(v___x_4565_, 0);
v_isSharedCheck_4586_ = !lean_is_exclusive(v___x_4565_);
if (v_isSharedCheck_4586_ == 0)
{
v___x_4570_ = v___x_4565_;
v_isShared_4571_ = v_isSharedCheck_4586_;
goto v_resetjp_4569_;
}
else
{
lean_inc(v_val_4568_);
lean_dec(v___x_4565_);
v___x_4570_ = lean_box(0);
v_isShared_4571_ = v_isSharedCheck_4586_;
goto v_resetjp_4569_;
}
v_resetjp_4569_:
{
lean_object* v_fst_4572_; lean_object* v_snd_4573_; lean_object* v___x_4574_; lean_object* v___f_4575_; lean_object* v___x_4576_; lean_object* v___x_4577_; lean_object* v___x_4578_; lean_object* v___x_4580_; 
v_fst_4572_ = lean_ctor_get(v_val_4568_, 0);
lean_inc(v_fst_4572_);
v_snd_4573_ = lean_ctor_get(v_val_4568_, 1);
lean_inc(v_snd_4573_);
lean_dec(v_val_4568_);
v___x_4574_ = lean_box(v_closed_4563_);
lean_inc(v_a_4524_);
v___f_4575_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__2___boxed), 15, 13);
lean_closure_set(v___f_4575_, 0, v_snd_4573_);
lean_closure_set(v___f_4575_, 1, v_waiters_4555_);
lean_closure_set(v___f_4575_, 2, v_capacity_4556_);
lean_closure_set(v___f_4575_, 3, v_size_4557_);
lean_closure_set(v___f_4575_, 4, v_buffer_4558_);
lean_closure_set(v___f_4575_, 5, v_write_4559_);
lean_closure_set(v___f_4575_, 6, v_read_4560_);
lean_closure_set(v___f_4575_, 7, v_receivers_4561_);
lean_closure_set(v___f_4575_, 8, v_nextId_4562_);
lean_closure_set(v___f_4575_, 9, v___x_4574_);
lean_closure_set(v___f_4575_, 10, v_pos_4564_);
lean_closure_set(v___f_4575_, 11, v___f_4549_);
lean_closure_set(v___f_4575_, 12, v_a_4524_);
v___x_4576_ = lean_unsigned_to_nat(0u);
v___x_4577_ = lean_box(v___x_4525_);
v___x_4578_ = lean_io_promise_resolve(v___x_4577_, v_fst_4572_);
lean_dec(v_fst_4572_);
if (v_isShared_4540_ == 0)
{
lean_ctor_set(v___x_4539_, 0, v___x_4578_);
v___x_4580_ = v___x_4539_;
goto v_reusejp_4579_;
}
else
{
lean_object* v_reuseFailAlloc_4585_; 
v_reuseFailAlloc_4585_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4585_, 0, v___x_4578_);
v___x_4580_ = v_reuseFailAlloc_4585_;
goto v_reusejp_4579_;
}
v_reusejp_4579_:
{
lean_object* v___x_4582_; 
if (v_isShared_4571_ == 0)
{
lean_ctor_set_tag(v___x_4570_, 0);
lean_ctor_set(v___x_4570_, 0, v___x_4580_);
v___x_4582_ = v___x_4570_;
goto v_reusejp_4581_;
}
else
{
lean_object* v_reuseFailAlloc_4584_; 
v_reuseFailAlloc_4584_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4584_, 0, v___x_4580_);
v___x_4582_ = v_reuseFailAlloc_4584_;
goto v_reusejp_4581_;
}
v_reusejp_4581_:
{
lean_object* v___x_4583_; 
v___x_4583_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4576_, v_a_4522_, v___x_4582_, v___f_4575_);
return v___x_4583_;
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__3___boxed(lean_object* v_a_4588_, lean_object* v_a_4589_, lean_object* v_a_4590_, lean_object* v___x_4591_, lean_object* v_x_4592_, lean_object* v___y_4593_){
_start:
{
uint8_t v_a_12162__boxed_4594_; uint8_t v___x_12164__boxed_4595_; lean_object* v_res_4596_; 
v_a_12162__boxed_4594_ = lean_unbox(v_a_4588_);
v___x_12164__boxed_4595_ = lean_unbox(v___x_4591_);
v_res_4596_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__3(v_a_12162__boxed_4594_, v_a_4589_, v_a_4590_, v___x_12164__boxed_4595_, v_x_4592_);
lean_dec(v_a_4590_);
return v_res_4596_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__5(lean_object* v_a_4599_, lean_object* v_a_4600_, lean_object* v_next_4601_, lean_object* v_x_4602_){
_start:
{
if (lean_obj_tag(v_x_4602_) == 0)
{
lean_object* v_a_4604_; lean_object* v___x_4606_; uint8_t v_isShared_4607_; uint8_t v_isSharedCheck_4612_; 
lean_dec(v_next_4601_);
lean_dec_ref(v_a_4599_);
v_a_4604_ = lean_ctor_get(v_x_4602_, 0);
v_isSharedCheck_4612_ = !lean_is_exclusive(v_x_4602_);
if (v_isSharedCheck_4612_ == 0)
{
v___x_4606_ = v_x_4602_;
v_isShared_4607_ = v_isSharedCheck_4612_;
goto v_resetjp_4605_;
}
else
{
lean_inc(v_a_4604_);
lean_dec(v_x_4602_);
v___x_4606_ = lean_box(0);
v_isShared_4607_ = v_isSharedCheck_4612_;
goto v_resetjp_4605_;
}
v_resetjp_4605_:
{
lean_object* v___x_4609_; 
if (v_isShared_4607_ == 0)
{
v___x_4609_ = v___x_4606_;
goto v_reusejp_4608_;
}
else
{
lean_object* v_reuseFailAlloc_4611_; 
v_reuseFailAlloc_4611_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4611_, 0, v_a_4604_);
v___x_4609_ = v_reuseFailAlloc_4611_;
goto v_reusejp_4608_;
}
v_reusejp_4608_:
{
lean_object* v___x_4610_; 
v___x_4610_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4610_, 0, v___x_4609_);
return v___x_4610_;
}
}
}
else
{
lean_object* v_a_4613_; uint8_t v___x_4614_; 
v_a_4613_ = lean_ctor_get(v_x_4602_, 0);
lean_inc(v_a_4613_);
lean_dec_ref_known(v_x_4602_, 1);
v___x_4614_ = lean_unbox(v_a_4613_);
if (v___x_4614_ == 0)
{
lean_object* v_capacity_4615_; uint8_t v___x_4616_; lean_object* v___x_4617_; lean_object* v___f_4618_; lean_object* v___f_4619_; lean_object* v___x_4620_; lean_object* v___x_4621_; lean_object* v___x_4622_; uint8_t v___x_4623_; lean_object* v___x_4624_; 
v_capacity_4615_ = lean_ctor_get(v_a_4599_, 2);
lean_inc(v_capacity_4615_);
v___x_4616_ = 1;
v___x_4617_ = lean_box(v___x_4616_);
lean_inc(v_a_4600_);
lean_inc_n(v_a_4613_, 2);
v___f_4618_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__3___boxed), 6, 4);
lean_closure_set(v___f_4618_, 0, v_a_4613_);
lean_closure_set(v___f_4618_, 1, v_a_4599_);
lean_closure_set(v___f_4618_, 2, v_a_4600_);
lean_closure_set(v___f_4618_, 3, v___x_4617_);
lean_inc(v_next_4601_);
v___f_4619_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__4___boxed), 5, 3);
lean_closure_set(v___f_4619_, 0, v_next_4601_);
lean_closure_set(v___f_4619_, 1, v_a_4613_);
lean_closure_set(v___f_4619_, 2, v___f_4618_);
v___x_4620_ = lean_nat_mod(v_next_4601_, v_capacity_4615_);
lean_dec(v_capacity_4615_);
lean_dec(v_next_4601_);
v___x_4621_ = lean_unsigned_to_nat(0u);
v___x_4622_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg(v___x_4620_, v_a_4600_);
v___x_4623_ = lean_unbox(v_a_4613_);
lean_dec(v_a_4613_);
v___x_4624_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4621_, v___x_4623_, v___x_4622_, v___f_4619_);
return v___x_4624_;
}
else
{
lean_object* v___x_4625_; 
lean_dec(v_a_4613_);
lean_dec(v_next_4601_);
lean_dec_ref(v_a_4599_);
v___x_4625_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__5___closed__0));
return v___x_4625_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__5___boxed(lean_object* v_a_4626_, lean_object* v_a_4627_, lean_object* v_next_4628_, lean_object* v_x_4629_, lean_object* v___y_4630_){
_start:
{
lean_object* v_res_4631_; 
v_res_4631_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__5(v_a_4626_, v_a_4627_, v_next_4628_, v_x_4629_);
lean_dec(v_a_4627_);
return v_res_4631_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__6(lean_object* v_a_4632_, lean_object* v_next_4633_, lean_object* v_x_4634_){
_start:
{
if (lean_obj_tag(v_x_4634_) == 0)
{
lean_object* v_a_4636_; lean_object* v___x_4638_; uint8_t v_isShared_4639_; uint8_t v_isSharedCheck_4644_; 
lean_dec(v_next_4633_);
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
lean_object* v_a_4645_; lean_object* v___f_4646_; lean_object* v___x_4647_; uint8_t v___x_4648_; lean_object* v___x_4649_; lean_object* v___x_4650_; 
v_a_4645_ = lean_ctor_get(v_x_4634_, 0);
lean_inc(v_a_4645_);
lean_dec_ref_known(v_x_4634_, 1);
lean_inc(v_a_4632_);
v___f_4646_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__5___boxed), 5, 3);
lean_closure_set(v___f_4646_, 0, v_a_4645_);
lean_closure_set(v___f_4646_, 1, v_a_4632_);
lean_closure_set(v___f_4646_, 2, v_next_4633_);
v___x_4647_ = lean_unsigned_to_nat(0u);
v___x_4648_ = 0;
v___x_4649_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg(v_a_4632_);
v___x_4650_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4647_, v___x_4648_, v___x_4649_, v___f_4646_);
return v___x_4650_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__6___boxed(lean_object* v_a_4651_, lean_object* v_next_4652_, lean_object* v_x_4653_, lean_object* v___y_4654_){
_start:
{
lean_object* v_res_4655_; 
v_res_4655_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__6(v_a_4651_, v_next_4652_, v_x_4653_);
lean_dec(v_a_4651_);
return v_res_4655_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg(lean_object* v_next_4656_, lean_object* v_a_4657_){
_start:
{
lean_object* v___f_4659_; lean_object* v___x_4660_; uint8_t v___x_4661_; lean_object* v___x_4662_; lean_object* v___x_4663_; lean_object* v___x_4664_; lean_object* v___x_4665_; 
lean_inc(v_a_4657_);
v___f_4659_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__6___boxed), 4, 2);
lean_closure_set(v___f_4659_, 0, v_a_4657_);
lean_closure_set(v___f_4659_, 1, v_next_4656_);
v___x_4660_ = lean_unsigned_to_nat(0u);
v___x_4661_ = 0;
v___x_4662_ = lean_st_ref_get(v_a_4657_);
v___x_4663_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4663_, 0, v___x_4662_);
v___x_4664_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4664_, 0, v___x_4663_);
v___x_4665_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4660_, v___x_4661_, v___x_4664_, v___f_4659_);
return v___x_4665_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___boxed(lean_object* v_next_4666_, lean_object* v_a_4667_, lean_object* v___y_4668_){
_start:
{
lean_object* v_res_4669_; 
v_res_4669_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg(v_next_4666_, v_a_4667_);
lean_dec(v_a_4667_);
return v_res_4669_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__2(lean_object* v_receiverId_4670_, lean_object* v_a_4671_, lean_object* v_x_4672_){
_start:
{
if (lean_obj_tag(v_x_4672_) == 0)
{
lean_object* v_a_4674_; lean_object* v___x_4676_; uint8_t v_isShared_4677_; uint8_t v_isSharedCheck_4682_; 
lean_dec(v_receiverId_4670_);
v_a_4674_ = lean_ctor_get(v_x_4672_, 0);
v_isSharedCheck_4682_ = !lean_is_exclusive(v_x_4672_);
if (v_isSharedCheck_4682_ == 0)
{
v___x_4676_ = v_x_4672_;
v_isShared_4677_ = v_isSharedCheck_4682_;
goto v_resetjp_4675_;
}
else
{
lean_inc(v_a_4674_);
lean_dec(v_x_4672_);
v___x_4676_ = lean_box(0);
v_isShared_4677_ = v_isSharedCheck_4682_;
goto v_resetjp_4675_;
}
v_resetjp_4675_:
{
lean_object* v___x_4679_; 
if (v_isShared_4677_ == 0)
{
v___x_4679_ = v___x_4676_;
goto v_reusejp_4678_;
}
else
{
lean_object* v_reuseFailAlloc_4681_; 
v_reuseFailAlloc_4681_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4681_, 0, v_a_4674_);
v___x_4679_ = v_reuseFailAlloc_4681_;
goto v_reusejp_4678_;
}
v_reusejp_4678_:
{
lean_object* v___x_4680_; 
v___x_4680_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4680_, 0, v___x_4679_);
return v___x_4680_;
}
}
}
else
{
lean_object* v_a_4683_; lean_object* v_receivers_4684_; lean_object* v___x_4685_; 
v_a_4683_ = lean_ctor_get(v_x_4672_, 0);
lean_inc(v_a_4683_);
lean_dec_ref_known(v_x_4672_, 1);
v_receivers_4684_ = lean_ctor_get(v_a_4683_, 7);
lean_inc(v_receivers_4684_);
lean_dec(v_a_4683_);
v___x_4685_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(v_receivers_4684_, v_receiverId_4670_);
if (lean_obj_tag(v___x_4685_) == 0)
{
lean_object* v___x_4686_; 
lean_dec(v_receivers_4684_);
lean_dec(v_receiverId_4670_);
v___x_4686_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__5___closed__0));
return v___x_4686_;
}
else
{
lean_object* v_val_4687_; lean_object* v___f_4688_; lean_object* v___x_4689_; uint8_t v___x_4690_; lean_object* v___x_4691_; lean_object* v___x_4692_; 
v_val_4687_ = lean_ctor_get(v___x_4685_, 0);
lean_inc(v_val_4687_);
lean_dec_ref_known(v___x_4685_, 1);
lean_inc(v_a_4671_);
v___f_4688_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__1___boxed), 5, 3);
lean_closure_set(v___f_4688_, 0, v_a_4671_);
lean_closure_set(v___f_4688_, 1, v_receiverId_4670_);
lean_closure_set(v___f_4688_, 2, v_receivers_4684_);
v___x_4689_ = lean_unsigned_to_nat(0u);
v___x_4690_ = 0;
v___x_4691_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg(v_val_4687_, v_a_4671_);
v___x_4692_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4689_, v___x_4690_, v___x_4691_, v___f_4688_);
return v___x_4692_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__2___boxed(lean_object* v_receiverId_4693_, lean_object* v_a_4694_, lean_object* v_x_4695_, lean_object* v___y_4696_){
_start:
{
lean_object* v_res_4697_; 
v_res_4697_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__2(v_receiverId_4693_, v_a_4694_, v_x_4695_);
lean_dec(v_a_4694_);
return v_res_4697_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg(lean_object* v_receiverId_4698_, lean_object* v_a_4699_){
_start:
{
lean_object* v___f_4701_; lean_object* v___x_4702_; uint8_t v___x_4703_; lean_object* v___x_4704_; lean_object* v___x_4705_; lean_object* v___x_4706_; lean_object* v___x_4707_; 
lean_inc(v_a_4699_);
v___f_4701_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_4701_, 0, v_receiverId_4698_);
lean_closure_set(v___f_4701_, 1, v_a_4699_);
v___x_4702_ = lean_unsigned_to_nat(0u);
v___x_4703_ = 0;
v___x_4704_ = lean_st_ref_get(v_a_4699_);
v___x_4705_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4705_, 0, v___x_4704_);
v___x_4706_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4706_, 0, v___x_4705_);
v___x_4707_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4702_, v___x_4703_, v___x_4706_, v___f_4701_);
return v___x_4707_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___boxed(lean_object* v_receiverId_4708_, lean_object* v_a_4709_, lean_object* v___y_4710_){
_start:
{
lean_object* v_res_4711_; 
v_res_4711_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg(v_receiverId_4708_, v_a_4709_);
lean_dec(v_a_4709_);
return v_res_4711_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__5(lean_object* v_id_4716_, lean_object* v___y_4717_, lean_object* v___f_4718_, lean_object* v_x_4719_){
_start:
{
if (lean_obj_tag(v_x_4719_) == 0)
{
lean_object* v_a_4721_; lean_object* v___x_4723_; uint8_t v_isShared_4724_; uint8_t v_isSharedCheck_4729_; 
lean_dec_ref(v___f_4718_);
lean_dec(v_id_4716_);
v_a_4721_ = lean_ctor_get(v_x_4719_, 0);
v_isSharedCheck_4729_ = !lean_is_exclusive(v_x_4719_);
if (v_isSharedCheck_4729_ == 0)
{
v___x_4723_ = v_x_4719_;
v_isShared_4724_ = v_isSharedCheck_4729_;
goto v_resetjp_4722_;
}
else
{
lean_inc(v_a_4721_);
lean_dec(v_x_4719_);
v___x_4723_ = lean_box(0);
v_isShared_4724_ = v_isSharedCheck_4729_;
goto v_resetjp_4722_;
}
v_resetjp_4722_:
{
lean_object* v___x_4726_; 
if (v_isShared_4724_ == 0)
{
v___x_4726_ = v___x_4723_;
goto v_reusejp_4725_;
}
else
{
lean_object* v_reuseFailAlloc_4728_; 
v_reuseFailAlloc_4728_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4728_, 0, v_a_4721_);
v___x_4726_ = v_reuseFailAlloc_4728_;
goto v_reusejp_4725_;
}
v_reusejp_4725_:
{
lean_object* v___x_4727_; 
v___x_4727_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4727_, 0, v___x_4726_);
return v___x_4727_;
}
}
}
else
{
lean_object* v_a_4730_; uint8_t v___x_4731_; 
v_a_4730_ = lean_ctor_get(v_x_4719_, 0);
lean_inc(v_a_4730_);
lean_dec_ref_known(v_x_4719_, 1);
v___x_4731_ = lean_unbox(v_a_4730_);
lean_dec(v_a_4730_);
if (v___x_4731_ == 0)
{
lean_object* v___x_4732_; 
lean_dec_ref(v___f_4718_);
lean_dec(v_id_4716_);
v___x_4732_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__5___closed__1));
return v___x_4732_;
}
else
{
lean_object* v___x_4733_; uint8_t v___x_4734_; lean_object* v___x_4735_; lean_object* v___x_4736_; 
v___x_4733_ = lean_unsigned_to_nat(0u);
v___x_4734_ = 0;
v___x_4735_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg(v_id_4716_, v___y_4717_);
v___x_4736_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4733_, v___x_4734_, v___x_4735_, v___f_4718_);
return v___x_4736_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__5___boxed(lean_object* v_id_4737_, lean_object* v___y_4738_, lean_object* v___f_4739_, lean_object* v_x_4740_, lean_object* v___y_4741_){
_start:
{
lean_object* v_res_4742_; 
v_res_4742_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__5(v_id_4737_, v___y_4738_, v___f_4739_, v_x_4740_);
lean_dec(v___y_4738_);
return v_res_4742_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__6(lean_object* v_val_4743_, lean_object* v_x_4744_){
_start:
{
if (lean_obj_tag(v_x_4744_) == 0)
{
lean_object* v_a_4746_; lean_object* v___x_4748_; uint8_t v_isShared_4749_; uint8_t v_isSharedCheck_4754_; 
v_a_4746_ = lean_ctor_get(v_x_4744_, 0);
v_isSharedCheck_4754_ = !lean_is_exclusive(v_x_4744_);
if (v_isSharedCheck_4754_ == 0)
{
v___x_4748_ = v_x_4744_;
v_isShared_4749_ = v_isSharedCheck_4754_;
goto v_resetjp_4747_;
}
else
{
lean_inc(v_a_4746_);
lean_dec(v_x_4744_);
v___x_4748_ = lean_box(0);
v_isShared_4749_ = v_isSharedCheck_4754_;
goto v_resetjp_4747_;
}
v_resetjp_4747_:
{
lean_object* v___x_4751_; 
if (v_isShared_4749_ == 0)
{
v___x_4751_ = v___x_4748_;
goto v_reusejp_4750_;
}
else
{
lean_object* v_reuseFailAlloc_4753_; 
v_reuseFailAlloc_4753_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4753_, 0, v_a_4746_);
v___x_4751_ = v_reuseFailAlloc_4753_;
goto v_reusejp_4750_;
}
v_reusejp_4750_:
{
lean_object* v___x_4752_; 
v___x_4752_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4752_, 0, v___x_4751_);
return v___x_4752_;
}
}
}
else
{
lean_object* v_a_4755_; lean_object* v___x_4757_; uint8_t v_isShared_4758_; uint8_t v_isSharedCheck_4766_; 
v_a_4755_ = lean_ctor_get(v_x_4744_, 0);
v_isSharedCheck_4766_ = !lean_is_exclusive(v_x_4744_);
if (v_isSharedCheck_4766_ == 0)
{
v___x_4757_ = v_x_4744_;
v_isShared_4758_ = v_isSharedCheck_4766_;
goto v_resetjp_4756_;
}
else
{
lean_inc(v_a_4755_);
lean_dec(v_x_4744_);
v___x_4757_ = lean_box(0);
v_isShared_4758_ = v_isSharedCheck_4766_;
goto v_resetjp_4756_;
}
v_resetjp_4756_:
{
lean_object* v_pos_4759_; uint8_t v___x_4760_; lean_object* v___x_4761_; lean_object* v___x_4763_; 
v_pos_4759_ = lean_ctor_get(v_a_4755_, 1);
lean_inc(v_pos_4759_);
lean_dec(v_a_4755_);
v___x_4760_ = lean_nat_dec_eq(v_pos_4759_, v_val_4743_);
lean_dec(v_pos_4759_);
v___x_4761_ = lean_box(v___x_4760_);
if (v_isShared_4758_ == 0)
{
lean_ctor_set(v___x_4757_, 0, v___x_4761_);
v___x_4763_ = v___x_4757_;
goto v_reusejp_4762_;
}
else
{
lean_object* v_reuseFailAlloc_4765_; 
v_reuseFailAlloc_4765_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4765_, 0, v___x_4761_);
v___x_4763_ = v_reuseFailAlloc_4765_;
goto v_reusejp_4762_;
}
v_reusejp_4762_:
{
lean_object* v___x_4764_; 
v___x_4764_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4764_, 0, v___x_4763_);
return v___x_4764_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__6___boxed(lean_object* v_val_4767_, lean_object* v_x_4768_, lean_object* v___y_4769_){
_start:
{
lean_object* v_res_4770_; 
v_res_4770_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__6(v_val_4767_, v_x_4768_);
lean_dec(v_val_4767_);
return v_res_4770_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__7(lean_object* v___x_4771_, uint8_t v_closed_4772_, lean_object* v___f_4773_, lean_object* v_x_4774_){
_start:
{
if (lean_obj_tag(v_x_4774_) == 0)
{
lean_object* v_a_4776_; lean_object* v___x_4778_; uint8_t v_isShared_4779_; uint8_t v_isSharedCheck_4784_; 
lean_dec_ref(v___f_4773_);
lean_dec(v___x_4771_);
v_a_4776_ = lean_ctor_get(v_x_4774_, 0);
v_isSharedCheck_4784_ = !lean_is_exclusive(v_x_4774_);
if (v_isSharedCheck_4784_ == 0)
{
v___x_4778_ = v_x_4774_;
v_isShared_4779_ = v_isSharedCheck_4784_;
goto v_resetjp_4777_;
}
else
{
lean_inc(v_a_4776_);
lean_dec(v_x_4774_);
v___x_4778_ = lean_box(0);
v_isShared_4779_ = v_isSharedCheck_4784_;
goto v_resetjp_4777_;
}
v_resetjp_4777_:
{
lean_object* v___x_4781_; 
if (v_isShared_4779_ == 0)
{
v___x_4781_ = v___x_4778_;
goto v_reusejp_4780_;
}
else
{
lean_object* v_reuseFailAlloc_4783_; 
v_reuseFailAlloc_4783_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4783_, 0, v_a_4776_);
v___x_4781_ = v_reuseFailAlloc_4783_;
goto v_reusejp_4780_;
}
v_reusejp_4780_:
{
lean_object* v___x_4782_; 
v___x_4782_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4782_, 0, v___x_4781_);
return v___x_4782_;
}
}
}
else
{
lean_object* v_a_4785_; lean_object* v___x_4787_; uint8_t v_isShared_4788_; uint8_t v_isSharedCheck_4795_; 
v_a_4785_ = lean_ctor_get(v_x_4774_, 0);
v_isSharedCheck_4795_ = !lean_is_exclusive(v_x_4774_);
if (v_isSharedCheck_4795_ == 0)
{
v___x_4787_ = v_x_4774_;
v_isShared_4788_ = v_isSharedCheck_4795_;
goto v_resetjp_4786_;
}
else
{
lean_inc(v_a_4785_);
lean_dec(v_x_4774_);
v___x_4787_ = lean_box(0);
v_isShared_4788_ = v_isSharedCheck_4795_;
goto v_resetjp_4786_;
}
v_resetjp_4786_:
{
lean_object* v___x_4789_; lean_object* v___x_4791_; 
v___x_4789_ = lean_st_ref_get(v_a_4785_);
lean_dec(v_a_4785_);
if (v_isShared_4788_ == 0)
{
lean_ctor_set(v___x_4787_, 0, v___x_4789_);
v___x_4791_ = v___x_4787_;
goto v_reusejp_4790_;
}
else
{
lean_object* v_reuseFailAlloc_4794_; 
v_reuseFailAlloc_4794_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4794_, 0, v___x_4789_);
v___x_4791_ = v_reuseFailAlloc_4794_;
goto v_reusejp_4790_;
}
v_reusejp_4790_:
{
lean_object* v___x_4792_; lean_object* v___x_4793_; 
v___x_4792_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4792_, 0, v___x_4791_);
v___x_4793_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4771_, v_closed_4772_, v___x_4792_, v___f_4773_);
return v___x_4793_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__7___boxed(lean_object* v___x_4796_, lean_object* v_closed_4797_, lean_object* v___f_4798_, lean_object* v_x_4799_, lean_object* v___y_4800_){
_start:
{
uint8_t v_closed_boxed_4801_; lean_object* v_res_4802_; 
v_closed_boxed_4801_ = lean_unbox(v_closed_4797_);
v_res_4802_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__7(v___x_4796_, v_closed_boxed_4801_, v___f_4798_, v_x_4799_);
return v_res_4802_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__8(lean_object* v_id_4803_, lean_object* v___x_4804_, lean_object* v___y_4805_, lean_object* v_x_4806_){
_start:
{
if (lean_obj_tag(v_x_4806_) == 0)
{
lean_object* v_a_4808_; lean_object* v___x_4810_; uint8_t v_isShared_4811_; uint8_t v_isSharedCheck_4816_; 
lean_dec(v___x_4804_);
v_a_4808_ = lean_ctor_get(v_x_4806_, 0);
v_isSharedCheck_4816_ = !lean_is_exclusive(v_x_4806_);
if (v_isSharedCheck_4816_ == 0)
{
v___x_4810_ = v_x_4806_;
v_isShared_4811_ = v_isSharedCheck_4816_;
goto v_resetjp_4809_;
}
else
{
lean_inc(v_a_4808_);
lean_dec(v_x_4806_);
v___x_4810_ = lean_box(0);
v_isShared_4811_ = v_isSharedCheck_4816_;
goto v_resetjp_4809_;
}
v_resetjp_4809_:
{
lean_object* v___x_4813_; 
if (v_isShared_4811_ == 0)
{
v___x_4813_ = v___x_4810_;
goto v_reusejp_4812_;
}
else
{
lean_object* v_reuseFailAlloc_4815_; 
v_reuseFailAlloc_4815_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4815_, 0, v_a_4808_);
v___x_4813_ = v_reuseFailAlloc_4815_;
goto v_reusejp_4812_;
}
v_reusejp_4812_:
{
lean_object* v___x_4814_; 
v___x_4814_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4814_, 0, v___x_4813_);
return v___x_4814_;
}
}
}
else
{
lean_object* v_a_4817_; lean_object* v___x_4819_; uint8_t v_isShared_4820_; uint8_t v_isSharedCheck_4855_; 
v_a_4817_ = lean_ctor_get(v_x_4806_, 0);
v_isSharedCheck_4855_ = !lean_is_exclusive(v_x_4806_);
if (v_isSharedCheck_4855_ == 0)
{
v___x_4819_ = v_x_4806_;
v_isShared_4820_ = v_isSharedCheck_4855_;
goto v_resetjp_4818_;
}
else
{
lean_inc(v_a_4817_);
lean_dec(v_x_4806_);
v___x_4819_ = lean_box(0);
v_isShared_4820_ = v_isSharedCheck_4855_;
goto v_resetjp_4818_;
}
v_resetjp_4818_:
{
uint8_t v_closed_4821_; 
v_closed_4821_ = lean_ctor_get_uint8(v_a_4817_, sizeof(void*)*10);
if (v_closed_4821_ == 0)
{
lean_object* v_capacity_4822_; lean_object* v_size_4823_; lean_object* v_receivers_4824_; lean_object* v___x_4825_; 
v_capacity_4822_ = lean_ctor_get(v_a_4817_, 2);
lean_inc(v_capacity_4822_);
v_size_4823_ = lean_ctor_get(v_a_4817_, 3);
lean_inc(v_size_4823_);
v_receivers_4824_ = lean_ctor_get(v_a_4817_, 7);
lean_inc(v_receivers_4824_);
lean_dec(v_a_4817_);
v___x_4825_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(v_receivers_4824_, v_id_4803_);
lean_dec(v_receivers_4824_);
if (lean_obj_tag(v___x_4825_) == 0)
{
lean_object* v___x_4826_; lean_object* v___x_4828_; 
lean_dec(v_size_4823_);
lean_dec(v_capacity_4822_);
lean_dec(v___x_4804_);
v___x_4826_ = lean_box(v_closed_4821_);
if (v_isShared_4820_ == 0)
{
lean_ctor_set(v___x_4819_, 0, v___x_4826_);
v___x_4828_ = v___x_4819_;
goto v_reusejp_4827_;
}
else
{
lean_object* v_reuseFailAlloc_4830_; 
v_reuseFailAlloc_4830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4830_, 0, v___x_4826_);
v___x_4828_ = v_reuseFailAlloc_4830_;
goto v_reusejp_4827_;
}
v_reusejp_4827_:
{
lean_object* v___x_4829_; 
v___x_4829_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4829_, 0, v___x_4828_);
return v___x_4829_;
}
}
else
{
lean_object* v_val_4831_; lean_object* v___x_4833_; uint8_t v_isShared_4834_; uint8_t v_isSharedCheck_4849_; 
v_val_4831_ = lean_ctor_get(v___x_4825_, 0);
v_isSharedCheck_4849_ = !lean_is_exclusive(v___x_4825_);
if (v_isSharedCheck_4849_ == 0)
{
v___x_4833_ = v___x_4825_;
v_isShared_4834_ = v_isSharedCheck_4849_;
goto v_resetjp_4832_;
}
else
{
lean_inc(v_val_4831_);
lean_dec(v___x_4825_);
v___x_4833_ = lean_box(0);
v_isShared_4834_ = v_isSharedCheck_4849_;
goto v_resetjp_4832_;
}
v_resetjp_4832_:
{
uint8_t v___x_4835_; 
v___x_4835_ = lean_nat_dec_eq(v_size_4823_, v___x_4804_);
lean_dec(v_size_4823_);
if (v___x_4835_ == 0)
{
lean_object* v___f_4836_; lean_object* v___x_4837_; lean_object* v___f_4838_; lean_object* v___x_4839_; lean_object* v___x_4840_; lean_object* v___x_4841_; 
lean_del_object(v___x_4833_);
lean_del_object(v___x_4819_);
lean_inc(v_val_4831_);
v___f_4836_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__6___boxed), 3, 1);
lean_closure_set(v___f_4836_, 0, v_val_4831_);
v___x_4837_ = lean_box(v_closed_4821_);
lean_inc(v___x_4804_);
v___f_4838_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__7___boxed), 5, 3);
lean_closure_set(v___f_4838_, 0, v___x_4804_);
lean_closure_set(v___f_4838_, 1, v___x_4837_);
lean_closure_set(v___f_4838_, 2, v___f_4836_);
v___x_4839_ = lean_nat_mod(v_val_4831_, v_capacity_4822_);
lean_dec(v_capacity_4822_);
lean_dec(v_val_4831_);
v___x_4840_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg(v___x_4839_, v___y_4805_);
v___x_4841_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4804_, v___x_4835_, v___x_4840_, v___f_4838_);
return v___x_4841_;
}
else
{
lean_object* v___x_4842_; lean_object* v___x_4844_; 
lean_dec(v_val_4831_);
lean_dec(v_capacity_4822_);
lean_dec(v___x_4804_);
v___x_4842_ = lean_box(v_closed_4821_);
if (v_isShared_4820_ == 0)
{
lean_ctor_set(v___x_4819_, 0, v___x_4842_);
v___x_4844_ = v___x_4819_;
goto v_reusejp_4843_;
}
else
{
lean_object* v_reuseFailAlloc_4848_; 
v_reuseFailAlloc_4848_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4848_, 0, v___x_4842_);
v___x_4844_ = v_reuseFailAlloc_4848_;
goto v_reusejp_4843_;
}
v_reusejp_4843_:
{
lean_object* v___x_4846_; 
if (v_isShared_4834_ == 0)
{
lean_ctor_set_tag(v___x_4833_, 0);
lean_ctor_set(v___x_4833_, 0, v___x_4844_);
v___x_4846_ = v___x_4833_;
goto v_reusejp_4845_;
}
else
{
lean_object* v_reuseFailAlloc_4847_; 
v_reuseFailAlloc_4847_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4847_, 0, v___x_4844_);
v___x_4846_ = v_reuseFailAlloc_4847_;
goto v_reusejp_4845_;
}
v_reusejp_4845_:
{
return v___x_4846_;
}
}
}
}
}
}
else
{
lean_object* v___x_4850_; lean_object* v___x_4852_; 
lean_dec(v_a_4817_);
lean_dec(v___x_4804_);
v___x_4850_ = lean_box(v_closed_4821_);
if (v_isShared_4820_ == 0)
{
lean_ctor_set(v___x_4819_, 0, v___x_4850_);
v___x_4852_ = v___x_4819_;
goto v_reusejp_4851_;
}
else
{
lean_object* v_reuseFailAlloc_4854_; 
v_reuseFailAlloc_4854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4854_, 0, v___x_4850_);
v___x_4852_ = v_reuseFailAlloc_4854_;
goto v_reusejp_4851_;
}
v_reusejp_4851_:
{
lean_object* v___x_4853_; 
v___x_4853_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4853_, 0, v___x_4852_);
return v___x_4853_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__8___boxed(lean_object* v_id_4856_, lean_object* v___x_4857_, lean_object* v___y_4858_, lean_object* v_x_4859_, lean_object* v___y_4860_){
_start:
{
lean_object* v_res_4861_; 
v_res_4861_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__8(v_id_4856_, v___x_4857_, v___y_4858_, v_x_4859_);
lean_dec(v___y_4858_);
lean_dec(v_id_4856_);
return v_res_4861_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__9(lean_object* v_id_4862_, lean_object* v___f_4863_, lean_object* v___y_4864_){
_start:
{
lean_object* v___f_4866_; lean_object* v___x_4867_; lean_object* v___f_4868_; uint8_t v___x_4869_; lean_object* v___x_4870_; lean_object* v___x_4871_; lean_object* v___x_4872_; lean_object* v___x_4873_; lean_object* v___x_4874_; 
lean_inc_n(v___y_4864_, 2);
lean_inc(v_id_4862_);
v___f_4866_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__5___boxed), 5, 3);
lean_closure_set(v___f_4866_, 0, v_id_4862_);
lean_closure_set(v___f_4866_, 1, v___y_4864_);
lean_closure_set(v___f_4866_, 2, v___f_4863_);
v___x_4867_ = lean_unsigned_to_nat(0u);
v___f_4868_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__8___boxed), 5, 3);
lean_closure_set(v___f_4868_, 0, v_id_4862_);
lean_closure_set(v___f_4868_, 1, v___x_4867_);
lean_closure_set(v___f_4868_, 2, v___y_4864_);
v___x_4869_ = 0;
v___x_4870_ = lean_st_ref_get(v___y_4864_);
v___x_4871_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4871_, 0, v___x_4870_);
v___x_4872_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4872_, 0, v___x_4871_);
v___x_4873_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4867_, v___x_4869_, v___x_4872_, v___f_4868_);
v___x_4874_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4867_, v___x_4869_, v___x_4873_, v___f_4866_);
return v___x_4874_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__9___boxed(lean_object* v_id_4875_, lean_object* v___f_4876_, lean_object* v___y_4877_, lean_object* v___y_4878_){
_start:
{
lean_object* v_res_4879_; 
v_res_4879_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__9(v_id_4875_, v___f_4876_, v___y_4877_);
lean_dec(v___y_4877_);
return v_res_4879_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg(lean_object* v_ch_4882_){
_start:
{
lean_object* v_state_4883_; lean_object* v_id_4884_; lean_object* v___f_4885_; lean_object* v___f_4886_; lean_object* v___f_4887_; lean_object* v___f_4888_; lean_object* v___x_4889_; lean_object* v___x_4890_; lean_object* v___x_4891_; 
v_state_4883_ = lean_ctor_get(v_ch_4882_, 0);
lean_inc_ref_n(v_state_4883_, 2);
v_id_4884_ = lean_ctor_get(v_ch_4882_, 1);
lean_inc(v_id_4884_);
v___f_4885_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___closed__0));
v___f_4886_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_4886_, 0, v_ch_4882_);
v___f_4887_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___closed__1));
v___f_4888_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__9___boxed), 4, 2);
lean_closure_set(v___f_4888_, 0, v_id_4884_);
lean_closure_set(v___f_4888_, 1, v___f_4887_);
v___x_4889_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___boxed), 5, 4);
lean_closure_set(v___x_4889_, 0, lean_box(0));
lean_closure_set(v___x_4889_, 1, lean_box(0));
lean_closure_set(v___x_4889_, 2, v_state_4883_);
lean_closure_set(v___x_4889_, 3, v___f_4888_);
v___x_4890_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___boxed), 5, 4);
lean_closure_set(v___x_4890_, 0, lean_box(0));
lean_closure_set(v___x_4890_, 1, lean_box(0));
lean_closure_set(v___x_4890_, 2, v_state_4883_);
lean_closure_set(v___x_4890_, 3, v___f_4885_);
v___x_4891_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4891_, 0, v___x_4889_);
lean_ctor_set(v___x_4891_, 1, v___f_4886_);
lean_ctor_set(v___x_4891_, 2, v___x_4890_);
return v___x_4891_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector(lean_object* v_00_u03b1_4892_, lean_object* v_ch_4893_){
_start:
{
lean_object* v___x_4894_; 
v___x_4894_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg(v_ch_4893_);
return v___x_4894_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0(lean_object* v_00_u03b1_4895_, lean_object* v_receiverId_4896_, lean_object* v_a_4897_){
_start:
{
lean_object* v___x_4899_; 
v___x_4899_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg(v_receiverId_4896_, v_a_4897_);
return v___x_4899_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___boxed(lean_object* v_00_u03b1_4900_, lean_object* v_receiverId_4901_, lean_object* v_a_4902_, lean_object* v___y_4903_){
_start:
{
lean_object* v_res_4904_; 
v_res_4904_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0(v_00_u03b1_4900_, v_receiverId_4901_, v_a_4902_);
lean_dec(v_a_4902_);
return v_res_4904_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3(lean_object* v_00_u03b1_4905_, lean_object* v_q_4906_, lean_object* v___y_4907_){
_start:
{
lean_object* v___x_4909_; 
v___x_4909_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg(v_q_4906_, v___y_4907_);
return v___x_4909_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___boxed(lean_object* v_00_u03b1_4910_, lean_object* v_q_4911_, lean_object* v___y_4912_, lean_object* v___y_4913_){
_start:
{
lean_object* v_res_4914_; 
v_res_4914_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3(v_00_u03b1_4910_, v_q_4911_, v___y_4912_);
lean_dec(v___y_4912_);
return v_res_4914_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__3(lean_object* v_00_u03b1_4915_, lean_object* v_slot_4916_, lean_object* v_next_4917_, lean_object* v_a_4918_){
_start:
{
lean_object* v___x_4920_; 
v___x_4920_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__3___redArg(v_slot_4916_, v_next_4917_);
return v___x_4920_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__3___boxed(lean_object* v_00_u03b1_4921_, lean_object* v_slot_4922_, lean_object* v_next_4923_, lean_object* v_a_4924_, lean_object* v___y_4925_){
_start:
{
lean_object* v_res_4926_; 
v_res_4926_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__3(v_00_u03b1_4921_, v_slot_4922_, v_next_4923_, v_a_4924_);
lean_dec(v_a_4924_);
lean_dec(v_next_4923_);
lean_dec(v_slot_4922_);
return v_res_4926_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4(lean_object* v_00_u03b1_4927_, lean_object* v_a_4928_){
_start:
{
lean_object* v___x_4930_; 
v___x_4930_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg(v_a_4928_);
return v___x_4930_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___boxed(lean_object* v_00_u03b1_4931_, lean_object* v_a_4932_, lean_object* v___y_4933_){
_start:
{
lean_object* v_res_4934_; 
v_res_4934_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4(v_00_u03b1_4931_, v_a_4932_);
lean_dec(v_a_4932_);
return v_res_4934_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0(lean_object* v_00_u03b1_4935_, lean_object* v_next_4936_, lean_object* v_a_4937_){
_start:
{
lean_object* v___x_4939_; 
v___x_4939_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg(v_next_4936_, v_a_4937_);
return v___x_4939_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___boxed(lean_object* v_00_u03b1_4940_, lean_object* v_next_4941_, lean_object* v_a_4942_, lean_object* v___y_4943_){
_start:
{
lean_object* v_res_4944_; 
v_res_4944_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0(v_00_u03b1_4940_, v_next_4941_, v_a_4942_);
lean_dec(v_a_4942_);
return v_res_4944_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4(lean_object* v_00_u03b1_4945_, lean_object* v_x_4946_, lean_object* v_x_4947_, lean_object* v___y_4948_){
_start:
{
lean_object* v___x_4950_; 
v___x_4950_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg(v_x_4946_, v_x_4947_);
return v___x_4950_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___boxed(lean_object* v_00_u03b1_4951_, lean_object* v_x_4952_, lean_object* v_x_4953_, lean_object* v___y_4954_, lean_object* v___y_4955_){
_start:
{
lean_object* v_res_4956_; 
v_res_4956_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4(v_00_u03b1_4951_, v_x_4952_, v_x_4953_, v___y_4954_);
lean_dec(v___y_4954_);
return v_res_4956_;
}
}
static lean_object* _init_l_Std_Broadcast_new___auto__1(void){
_start:
{
lean_object* v___x_4957_; 
v___x_4957_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__26, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__26_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__26);
return v___x_4957_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_new___redArg(lean_object* v_capacity_4958_){
_start:
{
lean_object* v___x_4960_; 
v___x_4960_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg(v_capacity_4958_);
return v___x_4960_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_new___redArg___boxed(lean_object* v_capacity_4961_, lean_object* v_a_4962_){
_start:
{
lean_object* v_res_4963_; 
v_res_4963_ = l_Std_Broadcast_new___redArg(v_capacity_4961_);
return v_res_4963_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_new(lean_object* v_00_u03b1_4964_, lean_object* v_capacity_4965_, lean_object* v_h_4966_){
_start:
{
lean_object* v___x_4968_; 
v___x_4968_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg(v_capacity_4965_);
return v___x_4968_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_new___boxed(lean_object* v_00_u03b1_4969_, lean_object* v_capacity_4970_, lean_object* v_h_4971_, lean_object* v_a_4972_){
_start:
{
lean_object* v_res_4973_; 
v_res_4973_ = l_Std_Broadcast_new(v_00_u03b1_4969_, v_capacity_4970_, v_h_4971_);
return v_res_4973_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_trySend___redArg(lean_object* v_ch_4974_, lean_object* v_v_4975_){
_start:
{
lean_object* v___x_4977_; 
v___x_4977_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg(v_ch_4974_, v_v_4975_);
return v___x_4977_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_trySend___redArg___boxed(lean_object* v_ch_4978_, lean_object* v_v_4979_, lean_object* v_a_4980_){
_start:
{
lean_object* v_res_4981_; 
v_res_4981_ = l_Std_Broadcast_trySend___redArg(v_ch_4978_, v_v_4979_);
return v_res_4981_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_trySend(lean_object* v_00_u03b1_4982_, lean_object* v_ch_4983_, lean_object* v_v_4984_){
_start:
{
lean_object* v___x_4986_; 
v___x_4986_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg(v_ch_4983_, v_v_4984_);
return v___x_4986_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_trySend___boxed(lean_object* v_00_u03b1_4987_, lean_object* v_ch_4988_, lean_object* v_v_4989_, lean_object* v_a_4990_){
_start:
{
lean_object* v_res_4991_; 
v_res_4991_ = l_Std_Broadcast_trySend(v_00_u03b1_4987_, v_ch_4988_, v_v_4989_);
return v_res_4991_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_subscribe___redArg(lean_object* v_ch_4992_){
_start:
{
lean_object* v___x_4994_; 
v___x_4994_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg(v_ch_4992_);
if (lean_obj_tag(v___x_4994_) == 0)
{
lean_object* v_a_4995_; lean_object* v___x_4997_; uint8_t v_isShared_4998_; uint8_t v_isSharedCheck_5002_; 
v_a_4995_ = lean_ctor_get(v___x_4994_, 0);
v_isSharedCheck_5002_ = !lean_is_exclusive(v___x_4994_);
if (v_isSharedCheck_5002_ == 0)
{
v___x_4997_ = v___x_4994_;
v_isShared_4998_ = v_isSharedCheck_5002_;
goto v_resetjp_4996_;
}
else
{
lean_inc(v_a_4995_);
lean_dec(v___x_4994_);
v___x_4997_ = lean_box(0);
v_isShared_4998_ = v_isSharedCheck_5002_;
goto v_resetjp_4996_;
}
v_resetjp_4996_:
{
lean_object* v___x_5000_; 
if (v_isShared_4998_ == 0)
{
v___x_5000_ = v___x_4997_;
goto v_reusejp_4999_;
}
else
{
lean_object* v_reuseFailAlloc_5001_; 
v_reuseFailAlloc_5001_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5001_, 0, v_a_4995_);
v___x_5000_ = v_reuseFailAlloc_5001_;
goto v_reusejp_4999_;
}
v_reusejp_4999_:
{
return v___x_5000_;
}
}
}
else
{
lean_object* v_a_5003_; lean_object* v___x_5005_; uint8_t v_isShared_5006_; uint8_t v_isSharedCheck_5010_; 
v_a_5003_ = lean_ctor_get(v___x_4994_, 0);
v_isSharedCheck_5010_ = !lean_is_exclusive(v___x_4994_);
if (v_isSharedCheck_5010_ == 0)
{
v___x_5005_ = v___x_4994_;
v_isShared_5006_ = v_isSharedCheck_5010_;
goto v_resetjp_5004_;
}
else
{
lean_inc(v_a_5003_);
lean_dec(v___x_4994_);
v___x_5005_ = lean_box(0);
v_isShared_5006_ = v_isSharedCheck_5010_;
goto v_resetjp_5004_;
}
v_resetjp_5004_:
{
lean_object* v___x_5008_; 
if (v_isShared_5006_ == 0)
{
v___x_5008_ = v___x_5005_;
goto v_reusejp_5007_;
}
else
{
lean_object* v_reuseFailAlloc_5009_; 
v_reuseFailAlloc_5009_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5009_, 0, v_a_5003_);
v___x_5008_ = v_reuseFailAlloc_5009_;
goto v_reusejp_5007_;
}
v_reusejp_5007_:
{
return v___x_5008_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_subscribe___redArg___boxed(lean_object* v_ch_5011_, lean_object* v_a_5012_){
_start:
{
lean_object* v_res_5013_; 
v_res_5013_ = l_Std_Broadcast_subscribe___redArg(v_ch_5011_);
return v_res_5013_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_subscribe(lean_object* v_00_u03b1_5014_, lean_object* v_ch_5015_){
_start:
{
lean_object* v___x_5017_; 
v___x_5017_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg(v_ch_5015_);
if (lean_obj_tag(v___x_5017_) == 0)
{
lean_object* v_a_5018_; lean_object* v___x_5020_; uint8_t v_isShared_5021_; uint8_t v_isSharedCheck_5025_; 
v_a_5018_ = lean_ctor_get(v___x_5017_, 0);
v_isSharedCheck_5025_ = !lean_is_exclusive(v___x_5017_);
if (v_isSharedCheck_5025_ == 0)
{
v___x_5020_ = v___x_5017_;
v_isShared_5021_ = v_isSharedCheck_5025_;
goto v_resetjp_5019_;
}
else
{
lean_inc(v_a_5018_);
lean_dec(v___x_5017_);
v___x_5020_ = lean_box(0);
v_isShared_5021_ = v_isSharedCheck_5025_;
goto v_resetjp_5019_;
}
v_resetjp_5019_:
{
lean_object* v___x_5023_; 
if (v_isShared_5021_ == 0)
{
v___x_5023_ = v___x_5020_;
goto v_reusejp_5022_;
}
else
{
lean_object* v_reuseFailAlloc_5024_; 
v_reuseFailAlloc_5024_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5024_, 0, v_a_5018_);
v___x_5023_ = v_reuseFailAlloc_5024_;
goto v_reusejp_5022_;
}
v_reusejp_5022_:
{
return v___x_5023_;
}
}
}
else
{
lean_object* v_a_5026_; lean_object* v___x_5028_; uint8_t v_isShared_5029_; uint8_t v_isSharedCheck_5033_; 
v_a_5026_ = lean_ctor_get(v___x_5017_, 0);
v_isSharedCheck_5033_ = !lean_is_exclusive(v___x_5017_);
if (v_isSharedCheck_5033_ == 0)
{
v___x_5028_ = v___x_5017_;
v_isShared_5029_ = v_isSharedCheck_5033_;
goto v_resetjp_5027_;
}
else
{
lean_inc(v_a_5026_);
lean_dec(v___x_5017_);
v___x_5028_ = lean_box(0);
v_isShared_5029_ = v_isSharedCheck_5033_;
goto v_resetjp_5027_;
}
v_resetjp_5027_:
{
lean_object* v___x_5031_; 
if (v_isShared_5029_ == 0)
{
v___x_5031_ = v___x_5028_;
goto v_reusejp_5030_;
}
else
{
lean_object* v_reuseFailAlloc_5032_; 
v_reuseFailAlloc_5032_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5032_, 0, v_a_5026_);
v___x_5031_ = v_reuseFailAlloc_5032_;
goto v_reusejp_5030_;
}
v_reusejp_5030_:
{
return v___x_5031_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_subscribe___boxed(lean_object* v_00_u03b1_5034_, lean_object* v_ch_5035_, lean_object* v_a_5036_){
_start:
{
lean_object* v_res_5037_; 
v_res_5037_ = l_Std_Broadcast_subscribe(v_00_u03b1_5034_, v_ch_5035_);
return v_res_5037_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_close___redArg(lean_object* v_ch_5038_){
_start:
{
lean_object* v___x_5040_; 
v___x_5040_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg(v_ch_5038_);
if (lean_obj_tag(v___x_5040_) == 0)
{
lean_object* v_a_5041_; lean_object* v___x_5043_; uint8_t v_isShared_5044_; uint8_t v_isSharedCheck_5048_; 
v_a_5041_ = lean_ctor_get(v___x_5040_, 0);
v_isSharedCheck_5048_ = !lean_is_exclusive(v___x_5040_);
if (v_isSharedCheck_5048_ == 0)
{
v___x_5043_ = v___x_5040_;
v_isShared_5044_ = v_isSharedCheck_5048_;
goto v_resetjp_5042_;
}
else
{
lean_inc(v_a_5041_);
lean_dec(v___x_5040_);
v___x_5043_ = lean_box(0);
v_isShared_5044_ = v_isSharedCheck_5048_;
goto v_resetjp_5042_;
}
v_resetjp_5042_:
{
lean_object* v___x_5046_; 
if (v_isShared_5044_ == 0)
{
v___x_5046_ = v___x_5043_;
goto v_reusejp_5045_;
}
else
{
lean_object* v_reuseFailAlloc_5047_; 
v_reuseFailAlloc_5047_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5047_, 0, v_a_5041_);
v___x_5046_ = v_reuseFailAlloc_5047_;
goto v_reusejp_5045_;
}
v_reusejp_5045_:
{
return v___x_5046_;
}
}
}
else
{
lean_object* v_a_5049_; lean_object* v___x_5051_; uint8_t v_isShared_5052_; uint8_t v_isSharedCheck_5066_; 
v_a_5049_ = lean_ctor_get(v___x_5040_, 0);
v_isSharedCheck_5066_ = !lean_is_exclusive(v___x_5040_);
if (v_isSharedCheck_5066_ == 0)
{
v___x_5051_ = v___x_5040_;
v_isShared_5052_ = v_isSharedCheck_5066_;
goto v_resetjp_5050_;
}
else
{
lean_inc(v_a_5049_);
lean_dec(v___x_5040_);
v___x_5051_ = lean_box(0);
v_isShared_5052_ = v_isSharedCheck_5066_;
goto v_resetjp_5050_;
}
v_resetjp_5050_:
{
uint8_t v___x_5053_; 
v___x_5053_ = lean_unbox(v_a_5049_);
lean_dec(v_a_5049_);
switch(v___x_5053_)
{
case 0:
{
lean_object* v___x_5054_; lean_object* v___x_5056_; 
v___x_5054_ = ((lean_object*)(l_Std_instMonadLiftBroadcastIO___lam__0___closed__0));
if (v_isShared_5052_ == 0)
{
lean_ctor_set(v___x_5051_, 0, v___x_5054_);
v___x_5056_ = v___x_5051_;
goto v_reusejp_5055_;
}
else
{
lean_object* v_reuseFailAlloc_5057_; 
v_reuseFailAlloc_5057_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5057_, 0, v___x_5054_);
v___x_5056_ = v_reuseFailAlloc_5057_;
goto v_reusejp_5055_;
}
v_reusejp_5055_:
{
return v___x_5056_;
}
}
case 1:
{
lean_object* v___x_5058_; lean_object* v___x_5060_; 
v___x_5058_ = ((lean_object*)(l_Std_instMonadLiftBroadcastIO___lam__0___closed__1));
if (v_isShared_5052_ == 0)
{
lean_ctor_set(v___x_5051_, 0, v___x_5058_);
v___x_5060_ = v___x_5051_;
goto v_reusejp_5059_;
}
else
{
lean_object* v_reuseFailAlloc_5061_; 
v_reuseFailAlloc_5061_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5061_, 0, v___x_5058_);
v___x_5060_ = v_reuseFailAlloc_5061_;
goto v_reusejp_5059_;
}
v_reusejp_5059_:
{
return v___x_5060_;
}
}
default: 
{
lean_object* v___x_5062_; lean_object* v___x_5064_; 
v___x_5062_ = ((lean_object*)(l_Std_instMonadLiftBroadcastIO___lam__0___closed__2));
if (v_isShared_5052_ == 0)
{
lean_ctor_set(v___x_5051_, 0, v___x_5062_);
v___x_5064_ = v___x_5051_;
goto v_reusejp_5063_;
}
else
{
lean_object* v_reuseFailAlloc_5065_; 
v_reuseFailAlloc_5065_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5065_, 0, v___x_5062_);
v___x_5064_ = v_reuseFailAlloc_5065_;
goto v_reusejp_5063_;
}
v_reusejp_5063_:
{
return v___x_5064_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_close___redArg___boxed(lean_object* v_ch_5067_, lean_object* v_a_5068_){
_start:
{
lean_object* v_res_5069_; 
v_res_5069_ = l_Std_Broadcast_close___redArg(v_ch_5067_);
return v_res_5069_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_close(lean_object* v_00_u03b1_5070_, lean_object* v_ch_5071_){
_start:
{
lean_object* v___x_5073_; 
v___x_5073_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg(v_ch_5071_);
if (lean_obj_tag(v___x_5073_) == 0)
{
lean_object* v_a_5074_; lean_object* v___x_5076_; uint8_t v_isShared_5077_; uint8_t v_isSharedCheck_5081_; 
v_a_5074_ = lean_ctor_get(v___x_5073_, 0);
v_isSharedCheck_5081_ = !lean_is_exclusive(v___x_5073_);
if (v_isSharedCheck_5081_ == 0)
{
v___x_5076_ = v___x_5073_;
v_isShared_5077_ = v_isSharedCheck_5081_;
goto v_resetjp_5075_;
}
else
{
lean_inc(v_a_5074_);
lean_dec(v___x_5073_);
v___x_5076_ = lean_box(0);
v_isShared_5077_ = v_isSharedCheck_5081_;
goto v_resetjp_5075_;
}
v_resetjp_5075_:
{
lean_object* v___x_5079_; 
if (v_isShared_5077_ == 0)
{
v___x_5079_ = v___x_5076_;
goto v_reusejp_5078_;
}
else
{
lean_object* v_reuseFailAlloc_5080_; 
v_reuseFailAlloc_5080_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5080_, 0, v_a_5074_);
v___x_5079_ = v_reuseFailAlloc_5080_;
goto v_reusejp_5078_;
}
v_reusejp_5078_:
{
return v___x_5079_;
}
}
}
else
{
lean_object* v_a_5082_; lean_object* v___x_5084_; uint8_t v_isShared_5085_; uint8_t v_isSharedCheck_5099_; 
v_a_5082_ = lean_ctor_get(v___x_5073_, 0);
v_isSharedCheck_5099_ = !lean_is_exclusive(v___x_5073_);
if (v_isSharedCheck_5099_ == 0)
{
v___x_5084_ = v___x_5073_;
v_isShared_5085_ = v_isSharedCheck_5099_;
goto v_resetjp_5083_;
}
else
{
lean_inc(v_a_5082_);
lean_dec(v___x_5073_);
v___x_5084_ = lean_box(0);
v_isShared_5085_ = v_isSharedCheck_5099_;
goto v_resetjp_5083_;
}
v_resetjp_5083_:
{
uint8_t v___x_5086_; 
v___x_5086_ = lean_unbox(v_a_5082_);
lean_dec(v_a_5082_);
switch(v___x_5086_)
{
case 0:
{
lean_object* v___x_5087_; lean_object* v___x_5089_; 
v___x_5087_ = ((lean_object*)(l_Std_instMonadLiftBroadcastIO___lam__0___closed__0));
if (v_isShared_5085_ == 0)
{
lean_ctor_set(v___x_5084_, 0, v___x_5087_);
v___x_5089_ = v___x_5084_;
goto v_reusejp_5088_;
}
else
{
lean_object* v_reuseFailAlloc_5090_; 
v_reuseFailAlloc_5090_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5090_, 0, v___x_5087_);
v___x_5089_ = v_reuseFailAlloc_5090_;
goto v_reusejp_5088_;
}
v_reusejp_5088_:
{
return v___x_5089_;
}
}
case 1:
{
lean_object* v___x_5091_; lean_object* v___x_5093_; 
v___x_5091_ = ((lean_object*)(l_Std_instMonadLiftBroadcastIO___lam__0___closed__1));
if (v_isShared_5085_ == 0)
{
lean_ctor_set(v___x_5084_, 0, v___x_5091_);
v___x_5093_ = v___x_5084_;
goto v_reusejp_5092_;
}
else
{
lean_object* v_reuseFailAlloc_5094_; 
v_reuseFailAlloc_5094_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5094_, 0, v___x_5091_);
v___x_5093_ = v_reuseFailAlloc_5094_;
goto v_reusejp_5092_;
}
v_reusejp_5092_:
{
return v___x_5093_;
}
}
default: 
{
lean_object* v___x_5095_; lean_object* v___x_5097_; 
v___x_5095_ = ((lean_object*)(l_Std_instMonadLiftBroadcastIO___lam__0___closed__2));
if (v_isShared_5085_ == 0)
{
lean_ctor_set(v___x_5084_, 0, v___x_5095_);
v___x_5097_ = v___x_5084_;
goto v_reusejp_5096_;
}
else
{
lean_object* v_reuseFailAlloc_5098_; 
v_reuseFailAlloc_5098_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5098_, 0, v___x_5095_);
v___x_5097_ = v_reuseFailAlloc_5098_;
goto v_reusejp_5096_;
}
v_reusejp_5096_:
{
return v___x_5097_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_close___boxed(lean_object* v_00_u03b1_5100_, lean_object* v_ch_5101_, lean_object* v_a_5102_){
_start:
{
lean_object* v_res_5103_; 
v_res_5103_ = l_Std_Broadcast_close(v_00_u03b1_5100_, v_ch_5101_);
return v_res_5103_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_send___redArg___lam__0(lean_object* v_x_5104_){
_start:
{
lean_object* v___y_5107_; 
if (lean_obj_tag(v_x_5104_) == 0)
{
lean_object* v_a_5111_; uint8_t v___x_5112_; 
v_a_5111_ = lean_ctor_get(v_x_5104_, 0);
lean_inc(v_a_5111_);
lean_dec_ref_known(v_x_5104_, 1);
v___x_5112_ = lean_unbox(v_a_5111_);
lean_dec(v_a_5111_);
switch(v___x_5112_)
{
case 0:
{
lean_object* v___x_5113_; 
v___x_5113_ = ((lean_object*)(l_Std_instToStringBroadcastError___lam__0___closed__0));
v___y_5107_ = v___x_5113_;
goto v___jp_5106_;
}
case 1:
{
lean_object* v___x_5114_; 
v___x_5114_ = ((lean_object*)(l_Std_instToStringBroadcastError___lam__0___closed__1));
v___y_5107_ = v___x_5114_;
goto v___jp_5106_;
}
default: 
{
lean_object* v___x_5115_; 
v___x_5115_ = ((lean_object*)(l_Std_instToStringBroadcastError___lam__0___closed__2));
v___y_5107_ = v___x_5115_;
goto v___jp_5106_;
}
}
}
else
{
lean_object* v_a_5116_; lean_object* v___x_5118_; uint8_t v_isShared_5119_; uint8_t v_isSharedCheck_5124_; 
v_a_5116_ = lean_ctor_get(v_x_5104_, 0);
v_isSharedCheck_5124_ = !lean_is_exclusive(v_x_5104_);
if (v_isSharedCheck_5124_ == 0)
{
v___x_5118_ = v_x_5104_;
v_isShared_5119_ = v_isSharedCheck_5124_;
goto v_resetjp_5117_;
}
else
{
lean_inc(v_a_5116_);
lean_dec(v_x_5104_);
v___x_5118_ = lean_box(0);
v_isShared_5119_ = v_isSharedCheck_5124_;
goto v_resetjp_5117_;
}
v_resetjp_5117_:
{
lean_object* v___x_5121_; 
if (v_isShared_5119_ == 0)
{
v___x_5121_ = v___x_5118_;
goto v_reusejp_5120_;
}
else
{
lean_object* v_reuseFailAlloc_5123_; 
v_reuseFailAlloc_5123_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5123_, 0, v_a_5116_);
v___x_5121_ = v_reuseFailAlloc_5123_;
goto v_reusejp_5120_;
}
v_reusejp_5120_:
{
lean_object* v___x_5122_; 
v___x_5122_ = lean_task_pure(v___x_5121_);
return v___x_5122_;
}
}
}
v___jp_5106_:
{
lean_object* v___x_5108_; lean_object* v___x_5109_; lean_object* v___x_5110_; 
lean_inc_ref(v___y_5107_);
v___x_5108_ = lean_mk_io_user_error(v___y_5107_);
v___x_5109_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5109_, 0, v___x_5108_);
v___x_5110_ = lean_task_pure(v___x_5109_);
return v___x_5110_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_send___redArg___lam__0___boxed(lean_object* v_x_5125_, lean_object* v___y_5126_){
_start:
{
lean_object* v_res_5127_; 
v_res_5127_ = l_Std_Broadcast_send___redArg___lam__0(v_x_5125_);
return v_res_5127_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_send___redArg(lean_object* v_ch_5129_, lean_object* v_v_5130_){
_start:
{
lean_object* v___f_5132_; lean_object* v___x_5133_; lean_object* v___x_5134_; uint8_t v___x_5135_; lean_object* v___x_5136_; 
v___f_5132_ = ((lean_object*)(l_Std_Broadcast_send___redArg___closed__0));
v___x_5133_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg(v_ch_5129_, v_v_5130_);
v___x_5134_ = lean_unsigned_to_nat(0u);
v___x_5135_ = 1;
v___x_5136_ = lean_io_bind_task(v___x_5133_, v___f_5132_, v___x_5134_, v___x_5135_);
return v___x_5136_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_send___redArg___boxed(lean_object* v_ch_5137_, lean_object* v_v_5138_, lean_object* v_a_5139_){
_start:
{
lean_object* v_res_5140_; 
v_res_5140_ = l_Std_Broadcast_send___redArg(v_ch_5137_, v_v_5138_);
return v_res_5140_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_send(lean_object* v_00_u03b1_5141_, lean_object* v_ch_5142_, lean_object* v_v_5143_){
_start:
{
lean_object* v___f_5145_; lean_object* v___x_5146_; lean_object* v___x_5147_; uint8_t v___x_5148_; lean_object* v___x_5149_; 
v___f_5145_ = ((lean_object*)(l_Std_Broadcast_send___redArg___closed__0));
v___x_5146_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg(v_ch_5142_, v_v_5143_);
v___x_5147_ = lean_unsigned_to_nat(0u);
v___x_5148_ = 1;
v___x_5149_ = lean_io_bind_task(v___x_5146_, v___f_5145_, v___x_5147_, v___x_5148_);
return v___x_5149_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_send___boxed(lean_object* v_00_u03b1_5150_, lean_object* v_ch_5151_, lean_object* v_v_5152_, lean_object* v_a_5153_){
_start:
{
lean_object* v_res_5154_; 
v_res_5154_ = l_Std_Broadcast_send(v_00_u03b1_5150_, v_ch_5151_, v_v_5152_);
return v_res_5154_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_tryRecv___redArg(lean_object* v_ch_5155_){
_start:
{
lean_object* v___x_5157_; 
v___x_5157_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg(v_ch_5155_);
return v___x_5157_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_tryRecv___redArg___boxed(lean_object* v_ch_5158_, lean_object* v_a_5159_){
_start:
{
lean_object* v_res_5160_; 
v_res_5160_ = l_Std_Broadcast_Receiver_tryRecv___redArg(v_ch_5158_);
return v_res_5160_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_tryRecv(lean_object* v_00_u03b1_5161_, lean_object* v_ch_5162_){
_start:
{
lean_object* v___x_5164_; 
v___x_5164_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg(v_ch_5162_);
return v___x_5164_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_tryRecv___boxed(lean_object* v_00_u03b1_5165_, lean_object* v_ch_5166_, lean_object* v_a_5167_){
_start:
{
lean_object* v_res_5168_; 
v_res_5168_ = l_Std_Broadcast_Receiver_tryRecv(v_00_u03b1_5165_, v_ch_5166_);
return v_res_5168_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_recv___redArg(lean_object* v_ch_5169_){
_start:
{
lean_object* v___x_5171_; 
v___x_5171_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg(v_ch_5169_);
return v___x_5171_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_recv___redArg___boxed(lean_object* v_ch_5172_, lean_object* v_a_5173_){
_start:
{
lean_object* v_res_5174_; 
v_res_5174_ = l_Std_Broadcast_Receiver_recv___redArg(v_ch_5172_);
return v_res_5174_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_recv(lean_object* v_00_u03b1_5175_, lean_object* v_inst_5176_, lean_object* v_ch_5177_){
_start:
{
lean_object* v___x_5179_; 
v___x_5179_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg(v_ch_5177_);
return v___x_5179_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_recv___boxed(lean_object* v_00_u03b1_5180_, lean_object* v_inst_5181_, lean_object* v_ch_5182_, lean_object* v_a_5183_){
_start:
{
lean_object* v_res_5184_; 
v_res_5184_ = l_Std_Broadcast_Receiver_recv(v_00_u03b1_5180_, v_inst_5181_, v_ch_5182_);
lean_dec(v_inst_5181_);
return v_res_5184_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_recvSelector___redArg(lean_object* v_ch_5185_){
_start:
{
lean_object* v___x_5186_; 
v___x_5186_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg(v_ch_5185_);
return v___x_5186_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_recvSelector(lean_object* v_00_u03b1_5187_, lean_object* v_inst_5188_, lean_object* v_ch_5189_){
_start:
{
lean_object* v___x_5190_; 
v___x_5190_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg(v_ch_5189_);
return v___x_5190_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_recvSelector___boxed(lean_object* v_00_u03b1_5191_, lean_object* v_inst_5192_, lean_object* v_ch_5193_){
_start:
{
lean_object* v_res_5194_; 
v_res_5194_ = l_Std_Broadcast_Receiver_recvSelector(v_00_u03b1_5191_, v_inst_5192_, v_ch_5193_);
lean_dec(v_inst_5192_);
return v_res_5194_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_unsubscribe___redArg(lean_object* v_ch_5195_){
_start:
{
lean_object* v___x_5197_; 
v___x_5197_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg(v_ch_5195_);
return v___x_5197_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_unsubscribe___redArg___boxed(lean_object* v_ch_5198_, lean_object* v_a_5199_){
_start:
{
lean_object* v_res_5200_; 
v_res_5200_ = l_Std_Broadcast_Receiver_unsubscribe___redArg(v_ch_5198_);
return v_res_5200_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_unsubscribe(lean_object* v_00_u03b1_5201_, lean_object* v_ch_5202_){
_start:
{
lean_object* v___x_5204_; 
v___x_5204_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg(v_ch_5202_);
return v___x_5204_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_unsubscribe___boxed(lean_object* v_00_u03b1_5205_, lean_object* v_ch_5206_, lean_object* v_a_5207_){
_start:
{
lean_object* v_res_5208_; 
v_res_5208_ = l_Std_Broadcast_Receiver_unsubscribe(v_00_u03b1_5205_, v_ch_5206_);
return v_res_5208_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_forAsync___redArg(lean_object* v_f_5209_, lean_object* v_ch_5210_, lean_object* v_prio_5211_){
_start:
{
lean_object* v___x_5213_; 
v___x_5213_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg(v_f_5209_, v_ch_5210_, v_prio_5211_);
return v___x_5213_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_forAsync___redArg___boxed(lean_object* v_f_5214_, lean_object* v_ch_5215_, lean_object* v_prio_5216_, lean_object* v_a_5217_){
_start:
{
lean_object* v_res_5218_; 
v_res_5218_ = l_Std_Broadcast_Receiver_forAsync___redArg(v_f_5214_, v_ch_5215_, v_prio_5216_);
return v_res_5218_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_forAsync(lean_object* v_00_u03b1_5219_, lean_object* v_f_5220_, lean_object* v_ch_5221_, lean_object* v_prio_5222_){
_start:
{
lean_object* v___x_5224_; 
v___x_5224_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg(v_f_5220_, v_ch_5221_, v_prio_5222_);
return v___x_5224_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_forAsync___boxed(lean_object* v_00_u03b1_5225_, lean_object* v_f_5226_, lean_object* v_ch_5227_, lean_object* v_prio_5228_, lean_object* v_a_5229_){
_start:
{
lean_object* v_res_5230_; 
v_res_5230_ = l_Std_Broadcast_Receiver_forAsync(v_00_u03b1_5225_, v_f_5226_, v_ch_5227_, v_prio_5228_);
return v_res_5230_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___redArg(){
_start:
{
lean_object* v___x_5237_; 
v___x_5237_ = ((lean_object*)(l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___redArg___closed__2));
return v___x_5237_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___redArg___boxed(lean_object* v___dummy_5238_){
_start:
{
lean_object* v_res_5239_; 
v_res_5239_ = l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___redArg();
return v_res_5239_;
}
}
static lean_object* _init_l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___closed__0(void){
_start:
{
lean_object* v___x_5240_; 
v___x_5240_ = l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___redArg();
return v___x_5240_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited(lean_object* v_00_u03b1_5241_, lean_object* v_inst_5242_){
_start:
{
lean_object* v___x_5243_; 
v___x_5243_ = lean_obj_once(&l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___closed__0, &l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___closed__0_once, _init_l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___closed__0);
return v___x_5243_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___boxed(lean_object* v_00_u03b1_5244_, lean_object* v_inst_5245_){
_start:
{
lean_object* v_res_5246_; 
v_res_5246_ = l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited(v_00_u03b1_5244_, v_inst_5245_);
lean_dec(v_inst_5245_);
return v_res_5246_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__0(lean_object* v_a_5247_){
_start:
{
lean_object* v___x_5248_; 
v___x_5248_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5248_, 0, v_a_5247_);
return v___x_5248_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__1(lean_object* v___f_5249_, lean_object* v_x_5250_){
_start:
{
if (lean_obj_tag(v_x_5250_) == 0)
{
lean_object* v_a_5252_; lean_object* v___x_5254_; uint8_t v_isShared_5255_; uint8_t v_isSharedCheck_5260_; 
lean_dec_ref(v___f_5249_);
v_a_5252_ = lean_ctor_get(v_x_5250_, 0);
v_isSharedCheck_5260_ = !lean_is_exclusive(v_x_5250_);
if (v_isSharedCheck_5260_ == 0)
{
v___x_5254_ = v_x_5250_;
v_isShared_5255_ = v_isSharedCheck_5260_;
goto v_resetjp_5253_;
}
else
{
lean_inc(v_a_5252_);
lean_dec(v_x_5250_);
v___x_5254_ = lean_box(0);
v_isShared_5255_ = v_isSharedCheck_5260_;
goto v_resetjp_5253_;
}
v_resetjp_5253_:
{
lean_object* v___x_5257_; 
if (v_isShared_5255_ == 0)
{
v___x_5257_ = v___x_5254_;
goto v_reusejp_5256_;
}
else
{
lean_object* v_reuseFailAlloc_5259_; 
v_reuseFailAlloc_5259_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5259_, 0, v_a_5252_);
v___x_5257_ = v_reuseFailAlloc_5259_;
goto v_reusejp_5256_;
}
v_reusejp_5256_:
{
lean_object* v___x_5258_; 
v___x_5258_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5258_, 0, v___x_5257_);
return v___x_5258_;
}
}
}
else
{
lean_object* v_a_5261_; 
v_a_5261_ = lean_ctor_get(v_x_5250_, 0);
lean_inc(v_a_5261_);
lean_dec_ref_known(v_x_5250_, 1);
if (lean_obj_tag(v_a_5261_) == 0)
{
lean_object* v_a_5262_; lean_object* v___x_5264_; uint8_t v_isShared_5265_; uint8_t v_isSharedCheck_5270_; 
lean_dec_ref(v___f_5249_);
v_a_5262_ = lean_ctor_get(v_a_5261_, 0);
v_isSharedCheck_5270_ = !lean_is_exclusive(v_a_5261_);
if (v_isSharedCheck_5270_ == 0)
{
v___x_5264_ = v_a_5261_;
v_isShared_5265_ = v_isSharedCheck_5270_;
goto v_resetjp_5263_;
}
else
{
lean_inc(v_a_5262_);
lean_dec(v_a_5261_);
v___x_5264_ = lean_box(0);
v_isShared_5265_ = v_isSharedCheck_5270_;
goto v_resetjp_5263_;
}
v_resetjp_5263_:
{
lean_object* v___x_5267_; 
if (v_isShared_5265_ == 0)
{
v___x_5267_ = v___x_5264_;
goto v_reusejp_5266_;
}
else
{
lean_object* v_reuseFailAlloc_5269_; 
v_reuseFailAlloc_5269_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5269_, 0, v_a_5262_);
v___x_5267_ = v_reuseFailAlloc_5269_;
goto v_reusejp_5266_;
}
v_reusejp_5266_:
{
lean_object* v___x_5268_; 
v___x_5268_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5268_, 0, v___x_5267_);
return v___x_5268_;
}
}
}
else
{
lean_object* v_a_5271_; lean_object* v___x_5272_; uint8_t v___x_5273_; lean_object* v___x_5274_; lean_object* v___x_5275_; 
v_a_5271_ = lean_ctor_get(v_a_5261_, 0);
lean_inc(v_a_5271_);
lean_dec_ref_known(v_a_5261_, 1);
v___x_5272_ = lean_unsigned_to_nat(0u);
v___x_5273_ = 1;
v___x_5274_ = lean_task_map(v___f_5249_, v_a_5271_, v___x_5272_, v___x_5273_);
v___x_5275_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5275_, 0, v___x_5274_);
return v___x_5275_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__1___boxed(lean_object* v___f_5276_, lean_object* v_x_5277_, lean_object* v___y_5278_){
_start:
{
lean_object* v_res_5279_; 
v_res_5279_ = l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__1(v___f_5276_, v_x_5277_);
return v_res_5279_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__2(lean_object* v___f_5280_, lean_object* v_receiver_5281_){
_start:
{
lean_object* v___x_5283_; uint8_t v___x_5284_; lean_object* v___x_5285_; lean_object* v___x_5286_; lean_object* v___x_5287_; lean_object* v___x_5288_; lean_object* v___x_5289_; 
v___x_5283_ = lean_unsigned_to_nat(0u);
v___x_5284_ = 0;
v___x_5285_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg(v_receiver_5281_);
v___x_5286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5286_, 0, v___x_5285_);
v___x_5287_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5287_, 0, v___x_5286_);
v___x_5288_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5288_, 0, v___x_5287_);
v___x_5289_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5283_, v___x_5284_, v___x_5288_, v___f_5280_);
return v___x_5289_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__2___boxed(lean_object* v___f_5290_, lean_object* v_receiver_5291_, lean_object* v___y_5292_){
_start:
{
lean_object* v_res_5293_; 
v_res_5293_ = l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__2(v___f_5290_, v_receiver_5291_);
return v_res_5293_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg(){
_start:
{
lean_object* v___f_5300_; 
v___f_5300_ = ((lean_object*)(l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___closed__2));
return v___f_5300_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___boxed(lean_object* v___dummy_5301_){
_start:
{
lean_object* v_res_5302_; 
v_res_5302_ = l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg();
return v_res_5302_;
}
}
static lean_object* _init_l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___closed__0(void){
_start:
{
lean_object* v___x_5303_; 
v___x_5303_ = l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg();
return v___x_5303_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited(lean_object* v_00_u03b1_5304_, lean_object* v_inst_5305_){
_start:
{
lean_object* v___x_5306_; 
v___x_5306_ = lean_obj_once(&l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___closed__0, &l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___closed__0_once, _init_l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___closed__0);
return v___x_5306_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___boxed(lean_object* v_00_u03b1_5307_, lean_object* v_inst_5308_){
_start:
{
lean_object* v_res_5309_; 
v_res_5309_ = l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited(v_00_u03b1_5307_, v_inst_5308_);
lean_dec(v_inst_5308_);
return v_res_5309_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__0(lean_object* v_x_5314_){
_start:
{
if (lean_obj_tag(v_x_5314_) == 0)
{
lean_object* v_a_5316_; lean_object* v___x_5318_; uint8_t v_isShared_5319_; uint8_t v_isSharedCheck_5324_; 
v_a_5316_ = lean_ctor_get(v_x_5314_, 0);
v_isSharedCheck_5324_ = !lean_is_exclusive(v_x_5314_);
if (v_isSharedCheck_5324_ == 0)
{
v___x_5318_ = v_x_5314_;
v_isShared_5319_ = v_isSharedCheck_5324_;
goto v_resetjp_5317_;
}
else
{
lean_inc(v_a_5316_);
lean_dec(v_x_5314_);
v___x_5318_ = lean_box(0);
v_isShared_5319_ = v_isSharedCheck_5324_;
goto v_resetjp_5317_;
}
v_resetjp_5317_:
{
lean_object* v___x_5321_; 
if (v_isShared_5319_ == 0)
{
v___x_5321_ = v___x_5318_;
goto v_reusejp_5320_;
}
else
{
lean_object* v_reuseFailAlloc_5323_; 
v_reuseFailAlloc_5323_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5323_, 0, v_a_5316_);
v___x_5321_ = v_reuseFailAlloc_5323_;
goto v_reusejp_5320_;
}
v_reusejp_5320_:
{
lean_object* v___x_5322_; 
v___x_5322_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5322_, 0, v___x_5321_);
return v___x_5322_;
}
}
}
else
{
lean_object* v_a_5325_; lean_object* v___x_5326_; lean_object* v___x_5327_; uint8_t v___x_5328_; lean_object* v___x_5329_; lean_object* v___x_5330_; 
v_a_5325_ = lean_ctor_get(v_x_5314_, 0);
lean_inc(v_a_5325_);
lean_dec_ref_known(v_x_5314_, 1);
v___x_5326_ = ((lean_object*)(l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__0___closed__1));
v___x_5327_ = lean_unsigned_to_nat(0u);
v___x_5328_ = 0;
v___x_5329_ = lean_task_map(v___x_5326_, v_a_5325_, v___x_5327_, v___x_5328_);
v___x_5330_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5330_, 0, v___x_5329_);
return v___x_5330_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__0___boxed(lean_object* v_x_5331_, lean_object* v___y_5332_){
_start:
{
lean_object* v_res_5333_; 
v_res_5333_ = l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__0(v_x_5331_);
return v_res_5333_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__2(lean_object* v___f_5334_, lean_object* v___f_5335_, lean_object* v_receiver_5336_, lean_object* v_x_5337_){
_start:
{
lean_object* v___x_5339_; uint8_t v___x_5340_; lean_object* v___x_5341_; uint8_t v___x_5342_; lean_object* v___x_5343_; lean_object* v___x_5344_; lean_object* v___x_5345_; lean_object* v___x_5346_; 
v___x_5339_ = lean_unsigned_to_nat(0u);
v___x_5340_ = 0;
v___x_5341_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg(v_receiver_5336_, v_x_5337_);
v___x_5342_ = 1;
v___x_5343_ = lean_io_bind_task(v___x_5341_, v___f_5334_, v___x_5339_, v___x_5342_);
v___x_5344_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5344_, 0, v___x_5343_);
v___x_5345_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5345_, 0, v___x_5344_);
v___x_5346_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5339_, v___x_5340_, v___x_5345_, v___f_5335_);
return v___x_5346_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__2___boxed(lean_object* v___f_5347_, lean_object* v___f_5348_, lean_object* v_receiver_5349_, lean_object* v_x_5350_, lean_object* v___y_5351_){
_start:
{
lean_object* v_res_5352_; 
v_res_5352_ = l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__2(v___f_5347_, v___f_5348_, v_receiver_5349_, v_x_5350_);
return v_res_5352_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__1(lean_object* v_x_5353_){
_start:
{
lean_object* v___x_5355_; 
v___x_5355_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___closed__1));
return v___x_5355_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__1___boxed(lean_object* v_x_5356_, lean_object* v___y_5357_){
_start:
{
lean_object* v_res_5358_; 
v_res_5358_ = l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__1(v_x_5356_);
lean_dec_ref(v_x_5356_);
return v_res_5358_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__3(lean_object* v___f_5359_, lean_object* v_socket_5360_, lean_object* v_x_5361_, lean_object* v___y_5362_){
_start:
{
lean_object* v___x_5364_; 
v___x_5364_ = lean_apply_3(v___f_5359_, v_socket_5360_, v___y_5362_, lean_box(0));
return v___x_5364_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__3___boxed(lean_object* v___f_5365_, lean_object* v_socket_5366_, lean_object* v_x_5367_, lean_object* v___y_5368_, lean_object* v___y_5369_){
_start:
{
lean_object* v_res_5370_; 
v_res_5370_ = l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__3(v___f_5365_, v_socket_5366_, v_x_5367_, v___y_5368_);
return v_res_5370_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__4(lean_object* v___f_5371_, lean_object* v___x_5372_, lean_object* v_socket_5373_, lean_object* v_data_5374_){
_start:
{
lean_object* v___x_5376_; lean_object* v___x_5377_; lean_object* v___x_5378_; uint8_t v___x_5379_; 
v___x_5376_ = lean_unsigned_to_nat(0u);
v___x_5377_ = lean_array_get_size(v_data_5374_);
v___x_5378_ = lean_box(0);
v___x_5379_ = lean_nat_dec_lt(v___x_5376_, v___x_5377_);
if (v___x_5379_ == 0)
{
lean_object* v___x_5380_; 
lean_dec_ref(v_data_5374_);
lean_dec_ref(v_socket_5373_);
lean_dec_ref(v___x_5372_);
lean_dec_ref(v___f_5371_);
v___x_5380_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___closed__1));
return v___x_5380_;
}
else
{
lean_object* v___f_5381_; size_t v___x_5382_; size_t v___x_5383_; lean_object* v___x_869__overap_5384_; lean_object* v___x_5385_; 
v___f_5381_ = lean_alloc_closure((void*)(l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__3___boxed), 5, 2);
lean_closure_set(v___f_5381_, 0, v___f_5371_);
lean_closure_set(v___f_5381_, 1, v_socket_5373_);
v___x_5382_ = ((size_t)0ULL);
v___x_5383_ = lean_usize_of_nat(v___x_5377_);
v___x_869__overap_5384_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_5372_, v___f_5381_, v_data_5374_, v___x_5382_, v___x_5383_, v___x_5378_);
v___x_5385_ = lean_apply_1(v___x_869__overap_5384_, lean_box(0));
return v___x_5385_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__4___boxed(lean_object* v___f_5386_, lean_object* v___x_5387_, lean_object* v_socket_5388_, lean_object* v_data_5389_, lean_object* v___y_5390_){
_start:
{
lean_object* v_res_5391_; 
v_res_5391_ = l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__4(v___f_5386_, v___x_5387_, v_socket_5388_, v_data_5389_);
return v_res_5391_;
}
}
static lean_object* _init_l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__3(void){
_start:
{
lean_object* v___x_5397_; 
v___x_5397_ = l_Std_Async_EAsync_instMonad___redArg();
return v___x_5397_;
}
}
static lean_object* _init_l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__4(void){
_start:
{
lean_object* v___x_5398_; lean_object* v___f_5399_; lean_object* v___f_5400_; 
v___x_5398_ = lean_obj_once(&l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__3, &l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__3_once, _init_l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__3);
v___f_5399_ = ((lean_object*)(l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__1));
v___f_5400_ = lean_alloc_closure((void*)(l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__4___boxed), 5, 2);
lean_closure_set(v___f_5400_, 0, v___f_5399_);
lean_closure_set(v___f_5400_, 1, v___x_5398_);
return v___f_5400_;
}
}
static lean_object* _init_l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__5(void){
_start:
{
lean_object* v___f_5401_; lean_object* v___f_5402_; lean_object* v___f_5403_; lean_object* v___x_5404_; 
v___f_5401_ = ((lean_object*)(l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__2));
v___f_5402_ = lean_obj_once(&l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__4, &l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__4_once, _init_l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__4);
v___f_5403_ = ((lean_object*)(l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__1));
v___x_5404_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5404_, 0, v___f_5403_);
lean_ctor_set(v___x_5404_, 1, v___f_5402_);
lean_ctor_set(v___x_5404_, 2, v___f_5401_);
return v___x_5404_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg(){
_start:
{
lean_object* v___x_5406_; 
v___x_5406_ = lean_obj_once(&l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__5, &l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__5_once, _init_l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__5);
return v___x_5406_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___boxed(lean_object* v___dummy_5407_){
_start:
{
lean_object* v_res_5408_; 
v_res_5408_ = l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg();
return v_res_5408_;
}
}
static lean_object* _init_l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___closed__0(void){
_start:
{
lean_object* v___x_5409_; 
v___x_5409_ = l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg();
return v___x_5409_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited(lean_object* v_00_u03b1_5410_, lean_object* v_inst_5411_){
_start:
{
lean_object* v___x_5412_; 
v___x_5412_ = lean_obj_once(&l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___closed__0, &l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___closed__0_once, _init_l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___closed__0);
return v___x_5412_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___boxed(lean_object* v_00_u03b1_5413_, lean_object* v_inst_5414_){
_start:
{
lean_object* v_res_5415_; 
v_res_5415_ = l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited(v_00_u03b1_5413_, v_inst_5414_);
lean_dec(v_inst_5414_);
return v_res_5415_;
}
}
static lean_object* _init_l_Std_Broadcast_Sync_new___auto__3(void){
_start:
{
lean_object* v___x_5416_; 
v___x_5416_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__26, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__26_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__26);
return v___x_5416_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_new___redArg(lean_object* v_capacity_5417_){
_start:
{
lean_object* v___x_5419_; 
v___x_5419_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg(v_capacity_5417_);
return v___x_5419_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_new___redArg___boxed(lean_object* v_capacity_5420_, lean_object* v_a_5421_){
_start:
{
lean_object* v_res_5422_; 
v_res_5422_ = l_Std_Broadcast_Sync_new___redArg(v_capacity_5420_);
return v_res_5422_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_new(lean_object* v_00_u03b1_5423_, lean_object* v_capacity_5424_, lean_object* v_h_5425_){
_start:
{
lean_object* v___x_5427_; 
v___x_5427_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg(v_capacity_5424_);
return v___x_5427_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_new___boxed(lean_object* v_00_u03b1_5428_, lean_object* v_capacity_5429_, lean_object* v_h_5430_, lean_object* v_a_5431_){
_start:
{
lean_object* v_res_5432_; 
v_res_5432_ = l_Std_Broadcast_Sync_new(v_00_u03b1_5428_, v_capacity_5429_, v_h_5430_);
return v_res_5432_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_trySend___redArg(lean_object* v_ch_5433_, lean_object* v_v_5434_){
_start:
{
lean_object* v___x_5436_; 
v___x_5436_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg(v_ch_5433_, v_v_5434_);
return v___x_5436_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_trySend___redArg___boxed(lean_object* v_ch_5437_, lean_object* v_v_5438_, lean_object* v_a_5439_){
_start:
{
lean_object* v_res_5440_; 
v_res_5440_ = l_Std_Broadcast_Sync_trySend___redArg(v_ch_5437_, v_v_5438_);
return v_res_5440_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_trySend(lean_object* v_00_u03b1_5441_, lean_object* v_ch_5442_, lean_object* v_v_5443_){
_start:
{
lean_object* v___x_5445_; 
v___x_5445_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg(v_ch_5442_, v_v_5443_);
return v___x_5445_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_trySend___boxed(lean_object* v_00_u03b1_5446_, lean_object* v_ch_5447_, lean_object* v_v_5448_, lean_object* v_a_5449_){
_start:
{
lean_object* v_res_5450_; 
v_res_5450_ = l_Std_Broadcast_Sync_trySend(v_00_u03b1_5446_, v_ch_5447_, v_v_5448_);
return v_res_5450_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_send___redArg(lean_object* v_ch_5452_, lean_object* v_v_5453_){
_start:
{
lean_object* v___f_5455_; lean_object* v___x_5456_; lean_object* v___x_5457_; lean_object* v___x_5458_; uint8_t v___x_5459_; lean_object* v___x_5460_; lean_object* v___x_5461_; lean_object* v___x_5462_; 
v___f_5455_ = ((lean_object*)(l_Std_Broadcast_send___redArg___closed__0));
v___x_5456_ = ((lean_object*)(l_Std_Broadcast_Sync_send___redArg___closed__0));
v___x_5457_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg(v_ch_5452_, v_v_5453_);
v___x_5458_ = lean_unsigned_to_nat(0u);
v___x_5459_ = 1;
v___x_5460_ = lean_io_bind_task(v___x_5457_, v___f_5455_, v___x_5458_, v___x_5459_);
v___x_5461_ = lean_io_wait(v___x_5460_);
v___x_5462_ = l_IO_ofExcept___redArg(v___x_5456_, v___x_5461_);
return v___x_5462_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_send___redArg___boxed(lean_object* v_ch_5463_, lean_object* v_v_5464_, lean_object* v_a_5465_){
_start:
{
lean_object* v_res_5466_; 
v_res_5466_ = l_Std_Broadcast_Sync_send___redArg(v_ch_5463_, v_v_5464_);
return v_res_5466_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_send(lean_object* v_00_u03b1_5467_, lean_object* v_ch_5468_, lean_object* v_v_5469_){
_start:
{
lean_object* v___f_5471_; lean_object* v___x_5472_; lean_object* v___x_5473_; lean_object* v___x_5474_; uint8_t v___x_5475_; lean_object* v___x_5476_; lean_object* v___x_5477_; lean_object* v___x_5478_; 
v___f_5471_ = ((lean_object*)(l_Std_Broadcast_send___redArg___closed__0));
v___x_5472_ = ((lean_object*)(l_Std_Broadcast_Sync_send___redArg___closed__0));
v___x_5473_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg(v_ch_5468_, v_v_5469_);
v___x_5474_ = lean_unsigned_to_nat(0u);
v___x_5475_ = 1;
v___x_5476_ = lean_io_bind_task(v___x_5473_, v___f_5471_, v___x_5474_, v___x_5475_);
v___x_5477_ = lean_io_wait(v___x_5476_);
v___x_5478_ = l_IO_ofExcept___redArg(v___x_5472_, v___x_5477_);
return v___x_5478_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_send___boxed(lean_object* v_00_u03b1_5479_, lean_object* v_ch_5480_, lean_object* v_v_5481_, lean_object* v_a_5482_){
_start:
{
lean_object* v_res_5483_; 
v_res_5483_ = l_Std_Broadcast_Sync_send(v_00_u03b1_5479_, v_ch_5480_, v_v_5481_);
return v_res_5483_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_tryRecv___redArg(lean_object* v_ch_5484_){
_start:
{
lean_object* v___x_5486_; 
v___x_5486_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg(v_ch_5484_);
return v___x_5486_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_tryRecv___redArg___boxed(lean_object* v_ch_5487_, lean_object* v_a_5488_){
_start:
{
lean_object* v_res_5489_; 
v_res_5489_ = l_Std_Broadcast_Sync_Receiver_tryRecv___redArg(v_ch_5487_);
return v_res_5489_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_tryRecv(lean_object* v_00_u03b1_5490_, lean_object* v_ch_5491_){
_start:
{
lean_object* v___x_5493_; 
v___x_5493_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg(v_ch_5491_);
return v___x_5493_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_tryRecv___boxed(lean_object* v_00_u03b1_5494_, lean_object* v_ch_5495_, lean_object* v_a_5496_){
_start:
{
lean_object* v_res_5497_; 
v_res_5497_ = l_Std_Broadcast_Sync_Receiver_tryRecv(v_00_u03b1_5494_, v_ch_5495_);
return v_res_5497_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_recv___redArg(lean_object* v_ch_5498_){
_start:
{
lean_object* v___x_5500_; lean_object* v___x_5501_; 
v___x_5500_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg(v_ch_5498_);
v___x_5501_ = lean_io_wait(v___x_5500_);
return v___x_5501_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_recv___redArg___boxed(lean_object* v_ch_5502_, lean_object* v_a_5503_){
_start:
{
lean_object* v_res_5504_; 
v_res_5504_ = l_Std_Broadcast_Sync_Receiver_recv___redArg(v_ch_5502_);
return v_res_5504_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_recv(lean_object* v_00_u03b1_5505_, lean_object* v_inst_5506_, lean_object* v_ch_5507_){
_start:
{
lean_object* v___x_5509_; 
v___x_5509_ = l_Std_Broadcast_Sync_Receiver_recv___redArg(v_ch_5507_);
return v___x_5509_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_recv___boxed(lean_object* v_00_u03b1_5510_, lean_object* v_inst_5511_, lean_object* v_ch_5512_, lean_object* v_a_5513_){
_start:
{
lean_object* v_res_5514_; 
v_res_5514_ = l_Std_Broadcast_Sync_Receiver_recv(v_00_u03b1_5510_, v_inst_5511_, v_ch_5512_);
lean_dec(v_inst_5511_);
return v_res_5514_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_forIn___redArg___lam__1(lean_object* v_toPure_5515_, lean_object* v_b_5516_, lean_object* v_f_5517_, lean_object* v_toBind_5518_, lean_object* v___f_5519_, lean_object* v_a_5520_){
_start:
{
if (lean_obj_tag(v_a_5520_) == 0)
{
lean_object* v___x_5521_; 
lean_dec(v___f_5519_);
lean_dec(v_toBind_5518_);
lean_dec(v_f_5517_);
v___x_5521_ = lean_apply_2(v_toPure_5515_, lean_box(0), v_b_5516_);
return v___x_5521_;
}
else
{
lean_object* v_val_5522_; lean_object* v___x_5523_; lean_object* v___x_5524_; 
lean_dec(v_toPure_5515_);
v_val_5522_ = lean_ctor_get(v_a_5520_, 0);
lean_inc(v_val_5522_);
lean_dec_ref_known(v_a_5520_, 1);
v___x_5523_ = lean_apply_2(v_f_5517_, v_val_5522_, v_b_5516_);
v___x_5524_ = lean_apply_4(v_toBind_5518_, lean_box(0), lean_box(0), v___x_5523_, v___f_5519_);
return v___x_5524_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_forIn___redArg(lean_object* v_inst_5525_, lean_object* v_inst_5526_, lean_object* v_inst_5527_, lean_object* v_ch_5528_, lean_object* v_f_5529_, lean_object* v_b_5530_){
_start:
{
lean_object* v_toApplicative_5531_; lean_object* v_toBind_5532_; lean_object* v_toPure_5533_; lean_object* v___x_5534_; lean_object* v___x_5535_; lean_object* v___f_5536_; lean_object* v___f_5537_; lean_object* v___x_5538_; 
v_toApplicative_5531_ = lean_ctor_get(v_inst_5526_, 0);
v_toBind_5532_ = lean_ctor_get(v_inst_5526_, 1);
lean_inc_n(v_toBind_5532_, 2);
v_toPure_5533_ = lean_ctor_get(v_toApplicative_5531_, 1);
lean_inc_n(v_toPure_5533_, 2);
lean_inc_ref(v_ch_5528_);
lean_inc(v_inst_5525_);
v___x_5534_ = lean_alloc_closure((void*)(l_Std_Broadcast_Sync_Receiver_recv___boxed), 4, 3);
lean_closure_set(v___x_5534_, 0, lean_box(0));
lean_closure_set(v___x_5534_, 1, v_inst_5525_);
lean_closure_set(v___x_5534_, 2, v_ch_5528_);
lean_inc(v_inst_5527_);
v___x_5535_ = lean_apply_2(v_inst_5527_, lean_box(0), v___x_5534_);
lean_inc(v_f_5529_);
v___f_5536_ = lean_alloc_closure((void*)(l_Std_Broadcast_Sync_Receiver_forIn___redArg___lam__0), 7, 6);
lean_closure_set(v___f_5536_, 0, v_toPure_5533_);
lean_closure_set(v___f_5536_, 1, v_inst_5525_);
lean_closure_set(v___f_5536_, 2, v_inst_5526_);
lean_closure_set(v___f_5536_, 3, v_inst_5527_);
lean_closure_set(v___f_5536_, 4, v_ch_5528_);
lean_closure_set(v___f_5536_, 5, v_f_5529_);
v___f_5537_ = lean_alloc_closure((void*)(l_Std_Broadcast_Sync_Receiver_forIn___redArg___lam__1), 6, 5);
lean_closure_set(v___f_5537_, 0, v_toPure_5533_);
lean_closure_set(v___f_5537_, 1, v_b_5530_);
lean_closure_set(v___f_5537_, 2, v_f_5529_);
lean_closure_set(v___f_5537_, 3, v_toBind_5532_);
lean_closure_set(v___f_5537_, 4, v___f_5536_);
v___x_5538_ = lean_apply_4(v_toBind_5532_, lean_box(0), lean_box(0), v___x_5535_, v___f_5537_);
return v___x_5538_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_forIn___redArg___lam__0(lean_object* v_toPure_5539_, lean_object* v_inst_5540_, lean_object* v_inst_5541_, lean_object* v_inst_5542_, lean_object* v_ch_5543_, lean_object* v_f_5544_, lean_object* v_____do__lift_5545_){
_start:
{
if (lean_obj_tag(v_____do__lift_5545_) == 0)
{
lean_object* v_a_5546_; lean_object* v___x_5547_; 
lean_dec(v_f_5544_);
lean_dec_ref(v_ch_5543_);
lean_dec(v_inst_5542_);
lean_dec_ref(v_inst_5541_);
lean_dec(v_inst_5540_);
v_a_5546_ = lean_ctor_get(v_____do__lift_5545_, 0);
lean_inc(v_a_5546_);
lean_dec_ref_known(v_____do__lift_5545_, 1);
v___x_5547_ = lean_apply_2(v_toPure_5539_, lean_box(0), v_a_5546_);
return v___x_5547_;
}
else
{
lean_object* v_a_5548_; lean_object* v___x_5549_; 
lean_dec(v_toPure_5539_);
v_a_5548_ = lean_ctor_get(v_____do__lift_5545_, 0);
lean_inc(v_a_5548_);
lean_dec_ref_known(v_____do__lift_5545_, 1);
v___x_5549_ = l_Std_Broadcast_Sync_Receiver_forIn___redArg(v_inst_5540_, v_inst_5541_, v_inst_5542_, v_ch_5543_, v_f_5544_, v_a_5548_);
return v___x_5549_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_forIn(lean_object* v_00_u03b1_5550_, lean_object* v_m_5551_, lean_object* v_00_u03b2_5552_, lean_object* v_inst_5553_, lean_object* v_inst_5554_, lean_object* v_inst_5555_, lean_object* v_ch_5556_, lean_object* v_f_5557_, lean_object* v_b_5558_){
_start:
{
lean_object* v___x_5559_; 
v___x_5559_ = l_Std_Broadcast_Sync_Receiver_forIn___redArg(v_inst_5553_, v_inst_5554_, v_inst_5555_, v_ch_5556_, v_f_5557_, v_b_5558_);
return v___x_5559_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___redArg___lam__0(lean_object* v_inst_5560_, lean_object* v_inst_5561_, lean_object* v_inst_5562_, lean_object* v_00_u03b2_5563_, lean_object* v_ch_5564_, lean_object* v_b_5565_, lean_object* v_f_5566_){
_start:
{
lean_object* v___x_5567_; 
v___x_5567_ = l_Std_Broadcast_Sync_Receiver_forIn___redArg(v_inst_5560_, v_inst_5561_, v_inst_5562_, v_ch_5564_, v_f_5566_, v_b_5565_);
return v___x_5567_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___redArg(lean_object* v_inst_5568_, lean_object* v_inst_5569_, lean_object* v_inst_5570_){
_start:
{
lean_object* v___f_5571_; 
v___f_5571_ = lean_alloc_closure((void*)(l_Std_Broadcast_Sync_Receiver_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___redArg___lam__0), 7, 3);
lean_closure_set(v___f_5571_, 0, v_inst_5568_);
lean_closure_set(v___f_5571_, 1, v_inst_5569_);
lean_closure_set(v___f_5571_, 2, v_inst_5570_);
return v___f_5571_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO(lean_object* v_00_u03b1_5572_, lean_object* v_m_5573_, lean_object* v_inst_5574_, lean_object* v_inst_5575_, lean_object* v_inst_5576_){
_start:
{
lean_object* v___f_5577_; 
v___f_5577_ = lean_alloc_closure((void*)(l_Std_Broadcast_Sync_Receiver_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___redArg___lam__0), 7, 3);
lean_closure_set(v___f_5577_, 0, v_inst_5574_);
lean_closure_set(v___f_5577_, 1, v_inst_5575_);
lean_closure_set(v___f_5577_, 2, v_inst_5576_);
return v___f_5577_;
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
