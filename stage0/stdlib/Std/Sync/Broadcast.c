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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_IO_ofExcept___redArg(lean_object*, lean_object*);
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
struct lean_results_1 l_EIO_chainTask___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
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
lean_object* l_Except_map___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Std_instMonadLiftBroadcastIO___lam__0(lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe(lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__1___redArg(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__0___redArg(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_close(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_close___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__0(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__1(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__5___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___redArg___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___closed__0_value;
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___closed__1 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__2(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__3(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__1___closed__0 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
LEAN_EXPORT struct lean_results_1 l_Std_Broadcast_subscribe___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_subscribe___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Broadcast_subscribe(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_subscribe___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Broadcast_close___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_close___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Broadcast_close(lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Std_Broadcast_Receiver_unsubscribe___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_unsubscribe___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Broadcast_Receiver_unsubscribe(lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
static const lean_closure_object l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_map___boxed, .m_arity = 5, .m_num_fixed = 4, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__0___closed__0_value)} };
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
LEAN_EXPORT struct lean_results_1 l_Std_Broadcast_Sync_send___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_send___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Broadcast_Sync_send(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Std_instMonadLiftBroadcastIO___lam__0(lean_object* v_00_u03b1_167_, lean_object* v_x_168_){
_start:
{
lean_object* v___x_170_; 
v___x_170_ = lean_apply_1(v_x_168_, lean_box(0));
if (lean_ptr_tag(v___x_170_) == 0)
{
lean_object* v_a_171_; uint8_t v_tag_172_; 
v_a_171_ = lean_ctor_get(v___x_170_, 0);
lean_inc(v_a_171_);
lean_dec_ref_known(v___x_170_, 1);
v_tag_172_ = 0;
struct lean_results_1 _res = {v_a_171_, v_tag_172_};
return _res;
}
else
{
lean_object* v_a_173_; uint8_t v___x_174_; 
v_a_173_ = lean_ctor_get(v___x_170_, 0);
lean_inc(v_a_173_);
lean_dec_ref_known(v___x_170_, 1);
v___x_174_ = lean_unbox(v_a_173_);
lean_dec(v_a_173_);
switch(v___x_174_)
{
case 0:
{
lean_object* v___x_175_; uint8_t v_tag_176_; 
v___x_175_ = ((lean_object*)(l_Std_instMonadLiftBroadcastIO___lam__0___closed__0));
v_tag_176_ = 1;
struct lean_results_1 _res = {v___x_175_, v_tag_176_};
return _res;
}
case 1:
{
lean_object* v___x_177_; uint8_t v_tag_178_; 
v___x_177_ = ((lean_object*)(l_Std_instMonadLiftBroadcastIO___lam__0___closed__1));
v_tag_178_ = 1;
struct lean_results_1 _res = {v___x_177_, v_tag_178_};
return _res;
}
case 2:
{
lean_object* v___x_179_; uint8_t v_tag_180_; 
v___x_179_ = ((lean_object*)(l_Std_instMonadLiftBroadcastIO___lam__0___closed__2));
v_tag_180_ = 1;
struct lean_results_1 _res = {v___x_179_, v_tag_180_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Std_instMonadLiftBroadcastIO___lam__0___boxed(lean_object* v_00_u03b1_181_, lean_object* v_x_182_, lean_object* v___y_183_){
_start:
{
lean_object* v_res_184_; 
{
struct lean_results_1 _res = l_Std_instMonadLiftBroadcastIO___lam__0(v_00_u03b1_181_, v_x_182_);
v_res_184_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_184_, 0, _res.v0);
}
return v_res_184_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Broadcast_Consumer_resolve___redArg(lean_object* v_c_187_, uint8_t v_b_188_){
_start:
{
lean_object* v_promise_190_; lean_object* v___x_191_; lean_object* v___x_192_; 
v_promise_190_ = lean_ctor_get(v_c_187_, 0);
v___x_191_ = lean_box(v_b_188_);
v___x_192_ = lean_io_promise_resolve(v___x_191_, v_promise_190_);
return v___x_192_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Broadcast_Consumer_resolve___redArg___boxed(lean_object* v_c_193_, lean_object* v_b_194_, lean_object* v_a_195_){
_start:
{
uint8_t v_b_boxed_196_; lean_object* v_res_197_; 
v_b_boxed_196_ = lean_unbox(v_b_194_);
v_res_197_ = l___private_Std_Sync_Broadcast_0__Std_Broadcast_Consumer_resolve___redArg(v_c_193_, v_b_boxed_196_);
lean_dec_ref(v_c_193_);
return v_res_197_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Broadcast_Consumer_resolve(lean_object* v_00_u03b1_198_, lean_object* v_c_199_, uint8_t v_b_200_){
_start:
{
lean_object* v___x_202_; 
v___x_202_ = l___private_Std_Sync_Broadcast_0__Std_Broadcast_Consumer_resolve___redArg(v_c_199_, v_b_200_);
return v___x_202_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Broadcast_Consumer_resolve___boxed(lean_object* v_00_u03b1_203_, lean_object* v_c_204_, lean_object* v_b_205_, lean_object* v_a_206_){
_start:
{
uint8_t v_b_boxed_207_; lean_object* v_res_208_; 
v_b_boxed_207_ = lean_unbox(v_b_205_);
v_res_208_ = l___private_Std_Sync_Broadcast_0__Std_Broadcast_Consumer_resolve(v_00_u03b1_203_, v_c_204_, v_b_boxed_207_);
lean_dec_ref(v_c_204_);
return v_res_208_;
}
}
LEAN_EXPORT lean_object* l_Std_instInhabitedSlot_default___redArg(){
_start:
{
lean_object* v___x_213_; 
v___x_213_ = ((lean_object*)(l_Std_instInhabitedSlot_default___redArg___closed__0));
return v___x_213_;
}
}
LEAN_EXPORT lean_object* l_Std_instInhabitedSlot_default___redArg___boxed(lean_object* v___dummy_214_){
_start:
{
lean_object* v_res_215_; 
v_res_215_ = l_Std_instInhabitedSlot_default___redArg();
return v_res_215_;
}
}
static lean_object* _init_l_Std_instInhabitedSlot_default___closed__0(void){
_start:
{
lean_object* v___x_216_; 
v___x_216_ = l_Std_instInhabitedSlot_default___redArg();
return v___x_216_;
}
}
LEAN_EXPORT lean_object* l_Std_instInhabitedSlot_default(lean_object* v_00_u03b1_217_){
_start:
{
lean_object* v___x_218_; 
v___x_218_ = lean_obj_once(&l_Std_instInhabitedSlot_default___closed__0, &l_Std_instInhabitedSlot_default___closed__0_once, _init_l_Std_instInhabitedSlot_default___closed__0);
return v___x_218_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_instInhabitedSlot___redArg(){
_start:
{
lean_object* v___x_220_; 
v___x_220_ = lean_obj_once(&l_Std_instInhabitedSlot_default___closed__0, &l_Std_instInhabitedSlot_default___closed__0_once, _init_l_Std_instInhabitedSlot_default___closed__0);
return v___x_220_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_instInhabitedSlot___redArg___boxed(lean_object* v___dummy_221_){
_start:
{
lean_object* v_res_222_; 
v_res_222_ = l___private_Std_Sync_Broadcast_0__Std_instInhabitedSlot___redArg();
return v_res_222_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_instInhabitedSlot(lean_object* v_a_223_){
_start:
{
lean_object* v___x_224_; 
v___x_224_ = lean_obj_once(&l_Std_instInhabitedSlot_default___closed__0, &l_Std_instInhabitedSlot_default___closed__0_once, _init_l_Std_instInhabitedSlot_default___closed__0);
return v___x_224_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_238_; lean_object* v___x_239_; 
v___x_238_ = lean_unsigned_to_nat(9u);
v___x_239_ = lean_nat_to_int(v___x_238_);
return v___x_239_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__12(void){
_start:
{
lean_object* v___x_246_; lean_object* v___x_247_; 
v___x_246_ = lean_unsigned_to_nat(7u);
v___x_247_ = lean_nat_to_int(v___x_246_);
return v___x_247_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__15(void){
_start:
{
lean_object* v___x_251_; lean_object* v___x_252_; 
v___x_251_ = lean_unsigned_to_nat(13u);
v___x_252_ = lean_nat_to_int(v___x_251_);
return v___x_252_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__17(void){
_start:
{
lean_object* v___x_254_; lean_object* v___x_255_; 
v___x_254_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__0));
v___x_255_ = lean_string_length(v___x_254_);
return v___x_255_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__18(void){
_start:
{
lean_object* v___x_256_; lean_object* v___x_257_; 
v___x_256_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__17, &l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__17_once, _init_l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__17);
v___x_257_ = lean_nat_to_int(v___x_256_);
return v___x_257_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg(lean_object* v_inst_262_, lean_object* v_x_263_){
_start:
{
lean_object* v_value_264_; lean_object* v_pos_265_; lean_object* v_remaining_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; uint8_t v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; 
v_value_264_ = lean_ctor_get(v_x_263_, 0);
lean_inc(v_value_264_);
v_pos_265_ = lean_ctor_get(v_x_263_, 1);
lean_inc(v_pos_265_);
v_remaining_266_ = lean_ctor_get(v_x_263_, 2);
lean_inc(v_remaining_266_);
lean_dec_ref(v_x_263_);
v___x_267_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__5));
v___x_268_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__6));
v___x_269_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__7, &l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__7_once, _init_l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__7);
v___x_270_ = lean_unsigned_to_nat(0u);
v___x_271_ = l_Option_repr___redArg(v_inst_262_, v_value_264_, v___x_270_);
v___x_272_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_272_, 0, v___x_269_);
lean_ctor_set(v___x_272_, 1, v___x_271_);
v___x_273_ = 0;
v___x_274_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_274_, 0, v___x_272_);
lean_ctor_set_uint8(v___x_274_, sizeof(void*)*1, v___x_273_);
v___x_275_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_275_, 0, v___x_268_);
lean_ctor_set(v___x_275_, 1, v___x_274_);
v___x_276_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__9));
v___x_277_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_277_, 0, v___x_275_);
lean_ctor_set(v___x_277_, 1, v___x_276_);
v___x_278_ = lean_box(1);
v___x_279_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_279_, 0, v___x_277_);
lean_ctor_set(v___x_279_, 1, v___x_278_);
v___x_280_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__11));
v___x_281_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_281_, 0, v___x_279_);
lean_ctor_set(v___x_281_, 1, v___x_280_);
v___x_282_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_282_, 0, v___x_281_);
lean_ctor_set(v___x_282_, 1, v___x_267_);
v___x_283_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__12, &l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__12_once, _init_l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__12);
v___x_284_ = l_Nat_reprFast(v_pos_265_);
lean_dec(v_pos_265_);
v___x_285_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_285_, 0, v___x_284_);
v___x_286_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_286_, 0, v___x_283_);
lean_ctor_set(v___x_286_, 1, v___x_285_);
v___x_287_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_287_, 0, v___x_286_);
lean_ctor_set_uint8(v___x_287_, sizeof(void*)*1, v___x_273_);
v___x_288_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_288_, 0, v___x_282_);
lean_ctor_set(v___x_288_, 1, v___x_287_);
v___x_289_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_289_, 0, v___x_288_);
lean_ctor_set(v___x_289_, 1, v___x_276_);
v___x_290_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_290_, 0, v___x_289_);
lean_ctor_set(v___x_290_, 1, v___x_278_);
v___x_291_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__14));
v___x_292_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_292_, 0, v___x_290_);
lean_ctor_set(v___x_292_, 1, v___x_291_);
v___x_293_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_293_, 0, v___x_292_);
lean_ctor_set(v___x_293_, 1, v___x_267_);
v___x_294_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__15, &l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__15_once, _init_l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__15);
v___x_295_ = l_Nat_reprFast(v_remaining_266_);
lean_dec(v_remaining_266_);
v___x_296_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_296_, 0, v___x_295_);
v___x_297_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_297_, 0, v___x_294_);
lean_ctor_set(v___x_297_, 1, v___x_296_);
v___x_298_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_298_, 0, v___x_297_);
lean_ctor_set_uint8(v___x_298_, sizeof(void*)*1, v___x_273_);
v___x_299_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_299_, 0, v___x_293_);
lean_ctor_set(v___x_299_, 1, v___x_298_);
v___x_300_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__18, &l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__18_once, _init_l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__18);
v___x_301_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__19));
v___x_302_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_302_, 0, v___x_301_);
lean_ctor_set(v___x_302_, 1, v___x_299_);
v___x_303_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__20));
v___x_304_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_304_, 0, v___x_302_);
lean_ctor_set(v___x_304_, 1, v___x_303_);
v___x_305_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_305_, 0, v___x_300_);
lean_ctor_set(v___x_305_, 1, v___x_304_);
v___x_306_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_306_, 0, v___x_305_);
lean_ctor_set_uint8(v___x_306_, sizeof(void*)*1, v___x_273_);
return v___x_306_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr(lean_object* v_00_u03b1_307_, lean_object* v_inst_308_, lean_object* v_x_309_, lean_object* v_prec_310_){
_start:
{
lean_object* v___x_311_; 
v___x_311_ = l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg(v_inst_308_, v_x_309_);
return v___x_311_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___boxed(lean_object* v_00_u03b1_312_, lean_object* v_inst_313_, lean_object* v_x_314_, lean_object* v_prec_315_){
_start:
{
lean_object* v_res_316_; 
v_res_316_ = l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr(v_00_u03b1_312_, v_inst_313_, v_x_314_, v_prec_315_);
lean_dec(v_prec_315_);
return v_res_316_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot___redArg(lean_object* v_inst_317_){
_start:
{
lean_object* v___x_318_; 
v___x_318_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___boxed), 4, 2);
lean_closure_set(v___x_318_, 0, lean_box(0));
lean_closure_set(v___x_318_, 1, v_inst_317_);
return v___x_318_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot(lean_object* v_00_u03b1_319_, lean_object* v_inst_320_){
_start:
{
lean_object* v___x_321_; 
v___x_321_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___boxed), 4, 2);
lean_closure_set(v___x_321_, 0, lean_box(0));
lean_closure_set(v___x_321_, 1, v_inst_320_);
return v___x_321_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__12(void){
_start:
{
lean_object* v___x_348_; lean_object* v___x_349_; 
v___x_348_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__10));
v___x_349_ = l_Lean_mkAtom(v___x_348_);
return v___x_349_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__13(void){
_start:
{
lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; 
v___x_350_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__12, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__12_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__12);
v___x_351_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__5));
v___x_352_ = lean_array_push(v___x_351_, v___x_350_);
return v___x_352_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__17(void){
_start:
{
lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; 
v___x_363_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__16));
v___x_364_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__5));
v___x_365_ = lean_array_push(v___x_364_, v___x_363_);
return v___x_365_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__18(void){
_start:
{
lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; 
v___x_366_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__17, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__17_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__17);
v___x_367_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__15));
v___x_368_ = lean_box(2);
v___x_369_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_369_, 0, v___x_368_);
lean_ctor_set(v___x_369_, 1, v___x_367_);
lean_ctor_set(v___x_369_, 2, v___x_366_);
return v___x_369_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__19(void){
_start:
{
lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; 
v___x_370_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__18, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__18_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__18);
v___x_371_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__13, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__13_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__13);
v___x_372_ = lean_array_push(v___x_371_, v___x_370_);
return v___x_372_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__20(void){
_start:
{
lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; 
v___x_373_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__19, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__19_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__19);
v___x_374_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__11));
v___x_375_ = lean_box(2);
v___x_376_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_376_, 0, v___x_375_);
lean_ctor_set(v___x_376_, 1, v___x_374_);
lean_ctor_set(v___x_376_, 2, v___x_373_);
return v___x_376_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__21(void){
_start:
{
lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; 
v___x_377_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__20, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__20_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__20);
v___x_378_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__5));
v___x_379_ = lean_array_push(v___x_378_, v___x_377_);
return v___x_379_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__22(void){
_start:
{
lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; 
v___x_380_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__21, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__21_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__21);
v___x_381_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__9));
v___x_382_ = lean_box(2);
v___x_383_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_383_, 0, v___x_382_);
lean_ctor_set(v___x_383_, 1, v___x_381_);
lean_ctor_set(v___x_383_, 2, v___x_380_);
return v___x_383_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__23(void){
_start:
{
lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; 
v___x_384_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__22, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__22_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__22);
v___x_385_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__5));
v___x_386_ = lean_array_push(v___x_385_, v___x_384_);
return v___x_386_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__24(void){
_start:
{
lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; 
v___x_387_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__23, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__23_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__23);
v___x_388_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__7));
v___x_389_ = lean_box(2);
v___x_390_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_390_, 0, v___x_389_);
lean_ctor_set(v___x_390_, 1, v___x_388_);
lean_ctor_set(v___x_390_, 2, v___x_387_);
return v___x_390_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__25(void){
_start:
{
lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; 
v___x_391_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__24, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__24_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__24);
v___x_392_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__5));
v___x_393_ = lean_array_push(v___x_392_, v___x_391_);
return v___x_393_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__26(void){
_start:
{
lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; 
v___x_394_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__25, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__25_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__25);
v___x_395_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__4));
v___x_396_ = lean_box(2);
v___x_397_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_397_, 0, v___x_396_);
lean_ctor_set(v___x_397_, 1, v___x_395_);
lean_ctor_set(v___x_397_, 2, v___x_394_);
return v___x_397_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1(void){
_start:
{
lean_object* v___x_398_; 
v___x_398_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__26, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__26_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__26);
return v___x_398_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___lam__0(lean_object* v_x_399_){
_start:
{
lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_401_ = ((lean_object*)(l_Std_instInhabitedSlot_default___redArg___closed__0));
v___x_402_ = lean_st_mk_ref(v___x_401_);
return v___x_402_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___lam__0___boxed(lean_object* v_x_403_, lean_object* v___y_404_){
_start:
{
lean_object* v_res_405_; 
v_res_405_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___lam__0(v_x_403_);
return v_res_405_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_new_spec__0___redArg(lean_object* v_n_406_, lean_object* v_f_407_, lean_object* v_xs_408_, lean_object* v_k_409_, lean_object* v_acc_410_){
_start:
{
uint8_t v___x_412_; 
v___x_412_ = lean_nat_dec_lt(v_k_409_, v_n_406_);
if (v___x_412_ == 0)
{
lean_dec(v_k_409_);
lean_dec_ref(v_f_407_);
return v_acc_410_;
}
else
{
lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; 
v___x_413_ = lean_array_fget_borrowed(v_xs_408_, v_k_409_);
lean_inc_ref(v_f_407_);
lean_inc(v___x_413_);
v___x_414_ = lean_apply_2(v_f_407_, v___x_413_, lean_box(0));
v___x_415_ = lean_unsigned_to_nat(1u);
v___x_416_ = lean_nat_add(v_k_409_, v___x_415_);
lean_dec(v_k_409_);
v___x_417_ = lean_array_push(v_acc_410_, v___x_414_);
v_k_409_ = v___x_416_;
v_acc_410_ = v___x_417_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_new_spec__0___redArg___boxed(lean_object* v_n_419_, lean_object* v_f_420_, lean_object* v_xs_421_, lean_object* v_k_422_, lean_object* v_acc_423_, lean_object* v___y_424_){
_start:
{
lean_object* v_res_425_; 
v_res_425_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_new_spec__0___redArg(v_n_419_, v_f_420_, v_xs_421_, v_k_422_, v_acc_423_);
lean_dec_ref(v_xs_421_);
lean_dec(v_n_419_);
return v_res_425_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__2(void){
_start:
{
lean_object* v___x_429_; 
v___x_429_ = l_Std_Queue_empty___redArg();
return v___x_429_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg(lean_object* v_capacity_430_){
_start:
{
lean_object* v___f_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; uint8_t v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; 
v___f_432_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__0));
v___x_433_ = lean_box(0);
lean_inc(v_capacity_430_);
v___x_434_ = lean_mk_array(v_capacity_430_, v___x_433_);
v___x_435_ = lean_unsigned_to_nat(0u);
v___x_436_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__1));
v___x_437_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_new_spec__0___redArg(v_capacity_430_, v___f_432_, v___x_434_, v___x_435_, v___x_436_);
lean_dec_ref(v___x_434_);
v___x_438_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__2, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__2_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__2);
v___x_439_ = lean_box(1);
v___x_440_ = 0;
v___x_441_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v___x_441_, 0, v___x_438_);
lean_ctor_set(v___x_441_, 1, v___x_438_);
lean_ctor_set(v___x_441_, 2, v_capacity_430_);
lean_ctor_set(v___x_441_, 3, v___x_435_);
lean_ctor_set(v___x_441_, 4, v___x_437_);
lean_ctor_set(v___x_441_, 5, v___x_435_);
lean_ctor_set(v___x_441_, 6, v___x_435_);
lean_ctor_set(v___x_441_, 7, v___x_439_);
lean_ctor_set(v___x_441_, 8, v___x_435_);
lean_ctor_set(v___x_441_, 9, v___x_435_);
lean_ctor_set_uint8(v___x_441_, sizeof(void*)*10, v___x_440_);
v___x_442_ = l_Std_Mutex_new___redArg(v___x_441_);
return v___x_442_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___boxed(lean_object* v_capacity_443_, lean_object* v_a_444_){
_start:
{
lean_object* v_res_445_; 
v_res_445_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg(v_capacity_443_);
return v_res_445_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new(lean_object* v_00_u03b1_446_, lean_object* v_capacity_447_, lean_object* v_h_448_){
_start:
{
lean_object* v___x_450_; 
v___x_450_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg(v_capacity_447_);
return v___x_450_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___boxed(lean_object* v_00_u03b1_451_, lean_object* v_capacity_452_, lean_object* v_h_453_, lean_object* v_a_454_){
_start:
{
lean_object* v_res_455_; 
v_res_455_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_new(v_00_u03b1_451_, v_capacity_452_, v_h_453_);
return v_res_455_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_new_spec__0(lean_object* v_00_u03b1_456_, lean_object* v_00_u03b2_457_, lean_object* v_n_458_, lean_object* v_f_459_, lean_object* v_xs_460_, lean_object* v_k_461_, lean_object* v_h_462_, lean_object* v_acc_463_){
_start:
{
lean_object* v___x_465_; 
v___x_465_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_new_spec__0___redArg(v_n_458_, v_f_459_, v_xs_460_, v_k_461_, v_acc_463_);
return v___x_465_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_new_spec__0___boxed(lean_object* v_00_u03b1_466_, lean_object* v_00_u03b2_467_, lean_object* v_n_468_, lean_object* v_f_469_, lean_object* v_xs_470_, lean_object* v_k_471_, lean_object* v_h_472_, lean_object* v_acc_473_, lean_object* v___y_474_){
_start:
{
lean_object* v_res_475_; 
v_res_475_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_new_spec__0(v_00_u03b1_466_, v_00_u03b2_467_, v_n_468_, v_f_469_, v_xs_470_, v_k_471_, v_h_472_, v_acc_473_);
lean_dec_ref(v_xs_470_);
lean_dec(v_n_468_);
return v_res_475_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1___redArg(lean_object* v_mutex_476_, lean_object* v_k_477_){
_start:
{
lean_object* v_ref_479_; lean_object* v_mutex_480_; lean_object* v___x_481_; lean_object* v_r_482_; 
v_ref_479_ = lean_ctor_get(v_mutex_476_, 0);
lean_inc(v_ref_479_);
v_mutex_480_ = lean_ctor_get(v_mutex_476_, 1);
lean_inc(v_mutex_480_);
lean_dec_ref(v_mutex_476_);
v___x_481_ = lean_io_basemutex_lock(v_mutex_480_);
v_r_482_ = lean_apply_2(v_k_477_, v_ref_479_, lean_box(0));
if (lean_ptr_tag(v_r_482_) == 0)
{
lean_object* v_a_483_; lean_object* v___x_484_; uint8_t v_tag_485_; 
v_a_483_ = lean_ctor_get(v_r_482_, 0);
lean_inc(v_a_483_);
lean_dec_ref_known(v_r_482_, 1);
v___x_484_ = lean_io_basemutex_unlock(v_mutex_480_);
lean_dec(v_mutex_480_);
v_tag_485_ = 0;
struct lean_results_1 _res = {v_a_483_, v_tag_485_};
return _res;
}
else
{
lean_object* v_a_486_; lean_object* v___x_487_; uint8_t v_tag_488_; 
v_a_486_ = lean_ctor_get(v_r_482_, 0);
lean_inc(v_a_486_);
lean_dec_ref_known(v_r_482_, 1);
v___x_487_ = lean_io_basemutex_unlock(v_mutex_480_);
lean_dec(v_mutex_480_);
v_tag_488_ = 1;
struct lean_results_1 _res = {v_a_486_, v_tag_488_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1___redArg___boxed(lean_object* v_mutex_489_, lean_object* v_k_490_, lean_object* v___y_491_){
_start:
{
lean_object* v_res_492_; 
{
struct lean_results_1 _res = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1___redArg(v_mutex_489_, v_k_490_);
v_res_492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_492_, 0, _res.v0);
}
return v_res_492_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1(lean_object* v_00_u03b1_493_, lean_object* v_00_u03b2_494_, lean_object* v_mutex_495_, lean_object* v_k_496_){
_start:
{
return l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1___redArg(v_mutex_495_, v_k_496_);
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1___boxed(lean_object* v_00_u03b1_500_, lean_object* v_00_u03b2_501_, lean_object* v_mutex_502_, lean_object* v_k_503_, lean_object* v___y_504_){
_start:
{
lean_object* v_res_505_; 
{
struct lean_results_1 _res = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1(v_00_u03b1_500_, v_00_u03b2_501_, v_mutex_502_, v_k_503_);
v_res_505_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_505_, 0, _res.v0);
}
return v_res_505_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__0___redArg(lean_object* v_k_506_, lean_object* v_v_507_, lean_object* v_t_508_){
_start:
{
if (!lean_is_scalar(v_t_508_))
{
lean_object* v_size_509_; lean_object* v_k_510_; lean_object* v_v_511_; lean_object* v_l_512_; lean_object* v_r_513_; lean_object* v___x_515_; uint8_t v_isShared_516_; uint8_t v_isSharedCheck_776_; 
v_size_509_ = lean_ctor_get(v_t_508_, 0);
v_k_510_ = lean_ctor_get(v_t_508_, 1);
v_v_511_ = lean_ctor_get(v_t_508_, 2);
v_l_512_ = lean_ctor_get(v_t_508_, 3);
v_r_513_ = lean_ctor_get(v_t_508_, 4);
v_isSharedCheck_776_ = !lean_is_exclusive(v_t_508_);
if (v_isSharedCheck_776_ == 0)
{
v___x_515_ = v_t_508_;
v_isShared_516_ = v_isSharedCheck_776_;
goto v_resetjp_514_;
}
else
{
lean_inc(v_r_513_);
lean_inc(v_l_512_);
lean_inc(v_v_511_);
lean_inc(v_k_510_);
lean_inc(v_size_509_);
lean_dec(v_t_508_);
v___x_515_ = lean_box(0);
v_isShared_516_ = v_isSharedCheck_776_;
goto v_resetjp_514_;
}
v_resetjp_514_:
{
uint8_t v___x_517_; 
v___x_517_ = lean_nat_dec_lt(v_k_506_, v_k_510_);
if (v___x_517_ == 0)
{
uint8_t v___x_518_; 
v___x_518_ = lean_nat_dec_eq(v_k_506_, v_k_510_);
if (v___x_518_ == 0)
{
lean_object* v_impl_519_; lean_object* v___x_520_; 
lean_dec(v_size_509_);
v_impl_519_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__0___redArg(v_k_506_, v_v_507_, v_r_513_);
v___x_520_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_512_))
{
lean_object* v_size_521_; lean_object* v_size_522_; lean_object* v_k_523_; lean_object* v_v_524_; lean_object* v_l_525_; lean_object* v_r_526_; lean_object* v___x_527_; lean_object* v___x_528_; uint8_t v___x_529_; 
v_size_521_ = lean_ctor_get(v_l_512_, 0);
v_size_522_ = lean_ctor_get(v_impl_519_, 0);
v_k_523_ = lean_ctor_get(v_impl_519_, 1);
v_v_524_ = lean_ctor_get(v_impl_519_, 2);
v_l_525_ = lean_ctor_get(v_impl_519_, 3);
lean_inc(v_l_525_);
v_r_526_ = lean_ctor_get(v_impl_519_, 4);
v___x_527_ = lean_unsigned_to_nat(3u);
v___x_528_ = lean_nat_mul(v___x_527_, v_size_521_);
v___x_529_ = lean_nat_dec_lt(v___x_528_, v_size_522_);
lean_dec(v___x_528_);
if (v___x_529_ == 0)
{
lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_533_; 
lean_dec(v_l_525_);
v___x_530_ = lean_nat_add(v___x_520_, v_size_521_);
v___x_531_ = lean_nat_add(v___x_530_, v_size_522_);
lean_dec(v___x_530_);
if (v_isShared_516_ == 0)
{
lean_ctor_set(v___x_515_, 4, v_impl_519_);
lean_ctor_set(v___x_515_, 0, v___x_531_);
v___x_533_ = v___x_515_;
goto v_reusejp_532_;
}
else
{
lean_object* v_reuseFailAlloc_534_; 
v_reuseFailAlloc_534_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_534_, 0, v___x_531_);
lean_ctor_set(v_reuseFailAlloc_534_, 1, v_k_510_);
lean_ctor_set(v_reuseFailAlloc_534_, 2, v_v_511_);
lean_ctor_set(v_reuseFailAlloc_534_, 3, v_l_512_);
lean_ctor_set(v_reuseFailAlloc_534_, 4, v_impl_519_);
v___x_533_ = v_reuseFailAlloc_534_;
goto v_reusejp_532_;
}
v_reusejp_532_:
{
return v___x_533_;
}
}
else
{
lean_object* v___x_536_; uint8_t v_isShared_537_; uint8_t v_isSharedCheck_589_; 
lean_inc(v_r_526_);
lean_inc(v_v_524_);
lean_inc(v_k_523_);
lean_inc(v_size_522_);
v_isSharedCheck_589_ = !lean_is_exclusive(v_impl_519_);
if (v_isSharedCheck_589_ == 0)
{
lean_object* v_unused_590_; lean_object* v_unused_591_; lean_object* v_unused_592_; lean_object* v_unused_593_; lean_object* v_unused_594_; 
v_unused_590_ = lean_ctor_get(v_impl_519_, 4);
lean_dec(v_unused_590_);
v_unused_591_ = lean_ctor_get(v_impl_519_, 3);
lean_dec(v_unused_591_);
v_unused_592_ = lean_ctor_get(v_impl_519_, 2);
lean_dec(v_unused_592_);
v_unused_593_ = lean_ctor_get(v_impl_519_, 1);
lean_dec(v_unused_593_);
v_unused_594_ = lean_ctor_get(v_impl_519_, 0);
lean_dec(v_unused_594_);
v___x_536_ = v_impl_519_;
v_isShared_537_ = v_isSharedCheck_589_;
goto v_resetjp_535_;
}
else
{
lean_dec(v_impl_519_);
v___x_536_ = lean_box(0);
v_isShared_537_ = v_isSharedCheck_589_;
goto v_resetjp_535_;
}
v_resetjp_535_:
{
lean_object* v_size_538_; lean_object* v_k_539_; lean_object* v_v_540_; lean_object* v_l_541_; lean_object* v_r_542_; lean_object* v_size_543_; lean_object* v___x_544_; lean_object* v___x_545_; uint8_t v___x_546_; 
v_size_538_ = lean_ctor_get(v_l_525_, 0);
v_k_539_ = lean_ctor_get(v_l_525_, 1);
v_v_540_ = lean_ctor_get(v_l_525_, 2);
v_l_541_ = lean_ctor_get(v_l_525_, 3);
v_r_542_ = lean_ctor_get(v_l_525_, 4);
v_size_543_ = lean_ctor_get(v_r_526_, 0);
v___x_544_ = lean_unsigned_to_nat(2u);
v___x_545_ = lean_nat_mul(v___x_544_, v_size_543_);
v___x_546_ = lean_nat_dec_lt(v_size_538_, v___x_545_);
lean_dec(v___x_545_);
if (v___x_546_ == 0)
{
lean_object* v___x_548_; uint8_t v_isShared_549_; uint8_t v_isSharedCheck_574_; 
lean_inc(v_r_542_);
lean_inc(v_l_541_);
lean_inc(v_v_540_);
lean_inc(v_k_539_);
v_isSharedCheck_574_ = !lean_is_exclusive(v_l_525_);
if (v_isSharedCheck_574_ == 0)
{
lean_object* v_unused_575_; lean_object* v_unused_576_; lean_object* v_unused_577_; lean_object* v_unused_578_; lean_object* v_unused_579_; 
v_unused_575_ = lean_ctor_get(v_l_525_, 4);
lean_dec(v_unused_575_);
v_unused_576_ = lean_ctor_get(v_l_525_, 3);
lean_dec(v_unused_576_);
v_unused_577_ = lean_ctor_get(v_l_525_, 2);
lean_dec(v_unused_577_);
v_unused_578_ = lean_ctor_get(v_l_525_, 1);
lean_dec(v_unused_578_);
v_unused_579_ = lean_ctor_get(v_l_525_, 0);
lean_dec(v_unused_579_);
v___x_548_ = v_l_525_;
v_isShared_549_ = v_isSharedCheck_574_;
goto v_resetjp_547_;
}
else
{
lean_dec(v_l_525_);
v___x_548_ = lean_box(0);
v_isShared_549_ = v_isSharedCheck_574_;
goto v_resetjp_547_;
}
v_resetjp_547_:
{
lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___y_553_; lean_object* v___y_554_; lean_object* v___y_555_; lean_object* v___y_564_; 
v___x_550_ = lean_nat_add(v___x_520_, v_size_521_);
v___x_551_ = lean_nat_add(v___x_550_, v_size_522_);
lean_dec(v_size_522_);
if (!lean_is_scalar(v_l_541_))
{
lean_object* v_size_572_; 
v_size_572_ = lean_ctor_get(v_l_541_, 0);
lean_inc(v_size_572_);
v___y_564_ = v_size_572_;
goto v___jp_563_;
}
else
{
lean_object* v___x_573_; 
v___x_573_ = lean_unsigned_to_nat(0u);
v___y_564_ = v___x_573_;
goto v___jp_563_;
}
v___jp_552_:
{
lean_object* v___x_556_; lean_object* v___x_558_; 
v___x_556_ = lean_nat_add(v___y_554_, v___y_555_);
lean_dec(v___y_555_);
lean_dec(v___y_554_);
if (v_isShared_549_ == 0)
{
lean_ctor_set(v___x_548_, 4, v_r_526_);
lean_ctor_set(v___x_548_, 3, v_r_542_);
lean_ctor_set(v___x_548_, 2, v_v_524_);
lean_ctor_set(v___x_548_, 1, v_k_523_);
lean_ctor_set(v___x_548_, 0, v___x_556_);
v___x_558_ = v___x_548_;
goto v_reusejp_557_;
}
else
{
lean_object* v_reuseFailAlloc_562_; 
v_reuseFailAlloc_562_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_562_, 0, v___x_556_);
lean_ctor_set(v_reuseFailAlloc_562_, 1, v_k_523_);
lean_ctor_set(v_reuseFailAlloc_562_, 2, v_v_524_);
lean_ctor_set(v_reuseFailAlloc_562_, 3, v_r_542_);
lean_ctor_set(v_reuseFailAlloc_562_, 4, v_r_526_);
v___x_558_ = v_reuseFailAlloc_562_;
goto v_reusejp_557_;
}
v_reusejp_557_:
{
lean_object* v___x_560_; 
if (v_isShared_537_ == 0)
{
lean_ctor_set(v___x_536_, 4, v___x_558_);
lean_ctor_set(v___x_536_, 3, v___y_553_);
lean_ctor_set(v___x_536_, 2, v_v_540_);
lean_ctor_set(v___x_536_, 1, v_k_539_);
lean_ctor_set(v___x_536_, 0, v___x_551_);
v___x_560_ = v___x_536_;
goto v_reusejp_559_;
}
else
{
lean_object* v_reuseFailAlloc_561_; 
v_reuseFailAlloc_561_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_561_, 0, v___x_551_);
lean_ctor_set(v_reuseFailAlloc_561_, 1, v_k_539_);
lean_ctor_set(v_reuseFailAlloc_561_, 2, v_v_540_);
lean_ctor_set(v_reuseFailAlloc_561_, 3, v___y_553_);
lean_ctor_set(v_reuseFailAlloc_561_, 4, v___x_558_);
v___x_560_ = v_reuseFailAlloc_561_;
goto v_reusejp_559_;
}
v_reusejp_559_:
{
return v___x_560_;
}
}
}
v___jp_563_:
{
lean_object* v___x_565_; lean_object* v___x_567_; 
v___x_565_ = lean_nat_add(v___x_550_, v___y_564_);
lean_dec(v___y_564_);
lean_dec(v___x_550_);
if (v_isShared_516_ == 0)
{
lean_ctor_set(v___x_515_, 4, v_l_541_);
lean_ctor_set(v___x_515_, 0, v___x_565_);
v___x_567_ = v___x_515_;
goto v_reusejp_566_;
}
else
{
lean_object* v_reuseFailAlloc_571_; 
v_reuseFailAlloc_571_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_571_, 0, v___x_565_);
lean_ctor_set(v_reuseFailAlloc_571_, 1, v_k_510_);
lean_ctor_set(v_reuseFailAlloc_571_, 2, v_v_511_);
lean_ctor_set(v_reuseFailAlloc_571_, 3, v_l_512_);
lean_ctor_set(v_reuseFailAlloc_571_, 4, v_l_541_);
v___x_567_ = v_reuseFailAlloc_571_;
goto v_reusejp_566_;
}
v_reusejp_566_:
{
lean_object* v___x_568_; 
v___x_568_ = lean_nat_add(v___x_520_, v_size_543_);
if (!lean_is_scalar(v_r_542_))
{
lean_object* v_size_569_; 
v_size_569_ = lean_ctor_get(v_r_542_, 0);
lean_inc(v_size_569_);
v___y_553_ = v___x_567_;
v___y_554_ = v___x_568_;
v___y_555_ = v_size_569_;
goto v___jp_552_;
}
else
{
lean_object* v___x_570_; 
v___x_570_ = lean_unsigned_to_nat(0u);
v___y_553_ = v___x_567_;
v___y_554_ = v___x_568_;
v___y_555_ = v___x_570_;
goto v___jp_552_;
}
}
}
}
}
else
{
lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_584_; 
v___x_580_ = lean_nat_add(v___x_520_, v_size_521_);
v___x_581_ = lean_nat_add(v___x_580_, v_size_522_);
lean_dec(v_size_522_);
v___x_582_ = lean_nat_add(v___x_580_, v_size_538_);
lean_dec(v___x_580_);
if (v_isShared_537_ == 0)
{
lean_ctor_set(v___x_536_, 4, v_l_525_);
lean_ctor_set(v___x_536_, 3, v_l_512_);
lean_ctor_set(v___x_536_, 2, v_v_511_);
lean_ctor_set(v___x_536_, 1, v_k_510_);
lean_ctor_set(v___x_536_, 0, v___x_582_);
v___x_584_ = v___x_536_;
goto v_reusejp_583_;
}
else
{
lean_object* v_reuseFailAlloc_588_; 
v_reuseFailAlloc_588_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_588_, 0, v___x_582_);
lean_ctor_set(v_reuseFailAlloc_588_, 1, v_k_510_);
lean_ctor_set(v_reuseFailAlloc_588_, 2, v_v_511_);
lean_ctor_set(v_reuseFailAlloc_588_, 3, v_l_512_);
lean_ctor_set(v_reuseFailAlloc_588_, 4, v_l_525_);
v___x_584_ = v_reuseFailAlloc_588_;
goto v_reusejp_583_;
}
v_reusejp_583_:
{
lean_object* v___x_586_; 
if (v_isShared_516_ == 0)
{
lean_ctor_set(v___x_515_, 4, v_r_526_);
lean_ctor_set(v___x_515_, 3, v___x_584_);
lean_ctor_set(v___x_515_, 2, v_v_524_);
lean_ctor_set(v___x_515_, 1, v_k_523_);
lean_ctor_set(v___x_515_, 0, v___x_581_);
v___x_586_ = v___x_515_;
goto v_reusejp_585_;
}
else
{
lean_object* v_reuseFailAlloc_587_; 
v_reuseFailAlloc_587_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_587_, 0, v___x_581_);
lean_ctor_set(v_reuseFailAlloc_587_, 1, v_k_523_);
lean_ctor_set(v_reuseFailAlloc_587_, 2, v_v_524_);
lean_ctor_set(v_reuseFailAlloc_587_, 3, v___x_584_);
lean_ctor_set(v_reuseFailAlloc_587_, 4, v_r_526_);
v___x_586_ = v_reuseFailAlloc_587_;
goto v_reusejp_585_;
}
v_reusejp_585_:
{
return v___x_586_;
}
}
}
}
}
}
else
{
lean_object* v_l_595_; 
v_l_595_ = lean_ctor_get(v_impl_519_, 3);
lean_inc(v_l_595_);
if (!lean_is_scalar(v_l_595_))
{
lean_object* v_r_596_; lean_object* v_k_597_; lean_object* v_v_598_; lean_object* v___x_600_; uint8_t v_isShared_601_; uint8_t v_isSharedCheck_621_; 
v_r_596_ = lean_ctor_get(v_impl_519_, 4);
v_k_597_ = lean_ctor_get(v_impl_519_, 1);
v_v_598_ = lean_ctor_get(v_impl_519_, 2);
v_isSharedCheck_621_ = !lean_is_exclusive(v_impl_519_);
if (v_isSharedCheck_621_ == 0)
{
lean_object* v_unused_622_; lean_object* v_unused_623_; 
v_unused_622_ = lean_ctor_get(v_impl_519_, 3);
lean_dec(v_unused_622_);
v_unused_623_ = lean_ctor_get(v_impl_519_, 0);
lean_dec(v_unused_623_);
v___x_600_ = v_impl_519_;
v_isShared_601_ = v_isSharedCheck_621_;
goto v_resetjp_599_;
}
else
{
lean_inc(v_r_596_);
lean_inc(v_v_598_);
lean_inc(v_k_597_);
lean_dec(v_impl_519_);
v___x_600_ = lean_box(0);
v_isShared_601_ = v_isSharedCheck_621_;
goto v_resetjp_599_;
}
v_resetjp_599_:
{
lean_object* v_k_602_; lean_object* v_v_603_; lean_object* v___x_605_; uint8_t v_isShared_606_; uint8_t v_isSharedCheck_617_; 
v_k_602_ = lean_ctor_get(v_l_595_, 1);
v_v_603_ = lean_ctor_get(v_l_595_, 2);
v_isSharedCheck_617_ = !lean_is_exclusive(v_l_595_);
if (v_isSharedCheck_617_ == 0)
{
lean_object* v_unused_618_; lean_object* v_unused_619_; lean_object* v_unused_620_; 
v_unused_618_ = lean_ctor_get(v_l_595_, 4);
lean_dec(v_unused_618_);
v_unused_619_ = lean_ctor_get(v_l_595_, 3);
lean_dec(v_unused_619_);
v_unused_620_ = lean_ctor_get(v_l_595_, 0);
lean_dec(v_unused_620_);
v___x_605_ = v_l_595_;
v_isShared_606_ = v_isSharedCheck_617_;
goto v_resetjp_604_;
}
else
{
lean_inc(v_v_603_);
lean_inc(v_k_602_);
lean_dec(v_l_595_);
v___x_605_ = lean_box(0);
v_isShared_606_ = v_isSharedCheck_617_;
goto v_resetjp_604_;
}
v_resetjp_604_:
{
lean_object* v___x_607_; lean_object* v___x_609_; 
v___x_607_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_596_, 2);
if (v_isShared_606_ == 0)
{
lean_ctor_set(v___x_605_, 4, v_r_596_);
lean_ctor_set(v___x_605_, 3, v_r_596_);
lean_ctor_set(v___x_605_, 2, v_v_511_);
lean_ctor_set(v___x_605_, 1, v_k_510_);
lean_ctor_set(v___x_605_, 0, v___x_520_);
v___x_609_ = v___x_605_;
goto v_reusejp_608_;
}
else
{
lean_object* v_reuseFailAlloc_616_; 
v_reuseFailAlloc_616_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_616_, 0, v___x_520_);
lean_ctor_set(v_reuseFailAlloc_616_, 1, v_k_510_);
lean_ctor_set(v_reuseFailAlloc_616_, 2, v_v_511_);
lean_ctor_set(v_reuseFailAlloc_616_, 3, v_r_596_);
lean_ctor_set(v_reuseFailAlloc_616_, 4, v_r_596_);
v___x_609_ = v_reuseFailAlloc_616_;
goto v_reusejp_608_;
}
v_reusejp_608_:
{
lean_object* v___x_611_; 
lean_inc(v_r_596_);
if (v_isShared_601_ == 0)
{
lean_ctor_set(v___x_600_, 3, v_r_596_);
lean_ctor_set(v___x_600_, 0, v___x_520_);
v___x_611_ = v___x_600_;
goto v_reusejp_610_;
}
else
{
lean_object* v_reuseFailAlloc_615_; 
v_reuseFailAlloc_615_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_615_, 0, v___x_520_);
lean_ctor_set(v_reuseFailAlloc_615_, 1, v_k_597_);
lean_ctor_set(v_reuseFailAlloc_615_, 2, v_v_598_);
lean_ctor_set(v_reuseFailAlloc_615_, 3, v_r_596_);
lean_ctor_set(v_reuseFailAlloc_615_, 4, v_r_596_);
v___x_611_ = v_reuseFailAlloc_615_;
goto v_reusejp_610_;
}
v_reusejp_610_:
{
lean_object* v___x_613_; 
if (v_isShared_516_ == 0)
{
lean_ctor_set(v___x_515_, 4, v___x_611_);
lean_ctor_set(v___x_515_, 3, v___x_609_);
lean_ctor_set(v___x_515_, 2, v_v_603_);
lean_ctor_set(v___x_515_, 1, v_k_602_);
lean_ctor_set(v___x_515_, 0, v___x_607_);
v___x_613_ = v___x_515_;
goto v_reusejp_612_;
}
else
{
lean_object* v_reuseFailAlloc_614_; 
v_reuseFailAlloc_614_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_614_, 0, v___x_607_);
lean_ctor_set(v_reuseFailAlloc_614_, 1, v_k_602_);
lean_ctor_set(v_reuseFailAlloc_614_, 2, v_v_603_);
lean_ctor_set(v_reuseFailAlloc_614_, 3, v___x_609_);
lean_ctor_set(v_reuseFailAlloc_614_, 4, v___x_611_);
v___x_613_ = v_reuseFailAlloc_614_;
goto v_reusejp_612_;
}
v_reusejp_612_:
{
return v___x_613_;
}
}
}
}
}
}
else
{
lean_object* v_r_624_; 
v_r_624_ = lean_ctor_get(v_impl_519_, 4);
lean_inc(v_r_624_);
if (!lean_is_scalar(v_r_624_))
{
lean_object* v_k_625_; lean_object* v_v_626_; lean_object* v___x_628_; uint8_t v_isShared_629_; uint8_t v_isSharedCheck_637_; 
v_k_625_ = lean_ctor_get(v_impl_519_, 1);
v_v_626_ = lean_ctor_get(v_impl_519_, 2);
v_isSharedCheck_637_ = !lean_is_exclusive(v_impl_519_);
if (v_isSharedCheck_637_ == 0)
{
lean_object* v_unused_638_; lean_object* v_unused_639_; lean_object* v_unused_640_; 
v_unused_638_ = lean_ctor_get(v_impl_519_, 4);
lean_dec(v_unused_638_);
v_unused_639_ = lean_ctor_get(v_impl_519_, 3);
lean_dec(v_unused_639_);
v_unused_640_ = lean_ctor_get(v_impl_519_, 0);
lean_dec(v_unused_640_);
v___x_628_ = v_impl_519_;
v_isShared_629_ = v_isSharedCheck_637_;
goto v_resetjp_627_;
}
else
{
lean_inc(v_v_626_);
lean_inc(v_k_625_);
lean_dec(v_impl_519_);
v___x_628_ = lean_box(0);
v_isShared_629_ = v_isSharedCheck_637_;
goto v_resetjp_627_;
}
v_resetjp_627_:
{
lean_object* v___x_630_; lean_object* v___x_632_; 
v___x_630_ = lean_unsigned_to_nat(3u);
if (v_isShared_629_ == 0)
{
lean_ctor_set(v___x_628_, 4, v_l_595_);
lean_ctor_set(v___x_628_, 2, v_v_511_);
lean_ctor_set(v___x_628_, 1, v_k_510_);
lean_ctor_set(v___x_628_, 0, v___x_520_);
v___x_632_ = v___x_628_;
goto v_reusejp_631_;
}
else
{
lean_object* v_reuseFailAlloc_636_; 
v_reuseFailAlloc_636_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_636_, 0, v___x_520_);
lean_ctor_set(v_reuseFailAlloc_636_, 1, v_k_510_);
lean_ctor_set(v_reuseFailAlloc_636_, 2, v_v_511_);
lean_ctor_set(v_reuseFailAlloc_636_, 3, v_l_595_);
lean_ctor_set(v_reuseFailAlloc_636_, 4, v_l_595_);
v___x_632_ = v_reuseFailAlloc_636_;
goto v_reusejp_631_;
}
v_reusejp_631_:
{
lean_object* v___x_634_; 
if (v_isShared_516_ == 0)
{
lean_ctor_set(v___x_515_, 4, v_r_624_);
lean_ctor_set(v___x_515_, 3, v___x_632_);
lean_ctor_set(v___x_515_, 2, v_v_626_);
lean_ctor_set(v___x_515_, 1, v_k_625_);
lean_ctor_set(v___x_515_, 0, v___x_630_);
v___x_634_ = v___x_515_;
goto v_reusejp_633_;
}
else
{
lean_object* v_reuseFailAlloc_635_; 
v_reuseFailAlloc_635_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_635_, 0, v___x_630_);
lean_ctor_set(v_reuseFailAlloc_635_, 1, v_k_625_);
lean_ctor_set(v_reuseFailAlloc_635_, 2, v_v_626_);
lean_ctor_set(v_reuseFailAlloc_635_, 3, v___x_632_);
lean_ctor_set(v_reuseFailAlloc_635_, 4, v_r_624_);
v___x_634_ = v_reuseFailAlloc_635_;
goto v_reusejp_633_;
}
v_reusejp_633_:
{
return v___x_634_;
}
}
}
}
else
{
lean_object* v___x_641_; lean_object* v___x_643_; 
v___x_641_ = lean_unsigned_to_nat(2u);
if (v_isShared_516_ == 0)
{
lean_ctor_set(v___x_515_, 4, v_impl_519_);
lean_ctor_set(v___x_515_, 3, v_r_624_);
lean_ctor_set(v___x_515_, 0, v___x_641_);
v___x_643_ = v___x_515_;
goto v_reusejp_642_;
}
else
{
lean_object* v_reuseFailAlloc_644_; 
v_reuseFailAlloc_644_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_644_, 0, v___x_641_);
lean_ctor_set(v_reuseFailAlloc_644_, 1, v_k_510_);
lean_ctor_set(v_reuseFailAlloc_644_, 2, v_v_511_);
lean_ctor_set(v_reuseFailAlloc_644_, 3, v_r_624_);
lean_ctor_set(v_reuseFailAlloc_644_, 4, v_impl_519_);
v___x_643_ = v_reuseFailAlloc_644_;
goto v_reusejp_642_;
}
v_reusejp_642_:
{
return v___x_643_;
}
}
}
}
}
else
{
lean_object* v___x_646_; 
lean_dec(v_v_511_);
lean_dec(v_k_510_);
if (v_isShared_516_ == 0)
{
lean_ctor_set(v___x_515_, 2, v_v_507_);
lean_ctor_set(v___x_515_, 1, v_k_506_);
v___x_646_ = v___x_515_;
goto v_reusejp_645_;
}
else
{
lean_object* v_reuseFailAlloc_647_; 
v_reuseFailAlloc_647_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_647_, 0, v_size_509_);
lean_ctor_set(v_reuseFailAlloc_647_, 1, v_k_506_);
lean_ctor_set(v_reuseFailAlloc_647_, 2, v_v_507_);
lean_ctor_set(v_reuseFailAlloc_647_, 3, v_l_512_);
lean_ctor_set(v_reuseFailAlloc_647_, 4, v_r_513_);
v___x_646_ = v_reuseFailAlloc_647_;
goto v_reusejp_645_;
}
v_reusejp_645_:
{
return v___x_646_;
}
}
}
else
{
lean_object* v_impl_648_; lean_object* v___x_649_; 
lean_dec(v_size_509_);
v_impl_648_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__0___redArg(v_k_506_, v_v_507_, v_l_512_);
v___x_649_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_513_))
{
lean_object* v_size_650_; lean_object* v_size_651_; lean_object* v_k_652_; lean_object* v_v_653_; lean_object* v_l_654_; lean_object* v_r_655_; lean_object* v___x_656_; lean_object* v___x_657_; uint8_t v___x_658_; 
v_size_650_ = lean_ctor_get(v_r_513_, 0);
v_size_651_ = lean_ctor_get(v_impl_648_, 0);
v_k_652_ = lean_ctor_get(v_impl_648_, 1);
v_v_653_ = lean_ctor_get(v_impl_648_, 2);
v_l_654_ = lean_ctor_get(v_impl_648_, 3);
v_r_655_ = lean_ctor_get(v_impl_648_, 4);
lean_inc(v_r_655_);
v___x_656_ = lean_unsigned_to_nat(3u);
v___x_657_ = lean_nat_mul(v___x_656_, v_size_650_);
v___x_658_ = lean_nat_dec_lt(v___x_657_, v_size_651_);
lean_dec(v___x_657_);
if (v___x_658_ == 0)
{
lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_662_; 
lean_dec(v_r_655_);
v___x_659_ = lean_nat_add(v___x_649_, v_size_651_);
v___x_660_ = lean_nat_add(v___x_659_, v_size_650_);
lean_dec(v___x_659_);
if (v_isShared_516_ == 0)
{
lean_ctor_set(v___x_515_, 3, v_impl_648_);
lean_ctor_set(v___x_515_, 0, v___x_660_);
v___x_662_ = v___x_515_;
goto v_reusejp_661_;
}
else
{
lean_object* v_reuseFailAlloc_663_; 
v_reuseFailAlloc_663_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_663_, 0, v___x_660_);
lean_ctor_set(v_reuseFailAlloc_663_, 1, v_k_510_);
lean_ctor_set(v_reuseFailAlloc_663_, 2, v_v_511_);
lean_ctor_set(v_reuseFailAlloc_663_, 3, v_impl_648_);
lean_ctor_set(v_reuseFailAlloc_663_, 4, v_r_513_);
v___x_662_ = v_reuseFailAlloc_663_;
goto v_reusejp_661_;
}
v_reusejp_661_:
{
return v___x_662_;
}
}
else
{
lean_object* v___x_665_; uint8_t v_isShared_666_; uint8_t v_isSharedCheck_720_; 
lean_inc(v_l_654_);
lean_inc(v_v_653_);
lean_inc(v_k_652_);
lean_inc(v_size_651_);
v_isSharedCheck_720_ = !lean_is_exclusive(v_impl_648_);
if (v_isSharedCheck_720_ == 0)
{
lean_object* v_unused_721_; lean_object* v_unused_722_; lean_object* v_unused_723_; lean_object* v_unused_724_; lean_object* v_unused_725_; 
v_unused_721_ = lean_ctor_get(v_impl_648_, 4);
lean_dec(v_unused_721_);
v_unused_722_ = lean_ctor_get(v_impl_648_, 3);
lean_dec(v_unused_722_);
v_unused_723_ = lean_ctor_get(v_impl_648_, 2);
lean_dec(v_unused_723_);
v_unused_724_ = lean_ctor_get(v_impl_648_, 1);
lean_dec(v_unused_724_);
v_unused_725_ = lean_ctor_get(v_impl_648_, 0);
lean_dec(v_unused_725_);
v___x_665_ = v_impl_648_;
v_isShared_666_ = v_isSharedCheck_720_;
goto v_resetjp_664_;
}
else
{
lean_dec(v_impl_648_);
v___x_665_ = lean_box(0);
v_isShared_666_ = v_isSharedCheck_720_;
goto v_resetjp_664_;
}
v_resetjp_664_:
{
lean_object* v_size_667_; lean_object* v_size_668_; lean_object* v_k_669_; lean_object* v_v_670_; lean_object* v_l_671_; lean_object* v_r_672_; lean_object* v___x_673_; lean_object* v___x_674_; uint8_t v___x_675_; 
v_size_667_ = lean_ctor_get(v_l_654_, 0);
v_size_668_ = lean_ctor_get(v_r_655_, 0);
v_k_669_ = lean_ctor_get(v_r_655_, 1);
v_v_670_ = lean_ctor_get(v_r_655_, 2);
v_l_671_ = lean_ctor_get(v_r_655_, 3);
v_r_672_ = lean_ctor_get(v_r_655_, 4);
v___x_673_ = lean_unsigned_to_nat(2u);
v___x_674_ = lean_nat_mul(v___x_673_, v_size_667_);
v___x_675_ = lean_nat_dec_lt(v_size_668_, v___x_674_);
lean_dec(v___x_674_);
if (v___x_675_ == 0)
{
lean_object* v___x_677_; uint8_t v_isShared_678_; uint8_t v_isSharedCheck_704_; 
lean_inc(v_r_672_);
lean_inc(v_l_671_);
lean_inc(v_v_670_);
lean_inc(v_k_669_);
v_isSharedCheck_704_ = !lean_is_exclusive(v_r_655_);
if (v_isSharedCheck_704_ == 0)
{
lean_object* v_unused_705_; lean_object* v_unused_706_; lean_object* v_unused_707_; lean_object* v_unused_708_; lean_object* v_unused_709_; 
v_unused_705_ = lean_ctor_get(v_r_655_, 4);
lean_dec(v_unused_705_);
v_unused_706_ = lean_ctor_get(v_r_655_, 3);
lean_dec(v_unused_706_);
v_unused_707_ = lean_ctor_get(v_r_655_, 2);
lean_dec(v_unused_707_);
v_unused_708_ = lean_ctor_get(v_r_655_, 1);
lean_dec(v_unused_708_);
v_unused_709_ = lean_ctor_get(v_r_655_, 0);
lean_dec(v_unused_709_);
v___x_677_ = v_r_655_;
v_isShared_678_ = v_isSharedCheck_704_;
goto v_resetjp_676_;
}
else
{
lean_dec(v_r_655_);
v___x_677_ = lean_box(0);
v_isShared_678_ = v_isSharedCheck_704_;
goto v_resetjp_676_;
}
v_resetjp_676_:
{
lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___y_682_; lean_object* v___y_683_; lean_object* v___y_684_; lean_object* v___x_692_; lean_object* v___y_694_; 
v___x_679_ = lean_nat_add(v___x_649_, v_size_651_);
lean_dec(v_size_651_);
v___x_680_ = lean_nat_add(v___x_679_, v_size_650_);
lean_dec(v___x_679_);
v___x_692_ = lean_nat_add(v___x_649_, v_size_667_);
if (!lean_is_scalar(v_l_671_))
{
lean_object* v_size_702_; 
v_size_702_ = lean_ctor_get(v_l_671_, 0);
lean_inc(v_size_702_);
v___y_694_ = v_size_702_;
goto v___jp_693_;
}
else
{
lean_object* v___x_703_; 
v___x_703_ = lean_unsigned_to_nat(0u);
v___y_694_ = v___x_703_;
goto v___jp_693_;
}
v___jp_681_:
{
lean_object* v___x_685_; lean_object* v___x_687_; 
v___x_685_ = lean_nat_add(v___y_683_, v___y_684_);
lean_dec(v___y_684_);
lean_dec(v___y_683_);
if (v_isShared_678_ == 0)
{
lean_ctor_set(v___x_677_, 4, v_r_513_);
lean_ctor_set(v___x_677_, 3, v_r_672_);
lean_ctor_set(v___x_677_, 2, v_v_511_);
lean_ctor_set(v___x_677_, 1, v_k_510_);
lean_ctor_set(v___x_677_, 0, v___x_685_);
v___x_687_ = v___x_677_;
goto v_reusejp_686_;
}
else
{
lean_object* v_reuseFailAlloc_691_; 
v_reuseFailAlloc_691_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_691_, 0, v___x_685_);
lean_ctor_set(v_reuseFailAlloc_691_, 1, v_k_510_);
lean_ctor_set(v_reuseFailAlloc_691_, 2, v_v_511_);
lean_ctor_set(v_reuseFailAlloc_691_, 3, v_r_672_);
lean_ctor_set(v_reuseFailAlloc_691_, 4, v_r_513_);
v___x_687_ = v_reuseFailAlloc_691_;
goto v_reusejp_686_;
}
v_reusejp_686_:
{
lean_object* v___x_689_; 
if (v_isShared_666_ == 0)
{
lean_ctor_set(v___x_665_, 4, v___x_687_);
lean_ctor_set(v___x_665_, 3, v___y_682_);
lean_ctor_set(v___x_665_, 2, v_v_670_);
lean_ctor_set(v___x_665_, 1, v_k_669_);
lean_ctor_set(v___x_665_, 0, v___x_680_);
v___x_689_ = v___x_665_;
goto v_reusejp_688_;
}
else
{
lean_object* v_reuseFailAlloc_690_; 
v_reuseFailAlloc_690_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_690_, 0, v___x_680_);
lean_ctor_set(v_reuseFailAlloc_690_, 1, v_k_669_);
lean_ctor_set(v_reuseFailAlloc_690_, 2, v_v_670_);
lean_ctor_set(v_reuseFailAlloc_690_, 3, v___y_682_);
lean_ctor_set(v_reuseFailAlloc_690_, 4, v___x_687_);
v___x_689_ = v_reuseFailAlloc_690_;
goto v_reusejp_688_;
}
v_reusejp_688_:
{
return v___x_689_;
}
}
}
v___jp_693_:
{
lean_object* v___x_695_; lean_object* v___x_697_; 
v___x_695_ = lean_nat_add(v___x_692_, v___y_694_);
lean_dec(v___y_694_);
lean_dec(v___x_692_);
if (v_isShared_516_ == 0)
{
lean_ctor_set(v___x_515_, 4, v_l_671_);
lean_ctor_set(v___x_515_, 3, v_l_654_);
lean_ctor_set(v___x_515_, 2, v_v_653_);
lean_ctor_set(v___x_515_, 1, v_k_652_);
lean_ctor_set(v___x_515_, 0, v___x_695_);
v___x_697_ = v___x_515_;
goto v_reusejp_696_;
}
else
{
lean_object* v_reuseFailAlloc_701_; 
v_reuseFailAlloc_701_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_701_, 0, v___x_695_);
lean_ctor_set(v_reuseFailAlloc_701_, 1, v_k_652_);
lean_ctor_set(v_reuseFailAlloc_701_, 2, v_v_653_);
lean_ctor_set(v_reuseFailAlloc_701_, 3, v_l_654_);
lean_ctor_set(v_reuseFailAlloc_701_, 4, v_l_671_);
v___x_697_ = v_reuseFailAlloc_701_;
goto v_reusejp_696_;
}
v_reusejp_696_:
{
lean_object* v___x_698_; 
v___x_698_ = lean_nat_add(v___x_649_, v_size_650_);
if (!lean_is_scalar(v_r_672_))
{
lean_object* v_size_699_; 
v_size_699_ = lean_ctor_get(v_r_672_, 0);
lean_inc(v_size_699_);
v___y_682_ = v___x_697_;
v___y_683_ = v___x_698_;
v___y_684_ = v_size_699_;
goto v___jp_681_;
}
else
{
lean_object* v___x_700_; 
v___x_700_ = lean_unsigned_to_nat(0u);
v___y_682_ = v___x_697_;
v___y_683_ = v___x_698_;
v___y_684_ = v___x_700_;
goto v___jp_681_;
}
}
}
}
}
else
{
lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_715_; 
v___x_710_ = lean_nat_add(v___x_649_, v_size_651_);
lean_dec(v_size_651_);
v___x_711_ = lean_nat_add(v___x_710_, v_size_650_);
lean_dec(v___x_710_);
v___x_712_ = lean_nat_add(v___x_649_, v_size_650_);
v___x_713_ = lean_nat_add(v___x_712_, v_size_668_);
lean_dec(v___x_712_);
if (v_isShared_666_ == 0)
{
lean_ctor_set(v___x_665_, 4, v_r_513_);
lean_ctor_set(v___x_665_, 3, v_r_655_);
lean_ctor_set(v___x_665_, 2, v_v_511_);
lean_ctor_set(v___x_665_, 1, v_k_510_);
lean_ctor_set(v___x_665_, 0, v___x_713_);
v___x_715_ = v___x_665_;
goto v_reusejp_714_;
}
else
{
lean_object* v_reuseFailAlloc_719_; 
v_reuseFailAlloc_719_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_719_, 0, v___x_713_);
lean_ctor_set(v_reuseFailAlloc_719_, 1, v_k_510_);
lean_ctor_set(v_reuseFailAlloc_719_, 2, v_v_511_);
lean_ctor_set(v_reuseFailAlloc_719_, 3, v_r_655_);
lean_ctor_set(v_reuseFailAlloc_719_, 4, v_r_513_);
v___x_715_ = v_reuseFailAlloc_719_;
goto v_reusejp_714_;
}
v_reusejp_714_:
{
lean_object* v___x_717_; 
if (v_isShared_516_ == 0)
{
lean_ctor_set(v___x_515_, 4, v___x_715_);
lean_ctor_set(v___x_515_, 3, v_l_654_);
lean_ctor_set(v___x_515_, 2, v_v_653_);
lean_ctor_set(v___x_515_, 1, v_k_652_);
lean_ctor_set(v___x_515_, 0, v___x_711_);
v___x_717_ = v___x_515_;
goto v_reusejp_716_;
}
else
{
lean_object* v_reuseFailAlloc_718_; 
v_reuseFailAlloc_718_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_718_, 0, v___x_711_);
lean_ctor_set(v_reuseFailAlloc_718_, 1, v_k_652_);
lean_ctor_set(v_reuseFailAlloc_718_, 2, v_v_653_);
lean_ctor_set(v_reuseFailAlloc_718_, 3, v_l_654_);
lean_ctor_set(v_reuseFailAlloc_718_, 4, v___x_715_);
v___x_717_ = v_reuseFailAlloc_718_;
goto v_reusejp_716_;
}
v_reusejp_716_:
{
return v___x_717_;
}
}
}
}
}
}
else
{
lean_object* v_l_726_; 
v_l_726_ = lean_ctor_get(v_impl_648_, 3);
if (!lean_is_scalar(v_l_726_))
{
lean_object* v_r_727_; lean_object* v_k_728_; lean_object* v_v_729_; lean_object* v___x_731_; uint8_t v_isShared_732_; uint8_t v_isSharedCheck_740_; 
lean_inc_ref(v_l_726_);
v_r_727_ = lean_ctor_get(v_impl_648_, 4);
v_k_728_ = lean_ctor_get(v_impl_648_, 1);
v_v_729_ = lean_ctor_get(v_impl_648_, 2);
v_isSharedCheck_740_ = !lean_is_exclusive(v_impl_648_);
if (v_isSharedCheck_740_ == 0)
{
lean_object* v_unused_741_; lean_object* v_unused_742_; 
v_unused_741_ = lean_ctor_get(v_impl_648_, 3);
lean_dec(v_unused_741_);
v_unused_742_ = lean_ctor_get(v_impl_648_, 0);
lean_dec(v_unused_742_);
v___x_731_ = v_impl_648_;
v_isShared_732_ = v_isSharedCheck_740_;
goto v_resetjp_730_;
}
else
{
lean_inc(v_r_727_);
lean_inc(v_v_729_);
lean_inc(v_k_728_);
lean_dec(v_impl_648_);
v___x_731_ = lean_box(0);
v_isShared_732_ = v_isSharedCheck_740_;
goto v_resetjp_730_;
}
v_resetjp_730_:
{
lean_object* v___x_733_; lean_object* v___x_735_; 
v___x_733_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_727_);
if (v_isShared_732_ == 0)
{
lean_ctor_set(v___x_731_, 3, v_r_727_);
lean_ctor_set(v___x_731_, 2, v_v_511_);
lean_ctor_set(v___x_731_, 1, v_k_510_);
lean_ctor_set(v___x_731_, 0, v___x_649_);
v___x_735_ = v___x_731_;
goto v_reusejp_734_;
}
else
{
lean_object* v_reuseFailAlloc_739_; 
v_reuseFailAlloc_739_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_739_, 0, v___x_649_);
lean_ctor_set(v_reuseFailAlloc_739_, 1, v_k_510_);
lean_ctor_set(v_reuseFailAlloc_739_, 2, v_v_511_);
lean_ctor_set(v_reuseFailAlloc_739_, 3, v_r_727_);
lean_ctor_set(v_reuseFailAlloc_739_, 4, v_r_727_);
v___x_735_ = v_reuseFailAlloc_739_;
goto v_reusejp_734_;
}
v_reusejp_734_:
{
lean_object* v___x_737_; 
if (v_isShared_516_ == 0)
{
lean_ctor_set(v___x_515_, 4, v___x_735_);
lean_ctor_set(v___x_515_, 3, v_l_726_);
lean_ctor_set(v___x_515_, 2, v_v_729_);
lean_ctor_set(v___x_515_, 1, v_k_728_);
lean_ctor_set(v___x_515_, 0, v___x_733_);
v___x_737_ = v___x_515_;
goto v_reusejp_736_;
}
else
{
lean_object* v_reuseFailAlloc_738_; 
v_reuseFailAlloc_738_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_738_, 0, v___x_733_);
lean_ctor_set(v_reuseFailAlloc_738_, 1, v_k_728_);
lean_ctor_set(v_reuseFailAlloc_738_, 2, v_v_729_);
lean_ctor_set(v_reuseFailAlloc_738_, 3, v_l_726_);
lean_ctor_set(v_reuseFailAlloc_738_, 4, v___x_735_);
v___x_737_ = v_reuseFailAlloc_738_;
goto v_reusejp_736_;
}
v_reusejp_736_:
{
return v___x_737_;
}
}
}
}
else
{
lean_object* v_r_743_; 
v_r_743_ = lean_ctor_get(v_impl_648_, 4);
lean_inc(v_r_743_);
if (!lean_is_scalar(v_r_743_))
{
lean_object* v_k_744_; lean_object* v_v_745_; lean_object* v___x_747_; uint8_t v_isShared_748_; uint8_t v_isSharedCheck_768_; 
lean_inc(v_l_726_);
v_k_744_ = lean_ctor_get(v_impl_648_, 1);
v_v_745_ = lean_ctor_get(v_impl_648_, 2);
v_isSharedCheck_768_ = !lean_is_exclusive(v_impl_648_);
if (v_isSharedCheck_768_ == 0)
{
lean_object* v_unused_769_; lean_object* v_unused_770_; lean_object* v_unused_771_; 
v_unused_769_ = lean_ctor_get(v_impl_648_, 4);
lean_dec(v_unused_769_);
v_unused_770_ = lean_ctor_get(v_impl_648_, 3);
lean_dec(v_unused_770_);
v_unused_771_ = lean_ctor_get(v_impl_648_, 0);
lean_dec(v_unused_771_);
v___x_747_ = v_impl_648_;
v_isShared_748_ = v_isSharedCheck_768_;
goto v_resetjp_746_;
}
else
{
lean_inc(v_v_745_);
lean_inc(v_k_744_);
lean_dec(v_impl_648_);
v___x_747_ = lean_box(0);
v_isShared_748_ = v_isSharedCheck_768_;
goto v_resetjp_746_;
}
v_resetjp_746_:
{
lean_object* v_k_749_; lean_object* v_v_750_; lean_object* v___x_752_; uint8_t v_isShared_753_; uint8_t v_isSharedCheck_764_; 
v_k_749_ = lean_ctor_get(v_r_743_, 1);
v_v_750_ = lean_ctor_get(v_r_743_, 2);
v_isSharedCheck_764_ = !lean_is_exclusive(v_r_743_);
if (v_isSharedCheck_764_ == 0)
{
lean_object* v_unused_765_; lean_object* v_unused_766_; lean_object* v_unused_767_; 
v_unused_765_ = lean_ctor_get(v_r_743_, 4);
lean_dec(v_unused_765_);
v_unused_766_ = lean_ctor_get(v_r_743_, 3);
lean_dec(v_unused_766_);
v_unused_767_ = lean_ctor_get(v_r_743_, 0);
lean_dec(v_unused_767_);
v___x_752_ = v_r_743_;
v_isShared_753_ = v_isSharedCheck_764_;
goto v_resetjp_751_;
}
else
{
lean_inc(v_v_750_);
lean_inc(v_k_749_);
lean_dec(v_r_743_);
v___x_752_ = lean_box(0);
v_isShared_753_ = v_isSharedCheck_764_;
goto v_resetjp_751_;
}
v_resetjp_751_:
{
lean_object* v___x_754_; lean_object* v___x_756_; 
v___x_754_ = lean_unsigned_to_nat(3u);
if (v_isShared_753_ == 0)
{
lean_ctor_set(v___x_752_, 4, v_l_726_);
lean_ctor_set(v___x_752_, 3, v_l_726_);
lean_ctor_set(v___x_752_, 2, v_v_745_);
lean_ctor_set(v___x_752_, 1, v_k_744_);
lean_ctor_set(v___x_752_, 0, v___x_649_);
v___x_756_ = v___x_752_;
goto v_reusejp_755_;
}
else
{
lean_object* v_reuseFailAlloc_763_; 
v_reuseFailAlloc_763_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_763_, 0, v___x_649_);
lean_ctor_set(v_reuseFailAlloc_763_, 1, v_k_744_);
lean_ctor_set(v_reuseFailAlloc_763_, 2, v_v_745_);
lean_ctor_set(v_reuseFailAlloc_763_, 3, v_l_726_);
lean_ctor_set(v_reuseFailAlloc_763_, 4, v_l_726_);
v___x_756_ = v_reuseFailAlloc_763_;
goto v_reusejp_755_;
}
v_reusejp_755_:
{
lean_object* v___x_758_; 
if (v_isShared_748_ == 0)
{
lean_ctor_set(v___x_747_, 4, v_l_726_);
lean_ctor_set(v___x_747_, 2, v_v_511_);
lean_ctor_set(v___x_747_, 1, v_k_510_);
lean_ctor_set(v___x_747_, 0, v___x_649_);
v___x_758_ = v___x_747_;
goto v_reusejp_757_;
}
else
{
lean_object* v_reuseFailAlloc_762_; 
v_reuseFailAlloc_762_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_762_, 0, v___x_649_);
lean_ctor_set(v_reuseFailAlloc_762_, 1, v_k_510_);
lean_ctor_set(v_reuseFailAlloc_762_, 2, v_v_511_);
lean_ctor_set(v_reuseFailAlloc_762_, 3, v_l_726_);
lean_ctor_set(v_reuseFailAlloc_762_, 4, v_l_726_);
v___x_758_ = v_reuseFailAlloc_762_;
goto v_reusejp_757_;
}
v_reusejp_757_:
{
lean_object* v___x_760_; 
if (v_isShared_516_ == 0)
{
lean_ctor_set(v___x_515_, 4, v___x_758_);
lean_ctor_set(v___x_515_, 3, v___x_756_);
lean_ctor_set(v___x_515_, 2, v_v_750_);
lean_ctor_set(v___x_515_, 1, v_k_749_);
lean_ctor_set(v___x_515_, 0, v___x_754_);
v___x_760_ = v___x_515_;
goto v_reusejp_759_;
}
else
{
lean_object* v_reuseFailAlloc_761_; 
v_reuseFailAlloc_761_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_761_, 0, v___x_754_);
lean_ctor_set(v_reuseFailAlloc_761_, 1, v_k_749_);
lean_ctor_set(v_reuseFailAlloc_761_, 2, v_v_750_);
lean_ctor_set(v_reuseFailAlloc_761_, 3, v___x_756_);
lean_ctor_set(v_reuseFailAlloc_761_, 4, v___x_758_);
v___x_760_ = v_reuseFailAlloc_761_;
goto v_reusejp_759_;
}
v_reusejp_759_:
{
return v___x_760_;
}
}
}
}
}
}
else
{
lean_object* v___x_772_; lean_object* v___x_774_; 
v___x_772_ = lean_unsigned_to_nat(2u);
if (v_isShared_516_ == 0)
{
lean_ctor_set(v___x_515_, 4, v_r_743_);
lean_ctor_set(v___x_515_, 3, v_impl_648_);
lean_ctor_set(v___x_515_, 0, v___x_772_);
v___x_774_ = v___x_515_;
goto v_reusejp_773_;
}
else
{
lean_object* v_reuseFailAlloc_775_; 
v_reuseFailAlloc_775_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_775_, 0, v___x_772_);
lean_ctor_set(v_reuseFailAlloc_775_, 1, v_k_510_);
lean_ctor_set(v_reuseFailAlloc_775_, 2, v_v_511_);
lean_ctor_set(v_reuseFailAlloc_775_, 3, v_impl_648_);
lean_ctor_set(v_reuseFailAlloc_775_, 4, v_r_743_);
v___x_774_ = v_reuseFailAlloc_775_;
goto v_reusejp_773_;
}
v_reusejp_773_:
{
return v___x_774_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_777_; lean_object* v___x_778_; 
v___x_777_ = lean_unsigned_to_nat(1u);
v___x_778_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_778_, 0, v___x_777_);
lean_ctor_set(v___x_778_, 1, v_k_506_);
lean_ctor_set(v___x_778_, 2, v_v_507_);
lean_ctor_set(v___x_778_, 3, v_t_508_);
lean_ctor_set(v___x_778_, 4, v_t_508_);
return v___x_778_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg___lam__0(lean_object* v___y_779_){
_start:
{
lean_object* v___x_781_; lean_object* v_producers_782_; lean_object* v_waiters_783_; lean_object* v_capacity_784_; lean_object* v_size_785_; lean_object* v_buffer_786_; lean_object* v_write_787_; lean_object* v_read_788_; lean_object* v_receivers_789_; lean_object* v_nextId_790_; uint8_t v_closed_791_; lean_object* v_pos_792_; lean_object* v___x_794_; uint8_t v_isShared_795_; uint8_t v_isSharedCheck_804_; 
v___x_781_ = lean_st_ref_take(v___y_779_);
v_producers_782_ = lean_ctor_get(v___x_781_, 0);
v_waiters_783_ = lean_ctor_get(v___x_781_, 1);
v_capacity_784_ = lean_ctor_get(v___x_781_, 2);
v_size_785_ = lean_ctor_get(v___x_781_, 3);
v_buffer_786_ = lean_ctor_get(v___x_781_, 4);
v_write_787_ = lean_ctor_get(v___x_781_, 5);
v_read_788_ = lean_ctor_get(v___x_781_, 6);
v_receivers_789_ = lean_ctor_get(v___x_781_, 7);
v_nextId_790_ = lean_ctor_get(v___x_781_, 8);
v_closed_791_ = lean_ctor_get_uint8(v___x_781_, sizeof(void*)*10);
v_pos_792_ = lean_ctor_get(v___x_781_, 9);
v_isSharedCheck_804_ = !lean_is_exclusive(v___x_781_);
if (v_isSharedCheck_804_ == 0)
{
v___x_794_ = v___x_781_;
v_isShared_795_ = v_isSharedCheck_804_;
goto v_resetjp_793_;
}
else
{
lean_inc(v_pos_792_);
lean_inc(v_nextId_790_);
lean_inc(v_receivers_789_);
lean_inc(v_read_788_);
lean_inc(v_write_787_);
lean_inc(v_buffer_786_);
lean_inc(v_size_785_);
lean_inc(v_capacity_784_);
lean_inc(v_waiters_783_);
lean_inc(v_producers_782_);
lean_dec(v___x_781_);
v___x_794_ = lean_box(0);
v_isShared_795_ = v_isSharedCheck_804_;
goto v_resetjp_793_;
}
v_resetjp_793_:
{
lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_800_; 
lean_inc(v_pos_792_);
lean_inc(v_nextId_790_);
v___x_796_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__0___redArg(v_nextId_790_, v_pos_792_, v_receivers_789_);
v___x_797_ = lean_unsigned_to_nat(1u);
v___x_798_ = lean_nat_add(v_nextId_790_, v___x_797_);
if (v_isShared_795_ == 0)
{
lean_ctor_set(v___x_794_, 8, v___x_798_);
lean_ctor_set(v___x_794_, 7, v___x_796_);
v___x_800_ = v___x_794_;
goto v_reusejp_799_;
}
else
{
lean_object* v_reuseFailAlloc_803_; 
v_reuseFailAlloc_803_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_803_, 0, v_producers_782_);
lean_ctor_set(v_reuseFailAlloc_803_, 1, v_waiters_783_);
lean_ctor_set(v_reuseFailAlloc_803_, 2, v_capacity_784_);
lean_ctor_set(v_reuseFailAlloc_803_, 3, v_size_785_);
lean_ctor_set(v_reuseFailAlloc_803_, 4, v_buffer_786_);
lean_ctor_set(v_reuseFailAlloc_803_, 5, v_write_787_);
lean_ctor_set(v_reuseFailAlloc_803_, 6, v_read_788_);
lean_ctor_set(v_reuseFailAlloc_803_, 7, v___x_796_);
lean_ctor_set(v_reuseFailAlloc_803_, 8, v___x_798_);
lean_ctor_set(v_reuseFailAlloc_803_, 9, v_pos_792_);
lean_ctor_set_uint8(v_reuseFailAlloc_803_, sizeof(void*)*10, v_closed_791_);
v___x_800_ = v_reuseFailAlloc_803_;
goto v_reusejp_799_;
}
v_reusejp_799_:
{
lean_object* v___x_801_; uint8_t v_tag_802_; 
v___x_801_ = lean_st_ref_put(v___y_779_, v___x_800_);
v_tag_802_ = 0;
struct lean_results_1 _res = {v_nextId_790_, v_tag_802_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg___lam__0___boxed(lean_object* v___y_805_, lean_object* v___y_806_){
_start:
{
lean_object* v_res_807_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg___lam__0(v___y_805_);
v_res_807_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_807_, 0, _res.v0);
}
lean_dec(v___y_805_);
return v_res_807_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg(lean_object* v_bd_809_){
_start:
{
lean_object* v___f_811_; lean_object* v___y_812_; uint8_t v___y_813_; 
v___f_811_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg___closed__0));
lean_inc_ref(v_bd_809_);
{
struct lean_results_1 _res = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1___redArg(v_bd_809_, v___f_811_);
v___y_812_ = _res.v0;
v___y_813_ = _res.v1;
}
if (v___y_813_ == 0)
{
lean_object* v___x_814_; uint8_t v_tag_815_; 
v___x_814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_814_, 0, v_bd_809_);
lean_ctor_set(v___x_814_, 1, v___y_812_);
v_tag_815_ = 0;
struct lean_results_1 _res = {v___x_814_, v_tag_815_};
return _res;
}
else
{
uint8_t v_tag_816_; 
lean_dec_ref(v_bd_809_);
v_tag_816_ = 1;
struct lean_results_1 _res = {v___y_812_, v_tag_816_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg___boxed(lean_object* v_bd_817_, lean_object* v_a_818_){
_start:
{
lean_object* v_res_819_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg(v_bd_817_);
v_res_819_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_819_, 0, _res.v0);
}
return v_res_819_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe(lean_object* v_00_u03b1_820_, lean_object* v_bd_821_){
_start:
{
return l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg(v_bd_821_);
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___boxed(lean_object* v_00_u03b1_825_, lean_object* v_bd_826_, lean_object* v_a_827_){
_start:
{
lean_object* v_res_828_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe(v_00_u03b1_825_, v_bd_826_);
v_res_828_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_828_, 0, _res.v0);
}
return v_res_828_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__0(lean_object* v_00_u03b2_829_, lean_object* v_k_830_, lean_object* v_v_831_, lean_object* v_t_832_, lean_object* v_hl_833_){
_start:
{
lean_object* v___x_834_; 
v___x_834_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__0___redArg(v_k_830_, v_v_831_, v_t_832_);
return v___x_834_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___redArg___lam__0(lean_object* v_toApplicative_835_, lean_object* v_a_836_){
_start:
{
lean_object* v_size_837_; lean_object* v_toPure_838_; lean_object* v___x_839_; uint8_t v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; 
v_size_837_ = lean_ctor_get(v_a_836_, 3);
v_toPure_838_ = lean_ctor_get(v_toApplicative_835_, 1);
lean_inc(v_toPure_838_);
lean_dec_ref(v_toApplicative_835_);
v___x_839_ = lean_unsigned_to_nat(0u);
v___x_840_ = lean_nat_dec_eq(v_size_837_, v___x_839_);
v___x_841_ = lean_box(v___x_840_);
v___x_842_ = lean_apply_2(v_toPure_838_, lean_box(0), v___x_841_);
return v___x_842_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___redArg___lam__0___boxed(lean_object* v_toApplicative_843_, lean_object* v_a_844_){
_start:
{
lean_object* v_res_845_; 
v_res_845_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___redArg___lam__0(v_toApplicative_843_, v_a_844_);
lean_dec_ref(v_a_844_);
return v_res_845_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___redArg(lean_object* v_inst_846_, lean_object* v_inst_847_, lean_object* v_a_848_){
_start:
{
lean_object* v_toApplicative_849_; lean_object* v_toBind_850_; lean_object* v___f_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; 
v_toApplicative_849_ = lean_ctor_get(v_inst_846_, 0);
lean_inc_ref(v_toApplicative_849_);
v_toBind_850_ = lean_ctor_get(v_inst_846_, 1);
lean_inc(v_toBind_850_);
lean_dec_ref(v_inst_846_);
v___f_851_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_851_, 0, v_toApplicative_849_);
lean_inc(v_a_848_);
v___x_852_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_852_, 0, lean_box(0));
lean_closure_set(v___x_852_, 1, lean_box(0));
lean_closure_set(v___x_852_, 2, v_a_848_);
v___x_853_ = lean_apply_2(v_inst_847_, lean_box(0), v___x_852_);
v___x_854_ = lean_apply_4(v_toBind_850_, lean_box(0), lean_box(0), v___x_853_, v___f_851_);
return v___x_854_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___redArg___boxed(lean_object* v_inst_855_, lean_object* v_inst_856_, lean_object* v_a_857_){
_start:
{
lean_object* v_res_858_; 
v_res_858_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___redArg(v_inst_855_, v_inst_856_, v_a_857_);
lean_dec(v_a_857_);
return v_res_858_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty(lean_object* v_m_859_, lean_object* v_00_u03b1_860_, lean_object* v_inst_861_, lean_object* v_inst_862_, lean_object* v_a_863_){
_start:
{
lean_object* v___x_864_; 
v___x_864_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___redArg(v_inst_861_, v_inst_862_, v_a_863_);
return v___x_864_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___boxed(lean_object* v_m_865_, lean_object* v_00_u03b1_866_, lean_object* v_inst_867_, lean_object* v_inst_868_, lean_object* v_a_869_){
_start:
{
lean_object* v_res_870_; 
v_res_870_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty(v_m_865_, v_00_u03b1_866_, v_inst_867_, v_inst_868_, v_a_869_);
lean_dec(v_a_869_);
return v_res_870_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Broadcast_0__Std_Bounded_isFull___redArg(lean_object* v_a_871_){
_start:
{
lean_object* v___x_873_; lean_object* v_capacity_874_; lean_object* v_size_875_; uint8_t v___x_876_; 
v___x_873_ = lean_st_ref_get(v_a_871_);
v_capacity_874_ = lean_ctor_get(v___x_873_, 2);
lean_inc(v_capacity_874_);
v_size_875_ = lean_ctor_get(v___x_873_, 3);
lean_inc(v_size_875_);
lean_dec(v___x_873_);
v___x_876_ = lean_nat_dec_le(v_capacity_874_, v_size_875_);
lean_dec(v_size_875_);
lean_dec(v_capacity_874_);
return v___x_876_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isFull___redArg___boxed(lean_object* v_a_877_, lean_object* v_a_878_){
_start:
{
uint8_t v_res_879_; lean_object* v_r_880_; 
v_res_879_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isFull___redArg(v_a_877_);
lean_dec(v_a_877_);
v_r_880_ = lean_box(v_res_879_);
return v_r_880_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Broadcast_0__Std_Bounded_isFull(lean_object* v_00_u03b1_881_, lean_object* v_a_882_){
_start:
{
uint8_t v___x_884_; 
v___x_884_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isFull___redArg(v_a_882_);
return v___x_884_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isFull___boxed(lean_object* v_00_u03b1_885_, lean_object* v_a_886_, lean_object* v_a_887_){
_start:
{
uint8_t v_res_888_; lean_object* v_r_889_; 
v_res_888_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isFull(v_00_u03b1_885_, v_a_886_);
lean_dec(v_a_886_);
v_r_889_ = lean_box(v_res_888_);
return v_r_889_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_enqueue___redArg(lean_object* v_value_890_, lean_object* v_st_891_){
_start:
{
lean_object* v_producers_893_; lean_object* v_waiters_894_; lean_object* v_capacity_895_; lean_object* v_size_896_; lean_object* v_buffer_897_; lean_object* v_write_898_; lean_object* v_read_899_; lean_object* v_receivers_900_; lean_object* v_nextId_901_; uint8_t v_closed_902_; lean_object* v_pos_903_; lean_object* v___x_905_; uint8_t v_isShared_906_; uint8_t v_isSharedCheck_923_; 
v_producers_893_ = lean_ctor_get(v_st_891_, 0);
v_waiters_894_ = lean_ctor_get(v_st_891_, 1);
v_capacity_895_ = lean_ctor_get(v_st_891_, 2);
v_size_896_ = lean_ctor_get(v_st_891_, 3);
v_buffer_897_ = lean_ctor_get(v_st_891_, 4);
v_write_898_ = lean_ctor_get(v_st_891_, 5);
v_read_899_ = lean_ctor_get(v_st_891_, 6);
v_receivers_900_ = lean_ctor_get(v_st_891_, 7);
v_nextId_901_ = lean_ctor_get(v_st_891_, 8);
v_closed_902_ = lean_ctor_get_uint8(v_st_891_, sizeof(void*)*10);
v_pos_903_ = lean_ctor_get(v_st_891_, 9);
v_isSharedCheck_923_ = !lean_is_exclusive(v_st_891_);
if (v_isSharedCheck_923_ == 0)
{
v___x_905_ = v_st_891_;
v_isShared_906_ = v_isSharedCheck_923_;
goto v_resetjp_904_;
}
else
{
lean_inc(v_pos_903_);
lean_inc(v_nextId_901_);
lean_inc(v_receivers_900_);
lean_inc(v_read_899_);
lean_inc(v_write_898_);
lean_inc(v_buffer_897_);
lean_inc(v_size_896_);
lean_inc(v_capacity_895_);
lean_inc(v_waiters_894_);
lean_inc(v_producers_893_);
lean_dec(v_st_891_);
v___x_905_ = lean_box(0);
v_isShared_906_ = v_isSharedCheck_923_;
goto v_resetjp_904_;
}
v_resetjp_904_:
{
lean_object* v_tailRef_907_; lean_object* v___x_908_; lean_object* v___y_910_; 
v_tailRef_907_ = lean_array_fget_borrowed(v_buffer_897_, v_write_898_);
v___x_908_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_908_, 0, v_value_890_);
if (!lean_is_scalar(v_receivers_900_))
{
lean_object* v_size_921_; 
v_size_921_ = lean_ctor_get(v_receivers_900_, 0);
lean_inc(v_size_921_);
v___y_910_ = v_size_921_;
goto v___jp_909_;
}
else
{
lean_object* v___x_922_; 
v___x_922_ = lean_unsigned_to_nat(0u);
v___y_910_ = v___x_922_;
goto v___jp_909_;
}
v___jp_909_:
{
lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_919_; 
lean_inc(v_pos_903_);
v___x_911_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_911_, 0, v___x_908_);
lean_ctor_set(v___x_911_, 1, v_pos_903_);
lean_ctor_set(v___x_911_, 2, v___y_910_);
v___x_912_ = lean_st_ref_swap(v_tailRef_907_, v___x_911_);
lean_dec(v___x_912_);
v___x_913_ = lean_unsigned_to_nat(1u);
v___x_914_ = lean_nat_add(v_write_898_, v___x_913_);
lean_dec(v_write_898_);
v___x_915_ = lean_nat_mod(v___x_914_, v_capacity_895_);
lean_dec(v___x_914_);
v___x_916_ = lean_nat_add(v_size_896_, v___x_913_);
lean_dec(v_size_896_);
v___x_917_ = lean_nat_add(v_pos_903_, v___x_913_);
lean_dec(v_pos_903_);
if (v_isShared_906_ == 0)
{
lean_ctor_set(v___x_905_, 9, v___x_917_);
lean_ctor_set(v___x_905_, 5, v___x_915_);
lean_ctor_set(v___x_905_, 3, v___x_916_);
v___x_919_ = v___x_905_;
goto v_reusejp_918_;
}
else
{
lean_object* v_reuseFailAlloc_920_; 
v_reuseFailAlloc_920_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_920_, 0, v_producers_893_);
lean_ctor_set(v_reuseFailAlloc_920_, 1, v_waiters_894_);
lean_ctor_set(v_reuseFailAlloc_920_, 2, v_capacity_895_);
lean_ctor_set(v_reuseFailAlloc_920_, 3, v___x_916_);
lean_ctor_set(v_reuseFailAlloc_920_, 4, v_buffer_897_);
lean_ctor_set(v_reuseFailAlloc_920_, 5, v___x_915_);
lean_ctor_set(v_reuseFailAlloc_920_, 6, v_read_899_);
lean_ctor_set(v_reuseFailAlloc_920_, 7, v_receivers_900_);
lean_ctor_set(v_reuseFailAlloc_920_, 8, v_nextId_901_);
lean_ctor_set(v_reuseFailAlloc_920_, 9, v___x_917_);
lean_ctor_set_uint8(v_reuseFailAlloc_920_, sizeof(void*)*10, v_closed_902_);
v___x_919_ = v_reuseFailAlloc_920_;
goto v_reusejp_918_;
}
v_reusejp_918_:
{
return v___x_919_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_enqueue___redArg___boxed(lean_object* v_value_924_, lean_object* v_st_925_, lean_object* v_a_926_){
_start:
{
lean_object* v_res_927_; 
v_res_927_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_enqueue___redArg(v_value_924_, v_st_925_);
return v_res_927_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_enqueue(lean_object* v_00_u03b1_928_, lean_object* v_value_929_, lean_object* v_st_930_){
_start:
{
lean_object* v___x_932_; 
v___x_932_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_enqueue___redArg(v_value_929_, v_st_930_);
return v___x_932_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_enqueue___boxed(lean_object* v_00_u03b1_933_, lean_object* v_value_934_, lean_object* v_st_935_, lean_object* v_a_936_){
_start:
{
lean_object* v_res_937_; 
v_res_937_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_enqueue(v_00_u03b1_933_, v_value_934_, v_st_935_);
return v_res_937_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_dequeue___redArg(lean_object* v_st_938_){
_start:
{
lean_object* v_producers_939_; lean_object* v_waiters_940_; lean_object* v_capacity_941_; lean_object* v_size_942_; lean_object* v_buffer_943_; lean_object* v_write_944_; lean_object* v_read_945_; lean_object* v_receivers_946_; lean_object* v_nextId_947_; uint8_t v_closed_948_; lean_object* v_pos_949_; lean_object* v___x_951_; uint8_t v_isShared_952_; uint8_t v_isSharedCheck_960_; 
v_producers_939_ = lean_ctor_get(v_st_938_, 0);
v_waiters_940_ = lean_ctor_get(v_st_938_, 1);
v_capacity_941_ = lean_ctor_get(v_st_938_, 2);
v_size_942_ = lean_ctor_get(v_st_938_, 3);
v_buffer_943_ = lean_ctor_get(v_st_938_, 4);
v_write_944_ = lean_ctor_get(v_st_938_, 5);
v_read_945_ = lean_ctor_get(v_st_938_, 6);
v_receivers_946_ = lean_ctor_get(v_st_938_, 7);
v_nextId_947_ = lean_ctor_get(v_st_938_, 8);
v_closed_948_ = lean_ctor_get_uint8(v_st_938_, sizeof(void*)*10);
v_pos_949_ = lean_ctor_get(v_st_938_, 9);
v_isSharedCheck_960_ = !lean_is_exclusive(v_st_938_);
if (v_isSharedCheck_960_ == 0)
{
v___x_951_ = v_st_938_;
v_isShared_952_ = v_isSharedCheck_960_;
goto v_resetjp_950_;
}
else
{
lean_inc(v_pos_949_);
lean_inc(v_nextId_947_);
lean_inc(v_receivers_946_);
lean_inc(v_read_945_);
lean_inc(v_write_944_);
lean_inc(v_buffer_943_);
lean_inc(v_size_942_);
lean_inc(v_capacity_941_);
lean_inc(v_waiters_940_);
lean_inc(v_producers_939_);
lean_dec(v_st_938_);
v___x_951_ = lean_box(0);
v_isShared_952_ = v_isSharedCheck_960_;
goto v_resetjp_950_;
}
v_resetjp_950_:
{
lean_object* v___x_953_; lean_object* v_size_954_; lean_object* v___x_955_; lean_object* v_read_956_; lean_object* v___x_958_; 
v___x_953_ = lean_unsigned_to_nat(1u);
v_size_954_ = lean_nat_sub(v_size_942_, v___x_953_);
lean_dec(v_size_942_);
v___x_955_ = lean_nat_add(v_read_945_, v___x_953_);
lean_dec(v_read_945_);
v_read_956_ = lean_nat_mod(v___x_955_, v_capacity_941_);
lean_dec(v___x_955_);
if (v_isShared_952_ == 0)
{
lean_ctor_set(v___x_951_, 6, v_read_956_);
lean_ctor_set(v___x_951_, 3, v_size_954_);
v___x_958_ = v___x_951_;
goto v_reusejp_957_;
}
else
{
lean_object* v_reuseFailAlloc_959_; 
v_reuseFailAlloc_959_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_959_, 0, v_producers_939_);
lean_ctor_set(v_reuseFailAlloc_959_, 1, v_waiters_940_);
lean_ctor_set(v_reuseFailAlloc_959_, 2, v_capacity_941_);
lean_ctor_set(v_reuseFailAlloc_959_, 3, v_size_954_);
lean_ctor_set(v_reuseFailAlloc_959_, 4, v_buffer_943_);
lean_ctor_set(v_reuseFailAlloc_959_, 5, v_write_944_);
lean_ctor_set(v_reuseFailAlloc_959_, 6, v_read_956_);
lean_ctor_set(v_reuseFailAlloc_959_, 7, v_receivers_946_);
lean_ctor_set(v_reuseFailAlloc_959_, 8, v_nextId_947_);
lean_ctor_set(v_reuseFailAlloc_959_, 9, v_pos_949_);
lean_ctor_set_uint8(v_reuseFailAlloc_959_, sizeof(void*)*10, v_closed_948_);
v___x_958_ = v_reuseFailAlloc_959_;
goto v_reusejp_957_;
}
v_reusejp_957_:
{
return v___x_958_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_dequeue(lean_object* v_00_u03b1_961_, lean_object* v_st_962_){
_start:
{
lean_object* v___x_963_; 
v___x_963_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_dequeue___redArg(v_st_962_);
return v___x_963_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___redArg___lam__0(lean_object* v_toApplicative_964_, lean_object* v_place_965_, lean_object* v_a_966_){
_start:
{
lean_object* v_capacity_967_; lean_object* v_buffer_968_; lean_object* v_toPure_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; 
v_capacity_967_ = lean_ctor_get(v_a_966_, 2);
v_buffer_968_ = lean_ctor_get(v_a_966_, 4);
v_toPure_969_ = lean_ctor_get(v_toApplicative_964_, 1);
lean_inc(v_toPure_969_);
lean_dec_ref(v_toApplicative_964_);
v___x_970_ = lean_nat_mod(v_place_965_, v_capacity_967_);
v___x_971_ = lean_array_fget_borrowed(v_buffer_968_, v___x_970_);
lean_dec(v___x_970_);
lean_inc(v___x_971_);
v___x_972_ = lean_apply_2(v_toPure_969_, lean_box(0), v___x_971_);
return v___x_972_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___redArg___lam__0___boxed(lean_object* v_toApplicative_973_, lean_object* v_place_974_, lean_object* v_a_975_){
_start:
{
lean_object* v_res_976_; 
v_res_976_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___redArg___lam__0(v_toApplicative_973_, v_place_974_, v_a_975_);
lean_dec_ref(v_a_975_);
lean_dec(v_place_974_);
return v_res_976_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___redArg(lean_object* v_inst_977_, lean_object* v_inst_978_, lean_object* v_place_979_, lean_object* v_a_980_){
_start:
{
lean_object* v_toApplicative_981_; lean_object* v_toBind_982_; lean_object* v___f_983_; lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; 
v_toApplicative_981_ = lean_ctor_get(v_inst_977_, 0);
lean_inc_ref(v_toApplicative_981_);
v_toBind_982_ = lean_ctor_get(v_inst_977_, 1);
lean_inc(v_toBind_982_);
lean_dec_ref(v_inst_977_);
v___f_983_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_983_, 0, v_toApplicative_981_);
lean_closure_set(v___f_983_, 1, v_place_979_);
lean_inc(v_a_980_);
v___x_984_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_984_, 0, lean_box(0));
lean_closure_set(v___x_984_, 1, lean_box(0));
lean_closure_set(v___x_984_, 2, v_a_980_);
v___x_985_ = lean_apply_2(v_inst_978_, lean_box(0), v___x_984_);
v___x_986_ = lean_apply_4(v_toBind_982_, lean_box(0), lean_box(0), v___x_985_, v___f_983_);
return v___x_986_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___redArg___boxed(lean_object* v_inst_987_, lean_object* v_inst_988_, lean_object* v_place_989_, lean_object* v_a_990_){
_start:
{
lean_object* v_res_991_; 
v_res_991_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___redArg(v_inst_987_, v_inst_988_, v_place_989_, v_a_990_);
lean_dec(v_a_990_);
return v_res_991_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot(lean_object* v_m_992_, lean_object* v_00_u03b1_993_, lean_object* v_inst_994_, lean_object* v_inst_995_, lean_object* v_place_996_, lean_object* v_a_997_){
_start:
{
lean_object* v___x_998_; 
v___x_998_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___redArg(v_inst_994_, v_inst_995_, v_place_996_, v_a_997_);
return v___x_998_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___boxed(lean_object* v_m_999_, lean_object* v_00_u03b1_1000_, lean_object* v_inst_1001_, lean_object* v_inst_1002_, lean_object* v_place_1003_, lean_object* v_a_1004_){
_start:
{
lean_object* v_res_1005_; 
v_res_1005_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot(v_m_999_, v_00_u03b1_1000_, v_inst_1001_, v_inst_1002_, v_place_1003_, v_a_1004_);
lean_dec(v_a_1004_);
return v_res_1005_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27_spec__0___redArg(lean_object* v_as_1006_, size_t v_sz_1007_, size_t v_i_1008_, lean_object* v_b_1009_){
_start:
{
uint8_t v___x_1011_; 
v___x_1011_ = lean_usize_dec_lt(v_i_1008_, v_sz_1007_);
if (v___x_1011_ == 0)
{
return v_b_1009_;
}
else
{
lean_object* v___x_1012_; lean_object* v_a_1013_; lean_object* v___x_1014_; size_t v___x_1015_; size_t v___x_1016_; 
v___x_1012_ = lean_box(0);
v_a_1013_ = lean_array_uget_borrowed(v_as_1006_, v_i_1008_);
v___x_1014_ = l___private_Std_Sync_Broadcast_0__Std_Broadcast_Consumer_resolve___redArg(v_a_1013_, v___x_1011_);
v___x_1015_ = ((size_t)1ULL);
v___x_1016_ = lean_usize_add(v_i_1008_, v___x_1015_);
v_i_1008_ = v___x_1016_;
v_b_1009_ = v___x_1012_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27_spec__0___redArg___boxed(lean_object* v_as_1018_, lean_object* v_sz_1019_, lean_object* v_i_1020_, lean_object* v_b_1021_, lean_object* v___y_1022_){
_start:
{
size_t v_sz_boxed_1023_; size_t v_i_boxed_1024_; lean_object* v_res_1025_; 
v_sz_boxed_1023_ = lean_unbox_usize(v_sz_1019_);
lean_dec(v_sz_1019_);
v_i_boxed_1024_ = lean_unbox_usize(v_i_1020_);
lean_dec(v_i_1020_);
v_res_1025_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27_spec__0___redArg(v_as_1018_, v_sz_boxed_1023_, v_i_boxed_1024_, v_b_1021_);
lean_dec_ref(v_as_1018_);
return v_res_1025_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27___redArg(lean_object* v_v_1026_, lean_object* v_a_1027_){
_start:
{
uint8_t v___x_1029_; 
v___x_1029_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isFull___redArg(v_a_1027_);
if (v___x_1029_ == 0)
{
lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v_producers_1032_; lean_object* v_waiters_1033_; lean_object* v_capacity_1034_; lean_object* v_size_1035_; lean_object* v_buffer_1036_; lean_object* v_write_1037_; lean_object* v_read_1038_; lean_object* v_receivers_1039_; lean_object* v_nextId_1040_; uint8_t v_closed_1041_; lean_object* v_pos_1042_; lean_object* v___x_1044_; uint8_t v_isShared_1045_; uint8_t v_isSharedCheck_1061_; 
v___x_1030_ = lean_st_ref_get(v_a_1027_);
v___x_1031_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_enqueue___redArg(v_v_1026_, v___x_1030_);
v_producers_1032_ = lean_ctor_get(v___x_1031_, 0);
v_waiters_1033_ = lean_ctor_get(v___x_1031_, 1);
v_capacity_1034_ = lean_ctor_get(v___x_1031_, 2);
v_size_1035_ = lean_ctor_get(v___x_1031_, 3);
v_buffer_1036_ = lean_ctor_get(v___x_1031_, 4);
v_write_1037_ = lean_ctor_get(v___x_1031_, 5);
v_read_1038_ = lean_ctor_get(v___x_1031_, 6);
v_receivers_1039_ = lean_ctor_get(v___x_1031_, 7);
v_nextId_1040_ = lean_ctor_get(v___x_1031_, 8);
v_closed_1041_ = lean_ctor_get_uint8(v___x_1031_, sizeof(void*)*10);
v_pos_1042_ = lean_ctor_get(v___x_1031_, 9);
v_isSharedCheck_1061_ = !lean_is_exclusive(v___x_1031_);
if (v_isSharedCheck_1061_ == 0)
{
v___x_1044_ = v___x_1031_;
v_isShared_1045_ = v_isSharedCheck_1061_;
goto v_resetjp_1043_;
}
else
{
lean_inc(v_pos_1042_);
lean_inc(v_nextId_1040_);
lean_inc(v_receivers_1039_);
lean_inc(v_read_1038_);
lean_inc(v_write_1037_);
lean_inc(v_buffer_1036_);
lean_inc(v_size_1035_);
lean_inc(v_capacity_1034_);
lean_inc(v_waiters_1033_);
lean_inc(v_producers_1032_);
lean_dec(v___x_1031_);
v___x_1044_ = lean_box(0);
v_isShared_1045_ = v_isSharedCheck_1061_;
goto v_resetjp_1043_;
}
v_resetjp_1043_:
{
lean_object* v___x_1046_; lean_object* v___x_1048_; 
v___x_1046_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__2, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__2_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__2);
lean_inc(v_receivers_1039_);
if (v_isShared_1045_ == 0)
{
lean_ctor_set(v___x_1044_, 1, v___x_1046_);
v___x_1048_ = v___x_1044_;
goto v_reusejp_1047_;
}
else
{
lean_object* v_reuseFailAlloc_1060_; 
v_reuseFailAlloc_1060_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_1060_, 0, v_producers_1032_);
lean_ctor_set(v_reuseFailAlloc_1060_, 1, v___x_1046_);
lean_ctor_set(v_reuseFailAlloc_1060_, 2, v_capacity_1034_);
lean_ctor_set(v_reuseFailAlloc_1060_, 3, v_size_1035_);
lean_ctor_set(v_reuseFailAlloc_1060_, 4, v_buffer_1036_);
lean_ctor_set(v_reuseFailAlloc_1060_, 5, v_write_1037_);
lean_ctor_set(v_reuseFailAlloc_1060_, 6, v_read_1038_);
lean_ctor_set(v_reuseFailAlloc_1060_, 7, v_receivers_1039_);
lean_ctor_set(v_reuseFailAlloc_1060_, 8, v_nextId_1040_);
lean_ctor_set(v_reuseFailAlloc_1060_, 9, v_pos_1042_);
lean_ctor_set_uint8(v_reuseFailAlloc_1060_, sizeof(void*)*10, v_closed_1041_);
v___x_1048_ = v_reuseFailAlloc_1060_;
goto v_reusejp_1047_;
}
v_reusejp_1047_:
{
lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; size_t v_sz_1052_; size_t v___x_1053_; lean_object* v___x_1054_; lean_object* v___y_1056_; 
v___x_1049_ = lean_st_ref_swap(v_a_1027_, v___x_1048_);
lean_dec(v___x_1049_);
v___x_1050_ = l_Std_Queue_toArray___redArg(v_waiters_1033_);
v___x_1051_ = lean_box(0);
v_sz_1052_ = lean_array_size(v___x_1050_);
v___x_1053_ = ((size_t)0ULL);
v___x_1054_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27_spec__0___redArg(v___x_1050_, v_sz_1052_, v___x_1053_, v___x_1051_);
lean_dec_ref(v___x_1050_);
if (!lean_is_scalar(v_receivers_1039_))
{
lean_object* v_size_1058_; 
v_size_1058_ = lean_ctor_get(v_receivers_1039_, 0);
lean_inc(v_size_1058_);
lean_dec_ref_known(v_receivers_1039_, 5);
v___y_1056_ = v_size_1058_;
goto v___jp_1055_;
}
else
{
lean_object* v___x_1059_; 
v___x_1059_ = lean_unsigned_to_nat(0u);
v___y_1056_ = v___x_1059_;
goto v___jp_1055_;
}
v___jp_1055_:
{
lean_object* v___x_1057_; 
v___x_1057_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1057_, 0, v___y_1056_);
return v___x_1057_;
}
}
}
}
else
{
lean_object* v___x_1062_; 
lean_dec(v_v_1026_);
v___x_1062_ = lean_box(0);
return v___x_1062_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27___redArg___boxed(lean_object* v_v_1063_, lean_object* v_a_1064_, lean_object* v_a_1065_){
_start:
{
lean_object* v_res_1066_; 
v_res_1066_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27___redArg(v_v_1063_, v_a_1064_);
lean_dec(v_a_1064_);
return v_res_1066_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27(lean_object* v_00_u03b1_1067_, lean_object* v_v_1068_, lean_object* v_a_1069_){
_start:
{
lean_object* v___x_1071_; 
v___x_1071_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27___redArg(v_v_1068_, v_a_1069_);
return v___x_1071_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27___boxed(lean_object* v_00_u03b1_1072_, lean_object* v_v_1073_, lean_object* v_a_1074_, lean_object* v_a_1075_){
_start:
{
lean_object* v_res_1076_; 
v_res_1076_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27(v_00_u03b1_1072_, v_v_1073_, v_a_1074_);
lean_dec(v_a_1074_);
return v_res_1076_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27_spec__0(lean_object* v_00_u03b1_1077_, lean_object* v_as_1078_, size_t v_sz_1079_, size_t v_i_1080_, lean_object* v_b_1081_, lean_object* v___y_1082_){
_start:
{
lean_object* v___x_1084_; 
v___x_1084_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27_spec__0___redArg(v_as_1078_, v_sz_1079_, v_i_1080_, v_b_1081_);
return v___x_1084_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27_spec__0___boxed(lean_object* v_00_u03b1_1085_, lean_object* v_as_1086_, lean_object* v_sz_1087_, lean_object* v_i_1088_, lean_object* v_b_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_){
_start:
{
size_t v_sz_boxed_1092_; size_t v_i_boxed_1093_; lean_object* v_res_1094_; 
v_sz_boxed_1092_ = lean_unbox_usize(v_sz_1087_);
lean_dec(v_sz_1087_);
v_i_boxed_1093_ = lean_unbox_usize(v_i_1088_);
lean_dec(v_i_1088_);
v_res_1094_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27_spec__0(v_00_u03b1_1085_, v_as_1086_, v_sz_boxed_1092_, v_i_boxed_1093_, v_b_1089_, v___y_1090_);
lean_dec(v___y_1090_);
lean_dec_ref(v_as_1086_);
return v_res_1094_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0___redArg(lean_object* v_mutex_1095_, lean_object* v_k_1096_){
_start:
{
lean_object* v_ref_1098_; lean_object* v_mutex_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; 
v_ref_1098_ = lean_ctor_get(v_mutex_1095_, 0);
lean_inc(v_ref_1098_);
v_mutex_1099_ = lean_ctor_get(v_mutex_1095_, 1);
lean_inc(v_mutex_1099_);
lean_dec_ref(v_mutex_1095_);
v___x_1100_ = lean_io_basemutex_lock(v_mutex_1099_);
v___x_1101_ = lean_apply_2(v_k_1096_, v_ref_1098_, lean_box(0));
v___x_1102_ = lean_io_basemutex_unlock(v_mutex_1099_);
lean_dec(v_mutex_1099_);
return v___x_1101_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0___redArg___boxed(lean_object* v_mutex_1103_, lean_object* v_k_1104_, lean_object* v___y_1105_){
_start:
{
lean_object* v_res_1106_; 
v_res_1106_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0___redArg(v_mutex_1103_, v_k_1104_);
return v_res_1106_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0(lean_object* v_00_u03b1_1107_, lean_object* v_00_u03b2_1108_, lean_object* v_mutex_1109_, lean_object* v_k_1110_){
_start:
{
lean_object* v___x_1112_; 
v___x_1112_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0___redArg(v_mutex_1109_, v_k_1110_);
return v___x_1112_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0___boxed(lean_object* v_00_u03b1_1113_, lean_object* v_00_u03b2_1114_, lean_object* v_mutex_1115_, lean_object* v_k_1116_, lean_object* v___y_1117_){
_start:
{
lean_object* v_res_1118_; 
v_res_1118_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0(v_00_u03b1_1113_, v_00_u03b2_1114_, v_mutex_1115_, v_k_1116_);
return v_res_1118_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg___lam__0(lean_object* v_v_1121_, lean_object* v___y_1122_){
_start:
{
lean_object* v___x_1124_; uint8_t v_closed_1125_; 
v___x_1124_ = lean_st_ref_get(v___y_1122_);
v_closed_1125_ = lean_ctor_get_uint8(v___x_1124_, sizeof(void*)*10);
lean_dec(v___x_1124_);
if (v_closed_1125_ == 0)
{
lean_object* v___x_1126_; lean_object* v_receivers_1127_; 
v___x_1126_ = lean_st_ref_get(v___y_1122_);
v_receivers_1127_ = lean_ctor_get(v___x_1126_, 7);
lean_inc(v_receivers_1127_);
lean_dec(v___x_1126_);
if (!lean_is_scalar(v_receivers_1127_))
{
lean_object* v___x_1128_; 
lean_dec_ref_known(v_receivers_1127_, 5);
v___x_1128_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27___redArg(v_v_1121_, v___y_1122_);
return v___x_1128_;
}
else
{
lean_object* v___x_1129_; 
lean_dec(v_v_1121_);
v___x_1129_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg___lam__0___closed__0));
return v___x_1129_;
}
}
else
{
lean_object* v___x_1130_; 
lean_dec(v_v_1121_);
v___x_1130_ = lean_box(0);
return v___x_1130_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg___lam__0___boxed(lean_object* v_v_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_){
_start:
{
lean_object* v_res_1134_; 
v_res_1134_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg___lam__0(v_v_1131_, v___y_1132_);
lean_dec(v___y_1132_);
return v_res_1134_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg(lean_object* v_ch_1135_, lean_object* v_v_1136_){
_start:
{
lean_object* v___f_1138_; lean_object* v___x_1139_; 
v___f_1138_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1138_, 0, v_v_1136_);
v___x_1139_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0___redArg(v_ch_1135_, v___f_1138_);
return v___x_1139_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg___boxed(lean_object* v_ch_1140_, lean_object* v_v_1141_, lean_object* v_a_1142_){
_start:
{
lean_object* v_res_1143_; 
v_res_1143_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg(v_ch_1140_, v_v_1141_);
return v_res_1143_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend(lean_object* v_00_u03b1_1144_, lean_object* v_ch_1145_, lean_object* v_v_1146_){
_start:
{
lean_object* v___x_1148_; 
v___x_1148_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg(v_ch_1145_, v_v_1146_);
return v___x_1148_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___boxed(lean_object* v_00_u03b1_1149_, lean_object* v_ch_1150_, lean_object* v_v_1151_, lean_object* v_a_1152_){
_start:
{
lean_object* v_res_1153_; 
v_res_1153_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend(v_00_u03b1_1149_, v_ch_1150_, v_v_1151_);
return v_res_1153_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1156_; lean_object* v___x_1157_; 
v___x_1156_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__0));
v___x_1157_ = lean_task_pure(v___x_1156_);
return v___x_1157_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__3(void){
_start:
{
lean_object* v___x_1161_; lean_object* v___x_1162_; 
v___x_1161_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__2));
v___x_1162_ = lean_task_pure(v___x_1161_);
return v___x_1162_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1(lean_object* v_v_1163_, lean_object* v___f_1164_, lean_object* v___y_1165_){
_start:
{
lean_object* v___x_1167_; uint8_t v_closed_1168_; 
v___x_1167_ = lean_st_ref_get(v___y_1165_);
v_closed_1168_ = lean_ctor_get_uint8(v___x_1167_, sizeof(void*)*10);
lean_dec(v___x_1167_);
if (v_closed_1168_ == 0)
{
lean_object* v___x_1169_; lean_object* v_receivers_1170_; 
v___x_1169_ = lean_st_ref_get(v___y_1165_);
v_receivers_1170_ = lean_ctor_get(v___x_1169_, 7);
lean_inc(v_receivers_1170_);
lean_dec(v___x_1169_);
if (!lean_is_scalar(v_receivers_1170_))
{
lean_object* v___x_1171_; 
lean_dec_ref_known(v_receivers_1170_, 5);
v___x_1171_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27___redArg(v_v_1163_, v___y_1165_);
if (lean_obj_tag(v___x_1171_) == 1)
{
lean_object* v_val_1172_; lean_object* v___x_1174_; uint8_t v_isShared_1175_; uint8_t v_isSharedCheck_1180_; 
lean_dec_ref(v___f_1164_);
v_val_1172_ = lean_ctor_get(v___x_1171_, 0);
v_isSharedCheck_1180_ = !lean_is_exclusive(v___x_1171_);
if (v_isSharedCheck_1180_ == 0)
{
v___x_1174_ = v___x_1171_;
v_isShared_1175_ = v_isSharedCheck_1180_;
goto v_resetjp_1173_;
}
else
{
lean_inc(v_val_1172_);
lean_dec(v___x_1171_);
v___x_1174_ = lean_box(0);
v_isShared_1175_ = v_isSharedCheck_1180_;
goto v_resetjp_1173_;
}
v_resetjp_1173_:
{
lean_object* v___x_1177_; 
if (v_isShared_1175_ == 0)
{
v___x_1177_ = v___x_1174_;
goto v_reusejp_1176_;
}
else
{
lean_object* v_reuseFailAlloc_1179_; 
v_reuseFailAlloc_1179_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1179_, 0, v_val_1172_);
v___x_1177_ = v_reuseFailAlloc_1179_;
goto v_reusejp_1176_;
}
v_reusejp_1176_:
{
lean_object* v___x_1178_; 
v___x_1178_ = lean_task_pure(v___x_1177_);
return v___x_1178_;
}
}
}
else
{
lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v_producers_1183_; lean_object* v_waiters_1184_; lean_object* v_capacity_1185_; lean_object* v_size_1186_; lean_object* v_buffer_1187_; lean_object* v_write_1188_; lean_object* v_read_1189_; lean_object* v_receivers_1190_; lean_object* v_nextId_1191_; uint8_t v_closed_1192_; lean_object* v_pos_1193_; lean_object* v___x_1195_; uint8_t v_isShared_1196_; uint8_t v_isSharedCheck_1205_; 
lean_dec(v___x_1171_);
v___x_1181_ = lean_io_promise_new();
v___x_1182_ = lean_st_ref_take(v___y_1165_);
v_producers_1183_ = lean_ctor_get(v___x_1182_, 0);
v_waiters_1184_ = lean_ctor_get(v___x_1182_, 1);
v_capacity_1185_ = lean_ctor_get(v___x_1182_, 2);
v_size_1186_ = lean_ctor_get(v___x_1182_, 3);
v_buffer_1187_ = lean_ctor_get(v___x_1182_, 4);
v_write_1188_ = lean_ctor_get(v___x_1182_, 5);
v_read_1189_ = lean_ctor_get(v___x_1182_, 6);
v_receivers_1190_ = lean_ctor_get(v___x_1182_, 7);
v_nextId_1191_ = lean_ctor_get(v___x_1182_, 8);
v_closed_1192_ = lean_ctor_get_uint8(v___x_1182_, sizeof(void*)*10);
v_pos_1193_ = lean_ctor_get(v___x_1182_, 9);
v_isSharedCheck_1205_ = !lean_is_exclusive(v___x_1182_);
if (v_isSharedCheck_1205_ == 0)
{
v___x_1195_ = v___x_1182_;
v_isShared_1196_ = v_isSharedCheck_1205_;
goto v_resetjp_1194_;
}
else
{
lean_inc(v_pos_1193_);
lean_inc(v_nextId_1191_);
lean_inc(v_receivers_1190_);
lean_inc(v_read_1189_);
lean_inc(v_write_1188_);
lean_inc(v_buffer_1187_);
lean_inc(v_size_1186_);
lean_inc(v_capacity_1185_);
lean_inc(v_waiters_1184_);
lean_inc(v_producers_1183_);
lean_dec(v___x_1182_);
v___x_1195_ = lean_box(0);
v_isShared_1196_ = v_isSharedCheck_1205_;
goto v_resetjp_1194_;
}
v_resetjp_1194_:
{
lean_object* v___x_1197_; lean_object* v___x_1199_; 
lean_inc(v___x_1181_);
v___x_1197_ = l_Std_Queue_enqueue___redArg(v___x_1181_, v_producers_1183_);
if (v_isShared_1196_ == 0)
{
lean_ctor_set(v___x_1195_, 0, v___x_1197_);
v___x_1199_ = v___x_1195_;
goto v_reusejp_1198_;
}
else
{
lean_object* v_reuseFailAlloc_1204_; 
v_reuseFailAlloc_1204_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_1204_, 0, v___x_1197_);
lean_ctor_set(v_reuseFailAlloc_1204_, 1, v_waiters_1184_);
lean_ctor_set(v_reuseFailAlloc_1204_, 2, v_capacity_1185_);
lean_ctor_set(v_reuseFailAlloc_1204_, 3, v_size_1186_);
lean_ctor_set(v_reuseFailAlloc_1204_, 4, v_buffer_1187_);
lean_ctor_set(v_reuseFailAlloc_1204_, 5, v_write_1188_);
lean_ctor_set(v_reuseFailAlloc_1204_, 6, v_read_1189_);
lean_ctor_set(v_reuseFailAlloc_1204_, 7, v_receivers_1190_);
lean_ctor_set(v_reuseFailAlloc_1204_, 8, v_nextId_1191_);
lean_ctor_set(v_reuseFailAlloc_1204_, 9, v_pos_1193_);
lean_ctor_set_uint8(v_reuseFailAlloc_1204_, sizeof(void*)*10, v_closed_1192_);
v___x_1199_ = v_reuseFailAlloc_1204_;
goto v_reusejp_1198_;
}
v_reusejp_1198_:
{
lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; 
v___x_1200_ = lean_st_ref_put(v___y_1165_, v___x_1199_);
v___x_1201_ = lean_io_promise_result_opt(v___x_1181_);
lean_dec(v___x_1181_);
v___x_1202_ = lean_unsigned_to_nat(0u);
v___x_1203_ = lean_io_bind_task(v___x_1201_, v___f_1164_, v___x_1202_, v_closed_1168_);
return v___x_1203_;
}
}
}
}
else
{
lean_object* v___x_1206_; 
lean_dec_ref(v___f_1164_);
lean_dec(v_v_1163_);
v___x_1206_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__1, &l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__1_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__1);
return v___x_1206_;
}
}
else
{
lean_object* v___x_1207_; 
lean_dec_ref(v___f_1164_);
lean_dec(v_v_1163_);
v___x_1207_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__3, &l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__3_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__3);
return v___x_1207_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___boxed(lean_object* v_v_1208_, lean_object* v___f_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_){
_start:
{
lean_object* v_res_1212_; 
v_res_1212_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1(v_v_1208_, v___f_1209_, v___y_1210_);
lean_dec(v___y_1210_);
return v_res_1212_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__0(lean_object* v_ch_1213_, lean_object* v_v_1214_, lean_object* v_res_1215_){
_start:
{
if (!lean_is_scalar(v_res_1215_))
{
lean_object* v_val_1219_; uint8_t v___x_1220_; 
v_val_1219_ = lean_ctor_get(v_res_1215_, 0);
v___x_1220_ = lean_unbox(v_val_1219_);
if (v___x_1220_ == 0)
{
lean_dec(v_v_1214_);
lean_dec_ref(v_ch_1213_);
goto v___jp_1217_;
}
else
{
lean_object* v___x_1221_; 
v___x_1221_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg(v_ch_1213_, v_v_1214_);
return v___x_1221_;
}
}
else
{
lean_dec(v_v_1214_);
lean_dec_ref(v_ch_1213_);
goto v___jp_1217_;
}
v___jp_1217_:
{
lean_object* v___x_1218_; 
v___x_1218_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__3, &l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__3_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__3);
return v___x_1218_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__0___boxed(lean_object* v_ch_1222_, lean_object* v_v_1223_, lean_object* v_res_1224_, lean_object* v___y_1225_){
_start:
{
lean_object* v_res_1226_; 
v_res_1226_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__0(v_ch_1222_, v_v_1223_, v_res_1224_);
lean_dec(v_res_1224_);
return v_res_1226_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg(lean_object* v_ch_1227_, lean_object* v_v_1228_){
_start:
{
lean_object* v___f_1230_; lean_object* v___f_1231_; lean_object* v___x_1232_; 
lean_inc(v_v_1228_);
lean_inc_ref(v_ch_1227_);
v___f_1230_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_1230_, 0, v_ch_1227_);
lean_closure_set(v___f_1230_, 1, v_v_1228_);
v___f_1231_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1231_, 0, v_v_1228_);
lean_closure_set(v___f_1231_, 1, v___f_1230_);
v___x_1232_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0___redArg(v_ch_1227_, v___f_1231_);
return v___x_1232_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___boxed(lean_object* v_ch_1233_, lean_object* v_v_1234_, lean_object* v_a_1235_){
_start:
{
lean_object* v_res_1236_; 
v_res_1236_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg(v_ch_1233_, v_v_1234_);
return v_res_1236_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_send(lean_object* v_00_u03b1_1237_, lean_object* v_ch_1238_, lean_object* v_v_1239_){
_start:
{
lean_object* v___x_1241_; 
v___x_1241_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg(v_ch_1238_, v_v_1239_);
return v___x_1241_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_send___boxed(lean_object* v_00_u03b1_1242_, lean_object* v_ch_1243_, lean_object* v_v_1244_, lean_object* v_a_1245_){
_start:
{
lean_object* v_res_1246_; 
v_res_1246_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_send(v_00_u03b1_1242_, v_ch_1243_, v_v_1244_);
return v_res_1246_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__2___redArg(lean_object* v_mutex_1247_, lean_object* v_k_1248_){
_start:
{
lean_object* v_ref_1250_; lean_object* v_mutex_1251_; lean_object* v___x_1252_; lean_object* v_r_1253_; 
v_ref_1250_ = lean_ctor_get(v_mutex_1247_, 0);
lean_inc(v_ref_1250_);
v_mutex_1251_ = lean_ctor_get(v_mutex_1247_, 1);
lean_inc(v_mutex_1251_);
lean_dec_ref(v_mutex_1247_);
v___x_1252_ = lean_io_basemutex_lock(v_mutex_1251_);
v_r_1253_ = lean_apply_2(v_k_1248_, v_ref_1250_, lean_box(0));
if (lean_ptr_tag(v_r_1253_) == 0)
{
lean_object* v_a_1254_; lean_object* v___x_1255_; uint8_t v_tag_1256_; 
v_a_1254_ = lean_ctor_get(v_r_1253_, 0);
lean_inc(v_a_1254_);
lean_dec_ref_known(v_r_1253_, 1);
v___x_1255_ = lean_io_basemutex_unlock(v_mutex_1251_);
lean_dec(v_mutex_1251_);
v_tag_1256_ = 0;
struct lean_results_1 _res = {v_a_1254_, v_tag_1256_};
return _res;
}
else
{
lean_object* v_a_1257_; lean_object* v___x_1258_; uint8_t v_tag_1259_; 
v_a_1257_ = lean_ctor_get(v_r_1253_, 0);
lean_inc(v_a_1257_);
lean_dec_ref_known(v_r_1253_, 1);
v___x_1258_ = lean_io_basemutex_unlock(v_mutex_1251_);
lean_dec(v_mutex_1251_);
v_tag_1259_ = 1;
struct lean_results_1 _res = {v_a_1257_, v_tag_1259_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__2___redArg___boxed(lean_object* v_mutex_1260_, lean_object* v_k_1261_, lean_object* v___y_1262_){
_start:
{
lean_object* v_res_1263_; 
{
struct lean_results_1 _res = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__2___redArg(v_mutex_1260_, v_k_1261_);
v_res_1263_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1263_, 0, _res.v0);
}
return v_res_1263_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__2(lean_object* v_00_u03b1_1264_, lean_object* v_00_u03b2_1265_, lean_object* v_mutex_1266_, lean_object* v_k_1267_){
_start:
{
return l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__2___redArg(v_mutex_1266_, v_k_1267_);
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__2___boxed(lean_object* v_00_u03b1_1271_, lean_object* v_00_u03b2_1272_, lean_object* v_mutex_1273_, lean_object* v_k_1274_, lean_object* v___y_1275_){
_start:
{
lean_object* v_res_1276_; 
{
struct lean_results_1 _res = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__2(v_00_u03b1_1271_, v_00_u03b2_1272_, v_mutex_1273_, v_k_1274_);
v_res_1276_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1276_, 0, _res.v0);
}
return v_res_1276_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__1___redArg(uint8_t v___x_1277_, lean_object* v_as_1278_, size_t v_sz_1279_, size_t v_i_1280_, lean_object* v_b_1281_){
_start:
{
uint8_t v___x_1283_; 
v___x_1283_ = lean_usize_dec_lt(v_i_1280_, v_sz_1279_);
if (v___x_1283_ == 0)
{
uint8_t v_tag_1284_; 
v_tag_1284_ = 0;
struct lean_results_1 _res = {v_b_1281_, v_tag_1284_};
return _res;
}
else
{
lean_object* v___x_1285_; lean_object* v_a_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; size_t v___x_1289_; size_t v___x_1290_; 
v___x_1285_ = lean_box(0);
v_a_1286_ = lean_array_uget_borrowed(v_as_1278_, v_i_1280_);
v___x_1287_ = lean_box(v___x_1277_);
v___x_1288_ = lean_io_promise_resolve(v___x_1287_, v_a_1286_);
v___x_1289_ = ((size_t)1ULL);
v___x_1290_ = lean_usize_add(v_i_1280_, v___x_1289_);
v_i_1280_ = v___x_1290_;
v_b_1281_ = v___x_1285_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__1___redArg___boxed(lean_object* v___x_1293_, lean_object* v_as_1294_, lean_object* v_sz_1295_, lean_object* v_i_1296_, lean_object* v_b_1297_, lean_object* v___y_1298_){
_start:
{
uint8_t v___x_1745__boxed_1299_; size_t v_sz_boxed_1300_; size_t v_i_boxed_1301_; lean_object* v_res_1302_; 
v___x_1745__boxed_1299_ = lean_unbox(v___x_1293_);
v_sz_boxed_1300_ = lean_unbox_usize(v_sz_1295_);
lean_dec(v_sz_1295_);
v_i_boxed_1301_ = lean_unbox_usize(v_i_1296_);
lean_dec(v_i_1296_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__1___redArg(v___x_1745__boxed_1299_, v_as_1294_, v_sz_boxed_1300_, v_i_boxed_1301_, v_b_1297_);
v_res_1302_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1302_, 0, _res.v0);
}
lean_dec_ref(v_as_1294_);
return v_res_1302_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__0___redArg(uint8_t v___x_1303_, lean_object* v_as_1304_, size_t v_sz_1305_, size_t v_i_1306_, lean_object* v_b_1307_){
_start:
{
uint8_t v___x_1309_; 
v___x_1309_ = lean_usize_dec_lt(v_i_1306_, v_sz_1305_);
if (v___x_1309_ == 0)
{
uint8_t v_tag_1310_; 
v_tag_1310_ = 0;
struct lean_results_1 _res = {v_b_1307_, v_tag_1310_};
return _res;
}
else
{
lean_object* v___x_1311_; lean_object* v_a_1312_; lean_object* v___x_1313_; size_t v___x_1314_; size_t v___x_1315_; 
v___x_1311_ = lean_box(0);
v_a_1312_ = lean_array_uget_borrowed(v_as_1304_, v_i_1306_);
v___x_1313_ = l___private_Std_Sync_Broadcast_0__Std_Broadcast_Consumer_resolve___redArg(v_a_1312_, v___x_1303_);
v___x_1314_ = ((size_t)1ULL);
v___x_1315_ = lean_usize_add(v_i_1306_, v___x_1314_);
v_i_1306_ = v___x_1315_;
v_b_1307_ = v___x_1311_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__0___redArg___boxed(lean_object* v___x_1318_, lean_object* v_as_1319_, lean_object* v_sz_1320_, lean_object* v_i_1321_, lean_object* v_b_1322_, lean_object* v___y_1323_){
_start:
{
uint8_t v___x_1772__boxed_1324_; size_t v_sz_boxed_1325_; size_t v_i_boxed_1326_; lean_object* v_res_1327_; 
v___x_1772__boxed_1324_ = lean_unbox(v___x_1318_);
v_sz_boxed_1325_ = lean_unbox_usize(v_sz_1320_);
lean_dec(v_sz_1320_);
v_i_boxed_1326_ = lean_unbox_usize(v_i_1321_);
lean_dec(v_i_1321_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__0___redArg(v___x_1772__boxed_1324_, v_as_1319_, v_sz_boxed_1325_, v_i_boxed_1326_, v_b_1322_);
v_res_1327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1327_, 0, _res.v0);
}
lean_dec_ref(v_as_1319_);
return v_res_1327_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg___lam__0(lean_object* v___y_1328_){
_start:
{
lean_object* v___x_1330_; uint8_t v_closed_1331_; 
v___x_1330_ = lean_st_ref_get(v___y_1328_);
v_closed_1331_ = lean_ctor_get_uint8(v___x_1330_, sizeof(void*)*10);
if (v_closed_1331_ == 0)
{
lean_object* v_producers_1332_; lean_object* v_waiters_1333_; lean_object* v_capacity_1334_; lean_object* v_size_1335_; lean_object* v_buffer_1336_; lean_object* v_write_1337_; lean_object* v_read_1338_; lean_object* v_receivers_1339_; lean_object* v_nextId_1340_; lean_object* v_pos_1341_; lean_object* v___x_1343_; uint8_t v_isShared_1344_; uint8_t v_isSharedCheck_1362_; 
v_producers_1332_ = lean_ctor_get(v___x_1330_, 0);
v_waiters_1333_ = lean_ctor_get(v___x_1330_, 1);
v_capacity_1334_ = lean_ctor_get(v___x_1330_, 2);
v_size_1335_ = lean_ctor_get(v___x_1330_, 3);
v_buffer_1336_ = lean_ctor_get(v___x_1330_, 4);
v_write_1337_ = lean_ctor_get(v___x_1330_, 5);
v_read_1338_ = lean_ctor_get(v___x_1330_, 6);
v_receivers_1339_ = lean_ctor_get(v___x_1330_, 7);
v_nextId_1340_ = lean_ctor_get(v___x_1330_, 8);
v_pos_1341_ = lean_ctor_get(v___x_1330_, 9);
v_isSharedCheck_1362_ = !lean_is_exclusive(v___x_1330_);
if (v_isSharedCheck_1362_ == 0)
{
v___x_1343_ = v___x_1330_;
v_isShared_1344_ = v_isSharedCheck_1362_;
goto v_resetjp_1342_;
}
else
{
lean_inc(v_pos_1341_);
lean_inc(v_nextId_1340_);
lean_inc(v_receivers_1339_);
lean_inc(v_read_1338_);
lean_inc(v_write_1337_);
lean_inc(v_buffer_1336_);
lean_inc(v_size_1335_);
lean_inc(v_capacity_1334_);
lean_inc(v_waiters_1333_);
lean_inc(v_producers_1332_);
lean_dec(v___x_1330_);
v___x_1343_ = lean_box(0);
v_isShared_1344_ = v_isSharedCheck_1362_;
goto v_resetjp_1342_;
}
v_resetjp_1342_:
{
lean_object* v___x_1345_; lean_object* v___x_1346_; size_t v_sz_1347_; size_t v___x_1348_; lean_object* v___y_1349_; uint8_t v___y_1350_; 
v___x_1345_ = l_Std_Queue_toArray___redArg(v_waiters_1333_);
v___x_1346_ = lean_box(0);
v_sz_1347_ = lean_array_size(v___x_1345_);
v___x_1348_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__0___redArg(v_closed_1331_, v___x_1345_, v_sz_1347_, v___x_1348_, v___x_1346_);
v___y_1349_ = _res.v0;
v___y_1350_ = _res.v1;
}
lean_dec_ref(v___x_1345_);
if (v___y_1350_ == 0)
{
lean_object* v___x_1351_; size_t v_sz_1352_; lean_object* v___y_1353_; uint8_t v___y_1354_; 
lean_dec(v___y_1349_);
v___x_1351_ = l_Std_Queue_toArray___redArg(v_producers_1332_);
v_sz_1352_ = lean_array_size(v___x_1351_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__1___redArg(v_closed_1331_, v___x_1351_, v_sz_1352_, v___x_1348_, v___x_1346_);
v___y_1353_ = _res.v0;
v___y_1354_ = _res.v1;
}
lean_dec_ref(v___x_1351_);
if (v___y_1354_ == 0)
{
lean_object* v___x_1355_; uint8_t v___x_1356_; lean_object* v___x_1358_; 
lean_dec(v___y_1353_);
v___x_1355_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__2, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__2_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__2);
v___x_1356_ = 1;
if (v_isShared_1344_ == 0)
{
lean_ctor_set(v___x_1343_, 1, v___x_1355_);
lean_ctor_set(v___x_1343_, 0, v___x_1355_);
v___x_1358_ = v___x_1343_;
goto v_reusejp_1357_;
}
else
{
lean_object* v_reuseFailAlloc_1361_; 
v_reuseFailAlloc_1361_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_1361_, 0, v___x_1355_);
lean_ctor_set(v_reuseFailAlloc_1361_, 1, v___x_1355_);
lean_ctor_set(v_reuseFailAlloc_1361_, 2, v_capacity_1334_);
lean_ctor_set(v_reuseFailAlloc_1361_, 3, v_size_1335_);
lean_ctor_set(v_reuseFailAlloc_1361_, 4, v_buffer_1336_);
lean_ctor_set(v_reuseFailAlloc_1361_, 5, v_write_1337_);
lean_ctor_set(v_reuseFailAlloc_1361_, 6, v_read_1338_);
lean_ctor_set(v_reuseFailAlloc_1361_, 7, v_receivers_1339_);
lean_ctor_set(v_reuseFailAlloc_1361_, 8, v_nextId_1340_);
lean_ctor_set(v_reuseFailAlloc_1361_, 9, v_pos_1341_);
v___x_1358_ = v_reuseFailAlloc_1361_;
goto v_reusejp_1357_;
}
v_reusejp_1357_:
{
lean_object* v___x_1359_; uint8_t v_tag_1360_; 
lean_ctor_set_uint8(v___x_1358_, sizeof(void*)*10, v___x_1356_);
v___x_1359_ = lean_st_ref_swap(v___y_1328_, v___x_1358_);
lean_dec(v___x_1359_);
v_tag_1360_ = 0;
struct lean_results_1 _res = {v___x_1346_, v_tag_1360_};
return _res;
}
}
else
{
lean_del_object(v___x_1343_);
lean_dec(v_pos_1341_);
lean_dec(v_nextId_1340_);
lean_dec(v_receivers_1339_);
lean_dec(v_read_1338_);
lean_dec(v_write_1337_);
lean_dec_ref(v_buffer_1336_);
lean_dec(v_size_1335_);
lean_dec(v_capacity_1334_);
struct lean_results_1 _res = {v___y_1353_, v___y_1354_};
return _res;
}
}
else
{
lean_del_object(v___x_1343_);
lean_dec(v_pos_1341_);
lean_dec(v_nextId_1340_);
lean_dec(v_receivers_1339_);
lean_dec(v_read_1338_);
lean_dec(v_write_1337_);
lean_dec_ref(v_buffer_1336_);
lean_dec(v_size_1335_);
lean_dec(v_capacity_1334_);
lean_dec_ref(v_producers_1332_);
struct lean_results_1 _res = {v___y_1349_, v___y_1350_};
return _res;
}
}
}
else
{
uint8_t v___x_1363_; uint8_t v_tag_1364_; lean_object* v___x_1365_; 
lean_dec(v___x_1330_);
v___x_1363_ = 1;
v_tag_1364_ = 1;
v___x_1365_ = lean_box(v___x_1363_);
struct lean_results_1 _res = {v___x_1365_, v_tag_1364_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg___lam__0___boxed(lean_object* v___y_1366_, lean_object* v___y_1367_){
_start:
{
lean_object* v_res_1368_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg___lam__0(v___y_1366_);
v_res_1368_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1368_, 0, _res.v0);
}
lean_dec(v___y_1366_);
return v_res_1368_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg(lean_object* v_ch_1370_){
_start:
{
lean_object* v___f_1372_; 
v___f_1372_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg___closed__0));
return l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__2___redArg(v_ch_1370_, v___f_1372_);
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg___boxed(lean_object* v_ch_1375_, lean_object* v_a_1376_){
_start:
{
lean_object* v_res_1377_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg(v_ch_1375_);
v_res_1377_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1377_, 0, _res.v0);
}
return v_res_1377_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_close(lean_object* v_00_u03b1_1378_, lean_object* v_ch_1379_){
_start:
{
return l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg(v_ch_1379_);
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_close___boxed(lean_object* v_00_u03b1_1383_, lean_object* v_ch_1384_, lean_object* v_a_1385_){
_start:
{
lean_object* v_res_1386_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_close(v_00_u03b1_1383_, v_ch_1384_);
v_res_1386_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1386_, 0, _res.v0);
}
return v_res_1386_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__0(lean_object* v_00_u03b1_1387_, uint8_t v___x_1388_, lean_object* v_as_1389_, size_t v_sz_1390_, size_t v_i_1391_, lean_object* v_b_1392_, lean_object* v___y_1393_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__0___redArg(v___x_1388_, v_as_1389_, v_sz_1390_, v_i_1391_, v_b_1392_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__0___boxed(lean_object* v_00_u03b1_1397_, lean_object* v___x_1398_, lean_object* v_as_1399_, lean_object* v_sz_1400_, lean_object* v_i_1401_, lean_object* v_b_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_){
_start:
{
uint8_t v___x_1878__boxed_1405_; size_t v_sz_boxed_1406_; size_t v_i_boxed_1407_; lean_object* v_res_1408_; 
v___x_1878__boxed_1405_ = lean_unbox(v___x_1398_);
v_sz_boxed_1406_ = lean_unbox_usize(v_sz_1400_);
lean_dec(v_sz_1400_);
v_i_boxed_1407_ = lean_unbox_usize(v_i_1401_);
lean_dec(v_i_1401_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__0(v_00_u03b1_1397_, v___x_1878__boxed_1405_, v_as_1399_, v_sz_boxed_1406_, v_i_boxed_1407_, v_b_1402_, v___y_1403_);
v_res_1408_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1408_, 0, _res.v0);
}
lean_dec(v___y_1403_);
lean_dec_ref(v_as_1399_);
return v_res_1408_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__1(lean_object* v_00_u03b1_1409_, uint8_t v___x_1410_, lean_object* v_as_1411_, size_t v_sz_1412_, size_t v_i_1413_, lean_object* v_b_1414_, lean_object* v___y_1415_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__1___redArg(v___x_1410_, v_as_1411_, v_sz_1412_, v_i_1413_, v_b_1414_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__1___boxed(lean_object* v_00_u03b1_1419_, lean_object* v___x_1420_, lean_object* v_as_1421_, lean_object* v_sz_1422_, lean_object* v_i_1423_, lean_object* v_b_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_){
_start:
{
uint8_t v___x_1893__boxed_1427_; size_t v_sz_boxed_1428_; size_t v_i_boxed_1429_; lean_object* v_res_1430_; 
v___x_1893__boxed_1427_ = lean_unbox(v___x_1420_);
v_sz_boxed_1428_ = lean_unbox_usize(v_sz_1422_);
lean_dec(v_sz_1422_);
v_i_boxed_1429_ = lean_unbox_usize(v_i_1423_);
lean_dec(v_i_1423_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__1(v_00_u03b1_1419_, v___x_1893__boxed_1427_, v_as_1421_, v_sz_boxed_1428_, v_i_boxed_1429_, v_b_1424_, v___y_1425_);
v_res_1430_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1430_, 0, _res.v0);
}
lean_dec(v___y_1425_);
lean_dec_ref(v_as_1421_);
return v_res_1430_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed___redArg___lam__0(lean_object* v___y_1431_){
_start:
{
lean_object* v___x_1433_; uint8_t v_closed_1434_; 
v___x_1433_ = lean_st_ref_get(v___y_1431_);
v_closed_1434_ = lean_ctor_get_uint8(v___x_1433_, sizeof(void*)*10);
lean_dec(v___x_1433_);
return v_closed_1434_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed___redArg___lam__0___boxed(lean_object* v___y_1435_, lean_object* v___y_1436_){
_start:
{
uint8_t v_res_1437_; lean_object* v_r_1438_; 
v_res_1437_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed___redArg___lam__0(v___y_1435_);
lean_dec(v___y_1435_);
v_r_1438_ = lean_box(v_res_1437_);
return v_r_1438_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed___redArg(lean_object* v_ch_1440_){
_start:
{
lean_object* v___f_1442_; lean_object* v___x_1443_; 
v___f_1442_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed___redArg___closed__0));
v___x_1443_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0___redArg(v_ch_1440_, v___f_1442_);
return v___x_1443_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed___redArg___boxed(lean_object* v_ch_1444_, lean_object* v_a_1445_){
_start:
{
lean_object* v_res_1446_; 
v_res_1446_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed___redArg(v_ch_1444_);
return v_res_1446_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed(lean_object* v_00_u03b1_1447_, lean_object* v_ch_1448_){
_start:
{
lean_object* v___x_1450_; uint8_t v___x_1451_; 
v___x_1450_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed___redArg(v_ch_1448_);
v___x_1451_ = lean_unbox(v___x_1450_);
lean_dec(v___x_1450_);
return v___x_1451_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed___boxed(lean_object* v_00_u03b1_1452_, lean_object* v_ch_1453_, lean_object* v_a_1454_){
_start:
{
uint8_t v_res_1455_; lean_object* v_r_1456_; 
v_res_1455_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed(v_00_u03b1_1452_, v_ch_1453_);
v_r_1456_ = lean_box(v_res_1455_);
return v_r_1456_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___redArg___lam__0(lean_object* v_next_1457_, lean_object* v_slot_1458_){
_start:
{
lean_object* v_value_1459_; lean_object* v_pos_1460_; lean_object* v_remaining_1461_; uint8_t v___x_1462_; 
v_value_1459_ = lean_ctor_get(v_slot_1458_, 0);
v_pos_1460_ = lean_ctor_get(v_slot_1458_, 1);
v_remaining_1461_ = lean_ctor_get(v_slot_1458_, 2);
v___x_1462_ = lean_nat_dec_eq(v_next_1457_, v_pos_1460_);
if (v___x_1462_ == 0)
{
lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; 
v___x_1463_ = lean_box(0);
v___x_1464_ = lean_box(v___x_1462_);
v___x_1465_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1465_, 0, v___x_1463_);
lean_ctor_set(v___x_1465_, 1, v___x_1464_);
v___x_1466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1466_, 0, v___x_1465_);
lean_ctor_set(v___x_1466_, 1, v_slot_1458_);
return v___x_1466_;
}
else
{
lean_object* v___x_1468_; uint8_t v_isShared_1469_; uint8_t v_isSharedCheck_1487_; 
lean_inc(v_remaining_1461_);
lean_inc(v_pos_1460_);
lean_inc(v_value_1459_);
v_isSharedCheck_1487_ = !lean_is_exclusive(v_slot_1458_);
if (v_isSharedCheck_1487_ == 0)
{
lean_object* v_unused_1488_; lean_object* v_unused_1489_; lean_object* v_unused_1490_; 
v_unused_1488_ = lean_ctor_get(v_slot_1458_, 2);
lean_dec(v_unused_1488_);
v_unused_1489_ = lean_ctor_get(v_slot_1458_, 1);
lean_dec(v_unused_1489_);
v_unused_1490_ = lean_ctor_get(v_slot_1458_, 0);
lean_dec(v_unused_1490_);
v___x_1468_ = v_slot_1458_;
v_isShared_1469_ = v_isSharedCheck_1487_;
goto v_resetjp_1467_;
}
else
{
lean_dec(v_slot_1458_);
v___x_1468_ = lean_box(0);
v_isShared_1469_ = v_isSharedCheck_1487_;
goto v_resetjp_1467_;
}
v_resetjp_1467_:
{
lean_object* v___x_1470_; uint8_t v___x_1471_; 
v___x_1470_ = lean_unsigned_to_nat(1u);
v___x_1471_ = lean_nat_dec_eq(v_remaining_1461_, v___x_1470_);
if (v___x_1471_ == 0)
{
lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1476_; 
v___x_1472_ = lean_box(v___x_1471_);
lean_inc(v_value_1459_);
v___x_1473_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1473_, 0, v_value_1459_);
lean_ctor_set(v___x_1473_, 1, v___x_1472_);
v___x_1474_ = lean_nat_sub(v_remaining_1461_, v___x_1470_);
lean_dec(v_remaining_1461_);
if (v_isShared_1469_ == 0)
{
lean_ctor_set(v___x_1468_, 2, v___x_1474_);
v___x_1476_ = v___x_1468_;
goto v_reusejp_1475_;
}
else
{
lean_object* v_reuseFailAlloc_1478_; 
v_reuseFailAlloc_1478_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1478_, 0, v_value_1459_);
lean_ctor_set(v_reuseFailAlloc_1478_, 1, v_pos_1460_);
lean_ctor_set(v_reuseFailAlloc_1478_, 2, v___x_1474_);
v___x_1476_ = v_reuseFailAlloc_1478_;
goto v_reusejp_1475_;
}
v_reusejp_1475_:
{
lean_object* v___x_1477_; 
v___x_1477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1477_, 0, v___x_1473_);
lean_ctor_set(v___x_1477_, 1, v___x_1476_);
return v___x_1477_;
}
}
else
{
lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1484_; 
lean_dec(v_remaining_1461_);
v___x_1479_ = lean_box(v___x_1462_);
v___x_1480_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1480_, 0, v_value_1459_);
lean_ctor_set(v___x_1480_, 1, v___x_1479_);
v___x_1481_ = lean_box(0);
v___x_1482_ = lean_unsigned_to_nat(0u);
if (v_isShared_1469_ == 0)
{
lean_ctor_set(v___x_1468_, 2, v___x_1482_);
lean_ctor_set(v___x_1468_, 0, v___x_1481_);
v___x_1484_ = v___x_1468_;
goto v_reusejp_1483_;
}
else
{
lean_object* v_reuseFailAlloc_1486_; 
v_reuseFailAlloc_1486_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1486_, 0, v___x_1481_);
lean_ctor_set(v_reuseFailAlloc_1486_, 1, v_pos_1460_);
lean_ctor_set(v_reuseFailAlloc_1486_, 2, v___x_1482_);
v___x_1484_ = v_reuseFailAlloc_1486_;
goto v_reusejp_1483_;
}
v_reusejp_1483_:
{
lean_object* v___x_1485_; 
v___x_1485_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1485_, 0, v___x_1480_);
lean_ctor_set(v___x_1485_, 1, v___x_1484_);
return v___x_1485_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___redArg___lam__0___boxed(lean_object* v_next_1491_, lean_object* v_slot_1492_){
_start:
{
lean_object* v_res_1493_; 
v_res_1493_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___redArg___lam__0(v_next_1491_, v_slot_1492_);
lean_dec(v_next_1491_);
return v_res_1493_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___redArg(lean_object* v_inst_1494_, lean_object* v_slot_1495_, lean_object* v_next_1496_){
_start:
{
lean_object* v___f_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; 
v___f_1497_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1497_, 0, v_next_1496_);
v___x_1498_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_modifyGetUnsafe___boxed), 6, 5);
lean_closure_set(v___x_1498_, 0, lean_box(0));
lean_closure_set(v___x_1498_, 1, lean_box(0));
lean_closure_set(v___x_1498_, 2, lean_box(0));
lean_closure_set(v___x_1498_, 3, v_slot_1495_);
lean_closure_set(v___x_1498_, 4, v___f_1497_);
v___x_1499_ = lean_apply_2(v_inst_1494_, lean_box(0), v___x_1498_);
return v___x_1499_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue(lean_object* v_m_1500_, lean_object* v_00_u03b1_1501_, lean_object* v_inst_1502_, lean_object* v_inst_1503_, lean_object* v_slot_1504_, lean_object* v_next_1505_, lean_object* v_a_1506_){
_start:
{
lean_object* v___x_1507_; 
v___x_1507_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___redArg(v_inst_1503_, v_slot_1504_, v_next_1505_);
return v___x_1507_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___boxed(lean_object* v_m_1508_, lean_object* v_00_u03b1_1509_, lean_object* v_inst_1510_, lean_object* v_inst_1511_, lean_object* v_slot_1512_, lean_object* v_next_1513_, lean_object* v_a_1514_){
_start:
{
lean_object* v_res_1515_; 
v_res_1515_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue(v_m_1508_, v_00_u03b1_1509_, v_inst_1510_, v_inst_1511_, v_slot_1512_, v_next_1513_, v_a_1514_);
lean_dec(v_a_1514_);
lean_dec_ref(v_inst_1510_);
return v_res_1515_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__0(lean_object* v_toApplicative_1516_, lean_object* v_fst_1517_, lean_object* v_a_1518_){
_start:
{
lean_object* v_toPure_1519_; lean_object* v___x_1520_; 
v_toPure_1519_ = lean_ctor_get(v_toApplicative_1516_, 1);
lean_inc(v_toPure_1519_);
lean_dec_ref(v_toApplicative_1516_);
v___x_1520_ = lean_apply_2(v_toPure_1519_, lean_box(0), v_fst_1517_);
return v___x_1520_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__1(lean_object* v_inst_1521_, lean_object* v_toBind_1522_, lean_object* v___f_1523_, lean_object* v_____r_1524_, lean_object* v_st_1525_, lean_object* v___y_1526_){
_start:
{
lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; 
lean_inc(v___y_1526_);
v___x_1527_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_set___boxed), 5, 4);
lean_closure_set(v___x_1527_, 0, lean_box(0));
lean_closure_set(v___x_1527_, 1, lean_box(0));
lean_closure_set(v___x_1527_, 2, v___y_1526_);
lean_closure_set(v___x_1527_, 3, v_st_1525_);
v___x_1528_ = lean_apply_2(v_inst_1521_, lean_box(0), v___x_1527_);
v___x_1529_ = lean_apply_4(v_toBind_1522_, lean_box(0), lean_box(0), v___x_1528_, v___f_1523_);
return v___x_1529_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__1___boxed(lean_object* v_inst_1530_, lean_object* v_toBind_1531_, lean_object* v___f_1532_, lean_object* v_____r_1533_, lean_object* v_st_1534_, lean_object* v___y_1535_){
_start:
{
lean_object* v_res_1536_; 
v_res_1536_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__1(v_inst_1530_, v_toBind_1531_, v___f_1532_, v_____r_1533_, v_st_1534_, v___y_1535_);
lean_dec(v___y_1535_);
return v_res_1536_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__2(lean_object* v_snd_1537_, lean_object* v_waiters_1538_, lean_object* v_capacity_1539_, lean_object* v_size_1540_, lean_object* v_buffer_1541_, lean_object* v_write_1542_, lean_object* v_read_1543_, lean_object* v_receivers_1544_, lean_object* v_nextId_1545_, uint8_t v_closed_1546_, lean_object* v_pos_1547_, lean_object* v___f_1548_, lean_object* v_a_1549_, lean_object* v_a_1550_){
_start:
{
lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; 
v___x_1551_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v___x_1551_, 0, v_snd_1537_);
lean_ctor_set(v___x_1551_, 1, v_waiters_1538_);
lean_ctor_set(v___x_1551_, 2, v_capacity_1539_);
lean_ctor_set(v___x_1551_, 3, v_size_1540_);
lean_ctor_set(v___x_1551_, 4, v_buffer_1541_);
lean_ctor_set(v___x_1551_, 5, v_write_1542_);
lean_ctor_set(v___x_1551_, 6, v_read_1543_);
lean_ctor_set(v___x_1551_, 7, v_receivers_1544_);
lean_ctor_set(v___x_1551_, 8, v_nextId_1545_);
lean_ctor_set(v___x_1551_, 9, v_pos_1547_);
lean_ctor_set_uint8(v___x_1551_, sizeof(void*)*10, v_closed_1546_);
v___x_1552_ = lean_box(0);
lean_inc(v_a_1549_);
v___x_1553_ = lean_apply_3(v___f_1548_, v___x_1552_, v___x_1551_, v_a_1549_);
return v___x_1553_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__2___boxed(lean_object* v_snd_1554_, lean_object* v_waiters_1555_, lean_object* v_capacity_1556_, lean_object* v_size_1557_, lean_object* v_buffer_1558_, lean_object* v_write_1559_, lean_object* v_read_1560_, lean_object* v_receivers_1561_, lean_object* v_nextId_1562_, lean_object* v_closed_1563_, lean_object* v_pos_1564_, lean_object* v___f_1565_, lean_object* v_a_1566_, lean_object* v_a_1567_){
_start:
{
uint8_t v_closed_boxed_1568_; lean_object* v_res_1569_; 
v_closed_boxed_1568_ = lean_unbox(v_closed_1563_);
v_res_1569_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__2(v_snd_1554_, v_waiters_1555_, v_capacity_1556_, v_size_1557_, v_buffer_1558_, v_write_1559_, v_read_1560_, v_receivers_1561_, v_nextId_1562_, v_closed_boxed_1568_, v_pos_1564_, v___f_1565_, v_a_1566_, v_a_1567_);
lean_dec(v_a_1566_);
return v_res_1569_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__3(lean_object* v_toApplicative_1570_, lean_object* v_inst_1571_, lean_object* v_toBind_1572_, lean_object* v_a_1573_, lean_object* v_a_1574_, uint8_t v___x_1575_, lean_object* v_inst_1576_, lean_object* v_a_1577_){
_start:
{
lean_object* v_fst_1578_; 
v_fst_1578_ = lean_ctor_get(v_a_1577_, 0);
lean_inc(v_fst_1578_);
if (lean_obj_tag(v_fst_1578_) == 1)
{
lean_object* v_snd_1579_; lean_object* v___f_1580_; lean_object* v___f_1581_; uint8_t v___x_1582_; 
v_snd_1579_ = lean_ctor_get(v_a_1577_, 1);
lean_inc(v_snd_1579_);
lean_dec_ref(v_a_1577_);
v___f_1580_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1580_, 0, v_toApplicative_1570_);
lean_closure_set(v___f_1580_, 1, v_fst_1578_);
lean_inc_ref(v___f_1580_);
lean_inc(v_toBind_1572_);
lean_inc(v_inst_1571_);
v___f_1581_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__1___boxed), 6, 3);
lean_closure_set(v___f_1581_, 0, v_inst_1571_);
lean_closure_set(v___f_1581_, 1, v_toBind_1572_);
lean_closure_set(v___f_1581_, 2, v___f_1580_);
v___x_1582_ = lean_unbox(v_snd_1579_);
lean_dec(v_snd_1579_);
if (v___x_1582_ == 0)
{
lean_object* v___x_1583_; lean_object* v___x_1584_; 
lean_dec_ref(v___f_1581_);
lean_dec(v_inst_1576_);
v___x_1583_ = lean_box(0);
v___x_1584_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__1(v_inst_1571_, v_toBind_1572_, v___f_1580_, v___x_1583_, v_a_1573_, v_a_1574_);
return v___x_1584_;
}
else
{
lean_object* v___x_1585_; lean_object* v_producers_1586_; lean_object* v_waiters_1587_; lean_object* v_capacity_1588_; lean_object* v_size_1589_; lean_object* v_buffer_1590_; lean_object* v_write_1591_; lean_object* v_read_1592_; lean_object* v_receivers_1593_; lean_object* v_nextId_1594_; uint8_t v_closed_1595_; lean_object* v_pos_1596_; lean_object* v___x_1597_; 
v___x_1585_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_dequeue___redArg(v_a_1573_);
v_producers_1586_ = lean_ctor_get(v___x_1585_, 0);
v_waiters_1587_ = lean_ctor_get(v___x_1585_, 1);
v_capacity_1588_ = lean_ctor_get(v___x_1585_, 2);
v_size_1589_ = lean_ctor_get(v___x_1585_, 3);
v_buffer_1590_ = lean_ctor_get(v___x_1585_, 4);
v_write_1591_ = lean_ctor_get(v___x_1585_, 5);
v_read_1592_ = lean_ctor_get(v___x_1585_, 6);
v_receivers_1593_ = lean_ctor_get(v___x_1585_, 7);
v_nextId_1594_ = lean_ctor_get(v___x_1585_, 8);
v_closed_1595_ = lean_ctor_get_uint8(v___x_1585_, sizeof(void*)*10);
v_pos_1596_ = lean_ctor_get(v___x_1585_, 9);
lean_inc_ref(v_producers_1586_);
v___x_1597_ = l_Std_Queue_dequeue_x3f___redArg(v_producers_1586_);
if (lean_obj_tag(v___x_1597_) == 1)
{
lean_object* v_val_1598_; lean_object* v_fst_1599_; lean_object* v_snd_1600_; lean_object* v___x_1601_; lean_object* v___f_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; 
lean_inc(v_pos_1596_);
lean_inc(v_nextId_1594_);
lean_inc(v_receivers_1593_);
lean_inc(v_read_1592_);
lean_inc(v_write_1591_);
lean_inc_ref(v_buffer_1590_);
lean_inc(v_size_1589_);
lean_inc(v_capacity_1588_);
lean_inc_ref(v_waiters_1587_);
lean_dec_ref(v___x_1585_);
lean_dec_ref(v___f_1580_);
lean_dec(v_inst_1571_);
v_val_1598_ = lean_ctor_get(v___x_1597_, 0);
lean_inc(v_val_1598_);
lean_dec_ref_known(v___x_1597_, 1);
v_fst_1599_ = lean_ctor_get(v_val_1598_, 0);
lean_inc(v_fst_1599_);
v_snd_1600_ = lean_ctor_get(v_val_1598_, 1);
lean_inc(v_snd_1600_);
lean_dec(v_val_1598_);
v___x_1601_ = lean_box(v_closed_1595_);
lean_inc(v_a_1574_);
v___f_1602_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__2___boxed), 14, 13);
lean_closure_set(v___f_1602_, 0, v_snd_1600_);
lean_closure_set(v___f_1602_, 1, v_waiters_1587_);
lean_closure_set(v___f_1602_, 2, v_capacity_1588_);
lean_closure_set(v___f_1602_, 3, v_size_1589_);
lean_closure_set(v___f_1602_, 4, v_buffer_1590_);
lean_closure_set(v___f_1602_, 5, v_write_1591_);
lean_closure_set(v___f_1602_, 6, v_read_1592_);
lean_closure_set(v___f_1602_, 7, v_receivers_1593_);
lean_closure_set(v___f_1602_, 8, v_nextId_1594_);
lean_closure_set(v___f_1602_, 9, v___x_1601_);
lean_closure_set(v___f_1602_, 10, v_pos_1596_);
lean_closure_set(v___f_1602_, 11, v___f_1581_);
lean_closure_set(v___f_1602_, 12, v_a_1574_);
v___x_1603_ = lean_box(v___x_1575_);
v___x_1604_ = lean_alloc_closure((void*)(l_IO_Promise_resolve___boxed), 4, 3);
lean_closure_set(v___x_1604_, 0, lean_box(0));
lean_closure_set(v___x_1604_, 1, v___x_1603_);
lean_closure_set(v___x_1604_, 2, v_fst_1599_);
v___x_1605_ = lean_apply_2(v_inst_1576_, lean_box(0), v___x_1604_);
v___x_1606_ = lean_apply_4(v_toBind_1572_, lean_box(0), lean_box(0), v___x_1605_, v___f_1602_);
return v___x_1606_;
}
else
{
lean_object* v___x_1607_; lean_object* v___x_1608_; 
lean_dec(v___x_1597_);
lean_dec_ref(v___f_1581_);
lean_dec(v_inst_1576_);
v___x_1607_ = lean_box(0);
v___x_1608_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__1(v_inst_1571_, v_toBind_1572_, v___f_1580_, v___x_1607_, v___x_1585_, v_a_1574_);
return v___x_1608_;
}
}
}
else
{
lean_object* v_toPure_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; 
lean_dec(v_fst_1578_);
lean_dec_ref(v_a_1577_);
lean_dec(v_inst_1576_);
lean_dec_ref(v_a_1573_);
lean_dec(v_toBind_1572_);
lean_dec(v_inst_1571_);
v_toPure_1609_ = lean_ctor_get(v_toApplicative_1570_, 1);
lean_inc(v_toPure_1609_);
lean_dec_ref(v_toApplicative_1570_);
v___x_1610_ = lean_box(0);
v___x_1611_ = lean_apply_2(v_toPure_1609_, lean_box(0), v___x_1610_);
return v___x_1611_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__3___boxed(lean_object* v_toApplicative_1612_, lean_object* v_inst_1613_, lean_object* v_toBind_1614_, lean_object* v_a_1615_, lean_object* v_a_1616_, lean_object* v___x_1617_, lean_object* v_inst_1618_, lean_object* v_a_1619_){
_start:
{
uint8_t v___x_723__boxed_1620_; lean_object* v_res_1621_; 
v___x_723__boxed_1620_ = lean_unbox(v___x_1617_);
v_res_1621_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__3(v_toApplicative_1612_, v_inst_1613_, v_toBind_1614_, v_a_1615_, v_a_1616_, v___x_723__boxed_1620_, v_inst_1618_, v_a_1619_);
lean_dec(v_a_1616_);
return v_res_1621_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__4(lean_object* v_inst_1622_, lean_object* v_next_1623_, lean_object* v_toBind_1624_, lean_object* v___f_1625_, lean_object* v_a_1626_){
_start:
{
lean_object* v___x_1627_; lean_object* v___x_1628_; 
v___x_1627_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___redArg(v_inst_1622_, v_a_1626_, v_next_1623_);
v___x_1628_ = lean_apply_4(v_toBind_1624_, lean_box(0), lean_box(0), v___x_1627_, v___f_1625_);
return v___x_1628_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__5(lean_object* v_a_1629_, lean_object* v_toApplicative_1630_, lean_object* v_inst_1631_, lean_object* v_toBind_1632_, lean_object* v_a_1633_, lean_object* v_inst_1634_, lean_object* v_next_1635_, lean_object* v_inst_1636_, uint8_t v_a_1637_){
_start:
{
if (v_a_1637_ == 0)
{
lean_object* v_capacity_1638_; uint8_t v___x_1639_; lean_object* v___x_1640_; lean_object* v___f_1641_; lean_object* v___f_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; 
v_capacity_1638_ = lean_ctor_get(v_a_1629_, 2);
lean_inc(v_capacity_1638_);
v___x_1639_ = 1;
v___x_1640_ = lean_box(v___x_1639_);
lean_inc(v_a_1633_);
lean_inc_n(v_toBind_1632_, 2);
lean_inc_n(v_inst_1631_, 2);
v___f_1641_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__3___boxed), 8, 7);
lean_closure_set(v___f_1641_, 0, v_toApplicative_1630_);
lean_closure_set(v___f_1641_, 1, v_inst_1631_);
lean_closure_set(v___f_1641_, 2, v_toBind_1632_);
lean_closure_set(v___f_1641_, 3, v_a_1629_);
lean_closure_set(v___f_1641_, 4, v_a_1633_);
lean_closure_set(v___f_1641_, 5, v___x_1640_);
lean_closure_set(v___f_1641_, 6, v_inst_1634_);
lean_inc(v_next_1635_);
v___f_1642_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__4), 5, 4);
lean_closure_set(v___f_1642_, 0, v_inst_1631_);
lean_closure_set(v___f_1642_, 1, v_next_1635_);
lean_closure_set(v___f_1642_, 2, v_toBind_1632_);
lean_closure_set(v___f_1642_, 3, v___f_1641_);
v___x_1643_ = lean_nat_mod(v_next_1635_, v_capacity_1638_);
lean_dec(v_capacity_1638_);
lean_dec(v_next_1635_);
v___x_1644_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___redArg(v_inst_1636_, v_inst_1631_, v___x_1643_, v_a_1633_);
v___x_1645_ = lean_apply_4(v_toBind_1632_, lean_box(0), lean_box(0), v___x_1644_, v___f_1642_);
return v___x_1645_;
}
else
{
lean_object* v_toPure_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; 
lean_dec_ref(v_inst_1636_);
lean_dec(v_next_1635_);
lean_dec(v_inst_1634_);
lean_dec(v_toBind_1632_);
lean_dec(v_inst_1631_);
lean_dec_ref(v_a_1629_);
v_toPure_1646_ = lean_ctor_get(v_toApplicative_1630_, 1);
lean_inc(v_toPure_1646_);
lean_dec_ref(v_toApplicative_1630_);
v___x_1647_ = lean_box(0);
v___x_1648_ = lean_apply_2(v_toPure_1646_, lean_box(0), v___x_1647_);
return v___x_1648_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__5___boxed(lean_object* v_a_1649_, lean_object* v_toApplicative_1650_, lean_object* v_inst_1651_, lean_object* v_toBind_1652_, lean_object* v_a_1653_, lean_object* v_inst_1654_, lean_object* v_next_1655_, lean_object* v_inst_1656_, lean_object* v_a_1657_){
_start:
{
uint8_t v_a_boxed_1658_; lean_object* v_res_1659_; 
v_a_boxed_1658_ = lean_unbox(v_a_1657_);
v_res_1659_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__5(v_a_1649_, v_toApplicative_1650_, v_inst_1651_, v_toBind_1652_, v_a_1653_, v_inst_1654_, v_next_1655_, v_inst_1656_, v_a_boxed_1658_);
lean_dec(v_a_1653_);
return v_res_1659_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__6(lean_object* v_toApplicative_1660_, lean_object* v_inst_1661_, lean_object* v_toBind_1662_, lean_object* v_a_1663_, lean_object* v_inst_1664_, lean_object* v_next_1665_, lean_object* v_inst_1666_, lean_object* v_a_1667_){
_start:
{
lean_object* v___f_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; 
lean_inc_ref(v_inst_1666_);
lean_inc(v_a_1663_);
lean_inc(v_toBind_1662_);
lean_inc(v_inst_1661_);
v___f_1668_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__5___boxed), 9, 8);
lean_closure_set(v___f_1668_, 0, v_a_1667_);
lean_closure_set(v___f_1668_, 1, v_toApplicative_1660_);
lean_closure_set(v___f_1668_, 2, v_inst_1661_);
lean_closure_set(v___f_1668_, 3, v_toBind_1662_);
lean_closure_set(v___f_1668_, 4, v_a_1663_);
lean_closure_set(v___f_1668_, 5, v_inst_1664_);
lean_closure_set(v___f_1668_, 6, v_next_1665_);
lean_closure_set(v___f_1668_, 7, v_inst_1666_);
v___x_1669_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___redArg(v_inst_1666_, v_inst_1661_, v_a_1663_);
v___x_1670_ = lean_apply_4(v_toBind_1662_, lean_box(0), lean_box(0), v___x_1669_, v___f_1668_);
return v___x_1670_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__6___boxed(lean_object* v_toApplicative_1671_, lean_object* v_inst_1672_, lean_object* v_toBind_1673_, lean_object* v_a_1674_, lean_object* v_inst_1675_, lean_object* v_next_1676_, lean_object* v_inst_1677_, lean_object* v_a_1678_){
_start:
{
lean_object* v_res_1679_; 
v_res_1679_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__6(v_toApplicative_1671_, v_inst_1672_, v_toBind_1673_, v_a_1674_, v_inst_1675_, v_next_1676_, v_inst_1677_, v_a_1678_);
lean_dec(v_a_1674_);
return v_res_1679_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg(lean_object* v_inst_1680_, lean_object* v_inst_1681_, lean_object* v_inst_1682_, lean_object* v_next_1683_, lean_object* v_a_1684_){
_start:
{
lean_object* v_toApplicative_1685_; lean_object* v_toBind_1686_; lean_object* v___f_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; 
v_toApplicative_1685_ = lean_ctor_get(v_inst_1680_, 0);
lean_inc_ref(v_toApplicative_1685_);
v_toBind_1686_ = lean_ctor_get(v_inst_1680_, 1);
lean_inc_n(v_toBind_1686_, 2);
lean_inc_n(v_a_1684_, 2);
lean_inc(v_inst_1681_);
v___f_1687_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__6___boxed), 8, 7);
lean_closure_set(v___f_1687_, 0, v_toApplicative_1685_);
lean_closure_set(v___f_1687_, 1, v_inst_1681_);
lean_closure_set(v___f_1687_, 2, v_toBind_1686_);
lean_closure_set(v___f_1687_, 3, v_a_1684_);
lean_closure_set(v___f_1687_, 4, v_inst_1682_);
lean_closure_set(v___f_1687_, 5, v_next_1683_);
lean_closure_set(v___f_1687_, 6, v_inst_1680_);
v___x_1688_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1688_, 0, lean_box(0));
lean_closure_set(v___x_1688_, 1, lean_box(0));
lean_closure_set(v___x_1688_, 2, v_a_1684_);
v___x_1689_ = lean_apply_2(v_inst_1681_, lean_box(0), v___x_1688_);
v___x_1690_ = lean_apply_4(v_toBind_1686_, lean_box(0), lean_box(0), v___x_1689_, v___f_1687_);
return v___x_1690_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___boxed(lean_object* v_inst_1691_, lean_object* v_inst_1692_, lean_object* v_inst_1693_, lean_object* v_next_1694_, lean_object* v_a_1695_){
_start:
{
lean_object* v_res_1696_; 
v_res_1696_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg(v_inst_1691_, v_inst_1692_, v_inst_1693_, v_next_1694_, v_a_1695_);
lean_dec(v_a_1695_);
return v_res_1696_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition(lean_object* v_m_1697_, lean_object* v_00_u03b1_1698_, lean_object* v_inst_1699_, lean_object* v_inst_1700_, lean_object* v_inst_1701_, lean_object* v_next_1702_, lean_object* v_a_1703_){
_start:
{
lean_object* v___x_1704_; 
v___x_1704_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg(v_inst_1699_, v_inst_1700_, v_inst_1701_, v_next_1702_, v_a_1703_);
return v___x_1704_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___boxed(lean_object* v_m_1705_, lean_object* v_00_u03b1_1706_, lean_object* v_inst_1707_, lean_object* v_inst_1708_, lean_object* v_inst_1709_, lean_object* v_next_1710_, lean_object* v_a_1711_){
_start:
{
lean_object* v_res_1712_; 
v_res_1712_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition(v_m_1705_, v_00_u03b1_1706_, v_inst_1707_, v_inst_1708_, v_inst_1709_, v_next_1710_, v_a_1711_);
lean_dec(v_a_1711_);
return v_res_1712_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4_spec__7___redArg(lean_object* v___x_1713_, lean_object* v_x_1714_, lean_object* v_x_1715_){
_start:
{
if (!lean_is_scalar(v_x_1714_))
{
lean_object* v_head_1718_; lean_object* v_tail_1719_; lean_object* v___x_1721_; uint8_t v_isShared_1722_; uint8_t v_isSharedCheck_1734_; 
v_head_1718_ = lean_ctor_get(v_x_1714_, 0);
v_tail_1719_ = lean_ctor_get(v_x_1714_, 1);
v_isSharedCheck_1734_ = !lean_is_exclusive(v_x_1714_);
if (v_isSharedCheck_1734_ == 0)
{
v___x_1721_ = v_x_1714_;
v_isShared_1722_ = v_isSharedCheck_1734_;
goto v_resetjp_1720_;
}
else
{
lean_inc(v_tail_1719_);
lean_inc(v_head_1718_);
lean_dec(v_x_1714_);
v___x_1721_ = lean_box(0);
v_isShared_1722_ = v_isSharedCheck_1734_;
goto v_resetjp_1720_;
}
v_resetjp_1720_:
{
lean_object* v_receiverId_1723_; uint8_t v___x_1724_; 
v_receiverId_1723_ = lean_ctor_get(v_head_1718_, 2);
v___x_1724_ = lean_nat_dec_eq(v_receiverId_1723_, v___x_1713_);
if (v___x_1724_ == 0)
{
lean_object* v___x_1726_; 
if (v_isShared_1722_ == 0)
{
lean_ctor_set(v___x_1721_, 1, v_x_1715_);
v___x_1726_ = v___x_1721_;
goto v_reusejp_1725_;
}
else
{
lean_object* v_reuseFailAlloc_1729_; 
v_reuseFailAlloc_1729_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1729_, 0, v_head_1718_);
lean_ctor_set(v_reuseFailAlloc_1729_, 1, v_x_1715_);
v___x_1726_ = v_reuseFailAlloc_1729_;
goto v_reusejp_1725_;
}
v_reusejp_1725_:
{
v_x_1714_ = v_tail_1719_;
v_x_1715_ = v___x_1726_;
goto _start;
}
}
else
{
uint8_t v___x_1730_; lean_object* v___x_1731_; 
lean_del_object(v___x_1721_);
v___x_1730_ = 0;
v___x_1731_ = l___private_Std_Sync_Broadcast_0__Std_Broadcast_Consumer_resolve___redArg(v_head_1718_, v___x_1730_);
lean_dec(v_head_1718_);
v_x_1714_ = v_tail_1719_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1717_; 
v_tag_1717_ = 0;
struct lean_results_1 _res = {v_x_1715_, v_tag_1717_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4_spec__7___redArg___boxed(lean_object* v___x_1735_, lean_object* v_x_1736_, lean_object* v_x_1737_, lean_object* v___y_1738_){
_start:
{
lean_object* v_res_1739_; 
{
struct lean_results_1 _res = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4_spec__7___redArg(v___x_1735_, v_x_1736_, v_x_1737_);
v_res_1739_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1739_, 0, _res.v0);
}
lean_dec(v___x_1735_);
return v_res_1739_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4___redArg(lean_object* v___x_1740_, lean_object* v_q_1741_, lean_object* v___y_1742_){
_start:
{
lean_object* v_eList_1744_; lean_object* v_dList_1745_; lean_object* v___x_1747_; uint8_t v_isShared_1748_; uint8_t v_isSharedCheck_1766_; 
v_eList_1744_ = lean_ctor_get(v_q_1741_, 0);
v_dList_1745_ = lean_ctor_get(v_q_1741_, 1);
v_isSharedCheck_1766_ = !lean_is_exclusive(v_q_1741_);
if (v_isSharedCheck_1766_ == 0)
{
v___x_1747_ = v_q_1741_;
v_isShared_1748_ = v_isSharedCheck_1766_;
goto v_resetjp_1746_;
}
else
{
lean_inc(v_dList_1745_);
lean_inc(v_eList_1744_);
lean_dec(v_q_1741_);
v___x_1747_ = lean_box(0);
v_isShared_1748_ = v_isSharedCheck_1766_;
goto v_resetjp_1746_;
}
v_resetjp_1746_:
{
lean_object* v___x_1749_; lean_object* v___y_1750_; uint8_t v___y_1751_; lean_object* v___x_1752_; lean_object* v___y_1753_; uint8_t v___y_1754_; lean_object* v___x_1755_; uint8_t v___x_1756_; 
v___x_1749_ = lean_box(0);
{
struct lean_results_1 _res = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4_spec__7___redArg(v___x_1740_, v_dList_1745_, v___x_1749_);
v___y_1750_ = _res.v0;
v___y_1751_ = _res.v1;
}
v___x_1752_ = l_List_reverse___redArg(v___y_1750_);
{
struct lean_results_1 _res = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4_spec__7___redArg(v___x_1740_, v_eList_1744_, v___x_1749_);
v___y_1753_ = _res.v0;
v___y_1754_ = _res.v1;
}
v___x_1755_ = l_List_reverse___redArg(v___y_1753_);
v___x_1756_ = l_List_isEmpty___redArg(v___x_1752_);
if (v___x_1756_ == 0)
{
lean_object* v___x_1758_; 
if (v_isShared_1748_ == 0)
{
lean_ctor_set(v___x_1747_, 1, v___x_1752_);
lean_ctor_set(v___x_1747_, 0, v___x_1755_);
v___x_1758_ = v___x_1747_;
goto v_reusejp_1757_;
}
else
{
lean_object* v_reuseFailAlloc_1760_; 
v_reuseFailAlloc_1760_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1760_, 0, v___x_1755_);
lean_ctor_set(v_reuseFailAlloc_1760_, 1, v___x_1752_);
v___x_1758_ = v_reuseFailAlloc_1760_;
goto v_reusejp_1757_;
}
v_reusejp_1757_:
{
uint8_t v_tag_1759_; 
v_tag_1759_ = 0;
struct lean_results_1 _res = {v___x_1758_, v_tag_1759_};
return _res;
}
}
else
{
lean_object* v___x_1761_; lean_object* v___x_1763_; 
lean_dec(v___x_1752_);
v___x_1761_ = l_List_reverse___redArg(v___x_1755_);
if (v_isShared_1748_ == 0)
{
lean_ctor_set(v___x_1747_, 1, v___x_1761_);
lean_ctor_set(v___x_1747_, 0, v___x_1749_);
v___x_1763_ = v___x_1747_;
goto v_reusejp_1762_;
}
else
{
lean_object* v_reuseFailAlloc_1765_; 
v_reuseFailAlloc_1765_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1765_, 0, v___x_1749_);
lean_ctor_set(v_reuseFailAlloc_1765_, 1, v___x_1761_);
v___x_1763_ = v_reuseFailAlloc_1765_;
goto v_reusejp_1762_;
}
v_reusejp_1762_:
{
uint8_t v_tag_1764_; 
v_tag_1764_ = 0;
struct lean_results_1 _res = {v___x_1763_, v_tag_1764_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4___redArg___boxed(lean_object* v___x_1767_, lean_object* v_q_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_){
_start:
{
lean_object* v_res_1771_; 
{
struct lean_results_1 _res = l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4___redArg(v___x_1767_, v_q_1768_, v___y_1769_);
v_res_1771_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1771_, 0, _res.v0);
}
lean_dec(v___y_1769_);
lean_dec(v___x_1767_);
return v_res_1771_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__5___redArg(lean_object* v_as_1772_, size_t v_sz_1773_, size_t v_i_1774_, lean_object* v_b_1775_){
_start:
{
uint8_t v___x_1777_; 
v___x_1777_ = lean_usize_dec_lt(v_i_1774_, v_sz_1773_);
if (v___x_1777_ == 0)
{
uint8_t v_tag_1778_; 
v_tag_1778_ = 0;
struct lean_results_1 _res = {v_b_1775_, v_tag_1778_};
return _res;
}
else
{
lean_object* v___x_1779_; lean_object* v_a_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; size_t v___x_1783_; size_t v___x_1784_; 
v___x_1779_ = lean_box(0);
v_a_1780_ = lean_array_uget_borrowed(v_as_1772_, v_i_1774_);
v___x_1781_ = lean_box(v___x_1777_);
v___x_1782_ = lean_io_promise_resolve(v___x_1781_, v_a_1780_);
v___x_1783_ = ((size_t)1ULL);
v___x_1784_ = lean_usize_add(v_i_1774_, v___x_1783_);
v_i_1774_ = v___x_1784_;
v_b_1775_ = v___x_1779_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__5___redArg___boxed(lean_object* v_as_1787_, lean_object* v_sz_1788_, lean_object* v_i_1789_, lean_object* v_b_1790_, lean_object* v___y_1791_){
_start:
{
size_t v_sz_boxed_1792_; size_t v_i_boxed_1793_; lean_object* v_res_1794_; 
v_sz_boxed_1792_ = lean_unbox_usize(v_sz_1788_);
lean_dec(v_sz_1788_);
v_i_boxed_1793_ = lean_unbox_usize(v_i_1789_);
lean_dec(v_i_1789_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__5___redArg(v_as_1787_, v_sz_boxed_1792_, v_i_boxed_1793_, v_b_1790_);
v_res_1794_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1794_, 0, _res.v0);
}
lean_dec_ref(v_as_1787_);
return v_res_1794_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1___redArg(lean_object* v_place_1795_, lean_object* v_a_1796_){
_start:
{
lean_object* v___x_1798_; lean_object* v_capacity_1799_; lean_object* v_buffer_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; uint8_t v_tag_1803_; 
v___x_1798_ = lean_st_ref_get(v_a_1796_);
v_capacity_1799_ = lean_ctor_get(v___x_1798_, 2);
lean_inc(v_capacity_1799_);
v_buffer_1800_ = lean_ctor_get(v___x_1798_, 4);
lean_inc_ref(v_buffer_1800_);
lean_dec(v___x_1798_);
v___x_1801_ = lean_nat_mod(v_place_1795_, v_capacity_1799_);
lean_dec(v_capacity_1799_);
v___x_1802_ = lean_array_fget(v_buffer_1800_, v___x_1801_);
lean_dec(v___x_1801_);
lean_dec_ref(v_buffer_1800_);
v_tag_1803_ = 0;
struct lean_results_1 _res = {v___x_1802_, v_tag_1803_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1___redArg___boxed(lean_object* v_place_1804_, lean_object* v_a_1805_, lean_object* v___y_1806_){
_start:
{
lean_object* v_res_1807_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1___redArg(v_place_1804_, v_a_1805_);
v_res_1807_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1807_, 0, _res.v0);
}
lean_dec(v_a_1805_);
lean_dec(v_place_1804_);
return v_res_1807_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0___redArg(lean_object* v_a_1808_){
_start:
{
lean_object* v___x_1810_; lean_object* v_size_1811_; lean_object* v___x_1812_; uint8_t v___x_1813_; uint8_t v_tag_1814_; lean_object* v___x_1815_; 
v___x_1810_ = lean_st_ref_get(v_a_1808_);
v_size_1811_ = lean_ctor_get(v___x_1810_, 3);
lean_inc(v_size_1811_);
lean_dec(v___x_1810_);
v___x_1812_ = lean_unsigned_to_nat(0u);
v___x_1813_ = lean_nat_dec_eq(v_size_1811_, v___x_1812_);
lean_dec(v_size_1811_);
v_tag_1814_ = 0;
v___x_1815_ = lean_box(v___x_1813_);
struct lean_results_1 _res = {v___x_1815_, v_tag_1814_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0___redArg___boxed(lean_object* v_a_1816_, lean_object* v___y_1817_){
_start:
{
lean_object* v_res_1818_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0___redArg(v_a_1816_);
v_res_1818_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1818_, 0, _res.v0);
}
lean_dec(v_a_1816_);
return v_res_1818_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2___redArg(lean_object* v_slot_1819_, lean_object* v_next_1820_){
_start:
{
lean_object* v___x_1822_; lean_object* v_fst_1824_; lean_object* v_snd_1825_; lean_object* v_value_1828_; lean_object* v_pos_1829_; lean_object* v_remaining_1830_; uint8_t v___x_1831_; 
v___x_1822_ = lean_st_ref_take(v_slot_1819_);
v_value_1828_ = lean_ctor_get(v___x_1822_, 0);
v_pos_1829_ = lean_ctor_get(v___x_1822_, 1);
v_remaining_1830_ = lean_ctor_get(v___x_1822_, 2);
v___x_1831_ = lean_nat_dec_eq(v_next_1820_, v_pos_1829_);
if (v___x_1831_ == 0)
{
lean_object* v___x_1832_; lean_object* v___x_1833_; lean_object* v___x_1834_; 
v___x_1832_ = lean_box(0);
v___x_1833_ = lean_box(v___x_1831_);
v___x_1834_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1834_, 0, v___x_1832_);
lean_ctor_set(v___x_1834_, 1, v___x_1833_);
v_fst_1824_ = v___x_1834_;
v_snd_1825_ = v___x_1822_;
goto v___jp_1823_;
}
else
{
lean_object* v___x_1836_; uint8_t v_isShared_1837_; uint8_t v_isSharedCheck_1853_; 
lean_inc(v_remaining_1830_);
lean_inc(v_pos_1829_);
lean_inc(v_value_1828_);
v_isSharedCheck_1853_ = !lean_is_exclusive(v___x_1822_);
if (v_isSharedCheck_1853_ == 0)
{
lean_object* v_unused_1854_; lean_object* v_unused_1855_; lean_object* v_unused_1856_; 
v_unused_1854_ = lean_ctor_get(v___x_1822_, 2);
lean_dec(v_unused_1854_);
v_unused_1855_ = lean_ctor_get(v___x_1822_, 1);
lean_dec(v_unused_1855_);
v_unused_1856_ = lean_ctor_get(v___x_1822_, 0);
lean_dec(v_unused_1856_);
v___x_1836_ = v___x_1822_;
v_isShared_1837_ = v_isSharedCheck_1853_;
goto v_resetjp_1835_;
}
else
{
lean_dec(v___x_1822_);
v___x_1836_ = lean_box(0);
v_isShared_1837_ = v_isSharedCheck_1853_;
goto v_resetjp_1835_;
}
v_resetjp_1835_:
{
lean_object* v___x_1838_; uint8_t v___x_1839_; 
v___x_1838_ = lean_unsigned_to_nat(1u);
v___x_1839_ = lean_nat_dec_eq(v_remaining_1830_, v___x_1838_);
if (v___x_1839_ == 0)
{
lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1844_; 
v___x_1840_ = lean_box(v___x_1839_);
lean_inc(v_value_1828_);
v___x_1841_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1841_, 0, v_value_1828_);
lean_ctor_set(v___x_1841_, 1, v___x_1840_);
v___x_1842_ = lean_nat_sub(v_remaining_1830_, v___x_1838_);
lean_dec(v_remaining_1830_);
if (v_isShared_1837_ == 0)
{
lean_ctor_set(v___x_1836_, 2, v___x_1842_);
v___x_1844_ = v___x_1836_;
goto v_reusejp_1843_;
}
else
{
lean_object* v_reuseFailAlloc_1845_; 
v_reuseFailAlloc_1845_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1845_, 0, v_value_1828_);
lean_ctor_set(v_reuseFailAlloc_1845_, 1, v_pos_1829_);
lean_ctor_set(v_reuseFailAlloc_1845_, 2, v___x_1842_);
v___x_1844_ = v_reuseFailAlloc_1845_;
goto v_reusejp_1843_;
}
v_reusejp_1843_:
{
v_fst_1824_ = v___x_1841_;
v_snd_1825_ = v___x_1844_;
goto v___jp_1823_;
}
}
else
{
lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1851_; 
lean_dec(v_remaining_1830_);
v___x_1846_ = lean_box(v___x_1831_);
v___x_1847_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1847_, 0, v_value_1828_);
lean_ctor_set(v___x_1847_, 1, v___x_1846_);
v___x_1848_ = lean_box(0);
v___x_1849_ = lean_unsigned_to_nat(0u);
if (v_isShared_1837_ == 0)
{
lean_ctor_set(v___x_1836_, 2, v___x_1849_);
lean_ctor_set(v___x_1836_, 0, v___x_1848_);
v___x_1851_ = v___x_1836_;
goto v_reusejp_1850_;
}
else
{
lean_object* v_reuseFailAlloc_1852_; 
v_reuseFailAlloc_1852_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1852_, 0, v___x_1848_);
lean_ctor_set(v_reuseFailAlloc_1852_, 1, v_pos_1829_);
lean_ctor_set(v_reuseFailAlloc_1852_, 2, v___x_1849_);
v___x_1851_ = v_reuseFailAlloc_1852_;
goto v_reusejp_1850_;
}
v_reusejp_1850_:
{
v_fst_1824_ = v___x_1847_;
v_snd_1825_ = v___x_1851_;
goto v___jp_1823_;
}
}
}
}
v___jp_1823_:
{
lean_object* v___x_1826_; uint8_t v_tag_1827_; 
v___x_1826_ = lean_st_ref_put(v_slot_1819_, v_snd_1825_);
v_tag_1827_ = 0;
struct lean_results_1 _res = {v_fst_1824_, v_tag_1827_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2___redArg___boxed(lean_object* v_slot_1857_, lean_object* v_next_1858_, lean_object* v___y_1859_){
_start:
{
lean_object* v_res_1860_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2___redArg(v_slot_1857_, v_next_1858_);
v_res_1860_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1860_, 0, _res.v0);
}
lean_dec(v_next_1858_);
lean_dec(v_slot_1857_);
return v_res_1860_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0___redArg(lean_object* v_next_1861_, lean_object* v_a_1862_){
_start:
{
lean_object* v___x_1864_; lean_object* v___y_1865_; uint8_t v___y_1866_; uint8_t v___x_1867_; 
v___x_1864_ = lean_st_ref_get(v_a_1862_);
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0___redArg(v_a_1862_);
v___y_1865_ = _res.v0;
v___y_1866_ = _res.v1;
}
v___x_1867_ = lean_unbox(v___y_1865_);
lean_dec(v___y_1865_);
if (v___x_1867_ == 0)
{
lean_object* v_capacity_1868_; uint8_t v___x_1869_; lean_object* v___x_1870_; lean_object* v___y_1871_; uint8_t v___y_1872_; lean_object* v___y_1873_; uint8_t v___y_1874_; lean_object* v_fst_1875_; lean_object* v_snd_1876_; lean_object* v_st_1878_; lean_object* v___y_1879_; 
v_capacity_1868_ = lean_ctor_get(v___x_1864_, 2);
v___x_1869_ = 1;
v___x_1870_ = lean_nat_mod(v_next_1861_, v_capacity_1868_);
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1___redArg(v___x_1870_, v_a_1862_);
v___y_1871_ = _res.v0;
v___y_1872_ = _res.v1;
}
lean_dec(v___x_1870_);
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2___redArg(v___y_1871_, v_next_1861_);
v___y_1873_ = _res.v0;
v___y_1874_ = _res.v1;
}
lean_dec(v___y_1871_);
v_fst_1875_ = lean_ctor_get(v___y_1873_, 0);
lean_inc(v_fst_1875_);
v_snd_1876_ = lean_ctor_get(v___y_1873_, 1);
lean_inc(v_snd_1876_);
lean_dec(v___y_1873_);
if (lean_obj_tag(v_fst_1875_) == 1)
{
uint8_t v___x_1882_; 
v___x_1882_ = lean_unbox(v_snd_1876_);
lean_dec(v_snd_1876_);
if (v___x_1882_ == 0)
{
v_st_1878_ = v___x_1864_;
v___y_1879_ = v_a_1862_;
goto v___jp_1877_;
}
else
{
lean_object* v___x_1883_; lean_object* v_producers_1884_; lean_object* v_waiters_1885_; lean_object* v_capacity_1886_; lean_object* v_size_1887_; lean_object* v_buffer_1888_; lean_object* v_write_1889_; lean_object* v_read_1890_; lean_object* v_receivers_1891_; lean_object* v_nextId_1892_; uint8_t v_closed_1893_; lean_object* v_pos_1894_; lean_object* v___x_1895_; 
v___x_1883_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_dequeue___redArg(v___x_1864_);
v_producers_1884_ = lean_ctor_get(v___x_1883_, 0);
v_waiters_1885_ = lean_ctor_get(v___x_1883_, 1);
v_capacity_1886_ = lean_ctor_get(v___x_1883_, 2);
v_size_1887_ = lean_ctor_get(v___x_1883_, 3);
v_buffer_1888_ = lean_ctor_get(v___x_1883_, 4);
v_write_1889_ = lean_ctor_get(v___x_1883_, 5);
v_read_1890_ = lean_ctor_get(v___x_1883_, 6);
v_receivers_1891_ = lean_ctor_get(v___x_1883_, 7);
v_nextId_1892_ = lean_ctor_get(v___x_1883_, 8);
v_closed_1893_ = lean_ctor_get_uint8(v___x_1883_, sizeof(void*)*10);
v_pos_1894_ = lean_ctor_get(v___x_1883_, 9);
lean_inc_ref(v_producers_1884_);
v___x_1895_ = l_Std_Queue_dequeue_x3f___redArg(v_producers_1884_);
if (lean_obj_tag(v___x_1895_) == 1)
{
lean_object* v___x_1897_; uint8_t v_isShared_1898_; uint8_t v_isSharedCheck_1907_; 
lean_inc(v_pos_1894_);
lean_inc(v_nextId_1892_);
lean_inc(v_receivers_1891_);
lean_inc(v_read_1890_);
lean_inc(v_write_1889_);
lean_inc_ref(v_buffer_1888_);
lean_inc(v_size_1887_);
lean_inc(v_capacity_1886_);
lean_inc_ref(v_waiters_1885_);
v_isSharedCheck_1907_ = !lean_is_exclusive(v___x_1883_);
if (v_isSharedCheck_1907_ == 0)
{
lean_object* v_unused_1908_; lean_object* v_unused_1909_; lean_object* v_unused_1910_; lean_object* v_unused_1911_; lean_object* v_unused_1912_; lean_object* v_unused_1913_; lean_object* v_unused_1914_; lean_object* v_unused_1915_; lean_object* v_unused_1916_; lean_object* v_unused_1917_; 
v_unused_1908_ = lean_ctor_get(v___x_1883_, 9);
lean_dec(v_unused_1908_);
v_unused_1909_ = lean_ctor_get(v___x_1883_, 8);
lean_dec(v_unused_1909_);
v_unused_1910_ = lean_ctor_get(v___x_1883_, 7);
lean_dec(v_unused_1910_);
v_unused_1911_ = lean_ctor_get(v___x_1883_, 6);
lean_dec(v_unused_1911_);
v_unused_1912_ = lean_ctor_get(v___x_1883_, 5);
lean_dec(v_unused_1912_);
v_unused_1913_ = lean_ctor_get(v___x_1883_, 4);
lean_dec(v_unused_1913_);
v_unused_1914_ = lean_ctor_get(v___x_1883_, 3);
lean_dec(v_unused_1914_);
v_unused_1915_ = lean_ctor_get(v___x_1883_, 2);
lean_dec(v_unused_1915_);
v_unused_1916_ = lean_ctor_get(v___x_1883_, 1);
lean_dec(v_unused_1916_);
v_unused_1917_ = lean_ctor_get(v___x_1883_, 0);
lean_dec(v_unused_1917_);
v___x_1897_ = v___x_1883_;
v_isShared_1898_ = v_isSharedCheck_1907_;
goto v_resetjp_1896_;
}
else
{
lean_dec(v___x_1883_);
v___x_1897_ = lean_box(0);
v_isShared_1898_ = v_isSharedCheck_1907_;
goto v_resetjp_1896_;
}
v_resetjp_1896_:
{
lean_object* v_val_1899_; lean_object* v_fst_1900_; lean_object* v_snd_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1905_; 
v_val_1899_ = lean_ctor_get(v___x_1895_, 0);
lean_inc(v_val_1899_);
lean_dec_ref_known(v___x_1895_, 1);
v_fst_1900_ = lean_ctor_get(v_val_1899_, 0);
lean_inc(v_fst_1900_);
v_snd_1901_ = lean_ctor_get(v_val_1899_, 1);
lean_inc(v_snd_1901_);
lean_dec(v_val_1899_);
v___x_1902_ = lean_box(v___x_1869_);
v___x_1903_ = lean_io_promise_resolve(v___x_1902_, v_fst_1900_);
lean_dec(v_fst_1900_);
if (v_isShared_1898_ == 0)
{
lean_ctor_set(v___x_1897_, 0, v_snd_1901_);
v___x_1905_ = v___x_1897_;
goto v_reusejp_1904_;
}
else
{
lean_object* v_reuseFailAlloc_1906_; 
v_reuseFailAlloc_1906_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_1906_, 0, v_snd_1901_);
lean_ctor_set(v_reuseFailAlloc_1906_, 1, v_waiters_1885_);
lean_ctor_set(v_reuseFailAlloc_1906_, 2, v_capacity_1886_);
lean_ctor_set(v_reuseFailAlloc_1906_, 3, v_size_1887_);
lean_ctor_set(v_reuseFailAlloc_1906_, 4, v_buffer_1888_);
lean_ctor_set(v_reuseFailAlloc_1906_, 5, v_write_1889_);
lean_ctor_set(v_reuseFailAlloc_1906_, 6, v_read_1890_);
lean_ctor_set(v_reuseFailAlloc_1906_, 7, v_receivers_1891_);
lean_ctor_set(v_reuseFailAlloc_1906_, 8, v_nextId_1892_);
lean_ctor_set(v_reuseFailAlloc_1906_, 9, v_pos_1894_);
lean_ctor_set_uint8(v_reuseFailAlloc_1906_, sizeof(void*)*10, v_closed_1893_);
v___x_1905_ = v_reuseFailAlloc_1906_;
goto v_reusejp_1904_;
}
v_reusejp_1904_:
{
v_st_1878_ = v___x_1905_;
v___y_1879_ = v_a_1862_;
goto v___jp_1877_;
}
}
}
else
{
lean_dec(v___x_1895_);
v_st_1878_ = v___x_1883_;
v___y_1879_ = v_a_1862_;
goto v___jp_1877_;
}
}
}
else
{
lean_object* v___x_1918_; uint8_t v_tag_1919_; 
lean_dec(v_snd_1876_);
lean_dec(v_fst_1875_);
lean_dec(v___x_1864_);
v___x_1918_ = lean_box(0);
v_tag_1919_ = 0;
struct lean_results_1 _res = {v___x_1918_, v_tag_1919_};
return _res;
}
v___jp_1877_:
{
lean_object* v___x_1880_; uint8_t v_tag_1881_; 
v___x_1880_ = lean_st_ref_swap(v___y_1879_, v_st_1878_);
lean_dec(v___x_1880_);
v_tag_1881_ = 0;
struct lean_results_1 _res = {v_fst_1875_, v_tag_1881_};
return _res;
}
}
else
{
lean_object* v___x_1920_; uint8_t v_tag_1921_; 
lean_dec(v___x_1864_);
v___x_1920_ = lean_box(0);
v_tag_1921_ = 0;
struct lean_results_1 _res = {v___x_1920_, v_tag_1921_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0___redArg___boxed(lean_object* v_next_1922_, lean_object* v_a_1923_, lean_object* v___y_1924_){
_start:
{
lean_object* v_res_1925_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0___redArg(v_next_1922_, v_a_1923_);
v_res_1925_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1925_, 0, _res.v0);
}
lean_dec(v_a_1923_);
lean_dec(v_next_1922_);
return v_res_1925_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2___redArg(lean_object* v_a_1926_, lean_object* v___y_1927_){
_start:
{
lean_object* v_fst_1929_; lean_object* v_snd_1930_; lean_object* v___x_1932_; uint8_t v_isShared_1933_; uint8_t v_isSharedCheck_1955_; 
v_fst_1929_ = lean_ctor_get(v_a_1926_, 0);
v_snd_1930_ = lean_ctor_get(v_a_1926_, 1);
v_isSharedCheck_1955_ = !lean_is_exclusive(v_a_1926_);
if (v_isSharedCheck_1955_ == 0)
{
v___x_1932_ = v_a_1926_;
v_isShared_1933_ = v_isSharedCheck_1955_;
goto v_resetjp_1931_;
}
else
{
lean_inc(v_snd_1930_);
lean_inc(v_fst_1929_);
lean_dec(v_a_1926_);
v___x_1932_ = lean_box(0);
v_isShared_1933_ = v_isSharedCheck_1955_;
goto v_resetjp_1931_;
}
v_resetjp_1931_:
{
lean_object* v_size_1939_; lean_object* v_pos_1940_; uint8_t v___x_1941_; 
v_size_1939_ = lean_ctor_get(v_fst_1929_, 3);
v_pos_1940_ = lean_ctor_get(v_fst_1929_, 9);
v___x_1941_ = lean_nat_dec_lt(v_snd_1930_, v_pos_1940_);
if (v___x_1941_ == 0)
{
goto v___jp_1934_;
}
else
{
lean_object* v___x_1942_; uint8_t v___x_1943_; 
v___x_1942_ = lean_unsigned_to_nat(0u);
v___x_1943_ = lean_nat_dec_lt(v___x_1942_, v_size_1939_);
if (v___x_1943_ == 0)
{
goto v___jp_1934_;
}
else
{
lean_object* v___y_1944_; uint8_t v___y_1945_; 
lean_del_object(v___x_1932_);
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0___redArg(v_snd_1930_, v___y_1927_);
v___y_1944_ = _res.v0;
v___y_1945_ = _res.v1;
}
if (v___y_1945_ == 0)
{
if (lean_obj_tag(v___y_1944_) == 1)
{
lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; 
lean_dec_ref_known(v___y_1944_, 1);
lean_dec(v_fst_1929_);
v___x_1946_ = lean_st_ref_get(v___y_1927_);
v___x_1947_ = lean_unsigned_to_nat(1u);
v___x_1948_ = lean_nat_add(v_snd_1930_, v___x_1947_);
lean_dec(v_snd_1930_);
v___x_1949_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1949_, 0, v___x_1946_);
lean_ctor_set(v___x_1949_, 1, v___x_1948_);
v_a_1926_ = v___x_1949_;
goto _start;
}
else
{
lean_object* v___x_1952_; uint8_t v_tag_1953_; 
lean_dec(v___y_1944_);
v___x_1952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1952_, 0, v_fst_1929_);
lean_ctor_set(v___x_1952_, 1, v_snd_1930_);
v_tag_1953_ = 0;
struct lean_results_1 _res = {v___x_1952_, v_tag_1953_};
return _res;
}
}
else
{
uint8_t v_tag_1954_; 
lean_dec(v_snd_1930_);
lean_dec(v_fst_1929_);
v_tag_1954_ = 1;
struct lean_results_1 _res = {v___y_1944_, v_tag_1954_};
return _res;
}
}
}
v___jp_1934_:
{
lean_object* v___x_1936_; 
if (v_isShared_1933_ == 0)
{
v___x_1936_ = v___x_1932_;
goto v_reusejp_1935_;
}
else
{
lean_object* v_reuseFailAlloc_1938_; 
v_reuseFailAlloc_1938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1938_, 0, v_fst_1929_);
lean_ctor_set(v_reuseFailAlloc_1938_, 1, v_snd_1930_);
v___x_1936_ = v_reuseFailAlloc_1938_;
goto v_reusejp_1935_;
}
v_reusejp_1935_:
{
uint8_t v_tag_1937_; 
v_tag_1937_ = 0;
struct lean_results_1 _res = {v___x_1936_, v_tag_1937_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2___redArg___boxed(lean_object* v_a_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_){
_start:
{
lean_object* v_res_1959_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2___redArg(v_a_1956_, v___y_1957_);
v_res_1959_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1959_, 0, _res.v0);
}
lean_dec(v___y_1957_);
return v_res_1959_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(lean_object* v_t_1960_, lean_object* v_k_1961_){
_start:
{
if (!lean_is_scalar(v_t_1960_))
{
lean_object* v_k_1962_; lean_object* v_v_1963_; lean_object* v_l_1964_; lean_object* v_r_1965_; uint8_t v___x_1966_; 
v_k_1962_ = lean_ctor_get(v_t_1960_, 1);
v_v_1963_ = lean_ctor_get(v_t_1960_, 2);
v_l_1964_ = lean_ctor_get(v_t_1960_, 3);
v_r_1965_ = lean_ctor_get(v_t_1960_, 4);
v___x_1966_ = lean_nat_dec_lt(v_k_1961_, v_k_1962_);
if (v___x_1966_ == 0)
{
uint8_t v___x_1967_; 
v___x_1967_ = lean_nat_dec_eq(v_k_1961_, v_k_1962_);
if (v___x_1967_ == 0)
{
v_t_1960_ = v_r_1965_;
goto _start;
}
else
{
lean_object* v___x_1969_; 
lean_inc(v_v_1963_);
v___x_1969_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1969_, 0, v_v_1963_);
return v___x_1969_;
}
}
else
{
v_t_1960_ = v_l_1964_;
goto _start;
}
}
else
{
lean_object* v___x_1971_; 
v___x_1971_ = lean_box(0);
return v___x_1971_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg___boxed(lean_object* v_t_1972_, lean_object* v_k_1973_){
_start:
{
lean_object* v_res_1974_; 
v_res_1974_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(v_t_1972_, v_k_1973_);
lean_dec(v_k_1973_);
lean_dec(v_t_1972_);
return v_res_1974_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___redArg(lean_object* v_k_1975_, lean_object* v_t_1976_){
_start:
{
if (!lean_is_scalar(v_t_1976_))
{
lean_object* v_k_1977_; lean_object* v_v_1978_; lean_object* v_l_1979_; lean_object* v_r_1980_; lean_object* v___x_1982_; uint8_t v_isShared_1983_; uint8_t v_isSharedCheck_2608_; 
v_k_1977_ = lean_ctor_get(v_t_1976_, 1);
v_v_1978_ = lean_ctor_get(v_t_1976_, 2);
v_l_1979_ = lean_ctor_get(v_t_1976_, 3);
v_r_1980_ = lean_ctor_get(v_t_1976_, 4);
v_isSharedCheck_2608_ = !lean_is_exclusive(v_t_1976_);
if (v_isSharedCheck_2608_ == 0)
{
lean_object* v_unused_2609_; 
v_unused_2609_ = lean_ctor_get(v_t_1976_, 0);
lean_dec(v_unused_2609_);
v___x_1982_ = v_t_1976_;
v_isShared_1983_ = v_isSharedCheck_2608_;
goto v_resetjp_1981_;
}
else
{
lean_inc(v_r_1980_);
lean_inc(v_l_1979_);
lean_inc(v_v_1978_);
lean_inc(v_k_1977_);
lean_dec(v_t_1976_);
v___x_1982_ = lean_box(0);
v_isShared_1983_ = v_isSharedCheck_2608_;
goto v_resetjp_1981_;
}
v_resetjp_1981_:
{
uint8_t v___x_1984_; 
v___x_1984_ = lean_nat_dec_lt(v_k_1975_, v_k_1977_);
if (v___x_1984_ == 0)
{
uint8_t v___x_1985_; 
v___x_1985_ = lean_nat_dec_eq(v_k_1975_, v_k_1977_);
if (v___x_1985_ == 0)
{
lean_object* v_impl_1986_; lean_object* v___x_1987_; 
v_impl_1986_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___redArg(v_k_1975_, v_r_1980_);
v___x_1987_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_1986_))
{
if (!lean_is_scalar(v_l_1979_))
{
lean_object* v_size_1988_; lean_object* v_size_1989_; lean_object* v_k_1990_; lean_object* v_v_1991_; lean_object* v_l_1992_; lean_object* v_r_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; uint8_t v___x_1996_; 
v_size_1988_ = lean_ctor_get(v_impl_1986_, 0);
v_size_1989_ = lean_ctor_get(v_l_1979_, 0);
v_k_1990_ = lean_ctor_get(v_l_1979_, 1);
v_v_1991_ = lean_ctor_get(v_l_1979_, 2);
v_l_1992_ = lean_ctor_get(v_l_1979_, 3);
v_r_1993_ = lean_ctor_get(v_l_1979_, 4);
lean_inc(v_r_1993_);
v___x_1994_ = lean_unsigned_to_nat(3u);
v___x_1995_ = lean_nat_mul(v___x_1994_, v_size_1988_);
v___x_1996_ = lean_nat_dec_lt(v___x_1995_, v_size_1989_);
lean_dec(v___x_1995_);
if (v___x_1996_ == 0)
{
lean_object* v___x_1997_; lean_object* v___x_1998_; lean_object* v___x_2000_; 
lean_dec(v_r_1993_);
v___x_1997_ = lean_nat_add(v___x_1987_, v_size_1989_);
v___x_1998_ = lean_nat_add(v___x_1997_, v_size_1988_);
lean_dec(v___x_1997_);
if (v_isShared_1983_ == 0)
{
lean_ctor_set(v___x_1982_, 4, v_impl_1986_);
lean_ctor_set(v___x_1982_, 0, v___x_1998_);
v___x_2000_ = v___x_1982_;
goto v_reusejp_1999_;
}
else
{
lean_object* v_reuseFailAlloc_2001_; 
v_reuseFailAlloc_2001_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2001_, 0, v___x_1998_);
lean_ctor_set(v_reuseFailAlloc_2001_, 1, v_k_1977_);
lean_ctor_set(v_reuseFailAlloc_2001_, 2, v_v_1978_);
lean_ctor_set(v_reuseFailAlloc_2001_, 3, v_l_1979_);
lean_ctor_set(v_reuseFailAlloc_2001_, 4, v_impl_1986_);
v___x_2000_ = v_reuseFailAlloc_2001_;
goto v_reusejp_1999_;
}
v_reusejp_1999_:
{
return v___x_2000_;
}
}
else
{
lean_object* v___x_2003_; uint8_t v_isShared_2004_; uint8_t v_isSharedCheck_2058_; 
lean_inc(v_l_1992_);
lean_inc(v_v_1991_);
lean_inc(v_k_1990_);
lean_inc(v_size_1989_);
v_isSharedCheck_2058_ = !lean_is_exclusive(v_l_1979_);
if (v_isSharedCheck_2058_ == 0)
{
lean_object* v_unused_2059_; lean_object* v_unused_2060_; lean_object* v_unused_2061_; lean_object* v_unused_2062_; lean_object* v_unused_2063_; 
v_unused_2059_ = lean_ctor_get(v_l_1979_, 4);
lean_dec(v_unused_2059_);
v_unused_2060_ = lean_ctor_get(v_l_1979_, 3);
lean_dec(v_unused_2060_);
v_unused_2061_ = lean_ctor_get(v_l_1979_, 2);
lean_dec(v_unused_2061_);
v_unused_2062_ = lean_ctor_get(v_l_1979_, 1);
lean_dec(v_unused_2062_);
v_unused_2063_ = lean_ctor_get(v_l_1979_, 0);
lean_dec(v_unused_2063_);
v___x_2003_ = v_l_1979_;
v_isShared_2004_ = v_isSharedCheck_2058_;
goto v_resetjp_2002_;
}
else
{
lean_dec(v_l_1979_);
v___x_2003_ = lean_box(0);
v_isShared_2004_ = v_isSharedCheck_2058_;
goto v_resetjp_2002_;
}
v_resetjp_2002_:
{
lean_object* v_size_2005_; lean_object* v_size_2006_; lean_object* v_k_2007_; lean_object* v_v_2008_; lean_object* v_l_2009_; lean_object* v_r_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; uint8_t v___x_2013_; 
v_size_2005_ = lean_ctor_get(v_l_1992_, 0);
v_size_2006_ = lean_ctor_get(v_r_1993_, 0);
v_k_2007_ = lean_ctor_get(v_r_1993_, 1);
v_v_2008_ = lean_ctor_get(v_r_1993_, 2);
v_l_2009_ = lean_ctor_get(v_r_1993_, 3);
v_r_2010_ = lean_ctor_get(v_r_1993_, 4);
v___x_2011_ = lean_unsigned_to_nat(2u);
v___x_2012_ = lean_nat_mul(v___x_2011_, v_size_2005_);
v___x_2013_ = lean_nat_dec_lt(v_size_2006_, v___x_2012_);
lean_dec(v___x_2012_);
if (v___x_2013_ == 0)
{
lean_object* v___x_2015_; uint8_t v_isShared_2016_; uint8_t v_isSharedCheck_2042_; 
lean_inc(v_r_2010_);
lean_inc(v_l_2009_);
lean_inc(v_v_2008_);
lean_inc(v_k_2007_);
v_isSharedCheck_2042_ = !lean_is_exclusive(v_r_1993_);
if (v_isSharedCheck_2042_ == 0)
{
lean_object* v_unused_2043_; lean_object* v_unused_2044_; lean_object* v_unused_2045_; lean_object* v_unused_2046_; lean_object* v_unused_2047_; 
v_unused_2043_ = lean_ctor_get(v_r_1993_, 4);
lean_dec(v_unused_2043_);
v_unused_2044_ = lean_ctor_get(v_r_1993_, 3);
lean_dec(v_unused_2044_);
v_unused_2045_ = lean_ctor_get(v_r_1993_, 2);
lean_dec(v_unused_2045_);
v_unused_2046_ = lean_ctor_get(v_r_1993_, 1);
lean_dec(v_unused_2046_);
v_unused_2047_ = lean_ctor_get(v_r_1993_, 0);
lean_dec(v_unused_2047_);
v___x_2015_ = v_r_1993_;
v_isShared_2016_ = v_isSharedCheck_2042_;
goto v_resetjp_2014_;
}
else
{
lean_dec(v_r_1993_);
v___x_2015_ = lean_box(0);
v_isShared_2016_ = v_isSharedCheck_2042_;
goto v_resetjp_2014_;
}
v_resetjp_2014_:
{
lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___y_2020_; lean_object* v___y_2021_; lean_object* v___y_2022_; lean_object* v___x_2030_; lean_object* v___y_2032_; 
v___x_2017_ = lean_nat_add(v___x_1987_, v_size_1989_);
lean_dec(v_size_1989_);
v___x_2018_ = lean_nat_add(v___x_2017_, v_size_1988_);
lean_dec(v___x_2017_);
v___x_2030_ = lean_nat_add(v___x_1987_, v_size_2005_);
if (!lean_is_scalar(v_l_2009_))
{
lean_object* v_size_2040_; 
v_size_2040_ = lean_ctor_get(v_l_2009_, 0);
lean_inc(v_size_2040_);
v___y_2032_ = v_size_2040_;
goto v___jp_2031_;
}
else
{
lean_object* v___x_2041_; 
v___x_2041_ = lean_unsigned_to_nat(0u);
v___y_2032_ = v___x_2041_;
goto v___jp_2031_;
}
v___jp_2019_:
{
lean_object* v___x_2023_; lean_object* v___x_2025_; 
v___x_2023_ = lean_nat_add(v___y_2021_, v___y_2022_);
lean_dec(v___y_2022_);
lean_dec(v___y_2021_);
if (v_isShared_2016_ == 0)
{
lean_ctor_set(v___x_2015_, 4, v_impl_1986_);
lean_ctor_set(v___x_2015_, 3, v_r_2010_);
lean_ctor_set(v___x_2015_, 2, v_v_1978_);
lean_ctor_set(v___x_2015_, 1, v_k_1977_);
lean_ctor_set(v___x_2015_, 0, v___x_2023_);
v___x_2025_ = v___x_2015_;
goto v_reusejp_2024_;
}
else
{
lean_object* v_reuseFailAlloc_2029_; 
v_reuseFailAlloc_2029_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2029_, 0, v___x_2023_);
lean_ctor_set(v_reuseFailAlloc_2029_, 1, v_k_1977_);
lean_ctor_set(v_reuseFailAlloc_2029_, 2, v_v_1978_);
lean_ctor_set(v_reuseFailAlloc_2029_, 3, v_r_2010_);
lean_ctor_set(v_reuseFailAlloc_2029_, 4, v_impl_1986_);
v___x_2025_ = v_reuseFailAlloc_2029_;
goto v_reusejp_2024_;
}
v_reusejp_2024_:
{
lean_object* v___x_2027_; 
if (v_isShared_2004_ == 0)
{
lean_ctor_set(v___x_2003_, 4, v___x_2025_);
lean_ctor_set(v___x_2003_, 3, v___y_2020_);
lean_ctor_set(v___x_2003_, 2, v_v_2008_);
lean_ctor_set(v___x_2003_, 1, v_k_2007_);
lean_ctor_set(v___x_2003_, 0, v___x_2018_);
v___x_2027_ = v___x_2003_;
goto v_reusejp_2026_;
}
else
{
lean_object* v_reuseFailAlloc_2028_; 
v_reuseFailAlloc_2028_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2028_, 0, v___x_2018_);
lean_ctor_set(v_reuseFailAlloc_2028_, 1, v_k_2007_);
lean_ctor_set(v_reuseFailAlloc_2028_, 2, v_v_2008_);
lean_ctor_set(v_reuseFailAlloc_2028_, 3, v___y_2020_);
lean_ctor_set(v_reuseFailAlloc_2028_, 4, v___x_2025_);
v___x_2027_ = v_reuseFailAlloc_2028_;
goto v_reusejp_2026_;
}
v_reusejp_2026_:
{
return v___x_2027_;
}
}
}
v___jp_2031_:
{
lean_object* v___x_2033_; lean_object* v___x_2035_; 
v___x_2033_ = lean_nat_add(v___x_2030_, v___y_2032_);
lean_dec(v___y_2032_);
lean_dec(v___x_2030_);
if (v_isShared_1983_ == 0)
{
lean_ctor_set(v___x_1982_, 4, v_l_2009_);
lean_ctor_set(v___x_1982_, 3, v_l_1992_);
lean_ctor_set(v___x_1982_, 2, v_v_1991_);
lean_ctor_set(v___x_1982_, 1, v_k_1990_);
lean_ctor_set(v___x_1982_, 0, v___x_2033_);
v___x_2035_ = v___x_1982_;
goto v_reusejp_2034_;
}
else
{
lean_object* v_reuseFailAlloc_2039_; 
v_reuseFailAlloc_2039_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2039_, 0, v___x_2033_);
lean_ctor_set(v_reuseFailAlloc_2039_, 1, v_k_1990_);
lean_ctor_set(v_reuseFailAlloc_2039_, 2, v_v_1991_);
lean_ctor_set(v_reuseFailAlloc_2039_, 3, v_l_1992_);
lean_ctor_set(v_reuseFailAlloc_2039_, 4, v_l_2009_);
v___x_2035_ = v_reuseFailAlloc_2039_;
goto v_reusejp_2034_;
}
v_reusejp_2034_:
{
lean_object* v___x_2036_; 
v___x_2036_ = lean_nat_add(v___x_1987_, v_size_1988_);
if (!lean_is_scalar(v_r_2010_))
{
lean_object* v_size_2037_; 
v_size_2037_ = lean_ctor_get(v_r_2010_, 0);
lean_inc(v_size_2037_);
v___y_2020_ = v___x_2035_;
v___y_2021_ = v___x_2036_;
v___y_2022_ = v_size_2037_;
goto v___jp_2019_;
}
else
{
lean_object* v___x_2038_; 
v___x_2038_ = lean_unsigned_to_nat(0u);
v___y_2020_ = v___x_2035_;
v___y_2021_ = v___x_2036_;
v___y_2022_ = v___x_2038_;
goto v___jp_2019_;
}
}
}
}
}
else
{
lean_object* v___x_2048_; lean_object* v___x_2049_; lean_object* v___x_2050_; lean_object* v___x_2051_; lean_object* v___x_2053_; 
v___x_2048_ = lean_nat_add(v___x_1987_, v_size_1989_);
lean_dec(v_size_1989_);
v___x_2049_ = lean_nat_add(v___x_2048_, v_size_1988_);
lean_dec(v___x_2048_);
v___x_2050_ = lean_nat_add(v___x_1987_, v_size_1988_);
v___x_2051_ = lean_nat_add(v___x_2050_, v_size_2006_);
lean_dec(v___x_2050_);
if (v_isShared_2004_ == 0)
{
lean_ctor_set(v___x_2003_, 4, v_impl_1986_);
lean_ctor_set(v___x_2003_, 3, v_r_1993_);
lean_ctor_set(v___x_2003_, 2, v_v_1978_);
lean_ctor_set(v___x_2003_, 1, v_k_1977_);
lean_ctor_set(v___x_2003_, 0, v___x_2051_);
v___x_2053_ = v___x_2003_;
goto v_reusejp_2052_;
}
else
{
lean_object* v_reuseFailAlloc_2057_; 
v_reuseFailAlloc_2057_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2057_, 0, v___x_2051_);
lean_ctor_set(v_reuseFailAlloc_2057_, 1, v_k_1977_);
lean_ctor_set(v_reuseFailAlloc_2057_, 2, v_v_1978_);
lean_ctor_set(v_reuseFailAlloc_2057_, 3, v_r_1993_);
lean_ctor_set(v_reuseFailAlloc_2057_, 4, v_impl_1986_);
v___x_2053_ = v_reuseFailAlloc_2057_;
goto v_reusejp_2052_;
}
v_reusejp_2052_:
{
lean_object* v___x_2055_; 
if (v_isShared_1983_ == 0)
{
lean_ctor_set(v___x_1982_, 4, v___x_2053_);
lean_ctor_set(v___x_1982_, 3, v_l_1992_);
lean_ctor_set(v___x_1982_, 2, v_v_1991_);
lean_ctor_set(v___x_1982_, 1, v_k_1990_);
lean_ctor_set(v___x_1982_, 0, v___x_2049_);
v___x_2055_ = v___x_1982_;
goto v_reusejp_2054_;
}
else
{
lean_object* v_reuseFailAlloc_2056_; 
v_reuseFailAlloc_2056_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2056_, 0, v___x_2049_);
lean_ctor_set(v_reuseFailAlloc_2056_, 1, v_k_1990_);
lean_ctor_set(v_reuseFailAlloc_2056_, 2, v_v_1991_);
lean_ctor_set(v_reuseFailAlloc_2056_, 3, v_l_1992_);
lean_ctor_set(v_reuseFailAlloc_2056_, 4, v___x_2053_);
v___x_2055_ = v_reuseFailAlloc_2056_;
goto v_reusejp_2054_;
}
v_reusejp_2054_:
{
return v___x_2055_;
}
}
}
}
}
}
else
{
lean_object* v_size_2064_; lean_object* v___x_2065_; lean_object* v___x_2067_; 
v_size_2064_ = lean_ctor_get(v_impl_1986_, 0);
v___x_2065_ = lean_nat_add(v___x_1987_, v_size_2064_);
if (v_isShared_1983_ == 0)
{
lean_ctor_set(v___x_1982_, 4, v_impl_1986_);
lean_ctor_set(v___x_1982_, 0, v___x_2065_);
v___x_2067_ = v___x_1982_;
goto v_reusejp_2066_;
}
else
{
lean_object* v_reuseFailAlloc_2068_; 
v_reuseFailAlloc_2068_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2068_, 0, v___x_2065_);
lean_ctor_set(v_reuseFailAlloc_2068_, 1, v_k_1977_);
lean_ctor_set(v_reuseFailAlloc_2068_, 2, v_v_1978_);
lean_ctor_set(v_reuseFailAlloc_2068_, 3, v_l_1979_);
lean_ctor_set(v_reuseFailAlloc_2068_, 4, v_impl_1986_);
v___x_2067_ = v_reuseFailAlloc_2068_;
goto v_reusejp_2066_;
}
v_reusejp_2066_:
{
return v___x_2067_;
}
}
}
else
{
if (!lean_is_scalar(v_l_1979_))
{
lean_object* v_l_2069_; 
v_l_2069_ = lean_ctor_get(v_l_1979_, 3);
if (!lean_is_scalar(v_l_2069_))
{
lean_object* v_r_2070_; 
lean_inc_ref(v_l_2069_);
v_r_2070_ = lean_ctor_get(v_l_1979_, 4);
lean_inc(v_r_2070_);
if (!lean_is_scalar(v_r_2070_))
{
lean_object* v_size_2071_; lean_object* v_k_2072_; lean_object* v_v_2073_; lean_object* v___x_2075_; uint8_t v_isShared_2076_; uint8_t v_isSharedCheck_2086_; 
v_size_2071_ = lean_ctor_get(v_l_1979_, 0);
v_k_2072_ = lean_ctor_get(v_l_1979_, 1);
v_v_2073_ = lean_ctor_get(v_l_1979_, 2);
v_isSharedCheck_2086_ = !lean_is_exclusive(v_l_1979_);
if (v_isSharedCheck_2086_ == 0)
{
lean_object* v_unused_2087_; lean_object* v_unused_2088_; 
v_unused_2087_ = lean_ctor_get(v_l_1979_, 4);
lean_dec(v_unused_2087_);
v_unused_2088_ = lean_ctor_get(v_l_1979_, 3);
lean_dec(v_unused_2088_);
v___x_2075_ = v_l_1979_;
v_isShared_2076_ = v_isSharedCheck_2086_;
goto v_resetjp_2074_;
}
else
{
lean_inc(v_v_2073_);
lean_inc(v_k_2072_);
lean_inc(v_size_2071_);
lean_dec(v_l_1979_);
v___x_2075_ = lean_box(0);
v_isShared_2076_ = v_isSharedCheck_2086_;
goto v_resetjp_2074_;
}
v_resetjp_2074_:
{
lean_object* v_size_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v___x_2081_; 
v_size_2077_ = lean_ctor_get(v_r_2070_, 0);
v___x_2078_ = lean_nat_add(v___x_1987_, v_size_2071_);
lean_dec(v_size_2071_);
v___x_2079_ = lean_nat_add(v___x_1987_, v_size_2077_);
if (v_isShared_2076_ == 0)
{
lean_ctor_set(v___x_2075_, 4, v_impl_1986_);
lean_ctor_set(v___x_2075_, 3, v_r_2070_);
lean_ctor_set(v___x_2075_, 2, v_v_1978_);
lean_ctor_set(v___x_2075_, 1, v_k_1977_);
lean_ctor_set(v___x_2075_, 0, v___x_2079_);
v___x_2081_ = v___x_2075_;
goto v_reusejp_2080_;
}
else
{
lean_object* v_reuseFailAlloc_2085_; 
v_reuseFailAlloc_2085_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2085_, 0, v___x_2079_);
lean_ctor_set(v_reuseFailAlloc_2085_, 1, v_k_1977_);
lean_ctor_set(v_reuseFailAlloc_2085_, 2, v_v_1978_);
lean_ctor_set(v_reuseFailAlloc_2085_, 3, v_r_2070_);
lean_ctor_set(v_reuseFailAlloc_2085_, 4, v_impl_1986_);
v___x_2081_ = v_reuseFailAlloc_2085_;
goto v_reusejp_2080_;
}
v_reusejp_2080_:
{
lean_object* v___x_2083_; 
if (v_isShared_1983_ == 0)
{
lean_ctor_set(v___x_1982_, 4, v___x_2081_);
lean_ctor_set(v___x_1982_, 3, v_l_2069_);
lean_ctor_set(v___x_1982_, 2, v_v_2073_);
lean_ctor_set(v___x_1982_, 1, v_k_2072_);
lean_ctor_set(v___x_1982_, 0, v___x_2078_);
v___x_2083_ = v___x_1982_;
goto v_reusejp_2082_;
}
else
{
lean_object* v_reuseFailAlloc_2084_; 
v_reuseFailAlloc_2084_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2084_, 0, v___x_2078_);
lean_ctor_set(v_reuseFailAlloc_2084_, 1, v_k_2072_);
lean_ctor_set(v_reuseFailAlloc_2084_, 2, v_v_2073_);
lean_ctor_set(v_reuseFailAlloc_2084_, 3, v_l_2069_);
lean_ctor_set(v_reuseFailAlloc_2084_, 4, v___x_2081_);
v___x_2083_ = v_reuseFailAlloc_2084_;
goto v_reusejp_2082_;
}
v_reusejp_2082_:
{
return v___x_2083_;
}
}
}
}
else
{
lean_object* v_k_2089_; lean_object* v_v_2090_; lean_object* v___x_2092_; uint8_t v_isShared_2093_; uint8_t v_isSharedCheck_2101_; 
v_k_2089_ = lean_ctor_get(v_l_1979_, 1);
v_v_2090_ = lean_ctor_get(v_l_1979_, 2);
v_isSharedCheck_2101_ = !lean_is_exclusive(v_l_1979_);
if (v_isSharedCheck_2101_ == 0)
{
lean_object* v_unused_2102_; lean_object* v_unused_2103_; lean_object* v_unused_2104_; 
v_unused_2102_ = lean_ctor_get(v_l_1979_, 4);
lean_dec(v_unused_2102_);
v_unused_2103_ = lean_ctor_get(v_l_1979_, 3);
lean_dec(v_unused_2103_);
v_unused_2104_ = lean_ctor_get(v_l_1979_, 0);
lean_dec(v_unused_2104_);
v___x_2092_ = v_l_1979_;
v_isShared_2093_ = v_isSharedCheck_2101_;
goto v_resetjp_2091_;
}
else
{
lean_inc(v_v_2090_);
lean_inc(v_k_2089_);
lean_dec(v_l_1979_);
v___x_2092_ = lean_box(0);
v_isShared_2093_ = v_isSharedCheck_2101_;
goto v_resetjp_2091_;
}
v_resetjp_2091_:
{
lean_object* v___x_2094_; lean_object* v___x_2096_; 
v___x_2094_ = lean_unsigned_to_nat(3u);
if (v_isShared_2093_ == 0)
{
lean_ctor_set(v___x_2092_, 3, v_r_2070_);
lean_ctor_set(v___x_2092_, 2, v_v_1978_);
lean_ctor_set(v___x_2092_, 1, v_k_1977_);
lean_ctor_set(v___x_2092_, 0, v___x_1987_);
v___x_2096_ = v___x_2092_;
goto v_reusejp_2095_;
}
else
{
lean_object* v_reuseFailAlloc_2100_; 
v_reuseFailAlloc_2100_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2100_, 0, v___x_1987_);
lean_ctor_set(v_reuseFailAlloc_2100_, 1, v_k_1977_);
lean_ctor_set(v_reuseFailAlloc_2100_, 2, v_v_1978_);
lean_ctor_set(v_reuseFailAlloc_2100_, 3, v_r_2070_);
lean_ctor_set(v_reuseFailAlloc_2100_, 4, v_r_2070_);
v___x_2096_ = v_reuseFailAlloc_2100_;
goto v_reusejp_2095_;
}
v_reusejp_2095_:
{
lean_object* v___x_2098_; 
if (v_isShared_1983_ == 0)
{
lean_ctor_set(v___x_1982_, 4, v___x_2096_);
lean_ctor_set(v___x_1982_, 3, v_l_2069_);
lean_ctor_set(v___x_1982_, 2, v_v_2090_);
lean_ctor_set(v___x_1982_, 1, v_k_2089_);
lean_ctor_set(v___x_1982_, 0, v___x_2094_);
v___x_2098_ = v___x_1982_;
goto v_reusejp_2097_;
}
else
{
lean_object* v_reuseFailAlloc_2099_; 
v_reuseFailAlloc_2099_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2099_, 0, v___x_2094_);
lean_ctor_set(v_reuseFailAlloc_2099_, 1, v_k_2089_);
lean_ctor_set(v_reuseFailAlloc_2099_, 2, v_v_2090_);
lean_ctor_set(v_reuseFailAlloc_2099_, 3, v_l_2069_);
lean_ctor_set(v_reuseFailAlloc_2099_, 4, v___x_2096_);
v___x_2098_ = v_reuseFailAlloc_2099_;
goto v_reusejp_2097_;
}
v_reusejp_2097_:
{
return v___x_2098_;
}
}
}
}
}
else
{
lean_object* v_r_2105_; 
v_r_2105_ = lean_ctor_get(v_l_1979_, 4);
lean_inc(v_r_2105_);
if (!lean_is_scalar(v_r_2105_))
{
lean_object* v_k_2106_; lean_object* v_v_2107_; lean_object* v___x_2109_; uint8_t v_isShared_2110_; uint8_t v_isSharedCheck_2130_; 
lean_inc(v_l_2069_);
v_k_2106_ = lean_ctor_get(v_l_1979_, 1);
v_v_2107_ = lean_ctor_get(v_l_1979_, 2);
v_isSharedCheck_2130_ = !lean_is_exclusive(v_l_1979_);
if (v_isSharedCheck_2130_ == 0)
{
lean_object* v_unused_2131_; lean_object* v_unused_2132_; lean_object* v_unused_2133_; 
v_unused_2131_ = lean_ctor_get(v_l_1979_, 4);
lean_dec(v_unused_2131_);
v_unused_2132_ = lean_ctor_get(v_l_1979_, 3);
lean_dec(v_unused_2132_);
v_unused_2133_ = lean_ctor_get(v_l_1979_, 0);
lean_dec(v_unused_2133_);
v___x_2109_ = v_l_1979_;
v_isShared_2110_ = v_isSharedCheck_2130_;
goto v_resetjp_2108_;
}
else
{
lean_inc(v_v_2107_);
lean_inc(v_k_2106_);
lean_dec(v_l_1979_);
v___x_2109_ = lean_box(0);
v_isShared_2110_ = v_isSharedCheck_2130_;
goto v_resetjp_2108_;
}
v_resetjp_2108_:
{
lean_object* v_k_2111_; lean_object* v_v_2112_; lean_object* v___x_2114_; uint8_t v_isShared_2115_; uint8_t v_isSharedCheck_2126_; 
v_k_2111_ = lean_ctor_get(v_r_2105_, 1);
v_v_2112_ = lean_ctor_get(v_r_2105_, 2);
v_isSharedCheck_2126_ = !lean_is_exclusive(v_r_2105_);
if (v_isSharedCheck_2126_ == 0)
{
lean_object* v_unused_2127_; lean_object* v_unused_2128_; lean_object* v_unused_2129_; 
v_unused_2127_ = lean_ctor_get(v_r_2105_, 4);
lean_dec(v_unused_2127_);
v_unused_2128_ = lean_ctor_get(v_r_2105_, 3);
lean_dec(v_unused_2128_);
v_unused_2129_ = lean_ctor_get(v_r_2105_, 0);
lean_dec(v_unused_2129_);
v___x_2114_ = v_r_2105_;
v_isShared_2115_ = v_isSharedCheck_2126_;
goto v_resetjp_2113_;
}
else
{
lean_inc(v_v_2112_);
lean_inc(v_k_2111_);
lean_dec(v_r_2105_);
v___x_2114_ = lean_box(0);
v_isShared_2115_ = v_isSharedCheck_2126_;
goto v_resetjp_2113_;
}
v_resetjp_2113_:
{
lean_object* v___x_2116_; lean_object* v___x_2118_; 
v___x_2116_ = lean_unsigned_to_nat(3u);
if (v_isShared_2115_ == 0)
{
lean_ctor_set(v___x_2114_, 4, v_l_2069_);
lean_ctor_set(v___x_2114_, 3, v_l_2069_);
lean_ctor_set(v___x_2114_, 2, v_v_2107_);
lean_ctor_set(v___x_2114_, 1, v_k_2106_);
lean_ctor_set(v___x_2114_, 0, v___x_1987_);
v___x_2118_ = v___x_2114_;
goto v_reusejp_2117_;
}
else
{
lean_object* v_reuseFailAlloc_2125_; 
v_reuseFailAlloc_2125_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2125_, 0, v___x_1987_);
lean_ctor_set(v_reuseFailAlloc_2125_, 1, v_k_2106_);
lean_ctor_set(v_reuseFailAlloc_2125_, 2, v_v_2107_);
lean_ctor_set(v_reuseFailAlloc_2125_, 3, v_l_2069_);
lean_ctor_set(v_reuseFailAlloc_2125_, 4, v_l_2069_);
v___x_2118_ = v_reuseFailAlloc_2125_;
goto v_reusejp_2117_;
}
v_reusejp_2117_:
{
lean_object* v___x_2120_; 
if (v_isShared_2110_ == 0)
{
lean_ctor_set(v___x_2109_, 4, v_l_2069_);
lean_ctor_set(v___x_2109_, 2, v_v_1978_);
lean_ctor_set(v___x_2109_, 1, v_k_1977_);
lean_ctor_set(v___x_2109_, 0, v___x_1987_);
v___x_2120_ = v___x_2109_;
goto v_reusejp_2119_;
}
else
{
lean_object* v_reuseFailAlloc_2124_; 
v_reuseFailAlloc_2124_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2124_, 0, v___x_1987_);
lean_ctor_set(v_reuseFailAlloc_2124_, 1, v_k_1977_);
lean_ctor_set(v_reuseFailAlloc_2124_, 2, v_v_1978_);
lean_ctor_set(v_reuseFailAlloc_2124_, 3, v_l_2069_);
lean_ctor_set(v_reuseFailAlloc_2124_, 4, v_l_2069_);
v___x_2120_ = v_reuseFailAlloc_2124_;
goto v_reusejp_2119_;
}
v_reusejp_2119_:
{
lean_object* v___x_2122_; 
if (v_isShared_1983_ == 0)
{
lean_ctor_set(v___x_1982_, 4, v___x_2120_);
lean_ctor_set(v___x_1982_, 3, v___x_2118_);
lean_ctor_set(v___x_1982_, 2, v_v_2112_);
lean_ctor_set(v___x_1982_, 1, v_k_2111_);
lean_ctor_set(v___x_1982_, 0, v___x_2116_);
v___x_2122_ = v___x_1982_;
goto v_reusejp_2121_;
}
else
{
lean_object* v_reuseFailAlloc_2123_; 
v_reuseFailAlloc_2123_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2123_, 0, v___x_2116_);
lean_ctor_set(v_reuseFailAlloc_2123_, 1, v_k_2111_);
lean_ctor_set(v_reuseFailAlloc_2123_, 2, v_v_2112_);
lean_ctor_set(v_reuseFailAlloc_2123_, 3, v___x_2118_);
lean_ctor_set(v_reuseFailAlloc_2123_, 4, v___x_2120_);
v___x_2122_ = v_reuseFailAlloc_2123_;
goto v_reusejp_2121_;
}
v_reusejp_2121_:
{
return v___x_2122_;
}
}
}
}
}
}
else
{
lean_object* v___x_2134_; lean_object* v___x_2136_; 
v___x_2134_ = lean_unsigned_to_nat(2u);
if (v_isShared_1983_ == 0)
{
lean_ctor_set(v___x_1982_, 4, v_r_2105_);
lean_ctor_set(v___x_1982_, 0, v___x_2134_);
v___x_2136_ = v___x_1982_;
goto v_reusejp_2135_;
}
else
{
lean_object* v_reuseFailAlloc_2137_; 
v_reuseFailAlloc_2137_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2137_, 0, v___x_2134_);
lean_ctor_set(v_reuseFailAlloc_2137_, 1, v_k_1977_);
lean_ctor_set(v_reuseFailAlloc_2137_, 2, v_v_1978_);
lean_ctor_set(v_reuseFailAlloc_2137_, 3, v_l_1979_);
lean_ctor_set(v_reuseFailAlloc_2137_, 4, v_r_2105_);
v___x_2136_ = v_reuseFailAlloc_2137_;
goto v_reusejp_2135_;
}
v_reusejp_2135_:
{
return v___x_2136_;
}
}
}
}
else
{
lean_object* v___x_2139_; 
if (v_isShared_1983_ == 0)
{
lean_ctor_set(v___x_1982_, 4, v_l_1979_);
lean_ctor_set(v___x_1982_, 0, v___x_1987_);
v___x_2139_ = v___x_1982_;
goto v_reusejp_2138_;
}
else
{
lean_object* v_reuseFailAlloc_2140_; 
v_reuseFailAlloc_2140_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2140_, 0, v___x_1987_);
lean_ctor_set(v_reuseFailAlloc_2140_, 1, v_k_1977_);
lean_ctor_set(v_reuseFailAlloc_2140_, 2, v_v_1978_);
lean_ctor_set(v_reuseFailAlloc_2140_, 3, v_l_1979_);
lean_ctor_set(v_reuseFailAlloc_2140_, 4, v_l_1979_);
v___x_2139_ = v_reuseFailAlloc_2140_;
goto v_reusejp_2138_;
}
v_reusejp_2138_:
{
return v___x_2139_;
}
}
}
}
else
{
lean_del_object(v___x_1982_);
lean_dec(v_v_1978_);
lean_dec(v_k_1977_);
if (!lean_is_scalar(v_l_1979_))
{
if (!lean_is_scalar(v_r_1980_))
{
lean_object* v_size_2141_; lean_object* v_k_2142_; lean_object* v_v_2143_; lean_object* v_l_2144_; lean_object* v_r_2145_; lean_object* v_size_2146_; lean_object* v_k_2147_; lean_object* v_v_2148_; lean_object* v_l_2149_; lean_object* v_r_2150_; lean_object* v___x_2151_; uint8_t v___x_2152_; 
v_size_2141_ = lean_ctor_get(v_l_1979_, 0);
v_k_2142_ = lean_ctor_get(v_l_1979_, 1);
v_v_2143_ = lean_ctor_get(v_l_1979_, 2);
v_l_2144_ = lean_ctor_get(v_l_1979_, 3);
v_r_2145_ = lean_ctor_get(v_l_1979_, 4);
lean_inc(v_r_2145_);
v_size_2146_ = lean_ctor_get(v_r_1980_, 0);
v_k_2147_ = lean_ctor_get(v_r_1980_, 1);
v_v_2148_ = lean_ctor_get(v_r_1980_, 2);
v_l_2149_ = lean_ctor_get(v_r_1980_, 3);
lean_inc(v_l_2149_);
v_r_2150_ = lean_ctor_get(v_r_1980_, 4);
v___x_2151_ = lean_unsigned_to_nat(1u);
v___x_2152_ = lean_nat_dec_lt(v_size_2141_, v_size_2146_);
if (v___x_2152_ == 0)
{
lean_object* v___x_2154_; uint8_t v_isShared_2155_; uint8_t v_isSharedCheck_2288_; 
lean_inc(v_l_2144_);
lean_inc(v_v_2143_);
lean_inc(v_k_2142_);
v_isSharedCheck_2288_ = !lean_is_exclusive(v_l_1979_);
if (v_isSharedCheck_2288_ == 0)
{
lean_object* v_unused_2289_; lean_object* v_unused_2290_; lean_object* v_unused_2291_; lean_object* v_unused_2292_; lean_object* v_unused_2293_; 
v_unused_2289_ = lean_ctor_get(v_l_1979_, 4);
lean_dec(v_unused_2289_);
v_unused_2290_ = lean_ctor_get(v_l_1979_, 3);
lean_dec(v_unused_2290_);
v_unused_2291_ = lean_ctor_get(v_l_1979_, 2);
lean_dec(v_unused_2291_);
v_unused_2292_ = lean_ctor_get(v_l_1979_, 1);
lean_dec(v_unused_2292_);
v_unused_2293_ = lean_ctor_get(v_l_1979_, 0);
lean_dec(v_unused_2293_);
v___x_2154_ = v_l_1979_;
v_isShared_2155_ = v_isSharedCheck_2288_;
goto v_resetjp_2153_;
}
else
{
lean_dec(v_l_1979_);
v___x_2154_ = lean_box(0);
v_isShared_2155_ = v_isSharedCheck_2288_;
goto v_resetjp_2153_;
}
v_resetjp_2153_:
{
lean_object* v___x_2156_; lean_object* v_tree_2157_; 
v___x_2156_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_2142_, v_v_2143_, v_l_2144_, v_r_2145_);
v_tree_2157_ = lean_ctor_get(v___x_2156_, 2);
if (!lean_is_scalar(v_tree_2157_))
{
lean_object* v_k_2158_; lean_object* v_v_2159_; lean_object* v_size_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; uint8_t v___x_2163_; 
lean_inc_ref(v_tree_2157_);
v_k_2158_ = lean_ctor_get(v___x_2156_, 0);
lean_inc(v_k_2158_);
v_v_2159_ = lean_ctor_get(v___x_2156_, 1);
lean_inc(v_v_2159_);
lean_dec_ref(v___x_2156_);
v_size_2160_ = lean_ctor_get(v_tree_2157_, 0);
v___x_2161_ = lean_unsigned_to_nat(3u);
v___x_2162_ = lean_nat_mul(v___x_2161_, v_size_2160_);
v___x_2163_ = lean_nat_dec_lt(v___x_2162_, v_size_2146_);
lean_dec(v___x_2162_);
if (v___x_2163_ == 0)
{
lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2167_; 
lean_dec(v_l_2149_);
v___x_2164_ = lean_nat_add(v___x_2151_, v_size_2160_);
v___x_2165_ = lean_nat_add(v___x_2164_, v_size_2146_);
lean_dec(v___x_2164_);
if (v_isShared_2155_ == 0)
{
lean_ctor_set(v___x_2154_, 4, v_r_1980_);
lean_ctor_set(v___x_2154_, 3, v_tree_2157_);
lean_ctor_set(v___x_2154_, 2, v_v_2159_);
lean_ctor_set(v___x_2154_, 1, v_k_2158_);
lean_ctor_set(v___x_2154_, 0, v___x_2165_);
v___x_2167_ = v___x_2154_;
goto v_reusejp_2166_;
}
else
{
lean_object* v_reuseFailAlloc_2168_; 
v_reuseFailAlloc_2168_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2168_, 0, v___x_2165_);
lean_ctor_set(v_reuseFailAlloc_2168_, 1, v_k_2158_);
lean_ctor_set(v_reuseFailAlloc_2168_, 2, v_v_2159_);
lean_ctor_set(v_reuseFailAlloc_2168_, 3, v_tree_2157_);
lean_ctor_set(v_reuseFailAlloc_2168_, 4, v_r_1980_);
v___x_2167_ = v_reuseFailAlloc_2168_;
goto v_reusejp_2166_;
}
v_reusejp_2166_:
{
return v___x_2167_;
}
}
else
{
lean_object* v___x_2170_; uint8_t v_isShared_2171_; uint8_t v_isSharedCheck_2223_; 
lean_inc(v_r_2150_);
lean_inc(v_v_2148_);
lean_inc(v_k_2147_);
lean_inc(v_size_2146_);
v_isSharedCheck_2223_ = !lean_is_exclusive(v_r_1980_);
if (v_isSharedCheck_2223_ == 0)
{
lean_object* v_unused_2224_; lean_object* v_unused_2225_; lean_object* v_unused_2226_; lean_object* v_unused_2227_; lean_object* v_unused_2228_; 
v_unused_2224_ = lean_ctor_get(v_r_1980_, 4);
lean_dec(v_unused_2224_);
v_unused_2225_ = lean_ctor_get(v_r_1980_, 3);
lean_dec(v_unused_2225_);
v_unused_2226_ = lean_ctor_get(v_r_1980_, 2);
lean_dec(v_unused_2226_);
v_unused_2227_ = lean_ctor_get(v_r_1980_, 1);
lean_dec(v_unused_2227_);
v_unused_2228_ = lean_ctor_get(v_r_1980_, 0);
lean_dec(v_unused_2228_);
v___x_2170_ = v_r_1980_;
v_isShared_2171_ = v_isSharedCheck_2223_;
goto v_resetjp_2169_;
}
else
{
lean_dec(v_r_1980_);
v___x_2170_ = lean_box(0);
v_isShared_2171_ = v_isSharedCheck_2223_;
goto v_resetjp_2169_;
}
v_resetjp_2169_:
{
lean_object* v_size_2172_; lean_object* v_k_2173_; lean_object* v_v_2174_; lean_object* v_l_2175_; lean_object* v_r_2176_; lean_object* v_size_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; uint8_t v___x_2180_; 
v_size_2172_ = lean_ctor_get(v_l_2149_, 0);
v_k_2173_ = lean_ctor_get(v_l_2149_, 1);
v_v_2174_ = lean_ctor_get(v_l_2149_, 2);
v_l_2175_ = lean_ctor_get(v_l_2149_, 3);
v_r_2176_ = lean_ctor_get(v_l_2149_, 4);
v_size_2177_ = lean_ctor_get(v_r_2150_, 0);
v___x_2178_ = lean_unsigned_to_nat(2u);
v___x_2179_ = lean_nat_mul(v___x_2178_, v_size_2177_);
v___x_2180_ = lean_nat_dec_lt(v_size_2172_, v___x_2179_);
lean_dec(v___x_2179_);
if (v___x_2180_ == 0)
{
lean_object* v___x_2182_; uint8_t v_isShared_2183_; uint8_t v_isSharedCheck_2208_; 
lean_inc(v_r_2176_);
lean_inc(v_l_2175_);
lean_inc(v_v_2174_);
lean_inc(v_k_2173_);
v_isSharedCheck_2208_ = !lean_is_exclusive(v_l_2149_);
if (v_isSharedCheck_2208_ == 0)
{
lean_object* v_unused_2209_; lean_object* v_unused_2210_; lean_object* v_unused_2211_; lean_object* v_unused_2212_; lean_object* v_unused_2213_; 
v_unused_2209_ = lean_ctor_get(v_l_2149_, 4);
lean_dec(v_unused_2209_);
v_unused_2210_ = lean_ctor_get(v_l_2149_, 3);
lean_dec(v_unused_2210_);
v_unused_2211_ = lean_ctor_get(v_l_2149_, 2);
lean_dec(v_unused_2211_);
v_unused_2212_ = lean_ctor_get(v_l_2149_, 1);
lean_dec(v_unused_2212_);
v_unused_2213_ = lean_ctor_get(v_l_2149_, 0);
lean_dec(v_unused_2213_);
v___x_2182_ = v_l_2149_;
v_isShared_2183_ = v_isSharedCheck_2208_;
goto v_resetjp_2181_;
}
else
{
lean_dec(v_l_2149_);
v___x_2182_ = lean_box(0);
v_isShared_2183_ = v_isSharedCheck_2208_;
goto v_resetjp_2181_;
}
v_resetjp_2181_:
{
lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v___y_2187_; lean_object* v___y_2188_; lean_object* v___y_2189_; lean_object* v___y_2198_; 
v___x_2184_ = lean_nat_add(v___x_2151_, v_size_2160_);
v___x_2185_ = lean_nat_add(v___x_2184_, v_size_2146_);
lean_dec(v_size_2146_);
if (!lean_is_scalar(v_l_2175_))
{
lean_object* v_size_2206_; 
v_size_2206_ = lean_ctor_get(v_l_2175_, 0);
lean_inc(v_size_2206_);
v___y_2198_ = v_size_2206_;
goto v___jp_2197_;
}
else
{
lean_object* v___x_2207_; 
v___x_2207_ = lean_unsigned_to_nat(0u);
v___y_2198_ = v___x_2207_;
goto v___jp_2197_;
}
v___jp_2186_:
{
lean_object* v___x_2190_; lean_object* v___x_2192_; 
v___x_2190_ = lean_nat_add(v___y_2188_, v___y_2189_);
lean_dec(v___y_2189_);
lean_dec(v___y_2188_);
if (v_isShared_2183_ == 0)
{
lean_ctor_set(v___x_2182_, 4, v_r_2150_);
lean_ctor_set(v___x_2182_, 3, v_r_2176_);
lean_ctor_set(v___x_2182_, 2, v_v_2148_);
lean_ctor_set(v___x_2182_, 1, v_k_2147_);
lean_ctor_set(v___x_2182_, 0, v___x_2190_);
v___x_2192_ = v___x_2182_;
goto v_reusejp_2191_;
}
else
{
lean_object* v_reuseFailAlloc_2196_; 
v_reuseFailAlloc_2196_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2196_, 0, v___x_2190_);
lean_ctor_set(v_reuseFailAlloc_2196_, 1, v_k_2147_);
lean_ctor_set(v_reuseFailAlloc_2196_, 2, v_v_2148_);
lean_ctor_set(v_reuseFailAlloc_2196_, 3, v_r_2176_);
lean_ctor_set(v_reuseFailAlloc_2196_, 4, v_r_2150_);
v___x_2192_ = v_reuseFailAlloc_2196_;
goto v_reusejp_2191_;
}
v_reusejp_2191_:
{
lean_object* v___x_2194_; 
if (v_isShared_2171_ == 0)
{
lean_ctor_set(v___x_2170_, 4, v___x_2192_);
lean_ctor_set(v___x_2170_, 3, v___y_2187_);
lean_ctor_set(v___x_2170_, 2, v_v_2174_);
lean_ctor_set(v___x_2170_, 1, v_k_2173_);
lean_ctor_set(v___x_2170_, 0, v___x_2185_);
v___x_2194_ = v___x_2170_;
goto v_reusejp_2193_;
}
else
{
lean_object* v_reuseFailAlloc_2195_; 
v_reuseFailAlloc_2195_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2195_, 0, v___x_2185_);
lean_ctor_set(v_reuseFailAlloc_2195_, 1, v_k_2173_);
lean_ctor_set(v_reuseFailAlloc_2195_, 2, v_v_2174_);
lean_ctor_set(v_reuseFailAlloc_2195_, 3, v___y_2187_);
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
v___jp_2197_:
{
lean_object* v___x_2199_; lean_object* v___x_2201_; 
v___x_2199_ = lean_nat_add(v___x_2184_, v___y_2198_);
lean_dec(v___y_2198_);
lean_dec(v___x_2184_);
if (v_isShared_2155_ == 0)
{
lean_ctor_set(v___x_2154_, 4, v_l_2175_);
lean_ctor_set(v___x_2154_, 3, v_tree_2157_);
lean_ctor_set(v___x_2154_, 2, v_v_2159_);
lean_ctor_set(v___x_2154_, 1, v_k_2158_);
lean_ctor_set(v___x_2154_, 0, v___x_2199_);
v___x_2201_ = v___x_2154_;
goto v_reusejp_2200_;
}
else
{
lean_object* v_reuseFailAlloc_2205_; 
v_reuseFailAlloc_2205_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2205_, 0, v___x_2199_);
lean_ctor_set(v_reuseFailAlloc_2205_, 1, v_k_2158_);
lean_ctor_set(v_reuseFailAlloc_2205_, 2, v_v_2159_);
lean_ctor_set(v_reuseFailAlloc_2205_, 3, v_tree_2157_);
lean_ctor_set(v_reuseFailAlloc_2205_, 4, v_l_2175_);
v___x_2201_ = v_reuseFailAlloc_2205_;
goto v_reusejp_2200_;
}
v_reusejp_2200_:
{
lean_object* v___x_2202_; 
v___x_2202_ = lean_nat_add(v___x_2151_, v_size_2177_);
if (!lean_is_scalar(v_r_2176_))
{
lean_object* v_size_2203_; 
v_size_2203_ = lean_ctor_get(v_r_2176_, 0);
lean_inc(v_size_2203_);
v___y_2187_ = v___x_2201_;
v___y_2188_ = v___x_2202_;
v___y_2189_ = v_size_2203_;
goto v___jp_2186_;
}
else
{
lean_object* v___x_2204_; 
v___x_2204_ = lean_unsigned_to_nat(0u);
v___y_2187_ = v___x_2201_;
v___y_2188_ = v___x_2202_;
v___y_2189_ = v___x_2204_;
goto v___jp_2186_;
}
}
}
}
}
else
{
lean_object* v___x_2214_; lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v___x_2218_; 
v___x_2214_ = lean_nat_add(v___x_2151_, v_size_2160_);
v___x_2215_ = lean_nat_add(v___x_2214_, v_size_2146_);
lean_dec(v_size_2146_);
v___x_2216_ = lean_nat_add(v___x_2214_, v_size_2172_);
lean_dec(v___x_2214_);
if (v_isShared_2171_ == 0)
{
lean_ctor_set(v___x_2170_, 4, v_l_2149_);
lean_ctor_set(v___x_2170_, 3, v_tree_2157_);
lean_ctor_set(v___x_2170_, 2, v_v_2159_);
lean_ctor_set(v___x_2170_, 1, v_k_2158_);
lean_ctor_set(v___x_2170_, 0, v___x_2216_);
v___x_2218_ = v___x_2170_;
goto v_reusejp_2217_;
}
else
{
lean_object* v_reuseFailAlloc_2222_; 
v_reuseFailAlloc_2222_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2222_, 0, v___x_2216_);
lean_ctor_set(v_reuseFailAlloc_2222_, 1, v_k_2158_);
lean_ctor_set(v_reuseFailAlloc_2222_, 2, v_v_2159_);
lean_ctor_set(v_reuseFailAlloc_2222_, 3, v_tree_2157_);
lean_ctor_set(v_reuseFailAlloc_2222_, 4, v_l_2149_);
v___x_2218_ = v_reuseFailAlloc_2222_;
goto v_reusejp_2217_;
}
v_reusejp_2217_:
{
lean_object* v___x_2220_; 
if (v_isShared_2155_ == 0)
{
lean_ctor_set(v___x_2154_, 4, v_r_2150_);
lean_ctor_set(v___x_2154_, 3, v___x_2218_);
lean_ctor_set(v___x_2154_, 2, v_v_2148_);
lean_ctor_set(v___x_2154_, 1, v_k_2147_);
lean_ctor_set(v___x_2154_, 0, v___x_2215_);
v___x_2220_ = v___x_2154_;
goto v_reusejp_2219_;
}
else
{
lean_object* v_reuseFailAlloc_2221_; 
v_reuseFailAlloc_2221_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2221_, 0, v___x_2215_);
lean_ctor_set(v_reuseFailAlloc_2221_, 1, v_k_2147_);
lean_ctor_set(v_reuseFailAlloc_2221_, 2, v_v_2148_);
lean_ctor_set(v_reuseFailAlloc_2221_, 3, v___x_2218_);
lean_ctor_set(v_reuseFailAlloc_2221_, 4, v_r_2150_);
v___x_2220_ = v_reuseFailAlloc_2221_;
goto v_reusejp_2219_;
}
v_reusejp_2219_:
{
return v___x_2220_;
}
}
}
}
}
}
else
{
lean_object* v___x_2230_; uint8_t v_isShared_2231_; uint8_t v_isSharedCheck_2282_; 
lean_inc(v_r_2150_);
lean_inc(v_v_2148_);
lean_inc(v_k_2147_);
lean_inc(v_size_2146_);
v_isSharedCheck_2282_ = !lean_is_exclusive(v_r_1980_);
if (v_isSharedCheck_2282_ == 0)
{
lean_object* v_unused_2283_; lean_object* v_unused_2284_; lean_object* v_unused_2285_; lean_object* v_unused_2286_; lean_object* v_unused_2287_; 
v_unused_2283_ = lean_ctor_get(v_r_1980_, 4);
lean_dec(v_unused_2283_);
v_unused_2284_ = lean_ctor_get(v_r_1980_, 3);
lean_dec(v_unused_2284_);
v_unused_2285_ = lean_ctor_get(v_r_1980_, 2);
lean_dec(v_unused_2285_);
v_unused_2286_ = lean_ctor_get(v_r_1980_, 1);
lean_dec(v_unused_2286_);
v_unused_2287_ = lean_ctor_get(v_r_1980_, 0);
lean_dec(v_unused_2287_);
v___x_2230_ = v_r_1980_;
v_isShared_2231_ = v_isSharedCheck_2282_;
goto v_resetjp_2229_;
}
else
{
lean_dec(v_r_1980_);
v___x_2230_ = lean_box(0);
v_isShared_2231_ = v_isSharedCheck_2282_;
goto v_resetjp_2229_;
}
v_resetjp_2229_:
{
if (!lean_is_scalar(v_l_2149_))
{
if (!lean_is_scalar(v_r_2150_))
{
lean_object* v_k_2232_; lean_object* v_v_2233_; lean_object* v_size_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; lean_object* v___x_2238_; 
lean_inc(v_tree_2157_);
v_k_2232_ = lean_ctor_get(v___x_2156_, 0);
lean_inc(v_k_2232_);
v_v_2233_ = lean_ctor_get(v___x_2156_, 1);
lean_inc(v_v_2233_);
lean_dec_ref(v___x_2156_);
v_size_2234_ = lean_ctor_get(v_l_2149_, 0);
v___x_2235_ = lean_nat_add(v___x_2151_, v_size_2146_);
lean_dec(v_size_2146_);
v___x_2236_ = lean_nat_add(v___x_2151_, v_size_2234_);
if (v_isShared_2231_ == 0)
{
lean_ctor_set(v___x_2230_, 4, v_l_2149_);
lean_ctor_set(v___x_2230_, 3, v_tree_2157_);
lean_ctor_set(v___x_2230_, 2, v_v_2233_);
lean_ctor_set(v___x_2230_, 1, v_k_2232_);
lean_ctor_set(v___x_2230_, 0, v___x_2236_);
v___x_2238_ = v___x_2230_;
goto v_reusejp_2237_;
}
else
{
lean_object* v_reuseFailAlloc_2242_; 
v_reuseFailAlloc_2242_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2242_, 0, v___x_2236_);
lean_ctor_set(v_reuseFailAlloc_2242_, 1, v_k_2232_);
lean_ctor_set(v_reuseFailAlloc_2242_, 2, v_v_2233_);
lean_ctor_set(v_reuseFailAlloc_2242_, 3, v_tree_2157_);
lean_ctor_set(v_reuseFailAlloc_2242_, 4, v_l_2149_);
v___x_2238_ = v_reuseFailAlloc_2242_;
goto v_reusejp_2237_;
}
v_reusejp_2237_:
{
lean_object* v___x_2240_; 
if (v_isShared_2155_ == 0)
{
lean_ctor_set(v___x_2154_, 4, v_r_2150_);
lean_ctor_set(v___x_2154_, 3, v___x_2238_);
lean_ctor_set(v___x_2154_, 2, v_v_2148_);
lean_ctor_set(v___x_2154_, 1, v_k_2147_);
lean_ctor_set(v___x_2154_, 0, v___x_2235_);
v___x_2240_ = v___x_2154_;
goto v_reusejp_2239_;
}
else
{
lean_object* v_reuseFailAlloc_2241_; 
v_reuseFailAlloc_2241_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2241_, 0, v___x_2235_);
lean_ctor_set(v_reuseFailAlloc_2241_, 1, v_k_2147_);
lean_ctor_set(v_reuseFailAlloc_2241_, 2, v_v_2148_);
lean_ctor_set(v_reuseFailAlloc_2241_, 3, v___x_2238_);
lean_ctor_set(v_reuseFailAlloc_2241_, 4, v_r_2150_);
v___x_2240_ = v_reuseFailAlloc_2241_;
goto v_reusejp_2239_;
}
v_reusejp_2239_:
{
return v___x_2240_;
}
}
}
else
{
lean_object* v_k_2243_; lean_object* v_v_2244_; lean_object* v_k_2245_; lean_object* v_v_2246_; lean_object* v___x_2248_; uint8_t v_isShared_2249_; uint8_t v_isSharedCheck_2260_; 
lean_dec(v_size_2146_);
v_k_2243_ = lean_ctor_get(v___x_2156_, 0);
lean_inc(v_k_2243_);
v_v_2244_ = lean_ctor_get(v___x_2156_, 1);
lean_inc(v_v_2244_);
lean_dec_ref(v___x_2156_);
v_k_2245_ = lean_ctor_get(v_l_2149_, 1);
v_v_2246_ = lean_ctor_get(v_l_2149_, 2);
v_isSharedCheck_2260_ = !lean_is_exclusive(v_l_2149_);
if (v_isSharedCheck_2260_ == 0)
{
lean_object* v_unused_2261_; lean_object* v_unused_2262_; lean_object* v_unused_2263_; 
v_unused_2261_ = lean_ctor_get(v_l_2149_, 4);
lean_dec(v_unused_2261_);
v_unused_2262_ = lean_ctor_get(v_l_2149_, 3);
lean_dec(v_unused_2262_);
v_unused_2263_ = lean_ctor_get(v_l_2149_, 0);
lean_dec(v_unused_2263_);
v___x_2248_ = v_l_2149_;
v_isShared_2249_ = v_isSharedCheck_2260_;
goto v_resetjp_2247_;
}
else
{
lean_inc(v_v_2246_);
lean_inc(v_k_2245_);
lean_dec(v_l_2149_);
v___x_2248_ = lean_box(0);
v_isShared_2249_ = v_isSharedCheck_2260_;
goto v_resetjp_2247_;
}
v_resetjp_2247_:
{
lean_object* v___x_2250_; lean_object* v___x_2252_; 
v___x_2250_ = lean_unsigned_to_nat(3u);
if (v_isShared_2249_ == 0)
{
lean_ctor_set(v___x_2248_, 4, v_r_2150_);
lean_ctor_set(v___x_2248_, 3, v_r_2150_);
lean_ctor_set(v___x_2248_, 2, v_v_2244_);
lean_ctor_set(v___x_2248_, 1, v_k_2243_);
lean_ctor_set(v___x_2248_, 0, v___x_2151_);
v___x_2252_ = v___x_2248_;
goto v_reusejp_2251_;
}
else
{
lean_object* v_reuseFailAlloc_2259_; 
v_reuseFailAlloc_2259_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2259_, 0, v___x_2151_);
lean_ctor_set(v_reuseFailAlloc_2259_, 1, v_k_2243_);
lean_ctor_set(v_reuseFailAlloc_2259_, 2, v_v_2244_);
lean_ctor_set(v_reuseFailAlloc_2259_, 3, v_r_2150_);
lean_ctor_set(v_reuseFailAlloc_2259_, 4, v_r_2150_);
v___x_2252_ = v_reuseFailAlloc_2259_;
goto v_reusejp_2251_;
}
v_reusejp_2251_:
{
lean_object* v___x_2254_; 
if (v_isShared_2231_ == 0)
{
lean_ctor_set(v___x_2230_, 3, v_r_2150_);
lean_ctor_set(v___x_2230_, 0, v___x_2151_);
v___x_2254_ = v___x_2230_;
goto v_reusejp_2253_;
}
else
{
lean_object* v_reuseFailAlloc_2258_; 
v_reuseFailAlloc_2258_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2258_, 0, v___x_2151_);
lean_ctor_set(v_reuseFailAlloc_2258_, 1, v_k_2147_);
lean_ctor_set(v_reuseFailAlloc_2258_, 2, v_v_2148_);
lean_ctor_set(v_reuseFailAlloc_2258_, 3, v_r_2150_);
lean_ctor_set(v_reuseFailAlloc_2258_, 4, v_r_2150_);
v___x_2254_ = v_reuseFailAlloc_2258_;
goto v_reusejp_2253_;
}
v_reusejp_2253_:
{
lean_object* v___x_2256_; 
if (v_isShared_2155_ == 0)
{
lean_ctor_set(v___x_2154_, 4, v___x_2254_);
lean_ctor_set(v___x_2154_, 3, v___x_2252_);
lean_ctor_set(v___x_2154_, 2, v_v_2246_);
lean_ctor_set(v___x_2154_, 1, v_k_2245_);
lean_ctor_set(v___x_2154_, 0, v___x_2250_);
v___x_2256_ = v___x_2154_;
goto v_reusejp_2255_;
}
else
{
lean_object* v_reuseFailAlloc_2257_; 
v_reuseFailAlloc_2257_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2257_, 0, v___x_2250_);
lean_ctor_set(v_reuseFailAlloc_2257_, 1, v_k_2245_);
lean_ctor_set(v_reuseFailAlloc_2257_, 2, v_v_2246_);
lean_ctor_set(v_reuseFailAlloc_2257_, 3, v___x_2252_);
lean_ctor_set(v_reuseFailAlloc_2257_, 4, v___x_2254_);
v___x_2256_ = v_reuseFailAlloc_2257_;
goto v_reusejp_2255_;
}
v_reusejp_2255_:
{
return v___x_2256_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_2150_))
{
lean_object* v_k_2264_; lean_object* v_v_2265_; lean_object* v___x_2266_; lean_object* v___x_2268_; 
lean_dec(v_size_2146_);
v_k_2264_ = lean_ctor_get(v___x_2156_, 0);
lean_inc(v_k_2264_);
v_v_2265_ = lean_ctor_get(v___x_2156_, 1);
lean_inc(v_v_2265_);
lean_dec_ref(v___x_2156_);
v___x_2266_ = lean_unsigned_to_nat(3u);
if (v_isShared_2231_ == 0)
{
lean_ctor_set(v___x_2230_, 4, v_l_2149_);
lean_ctor_set(v___x_2230_, 2, v_v_2265_);
lean_ctor_set(v___x_2230_, 1, v_k_2264_);
lean_ctor_set(v___x_2230_, 0, v___x_2151_);
v___x_2268_ = v___x_2230_;
goto v_reusejp_2267_;
}
else
{
lean_object* v_reuseFailAlloc_2272_; 
v_reuseFailAlloc_2272_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2272_, 0, v___x_2151_);
lean_ctor_set(v_reuseFailAlloc_2272_, 1, v_k_2264_);
lean_ctor_set(v_reuseFailAlloc_2272_, 2, v_v_2265_);
lean_ctor_set(v_reuseFailAlloc_2272_, 3, v_l_2149_);
lean_ctor_set(v_reuseFailAlloc_2272_, 4, v_l_2149_);
v___x_2268_ = v_reuseFailAlloc_2272_;
goto v_reusejp_2267_;
}
v_reusejp_2267_:
{
lean_object* v___x_2270_; 
if (v_isShared_2155_ == 0)
{
lean_ctor_set(v___x_2154_, 4, v_r_2150_);
lean_ctor_set(v___x_2154_, 3, v___x_2268_);
lean_ctor_set(v___x_2154_, 2, v_v_2148_);
lean_ctor_set(v___x_2154_, 1, v_k_2147_);
lean_ctor_set(v___x_2154_, 0, v___x_2266_);
v___x_2270_ = v___x_2154_;
goto v_reusejp_2269_;
}
else
{
lean_object* v_reuseFailAlloc_2271_; 
v_reuseFailAlloc_2271_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2271_, 0, v___x_2266_);
lean_ctor_set(v_reuseFailAlloc_2271_, 1, v_k_2147_);
lean_ctor_set(v_reuseFailAlloc_2271_, 2, v_v_2148_);
lean_ctor_set(v_reuseFailAlloc_2271_, 3, v___x_2268_);
lean_ctor_set(v_reuseFailAlloc_2271_, 4, v_r_2150_);
v___x_2270_ = v_reuseFailAlloc_2271_;
goto v_reusejp_2269_;
}
v_reusejp_2269_:
{
return v___x_2270_;
}
}
}
else
{
lean_object* v_k_2273_; lean_object* v_v_2274_; lean_object* v___x_2276_; 
v_k_2273_ = lean_ctor_get(v___x_2156_, 0);
lean_inc(v_k_2273_);
v_v_2274_ = lean_ctor_get(v___x_2156_, 1);
lean_inc(v_v_2274_);
lean_dec_ref(v___x_2156_);
if (v_isShared_2231_ == 0)
{
lean_ctor_set(v___x_2230_, 3, v_r_2150_);
v___x_2276_ = v___x_2230_;
goto v_reusejp_2275_;
}
else
{
lean_object* v_reuseFailAlloc_2281_; 
v_reuseFailAlloc_2281_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2281_, 0, v_size_2146_);
lean_ctor_set(v_reuseFailAlloc_2281_, 1, v_k_2147_);
lean_ctor_set(v_reuseFailAlloc_2281_, 2, v_v_2148_);
lean_ctor_set(v_reuseFailAlloc_2281_, 3, v_r_2150_);
lean_ctor_set(v_reuseFailAlloc_2281_, 4, v_r_2150_);
v___x_2276_ = v_reuseFailAlloc_2281_;
goto v_reusejp_2275_;
}
v_reusejp_2275_:
{
lean_object* v___x_2277_; lean_object* v___x_2279_; 
v___x_2277_ = lean_unsigned_to_nat(2u);
if (v_isShared_2155_ == 0)
{
lean_ctor_set(v___x_2154_, 4, v___x_2276_);
lean_ctor_set(v___x_2154_, 3, v_r_2150_);
lean_ctor_set(v___x_2154_, 2, v_v_2274_);
lean_ctor_set(v___x_2154_, 1, v_k_2273_);
lean_ctor_set(v___x_2154_, 0, v___x_2277_);
v___x_2279_ = v___x_2154_;
goto v_reusejp_2278_;
}
else
{
lean_object* v_reuseFailAlloc_2280_; 
v_reuseFailAlloc_2280_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2280_, 0, v___x_2277_);
lean_ctor_set(v_reuseFailAlloc_2280_, 1, v_k_2273_);
lean_ctor_set(v_reuseFailAlloc_2280_, 2, v_v_2274_);
lean_ctor_set(v_reuseFailAlloc_2280_, 3, v_r_2150_);
lean_ctor_set(v_reuseFailAlloc_2280_, 4, v___x_2276_);
v___x_2279_ = v_reuseFailAlloc_2280_;
goto v_reusejp_2278_;
}
v_reusejp_2278_:
{
return v___x_2279_;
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
lean_object* v___x_2295_; uint8_t v_isShared_2296_; uint8_t v_isSharedCheck_2437_; 
lean_inc(v_r_2150_);
lean_inc(v_v_2148_);
lean_inc(v_k_2147_);
v_isSharedCheck_2437_ = !lean_is_exclusive(v_r_1980_);
if (v_isSharedCheck_2437_ == 0)
{
lean_object* v_unused_2438_; lean_object* v_unused_2439_; lean_object* v_unused_2440_; lean_object* v_unused_2441_; lean_object* v_unused_2442_; 
v_unused_2438_ = lean_ctor_get(v_r_1980_, 4);
lean_dec(v_unused_2438_);
v_unused_2439_ = lean_ctor_get(v_r_1980_, 3);
lean_dec(v_unused_2439_);
v_unused_2440_ = lean_ctor_get(v_r_1980_, 2);
lean_dec(v_unused_2440_);
v_unused_2441_ = lean_ctor_get(v_r_1980_, 1);
lean_dec(v_unused_2441_);
v_unused_2442_ = lean_ctor_get(v_r_1980_, 0);
lean_dec(v_unused_2442_);
v___x_2295_ = v_r_1980_;
v_isShared_2296_ = v_isSharedCheck_2437_;
goto v_resetjp_2294_;
}
else
{
lean_dec(v_r_1980_);
v___x_2295_ = lean_box(0);
v_isShared_2296_ = v_isSharedCheck_2437_;
goto v_resetjp_2294_;
}
v_resetjp_2294_:
{
lean_object* v___x_2297_; lean_object* v_tree_2298_; 
v___x_2297_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_2147_, v_v_2148_, v_l_2149_, v_r_2150_);
v_tree_2298_ = lean_ctor_get(v___x_2297_, 2);
if (!lean_is_scalar(v_tree_2298_))
{
lean_object* v_k_2299_; lean_object* v_v_2300_; lean_object* v_size_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; uint8_t v___x_2304_; 
lean_inc_ref(v_tree_2298_);
v_k_2299_ = lean_ctor_get(v___x_2297_, 0);
lean_inc(v_k_2299_);
v_v_2300_ = lean_ctor_get(v___x_2297_, 1);
lean_inc(v_v_2300_);
lean_dec_ref(v___x_2297_);
v_size_2301_ = lean_ctor_get(v_tree_2298_, 0);
v___x_2302_ = lean_unsigned_to_nat(3u);
v___x_2303_ = lean_nat_mul(v___x_2302_, v_size_2301_);
v___x_2304_ = lean_nat_dec_lt(v___x_2303_, v_size_2141_);
lean_dec(v___x_2303_);
if (v___x_2304_ == 0)
{
lean_object* v___x_2305_; lean_object* v___x_2306_; lean_object* v___x_2308_; 
lean_dec(v_r_2145_);
v___x_2305_ = lean_nat_add(v___x_2151_, v_size_2141_);
v___x_2306_ = lean_nat_add(v___x_2305_, v_size_2301_);
lean_dec(v___x_2305_);
if (v_isShared_2296_ == 0)
{
lean_ctor_set(v___x_2295_, 4, v_tree_2298_);
lean_ctor_set(v___x_2295_, 3, v_l_1979_);
lean_ctor_set(v___x_2295_, 2, v_v_2300_);
lean_ctor_set(v___x_2295_, 1, v_k_2299_);
lean_ctor_set(v___x_2295_, 0, v___x_2306_);
v___x_2308_ = v___x_2295_;
goto v_reusejp_2307_;
}
else
{
lean_object* v_reuseFailAlloc_2309_; 
v_reuseFailAlloc_2309_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2309_, 0, v___x_2306_);
lean_ctor_set(v_reuseFailAlloc_2309_, 1, v_k_2299_);
lean_ctor_set(v_reuseFailAlloc_2309_, 2, v_v_2300_);
lean_ctor_set(v_reuseFailAlloc_2309_, 3, v_l_1979_);
lean_ctor_set(v_reuseFailAlloc_2309_, 4, v_tree_2298_);
v___x_2308_ = v_reuseFailAlloc_2309_;
goto v_reusejp_2307_;
}
v_reusejp_2307_:
{
return v___x_2308_;
}
}
else
{
lean_object* v___x_2311_; uint8_t v_isShared_2312_; uint8_t v_isSharedCheck_2366_; 
lean_inc(v_l_2144_);
lean_inc(v_v_2143_);
lean_inc(v_k_2142_);
lean_inc(v_size_2141_);
v_isSharedCheck_2366_ = !lean_is_exclusive(v_l_1979_);
if (v_isSharedCheck_2366_ == 0)
{
lean_object* v_unused_2367_; lean_object* v_unused_2368_; lean_object* v_unused_2369_; lean_object* v_unused_2370_; lean_object* v_unused_2371_; 
v_unused_2367_ = lean_ctor_get(v_l_1979_, 4);
lean_dec(v_unused_2367_);
v_unused_2368_ = lean_ctor_get(v_l_1979_, 3);
lean_dec(v_unused_2368_);
v_unused_2369_ = lean_ctor_get(v_l_1979_, 2);
lean_dec(v_unused_2369_);
v_unused_2370_ = lean_ctor_get(v_l_1979_, 1);
lean_dec(v_unused_2370_);
v_unused_2371_ = lean_ctor_get(v_l_1979_, 0);
lean_dec(v_unused_2371_);
v___x_2311_ = v_l_1979_;
v_isShared_2312_ = v_isSharedCheck_2366_;
goto v_resetjp_2310_;
}
else
{
lean_dec(v_l_1979_);
v___x_2311_ = lean_box(0);
v_isShared_2312_ = v_isSharedCheck_2366_;
goto v_resetjp_2310_;
}
v_resetjp_2310_:
{
lean_object* v_size_2313_; lean_object* v_size_2314_; lean_object* v_k_2315_; lean_object* v_v_2316_; lean_object* v_l_2317_; lean_object* v_r_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; uint8_t v___x_2321_; 
v_size_2313_ = lean_ctor_get(v_l_2144_, 0);
v_size_2314_ = lean_ctor_get(v_r_2145_, 0);
v_k_2315_ = lean_ctor_get(v_r_2145_, 1);
v_v_2316_ = lean_ctor_get(v_r_2145_, 2);
v_l_2317_ = lean_ctor_get(v_r_2145_, 3);
v_r_2318_ = lean_ctor_get(v_r_2145_, 4);
v___x_2319_ = lean_unsigned_to_nat(2u);
v___x_2320_ = lean_nat_mul(v___x_2319_, v_size_2313_);
v___x_2321_ = lean_nat_dec_lt(v_size_2314_, v___x_2320_);
lean_dec(v___x_2320_);
if (v___x_2321_ == 0)
{
lean_object* v___x_2323_; uint8_t v_isShared_2324_; uint8_t v_isSharedCheck_2350_; 
lean_inc(v_r_2318_);
lean_inc(v_l_2317_);
lean_inc(v_v_2316_);
lean_inc(v_k_2315_);
v_isSharedCheck_2350_ = !lean_is_exclusive(v_r_2145_);
if (v_isSharedCheck_2350_ == 0)
{
lean_object* v_unused_2351_; lean_object* v_unused_2352_; lean_object* v_unused_2353_; lean_object* v_unused_2354_; lean_object* v_unused_2355_; 
v_unused_2351_ = lean_ctor_get(v_r_2145_, 4);
lean_dec(v_unused_2351_);
v_unused_2352_ = lean_ctor_get(v_r_2145_, 3);
lean_dec(v_unused_2352_);
v_unused_2353_ = lean_ctor_get(v_r_2145_, 2);
lean_dec(v_unused_2353_);
v_unused_2354_ = lean_ctor_get(v_r_2145_, 1);
lean_dec(v_unused_2354_);
v_unused_2355_ = lean_ctor_get(v_r_2145_, 0);
lean_dec(v_unused_2355_);
v___x_2323_ = v_r_2145_;
v_isShared_2324_ = v_isSharedCheck_2350_;
goto v_resetjp_2322_;
}
else
{
lean_dec(v_r_2145_);
v___x_2323_ = lean_box(0);
v_isShared_2324_ = v_isSharedCheck_2350_;
goto v_resetjp_2322_;
}
v_resetjp_2322_:
{
lean_object* v___x_2325_; lean_object* v___x_2326_; lean_object* v___y_2328_; lean_object* v___y_2329_; lean_object* v___y_2330_; lean_object* v___x_2338_; lean_object* v___y_2340_; 
v___x_2325_ = lean_nat_add(v___x_2151_, v_size_2141_);
lean_dec(v_size_2141_);
v___x_2326_ = lean_nat_add(v___x_2325_, v_size_2301_);
lean_dec(v___x_2325_);
v___x_2338_ = lean_nat_add(v___x_2151_, v_size_2313_);
if (!lean_is_scalar(v_l_2317_))
{
lean_object* v_size_2348_; 
v_size_2348_ = lean_ctor_get(v_l_2317_, 0);
lean_inc(v_size_2348_);
v___y_2340_ = v_size_2348_;
goto v___jp_2339_;
}
else
{
lean_object* v___x_2349_; 
v___x_2349_ = lean_unsigned_to_nat(0u);
v___y_2340_ = v___x_2349_;
goto v___jp_2339_;
}
v___jp_2327_:
{
lean_object* v___x_2331_; lean_object* v___x_2333_; 
v___x_2331_ = lean_nat_add(v___y_2328_, v___y_2330_);
lean_dec(v___y_2330_);
lean_dec(v___y_2328_);
if (v_isShared_2324_ == 0)
{
lean_ctor_set(v___x_2323_, 4, v_tree_2298_);
lean_ctor_set(v___x_2323_, 3, v_r_2318_);
lean_ctor_set(v___x_2323_, 2, v_v_2300_);
lean_ctor_set(v___x_2323_, 1, v_k_2299_);
lean_ctor_set(v___x_2323_, 0, v___x_2331_);
v___x_2333_ = v___x_2323_;
goto v_reusejp_2332_;
}
else
{
lean_object* v_reuseFailAlloc_2337_; 
v_reuseFailAlloc_2337_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2337_, 0, v___x_2331_);
lean_ctor_set(v_reuseFailAlloc_2337_, 1, v_k_2299_);
lean_ctor_set(v_reuseFailAlloc_2337_, 2, v_v_2300_);
lean_ctor_set(v_reuseFailAlloc_2337_, 3, v_r_2318_);
lean_ctor_set(v_reuseFailAlloc_2337_, 4, v_tree_2298_);
v___x_2333_ = v_reuseFailAlloc_2337_;
goto v_reusejp_2332_;
}
v_reusejp_2332_:
{
lean_object* v___x_2335_; 
if (v_isShared_2296_ == 0)
{
lean_ctor_set(v___x_2295_, 4, v___x_2333_);
lean_ctor_set(v___x_2295_, 3, v___y_2329_);
lean_ctor_set(v___x_2295_, 2, v_v_2316_);
lean_ctor_set(v___x_2295_, 1, v_k_2315_);
lean_ctor_set(v___x_2295_, 0, v___x_2326_);
v___x_2335_ = v___x_2295_;
goto v_reusejp_2334_;
}
else
{
lean_object* v_reuseFailAlloc_2336_; 
v_reuseFailAlloc_2336_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2336_, 0, v___x_2326_);
lean_ctor_set(v_reuseFailAlloc_2336_, 1, v_k_2315_);
lean_ctor_set(v_reuseFailAlloc_2336_, 2, v_v_2316_);
lean_ctor_set(v_reuseFailAlloc_2336_, 3, v___y_2329_);
lean_ctor_set(v_reuseFailAlloc_2336_, 4, v___x_2333_);
v___x_2335_ = v_reuseFailAlloc_2336_;
goto v_reusejp_2334_;
}
v_reusejp_2334_:
{
return v___x_2335_;
}
}
}
v___jp_2339_:
{
lean_object* v___x_2341_; lean_object* v___x_2343_; 
v___x_2341_ = lean_nat_add(v___x_2338_, v___y_2340_);
lean_dec(v___y_2340_);
lean_dec(v___x_2338_);
if (v_isShared_2312_ == 0)
{
lean_ctor_set(v___x_2311_, 4, v_l_2317_);
lean_ctor_set(v___x_2311_, 0, v___x_2341_);
v___x_2343_ = v___x_2311_;
goto v_reusejp_2342_;
}
else
{
lean_object* v_reuseFailAlloc_2347_; 
v_reuseFailAlloc_2347_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2347_, 0, v___x_2341_);
lean_ctor_set(v_reuseFailAlloc_2347_, 1, v_k_2142_);
lean_ctor_set(v_reuseFailAlloc_2347_, 2, v_v_2143_);
lean_ctor_set(v_reuseFailAlloc_2347_, 3, v_l_2144_);
lean_ctor_set(v_reuseFailAlloc_2347_, 4, v_l_2317_);
v___x_2343_ = v_reuseFailAlloc_2347_;
goto v_reusejp_2342_;
}
v_reusejp_2342_:
{
lean_object* v___x_2344_; 
v___x_2344_ = lean_nat_add(v___x_2151_, v_size_2301_);
if (!lean_is_scalar(v_r_2318_))
{
lean_object* v_size_2345_; 
v_size_2345_ = lean_ctor_get(v_r_2318_, 0);
lean_inc(v_size_2345_);
v___y_2328_ = v___x_2344_;
v___y_2329_ = v___x_2343_;
v___y_2330_ = v_size_2345_;
goto v___jp_2327_;
}
else
{
lean_object* v___x_2346_; 
v___x_2346_ = lean_unsigned_to_nat(0u);
v___y_2328_ = v___x_2344_;
v___y_2329_ = v___x_2343_;
v___y_2330_ = v___x_2346_;
goto v___jp_2327_;
}
}
}
}
}
else
{
lean_object* v___x_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2361_; 
v___x_2356_ = lean_nat_add(v___x_2151_, v_size_2141_);
lean_dec(v_size_2141_);
v___x_2357_ = lean_nat_add(v___x_2356_, v_size_2301_);
lean_dec(v___x_2356_);
v___x_2358_ = lean_nat_add(v___x_2151_, v_size_2301_);
v___x_2359_ = lean_nat_add(v___x_2358_, v_size_2314_);
lean_dec(v___x_2358_);
if (v_isShared_2296_ == 0)
{
lean_ctor_set(v___x_2295_, 4, v_tree_2298_);
lean_ctor_set(v___x_2295_, 3, v_r_2145_);
lean_ctor_set(v___x_2295_, 2, v_v_2300_);
lean_ctor_set(v___x_2295_, 1, v_k_2299_);
lean_ctor_set(v___x_2295_, 0, v___x_2359_);
v___x_2361_ = v___x_2295_;
goto v_reusejp_2360_;
}
else
{
lean_object* v_reuseFailAlloc_2365_; 
v_reuseFailAlloc_2365_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2365_, 0, v___x_2359_);
lean_ctor_set(v_reuseFailAlloc_2365_, 1, v_k_2299_);
lean_ctor_set(v_reuseFailAlloc_2365_, 2, v_v_2300_);
lean_ctor_set(v_reuseFailAlloc_2365_, 3, v_r_2145_);
lean_ctor_set(v_reuseFailAlloc_2365_, 4, v_tree_2298_);
v___x_2361_ = v_reuseFailAlloc_2365_;
goto v_reusejp_2360_;
}
v_reusejp_2360_:
{
lean_object* v___x_2363_; 
if (v_isShared_2312_ == 0)
{
lean_ctor_set(v___x_2311_, 4, v___x_2361_);
lean_ctor_set(v___x_2311_, 0, v___x_2357_);
v___x_2363_ = v___x_2311_;
goto v_reusejp_2362_;
}
else
{
lean_object* v_reuseFailAlloc_2364_; 
v_reuseFailAlloc_2364_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2364_, 0, v___x_2357_);
lean_ctor_set(v_reuseFailAlloc_2364_, 1, v_k_2142_);
lean_ctor_set(v_reuseFailAlloc_2364_, 2, v_v_2143_);
lean_ctor_set(v_reuseFailAlloc_2364_, 3, v_l_2144_);
lean_ctor_set(v_reuseFailAlloc_2364_, 4, v___x_2361_);
v___x_2363_ = v_reuseFailAlloc_2364_;
goto v_reusejp_2362_;
}
v_reusejp_2362_:
{
return v___x_2363_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_l_2144_))
{
lean_object* v___x_2373_; uint8_t v_isShared_2374_; uint8_t v_isSharedCheck_2395_; 
lean_inc_ref(v_l_2144_);
lean_inc(v_v_2143_);
lean_inc(v_k_2142_);
lean_inc(v_size_2141_);
v_isSharedCheck_2395_ = !lean_is_exclusive(v_l_1979_);
if (v_isSharedCheck_2395_ == 0)
{
lean_object* v_unused_2396_; lean_object* v_unused_2397_; lean_object* v_unused_2398_; lean_object* v_unused_2399_; lean_object* v_unused_2400_; 
v_unused_2396_ = lean_ctor_get(v_l_1979_, 4);
lean_dec(v_unused_2396_);
v_unused_2397_ = lean_ctor_get(v_l_1979_, 3);
lean_dec(v_unused_2397_);
v_unused_2398_ = lean_ctor_get(v_l_1979_, 2);
lean_dec(v_unused_2398_);
v_unused_2399_ = lean_ctor_get(v_l_1979_, 1);
lean_dec(v_unused_2399_);
v_unused_2400_ = lean_ctor_get(v_l_1979_, 0);
lean_dec(v_unused_2400_);
v___x_2373_ = v_l_1979_;
v_isShared_2374_ = v_isSharedCheck_2395_;
goto v_resetjp_2372_;
}
else
{
lean_dec(v_l_1979_);
v___x_2373_ = lean_box(0);
v_isShared_2374_ = v_isSharedCheck_2395_;
goto v_resetjp_2372_;
}
v_resetjp_2372_:
{
if (!lean_is_scalar(v_r_2145_))
{
lean_object* v_k_2375_; lean_object* v_v_2376_; lean_object* v_size_2377_; lean_object* v___x_2378_; lean_object* v___x_2379_; lean_object* v___x_2381_; 
lean_inc(v_tree_2298_);
v_k_2375_ = lean_ctor_get(v___x_2297_, 0);
lean_inc(v_k_2375_);
v_v_2376_ = lean_ctor_get(v___x_2297_, 1);
lean_inc(v_v_2376_);
lean_dec_ref(v___x_2297_);
v_size_2377_ = lean_ctor_get(v_r_2145_, 0);
v___x_2378_ = lean_nat_add(v___x_2151_, v_size_2141_);
lean_dec(v_size_2141_);
v___x_2379_ = lean_nat_add(v___x_2151_, v_size_2377_);
if (v_isShared_2296_ == 0)
{
lean_ctor_set(v___x_2295_, 4, v_tree_2298_);
lean_ctor_set(v___x_2295_, 3, v_r_2145_);
lean_ctor_set(v___x_2295_, 2, v_v_2376_);
lean_ctor_set(v___x_2295_, 1, v_k_2375_);
lean_ctor_set(v___x_2295_, 0, v___x_2379_);
v___x_2381_ = v___x_2295_;
goto v_reusejp_2380_;
}
else
{
lean_object* v_reuseFailAlloc_2385_; 
v_reuseFailAlloc_2385_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2385_, 0, v___x_2379_);
lean_ctor_set(v_reuseFailAlloc_2385_, 1, v_k_2375_);
lean_ctor_set(v_reuseFailAlloc_2385_, 2, v_v_2376_);
lean_ctor_set(v_reuseFailAlloc_2385_, 3, v_r_2145_);
lean_ctor_set(v_reuseFailAlloc_2385_, 4, v_tree_2298_);
v___x_2381_ = v_reuseFailAlloc_2385_;
goto v_reusejp_2380_;
}
v_reusejp_2380_:
{
lean_object* v___x_2383_; 
if (v_isShared_2374_ == 0)
{
lean_ctor_set(v___x_2373_, 4, v___x_2381_);
lean_ctor_set(v___x_2373_, 0, v___x_2378_);
v___x_2383_ = v___x_2373_;
goto v_reusejp_2382_;
}
else
{
lean_object* v_reuseFailAlloc_2384_; 
v_reuseFailAlloc_2384_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2384_, 0, v___x_2378_);
lean_ctor_set(v_reuseFailAlloc_2384_, 1, v_k_2142_);
lean_ctor_set(v_reuseFailAlloc_2384_, 2, v_v_2143_);
lean_ctor_set(v_reuseFailAlloc_2384_, 3, v_l_2144_);
lean_ctor_set(v_reuseFailAlloc_2384_, 4, v___x_2381_);
v___x_2383_ = v_reuseFailAlloc_2384_;
goto v_reusejp_2382_;
}
v_reusejp_2382_:
{
return v___x_2383_;
}
}
}
else
{
lean_object* v_k_2386_; lean_object* v_v_2387_; lean_object* v___x_2388_; lean_object* v___x_2390_; 
lean_dec(v_size_2141_);
v_k_2386_ = lean_ctor_get(v___x_2297_, 0);
lean_inc(v_k_2386_);
v_v_2387_ = lean_ctor_get(v___x_2297_, 1);
lean_inc(v_v_2387_);
lean_dec_ref(v___x_2297_);
v___x_2388_ = lean_unsigned_to_nat(3u);
if (v_isShared_2296_ == 0)
{
lean_ctor_set(v___x_2295_, 4, v_r_2145_);
lean_ctor_set(v___x_2295_, 3, v_r_2145_);
lean_ctor_set(v___x_2295_, 2, v_v_2387_);
lean_ctor_set(v___x_2295_, 1, v_k_2386_);
lean_ctor_set(v___x_2295_, 0, v___x_2151_);
v___x_2390_ = v___x_2295_;
goto v_reusejp_2389_;
}
else
{
lean_object* v_reuseFailAlloc_2394_; 
v_reuseFailAlloc_2394_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2394_, 0, v___x_2151_);
lean_ctor_set(v_reuseFailAlloc_2394_, 1, v_k_2386_);
lean_ctor_set(v_reuseFailAlloc_2394_, 2, v_v_2387_);
lean_ctor_set(v_reuseFailAlloc_2394_, 3, v_r_2145_);
lean_ctor_set(v_reuseFailAlloc_2394_, 4, v_r_2145_);
v___x_2390_ = v_reuseFailAlloc_2394_;
goto v_reusejp_2389_;
}
v_reusejp_2389_:
{
lean_object* v___x_2392_; 
if (v_isShared_2374_ == 0)
{
lean_ctor_set(v___x_2373_, 4, v___x_2390_);
lean_ctor_set(v___x_2373_, 0, v___x_2388_);
v___x_2392_ = v___x_2373_;
goto v_reusejp_2391_;
}
else
{
lean_object* v_reuseFailAlloc_2393_; 
v_reuseFailAlloc_2393_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2393_, 0, v___x_2388_);
lean_ctor_set(v_reuseFailAlloc_2393_, 1, v_k_2142_);
lean_ctor_set(v_reuseFailAlloc_2393_, 2, v_v_2143_);
lean_ctor_set(v_reuseFailAlloc_2393_, 3, v_l_2144_);
lean_ctor_set(v_reuseFailAlloc_2393_, 4, v___x_2390_);
v___x_2392_ = v_reuseFailAlloc_2393_;
goto v_reusejp_2391_;
}
v_reusejp_2391_:
{
return v___x_2392_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_2145_))
{
lean_object* v___x_2402_; uint8_t v_isShared_2403_; uint8_t v_isSharedCheck_2425_; 
lean_inc(v_l_2144_);
lean_inc(v_v_2143_);
lean_inc(v_k_2142_);
v_isSharedCheck_2425_ = !lean_is_exclusive(v_l_1979_);
if (v_isSharedCheck_2425_ == 0)
{
lean_object* v_unused_2426_; lean_object* v_unused_2427_; lean_object* v_unused_2428_; lean_object* v_unused_2429_; lean_object* v_unused_2430_; 
v_unused_2426_ = lean_ctor_get(v_l_1979_, 4);
lean_dec(v_unused_2426_);
v_unused_2427_ = lean_ctor_get(v_l_1979_, 3);
lean_dec(v_unused_2427_);
v_unused_2428_ = lean_ctor_get(v_l_1979_, 2);
lean_dec(v_unused_2428_);
v_unused_2429_ = lean_ctor_get(v_l_1979_, 1);
lean_dec(v_unused_2429_);
v_unused_2430_ = lean_ctor_get(v_l_1979_, 0);
lean_dec(v_unused_2430_);
v___x_2402_ = v_l_1979_;
v_isShared_2403_ = v_isSharedCheck_2425_;
goto v_resetjp_2401_;
}
else
{
lean_dec(v_l_1979_);
v___x_2402_ = lean_box(0);
v_isShared_2403_ = v_isSharedCheck_2425_;
goto v_resetjp_2401_;
}
v_resetjp_2401_:
{
lean_object* v_k_2404_; lean_object* v_v_2405_; lean_object* v_k_2406_; lean_object* v_v_2407_; lean_object* v___x_2409_; uint8_t v_isShared_2410_; uint8_t v_isSharedCheck_2421_; 
v_k_2404_ = lean_ctor_get(v___x_2297_, 0);
lean_inc(v_k_2404_);
v_v_2405_ = lean_ctor_get(v___x_2297_, 1);
lean_inc(v_v_2405_);
lean_dec_ref(v___x_2297_);
v_k_2406_ = lean_ctor_get(v_r_2145_, 1);
v_v_2407_ = lean_ctor_get(v_r_2145_, 2);
v_isSharedCheck_2421_ = !lean_is_exclusive(v_r_2145_);
if (v_isSharedCheck_2421_ == 0)
{
lean_object* v_unused_2422_; lean_object* v_unused_2423_; lean_object* v_unused_2424_; 
v_unused_2422_ = lean_ctor_get(v_r_2145_, 4);
lean_dec(v_unused_2422_);
v_unused_2423_ = lean_ctor_get(v_r_2145_, 3);
lean_dec(v_unused_2423_);
v_unused_2424_ = lean_ctor_get(v_r_2145_, 0);
lean_dec(v_unused_2424_);
v___x_2409_ = v_r_2145_;
v_isShared_2410_ = v_isSharedCheck_2421_;
goto v_resetjp_2408_;
}
else
{
lean_inc(v_v_2407_);
lean_inc(v_k_2406_);
lean_dec(v_r_2145_);
v___x_2409_ = lean_box(0);
v_isShared_2410_ = v_isSharedCheck_2421_;
goto v_resetjp_2408_;
}
v_resetjp_2408_:
{
lean_object* v___x_2411_; lean_object* v___x_2413_; 
v___x_2411_ = lean_unsigned_to_nat(3u);
if (v_isShared_2410_ == 0)
{
lean_ctor_set(v___x_2409_, 4, v_l_2144_);
lean_ctor_set(v___x_2409_, 3, v_l_2144_);
lean_ctor_set(v___x_2409_, 2, v_v_2143_);
lean_ctor_set(v___x_2409_, 1, v_k_2142_);
lean_ctor_set(v___x_2409_, 0, v___x_2151_);
v___x_2413_ = v___x_2409_;
goto v_reusejp_2412_;
}
else
{
lean_object* v_reuseFailAlloc_2420_; 
v_reuseFailAlloc_2420_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2420_, 0, v___x_2151_);
lean_ctor_set(v_reuseFailAlloc_2420_, 1, v_k_2142_);
lean_ctor_set(v_reuseFailAlloc_2420_, 2, v_v_2143_);
lean_ctor_set(v_reuseFailAlloc_2420_, 3, v_l_2144_);
lean_ctor_set(v_reuseFailAlloc_2420_, 4, v_l_2144_);
v___x_2413_ = v_reuseFailAlloc_2420_;
goto v_reusejp_2412_;
}
v_reusejp_2412_:
{
lean_object* v___x_2415_; 
if (v_isShared_2296_ == 0)
{
lean_ctor_set(v___x_2295_, 4, v_l_2144_);
lean_ctor_set(v___x_2295_, 3, v_l_2144_);
lean_ctor_set(v___x_2295_, 2, v_v_2405_);
lean_ctor_set(v___x_2295_, 1, v_k_2404_);
lean_ctor_set(v___x_2295_, 0, v___x_2151_);
v___x_2415_ = v___x_2295_;
goto v_reusejp_2414_;
}
else
{
lean_object* v_reuseFailAlloc_2419_; 
v_reuseFailAlloc_2419_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2419_, 0, v___x_2151_);
lean_ctor_set(v_reuseFailAlloc_2419_, 1, v_k_2404_);
lean_ctor_set(v_reuseFailAlloc_2419_, 2, v_v_2405_);
lean_ctor_set(v_reuseFailAlloc_2419_, 3, v_l_2144_);
lean_ctor_set(v_reuseFailAlloc_2419_, 4, v_l_2144_);
v___x_2415_ = v_reuseFailAlloc_2419_;
goto v_reusejp_2414_;
}
v_reusejp_2414_:
{
lean_object* v___x_2417_; 
if (v_isShared_2403_ == 0)
{
lean_ctor_set(v___x_2402_, 4, v___x_2415_);
lean_ctor_set(v___x_2402_, 3, v___x_2413_);
lean_ctor_set(v___x_2402_, 2, v_v_2407_);
lean_ctor_set(v___x_2402_, 1, v_k_2406_);
lean_ctor_set(v___x_2402_, 0, v___x_2411_);
v___x_2417_ = v___x_2402_;
goto v_reusejp_2416_;
}
else
{
lean_object* v_reuseFailAlloc_2418_; 
v_reuseFailAlloc_2418_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2418_, 0, v___x_2411_);
lean_ctor_set(v_reuseFailAlloc_2418_, 1, v_k_2406_);
lean_ctor_set(v_reuseFailAlloc_2418_, 2, v_v_2407_);
lean_ctor_set(v_reuseFailAlloc_2418_, 3, v___x_2413_);
lean_ctor_set(v_reuseFailAlloc_2418_, 4, v___x_2415_);
v___x_2417_ = v_reuseFailAlloc_2418_;
goto v_reusejp_2416_;
}
v_reusejp_2416_:
{
return v___x_2417_;
}
}
}
}
}
}
else
{
lean_object* v_k_2431_; lean_object* v_v_2432_; lean_object* v___x_2433_; lean_object* v___x_2435_; 
v_k_2431_ = lean_ctor_get(v___x_2297_, 0);
lean_inc(v_k_2431_);
v_v_2432_ = lean_ctor_get(v___x_2297_, 1);
lean_inc(v_v_2432_);
lean_dec_ref(v___x_2297_);
v___x_2433_ = lean_unsigned_to_nat(2u);
if (v_isShared_2296_ == 0)
{
lean_ctor_set(v___x_2295_, 4, v_r_2145_);
lean_ctor_set(v___x_2295_, 3, v_l_1979_);
lean_ctor_set(v___x_2295_, 2, v_v_2432_);
lean_ctor_set(v___x_2295_, 1, v_k_2431_);
lean_ctor_set(v___x_2295_, 0, v___x_2433_);
v___x_2435_ = v___x_2295_;
goto v_reusejp_2434_;
}
else
{
lean_object* v_reuseFailAlloc_2436_; 
v_reuseFailAlloc_2436_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2436_, 0, v___x_2433_);
lean_ctor_set(v_reuseFailAlloc_2436_, 1, v_k_2431_);
lean_ctor_set(v_reuseFailAlloc_2436_, 2, v_v_2432_);
lean_ctor_set(v_reuseFailAlloc_2436_, 3, v_l_1979_);
lean_ctor_set(v_reuseFailAlloc_2436_, 4, v_r_2145_);
v___x_2435_ = v_reuseFailAlloc_2436_;
goto v_reusejp_2434_;
}
v_reusejp_2434_:
{
return v___x_2435_;
}
}
}
}
}
}
}
else
{
return v_l_1979_;
}
}
else
{
return v_r_1980_;
}
}
}
else
{
lean_object* v_impl_2443_; lean_object* v___x_2444_; 
v_impl_2443_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___redArg(v_k_1975_, v_l_1979_);
v___x_2444_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_2443_))
{
if (!lean_is_scalar(v_r_1980_))
{
lean_object* v_size_2445_; lean_object* v_size_2446_; lean_object* v_k_2447_; lean_object* v_v_2448_; lean_object* v_l_2449_; lean_object* v_r_2450_; lean_object* v___x_2451_; lean_object* v___x_2452_; uint8_t v___x_2453_; 
v_size_2445_ = lean_ctor_get(v_impl_2443_, 0);
v_size_2446_ = lean_ctor_get(v_r_1980_, 0);
v_k_2447_ = lean_ctor_get(v_r_1980_, 1);
v_v_2448_ = lean_ctor_get(v_r_1980_, 2);
v_l_2449_ = lean_ctor_get(v_r_1980_, 3);
lean_inc(v_l_2449_);
v_r_2450_ = lean_ctor_get(v_r_1980_, 4);
v___x_2451_ = lean_unsigned_to_nat(3u);
v___x_2452_ = lean_nat_mul(v___x_2451_, v_size_2445_);
v___x_2453_ = lean_nat_dec_lt(v___x_2452_, v_size_2446_);
lean_dec(v___x_2452_);
if (v___x_2453_ == 0)
{
lean_object* v___x_2454_; lean_object* v___x_2455_; lean_object* v___x_2457_; 
lean_dec(v_l_2449_);
v___x_2454_ = lean_nat_add(v___x_2444_, v_size_2445_);
v___x_2455_ = lean_nat_add(v___x_2454_, v_size_2446_);
lean_dec(v___x_2454_);
if (v_isShared_1983_ == 0)
{
lean_ctor_set(v___x_1982_, 3, v_impl_2443_);
lean_ctor_set(v___x_1982_, 0, v___x_2455_);
v___x_2457_ = v___x_1982_;
goto v_reusejp_2456_;
}
else
{
lean_object* v_reuseFailAlloc_2458_; 
v_reuseFailAlloc_2458_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2458_, 0, v___x_2455_);
lean_ctor_set(v_reuseFailAlloc_2458_, 1, v_k_1977_);
lean_ctor_set(v_reuseFailAlloc_2458_, 2, v_v_1978_);
lean_ctor_set(v_reuseFailAlloc_2458_, 3, v_impl_2443_);
lean_ctor_set(v_reuseFailAlloc_2458_, 4, v_r_1980_);
v___x_2457_ = v_reuseFailAlloc_2458_;
goto v_reusejp_2456_;
}
v_reusejp_2456_:
{
return v___x_2457_;
}
}
else
{
lean_object* v___x_2460_; uint8_t v_isShared_2461_; uint8_t v_isSharedCheck_2513_; 
lean_inc(v_r_2450_);
lean_inc(v_v_2448_);
lean_inc(v_k_2447_);
lean_inc(v_size_2446_);
v_isSharedCheck_2513_ = !lean_is_exclusive(v_r_1980_);
if (v_isSharedCheck_2513_ == 0)
{
lean_object* v_unused_2514_; lean_object* v_unused_2515_; lean_object* v_unused_2516_; lean_object* v_unused_2517_; lean_object* v_unused_2518_; 
v_unused_2514_ = lean_ctor_get(v_r_1980_, 4);
lean_dec(v_unused_2514_);
v_unused_2515_ = lean_ctor_get(v_r_1980_, 3);
lean_dec(v_unused_2515_);
v_unused_2516_ = lean_ctor_get(v_r_1980_, 2);
lean_dec(v_unused_2516_);
v_unused_2517_ = lean_ctor_get(v_r_1980_, 1);
lean_dec(v_unused_2517_);
v_unused_2518_ = lean_ctor_get(v_r_1980_, 0);
lean_dec(v_unused_2518_);
v___x_2460_ = v_r_1980_;
v_isShared_2461_ = v_isSharedCheck_2513_;
goto v_resetjp_2459_;
}
else
{
lean_dec(v_r_1980_);
v___x_2460_ = lean_box(0);
v_isShared_2461_ = v_isSharedCheck_2513_;
goto v_resetjp_2459_;
}
v_resetjp_2459_:
{
lean_object* v_size_2462_; lean_object* v_k_2463_; lean_object* v_v_2464_; lean_object* v_l_2465_; lean_object* v_r_2466_; lean_object* v_size_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; uint8_t v___x_2470_; 
v_size_2462_ = lean_ctor_get(v_l_2449_, 0);
v_k_2463_ = lean_ctor_get(v_l_2449_, 1);
v_v_2464_ = lean_ctor_get(v_l_2449_, 2);
v_l_2465_ = lean_ctor_get(v_l_2449_, 3);
v_r_2466_ = lean_ctor_get(v_l_2449_, 4);
v_size_2467_ = lean_ctor_get(v_r_2450_, 0);
v___x_2468_ = lean_unsigned_to_nat(2u);
v___x_2469_ = lean_nat_mul(v___x_2468_, v_size_2467_);
v___x_2470_ = lean_nat_dec_lt(v_size_2462_, v___x_2469_);
lean_dec(v___x_2469_);
if (v___x_2470_ == 0)
{
lean_object* v___x_2472_; uint8_t v_isShared_2473_; uint8_t v_isSharedCheck_2498_; 
lean_inc(v_r_2466_);
lean_inc(v_l_2465_);
lean_inc(v_v_2464_);
lean_inc(v_k_2463_);
v_isSharedCheck_2498_ = !lean_is_exclusive(v_l_2449_);
if (v_isSharedCheck_2498_ == 0)
{
lean_object* v_unused_2499_; lean_object* v_unused_2500_; lean_object* v_unused_2501_; lean_object* v_unused_2502_; lean_object* v_unused_2503_; 
v_unused_2499_ = lean_ctor_get(v_l_2449_, 4);
lean_dec(v_unused_2499_);
v_unused_2500_ = lean_ctor_get(v_l_2449_, 3);
lean_dec(v_unused_2500_);
v_unused_2501_ = lean_ctor_get(v_l_2449_, 2);
lean_dec(v_unused_2501_);
v_unused_2502_ = lean_ctor_get(v_l_2449_, 1);
lean_dec(v_unused_2502_);
v_unused_2503_ = lean_ctor_get(v_l_2449_, 0);
lean_dec(v_unused_2503_);
v___x_2472_ = v_l_2449_;
v_isShared_2473_ = v_isSharedCheck_2498_;
goto v_resetjp_2471_;
}
else
{
lean_dec(v_l_2449_);
v___x_2472_ = lean_box(0);
v_isShared_2473_ = v_isSharedCheck_2498_;
goto v_resetjp_2471_;
}
v_resetjp_2471_:
{
lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___y_2477_; lean_object* v___y_2478_; lean_object* v___y_2479_; lean_object* v___y_2488_; 
v___x_2474_ = lean_nat_add(v___x_2444_, v_size_2445_);
v___x_2475_ = lean_nat_add(v___x_2474_, v_size_2446_);
lean_dec(v_size_2446_);
if (!lean_is_scalar(v_l_2465_))
{
lean_object* v_size_2496_; 
v_size_2496_ = lean_ctor_get(v_l_2465_, 0);
lean_inc(v_size_2496_);
v___y_2488_ = v_size_2496_;
goto v___jp_2487_;
}
else
{
lean_object* v___x_2497_; 
v___x_2497_ = lean_unsigned_to_nat(0u);
v___y_2488_ = v___x_2497_;
goto v___jp_2487_;
}
v___jp_2476_:
{
lean_object* v___x_2480_; lean_object* v___x_2482_; 
v___x_2480_ = lean_nat_add(v___y_2478_, v___y_2479_);
lean_dec(v___y_2479_);
lean_dec(v___y_2478_);
if (v_isShared_2473_ == 0)
{
lean_ctor_set(v___x_2472_, 4, v_r_2450_);
lean_ctor_set(v___x_2472_, 3, v_r_2466_);
lean_ctor_set(v___x_2472_, 2, v_v_2448_);
lean_ctor_set(v___x_2472_, 1, v_k_2447_);
lean_ctor_set(v___x_2472_, 0, v___x_2480_);
v___x_2482_ = v___x_2472_;
goto v_reusejp_2481_;
}
else
{
lean_object* v_reuseFailAlloc_2486_; 
v_reuseFailAlloc_2486_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2486_, 0, v___x_2480_);
lean_ctor_set(v_reuseFailAlloc_2486_, 1, v_k_2447_);
lean_ctor_set(v_reuseFailAlloc_2486_, 2, v_v_2448_);
lean_ctor_set(v_reuseFailAlloc_2486_, 3, v_r_2466_);
lean_ctor_set(v_reuseFailAlloc_2486_, 4, v_r_2450_);
v___x_2482_ = v_reuseFailAlloc_2486_;
goto v_reusejp_2481_;
}
v_reusejp_2481_:
{
lean_object* v___x_2484_; 
if (v_isShared_2461_ == 0)
{
lean_ctor_set(v___x_2460_, 4, v___x_2482_);
lean_ctor_set(v___x_2460_, 3, v___y_2477_);
lean_ctor_set(v___x_2460_, 2, v_v_2464_);
lean_ctor_set(v___x_2460_, 1, v_k_2463_);
lean_ctor_set(v___x_2460_, 0, v___x_2475_);
v___x_2484_ = v___x_2460_;
goto v_reusejp_2483_;
}
else
{
lean_object* v_reuseFailAlloc_2485_; 
v_reuseFailAlloc_2485_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2485_, 0, v___x_2475_);
lean_ctor_set(v_reuseFailAlloc_2485_, 1, v_k_2463_);
lean_ctor_set(v_reuseFailAlloc_2485_, 2, v_v_2464_);
lean_ctor_set(v_reuseFailAlloc_2485_, 3, v___y_2477_);
lean_ctor_set(v_reuseFailAlloc_2485_, 4, v___x_2482_);
v___x_2484_ = v_reuseFailAlloc_2485_;
goto v_reusejp_2483_;
}
v_reusejp_2483_:
{
return v___x_2484_;
}
}
}
v___jp_2487_:
{
lean_object* v___x_2489_; lean_object* v___x_2491_; 
v___x_2489_ = lean_nat_add(v___x_2474_, v___y_2488_);
lean_dec(v___y_2488_);
lean_dec(v___x_2474_);
if (v_isShared_1983_ == 0)
{
lean_ctor_set(v___x_1982_, 4, v_l_2465_);
lean_ctor_set(v___x_1982_, 3, v_impl_2443_);
lean_ctor_set(v___x_1982_, 0, v___x_2489_);
v___x_2491_ = v___x_1982_;
goto v_reusejp_2490_;
}
else
{
lean_object* v_reuseFailAlloc_2495_; 
v_reuseFailAlloc_2495_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2495_, 0, v___x_2489_);
lean_ctor_set(v_reuseFailAlloc_2495_, 1, v_k_1977_);
lean_ctor_set(v_reuseFailAlloc_2495_, 2, v_v_1978_);
lean_ctor_set(v_reuseFailAlloc_2495_, 3, v_impl_2443_);
lean_ctor_set(v_reuseFailAlloc_2495_, 4, v_l_2465_);
v___x_2491_ = v_reuseFailAlloc_2495_;
goto v_reusejp_2490_;
}
v_reusejp_2490_:
{
lean_object* v___x_2492_; 
v___x_2492_ = lean_nat_add(v___x_2444_, v_size_2467_);
if (!lean_is_scalar(v_r_2466_))
{
lean_object* v_size_2493_; 
v_size_2493_ = lean_ctor_get(v_r_2466_, 0);
lean_inc(v_size_2493_);
v___y_2477_ = v___x_2491_;
v___y_2478_ = v___x_2492_;
v___y_2479_ = v_size_2493_;
goto v___jp_2476_;
}
else
{
lean_object* v___x_2494_; 
v___x_2494_ = lean_unsigned_to_nat(0u);
v___y_2477_ = v___x_2491_;
v___y_2478_ = v___x_2492_;
v___y_2479_ = v___x_2494_;
goto v___jp_2476_;
}
}
}
}
}
else
{
lean_object* v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2508_; 
v___x_2504_ = lean_nat_add(v___x_2444_, v_size_2445_);
v___x_2505_ = lean_nat_add(v___x_2504_, v_size_2446_);
lean_dec(v_size_2446_);
v___x_2506_ = lean_nat_add(v___x_2504_, v_size_2462_);
lean_dec(v___x_2504_);
if (v_isShared_2461_ == 0)
{
lean_ctor_set(v___x_2460_, 4, v_l_2449_);
lean_ctor_set(v___x_2460_, 3, v_impl_2443_);
lean_ctor_set(v___x_2460_, 2, v_v_1978_);
lean_ctor_set(v___x_2460_, 1, v_k_1977_);
lean_ctor_set(v___x_2460_, 0, v___x_2506_);
v___x_2508_ = v___x_2460_;
goto v_reusejp_2507_;
}
else
{
lean_object* v_reuseFailAlloc_2512_; 
v_reuseFailAlloc_2512_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2512_, 0, v___x_2506_);
lean_ctor_set(v_reuseFailAlloc_2512_, 1, v_k_1977_);
lean_ctor_set(v_reuseFailAlloc_2512_, 2, v_v_1978_);
lean_ctor_set(v_reuseFailAlloc_2512_, 3, v_impl_2443_);
lean_ctor_set(v_reuseFailAlloc_2512_, 4, v_l_2449_);
v___x_2508_ = v_reuseFailAlloc_2512_;
goto v_reusejp_2507_;
}
v_reusejp_2507_:
{
lean_object* v___x_2510_; 
if (v_isShared_1983_ == 0)
{
lean_ctor_set(v___x_1982_, 4, v_r_2450_);
lean_ctor_set(v___x_1982_, 3, v___x_2508_);
lean_ctor_set(v___x_1982_, 2, v_v_2448_);
lean_ctor_set(v___x_1982_, 1, v_k_2447_);
lean_ctor_set(v___x_1982_, 0, v___x_2505_);
v___x_2510_ = v___x_1982_;
goto v_reusejp_2509_;
}
else
{
lean_object* v_reuseFailAlloc_2511_; 
v_reuseFailAlloc_2511_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2511_, 0, v___x_2505_);
lean_ctor_set(v_reuseFailAlloc_2511_, 1, v_k_2447_);
lean_ctor_set(v_reuseFailAlloc_2511_, 2, v_v_2448_);
lean_ctor_set(v_reuseFailAlloc_2511_, 3, v___x_2508_);
lean_ctor_set(v_reuseFailAlloc_2511_, 4, v_r_2450_);
v___x_2510_ = v_reuseFailAlloc_2511_;
goto v_reusejp_2509_;
}
v_reusejp_2509_:
{
return v___x_2510_;
}
}
}
}
}
}
else
{
lean_object* v_size_2519_; lean_object* v___x_2520_; lean_object* v___x_2522_; 
v_size_2519_ = lean_ctor_get(v_impl_2443_, 0);
v___x_2520_ = lean_nat_add(v___x_2444_, v_size_2519_);
if (v_isShared_1983_ == 0)
{
lean_ctor_set(v___x_1982_, 3, v_impl_2443_);
lean_ctor_set(v___x_1982_, 0, v___x_2520_);
v___x_2522_ = v___x_1982_;
goto v_reusejp_2521_;
}
else
{
lean_object* v_reuseFailAlloc_2523_; 
v_reuseFailAlloc_2523_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2523_, 0, v___x_2520_);
lean_ctor_set(v_reuseFailAlloc_2523_, 1, v_k_1977_);
lean_ctor_set(v_reuseFailAlloc_2523_, 2, v_v_1978_);
lean_ctor_set(v_reuseFailAlloc_2523_, 3, v_impl_2443_);
lean_ctor_set(v_reuseFailAlloc_2523_, 4, v_r_1980_);
v___x_2522_ = v_reuseFailAlloc_2523_;
goto v_reusejp_2521_;
}
v_reusejp_2521_:
{
return v___x_2522_;
}
}
}
else
{
if (!lean_is_scalar(v_r_1980_))
{
lean_object* v_l_2524_; 
v_l_2524_ = lean_ctor_get(v_r_1980_, 3);
lean_inc(v_l_2524_);
if (!lean_is_scalar(v_l_2524_))
{
lean_object* v_r_2525_; 
v_r_2525_ = lean_ctor_get(v_r_1980_, 4);
lean_inc(v_r_2525_);
if (!lean_is_scalar(v_r_2525_))
{
lean_object* v_size_2526_; lean_object* v_k_2527_; lean_object* v_v_2528_; lean_object* v___x_2530_; uint8_t v_isShared_2531_; uint8_t v_isSharedCheck_2541_; 
v_size_2526_ = lean_ctor_get(v_r_1980_, 0);
v_k_2527_ = lean_ctor_get(v_r_1980_, 1);
v_v_2528_ = lean_ctor_get(v_r_1980_, 2);
v_isSharedCheck_2541_ = !lean_is_exclusive(v_r_1980_);
if (v_isSharedCheck_2541_ == 0)
{
lean_object* v_unused_2542_; lean_object* v_unused_2543_; 
v_unused_2542_ = lean_ctor_get(v_r_1980_, 4);
lean_dec(v_unused_2542_);
v_unused_2543_ = lean_ctor_get(v_r_1980_, 3);
lean_dec(v_unused_2543_);
v___x_2530_ = v_r_1980_;
v_isShared_2531_ = v_isSharedCheck_2541_;
goto v_resetjp_2529_;
}
else
{
lean_inc(v_v_2528_);
lean_inc(v_k_2527_);
lean_inc(v_size_2526_);
lean_dec(v_r_1980_);
v___x_2530_ = lean_box(0);
v_isShared_2531_ = v_isSharedCheck_2541_;
goto v_resetjp_2529_;
}
v_resetjp_2529_:
{
lean_object* v_size_2532_; lean_object* v___x_2533_; lean_object* v___x_2534_; lean_object* v___x_2536_; 
v_size_2532_ = lean_ctor_get(v_l_2524_, 0);
v___x_2533_ = lean_nat_add(v___x_2444_, v_size_2526_);
lean_dec(v_size_2526_);
v___x_2534_ = lean_nat_add(v___x_2444_, v_size_2532_);
if (v_isShared_2531_ == 0)
{
lean_ctor_set(v___x_2530_, 4, v_l_2524_);
lean_ctor_set(v___x_2530_, 3, v_impl_2443_);
lean_ctor_set(v___x_2530_, 2, v_v_1978_);
lean_ctor_set(v___x_2530_, 1, v_k_1977_);
lean_ctor_set(v___x_2530_, 0, v___x_2534_);
v___x_2536_ = v___x_2530_;
goto v_reusejp_2535_;
}
else
{
lean_object* v_reuseFailAlloc_2540_; 
v_reuseFailAlloc_2540_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2540_, 0, v___x_2534_);
lean_ctor_set(v_reuseFailAlloc_2540_, 1, v_k_1977_);
lean_ctor_set(v_reuseFailAlloc_2540_, 2, v_v_1978_);
lean_ctor_set(v_reuseFailAlloc_2540_, 3, v_impl_2443_);
lean_ctor_set(v_reuseFailAlloc_2540_, 4, v_l_2524_);
v___x_2536_ = v_reuseFailAlloc_2540_;
goto v_reusejp_2535_;
}
v_reusejp_2535_:
{
lean_object* v___x_2538_; 
if (v_isShared_1983_ == 0)
{
lean_ctor_set(v___x_1982_, 4, v_r_2525_);
lean_ctor_set(v___x_1982_, 3, v___x_2536_);
lean_ctor_set(v___x_1982_, 2, v_v_2528_);
lean_ctor_set(v___x_1982_, 1, v_k_2527_);
lean_ctor_set(v___x_1982_, 0, v___x_2533_);
v___x_2538_ = v___x_1982_;
goto v_reusejp_2537_;
}
else
{
lean_object* v_reuseFailAlloc_2539_; 
v_reuseFailAlloc_2539_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2539_, 0, v___x_2533_);
lean_ctor_set(v_reuseFailAlloc_2539_, 1, v_k_2527_);
lean_ctor_set(v_reuseFailAlloc_2539_, 2, v_v_2528_);
lean_ctor_set(v_reuseFailAlloc_2539_, 3, v___x_2536_);
lean_ctor_set(v_reuseFailAlloc_2539_, 4, v_r_2525_);
v___x_2538_ = v_reuseFailAlloc_2539_;
goto v_reusejp_2537_;
}
v_reusejp_2537_:
{
return v___x_2538_;
}
}
}
}
else
{
lean_object* v_k_2544_; lean_object* v_v_2545_; lean_object* v___x_2547_; uint8_t v_isShared_2548_; uint8_t v_isSharedCheck_2568_; 
v_k_2544_ = lean_ctor_get(v_r_1980_, 1);
v_v_2545_ = lean_ctor_get(v_r_1980_, 2);
v_isSharedCheck_2568_ = !lean_is_exclusive(v_r_1980_);
if (v_isSharedCheck_2568_ == 0)
{
lean_object* v_unused_2569_; lean_object* v_unused_2570_; lean_object* v_unused_2571_; 
v_unused_2569_ = lean_ctor_get(v_r_1980_, 4);
lean_dec(v_unused_2569_);
v_unused_2570_ = lean_ctor_get(v_r_1980_, 3);
lean_dec(v_unused_2570_);
v_unused_2571_ = lean_ctor_get(v_r_1980_, 0);
lean_dec(v_unused_2571_);
v___x_2547_ = v_r_1980_;
v_isShared_2548_ = v_isSharedCheck_2568_;
goto v_resetjp_2546_;
}
else
{
lean_inc(v_v_2545_);
lean_inc(v_k_2544_);
lean_dec(v_r_1980_);
v___x_2547_ = lean_box(0);
v_isShared_2548_ = v_isSharedCheck_2568_;
goto v_resetjp_2546_;
}
v_resetjp_2546_:
{
lean_object* v_k_2549_; lean_object* v_v_2550_; lean_object* v___x_2552_; uint8_t v_isShared_2553_; uint8_t v_isSharedCheck_2564_; 
v_k_2549_ = lean_ctor_get(v_l_2524_, 1);
v_v_2550_ = lean_ctor_get(v_l_2524_, 2);
v_isSharedCheck_2564_ = !lean_is_exclusive(v_l_2524_);
if (v_isSharedCheck_2564_ == 0)
{
lean_object* v_unused_2565_; lean_object* v_unused_2566_; lean_object* v_unused_2567_; 
v_unused_2565_ = lean_ctor_get(v_l_2524_, 4);
lean_dec(v_unused_2565_);
v_unused_2566_ = lean_ctor_get(v_l_2524_, 3);
lean_dec(v_unused_2566_);
v_unused_2567_ = lean_ctor_get(v_l_2524_, 0);
lean_dec(v_unused_2567_);
v___x_2552_ = v_l_2524_;
v_isShared_2553_ = v_isSharedCheck_2564_;
goto v_resetjp_2551_;
}
else
{
lean_inc(v_v_2550_);
lean_inc(v_k_2549_);
lean_dec(v_l_2524_);
v___x_2552_ = lean_box(0);
v_isShared_2553_ = v_isSharedCheck_2564_;
goto v_resetjp_2551_;
}
v_resetjp_2551_:
{
lean_object* v___x_2554_; lean_object* v___x_2556_; 
v___x_2554_ = lean_unsigned_to_nat(3u);
if (v_isShared_2553_ == 0)
{
lean_ctor_set(v___x_2552_, 4, v_r_2525_);
lean_ctor_set(v___x_2552_, 3, v_r_2525_);
lean_ctor_set(v___x_2552_, 2, v_v_1978_);
lean_ctor_set(v___x_2552_, 1, v_k_1977_);
lean_ctor_set(v___x_2552_, 0, v___x_2444_);
v___x_2556_ = v___x_2552_;
goto v_reusejp_2555_;
}
else
{
lean_object* v_reuseFailAlloc_2563_; 
v_reuseFailAlloc_2563_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2563_, 0, v___x_2444_);
lean_ctor_set(v_reuseFailAlloc_2563_, 1, v_k_1977_);
lean_ctor_set(v_reuseFailAlloc_2563_, 2, v_v_1978_);
lean_ctor_set(v_reuseFailAlloc_2563_, 3, v_r_2525_);
lean_ctor_set(v_reuseFailAlloc_2563_, 4, v_r_2525_);
v___x_2556_ = v_reuseFailAlloc_2563_;
goto v_reusejp_2555_;
}
v_reusejp_2555_:
{
lean_object* v___x_2558_; 
if (v_isShared_2548_ == 0)
{
lean_ctor_set(v___x_2547_, 3, v_r_2525_);
lean_ctor_set(v___x_2547_, 0, v___x_2444_);
v___x_2558_ = v___x_2547_;
goto v_reusejp_2557_;
}
else
{
lean_object* v_reuseFailAlloc_2562_; 
v_reuseFailAlloc_2562_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2562_, 0, v___x_2444_);
lean_ctor_set(v_reuseFailAlloc_2562_, 1, v_k_2544_);
lean_ctor_set(v_reuseFailAlloc_2562_, 2, v_v_2545_);
lean_ctor_set(v_reuseFailAlloc_2562_, 3, v_r_2525_);
lean_ctor_set(v_reuseFailAlloc_2562_, 4, v_r_2525_);
v___x_2558_ = v_reuseFailAlloc_2562_;
goto v_reusejp_2557_;
}
v_reusejp_2557_:
{
lean_object* v___x_2560_; 
if (v_isShared_1983_ == 0)
{
lean_ctor_set(v___x_1982_, 4, v___x_2558_);
lean_ctor_set(v___x_1982_, 3, v___x_2556_);
lean_ctor_set(v___x_1982_, 2, v_v_2550_);
lean_ctor_set(v___x_1982_, 1, v_k_2549_);
lean_ctor_set(v___x_1982_, 0, v___x_2554_);
v___x_2560_ = v___x_1982_;
goto v_reusejp_2559_;
}
else
{
lean_object* v_reuseFailAlloc_2561_; 
v_reuseFailAlloc_2561_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2561_, 0, v___x_2554_);
lean_ctor_set(v_reuseFailAlloc_2561_, 1, v_k_2549_);
lean_ctor_set(v_reuseFailAlloc_2561_, 2, v_v_2550_);
lean_ctor_set(v_reuseFailAlloc_2561_, 3, v___x_2556_);
lean_ctor_set(v_reuseFailAlloc_2561_, 4, v___x_2558_);
v___x_2560_ = v_reuseFailAlloc_2561_;
goto v_reusejp_2559_;
}
v_reusejp_2559_:
{
return v___x_2560_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_2572_; 
v_r_2572_ = lean_ctor_get(v_r_1980_, 4);
lean_inc(v_r_2572_);
if (!lean_is_scalar(v_r_2572_))
{
lean_object* v_k_2573_; lean_object* v_v_2574_; lean_object* v___x_2576_; uint8_t v_isShared_2577_; uint8_t v_isSharedCheck_2585_; 
v_k_2573_ = lean_ctor_get(v_r_1980_, 1);
v_v_2574_ = lean_ctor_get(v_r_1980_, 2);
v_isSharedCheck_2585_ = !lean_is_exclusive(v_r_1980_);
if (v_isSharedCheck_2585_ == 0)
{
lean_object* v_unused_2586_; lean_object* v_unused_2587_; lean_object* v_unused_2588_; 
v_unused_2586_ = lean_ctor_get(v_r_1980_, 4);
lean_dec(v_unused_2586_);
v_unused_2587_ = lean_ctor_get(v_r_1980_, 3);
lean_dec(v_unused_2587_);
v_unused_2588_ = lean_ctor_get(v_r_1980_, 0);
lean_dec(v_unused_2588_);
v___x_2576_ = v_r_1980_;
v_isShared_2577_ = v_isSharedCheck_2585_;
goto v_resetjp_2575_;
}
else
{
lean_inc(v_v_2574_);
lean_inc(v_k_2573_);
lean_dec(v_r_1980_);
v___x_2576_ = lean_box(0);
v_isShared_2577_ = v_isSharedCheck_2585_;
goto v_resetjp_2575_;
}
v_resetjp_2575_:
{
lean_object* v___x_2578_; lean_object* v___x_2580_; 
v___x_2578_ = lean_unsigned_to_nat(3u);
if (v_isShared_2577_ == 0)
{
lean_ctor_set(v___x_2576_, 4, v_l_2524_);
lean_ctor_set(v___x_2576_, 2, v_v_1978_);
lean_ctor_set(v___x_2576_, 1, v_k_1977_);
lean_ctor_set(v___x_2576_, 0, v___x_2444_);
v___x_2580_ = v___x_2576_;
goto v_reusejp_2579_;
}
else
{
lean_object* v_reuseFailAlloc_2584_; 
v_reuseFailAlloc_2584_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2584_, 0, v___x_2444_);
lean_ctor_set(v_reuseFailAlloc_2584_, 1, v_k_1977_);
lean_ctor_set(v_reuseFailAlloc_2584_, 2, v_v_1978_);
lean_ctor_set(v_reuseFailAlloc_2584_, 3, v_l_2524_);
lean_ctor_set(v_reuseFailAlloc_2584_, 4, v_l_2524_);
v___x_2580_ = v_reuseFailAlloc_2584_;
goto v_reusejp_2579_;
}
v_reusejp_2579_:
{
lean_object* v___x_2582_; 
if (v_isShared_1983_ == 0)
{
lean_ctor_set(v___x_1982_, 4, v_r_2572_);
lean_ctor_set(v___x_1982_, 3, v___x_2580_);
lean_ctor_set(v___x_1982_, 2, v_v_2574_);
lean_ctor_set(v___x_1982_, 1, v_k_2573_);
lean_ctor_set(v___x_1982_, 0, v___x_2578_);
v___x_2582_ = v___x_1982_;
goto v_reusejp_2581_;
}
else
{
lean_object* v_reuseFailAlloc_2583_; 
v_reuseFailAlloc_2583_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2583_, 0, v___x_2578_);
lean_ctor_set(v_reuseFailAlloc_2583_, 1, v_k_2573_);
lean_ctor_set(v_reuseFailAlloc_2583_, 2, v_v_2574_);
lean_ctor_set(v_reuseFailAlloc_2583_, 3, v___x_2580_);
lean_ctor_set(v_reuseFailAlloc_2583_, 4, v_r_2572_);
v___x_2582_ = v_reuseFailAlloc_2583_;
goto v_reusejp_2581_;
}
v_reusejp_2581_:
{
return v___x_2582_;
}
}
}
}
else
{
lean_object* v_size_2589_; lean_object* v_k_2590_; lean_object* v_v_2591_; lean_object* v___x_2593_; uint8_t v_isShared_2594_; uint8_t v_isSharedCheck_2602_; 
v_size_2589_ = lean_ctor_get(v_r_1980_, 0);
v_k_2590_ = lean_ctor_get(v_r_1980_, 1);
v_v_2591_ = lean_ctor_get(v_r_1980_, 2);
v_isSharedCheck_2602_ = !lean_is_exclusive(v_r_1980_);
if (v_isSharedCheck_2602_ == 0)
{
lean_object* v_unused_2603_; lean_object* v_unused_2604_; 
v_unused_2603_ = lean_ctor_get(v_r_1980_, 4);
lean_dec(v_unused_2603_);
v_unused_2604_ = lean_ctor_get(v_r_1980_, 3);
lean_dec(v_unused_2604_);
v___x_2593_ = v_r_1980_;
v_isShared_2594_ = v_isSharedCheck_2602_;
goto v_resetjp_2592_;
}
else
{
lean_inc(v_v_2591_);
lean_inc(v_k_2590_);
lean_inc(v_size_2589_);
lean_dec(v_r_1980_);
v___x_2593_ = lean_box(0);
v_isShared_2594_ = v_isSharedCheck_2602_;
goto v_resetjp_2592_;
}
v_resetjp_2592_:
{
lean_object* v___x_2596_; 
if (v_isShared_2594_ == 0)
{
lean_ctor_set(v___x_2593_, 3, v_r_2572_);
v___x_2596_ = v___x_2593_;
goto v_reusejp_2595_;
}
else
{
lean_object* v_reuseFailAlloc_2601_; 
v_reuseFailAlloc_2601_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2601_, 0, v_size_2589_);
lean_ctor_set(v_reuseFailAlloc_2601_, 1, v_k_2590_);
lean_ctor_set(v_reuseFailAlloc_2601_, 2, v_v_2591_);
lean_ctor_set(v_reuseFailAlloc_2601_, 3, v_r_2572_);
lean_ctor_set(v_reuseFailAlloc_2601_, 4, v_r_2572_);
v___x_2596_ = v_reuseFailAlloc_2601_;
goto v_reusejp_2595_;
}
v_reusejp_2595_:
{
lean_object* v___x_2597_; lean_object* v___x_2599_; 
v___x_2597_ = lean_unsigned_to_nat(2u);
if (v_isShared_1983_ == 0)
{
lean_ctor_set(v___x_1982_, 4, v___x_2596_);
lean_ctor_set(v___x_1982_, 3, v_r_2572_);
lean_ctor_set(v___x_1982_, 0, v___x_2597_);
v___x_2599_ = v___x_1982_;
goto v_reusejp_2598_;
}
else
{
lean_object* v_reuseFailAlloc_2600_; 
v_reuseFailAlloc_2600_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2600_, 0, v___x_2597_);
lean_ctor_set(v_reuseFailAlloc_2600_, 1, v_k_1977_);
lean_ctor_set(v_reuseFailAlloc_2600_, 2, v_v_1978_);
lean_ctor_set(v_reuseFailAlloc_2600_, 3, v_r_2572_);
lean_ctor_set(v_reuseFailAlloc_2600_, 4, v___x_2596_);
v___x_2599_ = v_reuseFailAlloc_2600_;
goto v_reusejp_2598_;
}
v_reusejp_2598_:
{
return v___x_2599_;
}
}
}
}
}
}
else
{
lean_object* v___x_2606_; 
if (v_isShared_1983_ == 0)
{
lean_ctor_set(v___x_1982_, 3, v_r_1980_);
lean_ctor_set(v___x_1982_, 0, v___x_2444_);
v___x_2606_ = v___x_1982_;
goto v_reusejp_2605_;
}
else
{
lean_object* v_reuseFailAlloc_2607_; 
v_reuseFailAlloc_2607_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2607_, 0, v___x_2444_);
lean_ctor_set(v_reuseFailAlloc_2607_, 1, v_k_1977_);
lean_ctor_set(v_reuseFailAlloc_2607_, 2, v_v_1978_);
lean_ctor_set(v_reuseFailAlloc_2607_, 3, v_r_1980_);
lean_ctor_set(v_reuseFailAlloc_2607_, 4, v_r_1980_);
v___x_2606_ = v_reuseFailAlloc_2607_;
goto v_reusejp_2605_;
}
v_reusejp_2605_:
{
return v___x_2606_;
}
}
}
}
}
}
else
{
return v_t_1976_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___redArg___boxed(lean_object* v_k_2610_, lean_object* v_t_2611_){
_start:
{
lean_object* v_res_2612_; 
v_res_2612_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___redArg(v_k_2610_, v_t_2611_);
lean_dec(v_k_2610_);
return v_res_2612_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0(lean_object* v_id_2618_, lean_object* v___y_2619_){
_start:
{
lean_object* v___x_2621_; lean_object* v_receivers_2622_; lean_object* v___x_2623_; 
v___x_2621_ = lean_st_ref_get(v___y_2619_);
v_receivers_2622_ = lean_ctor_get(v___x_2621_, 7);
v___x_2623_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(v_receivers_2622_, v_id_2618_);
if (lean_obj_tag(v___x_2623_) == 1)
{
lean_object* v_val_2624_; lean_object* v___x_2625_; lean_object* v___y_2626_; uint8_t v___y_2627_; 
v_val_2624_ = lean_ctor_get(v___x_2623_, 0);
lean_inc(v_val_2624_);
lean_dec_ref_known(v___x_2623_, 1);
v___x_2625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2625_, 0, v___x_2621_);
lean_ctor_set(v___x_2625_, 1, v_val_2624_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2___redArg(v___x_2625_, v___y_2619_);
v___y_2626_ = _res.v0;
v___y_2627_ = _res.v1;
}
if (v___y_2627_ == 0)
{
lean_object* v_fst_2628_; lean_object* v_producers_2629_; lean_object* v_waiters_2630_; lean_object* v_capacity_2631_; lean_object* v_size_2632_; lean_object* v_buffer_2633_; lean_object* v_write_2634_; lean_object* v_read_2635_; lean_object* v_receivers_2636_; lean_object* v_nextId_2637_; uint8_t v_closed_2638_; lean_object* v_pos_2639_; lean_object* v___x_2641_; uint8_t v_isShared_2642_; uint8_t v_isSharedCheck_2664_; 
v_fst_2628_ = lean_ctor_get(v___y_2626_, 0);
lean_inc(v_fst_2628_);
lean_dec(v___y_2626_);
v_producers_2629_ = lean_ctor_get(v_fst_2628_, 0);
v_waiters_2630_ = lean_ctor_get(v_fst_2628_, 1);
v_capacity_2631_ = lean_ctor_get(v_fst_2628_, 2);
v_size_2632_ = lean_ctor_get(v_fst_2628_, 3);
v_buffer_2633_ = lean_ctor_get(v_fst_2628_, 4);
v_write_2634_ = lean_ctor_get(v_fst_2628_, 5);
v_read_2635_ = lean_ctor_get(v_fst_2628_, 6);
v_receivers_2636_ = lean_ctor_get(v_fst_2628_, 7);
v_nextId_2637_ = lean_ctor_get(v_fst_2628_, 8);
v_closed_2638_ = lean_ctor_get_uint8(v_fst_2628_, sizeof(void*)*10);
v_pos_2639_ = lean_ctor_get(v_fst_2628_, 9);
v_isSharedCheck_2664_ = !lean_is_exclusive(v_fst_2628_);
if (v_isSharedCheck_2664_ == 0)
{
v___x_2641_ = v_fst_2628_;
v_isShared_2642_ = v_isSharedCheck_2664_;
goto v_resetjp_2640_;
}
else
{
lean_inc(v_pos_2639_);
lean_inc(v_nextId_2637_);
lean_inc(v_receivers_2636_);
lean_inc(v_read_2635_);
lean_inc(v_write_2634_);
lean_inc(v_buffer_2633_);
lean_inc(v_size_2632_);
lean_inc(v_capacity_2631_);
lean_inc(v_waiters_2630_);
lean_inc(v_producers_2629_);
lean_dec(v_fst_2628_);
v___x_2641_ = lean_box(0);
v_isShared_2642_ = v_isSharedCheck_2664_;
goto v_resetjp_2640_;
}
v_resetjp_2640_:
{
lean_object* v___x_2643_; lean_object* v___y_2644_; uint8_t v___y_2645_; 
v___x_2643_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___redArg(v_id_2618_, v_receivers_2636_);
{
struct lean_results_1 _res = l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4___redArg(v_id_2618_, v_waiters_2630_, v___y_2619_);
v___y_2644_ = _res.v0;
v___y_2645_ = _res.v1;
}
if (v___y_2645_ == 0)
{
lean_object* v_producers_2647_; lean_object* v___y_2648_; 
if (!lean_is_scalar(v___x_2643_))
{
v_producers_2647_ = v_producers_2629_;
v___y_2648_ = v___y_2619_;
goto v___jp_2646_;
}
else
{
lean_object* v___x_2655_; lean_object* v___x_2656_; size_t v_sz_2657_; size_t v___x_2658_; lean_object* v___y_2659_; uint8_t v___y_2660_; 
v___x_2655_ = l_Std_Queue_toArray___redArg(v_producers_2629_);
v___x_2656_ = lean_box(0);
v_sz_2657_ = lean_array_size(v___x_2655_);
v___x_2658_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__5___redArg(v___x_2655_, v_sz_2657_, v___x_2658_, v___x_2656_);
v___y_2659_ = _res.v0;
v___y_2660_ = _res.v1;
}
lean_dec_ref(v___x_2655_);
if (v___y_2660_ == 0)
{
lean_object* v___x_2661_; 
lean_dec(v___y_2659_);
v___x_2661_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__2, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__2_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__2);
v_producers_2647_ = v___x_2661_;
v___y_2648_ = v___y_2619_;
goto v___jp_2646_;
}
else
{
uint8_t v_tag_2662_; 
lean_dec(v___y_2644_);
lean_del_object(v___x_2641_);
lean_dec(v_pos_2639_);
lean_dec(v_nextId_2637_);
lean_dec(v_read_2635_);
lean_dec(v_write_2634_);
lean_dec_ref(v_buffer_2633_);
lean_dec(v_size_2632_);
lean_dec(v_capacity_2631_);
v_tag_2662_ = 1;
struct lean_results_1 _res = {v___y_2659_, v_tag_2662_};
return _res;
}
}
v___jp_2646_:
{
lean_object* v___x_2650_; 
if (v_isShared_2642_ == 0)
{
lean_ctor_set(v___x_2641_, 7, v___x_2643_);
lean_ctor_set(v___x_2641_, 1, v___y_2644_);
lean_ctor_set(v___x_2641_, 0, v_producers_2647_);
v___x_2650_ = v___x_2641_;
goto v_reusejp_2649_;
}
else
{
lean_object* v_reuseFailAlloc_2654_; 
v_reuseFailAlloc_2654_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_2654_, 0, v_producers_2647_);
lean_ctor_set(v_reuseFailAlloc_2654_, 1, v___y_2644_);
lean_ctor_set(v_reuseFailAlloc_2654_, 2, v_capacity_2631_);
lean_ctor_set(v_reuseFailAlloc_2654_, 3, v_size_2632_);
lean_ctor_set(v_reuseFailAlloc_2654_, 4, v_buffer_2633_);
lean_ctor_set(v_reuseFailAlloc_2654_, 5, v_write_2634_);
lean_ctor_set(v_reuseFailAlloc_2654_, 6, v_read_2635_);
lean_ctor_set(v_reuseFailAlloc_2654_, 7, v___x_2643_);
lean_ctor_set(v_reuseFailAlloc_2654_, 8, v_nextId_2637_);
lean_ctor_set(v_reuseFailAlloc_2654_, 9, v_pos_2639_);
lean_ctor_set_uint8(v_reuseFailAlloc_2654_, sizeof(void*)*10, v_closed_2638_);
v___x_2650_ = v_reuseFailAlloc_2654_;
goto v_reusejp_2649_;
}
v_reusejp_2649_:
{
lean_object* v___x_2651_; lean_object* v___x_2652_; uint8_t v_tag_2653_; 
v___x_2651_ = lean_st_ref_swap(v___y_2648_, v___x_2650_);
lean_dec(v___x_2651_);
v___x_2652_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___closed__0));
v_tag_2653_ = 0;
struct lean_results_1 _res = {v___x_2652_, v_tag_2653_};
return _res;
}
}
}
else
{
uint8_t v_tag_2663_; 
lean_dec(v___x_2643_);
lean_del_object(v___x_2641_);
lean_dec(v_pos_2639_);
lean_dec(v_nextId_2637_);
lean_dec(v_read_2635_);
lean_dec(v_write_2634_);
lean_dec_ref(v_buffer_2633_);
lean_dec(v_size_2632_);
lean_dec(v_capacity_2631_);
lean_dec_ref(v_producers_2629_);
v_tag_2663_ = 1;
struct lean_results_1 _res = {v___y_2644_, v_tag_2663_};
return _res;
}
}
}
else
{
uint8_t v_tag_2665_; 
v_tag_2665_ = 1;
struct lean_results_1 _res = {v___y_2626_, v_tag_2665_};
return _res;
}
}
else
{
lean_object* v___x_2666_; uint8_t v_tag_2667_; 
lean_dec(v___x_2623_);
lean_dec(v___x_2621_);
v___x_2666_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___closed__1));
v_tag_2667_ = 0;
struct lean_results_1 _res = {v___x_2666_, v_tag_2667_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___boxed(lean_object* v_id_2668_, lean_object* v___y_2669_, lean_object* v___y_2670_){
_start:
{
lean_object* v_res_2671_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0(v_id_2668_, v___y_2669_);
v_res_2671_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2671_, 0, _res.v0);
}
lean_dec(v___y_2669_);
lean_dec(v_id_2668_);
return v_res_2671_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg(lean_object* v_bd_2672_){
_start:
{
lean_object* v_state_2674_; lean_object* v_id_2675_; lean_object* v___f_2676_; lean_object* v___y_2677_; uint8_t v___y_2678_; 
v_state_2674_ = lean_ctor_get(v_bd_2672_, 0);
lean_inc_ref(v_state_2674_);
v_id_2675_ = lean_ctor_get(v_bd_2672_, 1);
lean_inc(v_id_2675_);
lean_dec_ref(v_bd_2672_);
v___f_2676_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2676_, 0, v_id_2675_);
{
struct lean_results_1 _res = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1___redArg(v_state_2674_, v___f_2676_);
v___y_2677_ = _res.v0;
v___y_2678_ = _res.v1;
}
if (v___y_2678_ == 0)
{
lean_object* v___y_2680_; 
if (lean_obj_tag(v___y_2677_) == 0)
{
lean_object* v_a_2683_; uint8_t v___x_2684_; 
v_a_2683_ = lean_ctor_get(v___y_2677_, 0);
lean_inc(v_a_2683_);
lean_dec_ref_known(v___y_2677_, 1);
v___x_2684_ = lean_unbox(v_a_2683_);
lean_dec(v_a_2683_);
switch(v___x_2684_)
{
case 0:
{
lean_object* v___x_2685_; 
v___x_2685_ = ((lean_object*)(l_Std_instToStringBroadcastError___lam__0___closed__0));
v___y_2680_ = v___x_2685_;
goto v___jp_2679_;
}
case 1:
{
lean_object* v___x_2686_; 
v___x_2686_ = ((lean_object*)(l_Std_instToStringBroadcastError___lam__0___closed__1));
v___y_2680_ = v___x_2686_;
goto v___jp_2679_;
}
case 2:
{
lean_object* v___x_2687_; 
v___x_2687_ = ((lean_object*)(l_Std_instToStringBroadcastError___lam__0___closed__2));
v___y_2680_ = v___x_2687_;
goto v___jp_2679_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_2688_; uint8_t v_tag_2689_; 
lean_dec_ref_known(v___y_2677_, 1);
v___x_2688_ = lean_box(0);
v_tag_2689_ = 0;
struct lean_results_1 _res = {v___x_2688_, v_tag_2689_};
return _res;
}
v___jp_2679_:
{
lean_object* v___x_2681_; uint8_t v_tag_2682_; 
lean_inc_ref(v___y_2680_);
v___x_2681_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_2681_, 0, v___y_2680_);
v_tag_2682_ = 1;
struct lean_results_1 _res = {v___x_2681_, v_tag_2682_};
return _res;
}
}
else
{
uint8_t v_tag_2690_; 
v_tag_2690_ = 1;
struct lean_results_1 _res = {v___y_2677_, v_tag_2690_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___boxed(lean_object* v_bd_2691_, lean_object* v_a_2692_){
_start:
{
lean_object* v_res_2693_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg(v_bd_2691_);
v_res_2693_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2693_, 0, _res.v0);
}
return v_res_2693_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe(lean_object* v_00_u03b1_2694_, lean_object* v_bd_2695_){
_start:
{
return l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg(v_bd_2695_);
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___boxed(lean_object* v_00_u03b1_2699_, lean_object* v_bd_2700_, lean_object* v_a_2701_){
_start:
{
lean_object* v_res_2702_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe(v_00_u03b1_2699_, v_bd_2700_);
v_res_2702_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2702_, 0, _res.v0);
}
return v_res_2702_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0(lean_object* v_00_u03b1_2703_, lean_object* v_a_2704_){
_start:
{
return l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0___redArg(v_a_2704_);
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2708_, lean_object* v_a_2709_, lean_object* v___y_2710_){
_start:
{
lean_object* v_res_2711_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0(v_00_u03b1_2708_, v_a_2709_);
v_res_2711_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2711_, 0, _res.v0);
}
lean_dec(v_a_2709_);
return v_res_2711_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1(lean_object* v_00_u03b1_2712_, lean_object* v_place_2713_, lean_object* v_a_2714_){
_start:
{
return l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1___redArg(v_place_2713_, v_a_2714_);
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1___boxed(lean_object* v_00_u03b1_2718_, lean_object* v_place_2719_, lean_object* v_a_2720_, lean_object* v___y_2721_){
_start:
{
lean_object* v_res_2722_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1(v_00_u03b1_2718_, v_place_2719_, v_a_2720_);
v_res_2722_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2722_, 0, _res.v0);
}
lean_dec(v_a_2720_);
lean_dec(v_place_2719_);
return v_res_2722_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2(lean_object* v_00_u03b1_2723_, lean_object* v_slot_2724_, lean_object* v_next_2725_, lean_object* v_a_2726_){
_start:
{
return l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2___redArg(v_slot_2724_, v_next_2725_);
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2___boxed(lean_object* v_00_u03b1_2730_, lean_object* v_slot_2731_, lean_object* v_next_2732_, lean_object* v_a_2733_, lean_object* v___y_2734_){
_start:
{
lean_object* v_res_2735_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2(v_00_u03b1_2730_, v_slot_2731_, v_next_2732_, v_a_2733_);
v_res_2735_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2735_, 0, _res.v0);
}
lean_dec(v_a_2733_);
lean_dec(v_next_2732_);
lean_dec(v_slot_2731_);
return v_res_2735_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0(lean_object* v_00_u03b1_2736_, lean_object* v_next_2737_, lean_object* v_a_2738_){
_start:
{
return l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0___redArg(v_next_2737_, v_a_2738_);
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0___boxed(lean_object* v_00_u03b1_2742_, lean_object* v_next_2743_, lean_object* v_a_2744_, lean_object* v___y_2745_){
_start:
{
lean_object* v_res_2746_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0(v_00_u03b1_2742_, v_next_2743_, v_a_2744_);
v_res_2746_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2746_, 0, _res.v0);
}
lean_dec(v_a_2744_);
lean_dec(v_next_2743_);
return v_res_2746_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1(lean_object* v_00_u03b4_2747_, lean_object* v_t_2748_, lean_object* v_k_2749_){
_start:
{
lean_object* v___x_2750_; 
v___x_2750_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(v_t_2748_, v_k_2749_);
return v___x_2750_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___boxed(lean_object* v_00_u03b4_2751_, lean_object* v_t_2752_, lean_object* v_k_2753_){
_start:
{
lean_object* v_res_2754_; 
v_res_2754_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1(v_00_u03b4_2751_, v_t_2752_, v_k_2753_);
lean_dec(v_k_2753_);
lean_dec(v_t_2752_);
return v_res_2754_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2(lean_object* v_00_u03b1_2755_, lean_object* v_inst_2756_, lean_object* v_a_2757_, lean_object* v___y_2758_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2___redArg(v_a_2757_, v___y_2758_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2___boxed(lean_object* v_00_u03b1_2762_, lean_object* v_inst_2763_, lean_object* v_a_2764_, lean_object* v___y_2765_, lean_object* v___y_2766_){
_start:
{
lean_object* v_res_2767_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2(v_00_u03b1_2762_, v_inst_2763_, v_a_2764_, v___y_2765_);
v_res_2767_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2767_, 0, _res.v0);
}
lean_dec(v___y_2765_);
return v_res_2767_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3(lean_object* v_00_u03b2_2768_, lean_object* v_k_2769_, lean_object* v_t_2770_, lean_object* v_h_2771_){
_start:
{
lean_object* v___x_2772_; 
v___x_2772_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___redArg(v_k_2769_, v_t_2770_);
return v___x_2772_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___boxed(lean_object* v_00_u03b2_2773_, lean_object* v_k_2774_, lean_object* v_t_2775_, lean_object* v_h_2776_){
_start:
{
lean_object* v_res_2777_; 
v_res_2777_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3(v_00_u03b2_2773_, v_k_2774_, v_t_2775_, v_h_2776_);
lean_dec(v_k_2774_);
return v_res_2777_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4(lean_object* v_00_u03b1_2778_, lean_object* v___x_2779_, lean_object* v_q_2780_, lean_object* v___y_2781_){
_start:
{
return l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4___redArg(v___x_2779_, v_q_2780_, v___y_2781_);
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4___boxed(lean_object* v_00_u03b1_2785_, lean_object* v___x_2786_, lean_object* v_q_2787_, lean_object* v___y_2788_, lean_object* v___y_2789_){
_start:
{
lean_object* v_res_2790_; 
{
struct lean_results_1 _res = l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4(v_00_u03b1_2785_, v___x_2786_, v_q_2787_, v___y_2788_);
v_res_2790_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2790_, 0, _res.v0);
}
lean_dec(v___y_2788_);
lean_dec(v___x_2786_);
return v_res_2790_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__5(lean_object* v_00_u03b1_2791_, lean_object* v_as_2792_, size_t v_sz_2793_, size_t v_i_2794_, lean_object* v_b_2795_, lean_object* v___y_2796_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__5___redArg(v_as_2792_, v_sz_2793_, v_i_2794_, v_b_2795_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__5___boxed(lean_object* v_00_u03b1_2800_, lean_object* v_as_2801_, lean_object* v_sz_2802_, lean_object* v_i_2803_, lean_object* v_b_2804_, lean_object* v___y_2805_, lean_object* v___y_2806_){
_start:
{
size_t v_sz_boxed_2807_; size_t v_i_boxed_2808_; lean_object* v_res_2809_; 
v_sz_boxed_2807_ = lean_unbox_usize(v_sz_2802_);
lean_dec(v_sz_2802_);
v_i_boxed_2808_ = lean_unbox_usize(v_i_2803_);
lean_dec(v_i_2803_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__5(v_00_u03b1_2800_, v_as_2801_, v_sz_boxed_2807_, v_i_boxed_2808_, v_b_2804_, v___y_2805_);
v_res_2809_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2809_, 0, _res.v0);
}
lean_dec(v___y_2805_);
lean_dec_ref(v_as_2801_);
return v_res_2809_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4_spec__7(lean_object* v_00_u03b1_2810_, lean_object* v___x_2811_, lean_object* v_x_2812_, lean_object* v_x_2813_, lean_object* v___y_2814_){
_start:
{
return l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4_spec__7___redArg(v___x_2811_, v_x_2812_, v_x_2813_);
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4_spec__7___boxed(lean_object* v_00_u03b1_2818_, lean_object* v___x_2819_, lean_object* v_x_2820_, lean_object* v_x_2821_, lean_object* v___y_2822_, lean_object* v___y_2823_){
_start:
{
lean_object* v_res_2824_; 
{
struct lean_results_1 _res = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4_spec__7(v_00_u03b1_2818_, v___x_2819_, v_x_2820_, v_x_2821_, v___y_2822_);
v_res_2824_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2824_, 0, _res.v0);
}
lean_dec(v___y_2822_);
lean_dec(v___x_2819_);
return v_res_2824_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__0(lean_object* v_x_2825_, lean_object* v_y_2826_){
_start:
{
uint8_t v___x_2827_; 
v___x_2827_ = lean_nat_dec_lt(v_x_2825_, v_y_2826_);
if (v___x_2827_ == 0)
{
uint8_t v___x_2828_; 
v___x_2828_ = lean_nat_dec_eq(v_x_2825_, v_y_2826_);
if (v___x_2828_ == 0)
{
uint8_t v___x_2829_; 
v___x_2829_ = 2;
return v___x_2829_;
}
else
{
uint8_t v___x_2830_; 
v___x_2830_ = 1;
return v___x_2830_;
}
}
else
{
uint8_t v___x_2831_; 
v___x_2831_ = 0;
return v___x_2831_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__0___boxed(lean_object* v_x_2832_, lean_object* v_y_2833_){
_start:
{
uint8_t v_res_2834_; lean_object* v_r_2835_; 
v_res_2834_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__0(v_x_2832_, v_y_2833_);
lean_dec(v_y_2833_);
lean_dec(v_x_2832_);
v_r_2835_ = lean_box(v_res_2834_);
return v_r_2835_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__1(lean_object* v_x_2836_){
_start:
{
lean_object* v___x_2837_; lean_object* v___x_2838_; 
v___x_2837_ = lean_unsigned_to_nat(1u);
v___x_2838_ = lean_nat_add(v_x_2836_, v___x_2837_);
return v___x_2838_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__1___boxed(lean_object* v_x_2839_){
_start:
{
lean_object* v_res_2840_; 
v_res_2840_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__1(v_x_2839_);
lean_dec(v_x_2839_);
return v_res_2840_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__3(lean_object* v___f_2841_, lean_object* v_receiverId_2842_, lean_object* v___f_2843_, lean_object* v_receivers_2844_, lean_object* v_s_2845_){
_start:
{
lean_object* v_producers_2846_; lean_object* v_waiters_2847_; lean_object* v_capacity_2848_; lean_object* v_size_2849_; lean_object* v_buffer_2850_; lean_object* v_write_2851_; lean_object* v_read_2852_; lean_object* v_nextId_2853_; uint8_t v_closed_2854_; lean_object* v_pos_2855_; lean_object* v___x_2857_; uint8_t v_isShared_2858_; uint8_t v_isSharedCheck_2865_; 
v_producers_2846_ = lean_ctor_get(v_s_2845_, 0);
v_waiters_2847_ = lean_ctor_get(v_s_2845_, 1);
v_capacity_2848_ = lean_ctor_get(v_s_2845_, 2);
v_size_2849_ = lean_ctor_get(v_s_2845_, 3);
v_buffer_2850_ = lean_ctor_get(v_s_2845_, 4);
v_write_2851_ = lean_ctor_get(v_s_2845_, 5);
v_read_2852_ = lean_ctor_get(v_s_2845_, 6);
v_nextId_2853_ = lean_ctor_get(v_s_2845_, 8);
v_closed_2854_ = lean_ctor_get_uint8(v_s_2845_, sizeof(void*)*10);
v_pos_2855_ = lean_ctor_get(v_s_2845_, 9);
v_isSharedCheck_2865_ = !lean_is_exclusive(v_s_2845_);
if (v_isSharedCheck_2865_ == 0)
{
lean_object* v_unused_2866_; 
v_unused_2866_ = lean_ctor_get(v_s_2845_, 7);
lean_dec(v_unused_2866_);
v___x_2857_ = v_s_2845_;
v_isShared_2858_ = v_isSharedCheck_2865_;
goto v_resetjp_2856_;
}
else
{
lean_inc(v_pos_2855_);
lean_inc(v_nextId_2853_);
lean_inc(v_read_2852_);
lean_inc(v_write_2851_);
lean_inc(v_buffer_2850_);
lean_inc(v_size_2849_);
lean_inc(v_capacity_2848_);
lean_inc(v_waiters_2847_);
lean_inc(v_producers_2846_);
lean_dec(v_s_2845_);
v___x_2857_ = lean_box(0);
v_isShared_2858_ = v_isSharedCheck_2865_;
goto v_resetjp_2856_;
}
v_resetjp_2856_:
{
lean_object* v___x_2859_; lean_object* v___x_2860_; lean_object* v___x_2862_; 
v___x_2859_ = lean_box(0);
v___x_2860_ = l_Std_DTreeMap_Internal_Impl_Const_modify___redArg(v___f_2841_, v_receiverId_2842_, v___f_2843_, v_receivers_2844_);
if (v_isShared_2858_ == 0)
{
lean_ctor_set(v___x_2857_, 7, v___x_2860_);
v___x_2862_ = v___x_2857_;
goto v_reusejp_2861_;
}
else
{
lean_object* v_reuseFailAlloc_2864_; 
v_reuseFailAlloc_2864_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_2864_, 0, v_producers_2846_);
lean_ctor_set(v_reuseFailAlloc_2864_, 1, v_waiters_2847_);
lean_ctor_set(v_reuseFailAlloc_2864_, 2, v_capacity_2848_);
lean_ctor_set(v_reuseFailAlloc_2864_, 3, v_size_2849_);
lean_ctor_set(v_reuseFailAlloc_2864_, 4, v_buffer_2850_);
lean_ctor_set(v_reuseFailAlloc_2864_, 5, v_write_2851_);
lean_ctor_set(v_reuseFailAlloc_2864_, 6, v_read_2852_);
lean_ctor_set(v_reuseFailAlloc_2864_, 7, v___x_2860_);
lean_ctor_set(v_reuseFailAlloc_2864_, 8, v_nextId_2853_);
lean_ctor_set(v_reuseFailAlloc_2864_, 9, v_pos_2855_);
lean_ctor_set_uint8(v_reuseFailAlloc_2864_, sizeof(void*)*10, v_closed_2854_);
v___x_2862_ = v_reuseFailAlloc_2864_;
goto v_reusejp_2861_;
}
v_reusejp_2861_:
{
lean_object* v___x_2863_; 
v___x_2863_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2863_, 0, v___x_2859_);
lean_ctor_set(v___x_2863_, 1, v___x_2862_);
return v___x_2863_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__2(lean_object* v_toApplicative_2867_, lean_object* v_a_2868_, lean_object* v_a_2869_){
_start:
{
lean_object* v_toPure_2870_; lean_object* v___x_2871_; 
v_toPure_2870_ = lean_ctor_get(v_toApplicative_2867_, 1);
lean_inc(v_toPure_2870_);
lean_dec_ref(v_toApplicative_2867_);
v___x_2871_ = lean_apply_2(v_toPure_2870_, lean_box(0), v_a_2868_);
return v___x_2871_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__4(lean_object* v_toApplicative_2872_, lean_object* v_a_2873_, lean_object* v___f_2874_, lean_object* v_inst_2875_, lean_object* v_toBind_2876_, lean_object* v_a_2877_){
_start:
{
if (lean_obj_tag(v_a_2877_) == 1)
{
lean_object* v___f_2878_; lean_object* v___x_2879_; lean_object* v___x_2880_; lean_object* v___x_2881_; 
v___f_2878_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__2), 3, 2);
lean_closure_set(v___f_2878_, 0, v_toApplicative_2872_);
lean_closure_set(v___f_2878_, 1, v_a_2877_);
lean_inc(v_a_2873_);
v___x_2879_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_modifyGetUnsafe___boxed), 6, 5);
lean_closure_set(v___x_2879_, 0, lean_box(0));
lean_closure_set(v___x_2879_, 1, lean_box(0));
lean_closure_set(v___x_2879_, 2, lean_box(0));
lean_closure_set(v___x_2879_, 3, v_a_2873_);
lean_closure_set(v___x_2879_, 4, v___f_2874_);
v___x_2880_ = lean_apply_2(v_inst_2875_, lean_box(0), v___x_2879_);
v___x_2881_ = lean_apply_4(v_toBind_2876_, lean_box(0), lean_box(0), v___x_2880_, v___f_2878_);
return v___x_2881_;
}
else
{
lean_object* v_toPure_2882_; lean_object* v___x_2883_; lean_object* v___x_2884_; 
lean_dec(v_a_2877_);
lean_dec(v_toBind_2876_);
lean_dec(v_inst_2875_);
lean_dec_ref(v___f_2874_);
v_toPure_2882_ = lean_ctor_get(v_toApplicative_2872_, 1);
lean_inc(v_toPure_2882_);
lean_dec_ref(v_toApplicative_2872_);
v___x_2883_ = lean_box(0);
v___x_2884_ = lean_apply_2(v_toPure_2882_, lean_box(0), v___x_2883_);
return v___x_2884_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__4___boxed(lean_object* v_toApplicative_2885_, lean_object* v_a_2886_, lean_object* v___f_2887_, lean_object* v_inst_2888_, lean_object* v_toBind_2889_, lean_object* v_a_2890_){
_start:
{
lean_object* v_res_2891_; 
v_res_2891_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__4(v_toApplicative_2885_, v_a_2886_, v___f_2887_, v_inst_2888_, v_toBind_2889_, v_a_2890_);
lean_dec(v_a_2886_);
return v_res_2891_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__5(lean_object* v___f_2892_, lean_object* v_receiverId_2893_, lean_object* v___f_2894_, lean_object* v___f_2895_, lean_object* v_toApplicative_2896_, lean_object* v_a_2897_, lean_object* v_inst_2898_, lean_object* v_toBind_2899_, lean_object* v_inst_2900_, lean_object* v_inst_2901_, lean_object* v_a_2902_){
_start:
{
lean_object* v_receivers_2903_; lean_object* v___x_2904_; 
v_receivers_2903_ = lean_ctor_get(v_a_2902_, 7);
lean_inc_n(v_receivers_2903_, 2);
lean_dec_ref(v_a_2902_);
lean_inc(v_receiverId_2893_);
v___x_2904_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___f_2892_, v_receivers_2903_, v_receiverId_2893_);
if (lean_obj_tag(v___x_2904_) == 1)
{
lean_object* v_val_2905_; lean_object* v___f_2906_; lean_object* v___f_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; 
v_val_2905_ = lean_ctor_get(v___x_2904_, 0);
lean_inc(v_val_2905_);
lean_dec_ref_known(v___x_2904_, 1);
v___f_2906_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__3), 5, 4);
lean_closure_set(v___f_2906_, 0, v___f_2894_);
lean_closure_set(v___f_2906_, 1, v_receiverId_2893_);
lean_closure_set(v___f_2906_, 2, v___f_2895_);
lean_closure_set(v___f_2906_, 3, v_receivers_2903_);
lean_inc(v_toBind_2899_);
lean_inc(v_inst_2898_);
lean_inc(v_a_2897_);
v___f_2907_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__4___boxed), 6, 5);
lean_closure_set(v___f_2907_, 0, v_toApplicative_2896_);
lean_closure_set(v___f_2907_, 1, v_a_2897_);
lean_closure_set(v___f_2907_, 2, v___f_2906_);
lean_closure_set(v___f_2907_, 3, v_inst_2898_);
lean_closure_set(v___f_2907_, 4, v_toBind_2899_);
v___x_2908_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg(v_inst_2900_, v_inst_2898_, v_inst_2901_, v_val_2905_, v_a_2897_);
v___x_2909_ = lean_apply_4(v_toBind_2899_, lean_box(0), lean_box(0), v___x_2908_, v___f_2907_);
return v___x_2909_;
}
else
{
lean_object* v_toPure_2910_; lean_object* v___x_2911_; lean_object* v___x_2912_; 
lean_dec(v___x_2904_);
lean_dec(v_receivers_2903_);
lean_dec(v_inst_2901_);
lean_dec_ref(v_inst_2900_);
lean_dec(v_toBind_2899_);
lean_dec(v_inst_2898_);
lean_dec_ref(v___f_2895_);
lean_dec_ref(v___f_2894_);
lean_dec(v_receiverId_2893_);
v_toPure_2910_ = lean_ctor_get(v_toApplicative_2896_, 1);
lean_inc(v_toPure_2910_);
lean_dec_ref(v_toApplicative_2896_);
v___x_2911_ = lean_box(0);
v___x_2912_ = lean_apply_2(v_toPure_2910_, lean_box(0), v___x_2911_);
return v___x_2912_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__5___boxed(lean_object* v___f_2913_, lean_object* v_receiverId_2914_, lean_object* v___f_2915_, lean_object* v___f_2916_, lean_object* v_toApplicative_2917_, lean_object* v_a_2918_, lean_object* v_inst_2919_, lean_object* v_toBind_2920_, lean_object* v_inst_2921_, lean_object* v_inst_2922_, lean_object* v_a_2923_){
_start:
{
lean_object* v_res_2924_; 
v_res_2924_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__5(v___f_2913_, v_receiverId_2914_, v___f_2915_, v___f_2916_, v_toApplicative_2917_, v_a_2918_, v_inst_2919_, v_toBind_2920_, v_inst_2921_, v_inst_2922_, v_a_2923_);
lean_dec(v_a_2918_);
return v_res_2924_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg(lean_object* v_inst_2927_, lean_object* v_inst_2928_, lean_object* v_inst_2929_, lean_object* v_receiverId_2930_, lean_object* v_a_2931_){
_start:
{
lean_object* v_toApplicative_2932_; lean_object* v_toBind_2933_; lean_object* v___f_2934_; lean_object* v___f_2935_; lean_object* v___f_2936_; lean_object* v___x_2937_; lean_object* v___x_2938_; lean_object* v___x_2939_; 
v_toApplicative_2932_ = lean_ctor_get(v_inst_2927_, 0);
lean_inc_ref(v_toApplicative_2932_);
v_toBind_2933_ = lean_ctor_get(v_inst_2927_, 1);
lean_inc_n(v_toBind_2933_, 2);
v___f_2934_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___closed__0));
v___f_2935_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___closed__1));
lean_inc(v_inst_2928_);
lean_inc_n(v_a_2931_, 2);
v___f_2936_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__5___boxed), 11, 10);
lean_closure_set(v___f_2936_, 0, v___f_2934_);
lean_closure_set(v___f_2936_, 1, v_receiverId_2930_);
lean_closure_set(v___f_2936_, 2, v___f_2934_);
lean_closure_set(v___f_2936_, 3, v___f_2935_);
lean_closure_set(v___f_2936_, 4, v_toApplicative_2932_);
lean_closure_set(v___f_2936_, 5, v_a_2931_);
lean_closure_set(v___f_2936_, 6, v_inst_2928_);
lean_closure_set(v___f_2936_, 7, v_toBind_2933_);
lean_closure_set(v___f_2936_, 8, v_inst_2927_);
lean_closure_set(v___f_2936_, 9, v_inst_2929_);
v___x_2937_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_2937_, 0, lean_box(0));
lean_closure_set(v___x_2937_, 1, lean_box(0));
lean_closure_set(v___x_2937_, 2, v_a_2931_);
v___x_2938_ = lean_apply_2(v_inst_2928_, lean_box(0), v___x_2937_);
v___x_2939_ = lean_apply_4(v_toBind_2933_, lean_box(0), lean_box(0), v___x_2938_, v___f_2936_);
return v___x_2939_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___boxed(lean_object* v_inst_2940_, lean_object* v_inst_2941_, lean_object* v_inst_2942_, lean_object* v_receiverId_2943_, lean_object* v_a_2944_){
_start:
{
lean_object* v_res_2945_; 
v_res_2945_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg(v_inst_2940_, v_inst_2941_, v_inst_2942_, v_receiverId_2943_, v_a_2944_);
lean_dec(v_a_2944_);
return v_res_2945_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27(lean_object* v_m_2946_, lean_object* v_00_u03b1_2947_, lean_object* v_inst_2948_, lean_object* v_inst_2949_, lean_object* v_inst_2950_, lean_object* v_receiverId_2951_, lean_object* v_a_2952_){
_start:
{
lean_object* v___x_2953_; 
v___x_2953_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg(v_inst_2948_, v_inst_2949_, v_inst_2950_, v_receiverId_2951_, v_a_2952_);
return v___x_2953_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___boxed(lean_object* v_m_2954_, lean_object* v_00_u03b1_2955_, lean_object* v_inst_2956_, lean_object* v_inst_2957_, lean_object* v_inst_2958_, lean_object* v_receiverId_2959_, lean_object* v_a_2960_){
_start:
{
lean_object* v_res_2961_; 
v_res_2961_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27(v_m_2954_, v_00_u03b1_2955_, v_inst_2956_, v_inst_2957_, v_inst_2958_, v_receiverId_2959_, v_a_2960_);
lean_dec(v_a_2960_);
return v_res_2961_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__1(lean_object* v_k_2962_, lean_object* v_t_2963_){
_start:
{
if (!lean_is_scalar(v_t_2963_))
{
lean_object* v_size_2964_; lean_object* v_k_2965_; lean_object* v_v_2966_; lean_object* v_l_2967_; lean_object* v_r_2968_; lean_object* v___x_2970_; uint8_t v_isShared_2971_; uint8_t v_isSharedCheck_2987_; 
v_size_2964_ = lean_ctor_get(v_t_2963_, 0);
v_k_2965_ = lean_ctor_get(v_t_2963_, 1);
v_v_2966_ = lean_ctor_get(v_t_2963_, 2);
v_l_2967_ = lean_ctor_get(v_t_2963_, 3);
v_r_2968_ = lean_ctor_get(v_t_2963_, 4);
v_isSharedCheck_2987_ = !lean_is_exclusive(v_t_2963_);
if (v_isSharedCheck_2987_ == 0)
{
v___x_2970_ = v_t_2963_;
v_isShared_2971_ = v_isSharedCheck_2987_;
goto v_resetjp_2969_;
}
else
{
lean_inc(v_r_2968_);
lean_inc(v_l_2967_);
lean_inc(v_v_2966_);
lean_inc(v_k_2965_);
lean_inc(v_size_2964_);
lean_dec(v_t_2963_);
v___x_2970_ = lean_box(0);
v_isShared_2971_ = v_isSharedCheck_2987_;
goto v_resetjp_2969_;
}
v_resetjp_2969_:
{
uint8_t v___x_2972_; 
v___x_2972_ = lean_nat_dec_lt(v_k_2962_, v_k_2965_);
if (v___x_2972_ == 0)
{
uint8_t v___x_2973_; 
v___x_2973_ = lean_nat_dec_eq(v_k_2962_, v_k_2965_);
if (v___x_2973_ == 0)
{
lean_object* v___x_2974_; lean_object* v___x_2976_; 
v___x_2974_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__1(v_k_2962_, v_r_2968_);
if (v_isShared_2971_ == 0)
{
lean_ctor_set(v___x_2970_, 4, v___x_2974_);
v___x_2976_ = v___x_2970_;
goto v_reusejp_2975_;
}
else
{
lean_object* v_reuseFailAlloc_2977_; 
v_reuseFailAlloc_2977_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2977_, 0, v_size_2964_);
lean_ctor_set(v_reuseFailAlloc_2977_, 1, v_k_2965_);
lean_ctor_set(v_reuseFailAlloc_2977_, 2, v_v_2966_);
lean_ctor_set(v_reuseFailAlloc_2977_, 3, v_l_2967_);
lean_ctor_set(v_reuseFailAlloc_2977_, 4, v___x_2974_);
v___x_2976_ = v_reuseFailAlloc_2977_;
goto v_reusejp_2975_;
}
v_reusejp_2975_:
{
return v___x_2976_;
}
}
else
{
lean_object* v___x_2978_; lean_object* v___x_2979_; lean_object* v___x_2981_; 
lean_dec(v_k_2965_);
v___x_2978_ = lean_unsigned_to_nat(1u);
v___x_2979_ = lean_nat_add(v_v_2966_, v___x_2978_);
lean_dec(v_v_2966_);
if (v_isShared_2971_ == 0)
{
lean_ctor_set(v___x_2970_, 2, v___x_2979_);
lean_ctor_set(v___x_2970_, 1, v_k_2962_);
v___x_2981_ = v___x_2970_;
goto v_reusejp_2980_;
}
else
{
lean_object* v_reuseFailAlloc_2982_; 
v_reuseFailAlloc_2982_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2982_, 0, v_size_2964_);
lean_ctor_set(v_reuseFailAlloc_2982_, 1, v_k_2962_);
lean_ctor_set(v_reuseFailAlloc_2982_, 2, v___x_2979_);
lean_ctor_set(v_reuseFailAlloc_2982_, 3, v_l_2967_);
lean_ctor_set(v_reuseFailAlloc_2982_, 4, v_r_2968_);
v___x_2981_ = v_reuseFailAlloc_2982_;
goto v_reusejp_2980_;
}
v_reusejp_2980_:
{
return v___x_2981_;
}
}
}
else
{
lean_object* v___x_2983_; lean_object* v___x_2985_; 
v___x_2983_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__1(v_k_2962_, v_l_2967_);
if (v_isShared_2971_ == 0)
{
lean_ctor_set(v___x_2970_, 3, v___x_2983_);
v___x_2985_ = v___x_2970_;
goto v_reusejp_2984_;
}
else
{
lean_object* v_reuseFailAlloc_2986_; 
v_reuseFailAlloc_2986_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2986_, 0, v_size_2964_);
lean_ctor_set(v_reuseFailAlloc_2986_, 1, v_k_2965_);
lean_ctor_set(v_reuseFailAlloc_2986_, 2, v_v_2966_);
lean_ctor_set(v_reuseFailAlloc_2986_, 3, v___x_2983_);
lean_ctor_set(v_reuseFailAlloc_2986_, 4, v_r_2968_);
v___x_2985_ = v_reuseFailAlloc_2986_;
goto v_reusejp_2984_;
}
v_reusejp_2984_:
{
return v___x_2985_;
}
}
}
}
else
{
lean_dec(v_k_2962_);
return v_t_2963_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__3___redArg(lean_object* v_slot_2988_, lean_object* v_next_2989_){
_start:
{
lean_object* v___x_2991_; lean_object* v_fst_2993_; lean_object* v_snd_2994_; lean_object* v_value_2996_; lean_object* v_pos_2997_; lean_object* v_remaining_2998_; uint8_t v___x_2999_; 
v___x_2991_ = lean_st_ref_take(v_slot_2988_);
v_value_2996_ = lean_ctor_get(v___x_2991_, 0);
v_pos_2997_ = lean_ctor_get(v___x_2991_, 1);
v_remaining_2998_ = lean_ctor_get(v___x_2991_, 2);
v___x_2999_ = lean_nat_dec_eq(v_next_2989_, v_pos_2997_);
if (v___x_2999_ == 0)
{
lean_object* v___x_3000_; lean_object* v___x_3001_; lean_object* v___x_3002_; 
v___x_3000_ = lean_box(0);
v___x_3001_ = lean_box(v___x_2999_);
v___x_3002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3002_, 0, v___x_3000_);
lean_ctor_set(v___x_3002_, 1, v___x_3001_);
v_fst_2993_ = v___x_3002_;
v_snd_2994_ = v___x_2991_;
goto v___jp_2992_;
}
else
{
lean_object* v___x_3004_; uint8_t v_isShared_3005_; uint8_t v_isSharedCheck_3021_; 
lean_inc(v_remaining_2998_);
lean_inc(v_pos_2997_);
lean_inc(v_value_2996_);
v_isSharedCheck_3021_ = !lean_is_exclusive(v___x_2991_);
if (v_isSharedCheck_3021_ == 0)
{
lean_object* v_unused_3022_; lean_object* v_unused_3023_; lean_object* v_unused_3024_; 
v_unused_3022_ = lean_ctor_get(v___x_2991_, 2);
lean_dec(v_unused_3022_);
v_unused_3023_ = lean_ctor_get(v___x_2991_, 1);
lean_dec(v_unused_3023_);
v_unused_3024_ = lean_ctor_get(v___x_2991_, 0);
lean_dec(v_unused_3024_);
v___x_3004_ = v___x_2991_;
v_isShared_3005_ = v_isSharedCheck_3021_;
goto v_resetjp_3003_;
}
else
{
lean_dec(v___x_2991_);
v___x_3004_ = lean_box(0);
v_isShared_3005_ = v_isSharedCheck_3021_;
goto v_resetjp_3003_;
}
v_resetjp_3003_:
{
lean_object* v___x_3006_; uint8_t v___x_3007_; 
v___x_3006_ = lean_unsigned_to_nat(1u);
v___x_3007_ = lean_nat_dec_eq(v_remaining_2998_, v___x_3006_);
if (v___x_3007_ == 0)
{
lean_object* v___x_3008_; lean_object* v___x_3009_; lean_object* v___x_3010_; lean_object* v___x_3012_; 
v___x_3008_ = lean_box(v___x_3007_);
lean_inc(v_value_2996_);
v___x_3009_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3009_, 0, v_value_2996_);
lean_ctor_set(v___x_3009_, 1, v___x_3008_);
v___x_3010_ = lean_nat_sub(v_remaining_2998_, v___x_3006_);
lean_dec(v_remaining_2998_);
if (v_isShared_3005_ == 0)
{
lean_ctor_set(v___x_3004_, 2, v___x_3010_);
v___x_3012_ = v___x_3004_;
goto v_reusejp_3011_;
}
else
{
lean_object* v_reuseFailAlloc_3013_; 
v_reuseFailAlloc_3013_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3013_, 0, v_value_2996_);
lean_ctor_set(v_reuseFailAlloc_3013_, 1, v_pos_2997_);
lean_ctor_set(v_reuseFailAlloc_3013_, 2, v___x_3010_);
v___x_3012_ = v_reuseFailAlloc_3013_;
goto v_reusejp_3011_;
}
v_reusejp_3011_:
{
v_fst_2993_ = v___x_3009_;
v_snd_2994_ = v___x_3012_;
goto v___jp_2992_;
}
}
else
{
lean_object* v___x_3014_; lean_object* v___x_3015_; lean_object* v___x_3016_; lean_object* v___x_3017_; lean_object* v___x_3019_; 
lean_dec(v_remaining_2998_);
v___x_3014_ = lean_box(v___x_2999_);
v___x_3015_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3015_, 0, v_value_2996_);
lean_ctor_set(v___x_3015_, 1, v___x_3014_);
v___x_3016_ = lean_box(0);
v___x_3017_ = lean_unsigned_to_nat(0u);
if (v_isShared_3005_ == 0)
{
lean_ctor_set(v___x_3004_, 2, v___x_3017_);
lean_ctor_set(v___x_3004_, 0, v___x_3016_);
v___x_3019_ = v___x_3004_;
goto v_reusejp_3018_;
}
else
{
lean_object* v_reuseFailAlloc_3020_; 
v_reuseFailAlloc_3020_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3020_, 0, v___x_3016_);
lean_ctor_set(v_reuseFailAlloc_3020_, 1, v_pos_2997_);
lean_ctor_set(v_reuseFailAlloc_3020_, 2, v___x_3017_);
v___x_3019_ = v_reuseFailAlloc_3020_;
goto v_reusejp_3018_;
}
v_reusejp_3018_:
{
v_fst_2993_ = v___x_3015_;
v_snd_2994_ = v___x_3019_;
goto v___jp_2992_;
}
}
}
}
v___jp_2992_:
{
lean_object* v___x_2995_; 
v___x_2995_ = lean_st_ref_put(v_slot_2988_, v_snd_2994_);
return v_fst_2993_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__3___redArg___boxed(lean_object* v_slot_3025_, lean_object* v_next_3026_, lean_object* v___y_3027_){
_start:
{
lean_object* v_res_3028_; 
v_res_3028_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__3___redArg(v_slot_3025_, v_next_3026_);
lean_dec(v_next_3026_);
lean_dec(v_slot_3025_);
return v_res_3028_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__1___redArg(lean_object* v_a_3029_){
_start:
{
lean_object* v___x_3031_; lean_object* v_size_3032_; lean_object* v___x_3033_; uint8_t v___x_3034_; 
v___x_3031_ = lean_st_ref_get(v_a_3029_);
v_size_3032_ = lean_ctor_get(v___x_3031_, 3);
lean_inc(v_size_3032_);
lean_dec(v___x_3031_);
v___x_3033_ = lean_unsigned_to_nat(0u);
v___x_3034_ = lean_nat_dec_eq(v_size_3032_, v___x_3033_);
lean_dec(v_size_3032_);
return v___x_3034_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_a_3035_, lean_object* v___y_3036_){
_start:
{
uint8_t v_res_3037_; lean_object* v_r_3038_; 
v_res_3037_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__1___redArg(v_a_3035_);
lean_dec(v_a_3035_);
v_r_3038_ = lean_box(v_res_3037_);
return v_r_3038_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__2___redArg(lean_object* v_place_3039_, lean_object* v_a_3040_){
_start:
{
lean_object* v___x_3042_; lean_object* v_capacity_3043_; lean_object* v_buffer_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; 
v___x_3042_ = lean_st_ref_get(v_a_3040_);
v_capacity_3043_ = lean_ctor_get(v___x_3042_, 2);
lean_inc(v_capacity_3043_);
v_buffer_3044_ = lean_ctor_get(v___x_3042_, 4);
lean_inc_ref(v_buffer_3044_);
lean_dec(v___x_3042_);
v___x_3045_ = lean_nat_mod(v_place_3039_, v_capacity_3043_);
lean_dec(v_capacity_3043_);
v___x_3046_ = lean_array_fget(v_buffer_3044_, v___x_3045_);
lean_dec(v___x_3045_);
lean_dec_ref(v_buffer_3044_);
return v___x_3046_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_place_3047_, lean_object* v_a_3048_, lean_object* v___y_3049_){
_start:
{
lean_object* v_res_3050_; 
v_res_3050_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__2___redArg(v_place_3047_, v_a_3048_);
lean_dec(v_a_3048_);
lean_dec(v_place_3047_);
return v_res_3050_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0___redArg(lean_object* v_next_3051_, lean_object* v_a_3052_){
_start:
{
lean_object* v___x_3054_; uint8_t v___x_3055_; 
v___x_3054_ = lean_st_ref_get(v_a_3052_);
v___x_3055_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__1___redArg(v_a_3052_);
if (v___x_3055_ == 0)
{
lean_object* v_capacity_3056_; uint8_t v___x_3057_; lean_object* v___x_3058_; lean_object* v___x_3059_; lean_object* v___x_3060_; lean_object* v_fst_3061_; lean_object* v_snd_3062_; lean_object* v_st_3064_; lean_object* v___y_3065_; 
v_capacity_3056_ = lean_ctor_get(v___x_3054_, 2);
v___x_3057_ = 1;
v___x_3058_ = lean_nat_mod(v_next_3051_, v_capacity_3056_);
v___x_3059_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__2___redArg(v___x_3058_, v_a_3052_);
lean_dec(v___x_3058_);
v___x_3060_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__3___redArg(v___x_3059_, v_next_3051_);
lean_dec(v___x_3059_);
v_fst_3061_ = lean_ctor_get(v___x_3060_, 0);
lean_inc(v_fst_3061_);
v_snd_3062_ = lean_ctor_get(v___x_3060_, 1);
lean_inc(v_snd_3062_);
lean_dec_ref(v___x_3060_);
if (lean_obj_tag(v_fst_3061_) == 1)
{
uint8_t v___x_3067_; 
v___x_3067_ = lean_unbox(v_snd_3062_);
lean_dec(v_snd_3062_);
if (v___x_3067_ == 0)
{
v_st_3064_ = v___x_3054_;
v___y_3065_ = v_a_3052_;
goto v___jp_3063_;
}
else
{
lean_object* v___x_3068_; lean_object* v_producers_3069_; lean_object* v_waiters_3070_; lean_object* v_capacity_3071_; lean_object* v_size_3072_; lean_object* v_buffer_3073_; lean_object* v_write_3074_; lean_object* v_read_3075_; lean_object* v_receivers_3076_; lean_object* v_nextId_3077_; uint8_t v_closed_3078_; lean_object* v_pos_3079_; lean_object* v___x_3080_; 
v___x_3068_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_dequeue___redArg(v___x_3054_);
v_producers_3069_ = lean_ctor_get(v___x_3068_, 0);
v_waiters_3070_ = lean_ctor_get(v___x_3068_, 1);
v_capacity_3071_ = lean_ctor_get(v___x_3068_, 2);
v_size_3072_ = lean_ctor_get(v___x_3068_, 3);
v_buffer_3073_ = lean_ctor_get(v___x_3068_, 4);
v_write_3074_ = lean_ctor_get(v___x_3068_, 5);
v_read_3075_ = lean_ctor_get(v___x_3068_, 6);
v_receivers_3076_ = lean_ctor_get(v___x_3068_, 7);
v_nextId_3077_ = lean_ctor_get(v___x_3068_, 8);
v_closed_3078_ = lean_ctor_get_uint8(v___x_3068_, sizeof(void*)*10);
v_pos_3079_ = lean_ctor_get(v___x_3068_, 9);
lean_inc_ref(v_producers_3069_);
v___x_3080_ = l_Std_Queue_dequeue_x3f___redArg(v_producers_3069_);
if (lean_obj_tag(v___x_3080_) == 1)
{
lean_object* v___x_3082_; uint8_t v_isShared_3083_; uint8_t v_isSharedCheck_3092_; 
lean_inc(v_pos_3079_);
lean_inc(v_nextId_3077_);
lean_inc(v_receivers_3076_);
lean_inc(v_read_3075_);
lean_inc(v_write_3074_);
lean_inc_ref(v_buffer_3073_);
lean_inc(v_size_3072_);
lean_inc(v_capacity_3071_);
lean_inc_ref(v_waiters_3070_);
v_isSharedCheck_3092_ = !lean_is_exclusive(v___x_3068_);
if (v_isSharedCheck_3092_ == 0)
{
lean_object* v_unused_3093_; lean_object* v_unused_3094_; lean_object* v_unused_3095_; lean_object* v_unused_3096_; lean_object* v_unused_3097_; lean_object* v_unused_3098_; lean_object* v_unused_3099_; lean_object* v_unused_3100_; lean_object* v_unused_3101_; lean_object* v_unused_3102_; 
v_unused_3093_ = lean_ctor_get(v___x_3068_, 9);
lean_dec(v_unused_3093_);
v_unused_3094_ = lean_ctor_get(v___x_3068_, 8);
lean_dec(v_unused_3094_);
v_unused_3095_ = lean_ctor_get(v___x_3068_, 7);
lean_dec(v_unused_3095_);
v_unused_3096_ = lean_ctor_get(v___x_3068_, 6);
lean_dec(v_unused_3096_);
v_unused_3097_ = lean_ctor_get(v___x_3068_, 5);
lean_dec(v_unused_3097_);
v_unused_3098_ = lean_ctor_get(v___x_3068_, 4);
lean_dec(v_unused_3098_);
v_unused_3099_ = lean_ctor_get(v___x_3068_, 3);
lean_dec(v_unused_3099_);
v_unused_3100_ = lean_ctor_get(v___x_3068_, 2);
lean_dec(v_unused_3100_);
v_unused_3101_ = lean_ctor_get(v___x_3068_, 1);
lean_dec(v_unused_3101_);
v_unused_3102_ = lean_ctor_get(v___x_3068_, 0);
lean_dec(v_unused_3102_);
v___x_3082_ = v___x_3068_;
v_isShared_3083_ = v_isSharedCheck_3092_;
goto v_resetjp_3081_;
}
else
{
lean_dec(v___x_3068_);
v___x_3082_ = lean_box(0);
v_isShared_3083_ = v_isSharedCheck_3092_;
goto v_resetjp_3081_;
}
v_resetjp_3081_:
{
lean_object* v_val_3084_; lean_object* v_fst_3085_; lean_object* v_snd_3086_; lean_object* v___x_3087_; lean_object* v___x_3088_; lean_object* v___x_3090_; 
v_val_3084_ = lean_ctor_get(v___x_3080_, 0);
lean_inc(v_val_3084_);
lean_dec_ref_known(v___x_3080_, 1);
v_fst_3085_ = lean_ctor_get(v_val_3084_, 0);
lean_inc(v_fst_3085_);
v_snd_3086_ = lean_ctor_get(v_val_3084_, 1);
lean_inc(v_snd_3086_);
lean_dec(v_val_3084_);
v___x_3087_ = lean_box(v___x_3057_);
v___x_3088_ = lean_io_promise_resolve(v___x_3087_, v_fst_3085_);
lean_dec(v_fst_3085_);
if (v_isShared_3083_ == 0)
{
lean_ctor_set(v___x_3082_, 0, v_snd_3086_);
v___x_3090_ = v___x_3082_;
goto v_reusejp_3089_;
}
else
{
lean_object* v_reuseFailAlloc_3091_; 
v_reuseFailAlloc_3091_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_3091_, 0, v_snd_3086_);
lean_ctor_set(v_reuseFailAlloc_3091_, 1, v_waiters_3070_);
lean_ctor_set(v_reuseFailAlloc_3091_, 2, v_capacity_3071_);
lean_ctor_set(v_reuseFailAlloc_3091_, 3, v_size_3072_);
lean_ctor_set(v_reuseFailAlloc_3091_, 4, v_buffer_3073_);
lean_ctor_set(v_reuseFailAlloc_3091_, 5, v_write_3074_);
lean_ctor_set(v_reuseFailAlloc_3091_, 6, v_read_3075_);
lean_ctor_set(v_reuseFailAlloc_3091_, 7, v_receivers_3076_);
lean_ctor_set(v_reuseFailAlloc_3091_, 8, v_nextId_3077_);
lean_ctor_set(v_reuseFailAlloc_3091_, 9, v_pos_3079_);
lean_ctor_set_uint8(v_reuseFailAlloc_3091_, sizeof(void*)*10, v_closed_3078_);
v___x_3090_ = v_reuseFailAlloc_3091_;
goto v_reusejp_3089_;
}
v_reusejp_3089_:
{
v_st_3064_ = v___x_3090_;
v___y_3065_ = v_a_3052_;
goto v___jp_3063_;
}
}
}
else
{
lean_dec(v___x_3080_);
v_st_3064_ = v___x_3068_;
v___y_3065_ = v_a_3052_;
goto v___jp_3063_;
}
}
}
else
{
lean_object* v___x_3103_; 
lean_dec(v_snd_3062_);
lean_dec(v_fst_3061_);
lean_dec(v___x_3054_);
v___x_3103_ = lean_box(0);
return v___x_3103_;
}
v___jp_3063_:
{
lean_object* v___x_3066_; 
v___x_3066_ = lean_st_ref_swap(v___y_3065_, v_st_3064_);
lean_dec(v___x_3066_);
return v_fst_3061_;
}
}
else
{
lean_object* v___x_3104_; 
lean_dec(v___x_3054_);
v___x_3104_ = lean_box(0);
return v___x_3104_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0___redArg___boxed(lean_object* v_next_3105_, lean_object* v_a_3106_, lean_object* v___y_3107_){
_start:
{
lean_object* v_res_3108_; 
v_res_3108_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0___redArg(v_next_3105_, v_a_3106_);
lean_dec(v_a_3106_);
lean_dec(v_next_3105_);
return v_res_3108_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0___redArg(lean_object* v_receiverId_3109_, lean_object* v_a_3110_){
_start:
{
lean_object* v___x_3112_; lean_object* v_receivers_3113_; lean_object* v___x_3114_; 
v___x_3112_ = lean_st_ref_get(v_a_3110_);
v_receivers_3113_ = lean_ctor_get(v___x_3112_, 7);
lean_inc(v_receivers_3113_);
lean_dec(v___x_3112_);
v___x_3114_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(v_receivers_3113_, v_receiverId_3109_);
if (lean_obj_tag(v___x_3114_) == 1)
{
lean_object* v_val_3115_; lean_object* v___x_3116_; 
v_val_3115_ = lean_ctor_get(v___x_3114_, 0);
lean_inc(v_val_3115_);
lean_dec_ref_known(v___x_3114_, 1);
v___x_3116_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0___redArg(v_val_3115_, v_a_3110_);
lean_dec(v_val_3115_);
if (lean_obj_tag(v___x_3116_) == 1)
{
lean_object* v___x_3117_; lean_object* v_producers_3118_; lean_object* v_waiters_3119_; lean_object* v_capacity_3120_; lean_object* v_size_3121_; lean_object* v_buffer_3122_; lean_object* v_write_3123_; lean_object* v_read_3124_; lean_object* v_nextId_3125_; uint8_t v_closed_3126_; lean_object* v_pos_3127_; lean_object* v___x_3129_; uint8_t v_isShared_3130_; uint8_t v_isSharedCheck_3136_; 
v___x_3117_ = lean_st_ref_take(v_a_3110_);
v_producers_3118_ = lean_ctor_get(v___x_3117_, 0);
v_waiters_3119_ = lean_ctor_get(v___x_3117_, 1);
v_capacity_3120_ = lean_ctor_get(v___x_3117_, 2);
v_size_3121_ = lean_ctor_get(v___x_3117_, 3);
v_buffer_3122_ = lean_ctor_get(v___x_3117_, 4);
v_write_3123_ = lean_ctor_get(v___x_3117_, 5);
v_read_3124_ = lean_ctor_get(v___x_3117_, 6);
v_nextId_3125_ = lean_ctor_get(v___x_3117_, 8);
v_closed_3126_ = lean_ctor_get_uint8(v___x_3117_, sizeof(void*)*10);
v_pos_3127_ = lean_ctor_get(v___x_3117_, 9);
v_isSharedCheck_3136_ = !lean_is_exclusive(v___x_3117_);
if (v_isSharedCheck_3136_ == 0)
{
lean_object* v_unused_3137_; 
v_unused_3137_ = lean_ctor_get(v___x_3117_, 7);
lean_dec(v_unused_3137_);
v___x_3129_ = v___x_3117_;
v_isShared_3130_ = v_isSharedCheck_3136_;
goto v_resetjp_3128_;
}
else
{
lean_inc(v_pos_3127_);
lean_inc(v_nextId_3125_);
lean_inc(v_read_3124_);
lean_inc(v_write_3123_);
lean_inc(v_buffer_3122_);
lean_inc(v_size_3121_);
lean_inc(v_capacity_3120_);
lean_inc(v_waiters_3119_);
lean_inc(v_producers_3118_);
lean_dec(v___x_3117_);
v___x_3129_ = lean_box(0);
v_isShared_3130_ = v_isSharedCheck_3136_;
goto v_resetjp_3128_;
}
v_resetjp_3128_:
{
lean_object* v___x_3131_; lean_object* v___x_3133_; 
v___x_3131_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__1(v_receiverId_3109_, v_receivers_3113_);
if (v_isShared_3130_ == 0)
{
lean_ctor_set(v___x_3129_, 7, v___x_3131_);
v___x_3133_ = v___x_3129_;
goto v_reusejp_3132_;
}
else
{
lean_object* v_reuseFailAlloc_3135_; 
v_reuseFailAlloc_3135_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_3135_, 0, v_producers_3118_);
lean_ctor_set(v_reuseFailAlloc_3135_, 1, v_waiters_3119_);
lean_ctor_set(v_reuseFailAlloc_3135_, 2, v_capacity_3120_);
lean_ctor_set(v_reuseFailAlloc_3135_, 3, v_size_3121_);
lean_ctor_set(v_reuseFailAlloc_3135_, 4, v_buffer_3122_);
lean_ctor_set(v_reuseFailAlloc_3135_, 5, v_write_3123_);
lean_ctor_set(v_reuseFailAlloc_3135_, 6, v_read_3124_);
lean_ctor_set(v_reuseFailAlloc_3135_, 7, v___x_3131_);
lean_ctor_set(v_reuseFailAlloc_3135_, 8, v_nextId_3125_);
lean_ctor_set(v_reuseFailAlloc_3135_, 9, v_pos_3127_);
lean_ctor_set_uint8(v_reuseFailAlloc_3135_, sizeof(void*)*10, v_closed_3126_);
v___x_3133_ = v_reuseFailAlloc_3135_;
goto v_reusejp_3132_;
}
v_reusejp_3132_:
{
lean_object* v___x_3134_; 
v___x_3134_ = lean_st_ref_put(v_a_3110_, v___x_3133_);
return v___x_3116_;
}
}
}
else
{
lean_object* v___x_3138_; 
lean_dec(v___x_3116_);
lean_dec(v_receivers_3113_);
lean_dec(v_receiverId_3109_);
v___x_3138_ = lean_box(0);
return v___x_3138_;
}
}
else
{
lean_object* v___x_3139_; 
lean_dec(v___x_3114_);
lean_dec(v_receivers_3113_);
lean_dec(v_receiverId_3109_);
v___x_3139_ = lean_box(0);
return v___x_3139_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0___redArg___boxed(lean_object* v_receiverId_3140_, lean_object* v_a_3141_, lean_object* v___y_3142_){
_start:
{
lean_object* v_res_3143_; 
v_res_3143_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0___redArg(v_receiverId_3140_, v_a_3141_);
lean_dec(v_a_3141_);
return v_res_3143_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg___lam__0(lean_object* v_id_3144_, lean_object* v___y_3145_){
_start:
{
lean_object* v___x_3147_; 
v___x_3147_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0___redArg(v_id_3144_, v___y_3145_);
return v___x_3147_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg___lam__0___boxed(lean_object* v_id_3148_, lean_object* v___y_3149_, lean_object* v___y_3150_){
_start:
{
lean_object* v_res_3151_; 
v_res_3151_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg___lam__0(v_id_3148_, v___y_3149_);
lean_dec(v___y_3149_);
return v_res_3151_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg(lean_object* v_ch_3152_){
_start:
{
lean_object* v_state_3154_; lean_object* v_id_3155_; lean_object* v___f_3156_; lean_object* v___x_3157_; 
v_state_3154_ = lean_ctor_get(v_ch_3152_, 0);
lean_inc_ref(v_state_3154_);
v_id_3155_ = lean_ctor_get(v_ch_3152_, 1);
lean_inc(v_id_3155_);
lean_dec_ref(v_ch_3152_);
v___f_3156_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3156_, 0, v_id_3155_);
v___x_3157_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0___redArg(v_state_3154_, v___f_3156_);
return v___x_3157_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg___boxed(lean_object* v_ch_3158_, lean_object* v_a_3159_){
_start:
{
lean_object* v_res_3160_; 
v_res_3160_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg(v_ch_3158_);
return v_res_3160_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv(lean_object* v_00_u03b1_3161_, lean_object* v_ch_3162_){
_start:
{
lean_object* v___x_3164_; 
v___x_3164_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg(v_ch_3162_);
return v___x_3164_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___boxed(lean_object* v_00_u03b1_3165_, lean_object* v_ch_3166_, lean_object* v_a_3167_){
_start:
{
lean_object* v_res_3168_; 
v_res_3168_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv(v_00_u03b1_3165_, v_ch_3166_);
return v_res_3168_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0(lean_object* v_00_u03b1_3169_, lean_object* v_receiverId_3170_, lean_object* v_a_3171_){
_start:
{
lean_object* v___x_3173_; 
v___x_3173_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0___redArg(v_receiverId_3170_, v_a_3171_);
return v___x_3173_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0___boxed(lean_object* v_00_u03b1_3174_, lean_object* v_receiverId_3175_, lean_object* v_a_3176_, lean_object* v___y_3177_){
_start:
{
lean_object* v_res_3178_; 
v_res_3178_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0(v_00_u03b1_3174_, v_receiverId_3175_, v_a_3176_);
lean_dec(v_a_3176_);
return v_res_3178_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3179_, lean_object* v_a_3180_){
_start:
{
uint8_t v___x_3182_; 
v___x_3182_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__1___redArg(v_a_3180_);
return v___x_3182_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_3183_, lean_object* v_a_3184_, lean_object* v___y_3185_){
_start:
{
uint8_t v_res_3186_; lean_object* v_r_3187_; 
v_res_3186_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__1(v_00_u03b1_3183_, v_a_3184_);
lean_dec(v_a_3184_);
v_r_3187_ = lean_box(v_res_3186_);
return v_r_3187_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3188_, lean_object* v_place_3189_, lean_object* v_a_3190_){
_start:
{
lean_object* v___x_3192_; 
v___x_3192_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__2___redArg(v_place_3189_, v_a_3190_);
return v___x_3192_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3193_, lean_object* v_place_3194_, lean_object* v_a_3195_, lean_object* v___y_3196_){
_start:
{
lean_object* v_res_3197_; 
v_res_3197_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__2(v_00_u03b1_3193_, v_place_3194_, v_a_3195_);
lean_dec(v_a_3195_);
lean_dec(v_place_3194_);
return v_res_3197_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__3(lean_object* v_00_u03b1_3198_, lean_object* v_slot_3199_, lean_object* v_next_3200_, lean_object* v_a_3201_){
_start:
{
lean_object* v___x_3203_; 
v___x_3203_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__3___redArg(v_slot_3199_, v_next_3200_);
return v___x_3203_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__3___boxed(lean_object* v_00_u03b1_3204_, lean_object* v_slot_3205_, lean_object* v_next_3206_, lean_object* v_a_3207_, lean_object* v___y_3208_){
_start:
{
lean_object* v_res_3209_; 
v_res_3209_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__3(v_00_u03b1_3204_, v_slot_3205_, v_next_3206_, v_a_3207_);
lean_dec(v_a_3207_);
lean_dec(v_next_3206_);
lean_dec(v_slot_3205_);
return v_res_3209_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0(lean_object* v_00_u03b1_3210_, lean_object* v_next_3211_, lean_object* v_a_3212_){
_start:
{
lean_object* v___x_3214_; 
v___x_3214_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0___redArg(v_next_3211_, v_a_3212_);
return v___x_3214_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0___boxed(lean_object* v_00_u03b1_3215_, lean_object* v_next_3216_, lean_object* v_a_3217_, lean_object* v___y_3218_){
_start:
{
lean_object* v_res_3219_; 
v_res_3219_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0(v_00_u03b1_3215_, v_next_3216_, v_a_3217_);
lean_dec(v_a_3217_);
lean_dec(v_next_3216_);
return v_res_3219_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv_spec__0___redArg(lean_object* v_k_3220_, lean_object* v_t_3221_){
_start:
{
if (!lean_is_scalar(v_t_3221_))
{
lean_object* v_k_3222_; lean_object* v_l_3223_; lean_object* v_r_3224_; uint8_t v___x_3225_; 
v_k_3222_ = lean_ctor_get(v_t_3221_, 1);
v_l_3223_ = lean_ctor_get(v_t_3221_, 3);
v_r_3224_ = lean_ctor_get(v_t_3221_, 4);
v___x_3225_ = lean_nat_dec_lt(v_k_3220_, v_k_3222_);
if (v___x_3225_ == 0)
{
uint8_t v___x_3226_; 
v___x_3226_ = lean_nat_dec_eq(v_k_3220_, v_k_3222_);
if (v___x_3226_ == 0)
{
v_t_3221_ = v_r_3224_;
goto _start;
}
else
{
return v___x_3226_;
}
}
else
{
v_t_3221_ = v_l_3223_;
goto _start;
}
}
else
{
uint8_t v___x_3229_; 
v___x_3229_ = 0;
return v___x_3229_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv_spec__0___redArg___boxed(lean_object* v_k_3230_, lean_object* v_t_3231_){
_start:
{
uint8_t v_res_3232_; lean_object* v_r_3233_; 
v_res_3232_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv_spec__0___redArg(v_k_3230_, v_t_3231_);
lean_dec(v_t_3231_);
lean_dec(v_k_3230_);
v_r_3233_ = lean_box(v_res_3232_);
return v_r_3233_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___closed__0(void){
_start:
{
lean_object* v___x_3234_; lean_object* v___x_3235_; 
v___x_3234_ = lean_box(0);
v___x_3235_ = lean_task_pure(v___x_3234_);
return v___x_3235_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1(lean_object* v_id_3236_, lean_object* v___f_3237_, lean_object* v___y_3238_){
_start:
{
lean_object* v___x_3240_; lean_object* v_receivers_3241_; uint8_t v___x_3242_; 
v___x_3240_ = lean_st_ref_get(v___y_3238_);
v_receivers_3241_ = lean_ctor_get(v___x_3240_, 7);
lean_inc(v_receivers_3241_);
lean_dec(v___x_3240_);
v___x_3242_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv_spec__0___redArg(v_id_3236_, v_receivers_3241_);
lean_dec(v_receivers_3241_);
if (v___x_3242_ == 0)
{
lean_object* v___x_3243_; 
lean_dec_ref(v___f_3237_);
lean_dec(v_id_3236_);
v___x_3243_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___closed__0, &l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___closed__0_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___closed__0);
return v___x_3243_;
}
else
{
lean_object* v___x_3244_; 
lean_inc(v_id_3236_);
v___x_3244_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0___redArg(v_id_3236_, v___y_3238_);
if (lean_obj_tag(v___x_3244_) == 1)
{
lean_object* v___x_3245_; 
lean_dec_ref(v___f_3237_);
lean_dec(v_id_3236_);
v___x_3245_ = lean_task_pure(v___x_3244_);
return v___x_3245_;
}
else
{
lean_object* v___x_3246_; uint8_t v_closed_3247_; 
lean_dec(v___x_3244_);
v___x_3246_ = lean_st_ref_get(v___y_3238_);
v_closed_3247_ = lean_ctor_get_uint8(v___x_3246_, sizeof(void*)*10);
lean_dec(v___x_3246_);
if (v_closed_3247_ == 0)
{
lean_object* v___x_3248_; lean_object* v___x_3249_; lean_object* v_producers_3250_; lean_object* v_waiters_3251_; lean_object* v_capacity_3252_; lean_object* v_size_3253_; lean_object* v_buffer_3254_; lean_object* v_write_3255_; lean_object* v_read_3256_; lean_object* v_receivers_3257_; lean_object* v_nextId_3258_; uint8_t v_closed_3259_; lean_object* v_pos_3260_; lean_object* v___x_3262_; uint8_t v_isShared_3263_; uint8_t v_isSharedCheck_3274_; 
v___x_3248_ = lean_io_promise_new();
v___x_3249_ = lean_st_ref_take(v___y_3238_);
v_producers_3250_ = lean_ctor_get(v___x_3249_, 0);
v_waiters_3251_ = lean_ctor_get(v___x_3249_, 1);
v_capacity_3252_ = lean_ctor_get(v___x_3249_, 2);
v_size_3253_ = lean_ctor_get(v___x_3249_, 3);
v_buffer_3254_ = lean_ctor_get(v___x_3249_, 4);
v_write_3255_ = lean_ctor_get(v___x_3249_, 5);
v_read_3256_ = lean_ctor_get(v___x_3249_, 6);
v_receivers_3257_ = lean_ctor_get(v___x_3249_, 7);
v_nextId_3258_ = lean_ctor_get(v___x_3249_, 8);
v_closed_3259_ = lean_ctor_get_uint8(v___x_3249_, sizeof(void*)*10);
v_pos_3260_ = lean_ctor_get(v___x_3249_, 9);
v_isSharedCheck_3274_ = !lean_is_exclusive(v___x_3249_);
if (v_isSharedCheck_3274_ == 0)
{
v___x_3262_ = v___x_3249_;
v_isShared_3263_ = v_isSharedCheck_3274_;
goto v_resetjp_3261_;
}
else
{
lean_inc(v_pos_3260_);
lean_inc(v_nextId_3258_);
lean_inc(v_receivers_3257_);
lean_inc(v_read_3256_);
lean_inc(v_write_3255_);
lean_inc(v_buffer_3254_);
lean_inc(v_size_3253_);
lean_inc(v_capacity_3252_);
lean_inc(v_waiters_3251_);
lean_inc(v_producers_3250_);
lean_dec(v___x_3249_);
v___x_3262_ = lean_box(0);
v_isShared_3263_ = v_isSharedCheck_3274_;
goto v_resetjp_3261_;
}
v_resetjp_3261_:
{
lean_object* v___x_3264_; lean_object* v___x_3265_; lean_object* v___x_3266_; lean_object* v___x_3268_; 
v___x_3264_ = lean_box(0);
lean_inc(v___x_3248_);
v___x_3265_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3265_, 0, v___x_3248_);
lean_ctor_set(v___x_3265_, 1, v___x_3264_);
lean_ctor_set(v___x_3265_, 2, v_id_3236_);
v___x_3266_ = l_Std_Queue_enqueue___redArg(v___x_3265_, v_waiters_3251_);
if (v_isShared_3263_ == 0)
{
lean_ctor_set(v___x_3262_, 1, v___x_3266_);
v___x_3268_ = v___x_3262_;
goto v_reusejp_3267_;
}
else
{
lean_object* v_reuseFailAlloc_3273_; 
v_reuseFailAlloc_3273_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_3273_, 0, v_producers_3250_);
lean_ctor_set(v_reuseFailAlloc_3273_, 1, v___x_3266_);
lean_ctor_set(v_reuseFailAlloc_3273_, 2, v_capacity_3252_);
lean_ctor_set(v_reuseFailAlloc_3273_, 3, v_size_3253_);
lean_ctor_set(v_reuseFailAlloc_3273_, 4, v_buffer_3254_);
lean_ctor_set(v_reuseFailAlloc_3273_, 5, v_write_3255_);
lean_ctor_set(v_reuseFailAlloc_3273_, 6, v_read_3256_);
lean_ctor_set(v_reuseFailAlloc_3273_, 7, v_receivers_3257_);
lean_ctor_set(v_reuseFailAlloc_3273_, 8, v_nextId_3258_);
lean_ctor_set(v_reuseFailAlloc_3273_, 9, v_pos_3260_);
lean_ctor_set_uint8(v_reuseFailAlloc_3273_, sizeof(void*)*10, v_closed_3259_);
v___x_3268_ = v_reuseFailAlloc_3273_;
goto v_reusejp_3267_;
}
v_reusejp_3267_:
{
lean_object* v___x_3269_; lean_object* v___x_3270_; lean_object* v___x_3271_; lean_object* v___x_3272_; 
v___x_3269_ = lean_st_ref_put(v___y_3238_, v___x_3268_);
v___x_3270_ = lean_io_promise_result_opt(v___x_3248_);
lean_dec(v___x_3248_);
v___x_3271_ = lean_unsigned_to_nat(0u);
v___x_3272_ = lean_io_bind_task(v___x_3270_, v___f_3237_, v___x_3271_, v_closed_3247_);
return v___x_3272_;
}
}
}
else
{
lean_object* v___x_3275_; 
lean_dec_ref(v___f_3237_);
lean_dec(v_id_3236_);
v___x_3275_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___closed__0, &l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___closed__0_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___closed__0);
return v___x_3275_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___boxed(lean_object* v_id_3276_, lean_object* v___f_3277_, lean_object* v___y_3278_, lean_object* v___y_3279_){
_start:
{
lean_object* v_res_3280_; 
v_res_3280_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1(v_id_3276_, v___f_3277_, v___y_3278_);
lean_dec(v___y_3278_);
return v_res_3280_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__0(lean_object* v_ch_3281_, lean_object* v_res_3282_){
_start:
{
if (!lean_is_scalar(v_res_3282_))
{
lean_object* v_val_3286_; uint8_t v___x_3287_; 
v_val_3286_ = lean_ctor_get(v_res_3282_, 0);
v___x_3287_ = lean_unbox(v_val_3286_);
if (v___x_3287_ == 0)
{
lean_dec_ref(v_ch_3281_);
goto v___jp_3284_;
}
else
{
lean_object* v___x_3288_; 
v___x_3288_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg(v_ch_3281_);
return v___x_3288_;
}
}
else
{
lean_dec_ref(v_ch_3281_);
goto v___jp_3284_;
}
v___jp_3284_:
{
lean_object* v___x_3285_; 
v___x_3285_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___closed__0, &l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___closed__0_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___closed__0);
return v___x_3285_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__0___boxed(lean_object* v_ch_3289_, lean_object* v_res_3290_, lean_object* v___y_3291_){
_start:
{
lean_object* v_res_3292_; 
v_res_3292_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__0(v_ch_3289_, v_res_3290_);
lean_dec(v_res_3290_);
return v_res_3292_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg(lean_object* v_ch_3293_){
_start:
{
lean_object* v_state_3295_; lean_object* v_id_3296_; lean_object* v___f_3297_; lean_object* v___f_3298_; lean_object* v___x_3299_; 
v_state_3295_ = lean_ctor_get(v_ch_3293_, 0);
lean_inc_ref(v_state_3295_);
v_id_3296_ = lean_ctor_get(v_ch_3293_, 1);
lean_inc(v_id_3296_);
v___f_3297_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3297_, 0, v_ch_3293_);
v___f_3298_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_3298_, 0, v_id_3296_);
lean_closure_set(v___f_3298_, 1, v___f_3297_);
v___x_3299_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0___redArg(v_state_3295_, v___f_3298_);
return v___x_3299_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___boxed(lean_object* v_ch_3300_, lean_object* v_a_3301_){
_start:
{
lean_object* v_res_3302_; 
v_res_3302_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg(v_ch_3300_);
return v_res_3302_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv(lean_object* v_00_u03b1_3303_, lean_object* v_ch_3304_){
_start:
{
lean_object* v___x_3306_; 
v___x_3306_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg(v_ch_3304_);
return v___x_3306_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___boxed(lean_object* v_00_u03b1_3307_, lean_object* v_ch_3308_, lean_object* v_a_3309_){
_start:
{
lean_object* v_res_3310_; 
v_res_3310_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv(v_00_u03b1_3307_, v_ch_3308_);
return v_res_3310_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv_spec__0(lean_object* v_00_u03b2_3311_, lean_object* v_k_3312_, lean_object* v_t_3313_){
_start:
{
uint8_t v___x_3314_; 
v___x_3314_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv_spec__0___redArg(v_k_3312_, v_t_3313_);
return v___x_3314_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv_spec__0___boxed(lean_object* v_00_u03b2_3315_, lean_object* v_k_3316_, lean_object* v_t_3317_){
_start:
{
uint8_t v_res_3318_; lean_object* v_r_3319_; 
v_res_3318_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv_spec__0(v_00_u03b2_3315_, v_k_3316_, v_t_3317_);
lean_dec(v_t_3317_);
lean_dec(v_k_3316_);
v_r_3319_ = lean_box(v_res_3318_);
return v_r_3319_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_3320_; lean_object* v___x_3321_; 
v___x_3320_ = lean_box(0);
v___x_3321_ = lean_task_pure(v___x_3320_);
return v___x_3321_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___lam__0(lean_object* v_f_3322_, lean_object* v_ch_3323_, lean_object* v_prio_3324_, lean_object* v_x_3325_){
_start:
{
if (!lean_is_scalar(v_x_3325_))
{
lean_object* v_val_3328_; lean_object* v___x_3329_; lean_object* v___x_3330_; 
v_val_3328_ = lean_ctor_get(v_x_3325_, 0);
lean_inc(v_val_3328_);
lean_dec_ref_known(v_x_3325_, 1);
lean_inc_ref(v_f_3322_);
v___x_3329_ = lean_apply_2(v_f_3322_, v_val_3328_, lean_box(0));
v___x_3330_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg(v_f_3322_, v_ch_3323_, v_prio_3324_);
return v___x_3330_;
}
else
{
lean_object* v___x_3327_; 
lean_dec(v_prio_3324_);
lean_dec_ref(v_ch_3323_);
lean_dec_ref(v_f_3322_);
v___x_3327_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___lam__0___closed__0, &l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___lam__0___closed__0_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___lam__0___closed__0);
return v___x_3327_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___lam__0___boxed(lean_object* v_f_3331_, lean_object* v_ch_3332_, lean_object* v_prio_3333_, lean_object* v_x_3334_, lean_object* v___y_3335_){
_start:
{
lean_object* v_res_3336_; 
v_res_3336_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___lam__0(v_f_3331_, v_ch_3332_, v_prio_3333_, v_x_3334_);
return v_res_3336_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg(lean_object* v_f_3337_, lean_object* v_ch_3338_, lean_object* v_prio_3339_){
_start:
{
lean_object* v___f_3341_; lean_object* v___x_3342_; uint8_t v___x_3343_; lean_object* v___x_3344_; 
lean_inc(v_prio_3339_);
lean_inc_ref(v_ch_3338_);
v___f_3341_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_3341_, 0, v_f_3337_);
lean_closure_set(v___f_3341_, 1, v_ch_3338_);
lean_closure_set(v___f_3341_, 2, v_prio_3339_);
v___x_3342_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg(v_ch_3338_);
v___x_3343_ = 0;
v___x_3344_ = lean_io_bind_task(v___x_3342_, v___f_3341_, v_prio_3339_, v___x_3343_);
return v___x_3344_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___boxed(lean_object* v_f_3345_, lean_object* v_ch_3346_, lean_object* v_prio_3347_, lean_object* v_a_3348_){
_start:
{
lean_object* v_res_3349_; 
v_res_3349_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg(v_f_3345_, v_ch_3346_, v_prio_3347_);
return v_res_3349_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync(lean_object* v_00_u03b1_3350_, lean_object* v_f_3351_, lean_object* v_ch_3352_, lean_object* v_prio_3353_){
_start:
{
lean_object* v___x_3355_; 
v___x_3355_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg(v_f_3351_, v_ch_3352_, v_prio_3353_);
return v___x_3355_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___boxed(lean_object* v_00_u03b1_3356_, lean_object* v_f_3357_, lean_object* v_ch_3358_, lean_object* v_prio_3359_, lean_object* v_a_3360_){
_start:
{
lean_object* v_res_3361_; 
v_res_3361_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync(v_00_u03b1_3356_, v_f_3357_, v_ch_3358_, v_prio_3359_);
return v_res_3361_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__1(lean_object* v_toApplicative_3362_, lean_object* v_val_3363_, lean_object* v_a_3364_){
_start:
{
lean_object* v_pos_3365_; lean_object* v_toPure_3366_; uint8_t v___x_3367_; lean_object* v___x_3368_; lean_object* v___x_3369_; 
v_pos_3365_ = lean_ctor_get(v_a_3364_, 1);
v_toPure_3366_ = lean_ctor_get(v_toApplicative_3362_, 1);
lean_inc(v_toPure_3366_);
lean_dec_ref(v_toApplicative_3362_);
v___x_3367_ = lean_nat_dec_eq(v_pos_3365_, v_val_3363_);
v___x_3368_ = lean_box(v___x_3367_);
v___x_3369_ = lean_apply_2(v_toPure_3366_, lean_box(0), v___x_3368_);
return v___x_3369_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__1___boxed(lean_object* v_toApplicative_3370_, lean_object* v_val_3371_, lean_object* v_a_3372_){
_start:
{
lean_object* v_res_3373_; 
v_res_3373_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__1(v_toApplicative_3370_, v_val_3371_, v_a_3372_);
lean_dec_ref(v_a_3372_);
lean_dec(v_val_3371_);
return v_res_3373_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__0(lean_object* v_inst_3374_, lean_object* v_toBind_3375_, lean_object* v___f_3376_, lean_object* v_a_3377_){
_start:
{
lean_object* v___x_3378_; lean_object* v___x_3379_; lean_object* v___x_3380_; 
v___x_3378_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_3378_, 0, lean_box(0));
lean_closure_set(v___x_3378_, 1, lean_box(0));
lean_closure_set(v___x_3378_, 2, v_a_3377_);
v___x_3379_ = lean_apply_2(v_inst_3374_, lean_box(0), v___x_3378_);
v___x_3380_ = lean_apply_4(v_toBind_3375_, lean_box(0), lean_box(0), v___x_3379_, v___f_3376_);
return v___x_3380_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__2(lean_object* v___f_3381_, lean_object* v_receiverId_3382_, lean_object* v_toApplicative_3383_, lean_object* v_inst_3384_, lean_object* v_toBind_3385_, lean_object* v_inst_3386_, lean_object* v_a_3387_, lean_object* v_a_3388_){
_start:
{
lean_object* v_capacity_3389_; lean_object* v_size_3390_; lean_object* v_receivers_3391_; uint8_t v_closed_3392_; uint8_t v___x_3393_; 
v_capacity_3389_ = lean_ctor_get(v_a_3388_, 2);
lean_inc(v_capacity_3389_);
v_size_3390_ = lean_ctor_get(v_a_3388_, 3);
lean_inc(v_size_3390_);
v_receivers_3391_ = lean_ctor_get(v_a_3388_, 7);
lean_inc(v_receivers_3391_);
v_closed_3392_ = lean_ctor_get_uint8(v_a_3388_, sizeof(void*)*10);
lean_dec_ref(v_a_3388_);
v___x_3393_ = 1;
if (v_closed_3392_ == 0)
{
lean_object* v___x_3394_; 
v___x_3394_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___f_3381_, v_receivers_3391_, v_receiverId_3382_);
if (lean_obj_tag(v___x_3394_) == 1)
{
lean_object* v_val_3395_; lean_object* v___x_3396_; uint8_t v___x_3397_; 
v_val_3395_ = lean_ctor_get(v___x_3394_, 0);
lean_inc(v_val_3395_);
lean_dec_ref_known(v___x_3394_, 1);
v___x_3396_ = lean_unsigned_to_nat(0u);
v___x_3397_ = lean_nat_dec_eq(v_size_3390_, v___x_3396_);
lean_dec(v_size_3390_);
if (v___x_3397_ == 0)
{
lean_object* v___f_3398_; lean_object* v___f_3399_; lean_object* v___x_3400_; lean_object* v___x_3401_; lean_object* v___x_3402_; 
lean_inc(v_val_3395_);
v___f_3398_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_3398_, 0, v_toApplicative_3383_);
lean_closure_set(v___f_3398_, 1, v_val_3395_);
lean_inc(v_toBind_3385_);
lean_inc(v_inst_3384_);
v___f_3399_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__0), 4, 3);
lean_closure_set(v___f_3399_, 0, v_inst_3384_);
lean_closure_set(v___f_3399_, 1, v_toBind_3385_);
lean_closure_set(v___f_3399_, 2, v___f_3398_);
v___x_3400_ = lean_nat_mod(v_val_3395_, v_capacity_3389_);
lean_dec(v_capacity_3389_);
lean_dec(v_val_3395_);
v___x_3401_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___redArg(v_inst_3386_, v_inst_3384_, v___x_3400_, v_a_3387_);
v___x_3402_ = lean_apply_4(v_toBind_3385_, lean_box(0), lean_box(0), v___x_3401_, v___f_3399_);
return v___x_3402_;
}
else
{
lean_object* v_toPure_3403_; lean_object* v___x_3404_; lean_object* v___x_3405_; 
lean_dec(v_val_3395_);
lean_dec(v_capacity_3389_);
lean_dec_ref(v_inst_3386_);
lean_dec(v_toBind_3385_);
lean_dec(v_inst_3384_);
v_toPure_3403_ = lean_ctor_get(v_toApplicative_3383_, 1);
lean_inc(v_toPure_3403_);
lean_dec_ref(v_toApplicative_3383_);
v___x_3404_ = lean_box(v_closed_3392_);
v___x_3405_ = lean_apply_2(v_toPure_3403_, lean_box(0), v___x_3404_);
return v___x_3405_;
}
}
else
{
lean_object* v_toPure_3406_; lean_object* v___x_3407_; lean_object* v___x_3408_; 
lean_dec(v___x_3394_);
lean_dec(v_size_3390_);
lean_dec(v_capacity_3389_);
lean_dec_ref(v_inst_3386_);
lean_dec(v_toBind_3385_);
lean_dec(v_inst_3384_);
v_toPure_3406_ = lean_ctor_get(v_toApplicative_3383_, 1);
lean_inc(v_toPure_3406_);
lean_dec_ref(v_toApplicative_3383_);
v___x_3407_ = lean_box(v___x_3393_);
v___x_3408_ = lean_apply_2(v_toPure_3406_, lean_box(0), v___x_3407_);
return v___x_3408_;
}
}
else
{
lean_object* v_toPure_3409_; lean_object* v___x_3410_; lean_object* v___x_3411_; 
lean_dec(v_receivers_3391_);
lean_dec(v_size_3390_);
lean_dec(v_capacity_3389_);
lean_dec_ref(v_inst_3386_);
lean_dec(v_toBind_3385_);
lean_dec(v_inst_3384_);
lean_dec(v_receiverId_3382_);
lean_dec_ref(v___f_3381_);
v_toPure_3409_ = lean_ctor_get(v_toApplicative_3383_, 1);
lean_inc(v_toPure_3409_);
lean_dec_ref(v_toApplicative_3383_);
v___x_3410_ = lean_box(v___x_3393_);
v___x_3411_ = lean_apply_2(v_toPure_3409_, lean_box(0), v___x_3410_);
return v___x_3411_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__2___boxed(lean_object* v___f_3412_, lean_object* v_receiverId_3413_, lean_object* v_toApplicative_3414_, lean_object* v_inst_3415_, lean_object* v_toBind_3416_, lean_object* v_inst_3417_, lean_object* v_a_3418_, lean_object* v_a_3419_){
_start:
{
lean_object* v_res_3420_; 
v_res_3420_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__2(v___f_3412_, v_receiverId_3413_, v_toApplicative_3414_, v_inst_3415_, v_toBind_3416_, v_inst_3417_, v_a_3418_, v_a_3419_);
lean_dec(v_a_3418_);
return v_res_3420_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg(lean_object* v_inst_3421_, lean_object* v_inst_3422_, lean_object* v_receiverId_3423_, lean_object* v_a_3424_){
_start:
{
lean_object* v_toApplicative_3425_; lean_object* v_toBind_3426_; lean_object* v___f_3427_; lean_object* v___f_3428_; lean_object* v___x_3429_; lean_object* v___x_3430_; lean_object* v___x_3431_; 
v_toApplicative_3425_ = lean_ctor_get(v_inst_3421_, 0);
lean_inc_ref(v_toApplicative_3425_);
v_toBind_3426_ = lean_ctor_get(v_inst_3421_, 1);
lean_inc_n(v_toBind_3426_, 2);
v___f_3427_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___closed__0));
lean_inc_n(v_a_3424_, 2);
lean_inc(v_inst_3422_);
v___f_3428_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__2___boxed), 8, 7);
lean_closure_set(v___f_3428_, 0, v___f_3427_);
lean_closure_set(v___f_3428_, 1, v_receiverId_3423_);
lean_closure_set(v___f_3428_, 2, v_toApplicative_3425_);
lean_closure_set(v___f_3428_, 3, v_inst_3422_);
lean_closure_set(v___f_3428_, 4, v_toBind_3426_);
lean_closure_set(v___f_3428_, 5, v_inst_3421_);
lean_closure_set(v___f_3428_, 6, v_a_3424_);
v___x_3429_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_3429_, 0, lean_box(0));
lean_closure_set(v___x_3429_, 1, lean_box(0));
lean_closure_set(v___x_3429_, 2, v_a_3424_);
v___x_3430_ = lean_apply_2(v_inst_3422_, lean_box(0), v___x_3429_);
v___x_3431_ = lean_apply_4(v_toBind_3426_, lean_box(0), lean_box(0), v___x_3430_, v___f_3428_);
return v___x_3431_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___boxed(lean_object* v_inst_3432_, lean_object* v_inst_3433_, lean_object* v_receiverId_3434_, lean_object* v_a_3435_){
_start:
{
lean_object* v_res_3436_; 
v_res_3436_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg(v_inst_3432_, v_inst_3433_, v_receiverId_3434_, v_a_3435_);
lean_dec(v_a_3435_);
return v_res_3436_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27(lean_object* v_m_3437_, lean_object* v_00_u03b1_3438_, lean_object* v_inst_3439_, lean_object* v_inst_3440_, lean_object* v_inst_3441_, lean_object* v_inst_3442_, lean_object* v_receiverId_3443_, lean_object* v_a_3444_){
_start:
{
lean_object* v_toApplicative_3445_; lean_object* v_toBind_3446_; lean_object* v___f_3447_; lean_object* v___f_3448_; lean_object* v___x_3449_; lean_object* v___x_3450_; lean_object* v___x_3451_; 
v_toApplicative_3445_ = lean_ctor_get(v_inst_3439_, 0);
lean_inc_ref(v_toApplicative_3445_);
v_toBind_3446_ = lean_ctor_get(v_inst_3439_, 1);
lean_inc_n(v_toBind_3446_, 2);
v___f_3447_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___closed__0));
lean_inc_n(v_a_3444_, 2);
lean_inc(v_inst_3440_);
v___f_3448_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__2___boxed), 8, 7);
lean_closure_set(v___f_3448_, 0, v___f_3447_);
lean_closure_set(v___f_3448_, 1, v_receiverId_3443_);
lean_closure_set(v___f_3448_, 2, v_toApplicative_3445_);
lean_closure_set(v___f_3448_, 3, v_inst_3440_);
lean_closure_set(v___f_3448_, 4, v_toBind_3446_);
lean_closure_set(v___f_3448_, 5, v_inst_3439_);
lean_closure_set(v___f_3448_, 6, v_a_3444_);
v___x_3449_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_3449_, 0, lean_box(0));
lean_closure_set(v___x_3449_, 1, lean_box(0));
lean_closure_set(v___x_3449_, 2, v_a_3444_);
v___x_3450_ = lean_apply_2(v_inst_3440_, lean_box(0), v___x_3449_);
v___x_3451_ = lean_apply_4(v_toBind_3446_, lean_box(0), lean_box(0), v___x_3450_, v___f_3448_);
return v___x_3451_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___boxed(lean_object* v_m_3452_, lean_object* v_00_u03b1_3453_, lean_object* v_inst_3454_, lean_object* v_inst_3455_, lean_object* v_inst_3456_, lean_object* v_inst_3457_, lean_object* v_receiverId_3458_, lean_object* v_a_3459_){
_start:
{
lean_object* v_res_3460_; 
v_res_3460_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27(v_m_3452_, v_00_u03b1_3453_, v_inst_3454_, v_inst_3455_, v_inst_3456_, v_inst_3457_, v_receiverId_3458_, v_a_3459_);
lean_dec(v_a_3459_);
lean_dec(v_inst_3457_);
lean_dec(v_inst_3456_);
return v_res_3460_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___redArg(lean_object* v_w_3463_, lean_object* v_lose_3464_){
_start:
{
lean_object* v_finished_3466_; lean_object* v_promise_3467_; lean_object* v___x_3468_; uint8_t v___y_3470_; uint8_t v___x_3478_; 
v_finished_3466_ = lean_ctor_get(v_w_3463_, 0);
v_promise_3467_ = lean_ctor_get(v_w_3463_, 1);
v___x_3468_ = lean_st_ref_take(v_finished_3466_);
v___x_3478_ = lean_unbox(v___x_3468_);
lean_dec(v___x_3468_);
if (v___x_3478_ == 0)
{
uint8_t v___x_3479_; 
v___x_3479_ = 1;
v___y_3470_ = v___x_3479_;
goto v___jp_3469_;
}
else
{
uint8_t v___x_3480_; 
v___x_3480_ = 0;
v___y_3470_ = v___x_3480_;
goto v___jp_3469_;
}
v___jp_3469_:
{
uint8_t v___x_3471_; lean_object* v___x_3472_; lean_object* v___x_3473_; 
v___x_3471_ = 1;
v___x_3472_ = lean_box(v___x_3471_);
v___x_3473_ = lean_st_ref_put(v_finished_3466_, v___x_3472_);
if (v___y_3470_ == 0)
{
lean_object* v___x_3474_; 
v___x_3474_ = lean_apply_1(v_lose_3464_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3474_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3474_);
lean_dec_ref(v___x_3474_);
return _res;
}
else
{
lean_object* v___x_3475_; lean_object* v___x_3476_; uint8_t v_tag_3477_; 
lean_dec_ref(v_lose_3464_);
v___x_3475_ = ((lean_object*)(l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___redArg___closed__0));
v___x_3476_ = lean_io_promise_resolve(v___x_3475_, v_promise_3467_);
v_tag_3477_ = 0;
struct lean_results_1 _res = {v___x_3476_, v_tag_3477_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___redArg___boxed(lean_object* v_w_3481_, lean_object* v_lose_3482_, lean_object* v___y_3483_){
_start:
{
lean_object* v_res_3484_; 
{
struct lean_results_1 _res = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___redArg(v_w_3481_, v_lose_3482_);
v_res_3484_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3484_, 0, _res.v0);
}
lean_dec_ref(v_w_3481_);
return v_res_3484_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0(lean_object* v_00_u03b1_3485_, lean_object* v_w_3486_, lean_object* v_lose_3487_){
_start:
{
return l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___redArg(v_w_3486_, v_lose_3487_);
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___boxed(lean_object* v_00_u03b1_3491_, lean_object* v_w_3492_, lean_object* v_lose_3493_, lean_object* v___y_3494_){
_start:
{
lean_object* v_res_3495_; 
{
struct lean_results_1 _res = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0(v_00_u03b1_3491_, v_w_3492_, v_lose_3493_);
v_res_3495_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3495_, 0, _res.v0);
}
lean_dec_ref(v_w_3492_);
return v_res_3495_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1___redArg(lean_object* v_receiverId_3496_, lean_object* v_a_3497_){
_start:
{
lean_object* v___x_3499_; lean_object* v_receivers_3500_; lean_object* v___x_3501_; 
v___x_3499_ = lean_st_ref_get(v_a_3497_);
v_receivers_3500_ = lean_ctor_get(v___x_3499_, 7);
lean_inc(v_receivers_3500_);
lean_dec(v___x_3499_);
v___x_3501_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(v_receivers_3500_, v_receiverId_3496_);
if (lean_obj_tag(v___x_3501_) == 1)
{
lean_object* v_val_3502_; lean_object* v___y_3503_; uint8_t v___y_3504_; 
v_val_3502_ = lean_ctor_get(v___x_3501_, 0);
lean_inc(v_val_3502_);
lean_dec_ref_known(v___x_3501_, 1);
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0___redArg(v_val_3502_, v_a_3497_);
v___y_3503_ = _res.v0;
v___y_3504_ = _res.v1;
}
lean_dec(v_val_3502_);
if (v___y_3504_ == 0)
{
if (lean_obj_tag(v___y_3503_) == 1)
{
lean_object* v___x_3505_; lean_object* v_producers_3506_; lean_object* v_waiters_3507_; lean_object* v_capacity_3508_; lean_object* v_size_3509_; lean_object* v_buffer_3510_; lean_object* v_write_3511_; lean_object* v_read_3512_; lean_object* v_nextId_3513_; uint8_t v_closed_3514_; lean_object* v_pos_3515_; lean_object* v___x_3517_; uint8_t v_isShared_3518_; uint8_t v_isSharedCheck_3525_; 
v___x_3505_ = lean_st_ref_take(v_a_3497_);
v_producers_3506_ = lean_ctor_get(v___x_3505_, 0);
v_waiters_3507_ = lean_ctor_get(v___x_3505_, 1);
v_capacity_3508_ = lean_ctor_get(v___x_3505_, 2);
v_size_3509_ = lean_ctor_get(v___x_3505_, 3);
v_buffer_3510_ = lean_ctor_get(v___x_3505_, 4);
v_write_3511_ = lean_ctor_get(v___x_3505_, 5);
v_read_3512_ = lean_ctor_get(v___x_3505_, 6);
v_nextId_3513_ = lean_ctor_get(v___x_3505_, 8);
v_closed_3514_ = lean_ctor_get_uint8(v___x_3505_, sizeof(void*)*10);
v_pos_3515_ = lean_ctor_get(v___x_3505_, 9);
v_isSharedCheck_3525_ = !lean_is_exclusive(v___x_3505_);
if (v_isSharedCheck_3525_ == 0)
{
lean_object* v_unused_3526_; 
v_unused_3526_ = lean_ctor_get(v___x_3505_, 7);
lean_dec(v_unused_3526_);
v___x_3517_ = v___x_3505_;
v_isShared_3518_ = v_isSharedCheck_3525_;
goto v_resetjp_3516_;
}
else
{
lean_inc(v_pos_3515_);
lean_inc(v_nextId_3513_);
lean_inc(v_read_3512_);
lean_inc(v_write_3511_);
lean_inc(v_buffer_3510_);
lean_inc(v_size_3509_);
lean_inc(v_capacity_3508_);
lean_inc(v_waiters_3507_);
lean_inc(v_producers_3506_);
lean_dec(v___x_3505_);
v___x_3517_ = lean_box(0);
v_isShared_3518_ = v_isSharedCheck_3525_;
goto v_resetjp_3516_;
}
v_resetjp_3516_:
{
lean_object* v___x_3519_; lean_object* v___x_3521_; 
v___x_3519_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__1(v_receiverId_3496_, v_receivers_3500_);
if (v_isShared_3518_ == 0)
{
lean_ctor_set(v___x_3517_, 7, v___x_3519_);
v___x_3521_ = v___x_3517_;
goto v_reusejp_3520_;
}
else
{
lean_object* v_reuseFailAlloc_3524_; 
v_reuseFailAlloc_3524_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_3524_, 0, v_producers_3506_);
lean_ctor_set(v_reuseFailAlloc_3524_, 1, v_waiters_3507_);
lean_ctor_set(v_reuseFailAlloc_3524_, 2, v_capacity_3508_);
lean_ctor_set(v_reuseFailAlloc_3524_, 3, v_size_3509_);
lean_ctor_set(v_reuseFailAlloc_3524_, 4, v_buffer_3510_);
lean_ctor_set(v_reuseFailAlloc_3524_, 5, v_write_3511_);
lean_ctor_set(v_reuseFailAlloc_3524_, 6, v_read_3512_);
lean_ctor_set(v_reuseFailAlloc_3524_, 7, v___x_3519_);
lean_ctor_set(v_reuseFailAlloc_3524_, 8, v_nextId_3513_);
lean_ctor_set(v_reuseFailAlloc_3524_, 9, v_pos_3515_);
lean_ctor_set_uint8(v_reuseFailAlloc_3524_, sizeof(void*)*10, v_closed_3514_);
v___x_3521_ = v_reuseFailAlloc_3524_;
goto v_reusejp_3520_;
}
v_reusejp_3520_:
{
lean_object* v___x_3522_; uint8_t v_tag_3523_; 
v___x_3522_ = lean_st_ref_put(v_a_3497_, v___x_3521_);
v_tag_3523_ = 0;
struct lean_results_1 _res = {v___y_3503_, v_tag_3523_};
return _res;
}
}
}
else
{
lean_object* v___x_3527_; uint8_t v_tag_3528_; 
lean_dec(v___y_3503_);
lean_dec(v_receivers_3500_);
lean_dec(v_receiverId_3496_);
v___x_3527_ = lean_box(0);
v_tag_3528_ = 0;
struct lean_results_1 _res = {v___x_3527_, v_tag_3528_};
return _res;
}
}
else
{
lean_dec(v_receivers_3500_);
lean_dec(v_receiverId_3496_);
struct lean_results_1 _res = {v___y_3503_, v___y_3504_};
return _res;
}
}
else
{
lean_object* v___x_3529_; uint8_t v_tag_3530_; 
lean_dec(v___x_3501_);
lean_dec(v_receivers_3500_);
lean_dec(v_receiverId_3496_);
v___x_3529_ = lean_box(0);
v_tag_3530_ = 0;
struct lean_results_1 _res = {v___x_3529_, v_tag_3530_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1___redArg___boxed(lean_object* v_receiverId_3531_, lean_object* v_a_3532_, lean_object* v___y_3533_){
_start:
{
lean_object* v_res_3534_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1___redArg(v_receiverId_3531_, v_a_3532_);
v_res_3534_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3534_, 0, _res.v0);
}
lean_dec(v_a_3532_);
return v_res_3534_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2___redArg(lean_object* v___x_3535_, lean_object* v_w_3536_, lean_object* v_lose_3537_, lean_object* v___y_3538_){
_start:
{
lean_object* v_finished_3540_; lean_object* v_promise_3541_; lean_object* v___x_3542_; uint8_t v___y_3544_; uint8_t v___x_3555_; 
v_finished_3540_ = lean_ctor_get(v_w_3536_, 0);
v_promise_3541_ = lean_ctor_get(v_w_3536_, 1);
v___x_3542_ = lean_st_ref_take(v_finished_3540_);
v___x_3555_ = lean_unbox(v___x_3542_);
lean_dec(v___x_3542_);
if (v___x_3555_ == 0)
{
uint8_t v___x_3556_; 
v___x_3556_ = 1;
v___y_3544_ = v___x_3556_;
goto v___jp_3543_;
}
else
{
uint8_t v___x_3557_; 
v___x_3557_ = 0;
v___y_3544_ = v___x_3557_;
goto v___jp_3543_;
}
v___jp_3543_:
{
uint8_t v___x_3545_; lean_object* v___x_3546_; lean_object* v___x_3547_; 
v___x_3545_ = 1;
v___x_3546_ = lean_box(v___x_3545_);
v___x_3547_ = lean_st_ref_put(v_finished_3540_, v___x_3546_);
if (v___y_3544_ == 0)
{
lean_object* v___x_3548_; 
lean_dec(v___x_3535_);
lean_inc(v___y_3538_);
v___x_3548_ = lean_apply_2(v_lose_3537_, v___y_3538_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3548_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3548_);
lean_dec_ref(v___x_3548_);
return _res;
}
else
{
lean_object* v___y_3549_; uint8_t v___y_3550_; 
lean_dec_ref(v_lose_3537_);
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1___redArg(v___x_3535_, v___y_3538_);
v___y_3549_ = _res.v0;
v___y_3550_ = _res.v1;
}
if (v___y_3550_ == 0)
{
lean_object* v___x_3551_; lean_object* v___x_3552_; uint8_t v_tag_3553_; 
v___x_3551_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3551_, 0, v___y_3549_);
v___x_3552_ = lean_io_promise_resolve(v___x_3551_, v_promise_3541_);
v_tag_3553_ = 0;
struct lean_results_1 _res = {v___x_3552_, v_tag_3553_};
return _res;
}
else
{
uint8_t v_tag_3554_; 
v_tag_3554_ = 1;
struct lean_results_1 _res = {v___y_3549_, v_tag_3554_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2___redArg___boxed(lean_object* v___x_3558_, lean_object* v_w_3559_, lean_object* v_lose_3560_, lean_object* v___y_3561_, lean_object* v___y_3562_){
_start:
{
lean_object* v_res_3563_; 
{
struct lean_results_1 _res = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2___redArg(v___x_3558_, v_w_3559_, v_lose_3560_, v___y_3561_);
v_res_3563_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3563_, 0, _res.v0);
}
lean_dec(v___y_3561_);
lean_dec_ref(v_w_3559_);
return v_res_3563_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2(lean_object* v_00_u03b1_3564_, lean_object* v___x_3565_, lean_object* v_w_3566_, lean_object* v_lose_3567_, lean_object* v___y_3568_){
_start:
{
return l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2___redArg(v___x_3565_, v_w_3566_, v_lose_3567_, v___y_3568_);
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2___boxed(lean_object* v_00_u03b1_3572_, lean_object* v___x_3573_, lean_object* v_w_3574_, lean_object* v_lose_3575_, lean_object* v___y_3576_, lean_object* v___y_3577_){
_start:
{
lean_object* v_res_3578_; 
{
struct lean_results_1 _res = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2(v_00_u03b1_3572_, v___x_3573_, v_w_3574_, v_lose_3575_, v___y_3576_);
v_res_3578_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3578_, 0, _res.v0);
}
lean_dec(v___y_3576_);
lean_dec_ref(v_w_3574_);
return v_res_3578_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__0(lean_object* v___x_3579_){
_start:
{
uint8_t v_tag_3581_; 
v_tag_3581_ = 0;
struct lean_results_1 _res = {v___x_3579_, v_tag_3581_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__0___boxed(lean_object* v___x_3582_, lean_object* v___y_3583_){
_start:
{
lean_object* v_res_3584_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__0(v___x_3582_);
v_res_3584_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3584_, 0, _res.v0);
}
return v_res_3584_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__4(lean_object* v_id_3585_, lean_object* v___f_3586_, lean_object* v___y_3587_){
_start:
{
lean_object* v___x_3589_; lean_object* v_capacity_3590_; lean_object* v_size_3591_; lean_object* v_receivers_3592_; uint8_t v_closed_3593_; uint8_t v___x_3594_; 
v___x_3589_ = lean_st_ref_get(v___y_3587_);
v_capacity_3590_ = lean_ctor_get(v___x_3589_, 2);
lean_inc(v_capacity_3590_);
v_size_3591_ = lean_ctor_get(v___x_3589_, 3);
lean_inc(v_size_3591_);
v_receivers_3592_ = lean_ctor_get(v___x_3589_, 7);
lean_inc(v_receivers_3592_);
v_closed_3593_ = lean_ctor_get_uint8(v___x_3589_, sizeof(void*)*10);
lean_dec(v___x_3589_);
v___x_3594_ = 1;
if (v_closed_3593_ == 0)
{
lean_object* v___x_3595_; 
v___x_3595_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(v_receivers_3592_, v_id_3585_);
lean_dec(v_receivers_3592_);
if (lean_obj_tag(v___x_3595_) == 1)
{
lean_object* v_val_3596_; lean_object* v___x_3597_; uint8_t v___x_3598_; 
v_val_3596_ = lean_ctor_get(v___x_3595_, 0);
lean_inc(v_val_3596_);
lean_dec_ref_known(v___x_3595_, 1);
v___x_3597_ = lean_unsigned_to_nat(0u);
v___x_3598_ = lean_nat_dec_eq(v_size_3591_, v___x_3597_);
lean_dec(v_size_3591_);
if (v___x_3598_ == 0)
{
lean_object* v___x_3599_; lean_object* v___y_3600_; uint8_t v___y_3601_; 
v___x_3599_ = lean_nat_mod(v_val_3596_, v_capacity_3590_);
lean_dec(v_capacity_3590_);
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1___redArg(v___x_3599_, v___y_3587_);
v___y_3600_ = _res.v0;
v___y_3601_ = _res.v1;
}
lean_dec(v___x_3599_);
if (v___y_3601_ == 0)
{
lean_object* v___x_3602_; lean_object* v_pos_3603_; uint8_t v___x_3604_; lean_object* v___x_3605_; lean_object* v___x_3606_; 
v___x_3602_ = lean_st_ref_get(v___y_3600_);
lean_dec(v___y_3600_);
v_pos_3603_ = lean_ctor_get(v___x_3602_, 1);
lean_inc(v_pos_3603_);
lean_dec(v___x_3602_);
v___x_3604_ = lean_nat_dec_eq(v_pos_3603_, v_val_3596_);
lean_dec(v_val_3596_);
lean_dec(v_pos_3603_);
v___x_3605_ = lean_box(v___x_3604_);
lean_inc(v___y_3587_);
v___x_3606_ = lean_apply_3(v___f_3586_, v___x_3605_, v___y_3587_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3606_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3606_);
lean_dec_ref(v___x_3606_);
return _res;
}
else
{
uint8_t v_tag_3607_; 
lean_dec(v_val_3596_);
lean_dec_ref(v___f_3586_);
v_tag_3607_ = 1;
struct lean_results_1 _res = {v___y_3600_, v_tag_3607_};
return _res;
}
}
else
{
lean_object* v___x_3608_; lean_object* v___x_3609_; 
lean_dec(v_val_3596_);
lean_dec(v_capacity_3590_);
v___x_3608_ = lean_box(v_closed_3593_);
lean_inc(v___y_3587_);
v___x_3609_ = lean_apply_3(v___f_3586_, v___x_3608_, v___y_3587_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3609_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3609_);
lean_dec_ref(v___x_3609_);
return _res;
}
}
else
{
lean_object* v___x_3610_; lean_object* v___x_3611_; 
lean_dec(v___x_3595_);
lean_dec(v_size_3591_);
lean_dec(v_capacity_3590_);
v___x_3610_ = lean_box(v___x_3594_);
lean_inc(v___y_3587_);
v___x_3611_ = lean_apply_3(v___f_3586_, v___x_3610_, v___y_3587_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3611_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3611_);
lean_dec_ref(v___x_3611_);
return _res;
}
}
else
{
lean_object* v___x_3612_; lean_object* v___x_3613_; 
lean_dec(v_receivers_3592_);
lean_dec(v_size_3591_);
lean_dec(v_capacity_3590_);
v___x_3612_ = lean_box(v___x_3594_);
lean_inc(v___y_3587_);
v___x_3613_ = lean_apply_3(v___f_3586_, v___x_3612_, v___y_3587_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3613_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3613_);
lean_dec_ref(v___x_3613_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__4___boxed(lean_object* v_id_3614_, lean_object* v___f_3615_, lean_object* v___y_3616_, lean_object* v___y_3617_){
_start:
{
lean_object* v_res_3618_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__4(v_id_3614_, v___f_3615_, v___y_3616_);
v_res_3618_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3618_, 0, _res.v0);
}
lean_dec(v___y_3616_);
lean_dec(v_id_3614_);
return v_res_3618_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__2(uint8_t v_____do__lift_3619_, lean_object* v___y_3620_){
_start:
{
lean_object* v___x_3622_; lean_object* v_producers_3623_; lean_object* v_waiters_3624_; lean_object* v_capacity_3625_; lean_object* v_size_3626_; lean_object* v_buffer_3627_; lean_object* v_write_3628_; lean_object* v_read_3629_; lean_object* v_receivers_3630_; lean_object* v_nextId_3631_; uint8_t v_closed_3632_; lean_object* v_pos_3633_; lean_object* v___x_3635_; uint8_t v_isShared_3636_; uint8_t v_isSharedCheck_3650_; 
v___x_3622_ = lean_st_ref_get(v___y_3620_);
v_producers_3623_ = lean_ctor_get(v___x_3622_, 0);
v_waiters_3624_ = lean_ctor_get(v___x_3622_, 1);
v_capacity_3625_ = lean_ctor_get(v___x_3622_, 2);
v_size_3626_ = lean_ctor_get(v___x_3622_, 3);
v_buffer_3627_ = lean_ctor_get(v___x_3622_, 4);
v_write_3628_ = lean_ctor_get(v___x_3622_, 5);
v_read_3629_ = lean_ctor_get(v___x_3622_, 6);
v_receivers_3630_ = lean_ctor_get(v___x_3622_, 7);
v_nextId_3631_ = lean_ctor_get(v___x_3622_, 8);
v_closed_3632_ = lean_ctor_get_uint8(v___x_3622_, sizeof(void*)*10);
v_pos_3633_ = lean_ctor_get(v___x_3622_, 9);
v_isSharedCheck_3650_ = !lean_is_exclusive(v___x_3622_);
if (v_isSharedCheck_3650_ == 0)
{
v___x_3635_ = v___x_3622_;
v_isShared_3636_ = v_isSharedCheck_3650_;
goto v_resetjp_3634_;
}
else
{
lean_inc(v_pos_3633_);
lean_inc(v_nextId_3631_);
lean_inc(v_receivers_3630_);
lean_inc(v_read_3629_);
lean_inc(v_write_3628_);
lean_inc(v_buffer_3627_);
lean_inc(v_size_3626_);
lean_inc(v_capacity_3625_);
lean_inc(v_waiters_3624_);
lean_inc(v_producers_3623_);
lean_dec(v___x_3622_);
v___x_3635_ = lean_box(0);
v_isShared_3636_ = v_isSharedCheck_3650_;
goto v_resetjp_3634_;
}
v_resetjp_3634_:
{
lean_object* v___x_3637_; 
v___x_3637_ = l_Std_Queue_dequeue_x3f___redArg(v_waiters_3624_);
if (lean_obj_tag(v___x_3637_) == 1)
{
lean_object* v_val_3638_; lean_object* v_fst_3639_; lean_object* v_snd_3640_; lean_object* v___x_3641_; lean_object* v___x_3643_; 
v_val_3638_ = lean_ctor_get(v___x_3637_, 0);
lean_inc(v_val_3638_);
lean_dec_ref_known(v___x_3637_, 1);
v_fst_3639_ = lean_ctor_get(v_val_3638_, 0);
lean_inc(v_fst_3639_);
v_snd_3640_ = lean_ctor_get(v_val_3638_, 1);
lean_inc(v_snd_3640_);
lean_dec(v_val_3638_);
v___x_3641_ = l___private_Std_Sync_Broadcast_0__Std_Broadcast_Consumer_resolve___redArg(v_fst_3639_, v_____do__lift_3619_);
lean_dec(v_fst_3639_);
if (v_isShared_3636_ == 0)
{
lean_ctor_set(v___x_3635_, 1, v_snd_3640_);
v___x_3643_ = v___x_3635_;
goto v_reusejp_3642_;
}
else
{
lean_object* v_reuseFailAlloc_3647_; 
v_reuseFailAlloc_3647_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_3647_, 0, v_producers_3623_);
lean_ctor_set(v_reuseFailAlloc_3647_, 1, v_snd_3640_);
lean_ctor_set(v_reuseFailAlloc_3647_, 2, v_capacity_3625_);
lean_ctor_set(v_reuseFailAlloc_3647_, 3, v_size_3626_);
lean_ctor_set(v_reuseFailAlloc_3647_, 4, v_buffer_3627_);
lean_ctor_set(v_reuseFailAlloc_3647_, 5, v_write_3628_);
lean_ctor_set(v_reuseFailAlloc_3647_, 6, v_read_3629_);
lean_ctor_set(v_reuseFailAlloc_3647_, 7, v_receivers_3630_);
lean_ctor_set(v_reuseFailAlloc_3647_, 8, v_nextId_3631_);
lean_ctor_set(v_reuseFailAlloc_3647_, 9, v_pos_3633_);
lean_ctor_set_uint8(v_reuseFailAlloc_3647_, sizeof(void*)*10, v_closed_3632_);
v___x_3643_ = v_reuseFailAlloc_3647_;
goto v_reusejp_3642_;
}
v_reusejp_3642_:
{
lean_object* v___x_3644_; lean_object* v___x_3645_; uint8_t v_tag_3646_; 
v___x_3644_ = lean_box(0);
v___x_3645_ = lean_st_ref_swap(v___y_3620_, v___x_3643_);
lean_dec(v___x_3645_);
v_tag_3646_ = 0;
struct lean_results_1 _res = {v___x_3644_, v_tag_3646_};
return _res;
}
}
else
{
lean_object* v___x_3648_; uint8_t v_tag_3649_; 
lean_dec(v___x_3637_);
lean_del_object(v___x_3635_);
lean_dec(v_pos_3633_);
lean_dec(v_nextId_3631_);
lean_dec(v_receivers_3630_);
lean_dec(v_read_3629_);
lean_dec(v_write_3628_);
lean_dec_ref(v_buffer_3627_);
lean_dec(v_size_3626_);
lean_dec(v_capacity_3625_);
lean_dec_ref(v_producers_3623_);
v___x_3648_ = lean_box(0);
v_tag_3649_ = 0;
struct lean_results_1 _res = {v___x_3648_, v_tag_3649_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__2___boxed(lean_object* v_____do__lift_3651_, lean_object* v___y_3652_, lean_object* v___y_3653_){
_start:
{
uint8_t v_____do__lift_3401__boxed_3654_; lean_object* v_res_3655_; 
v_____do__lift_3401__boxed_3654_ = lean_unbox(v_____do__lift_3651_);
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__2(v_____do__lift_3401__boxed_3654_, v___y_3652_);
v_res_3655_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3655_, 0, _res.v0);
}
lean_dec(v___y_3652_);
return v_res_3655_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__3(lean_object* v_waiter_3656_, lean_object* v_id_3657_, lean_object* v___f_3658_, uint8_t v_____do__lift_3659_, lean_object* v___y_3660_){
_start:
{
if (v_____do__lift_3659_ == 0)
{
lean_object* v___x_3662_; lean_object* v___x_3663_; lean_object* v_producers_3664_; lean_object* v_waiters_3665_; lean_object* v_capacity_3666_; lean_object* v_size_3667_; lean_object* v_buffer_3668_; lean_object* v_write_3669_; lean_object* v_read_3670_; lean_object* v_receivers_3671_; lean_object* v_nextId_3672_; uint8_t v_closed_3673_; lean_object* v_pos_3674_; lean_object* v___x_3676_; uint8_t v_isShared_3677_; uint8_t v_isSharedCheck_3689_; 
v___x_3662_ = lean_io_promise_new();
v___x_3663_ = lean_st_ref_take(v___y_3660_);
v_producers_3664_ = lean_ctor_get(v___x_3663_, 0);
v_waiters_3665_ = lean_ctor_get(v___x_3663_, 1);
v_capacity_3666_ = lean_ctor_get(v___x_3663_, 2);
v_size_3667_ = lean_ctor_get(v___x_3663_, 3);
v_buffer_3668_ = lean_ctor_get(v___x_3663_, 4);
v_write_3669_ = lean_ctor_get(v___x_3663_, 5);
v_read_3670_ = lean_ctor_get(v___x_3663_, 6);
v_receivers_3671_ = lean_ctor_get(v___x_3663_, 7);
v_nextId_3672_ = lean_ctor_get(v___x_3663_, 8);
v_closed_3673_ = lean_ctor_get_uint8(v___x_3663_, sizeof(void*)*10);
v_pos_3674_ = lean_ctor_get(v___x_3663_, 9);
v_isSharedCheck_3689_ = !lean_is_exclusive(v___x_3663_);
if (v_isSharedCheck_3689_ == 0)
{
v___x_3676_ = v___x_3663_;
v_isShared_3677_ = v_isSharedCheck_3689_;
goto v_resetjp_3675_;
}
else
{
lean_inc(v_pos_3674_);
lean_inc(v_nextId_3672_);
lean_inc(v_receivers_3671_);
lean_inc(v_read_3670_);
lean_inc(v_write_3669_);
lean_inc(v_buffer_3668_);
lean_inc(v_size_3667_);
lean_inc(v_capacity_3666_);
lean_inc(v_waiters_3665_);
lean_inc(v_producers_3664_);
lean_dec(v___x_3663_);
v___x_3676_ = lean_box(0);
v_isShared_3677_ = v_isSharedCheck_3689_;
goto v_resetjp_3675_;
}
v_resetjp_3675_:
{
lean_object* v___x_3678_; lean_object* v___x_3679_; lean_object* v___x_3680_; lean_object* v___x_3682_; 
v___x_3678_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3678_, 0, v_waiter_3656_);
lean_inc(v___x_3662_);
v___x_3679_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3679_, 0, v___x_3662_);
lean_ctor_set(v___x_3679_, 1, v___x_3678_);
lean_ctor_set(v___x_3679_, 2, v_id_3657_);
v___x_3680_ = l_Std_Queue_enqueue___redArg(v___x_3679_, v_waiters_3665_);
if (v_isShared_3677_ == 0)
{
lean_ctor_set(v___x_3676_, 1, v___x_3680_);
v___x_3682_ = v___x_3676_;
goto v_reusejp_3681_;
}
else
{
lean_object* v_reuseFailAlloc_3688_; 
v_reuseFailAlloc_3688_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_3688_, 0, v_producers_3664_);
lean_ctor_set(v_reuseFailAlloc_3688_, 1, v___x_3680_);
lean_ctor_set(v_reuseFailAlloc_3688_, 2, v_capacity_3666_);
lean_ctor_set(v_reuseFailAlloc_3688_, 3, v_size_3667_);
lean_ctor_set(v_reuseFailAlloc_3688_, 4, v_buffer_3668_);
lean_ctor_set(v_reuseFailAlloc_3688_, 5, v_write_3669_);
lean_ctor_set(v_reuseFailAlloc_3688_, 6, v_read_3670_);
lean_ctor_set(v_reuseFailAlloc_3688_, 7, v_receivers_3671_);
lean_ctor_set(v_reuseFailAlloc_3688_, 8, v_nextId_3672_);
lean_ctor_set(v_reuseFailAlloc_3688_, 9, v_pos_3674_);
lean_ctor_set_uint8(v_reuseFailAlloc_3688_, sizeof(void*)*10, v_closed_3673_);
v___x_3682_ = v_reuseFailAlloc_3688_;
goto v_reusejp_3681_;
}
v_reusejp_3681_:
{
lean_object* v___x_3683_; lean_object* v___x_3684_; lean_object* v___x_3685_; 
v___x_3683_ = lean_st_ref_put(v___y_3660_, v___x_3682_);
v___x_3684_ = lean_io_promise_result_opt(v___x_3662_);
lean_dec(v___x_3662_);
v___x_3685_ = lean_unsigned_to_nat(0u);
return l_EIO_chainTask___redArg(v___x_3684_, v___f_3658_, v___x_3685_, v_____do__lift_3659_);
}
}
}
else
{
lean_object* v___x_3690_; lean_object* v_lose_3691_; lean_object* v___y_3692_; uint8_t v___y_3693_; 
lean_dec_ref(v___f_3658_);
v___x_3690_ = lean_box(v_____do__lift_3659_);
v_lose_3691_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__2___boxed), 3, 1);
lean_closure_set(v_lose_3691_, 0, v___x_3690_);
{
struct lean_results_1 _res = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2___redArg(v_id_3657_, v_waiter_3656_, v_lose_3691_, v___y_3660_);
v___y_3692_ = _res.v0;
v___y_3693_ = _res.v1;
}
lean_dec_ref(v_waiter_3656_);
struct lean_results_1 _res = {v___y_3692_, v___y_3693_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__3___boxed(lean_object* v_waiter_3694_, lean_object* v_id_3695_, lean_object* v___f_3696_, lean_object* v_____do__lift_3697_, lean_object* v___y_3698_, lean_object* v___y_3699_){
_start:
{
uint8_t v_____do__lift_3451__boxed_3700_; lean_object* v_res_3701_; 
v_____do__lift_3451__boxed_3700_ = lean_unbox(v_____do__lift_3697_);
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__3(v_waiter_3694_, v_id_3695_, v___f_3696_, v_____do__lift_3451__boxed_3700_, v___y_3698_);
v_res_3701_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3701_, 0, _res.v0);
}
lean_dec(v___y_3698_);
return v_res_3701_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__1(lean_object* v_waiter_3704_, lean_object* v_ch_3705_, lean_object* v_res_x3f_3706_){
_start:
{
if (!lean_is_scalar(v_res_x3f_3706_))
{
lean_object* v_val_3710_; uint8_t v___x_3711_; 
v_val_3710_ = lean_ctor_get(v_res_x3f_3706_, 0);
v___x_3711_ = lean_unbox(v_val_3710_);
if (v___x_3711_ == 0)
{
lean_object* v___f_3712_; lean_object* v___y_3713_; uint8_t v___y_3714_; 
lean_dec_ref(v_ch_3705_);
v___f_3712_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__1___closed__0));
{
struct lean_results_1 _res = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___redArg(v_waiter_3704_, v___f_3712_);
v___y_3713_ = _res.v0;
v___y_3714_ = _res.v1;
}
lean_dec_ref(v_waiter_3704_);
struct lean_results_1 _res = {v___y_3713_, v___y_3714_};
return _res;
}
else
{
return l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg(v_ch_3705_, v_waiter_3704_);
}
}
else
{
lean_object* v___x_3708_; uint8_t v_tag_3709_; 
lean_dec_ref(v_ch_3705_);
lean_dec_ref(v_waiter_3704_);
v___x_3708_ = lean_box(0);
v_tag_3709_ = 0;
struct lean_results_1 _res = {v___x_3708_, v_tag_3709_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__1___boxed(lean_object* v_waiter_3717_, lean_object* v_ch_3718_, lean_object* v_res_x3f_3719_, lean_object* v___y_3720_){
_start:
{
lean_object* v_res_3721_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__1(v_waiter_3717_, v_ch_3718_, v_res_x3f_3719_);
v_res_3721_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3721_, 0, _res.v0);
}
lean_dec(v_res_x3f_3719_);
return v_res_3721_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg(lean_object* v_ch_3722_, lean_object* v_waiter_3723_){
_start:
{
lean_object* v_state_3725_; lean_object* v_id_3726_; lean_object* v___f_3727_; lean_object* v___f_3728_; lean_object* v___f_3729_; 
v_state_3725_ = lean_ctor_get(v_ch_3722_, 0);
lean_inc_ref(v_state_3725_);
v_id_3726_ = lean_ctor_get(v_ch_3722_, 1);
lean_inc_n(v_id_3726_, 2);
lean_inc_ref(v_waiter_3723_);
v___f_3727_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_3727_, 0, v_waiter_3723_);
lean_closure_set(v___f_3727_, 1, v_ch_3722_);
v___f_3728_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__3___boxed), 6, 3);
lean_closure_set(v___f_3728_, 0, v_waiter_3723_);
lean_closure_set(v___f_3728_, 1, v_id_3726_);
lean_closure_set(v___f_3728_, 2, v___f_3727_);
v___f_3729_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__4___boxed), 4, 2);
lean_closure_set(v___f_3729_, 0, v_id_3726_);
lean_closure_set(v___f_3729_, 1, v___f_3728_);
return l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1___redArg(v_state_3725_, v___f_3729_);
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___boxed(lean_object* v_ch_3732_, lean_object* v_waiter_3733_, lean_object* v_a_3734_){
_start:
{
lean_object* v_res_3735_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg(v_ch_3732_, v_waiter_3733_);
v_res_3735_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3735_, 0, _res.v0);
}
return v_res_3735_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux(lean_object* v_00_u03b1_3736_, lean_object* v_ch_3737_, lean_object* v_waiter_3738_){
_start:
{
return l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg(v_ch_3737_, v_waiter_3738_);
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___boxed(lean_object* v_00_u03b1_3742_, lean_object* v_ch_3743_, lean_object* v_waiter_3744_, lean_object* v_a_3745_){
_start:
{
lean_object* v_res_3746_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux(v_00_u03b1_3742_, v_ch_3743_, v_waiter_3744_);
v_res_3746_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3746_, 0, _res.v0);
}
return v_res_3746_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1(lean_object* v_00_u03b1_3747_, lean_object* v_receiverId_3748_, lean_object* v_a_3749_){
_start:
{
return l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1___redArg(v_receiverId_3748_, v_a_3749_);
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1___boxed(lean_object* v_00_u03b1_3753_, lean_object* v_receiverId_3754_, lean_object* v_a_3755_, lean_object* v___y_3756_){
_start:
{
lean_object* v_res_3757_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1(v_00_u03b1_3753_, v_receiverId_3754_, v_a_3755_);
v_res_3757_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3757_, 0, _res.v0);
}
lean_dec(v_a_3755_);
return v_res_3757_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg___lam__0(lean_object* v_place_3758_, lean_object* v_x_3759_){
_start:
{
if (lean_ptr_tag(v_x_3759_) == 0)
{
lean_object* v_a_3761_; lean_object* v___x_3763_; uint8_t v_isShared_3764_; uint8_t v_isSharedCheck_3769_; 
v_a_3761_ = lean_ctor_get(v_x_3759_, 0);
v_isSharedCheck_3769_ = !lean_is_exclusive(v_x_3759_);
if (v_isSharedCheck_3769_ == 0)
{
v___x_3763_ = v_x_3759_;
v_isShared_3764_ = v_isSharedCheck_3769_;
goto v_resetjp_3762_;
}
else
{
lean_inc(v_a_3761_);
lean_dec(v_x_3759_);
v___x_3763_ = lean_box(0);
v_isShared_3764_ = v_isSharedCheck_3769_;
goto v_resetjp_3762_;
}
v_resetjp_3762_:
{
lean_object* v___x_3766_; 
if (v_isShared_3764_ == 0)
{
v___x_3766_ = v___x_3763_;
goto v_reusejp_3765_;
}
else
{
lean_object* v_reuseFailAlloc_3768_; 
v_reuseFailAlloc_3768_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3768_, 0, v_a_3761_);
v___x_3766_ = v_reuseFailAlloc_3768_;
goto v_reusejp_3765_;
}
v_reusejp_3765_:
{
lean_object* v___x_3767_; 
v___x_3767_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3767_, 0, v___x_3766_);
return v___x_3767_;
}
}
}
else
{
lean_object* v_a_3770_; lean_object* v___x_3772_; uint8_t v_isShared_3773_; uint8_t v_isSharedCheck_3782_; 
v_a_3770_ = lean_ctor_get(v_x_3759_, 0);
v_isSharedCheck_3782_ = !lean_is_exclusive(v_x_3759_);
if (v_isSharedCheck_3782_ == 0)
{
v___x_3772_ = v_x_3759_;
v_isShared_3773_ = v_isSharedCheck_3782_;
goto v_resetjp_3771_;
}
else
{
lean_inc(v_a_3770_);
lean_dec(v_x_3759_);
v___x_3772_ = lean_box(0);
v_isShared_3773_ = v_isSharedCheck_3782_;
goto v_resetjp_3771_;
}
v_resetjp_3771_:
{
lean_object* v_capacity_3774_; lean_object* v_buffer_3775_; lean_object* v___x_3776_; lean_object* v___x_3777_; lean_object* v___x_3779_; 
v_capacity_3774_ = lean_ctor_get(v_a_3770_, 2);
lean_inc(v_capacity_3774_);
v_buffer_3775_ = lean_ctor_get(v_a_3770_, 4);
lean_inc_ref(v_buffer_3775_);
lean_dec(v_a_3770_);
v___x_3776_ = lean_nat_mod(v_place_3758_, v_capacity_3774_);
lean_dec(v_capacity_3774_);
v___x_3777_ = lean_array_fget(v_buffer_3775_, v___x_3776_);
lean_dec(v___x_3776_);
lean_dec_ref(v_buffer_3775_);
if (v_isShared_3773_ == 0)
{
lean_ctor_set(v___x_3772_, 0, v___x_3777_);
v___x_3779_ = v___x_3772_;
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
v___x_3780_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3780_, 0, v___x_3779_);
return v___x_3780_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg___lam__0___boxed(lean_object* v_place_3783_, lean_object* v_x_3784_, lean_object* v___y_3785_){
_start:
{
lean_object* v_res_3786_; 
v_res_3786_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg___lam__0(v_place_3783_, v_x_3784_);
lean_dec(v_place_3783_);
return v_res_3786_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg(lean_object* v_place_3787_, lean_object* v_a_3788_){
_start:
{
lean_object* v___f_3790_; lean_object* v___x_3791_; uint8_t v___x_3792_; lean_object* v___x_3793_; lean_object* v___x_3794_; lean_object* v___x_3795_; lean_object* v___x_3796_; 
v___f_3790_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3790_, 0, v_place_3787_);
v___x_3791_ = lean_unsigned_to_nat(0u);
v___x_3792_ = 0;
v___x_3793_ = lean_st_ref_get(v_a_3788_);
v___x_3794_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3794_, 0, v___x_3793_);
v___x_3795_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3795_, 0, v___x_3794_);
v___x_3796_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3791_, v___x_3792_, v___x_3795_, v___f_3790_);
return v___x_3796_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg___boxed(lean_object* v_place_3797_, lean_object* v_a_3798_, lean_object* v___y_3799_){
_start:
{
lean_object* v_res_3800_; 
v_res_3800_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg(v_place_3797_, v_a_3798_);
lean_dec(v_a_3798_);
return v_res_3800_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1(lean_object* v_00_u03b1_3801_, lean_object* v_place_3802_, lean_object* v_a_3803_){
_start:
{
lean_object* v___x_3805_; 
v___x_3805_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg(v_place_3802_, v_a_3803_);
return v___x_3805_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___boxed(lean_object* v_00_u03b1_3806_, lean_object* v_place_3807_, lean_object* v_a_3808_, lean_object* v___y_3809_){
_start:
{
lean_object* v_res_3810_; 
v_res_3810_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1(v_00_u03b1_3806_, v_place_3807_, v_a_3808_);
lean_dec(v_a_3808_);
return v_res_3810_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__0(lean_object* v___y_3811_){
_start:
{
if (lean_ptr_tag(v___y_3811_) == 0)
{
lean_object* v_a_3812_; uint8_t v_tag_3813_; 
v_a_3812_ = lean_ctor_get(v___y_3811_, 0);
v_tag_3813_ = 0;
lean_inc(v_a_3812_);
struct lean_results_1 _res = {v_a_3812_, v_tag_3813_};
return _res;
}
else
{
lean_object* v_a_3814_; lean_object* v_fst_3815_; uint8_t v_tag_3816_; 
v_a_3814_ = lean_ctor_get(v___y_3811_, 0);
v_fst_3815_ = lean_ctor_get(v_a_3814_, 0);
v_tag_3816_ = 1;
lean_inc(v_fst_3815_);
struct lean_results_1 _res = {v_fst_3815_, v_tag_3816_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__0___boxed(lean_object* v___y_3817_){
_start:
{
lean_object* v_res_3818_; 
{
struct lean_results_1 _res = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__0(v___y_3817_);
v_res_3818_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3818_, 0, _res.v0);
}
lean_dec_ref(v___y_3817_);
return v_res_3818_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__1(lean_object* v_mutex_3819_, lean_object* v_x_3820_){
_start:
{
lean_object* v___x_3822_; lean_object* v___x_3823_; lean_object* v___x_3824_; 
v___x_3822_ = lean_io_basemutex_unlock(v_mutex_3819_);
v___x_3823_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3823_, 0, v___x_3822_);
v___x_3824_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3824_, 0, v___x_3823_);
return v___x_3824_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__1___boxed(lean_object* v_mutex_3825_, lean_object* v_x_3826_, lean_object* v___y_3827_){
_start:
{
lean_object* v_res_3828_; 
v_res_3828_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__1(v_mutex_3825_, v_x_3826_);
lean_dec(v_x_3826_);
lean_dec(v_mutex_3825_);
return v_res_3828_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__2(lean_object* v_k_3829_, lean_object* v_ref_3830_, lean_object* v_x_3831_){
_start:
{
if (lean_ptr_tag(v_x_3831_) == 0)
{
lean_object* v_a_3833_; lean_object* v___x_3835_; uint8_t v_isShared_3836_; uint8_t v_isSharedCheck_3841_; 
lean_dec(v_ref_3830_);
lean_dec_ref(v_k_3829_);
v_a_3833_ = lean_ctor_get(v_x_3831_, 0);
v_isSharedCheck_3841_ = !lean_is_exclusive(v_x_3831_);
if (v_isSharedCheck_3841_ == 0)
{
v___x_3835_ = v_x_3831_;
v_isShared_3836_ = v_isSharedCheck_3841_;
goto v_resetjp_3834_;
}
else
{
lean_inc(v_a_3833_);
lean_dec(v_x_3831_);
v___x_3835_ = lean_box(0);
v_isShared_3836_ = v_isSharedCheck_3841_;
goto v_resetjp_3834_;
}
v_resetjp_3834_:
{
lean_object* v___x_3838_; 
if (v_isShared_3836_ == 0)
{
v___x_3838_ = v___x_3835_;
goto v_reusejp_3837_;
}
else
{
lean_object* v_reuseFailAlloc_3840_; 
v_reuseFailAlloc_3840_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3840_, 0, v_a_3833_);
v___x_3838_ = v_reuseFailAlloc_3840_;
goto v_reusejp_3837_;
}
v_reusejp_3837_:
{
lean_object* v___x_3839_; 
v___x_3839_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3839_, 0, v___x_3838_);
return v___x_3839_;
}
}
}
else
{
lean_object* v___x_3842_; 
lean_dec_ref_known(v_x_3831_, 1);
v___x_3842_ = lean_apply_2(v_k_3829_, v_ref_3830_, lean_box(0));
return v___x_3842_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__2___boxed(lean_object* v_k_3843_, lean_object* v_ref_3844_, lean_object* v_x_3845_, lean_object* v___y_3846_){
_start:
{
lean_object* v_res_3847_; 
v_res_3847_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__2(v_k_3843_, v_ref_3844_, v_x_3845_);
return v_res_3847_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__3(lean_object* v_mutex_3848_, lean_object* v___f_3849_){
_start:
{
lean_object* v___x_3851_; uint8_t v___x_3852_; lean_object* v___x_3853_; lean_object* v___x_3854_; lean_object* v___x_3855_; lean_object* v___x_3856_; 
v___x_3851_ = lean_unsigned_to_nat(0u);
v___x_3852_ = 0;
v___x_3853_ = lean_io_basemutex_lock(v_mutex_3848_);
v___x_3854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3854_, 0, v___x_3853_);
v___x_3855_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3855_, 0, v___x_3854_);
v___x_3856_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3851_, v___x_3852_, v___x_3855_, v___f_3849_);
return v___x_3856_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__3___boxed(lean_object* v_mutex_3857_, lean_object* v___f_3858_, lean_object* v___y_3859_){
_start:
{
lean_object* v_res_3860_; 
v_res_3860_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__3(v_mutex_3857_, v___f_3858_);
lean_dec(v_mutex_3857_);
return v_res_3860_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg(lean_object* v_mutex_3862_, lean_object* v_k_3863_){
_start:
{
lean_object* v_ref_3865_; lean_object* v_mutex_3866_; lean_object* v___f_3867_; lean_object* v___f_3868_; lean_object* v___f_3869_; lean_object* v___f_3870_; lean_object* v___x_3871_; uint8_t v___x_3872_; lean_object* v___x_3873_; lean_object* v___y_3875_; 
v_ref_3865_ = lean_ctor_get(v_mutex_3862_, 0);
lean_inc(v_ref_3865_);
v_mutex_3866_ = lean_ctor_get(v_mutex_3862_, 1);
lean_inc_n(v_mutex_3866_, 2);
lean_dec_ref(v_mutex_3862_);
v___f_3867_ = ((lean_object*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___closed__0));
v___f_3868_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_3868_, 0, v_mutex_3866_);
v___f_3869_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_3869_, 0, v_k_3863_);
lean_closure_set(v___f_3869_, 1, v_ref_3865_);
v___f_3870_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__3___boxed), 3, 2);
lean_closure_set(v___f_3870_, 0, v_mutex_3866_);
lean_closure_set(v___f_3870_, 1, v___f_3869_);
v___x_3871_ = lean_unsigned_to_nat(0u);
v___x_3872_ = 0;
v___x_3873_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___f_3870_, v___f_3868_, v___x_3871_, v___x_3872_);
if (lean_ptr_tag(v___x_3873_) == 0)
{
lean_object* v_a_3877_; 
v_a_3877_ = lean_ctor_get(v___x_3873_, 0);
lean_inc(v_a_3877_);
lean_dec_ref_known(v___x_3873_, 1);
if (lean_obj_tag(v_a_3877_) == 0)
{
lean_object* v_a_3878_; lean_object* v___x_3880_; uint8_t v_isShared_3881_; uint8_t v_isSharedCheck_3885_; 
v_a_3878_ = lean_ctor_get(v_a_3877_, 0);
v_isSharedCheck_3885_ = !lean_is_exclusive(v_a_3877_);
if (v_isSharedCheck_3885_ == 0)
{
v___x_3880_ = v_a_3877_;
v_isShared_3881_ = v_isSharedCheck_3885_;
goto v_resetjp_3879_;
}
else
{
lean_inc(v_a_3878_);
lean_dec(v_a_3877_);
v___x_3880_ = lean_box(0);
v_isShared_3881_ = v_isSharedCheck_3885_;
goto v_resetjp_3879_;
}
v_resetjp_3879_:
{
lean_object* v___x_3883_; 
if (v_isShared_3881_ == 0)
{
v___x_3883_ = v___x_3880_;
goto v_reusejp_3882_;
}
else
{
lean_object* v_reuseFailAlloc_3884_; 
v_reuseFailAlloc_3884_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3884_, 0, v_a_3878_);
v___x_3883_ = v_reuseFailAlloc_3884_;
goto v_reusejp_3882_;
}
v_reusejp_3882_:
{
v___y_3875_ = v___x_3883_;
goto v___jp_3874_;
}
}
}
else
{
lean_object* v_a_3886_; lean_object* v___x_3888_; uint8_t v_isShared_3889_; uint8_t v_isSharedCheck_3894_; 
v_a_3886_ = lean_ctor_get(v_a_3877_, 0);
v_isSharedCheck_3894_ = !lean_is_exclusive(v_a_3877_);
if (v_isSharedCheck_3894_ == 0)
{
v___x_3888_ = v_a_3877_;
v_isShared_3889_ = v_isSharedCheck_3894_;
goto v_resetjp_3887_;
}
else
{
lean_inc(v_a_3886_);
lean_dec(v_a_3877_);
v___x_3888_ = lean_box(0);
v_isShared_3889_ = v_isSharedCheck_3894_;
goto v_resetjp_3887_;
}
v_resetjp_3887_:
{
lean_object* v_fst_3890_; lean_object* v___x_3892_; 
v_fst_3890_ = lean_ctor_get(v_a_3886_, 0);
lean_inc(v_fst_3890_);
lean_dec(v_a_3886_);
if (v_isShared_3889_ == 0)
{
lean_ctor_set(v___x_3888_, 0, v_fst_3890_);
v___x_3892_ = v___x_3888_;
goto v_reusejp_3891_;
}
else
{
lean_object* v_reuseFailAlloc_3893_; 
v_reuseFailAlloc_3893_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3893_, 0, v_fst_3890_);
v___x_3892_ = v_reuseFailAlloc_3893_;
goto v_reusejp_3891_;
}
v_reusejp_3891_:
{
v___y_3875_ = v___x_3892_;
goto v___jp_3874_;
}
}
}
}
else
{
lean_object* v_a_3895_; lean_object* v___x_3897_; uint8_t v_isShared_3898_; uint8_t v_isSharedCheck_3903_; 
v_a_3895_ = lean_ctor_get(v___x_3873_, 0);
v_isSharedCheck_3903_ = !lean_is_exclusive(v___x_3873_);
if (v_isSharedCheck_3903_ == 0)
{
v___x_3897_ = v___x_3873_;
v_isShared_3898_ = v_isSharedCheck_3903_;
goto v_resetjp_3896_;
}
else
{
lean_inc(v_a_3895_);
lean_dec(v___x_3873_);
v___x_3897_ = lean_box(0);
v_isShared_3898_ = v_isSharedCheck_3903_;
goto v_resetjp_3896_;
}
v_resetjp_3896_:
{
lean_object* v___x_3899_; lean_object* v___x_3901_; 
v___x_3899_ = lean_task_map(v___f_3867_, v_a_3895_, v___x_3871_, v___x_3872_);
if (v_isShared_3898_ == 0)
{
lean_ctor_set(v___x_3897_, 0, v___x_3899_);
v___x_3901_ = v___x_3897_;
goto v_reusejp_3900_;
}
else
{
lean_object* v_reuseFailAlloc_3902_; 
v_reuseFailAlloc_3902_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3902_, 0, v___x_3899_);
v___x_3901_ = v_reuseFailAlloc_3902_;
goto v_reusejp_3900_;
}
v_reusejp_3900_:
{
return v___x_3901_;
}
}
}
v___jp_3874_:
{
lean_object* v___x_3876_; 
v___x_3876_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3876_, 0, v___y_3875_);
return v___x_3876_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___boxed(lean_object* v_mutex_3904_, lean_object* v_k_3905_, lean_object* v___y_3906_){
_start:
{
lean_object* v_res_3907_; 
v_res_3907_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg(v_mutex_3904_, v_k_3905_);
return v_res_3907_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2(lean_object* v_00_u03b1_3908_, lean_object* v_00_u03b2_3909_, lean_object* v_mutex_3910_, lean_object* v_k_3911_){
_start:
{
lean_object* v___x_3913_; 
v___x_3913_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg(v_mutex_3910_, v_k_3911_);
return v___x_3913_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___boxed(lean_object* v_00_u03b1_3914_, lean_object* v_00_u03b2_3915_, lean_object* v_mutex_3916_, lean_object* v_k_3917_, lean_object* v___y_3918_){
_start:
{
lean_object* v_res_3919_; 
v_res_3919_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2(v_00_u03b1_3914_, v_00_u03b2_3915_, v_mutex_3916_, v_k_3917_);
return v_res_3919_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0(lean_object* v_producers_3924_, lean_object* v_capacity_3925_, lean_object* v_size_3926_, lean_object* v_buffer_3927_, lean_object* v_write_3928_, lean_object* v_read_3929_, lean_object* v_receivers_3930_, lean_object* v_nextId_3931_, uint8_t v_closed_3932_, lean_object* v_pos_3933_, lean_object* v___y_3934_, lean_object* v_x_3935_){
_start:
{
if (lean_ptr_tag(v_x_3935_) == 0)
{
lean_object* v_a_3937_; lean_object* v___x_3939_; uint8_t v_isShared_3940_; uint8_t v_isSharedCheck_3945_; 
lean_dec(v_pos_3933_);
lean_dec(v_nextId_3931_);
lean_dec(v_receivers_3930_);
lean_dec(v_read_3929_);
lean_dec(v_write_3928_);
lean_dec_ref(v_buffer_3927_);
lean_dec(v_size_3926_);
lean_dec(v_capacity_3925_);
lean_dec_ref(v_producers_3924_);
v_a_3937_ = lean_ctor_get(v_x_3935_, 0);
v_isSharedCheck_3945_ = !lean_is_exclusive(v_x_3935_);
if (v_isSharedCheck_3945_ == 0)
{
v___x_3939_ = v_x_3935_;
v_isShared_3940_ = v_isSharedCheck_3945_;
goto v_resetjp_3938_;
}
else
{
lean_inc(v_a_3937_);
lean_dec(v_x_3935_);
v___x_3939_ = lean_box(0);
v_isShared_3940_ = v_isSharedCheck_3945_;
goto v_resetjp_3938_;
}
v_resetjp_3938_:
{
lean_object* v___x_3942_; 
if (v_isShared_3940_ == 0)
{
v___x_3942_ = v___x_3939_;
goto v_reusejp_3941_;
}
else
{
lean_object* v_reuseFailAlloc_3944_; 
v_reuseFailAlloc_3944_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3944_, 0, v_a_3937_);
v___x_3942_ = v_reuseFailAlloc_3944_;
goto v_reusejp_3941_;
}
v_reusejp_3941_:
{
lean_object* v___x_3943_; 
v___x_3943_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3943_, 0, v___x_3942_);
return v___x_3943_;
}
}
}
else
{
lean_object* v_a_3946_; lean_object* v___x_3947_; lean_object* v___x_3948_; lean_object* v___x_3949_; 
v_a_3946_ = lean_ctor_get(v_x_3935_, 0);
lean_inc(v_a_3946_);
lean_dec_ref_known(v_x_3935_, 1);
v___x_3947_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v___x_3947_, 0, v_producers_3924_);
lean_ctor_set(v___x_3947_, 1, v_a_3946_);
lean_ctor_set(v___x_3947_, 2, v_capacity_3925_);
lean_ctor_set(v___x_3947_, 3, v_size_3926_);
lean_ctor_set(v___x_3947_, 4, v_buffer_3927_);
lean_ctor_set(v___x_3947_, 5, v_write_3928_);
lean_ctor_set(v___x_3947_, 6, v_read_3929_);
lean_ctor_set(v___x_3947_, 7, v_receivers_3930_);
lean_ctor_set(v___x_3947_, 8, v_nextId_3931_);
lean_ctor_set(v___x_3947_, 9, v_pos_3933_);
lean_ctor_set_uint8(v___x_3947_, sizeof(void*)*10, v_closed_3932_);
v___x_3948_ = lean_st_ref_swap(v___y_3934_, v___x_3947_);
lean_dec(v___x_3948_);
v___x_3949_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___closed__1));
return v___x_3949_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___boxed(lean_object* v_producers_3950_, lean_object* v_capacity_3951_, lean_object* v_size_3952_, lean_object* v_buffer_3953_, lean_object* v_write_3954_, lean_object* v_read_3955_, lean_object* v_receivers_3956_, lean_object* v_nextId_3957_, lean_object* v_closed_3958_, lean_object* v_pos_3959_, lean_object* v___y_3960_, lean_object* v_x_3961_, lean_object* v___y_3962_){
_start:
{
uint8_t v_closed_boxed_3963_; lean_object* v_res_3964_; 
v_closed_boxed_3963_ = lean_unbox(v_closed_3958_);
v_res_3964_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0(v_producers_3950_, v_capacity_3951_, v_size_3952_, v_buffer_3953_, v_write_3954_, v_read_3955_, v_receivers_3956_, v_nextId_3957_, v_closed_boxed_3963_, v_pos_3959_, v___y_3960_, v_x_3961_);
lean_dec(v___y_3960_);
return v_res_3964_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__0(lean_object* v_x_3965_){
_start:
{
if (lean_ptr_tag(v_x_3965_) == 0)
{
lean_object* v___x_3967_; 
v___x_3967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3967_, 0, v_x_3965_);
return v___x_3967_;
}
else
{
lean_object* v_a_3968_; lean_object* v___x_3970_; uint8_t v_isShared_3971_; uint8_t v_isSharedCheck_3977_; 
v_a_3968_ = lean_ctor_get(v_x_3965_, 0);
v_isSharedCheck_3977_ = !lean_is_exclusive(v_x_3965_);
if (v_isSharedCheck_3977_ == 0)
{
v___x_3970_ = v_x_3965_;
v_isShared_3971_ = v_isSharedCheck_3977_;
goto v_resetjp_3969_;
}
else
{
lean_inc(v_a_3968_);
lean_dec(v_x_3965_);
v___x_3970_ = lean_box(0);
v_isShared_3971_ = v_isSharedCheck_3977_;
goto v_resetjp_3969_;
}
v_resetjp_3969_:
{
lean_object* v___x_3972_; lean_object* v___x_3974_; 
v___x_3972_ = l_List_reverse___redArg(v_a_3968_);
if (v_isShared_3971_ == 0)
{
lean_ctor_set(v___x_3970_, 0, v___x_3972_);
v___x_3974_ = v___x_3970_;
goto v_reusejp_3973_;
}
else
{
lean_object* v_reuseFailAlloc_3976_; 
v_reuseFailAlloc_3976_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3976_, 0, v___x_3972_);
v___x_3974_ = v_reuseFailAlloc_3976_;
goto v_reusejp_3973_;
}
v_reusejp_3973_:
{
lean_object* v___x_3975_; 
v___x_3975_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3975_, 0, v___x_3974_);
return v___x_3975_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__0___boxed(lean_object* v_x_3978_, lean_object* v___y_3979_){
_start:
{
lean_object* v_res_3980_; 
v_res_3980_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__0(v_x_3978_);
return v_res_3980_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__2(lean_object* v_a_3981_, lean_object* v___x_3982_, lean_object* v_x_3983_){
_start:
{
if (lean_ptr_tag(v_x_3983_) == 0)
{
lean_object* v_a_3985_; lean_object* v___x_3987_; uint8_t v_isShared_3988_; uint8_t v_isSharedCheck_3993_; 
lean_dec(v___x_3982_);
lean_dec(v_a_3981_);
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
lean_object* v_a_3994_; lean_object* v___x_3996_; uint8_t v_isShared_3997_; uint8_t v_isSharedCheck_4010_; 
v_a_3994_ = lean_ctor_get(v_x_3983_, 0);
v_isSharedCheck_4010_ = !lean_is_exclusive(v_x_3983_);
if (v_isSharedCheck_4010_ == 0)
{
v___x_3996_ = v_x_3983_;
v_isShared_3997_ = v_isSharedCheck_4010_;
goto v_resetjp_3995_;
}
else
{
lean_inc(v_a_3994_);
lean_dec(v_x_3983_);
v___x_3996_ = lean_box(0);
v_isShared_3997_ = v_isSharedCheck_4010_;
goto v_resetjp_3995_;
}
v_resetjp_3995_:
{
uint8_t v___x_3998_; 
v___x_3998_ = l_List_isEmpty___redArg(v_a_3981_);
if (v___x_3998_ == 0)
{
lean_object* v___x_3999_; lean_object* v___x_4001_; 
lean_dec(v___x_3982_);
v___x_3999_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3999_, 0, v_a_3994_);
lean_ctor_set(v___x_3999_, 1, v_a_3981_);
if (v_isShared_3997_ == 0)
{
lean_ctor_set(v___x_3996_, 0, v___x_3999_);
v___x_4001_ = v___x_3996_;
goto v_reusejp_4000_;
}
else
{
lean_object* v_reuseFailAlloc_4003_; 
v_reuseFailAlloc_4003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4003_, 0, v___x_3999_);
v___x_4001_ = v_reuseFailAlloc_4003_;
goto v_reusejp_4000_;
}
v_reusejp_4000_:
{
lean_object* v___x_4002_; 
v___x_4002_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4002_, 0, v___x_4001_);
return v___x_4002_;
}
}
else
{
lean_object* v___x_4004_; lean_object* v___x_4005_; lean_object* v___x_4007_; 
lean_dec(v_a_3981_);
v___x_4004_ = l_List_reverse___redArg(v_a_3994_);
v___x_4005_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4005_, 0, v___x_3982_);
lean_ctor_set(v___x_4005_, 1, v___x_4004_);
if (v_isShared_3997_ == 0)
{
lean_ctor_set(v___x_3996_, 0, v___x_4005_);
v___x_4007_ = v___x_3996_;
goto v_reusejp_4006_;
}
else
{
lean_object* v_reuseFailAlloc_4009_; 
v_reuseFailAlloc_4009_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4009_, 0, v___x_4005_);
v___x_4007_ = v_reuseFailAlloc_4009_;
goto v_reusejp_4006_;
}
v_reusejp_4006_:
{
lean_object* v___x_4008_; 
v___x_4008_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4008_, 0, v___x_4007_);
return v___x_4008_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__2___boxed(lean_object* v_a_4011_, lean_object* v___x_4012_, lean_object* v_x_4013_, lean_object* v___y_4014_){
_start:
{
lean_object* v_res_4015_; 
v_res_4015_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__2(v_a_4011_, v___x_4012_, v_x_4013_);
return v_res_4015_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___lam__1(lean_object* v_x_4016_){
_start:
{
uint8_t v___y_4019_; 
if (lean_ptr_tag(v_x_4016_) == 0)
{
lean_object* v___x_4023_; 
v___x_4023_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4023_, 0, v_x_4016_);
return v___x_4023_;
}
else
{
lean_object* v_a_4024_; uint8_t v___x_4025_; 
v_a_4024_ = lean_ctor_get(v_x_4016_, 0);
lean_inc(v_a_4024_);
lean_dec_ref_known(v_x_4016_, 1);
v___x_4025_ = lean_unbox(v_a_4024_);
lean_dec(v_a_4024_);
if (v___x_4025_ == 0)
{
uint8_t v___x_4026_; 
v___x_4026_ = 1;
v___y_4019_ = v___x_4026_;
goto v___jp_4018_;
}
else
{
uint8_t v___x_4027_; 
v___x_4027_ = 0;
v___y_4019_ = v___x_4027_;
goto v___jp_4018_;
}
}
v___jp_4018_:
{
lean_object* v___x_4020_; lean_object* v___x_4021_; lean_object* v___x_4022_; 
v___x_4020_ = lean_box(v___y_4019_);
v___x_4021_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4021_, 0, v___x_4020_);
v___x_4022_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4022_, 0, v___x_4021_);
return v___x_4022_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___lam__1___boxed(lean_object* v_x_4028_, lean_object* v___y_4029_){
_start:
{
lean_object* v_res_4030_; 
v_res_4030_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___lam__1(v_x_4028_);
return v_res_4030_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___lam__0___boxed(lean_object* v_tail_4031_, lean_object* v_x_4032_, lean_object* v_head_4033_, lean_object* v_x_4034_, lean_object* v___y_4035_){
_start:
{
lean_object* v_res_4036_; 
v_res_4036_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___lam__0(v_tail_4031_, v_x_4032_, v_head_4033_, v_x_4034_);
return v_res_4036_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg(lean_object* v_x_4043_, lean_object* v_x_4044_){
_start:
{
if (!lean_is_scalar(v_x_4043_))
{
lean_object* v_head_4048_; lean_object* v_tail_4049_; lean_object* v_waiter_4050_; lean_object* v___f_4051_; lean_object* v___x_4052_; uint8_t v___x_4053_; 
v_head_4048_ = lean_ctor_get(v_x_4043_, 0);
lean_inc(v_head_4048_);
v_tail_4049_ = lean_ctor_get(v_x_4043_, 1);
lean_inc(v_tail_4049_);
lean_dec_ref_known(v_x_4043_, 2);
v_waiter_4050_ = lean_ctor_get(v_head_4048_, 1);
lean_inc(v_waiter_4050_);
v___f_4051_ = lean_alloc_closure((void*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_4051_, 0, v_tail_4049_);
lean_closure_set(v___f_4051_, 1, v_x_4044_);
lean_closure_set(v___f_4051_, 2, v_head_4048_);
v___x_4052_ = lean_unsigned_to_nat(0u);
v___x_4053_ = 0;
if (!lean_is_scalar(v_waiter_4050_))
{
lean_object* v_val_4056_; lean_object* v___x_4058_; uint8_t v_isShared_4059_; uint8_t v_isSharedCheck_4069_; 
v_val_4056_ = lean_ctor_get(v_waiter_4050_, 0);
v_isSharedCheck_4069_ = !lean_is_exclusive(v_waiter_4050_);
if (v_isSharedCheck_4069_ == 0)
{
v___x_4058_ = v_waiter_4050_;
v_isShared_4059_ = v_isSharedCheck_4069_;
goto v_resetjp_4057_;
}
else
{
lean_inc(v_val_4056_);
lean_dec(v_waiter_4050_);
v___x_4058_ = lean_box(0);
v_isShared_4059_ = v_isSharedCheck_4069_;
goto v_resetjp_4057_;
}
v_resetjp_4057_:
{
lean_object* v_finished_4060_; lean_object* v___f_4061_; lean_object* v___x_4062_; lean_object* v___x_4064_; 
v_finished_4060_ = lean_ctor_get(v_val_4056_, 0);
lean_inc(v_finished_4060_);
lean_dec(v_val_4056_);
v___f_4061_ = ((lean_object*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___closed__2));
v___x_4062_ = lean_st_ref_get(v_finished_4060_);
lean_dec(v_finished_4060_);
if (v_isShared_4059_ == 0)
{
lean_ctor_set(v___x_4058_, 0, v___x_4062_);
v___x_4064_ = v___x_4058_;
goto v_reusejp_4063_;
}
else
{
lean_object* v_reuseFailAlloc_4068_; 
v_reuseFailAlloc_4068_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4068_, 0, v___x_4062_);
v___x_4064_ = v_reuseFailAlloc_4068_;
goto v_reusejp_4063_;
}
v_reusejp_4063_:
{
lean_object* v___x_4065_; lean_object* v___x_4066_; lean_object* v___x_4067_; 
v___x_4065_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4065_, 0, v___x_4064_);
v___x_4066_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4052_, v___x_4053_, v___x_4065_, v___f_4061_);
v___x_4067_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4052_, v___x_4053_, v___x_4066_, v___f_4051_);
return v___x_4067_;
}
}
}
else
{
lean_object* v___x_4054_; lean_object* v___x_4055_; 
v___x_4054_ = ((lean_object*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___closed__1));
v___x_4055_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4052_, v___x_4053_, v___x_4054_, v___f_4051_);
return v___x_4055_;
}
}
else
{
lean_object* v___x_4046_; lean_object* v___x_4047_; 
v___x_4046_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4046_, 0, v_x_4044_);
v___x_4047_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4047_, 0, v___x_4046_);
return v___x_4047_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___lam__0(lean_object* v_tail_4070_, lean_object* v_x_4071_, lean_object* v_head_4072_, lean_object* v_x_4073_){
_start:
{
if (lean_ptr_tag(v_x_4073_) == 0)
{
lean_object* v_a_4075_; lean_object* v___x_4077_; uint8_t v_isShared_4078_; uint8_t v_isSharedCheck_4083_; 
lean_dec_ref(v_head_4072_);
lean_dec(v_x_4071_);
lean_dec(v_tail_4070_);
v_a_4075_ = lean_ctor_get(v_x_4073_, 0);
v_isSharedCheck_4083_ = !lean_is_exclusive(v_x_4073_);
if (v_isSharedCheck_4083_ == 0)
{
v___x_4077_ = v_x_4073_;
v_isShared_4078_ = v_isSharedCheck_4083_;
goto v_resetjp_4076_;
}
else
{
lean_inc(v_a_4075_);
lean_dec(v_x_4073_);
v___x_4077_ = lean_box(0);
v_isShared_4078_ = v_isSharedCheck_4083_;
goto v_resetjp_4076_;
}
v_resetjp_4076_:
{
lean_object* v___x_4080_; 
if (v_isShared_4078_ == 0)
{
v___x_4080_ = v___x_4077_;
goto v_reusejp_4079_;
}
else
{
lean_object* v_reuseFailAlloc_4082_; 
v_reuseFailAlloc_4082_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4082_, 0, v_a_4075_);
v___x_4080_ = v_reuseFailAlloc_4082_;
goto v_reusejp_4079_;
}
v_reusejp_4079_:
{
lean_object* v___x_4081_; 
v___x_4081_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4081_, 0, v___x_4080_);
return v___x_4081_;
}
}
}
else
{
lean_object* v_a_4084_; uint8_t v___x_4085_; 
v_a_4084_ = lean_ctor_get(v_x_4073_, 0);
lean_inc(v_a_4084_);
lean_dec_ref_known(v_x_4073_, 1);
v___x_4085_ = lean_unbox(v_a_4084_);
lean_dec(v_a_4084_);
if (v___x_4085_ == 0)
{
lean_object* v___x_4086_; 
lean_dec_ref(v_head_4072_);
v___x_4086_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg(v_tail_4070_, v_x_4071_);
return v___x_4086_;
}
else
{
lean_object* v___x_4087_; lean_object* v___x_4088_; 
v___x_4087_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4087_, 0, v_head_4072_);
lean_ctor_set(v___x_4087_, 1, v_x_4071_);
v___x_4088_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg(v_tail_4070_, v___x_4087_);
return v___x_4088_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___boxed(lean_object* v_x_4089_, lean_object* v_x_4090_, lean_object* v___y_4091_){
_start:
{
lean_object* v_res_4092_; 
v_res_4092_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg(v_x_4089_, v_x_4090_);
return v_res_4092_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__1(lean_object* v___x_4093_, lean_object* v_eList_4094_, lean_object* v___f_4095_, lean_object* v_x_4096_){
_start:
{
if (lean_ptr_tag(v_x_4096_) == 0)
{
lean_object* v_a_4098_; lean_object* v___x_4100_; uint8_t v_isShared_4101_; uint8_t v_isSharedCheck_4106_; 
lean_dec_ref(v___f_4095_);
lean_dec(v_eList_4094_);
lean_dec(v___x_4093_);
v_a_4098_ = lean_ctor_get(v_x_4096_, 0);
v_isSharedCheck_4106_ = !lean_is_exclusive(v_x_4096_);
if (v_isSharedCheck_4106_ == 0)
{
v___x_4100_ = v_x_4096_;
v_isShared_4101_ = v_isSharedCheck_4106_;
goto v_resetjp_4099_;
}
else
{
lean_inc(v_a_4098_);
lean_dec(v_x_4096_);
v___x_4100_ = lean_box(0);
v_isShared_4101_ = v_isSharedCheck_4106_;
goto v_resetjp_4099_;
}
v_resetjp_4099_:
{
lean_object* v___x_4103_; 
if (v_isShared_4101_ == 0)
{
v___x_4103_ = v___x_4100_;
goto v_reusejp_4102_;
}
else
{
lean_object* v_reuseFailAlloc_4105_; 
v_reuseFailAlloc_4105_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4105_, 0, v_a_4098_);
v___x_4103_ = v_reuseFailAlloc_4105_;
goto v_reusejp_4102_;
}
v_reusejp_4102_:
{
lean_object* v___x_4104_; 
v___x_4104_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4104_, 0, v___x_4103_);
return v___x_4104_;
}
}
}
else
{
lean_object* v_a_4107_; lean_object* v___f_4108_; lean_object* v___x_4109_; uint8_t v___x_4110_; lean_object* v___x_4111_; lean_object* v___x_4112_; lean_object* v___x_4113_; 
v_a_4107_ = lean_ctor_get(v_x_4096_, 0);
lean_inc(v_a_4107_);
lean_dec_ref_known(v_x_4096_, 1);
lean_inc(v___x_4093_);
v___f_4108_ = lean_alloc_closure((void*)(l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_4108_, 0, v_a_4107_);
lean_closure_set(v___f_4108_, 1, v___x_4093_);
v___x_4109_ = lean_unsigned_to_nat(0u);
v___x_4110_ = 0;
v___x_4111_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg(v_eList_4094_, v___x_4093_);
v___x_4112_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4109_, v___x_4110_, v___x_4111_, v___f_4095_);
v___x_4113_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4109_, v___x_4110_, v___x_4112_, v___f_4108_);
return v___x_4113_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__1___boxed(lean_object* v___x_4114_, lean_object* v_eList_4115_, lean_object* v___f_4116_, lean_object* v_x_4117_, lean_object* v___y_4118_){
_start:
{
lean_object* v_res_4119_; 
v_res_4119_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__1(v___x_4114_, v_eList_4115_, v___f_4116_, v_x_4117_);
return v_res_4119_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg(lean_object* v_q_4121_, lean_object* v___y_4122_){
_start:
{
lean_object* v_eList_4124_; lean_object* v_dList_4125_; lean_object* v___f_4126_; lean_object* v___x_4127_; lean_object* v___f_4128_; lean_object* v___x_4129_; uint8_t v___x_4130_; lean_object* v___x_4131_; lean_object* v___x_4132_; lean_object* v___x_4133_; 
v_eList_4124_ = lean_ctor_get(v_q_4121_, 0);
lean_inc(v_eList_4124_);
v_dList_4125_ = lean_ctor_get(v_q_4121_, 1);
lean_inc(v_dList_4125_);
lean_dec_ref(v_q_4121_);
v___f_4126_ = ((lean_object*)(l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___closed__0));
v___x_4127_ = lean_box(0);
v___f_4128_ = lean_alloc_closure((void*)(l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__1___boxed), 5, 3);
lean_closure_set(v___f_4128_, 0, v___x_4127_);
lean_closure_set(v___f_4128_, 1, v_eList_4124_);
lean_closure_set(v___f_4128_, 2, v___f_4126_);
v___x_4129_ = lean_unsigned_to_nat(0u);
v___x_4130_ = 0;
v___x_4131_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg(v_dList_4125_, v___x_4127_);
v___x_4132_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4129_, v___x_4130_, v___x_4131_, v___f_4126_);
v___x_4133_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4129_, v___x_4130_, v___x_4132_, v___f_4128_);
return v___x_4133_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___boxed(lean_object* v_q_4134_, lean_object* v___y_4135_, lean_object* v___y_4136_){
_start:
{
lean_object* v_res_4137_; 
v_res_4137_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg(v_q_4134_, v___y_4135_);
lean_dec(v___y_4135_);
return v_res_4137_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__1(lean_object* v___y_4138_, lean_object* v_x_4139_){
_start:
{
if (lean_ptr_tag(v_x_4139_) == 0)
{
lean_object* v_a_4141_; lean_object* v___x_4143_; uint8_t v_isShared_4144_; uint8_t v_isSharedCheck_4149_; 
v_a_4141_ = lean_ctor_get(v_x_4139_, 0);
v_isSharedCheck_4149_ = !lean_is_exclusive(v_x_4139_);
if (v_isSharedCheck_4149_ == 0)
{
v___x_4143_ = v_x_4139_;
v_isShared_4144_ = v_isSharedCheck_4149_;
goto v_resetjp_4142_;
}
else
{
lean_inc(v_a_4141_);
lean_dec(v_x_4139_);
v___x_4143_ = lean_box(0);
v_isShared_4144_ = v_isSharedCheck_4149_;
goto v_resetjp_4142_;
}
v_resetjp_4142_:
{
lean_object* v___x_4146_; 
if (v_isShared_4144_ == 0)
{
v___x_4146_ = v___x_4143_;
goto v_reusejp_4145_;
}
else
{
lean_object* v_reuseFailAlloc_4148_; 
v_reuseFailAlloc_4148_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4148_, 0, v_a_4141_);
v___x_4146_ = v_reuseFailAlloc_4148_;
goto v_reusejp_4145_;
}
v_reusejp_4145_:
{
lean_object* v___x_4147_; 
v___x_4147_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4147_, 0, v___x_4146_);
return v___x_4147_;
}
}
}
else
{
lean_object* v_a_4150_; lean_object* v_producers_4151_; lean_object* v_waiters_4152_; lean_object* v_capacity_4153_; lean_object* v_size_4154_; lean_object* v_buffer_4155_; lean_object* v_write_4156_; lean_object* v_read_4157_; lean_object* v_receivers_4158_; lean_object* v_nextId_4159_; uint8_t v_closed_4160_; lean_object* v_pos_4161_; lean_object* v___x_4162_; lean_object* v___f_4163_; lean_object* v___x_4164_; uint8_t v___x_4165_; lean_object* v___x_4166_; lean_object* v___x_4167_; 
v_a_4150_ = lean_ctor_get(v_x_4139_, 0);
lean_inc(v_a_4150_);
lean_dec_ref_known(v_x_4139_, 1);
v_producers_4151_ = lean_ctor_get(v_a_4150_, 0);
lean_inc_ref(v_producers_4151_);
v_waiters_4152_ = lean_ctor_get(v_a_4150_, 1);
lean_inc_ref(v_waiters_4152_);
v_capacity_4153_ = lean_ctor_get(v_a_4150_, 2);
lean_inc(v_capacity_4153_);
v_size_4154_ = lean_ctor_get(v_a_4150_, 3);
lean_inc(v_size_4154_);
v_buffer_4155_ = lean_ctor_get(v_a_4150_, 4);
lean_inc_ref(v_buffer_4155_);
v_write_4156_ = lean_ctor_get(v_a_4150_, 5);
lean_inc(v_write_4156_);
v_read_4157_ = lean_ctor_get(v_a_4150_, 6);
lean_inc(v_read_4157_);
v_receivers_4158_ = lean_ctor_get(v_a_4150_, 7);
lean_inc(v_receivers_4158_);
v_nextId_4159_ = lean_ctor_get(v_a_4150_, 8);
lean_inc(v_nextId_4159_);
v_closed_4160_ = lean_ctor_get_uint8(v_a_4150_, sizeof(void*)*10);
v_pos_4161_ = lean_ctor_get(v_a_4150_, 9);
lean_inc(v_pos_4161_);
lean_dec(v_a_4150_);
v___x_4162_ = lean_box(v_closed_4160_);
lean_inc(v___y_4138_);
v___f_4163_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___boxed), 13, 11);
lean_closure_set(v___f_4163_, 0, v_producers_4151_);
lean_closure_set(v___f_4163_, 1, v_capacity_4153_);
lean_closure_set(v___f_4163_, 2, v_size_4154_);
lean_closure_set(v___f_4163_, 3, v_buffer_4155_);
lean_closure_set(v___f_4163_, 4, v_write_4156_);
lean_closure_set(v___f_4163_, 5, v_read_4157_);
lean_closure_set(v___f_4163_, 6, v_receivers_4158_);
lean_closure_set(v___f_4163_, 7, v_nextId_4159_);
lean_closure_set(v___f_4163_, 8, v___x_4162_);
lean_closure_set(v___f_4163_, 9, v_pos_4161_);
lean_closure_set(v___f_4163_, 10, v___y_4138_);
v___x_4164_ = lean_unsigned_to_nat(0u);
v___x_4165_ = 0;
v___x_4166_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg(v_waiters_4152_, v___y_4138_);
v___x_4167_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4164_, v___x_4165_, v___x_4166_, v___f_4163_);
return v___x_4167_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__1___boxed(lean_object* v___y_4168_, lean_object* v_x_4169_, lean_object* v___y_4170_){
_start:
{
lean_object* v_res_4171_; 
v_res_4171_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__1(v___y_4168_, v_x_4169_);
lean_dec(v___y_4168_);
return v_res_4171_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__2(lean_object* v___y_4172_){
_start:
{
lean_object* v___f_4174_; lean_object* v___x_4175_; uint8_t v___x_4176_; lean_object* v___x_4177_; lean_object* v___x_4178_; lean_object* v___x_4179_; lean_object* v___x_4180_; 
lean_inc(v___y_4172_);
v___f_4174_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_4174_, 0, v___y_4172_);
v___x_4175_ = lean_unsigned_to_nat(0u);
v___x_4176_ = 0;
v___x_4177_ = lean_st_ref_get(v___y_4172_);
v___x_4178_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4178_, 0, v___x_4177_);
v___x_4179_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4179_, 0, v___x_4178_);
v___x_4180_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4175_, v___x_4176_, v___x_4179_, v___f_4174_);
return v___x_4180_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__2___boxed(lean_object* v___y_4181_, lean_object* v___y_4182_){
_start:
{
lean_object* v_res_4183_; 
v_res_4183_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__2(v___y_4181_);
lean_dec(v___y_4181_);
return v_res_4183_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__3(lean_object* v_ch_4184_, lean_object* v_waiter_4185_){
_start:
{
lean_object* v_val_4188_; lean_object* v___y_4190_; uint8_t v___y_4191_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg(v_ch_4184_, v_waiter_4185_);
v___y_4190_ = _res.v0;
v___y_4191_ = _res.v1;
}
if (v___y_4191_ == 0)
{
lean_object* v___x_4192_; 
v___x_4192_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4192_, 0, v___y_4190_);
v_val_4188_ = v___x_4192_;
goto v___jp_4187_;
}
else
{
lean_object* v___x_4193_; 
v___x_4193_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4193_, 0, v___y_4190_);
v_val_4188_ = v___x_4193_;
goto v___jp_4187_;
}
v___jp_4187_:
{
lean_object* v___x_4189_; 
v___x_4189_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4189_, 0, v_val_4188_);
return v___x_4189_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__3___boxed(lean_object* v_ch_4194_, lean_object* v_waiter_4195_, lean_object* v___y_4196_){
_start:
{
lean_object* v_res_4197_; 
v_res_4197_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__3(v_ch_4194_, v_waiter_4195_);
return v_res_4197_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__4(lean_object* v_x_4198_){
_start:
{
if (lean_ptr_tag(v_x_4198_) == 0)
{
lean_object* v_a_4200_; lean_object* v___x_4202_; uint8_t v_isShared_4203_; uint8_t v_isSharedCheck_4208_; 
v_a_4200_ = lean_ctor_get(v_x_4198_, 0);
v_isSharedCheck_4208_ = !lean_is_exclusive(v_x_4198_);
if (v_isSharedCheck_4208_ == 0)
{
v___x_4202_ = v_x_4198_;
v_isShared_4203_ = v_isSharedCheck_4208_;
goto v_resetjp_4201_;
}
else
{
lean_inc(v_a_4200_);
lean_dec(v_x_4198_);
v___x_4202_ = lean_box(0);
v_isShared_4203_ = v_isSharedCheck_4208_;
goto v_resetjp_4201_;
}
v_resetjp_4201_:
{
lean_object* v___x_4205_; 
if (v_isShared_4203_ == 0)
{
v___x_4205_ = v___x_4202_;
goto v_reusejp_4204_;
}
else
{
lean_object* v_reuseFailAlloc_4207_; 
v_reuseFailAlloc_4207_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4207_, 0, v_a_4200_);
v___x_4205_ = v_reuseFailAlloc_4207_;
goto v_reusejp_4204_;
}
v_reusejp_4204_:
{
lean_object* v___x_4206_; 
v___x_4206_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4206_, 0, v___x_4205_);
return v___x_4206_;
}
}
}
else
{
lean_object* v_a_4209_; lean_object* v___x_4211_; uint8_t v_isShared_4212_; uint8_t v_isSharedCheck_4218_; 
v_a_4209_ = lean_ctor_get(v_x_4198_, 0);
v_isSharedCheck_4218_ = !lean_is_exclusive(v_x_4198_);
if (v_isSharedCheck_4218_ == 0)
{
v___x_4211_ = v_x_4198_;
v_isShared_4212_ = v_isSharedCheck_4218_;
goto v_resetjp_4210_;
}
else
{
lean_inc(v_a_4209_);
lean_dec(v_x_4198_);
v___x_4211_ = lean_box(0);
v_isShared_4212_ = v_isSharedCheck_4218_;
goto v_resetjp_4210_;
}
v_resetjp_4210_:
{
lean_object* v___x_4213_; lean_object* v___x_4215_; 
v___x_4213_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4213_, 0, v_a_4209_);
if (v_isShared_4212_ == 0)
{
lean_ctor_set(v___x_4211_, 0, v___x_4213_);
v___x_4215_ = v___x_4211_;
goto v_reusejp_4214_;
}
else
{
lean_object* v_reuseFailAlloc_4217_; 
v_reuseFailAlloc_4217_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4217_, 0, v___x_4213_);
v___x_4215_ = v_reuseFailAlloc_4217_;
goto v_reusejp_4214_;
}
v_reusejp_4214_:
{
lean_object* v___x_4216_; 
v___x_4216_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4216_, 0, v___x_4215_);
return v___x_4216_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__4___boxed(lean_object* v_x_4219_, lean_object* v___y_4220_){
_start:
{
lean_object* v_res_4221_; 
v_res_4221_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__4(v_x_4219_);
return v_res_4221_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__0(lean_object* v_x_4222_, lean_object* v_x_4223_){
_start:
{
if (lean_ptr_tag(v_x_4223_) == 0)
{
lean_object* v_a_4225_; lean_object* v___x_4227_; uint8_t v_isShared_4228_; uint8_t v_isSharedCheck_4233_; 
lean_dec_ref(v_x_4222_);
v_a_4225_ = lean_ctor_get(v_x_4223_, 0);
v_isSharedCheck_4233_ = !lean_is_exclusive(v_x_4223_);
if (v_isSharedCheck_4233_ == 0)
{
v___x_4227_ = v_x_4223_;
v_isShared_4228_ = v_isSharedCheck_4233_;
goto v_resetjp_4226_;
}
else
{
lean_inc(v_a_4225_);
lean_dec(v_x_4223_);
v___x_4227_ = lean_box(0);
v_isShared_4228_ = v_isSharedCheck_4233_;
goto v_resetjp_4226_;
}
v_resetjp_4226_:
{
lean_object* v___x_4230_; 
if (v_isShared_4228_ == 0)
{
v___x_4230_ = v___x_4227_;
goto v_reusejp_4229_;
}
else
{
lean_object* v_reuseFailAlloc_4232_; 
v_reuseFailAlloc_4232_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4232_, 0, v_a_4225_);
v___x_4230_ = v_reuseFailAlloc_4232_;
goto v_reusejp_4229_;
}
v_reusejp_4229_:
{
lean_object* v___x_4231_; 
v___x_4231_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4231_, 0, v___x_4230_);
return v___x_4231_;
}
}
}
else
{
lean_object* v___x_4234_; 
lean_dec_ref_known(v_x_4223_, 1);
v___x_4234_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4234_, 0, v_x_4222_);
return v___x_4234_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__0___boxed(lean_object* v_x_4235_, lean_object* v_x_4236_, lean_object* v___y_4237_){
_start:
{
lean_object* v_res_4238_; 
v_res_4238_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__0(v_x_4235_, v_x_4236_);
return v_res_4238_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__1(lean_object* v_a_4241_, lean_object* v_receiverId_4242_, lean_object* v_receivers_4243_, lean_object* v_x_4244_){
_start:
{
if (lean_ptr_tag(v_x_4244_) == 0)
{
lean_object* v___x_4246_; 
lean_dec(v_receivers_4243_);
lean_dec(v_receiverId_4242_);
v___x_4246_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4246_, 0, v_x_4244_);
return v___x_4246_;
}
else
{
lean_object* v_a_4247_; 
v_a_4247_ = lean_ctor_get(v_x_4244_, 0);
if (lean_obj_tag(v_a_4247_) == 1)
{
lean_object* v___f_4248_; lean_object* v___x_4249_; uint8_t v___x_4250_; lean_object* v___x_4251_; lean_object* v_producers_4252_; lean_object* v_waiters_4253_; lean_object* v_capacity_4254_; lean_object* v_size_4255_; lean_object* v_buffer_4256_; lean_object* v_write_4257_; lean_object* v_read_4258_; lean_object* v_nextId_4259_; uint8_t v_closed_4260_; lean_object* v_pos_4261_; lean_object* v___x_4263_; uint8_t v_isShared_4264_; uint8_t v_isSharedCheck_4272_; 
v___f_4248_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4248_, 0, v_x_4244_);
v___x_4249_ = lean_unsigned_to_nat(0u);
v___x_4250_ = 0;
v___x_4251_ = lean_st_ref_take(v_a_4241_);
v_producers_4252_ = lean_ctor_get(v___x_4251_, 0);
v_waiters_4253_ = lean_ctor_get(v___x_4251_, 1);
v_capacity_4254_ = lean_ctor_get(v___x_4251_, 2);
v_size_4255_ = lean_ctor_get(v___x_4251_, 3);
v_buffer_4256_ = lean_ctor_get(v___x_4251_, 4);
v_write_4257_ = lean_ctor_get(v___x_4251_, 5);
v_read_4258_ = lean_ctor_get(v___x_4251_, 6);
v_nextId_4259_ = lean_ctor_get(v___x_4251_, 8);
v_closed_4260_ = lean_ctor_get_uint8(v___x_4251_, sizeof(void*)*10);
v_pos_4261_ = lean_ctor_get(v___x_4251_, 9);
v_isSharedCheck_4272_ = !lean_is_exclusive(v___x_4251_);
if (v_isSharedCheck_4272_ == 0)
{
lean_object* v_unused_4273_; 
v_unused_4273_ = lean_ctor_get(v___x_4251_, 7);
lean_dec(v_unused_4273_);
v___x_4263_ = v___x_4251_;
v_isShared_4264_ = v_isSharedCheck_4272_;
goto v_resetjp_4262_;
}
else
{
lean_inc(v_pos_4261_);
lean_inc(v_nextId_4259_);
lean_inc(v_read_4258_);
lean_inc(v_write_4257_);
lean_inc(v_buffer_4256_);
lean_inc(v_size_4255_);
lean_inc(v_capacity_4254_);
lean_inc(v_waiters_4253_);
lean_inc(v_producers_4252_);
lean_dec(v___x_4251_);
v___x_4263_ = lean_box(0);
v_isShared_4264_ = v_isSharedCheck_4272_;
goto v_resetjp_4262_;
}
v_resetjp_4262_:
{
lean_object* v___x_4265_; lean_object* v___x_4267_; 
v___x_4265_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__1(v_receiverId_4242_, v_receivers_4243_);
if (v_isShared_4264_ == 0)
{
lean_ctor_set(v___x_4263_, 7, v___x_4265_);
v___x_4267_ = v___x_4263_;
goto v_reusejp_4266_;
}
else
{
lean_object* v_reuseFailAlloc_4271_; 
v_reuseFailAlloc_4271_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_4271_, 0, v_producers_4252_);
lean_ctor_set(v_reuseFailAlloc_4271_, 1, v_waiters_4253_);
lean_ctor_set(v_reuseFailAlloc_4271_, 2, v_capacity_4254_);
lean_ctor_set(v_reuseFailAlloc_4271_, 3, v_size_4255_);
lean_ctor_set(v_reuseFailAlloc_4271_, 4, v_buffer_4256_);
lean_ctor_set(v_reuseFailAlloc_4271_, 5, v_write_4257_);
lean_ctor_set(v_reuseFailAlloc_4271_, 6, v_read_4258_);
lean_ctor_set(v_reuseFailAlloc_4271_, 7, v___x_4265_);
lean_ctor_set(v_reuseFailAlloc_4271_, 8, v_nextId_4259_);
lean_ctor_set(v_reuseFailAlloc_4271_, 9, v_pos_4261_);
lean_ctor_set_uint8(v_reuseFailAlloc_4271_, sizeof(void*)*10, v_closed_4260_);
v___x_4267_ = v_reuseFailAlloc_4271_;
goto v_reusejp_4266_;
}
v_reusejp_4266_:
{
lean_object* v___x_4268_; lean_object* v___x_4269_; lean_object* v___x_4270_; 
v___x_4268_ = lean_st_ref_put(v_a_4241_, v___x_4267_);
v___x_4269_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___closed__1));
v___x_4270_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4249_, v___x_4250_, v___x_4269_, v___f_4248_);
return v___x_4270_;
}
}
}
else
{
lean_object* v___x_4274_; 
lean_dec_ref_known(v_x_4244_, 1);
lean_dec(v_receivers_4243_);
lean_dec(v_receiverId_4242_);
v___x_4274_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__1___closed__0));
return v___x_4274_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__1___boxed(lean_object* v_a_4275_, lean_object* v_receiverId_4276_, lean_object* v_receivers_4277_, lean_object* v_x_4278_, lean_object* v___y_4279_){
_start:
{
lean_object* v_res_4280_; 
v_res_4280_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__1(v_a_4275_, v_receiverId_4276_, v_receivers_4277_, v_x_4278_);
lean_dec(v_a_4275_);
return v_res_4280_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg___lam__0(lean_object* v_x_4281_){
_start:
{
if (lean_ptr_tag(v_x_4281_) == 0)
{
lean_object* v_a_4283_; lean_object* v___x_4285_; uint8_t v_isShared_4286_; uint8_t v_isSharedCheck_4291_; 
v_a_4283_ = lean_ctor_get(v_x_4281_, 0);
v_isSharedCheck_4291_ = !lean_is_exclusive(v_x_4281_);
if (v_isSharedCheck_4291_ == 0)
{
v___x_4285_ = v_x_4281_;
v_isShared_4286_ = v_isSharedCheck_4291_;
goto v_resetjp_4284_;
}
else
{
lean_inc(v_a_4283_);
lean_dec(v_x_4281_);
v___x_4285_ = lean_box(0);
v_isShared_4286_ = v_isSharedCheck_4291_;
goto v_resetjp_4284_;
}
v_resetjp_4284_:
{
lean_object* v___x_4288_; 
if (v_isShared_4286_ == 0)
{
v___x_4288_ = v___x_4285_;
goto v_reusejp_4287_;
}
else
{
lean_object* v_reuseFailAlloc_4290_; 
v_reuseFailAlloc_4290_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4290_, 0, v_a_4283_);
v___x_4288_ = v_reuseFailAlloc_4290_;
goto v_reusejp_4287_;
}
v_reusejp_4287_:
{
lean_object* v___x_4289_; 
v___x_4289_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4289_, 0, v___x_4288_);
return v___x_4289_;
}
}
}
else
{
lean_object* v_a_4292_; lean_object* v___x_4294_; uint8_t v_isShared_4295_; uint8_t v_isSharedCheck_4304_; 
v_a_4292_ = lean_ctor_get(v_x_4281_, 0);
v_isSharedCheck_4304_ = !lean_is_exclusive(v_x_4281_);
if (v_isSharedCheck_4304_ == 0)
{
v___x_4294_ = v_x_4281_;
v_isShared_4295_ = v_isSharedCheck_4304_;
goto v_resetjp_4293_;
}
else
{
lean_inc(v_a_4292_);
lean_dec(v_x_4281_);
v___x_4294_ = lean_box(0);
v_isShared_4295_ = v_isSharedCheck_4304_;
goto v_resetjp_4293_;
}
v_resetjp_4293_:
{
lean_object* v_size_4296_; lean_object* v___x_4297_; uint8_t v___x_4298_; lean_object* v___x_4299_; lean_object* v___x_4301_; 
v_size_4296_ = lean_ctor_get(v_a_4292_, 3);
lean_inc(v_size_4296_);
lean_dec(v_a_4292_);
v___x_4297_ = lean_unsigned_to_nat(0u);
v___x_4298_ = lean_nat_dec_eq(v_size_4296_, v___x_4297_);
lean_dec(v_size_4296_);
v___x_4299_ = lean_box(v___x_4298_);
if (v_isShared_4295_ == 0)
{
lean_ctor_set(v___x_4294_, 0, v___x_4299_);
v___x_4301_ = v___x_4294_;
goto v_reusejp_4300_;
}
else
{
lean_object* v_reuseFailAlloc_4303_; 
v_reuseFailAlloc_4303_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4303_, 0, v___x_4299_);
v___x_4301_ = v_reuseFailAlloc_4303_;
goto v_reusejp_4300_;
}
v_reusejp_4300_:
{
lean_object* v___x_4302_; 
v___x_4302_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4302_, 0, v___x_4301_);
return v___x_4302_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg___lam__0___boxed(lean_object* v_x_4305_, lean_object* v___y_4306_){
_start:
{
lean_object* v_res_4307_; 
v_res_4307_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg___lam__0(v_x_4305_);
return v_res_4307_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg(lean_object* v_a_4309_){
_start:
{
lean_object* v___f_4311_; lean_object* v___x_4312_; uint8_t v___x_4313_; lean_object* v___x_4314_; lean_object* v___x_4315_; lean_object* v___x_4316_; lean_object* v___x_4317_; 
v___f_4311_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg___closed__0));
v___x_4312_ = lean_unsigned_to_nat(0u);
v___x_4313_ = 0;
v___x_4314_ = lean_st_ref_get(v_a_4309_);
v___x_4315_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4315_, 0, v___x_4314_);
v___x_4316_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4316_, 0, v___x_4315_);
v___x_4317_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4312_, v___x_4313_, v___x_4316_, v___f_4311_);
return v___x_4317_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg___boxed(lean_object* v_a_4318_, lean_object* v___y_4319_){
_start:
{
lean_object* v_res_4320_; 
v_res_4320_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg(v_a_4318_);
lean_dec(v_a_4318_);
return v_res_4320_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__3___redArg(lean_object* v_slot_4321_, lean_object* v_next_4322_){
_start:
{
lean_object* v___x_4324_; lean_object* v_fst_4326_; lean_object* v_snd_4327_; lean_object* v_value_4331_; lean_object* v_pos_4332_; lean_object* v_remaining_4333_; uint8_t v___x_4334_; 
v___x_4324_ = lean_st_ref_take(v_slot_4321_);
v_value_4331_ = lean_ctor_get(v___x_4324_, 0);
v_pos_4332_ = lean_ctor_get(v___x_4324_, 1);
v_remaining_4333_ = lean_ctor_get(v___x_4324_, 2);
v___x_4334_ = lean_nat_dec_eq(v_next_4322_, v_pos_4332_);
if (v___x_4334_ == 0)
{
lean_object* v___x_4335_; lean_object* v___x_4336_; lean_object* v___x_4337_; 
v___x_4335_ = lean_box(0);
v___x_4336_ = lean_box(v___x_4334_);
v___x_4337_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4337_, 0, v___x_4335_);
lean_ctor_set(v___x_4337_, 1, v___x_4336_);
v_fst_4326_ = v___x_4337_;
v_snd_4327_ = v___x_4324_;
goto v___jp_4325_;
}
else
{
lean_object* v___x_4339_; uint8_t v_isShared_4340_; uint8_t v_isSharedCheck_4356_; 
lean_inc(v_remaining_4333_);
lean_inc(v_pos_4332_);
lean_inc(v_value_4331_);
v_isSharedCheck_4356_ = !lean_is_exclusive(v___x_4324_);
if (v_isSharedCheck_4356_ == 0)
{
lean_object* v_unused_4357_; lean_object* v_unused_4358_; lean_object* v_unused_4359_; 
v_unused_4357_ = lean_ctor_get(v___x_4324_, 2);
lean_dec(v_unused_4357_);
v_unused_4358_ = lean_ctor_get(v___x_4324_, 1);
lean_dec(v_unused_4358_);
v_unused_4359_ = lean_ctor_get(v___x_4324_, 0);
lean_dec(v_unused_4359_);
v___x_4339_ = v___x_4324_;
v_isShared_4340_ = v_isSharedCheck_4356_;
goto v_resetjp_4338_;
}
else
{
lean_dec(v___x_4324_);
v___x_4339_ = lean_box(0);
v_isShared_4340_ = v_isSharedCheck_4356_;
goto v_resetjp_4338_;
}
v_resetjp_4338_:
{
lean_object* v___x_4341_; uint8_t v___x_4342_; 
v___x_4341_ = lean_unsigned_to_nat(1u);
v___x_4342_ = lean_nat_dec_eq(v_remaining_4333_, v___x_4341_);
if (v___x_4342_ == 0)
{
lean_object* v___x_4343_; lean_object* v___x_4344_; lean_object* v___x_4345_; lean_object* v___x_4347_; 
v___x_4343_ = lean_box(v___x_4342_);
lean_inc(v_value_4331_);
v___x_4344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4344_, 0, v_value_4331_);
lean_ctor_set(v___x_4344_, 1, v___x_4343_);
v___x_4345_ = lean_nat_sub(v_remaining_4333_, v___x_4341_);
lean_dec(v_remaining_4333_);
if (v_isShared_4340_ == 0)
{
lean_ctor_set(v___x_4339_, 2, v___x_4345_);
v___x_4347_ = v___x_4339_;
goto v_reusejp_4346_;
}
else
{
lean_object* v_reuseFailAlloc_4348_; 
v_reuseFailAlloc_4348_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4348_, 0, v_value_4331_);
lean_ctor_set(v_reuseFailAlloc_4348_, 1, v_pos_4332_);
lean_ctor_set(v_reuseFailAlloc_4348_, 2, v___x_4345_);
v___x_4347_ = v_reuseFailAlloc_4348_;
goto v_reusejp_4346_;
}
v_reusejp_4346_:
{
v_fst_4326_ = v___x_4344_;
v_snd_4327_ = v___x_4347_;
goto v___jp_4325_;
}
}
else
{
lean_object* v___x_4349_; lean_object* v___x_4350_; lean_object* v___x_4351_; lean_object* v___x_4352_; lean_object* v___x_4354_; 
lean_dec(v_remaining_4333_);
v___x_4349_ = lean_box(v___x_4334_);
v___x_4350_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4350_, 0, v_value_4331_);
lean_ctor_set(v___x_4350_, 1, v___x_4349_);
v___x_4351_ = lean_box(0);
v___x_4352_ = lean_unsigned_to_nat(0u);
if (v_isShared_4340_ == 0)
{
lean_ctor_set(v___x_4339_, 2, v___x_4352_);
lean_ctor_set(v___x_4339_, 0, v___x_4351_);
v___x_4354_ = v___x_4339_;
goto v_reusejp_4353_;
}
else
{
lean_object* v_reuseFailAlloc_4355_; 
v_reuseFailAlloc_4355_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4355_, 0, v___x_4351_);
lean_ctor_set(v_reuseFailAlloc_4355_, 1, v_pos_4332_);
lean_ctor_set(v_reuseFailAlloc_4355_, 2, v___x_4352_);
v___x_4354_ = v_reuseFailAlloc_4355_;
goto v_reusejp_4353_;
}
v_reusejp_4353_:
{
v_fst_4326_ = v___x_4350_;
v_snd_4327_ = v___x_4354_;
goto v___jp_4325_;
}
}
}
}
v___jp_4325_:
{
lean_object* v___x_4328_; lean_object* v___x_4329_; lean_object* v___x_4330_; 
v___x_4328_ = lean_st_ref_put(v_slot_4321_, v_snd_4327_);
v___x_4329_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4329_, 0, v_fst_4326_);
v___x_4330_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4330_, 0, v___x_4329_);
return v___x_4330_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__3___redArg___boxed(lean_object* v_slot_4360_, lean_object* v_next_4361_, lean_object* v___y_4362_){
_start:
{
lean_object* v_res_4363_; 
v_res_4363_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__3___redArg(v_slot_4360_, v_next_4361_);
lean_dec(v_next_4361_);
lean_dec(v_slot_4360_);
return v_res_4363_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__4(lean_object* v_next_4364_, uint8_t v_a_4365_, lean_object* v___f_4366_, lean_object* v_x_4367_){
_start:
{
if (lean_ptr_tag(v_x_4367_) == 0)
{
lean_object* v_a_4369_; lean_object* v___x_4371_; uint8_t v_isShared_4372_; uint8_t v_isSharedCheck_4377_; 
lean_dec_ref(v___f_4366_);
v_a_4369_ = lean_ctor_get(v_x_4367_, 0);
v_isSharedCheck_4377_ = !lean_is_exclusive(v_x_4367_);
if (v_isSharedCheck_4377_ == 0)
{
v___x_4371_ = v_x_4367_;
v_isShared_4372_ = v_isSharedCheck_4377_;
goto v_resetjp_4370_;
}
else
{
lean_inc(v_a_4369_);
lean_dec(v_x_4367_);
v___x_4371_ = lean_box(0);
v_isShared_4372_ = v_isSharedCheck_4377_;
goto v_resetjp_4370_;
}
v_resetjp_4370_:
{
lean_object* v___x_4374_; 
if (v_isShared_4372_ == 0)
{
v___x_4374_ = v___x_4371_;
goto v_reusejp_4373_;
}
else
{
lean_object* v_reuseFailAlloc_4376_; 
v_reuseFailAlloc_4376_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4376_, 0, v_a_4369_);
v___x_4374_ = v_reuseFailAlloc_4376_;
goto v_reusejp_4373_;
}
v_reusejp_4373_:
{
lean_object* v___x_4375_; 
v___x_4375_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4375_, 0, v___x_4374_);
return v___x_4375_;
}
}
}
else
{
lean_object* v_a_4378_; lean_object* v___x_4379_; lean_object* v___x_4380_; lean_object* v___x_4381_; 
v_a_4378_ = lean_ctor_get(v_x_4367_, 0);
lean_inc(v_a_4378_);
lean_dec_ref_known(v_x_4367_, 1);
v___x_4379_ = lean_unsigned_to_nat(0u);
v___x_4380_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__3___redArg(v_a_4378_, v_next_4364_);
lean_dec(v_a_4378_);
v___x_4381_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4379_, v_a_4365_, v___x_4380_, v___f_4366_);
return v___x_4381_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__4___boxed(lean_object* v_next_4382_, lean_object* v_a_4383_, lean_object* v___f_4384_, lean_object* v_x_4385_, lean_object* v___y_4386_){
_start:
{
uint8_t v_a_7042__boxed_4387_; lean_object* v_res_4388_; 
v_a_7042__boxed_4387_ = lean_unbox(v_a_4383_);
v_res_4388_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__4(v_next_4382_, v_a_7042__boxed_4387_, v___f_4384_, v_x_4385_);
lean_dec(v_next_4382_);
return v_res_4388_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__1(uint8_t v_a_4389_, lean_object* v___f_4390_, lean_object* v_____r_4391_, lean_object* v_st_4392_, lean_object* v___y_4393_){
_start:
{
lean_object* v___x_4395_; lean_object* v___x_4396_; lean_object* v___x_4397_; lean_object* v___x_4398_; 
v___x_4395_ = lean_unsigned_to_nat(0u);
v___x_4396_ = lean_st_ref_swap(v___y_4393_, v_st_4392_);
lean_dec(v___x_4396_);
v___x_4397_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___closed__1));
v___x_4398_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4395_, v_a_4389_, v___x_4397_, v___f_4390_);
return v___x_4398_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__1___boxed(lean_object* v_a_4399_, lean_object* v___f_4400_, lean_object* v_____r_4401_, lean_object* v_st_4402_, lean_object* v___y_4403_, lean_object* v___y_4404_){
_start:
{
uint8_t v_a_7084__boxed_4405_; lean_object* v_res_4406_; 
v_a_7084__boxed_4405_ = lean_unbox(v_a_4399_);
v_res_4406_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__1(v_a_7084__boxed_4405_, v___f_4400_, v_____r_4401_, v_st_4402_, v___y_4403_);
lean_dec(v___y_4403_);
return v_res_4406_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__2(lean_object* v_snd_4407_, lean_object* v_waiters_4408_, lean_object* v_capacity_4409_, lean_object* v_size_4410_, lean_object* v_buffer_4411_, lean_object* v_write_4412_, lean_object* v_read_4413_, lean_object* v_receivers_4414_, lean_object* v_nextId_4415_, uint8_t v_closed_4416_, lean_object* v_pos_4417_, lean_object* v___f_4418_, lean_object* v_a_4419_, lean_object* v_x_4420_){
_start:
{
if (lean_ptr_tag(v_x_4420_) == 0)
{
lean_object* v_a_4422_; lean_object* v___x_4424_; uint8_t v_isShared_4425_; uint8_t v_isSharedCheck_4430_; 
lean_dec_ref(v___f_4418_);
lean_dec(v_pos_4417_);
lean_dec(v_nextId_4415_);
lean_dec(v_receivers_4414_);
lean_dec(v_read_4413_);
lean_dec(v_write_4412_);
lean_dec_ref(v_buffer_4411_);
lean_dec(v_size_4410_);
lean_dec(v_capacity_4409_);
lean_dec_ref(v_waiters_4408_);
lean_dec_ref(v_snd_4407_);
v_a_4422_ = lean_ctor_get(v_x_4420_, 0);
v_isSharedCheck_4430_ = !lean_is_exclusive(v_x_4420_);
if (v_isSharedCheck_4430_ == 0)
{
v___x_4424_ = v_x_4420_;
v_isShared_4425_ = v_isSharedCheck_4430_;
goto v_resetjp_4423_;
}
else
{
lean_inc(v_a_4422_);
lean_dec(v_x_4420_);
v___x_4424_ = lean_box(0);
v_isShared_4425_ = v_isSharedCheck_4430_;
goto v_resetjp_4423_;
}
v_resetjp_4423_:
{
lean_object* v___x_4427_; 
if (v_isShared_4425_ == 0)
{
v___x_4427_ = v___x_4424_;
goto v_reusejp_4426_;
}
else
{
lean_object* v_reuseFailAlloc_4429_; 
v_reuseFailAlloc_4429_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4429_, 0, v_a_4422_);
v___x_4427_ = v_reuseFailAlloc_4429_;
goto v_reusejp_4426_;
}
v_reusejp_4426_:
{
lean_object* v___x_4428_; 
v___x_4428_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4428_, 0, v___x_4427_);
return v___x_4428_;
}
}
}
else
{
lean_object* v___x_4431_; lean_object* v___x_4432_; lean_object* v___x_4433_; 
lean_dec_ref_known(v_x_4420_, 1);
v___x_4431_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v___x_4431_, 0, v_snd_4407_);
lean_ctor_set(v___x_4431_, 1, v_waiters_4408_);
lean_ctor_set(v___x_4431_, 2, v_capacity_4409_);
lean_ctor_set(v___x_4431_, 3, v_size_4410_);
lean_ctor_set(v___x_4431_, 4, v_buffer_4411_);
lean_ctor_set(v___x_4431_, 5, v_write_4412_);
lean_ctor_set(v___x_4431_, 6, v_read_4413_);
lean_ctor_set(v___x_4431_, 7, v_receivers_4414_);
lean_ctor_set(v___x_4431_, 8, v_nextId_4415_);
lean_ctor_set(v___x_4431_, 9, v_pos_4417_);
lean_ctor_set_uint8(v___x_4431_, sizeof(void*)*10, v_closed_4416_);
v___x_4432_ = lean_box(0);
lean_inc(v_a_4419_);
v___x_4433_ = lean_apply_4(v___f_4418_, v___x_4432_, v___x_4431_, v_a_4419_, lean_box(0));
return v___x_4433_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__2___boxed(lean_object* v_snd_4434_, lean_object* v_waiters_4435_, lean_object* v_capacity_4436_, lean_object* v_size_4437_, lean_object* v_buffer_4438_, lean_object* v_write_4439_, lean_object* v_read_4440_, lean_object* v_receivers_4441_, lean_object* v_nextId_4442_, lean_object* v_closed_4443_, lean_object* v_pos_4444_, lean_object* v___f_4445_, lean_object* v_a_4446_, lean_object* v_x_4447_, lean_object* v___y_4448_){
_start:
{
uint8_t v_closed_boxed_4449_; lean_object* v_res_4450_; 
v_closed_boxed_4449_ = lean_unbox(v_closed_4443_);
v_res_4450_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__2(v_snd_4434_, v_waiters_4435_, v_capacity_4436_, v_size_4437_, v_buffer_4438_, v_write_4439_, v_read_4440_, v_receivers_4441_, v_nextId_4442_, v_closed_boxed_4449_, v_pos_4444_, v___f_4445_, v_a_4446_, v_x_4447_);
lean_dec(v_a_4446_);
return v_res_4450_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__0(lean_object* v_fst_4451_, lean_object* v_x_4452_){
_start:
{
if (lean_ptr_tag(v_x_4452_) == 0)
{
lean_object* v_a_4454_; lean_object* v___x_4456_; uint8_t v_isShared_4457_; uint8_t v_isSharedCheck_4462_; 
lean_dec(v_fst_4451_);
v_a_4454_ = lean_ctor_get(v_x_4452_, 0);
v_isSharedCheck_4462_ = !lean_is_exclusive(v_x_4452_);
if (v_isSharedCheck_4462_ == 0)
{
v___x_4456_ = v_x_4452_;
v_isShared_4457_ = v_isSharedCheck_4462_;
goto v_resetjp_4455_;
}
else
{
lean_inc(v_a_4454_);
lean_dec(v_x_4452_);
v___x_4456_ = lean_box(0);
v_isShared_4457_ = v_isSharedCheck_4462_;
goto v_resetjp_4455_;
}
v_resetjp_4455_:
{
lean_object* v___x_4459_; 
if (v_isShared_4457_ == 0)
{
v___x_4459_ = v___x_4456_;
goto v_reusejp_4458_;
}
else
{
lean_object* v_reuseFailAlloc_4461_; 
v_reuseFailAlloc_4461_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4461_, 0, v_a_4454_);
v___x_4459_ = v_reuseFailAlloc_4461_;
goto v_reusejp_4458_;
}
v_reusejp_4458_:
{
lean_object* v___x_4460_; 
v___x_4460_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4460_, 0, v___x_4459_);
return v___x_4460_;
}
}
}
else
{
lean_object* v___x_4464_; uint8_t v_isShared_4465_; uint8_t v_isSharedCheck_4470_; 
v_isSharedCheck_4470_ = !lean_is_exclusive(v_x_4452_);
if (v_isSharedCheck_4470_ == 0)
{
lean_object* v_unused_4471_; 
v_unused_4471_ = lean_ctor_get(v_x_4452_, 0);
lean_dec(v_unused_4471_);
v___x_4464_ = v_x_4452_;
v_isShared_4465_ = v_isSharedCheck_4470_;
goto v_resetjp_4463_;
}
else
{
lean_dec(v_x_4452_);
v___x_4464_ = lean_box(0);
v_isShared_4465_ = v_isSharedCheck_4470_;
goto v_resetjp_4463_;
}
v_resetjp_4463_:
{
lean_object* v___x_4467_; 
if (v_isShared_4465_ == 0)
{
lean_ctor_set(v___x_4464_, 0, v_fst_4451_);
v___x_4467_ = v___x_4464_;
goto v_reusejp_4466_;
}
else
{
lean_object* v_reuseFailAlloc_4469_; 
v_reuseFailAlloc_4469_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4469_, 0, v_fst_4451_);
v___x_4467_ = v_reuseFailAlloc_4469_;
goto v_reusejp_4466_;
}
v_reusejp_4466_:
{
lean_object* v___x_4468_; 
v___x_4468_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4468_, 0, v___x_4467_);
return v___x_4468_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_fst_4472_, lean_object* v_x_4473_, lean_object* v___y_4474_){
_start:
{
lean_object* v_res_4475_; 
v_res_4475_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__0(v_fst_4472_, v_x_4473_);
return v_res_4475_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__3(uint8_t v_a_4476_, lean_object* v_a_4477_, lean_object* v_a_4478_, uint8_t v___x_4479_, lean_object* v_x_4480_){
_start:
{
if (lean_ptr_tag(v_x_4480_) == 0)
{
lean_object* v_a_4482_; lean_object* v___x_4484_; uint8_t v_isShared_4485_; uint8_t v_isSharedCheck_4490_; 
lean_dec_ref(v_a_4477_);
v_a_4482_ = lean_ctor_get(v_x_4480_, 0);
v_isSharedCheck_4490_ = !lean_is_exclusive(v_x_4480_);
if (v_isSharedCheck_4490_ == 0)
{
v___x_4484_ = v_x_4480_;
v_isShared_4485_ = v_isSharedCheck_4490_;
goto v_resetjp_4483_;
}
else
{
lean_inc(v_a_4482_);
lean_dec(v_x_4480_);
v___x_4484_ = lean_box(0);
v_isShared_4485_ = v_isSharedCheck_4490_;
goto v_resetjp_4483_;
}
v_resetjp_4483_:
{
lean_object* v___x_4487_; 
if (v_isShared_4485_ == 0)
{
v___x_4487_ = v___x_4484_;
goto v_reusejp_4486_;
}
else
{
lean_object* v_reuseFailAlloc_4489_; 
v_reuseFailAlloc_4489_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4489_, 0, v_a_4482_);
v___x_4487_ = v_reuseFailAlloc_4489_;
goto v_reusejp_4486_;
}
v_reusejp_4486_:
{
lean_object* v___x_4488_; 
v___x_4488_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4488_, 0, v___x_4487_);
return v___x_4488_;
}
}
}
else
{
lean_object* v_a_4491_; lean_object* v___x_4493_; uint8_t v_isShared_4494_; uint8_t v_isSharedCheck_4538_; 
v_a_4491_ = lean_ctor_get(v_x_4480_, 0);
v_isSharedCheck_4538_ = !lean_is_exclusive(v_x_4480_);
if (v_isSharedCheck_4538_ == 0)
{
v___x_4493_ = v_x_4480_;
v_isShared_4494_ = v_isSharedCheck_4538_;
goto v_resetjp_4492_;
}
else
{
lean_inc(v_a_4491_);
lean_dec(v_x_4480_);
v___x_4493_ = lean_box(0);
v_isShared_4494_ = v_isSharedCheck_4538_;
goto v_resetjp_4492_;
}
v_resetjp_4492_:
{
lean_object* v_fst_4495_; 
v_fst_4495_ = lean_ctor_get(v_a_4491_, 0);
lean_inc(v_fst_4495_);
if (lean_obj_tag(v_fst_4495_) == 1)
{
lean_object* v_snd_4496_; lean_object* v___f_4497_; lean_object* v___x_4498_; lean_object* v___f_4499_; uint8_t v___x_4500_; 
v_snd_4496_ = lean_ctor_get(v_a_4491_, 1);
lean_inc(v_snd_4496_);
lean_dec(v_a_4491_);
v___f_4497_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4497_, 0, v_fst_4495_);
v___x_4498_ = lean_box(v_a_4476_);
lean_inc_ref(v___f_4497_);
v___f_4499_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__1___boxed), 6, 2);
lean_closure_set(v___f_4499_, 0, v___x_4498_);
lean_closure_set(v___f_4499_, 1, v___f_4497_);
v___x_4500_ = lean_unbox(v_snd_4496_);
lean_dec(v_snd_4496_);
if (v___x_4500_ == 0)
{
lean_object* v___x_4501_; lean_object* v___x_4502_; 
lean_dec_ref(v___f_4499_);
lean_del_object(v___x_4493_);
v___x_4501_ = lean_box(0);
v___x_4502_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__1(v_a_4476_, v___f_4497_, v___x_4501_, v_a_4477_, v_a_4478_);
return v___x_4502_;
}
else
{
lean_object* v___x_4503_; lean_object* v_producers_4504_; lean_object* v_waiters_4505_; lean_object* v_capacity_4506_; lean_object* v_size_4507_; lean_object* v_buffer_4508_; lean_object* v_write_4509_; lean_object* v_read_4510_; lean_object* v_receivers_4511_; lean_object* v_nextId_4512_; uint8_t v_closed_4513_; lean_object* v_pos_4514_; lean_object* v___x_4515_; 
v___x_4503_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_dequeue___redArg(v_a_4477_);
v_producers_4504_ = lean_ctor_get(v___x_4503_, 0);
v_waiters_4505_ = lean_ctor_get(v___x_4503_, 1);
v_capacity_4506_ = lean_ctor_get(v___x_4503_, 2);
v_size_4507_ = lean_ctor_get(v___x_4503_, 3);
v_buffer_4508_ = lean_ctor_get(v___x_4503_, 4);
v_write_4509_ = lean_ctor_get(v___x_4503_, 5);
v_read_4510_ = lean_ctor_get(v___x_4503_, 6);
v_receivers_4511_ = lean_ctor_get(v___x_4503_, 7);
v_nextId_4512_ = lean_ctor_get(v___x_4503_, 8);
v_closed_4513_ = lean_ctor_get_uint8(v___x_4503_, sizeof(void*)*10);
v_pos_4514_ = lean_ctor_get(v___x_4503_, 9);
lean_inc_ref(v_producers_4504_);
v___x_4515_ = l_Std_Queue_dequeue_x3f___redArg(v_producers_4504_);
if (lean_obj_tag(v___x_4515_) == 1)
{
lean_object* v_val_4516_; lean_object* v___x_4518_; uint8_t v_isShared_4519_; uint8_t v_isSharedCheck_4534_; 
lean_inc(v_pos_4514_);
lean_inc(v_nextId_4512_);
lean_inc(v_receivers_4511_);
lean_inc(v_read_4510_);
lean_inc(v_write_4509_);
lean_inc_ref(v_buffer_4508_);
lean_inc(v_size_4507_);
lean_inc(v_capacity_4506_);
lean_inc_ref(v_waiters_4505_);
lean_dec_ref(v___x_4503_);
lean_dec_ref(v___f_4497_);
v_val_4516_ = lean_ctor_get(v___x_4515_, 0);
v_isSharedCheck_4534_ = !lean_is_exclusive(v___x_4515_);
if (v_isSharedCheck_4534_ == 0)
{
v___x_4518_ = v___x_4515_;
v_isShared_4519_ = v_isSharedCheck_4534_;
goto v_resetjp_4517_;
}
else
{
lean_inc(v_val_4516_);
lean_dec(v___x_4515_);
v___x_4518_ = lean_box(0);
v_isShared_4519_ = v_isSharedCheck_4534_;
goto v_resetjp_4517_;
}
v_resetjp_4517_:
{
lean_object* v_fst_4520_; lean_object* v_snd_4521_; lean_object* v___x_4522_; lean_object* v___f_4523_; lean_object* v___x_4524_; lean_object* v___x_4525_; lean_object* v___x_4526_; lean_object* v___x_4528_; 
v_fst_4520_ = lean_ctor_get(v_val_4516_, 0);
lean_inc(v_fst_4520_);
v_snd_4521_ = lean_ctor_get(v_val_4516_, 1);
lean_inc(v_snd_4521_);
lean_dec(v_val_4516_);
v___x_4522_ = lean_box(v_closed_4513_);
lean_inc(v_a_4478_);
v___f_4523_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__2___boxed), 15, 13);
lean_closure_set(v___f_4523_, 0, v_snd_4521_);
lean_closure_set(v___f_4523_, 1, v_waiters_4505_);
lean_closure_set(v___f_4523_, 2, v_capacity_4506_);
lean_closure_set(v___f_4523_, 3, v_size_4507_);
lean_closure_set(v___f_4523_, 4, v_buffer_4508_);
lean_closure_set(v___f_4523_, 5, v_write_4509_);
lean_closure_set(v___f_4523_, 6, v_read_4510_);
lean_closure_set(v___f_4523_, 7, v_receivers_4511_);
lean_closure_set(v___f_4523_, 8, v_nextId_4512_);
lean_closure_set(v___f_4523_, 9, v___x_4522_);
lean_closure_set(v___f_4523_, 10, v_pos_4514_);
lean_closure_set(v___f_4523_, 11, v___f_4499_);
lean_closure_set(v___f_4523_, 12, v_a_4478_);
v___x_4524_ = lean_unsigned_to_nat(0u);
v___x_4525_ = lean_box(v___x_4479_);
v___x_4526_ = lean_io_promise_resolve(v___x_4525_, v_fst_4520_);
lean_dec(v_fst_4520_);
if (v_isShared_4494_ == 0)
{
lean_ctor_set(v___x_4493_, 0, v___x_4526_);
v___x_4528_ = v___x_4493_;
goto v_reusejp_4527_;
}
else
{
lean_object* v_reuseFailAlloc_4533_; 
v_reuseFailAlloc_4533_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4533_, 0, v___x_4526_);
v___x_4528_ = v_reuseFailAlloc_4533_;
goto v_reusejp_4527_;
}
v_reusejp_4527_:
{
lean_object* v___x_4530_; 
if (v_isShared_4519_ == 0)
{
lean_ctor_set_tag(v___x_4518_, 0);
lean_ctor_set(v___x_4518_, 0, v___x_4528_);
v___x_4530_ = v___x_4518_;
goto v_reusejp_4529_;
}
else
{
lean_object* v_reuseFailAlloc_4532_; 
v_reuseFailAlloc_4532_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4532_, 0, v___x_4528_);
v___x_4530_ = v_reuseFailAlloc_4532_;
goto v_reusejp_4529_;
}
v_reusejp_4529_:
{
lean_object* v___x_4531_; 
v___x_4531_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4524_, v_a_4476_, v___x_4530_, v___f_4523_);
return v___x_4531_;
}
}
}
}
else
{
lean_object* v___x_4535_; lean_object* v___x_4536_; 
lean_dec(v___x_4515_);
lean_dec_ref(v___f_4499_);
lean_del_object(v___x_4493_);
v___x_4535_ = lean_box(0);
v___x_4536_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__1(v_a_4476_, v___f_4497_, v___x_4535_, v___x_4503_, v_a_4478_);
return v___x_4536_;
}
}
}
else
{
lean_object* v___x_4537_; 
lean_dec(v_fst_4495_);
lean_del_object(v___x_4493_);
lean_dec(v_a_4491_);
lean_dec_ref(v_a_4477_);
v___x_4537_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__1___closed__0));
return v___x_4537_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__3___boxed(lean_object* v_a_4539_, lean_object* v_a_4540_, lean_object* v_a_4541_, lean_object* v___x_4542_, lean_object* v_x_4543_, lean_object* v___y_4544_){
_start:
{
uint8_t v_a_7196__boxed_4545_; uint8_t v___x_7198__boxed_4546_; lean_object* v_res_4547_; 
v_a_7196__boxed_4545_ = lean_unbox(v_a_4539_);
v___x_7198__boxed_4546_ = lean_unbox(v___x_4542_);
v_res_4547_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__3(v_a_7196__boxed_4545_, v_a_4540_, v_a_4541_, v___x_7198__boxed_4546_, v_x_4543_);
lean_dec(v_a_4541_);
return v_res_4547_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__5(lean_object* v_a_4548_, lean_object* v_a_4549_, lean_object* v_next_4550_, lean_object* v_x_4551_){
_start:
{
if (lean_ptr_tag(v_x_4551_) == 0)
{
lean_object* v_a_4553_; lean_object* v___x_4555_; uint8_t v_isShared_4556_; uint8_t v_isSharedCheck_4561_; 
lean_dec(v_next_4550_);
lean_dec_ref(v_a_4548_);
v_a_4553_ = lean_ctor_get(v_x_4551_, 0);
v_isSharedCheck_4561_ = !lean_is_exclusive(v_x_4551_);
if (v_isSharedCheck_4561_ == 0)
{
v___x_4555_ = v_x_4551_;
v_isShared_4556_ = v_isSharedCheck_4561_;
goto v_resetjp_4554_;
}
else
{
lean_inc(v_a_4553_);
lean_dec(v_x_4551_);
v___x_4555_ = lean_box(0);
v_isShared_4556_ = v_isSharedCheck_4561_;
goto v_resetjp_4554_;
}
v_resetjp_4554_:
{
lean_object* v___x_4558_; 
if (v_isShared_4556_ == 0)
{
v___x_4558_ = v___x_4555_;
goto v_reusejp_4557_;
}
else
{
lean_object* v_reuseFailAlloc_4560_; 
v_reuseFailAlloc_4560_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4560_, 0, v_a_4553_);
v___x_4558_ = v_reuseFailAlloc_4560_;
goto v_reusejp_4557_;
}
v_reusejp_4557_:
{
lean_object* v___x_4559_; 
v___x_4559_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4559_, 0, v___x_4558_);
return v___x_4559_;
}
}
}
else
{
lean_object* v_a_4562_; uint8_t v___x_4563_; 
v_a_4562_ = lean_ctor_get(v_x_4551_, 0);
lean_inc(v_a_4562_);
lean_dec_ref_known(v_x_4551_, 1);
v___x_4563_ = lean_unbox(v_a_4562_);
if (v___x_4563_ == 0)
{
lean_object* v_capacity_4564_; uint8_t v___x_4565_; lean_object* v___x_4566_; lean_object* v___f_4567_; lean_object* v___f_4568_; lean_object* v___x_4569_; lean_object* v___x_4570_; lean_object* v___x_4571_; uint8_t v___x_4572_; lean_object* v___x_4573_; 
v_capacity_4564_ = lean_ctor_get(v_a_4548_, 2);
lean_inc(v_capacity_4564_);
v___x_4565_ = 1;
v___x_4566_ = lean_box(v___x_4565_);
lean_inc(v_a_4549_);
lean_inc_n(v_a_4562_, 2);
v___f_4567_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__3___boxed), 6, 4);
lean_closure_set(v___f_4567_, 0, v_a_4562_);
lean_closure_set(v___f_4567_, 1, v_a_4548_);
lean_closure_set(v___f_4567_, 2, v_a_4549_);
lean_closure_set(v___f_4567_, 3, v___x_4566_);
lean_inc(v_next_4550_);
v___f_4568_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__4___boxed), 5, 3);
lean_closure_set(v___f_4568_, 0, v_next_4550_);
lean_closure_set(v___f_4568_, 1, v_a_4562_);
lean_closure_set(v___f_4568_, 2, v___f_4567_);
v___x_4569_ = lean_nat_mod(v_next_4550_, v_capacity_4564_);
lean_dec(v_capacity_4564_);
lean_dec(v_next_4550_);
v___x_4570_ = lean_unsigned_to_nat(0u);
v___x_4571_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg(v___x_4569_, v_a_4549_);
v___x_4572_ = lean_unbox(v_a_4562_);
lean_dec(v_a_4562_);
v___x_4573_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4570_, v___x_4572_, v___x_4571_, v___f_4568_);
return v___x_4573_;
}
else
{
lean_object* v___x_4574_; 
lean_dec(v_a_4562_);
lean_dec(v_next_4550_);
lean_dec_ref(v_a_4548_);
v___x_4574_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__1___closed__0));
return v___x_4574_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__5___boxed(lean_object* v_a_4575_, lean_object* v_a_4576_, lean_object* v_next_4577_, lean_object* v_x_4578_, lean_object* v___y_4579_){
_start:
{
lean_object* v_res_4580_; 
v_res_4580_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__5(v_a_4575_, v_a_4576_, v_next_4577_, v_x_4578_);
lean_dec(v_a_4576_);
return v_res_4580_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__6(lean_object* v_a_4581_, lean_object* v_next_4582_, lean_object* v_x_4583_){
_start:
{
if (lean_ptr_tag(v_x_4583_) == 0)
{
lean_object* v_a_4585_; lean_object* v___x_4587_; uint8_t v_isShared_4588_; uint8_t v_isSharedCheck_4593_; 
lean_dec(v_next_4582_);
v_a_4585_ = lean_ctor_get(v_x_4583_, 0);
v_isSharedCheck_4593_ = !lean_is_exclusive(v_x_4583_);
if (v_isSharedCheck_4593_ == 0)
{
v___x_4587_ = v_x_4583_;
v_isShared_4588_ = v_isSharedCheck_4593_;
goto v_resetjp_4586_;
}
else
{
lean_inc(v_a_4585_);
lean_dec(v_x_4583_);
v___x_4587_ = lean_box(0);
v_isShared_4588_ = v_isSharedCheck_4593_;
goto v_resetjp_4586_;
}
v_resetjp_4586_:
{
lean_object* v___x_4590_; 
if (v_isShared_4588_ == 0)
{
v___x_4590_ = v___x_4587_;
goto v_reusejp_4589_;
}
else
{
lean_object* v_reuseFailAlloc_4592_; 
v_reuseFailAlloc_4592_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4592_, 0, v_a_4585_);
v___x_4590_ = v_reuseFailAlloc_4592_;
goto v_reusejp_4589_;
}
v_reusejp_4589_:
{
lean_object* v___x_4591_; 
v___x_4591_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4591_, 0, v___x_4590_);
return v___x_4591_;
}
}
}
else
{
lean_object* v_a_4594_; lean_object* v___f_4595_; lean_object* v___x_4596_; uint8_t v___x_4597_; lean_object* v___x_4598_; lean_object* v___x_4599_; 
v_a_4594_ = lean_ctor_get(v_x_4583_, 0);
lean_inc(v_a_4594_);
lean_dec_ref_known(v_x_4583_, 1);
lean_inc(v_a_4581_);
v___f_4595_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__5___boxed), 5, 3);
lean_closure_set(v___f_4595_, 0, v_a_4594_);
lean_closure_set(v___f_4595_, 1, v_a_4581_);
lean_closure_set(v___f_4595_, 2, v_next_4582_);
v___x_4596_ = lean_unsigned_to_nat(0u);
v___x_4597_ = 0;
v___x_4598_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg(v_a_4581_);
v___x_4599_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4596_, v___x_4597_, v___x_4598_, v___f_4595_);
return v___x_4599_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__6___boxed(lean_object* v_a_4600_, lean_object* v_next_4601_, lean_object* v_x_4602_, lean_object* v___y_4603_){
_start:
{
lean_object* v_res_4604_; 
v_res_4604_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__6(v_a_4600_, v_next_4601_, v_x_4602_);
lean_dec(v_a_4600_);
return v_res_4604_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg(lean_object* v_next_4605_, lean_object* v_a_4606_){
_start:
{
lean_object* v___f_4608_; lean_object* v___x_4609_; uint8_t v___x_4610_; lean_object* v___x_4611_; lean_object* v___x_4612_; lean_object* v___x_4613_; lean_object* v___x_4614_; 
lean_inc(v_a_4606_);
v___f_4608_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__6___boxed), 4, 2);
lean_closure_set(v___f_4608_, 0, v_a_4606_);
lean_closure_set(v___f_4608_, 1, v_next_4605_);
v___x_4609_ = lean_unsigned_to_nat(0u);
v___x_4610_ = 0;
v___x_4611_ = lean_st_ref_get(v_a_4606_);
v___x_4612_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4612_, 0, v___x_4611_);
v___x_4613_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4613_, 0, v___x_4612_);
v___x_4614_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4609_, v___x_4610_, v___x_4613_, v___f_4608_);
return v___x_4614_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___boxed(lean_object* v_next_4615_, lean_object* v_a_4616_, lean_object* v___y_4617_){
_start:
{
lean_object* v_res_4618_; 
v_res_4618_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg(v_next_4615_, v_a_4616_);
lean_dec(v_a_4616_);
return v_res_4618_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__2(lean_object* v_receiverId_4619_, lean_object* v_a_4620_, lean_object* v_x_4621_){
_start:
{
if (lean_ptr_tag(v_x_4621_) == 0)
{
lean_object* v_a_4623_; lean_object* v___x_4625_; uint8_t v_isShared_4626_; uint8_t v_isSharedCheck_4631_; 
lean_dec(v_receiverId_4619_);
v_a_4623_ = lean_ctor_get(v_x_4621_, 0);
v_isSharedCheck_4631_ = !lean_is_exclusive(v_x_4621_);
if (v_isSharedCheck_4631_ == 0)
{
v___x_4625_ = v_x_4621_;
v_isShared_4626_ = v_isSharedCheck_4631_;
goto v_resetjp_4624_;
}
else
{
lean_inc(v_a_4623_);
lean_dec(v_x_4621_);
v___x_4625_ = lean_box(0);
v_isShared_4626_ = v_isSharedCheck_4631_;
goto v_resetjp_4624_;
}
v_resetjp_4624_:
{
lean_object* v___x_4628_; 
if (v_isShared_4626_ == 0)
{
v___x_4628_ = v___x_4625_;
goto v_reusejp_4627_;
}
else
{
lean_object* v_reuseFailAlloc_4630_; 
v_reuseFailAlloc_4630_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4630_, 0, v_a_4623_);
v___x_4628_ = v_reuseFailAlloc_4630_;
goto v_reusejp_4627_;
}
v_reusejp_4627_:
{
lean_object* v___x_4629_; 
v___x_4629_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4629_, 0, v___x_4628_);
return v___x_4629_;
}
}
}
else
{
lean_object* v_a_4632_; lean_object* v_receivers_4633_; lean_object* v___x_4634_; 
v_a_4632_ = lean_ctor_get(v_x_4621_, 0);
lean_inc(v_a_4632_);
lean_dec_ref_known(v_x_4621_, 1);
v_receivers_4633_ = lean_ctor_get(v_a_4632_, 7);
lean_inc(v_receivers_4633_);
lean_dec(v_a_4632_);
v___x_4634_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(v_receivers_4633_, v_receiverId_4619_);
if (lean_obj_tag(v___x_4634_) == 1)
{
lean_object* v_val_4635_; lean_object* v___f_4636_; lean_object* v___x_4637_; uint8_t v___x_4638_; lean_object* v___x_4639_; lean_object* v___x_4640_; 
v_val_4635_ = lean_ctor_get(v___x_4634_, 0);
lean_inc(v_val_4635_);
lean_dec_ref_known(v___x_4634_, 1);
lean_inc(v_a_4620_);
v___f_4636_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__1___boxed), 5, 3);
lean_closure_set(v___f_4636_, 0, v_a_4620_);
lean_closure_set(v___f_4636_, 1, v_receiverId_4619_);
lean_closure_set(v___f_4636_, 2, v_receivers_4633_);
v___x_4637_ = lean_unsigned_to_nat(0u);
v___x_4638_ = 0;
v___x_4639_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg(v_val_4635_, v_a_4620_);
v___x_4640_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4637_, v___x_4638_, v___x_4639_, v___f_4636_);
return v___x_4640_;
}
else
{
lean_object* v___x_4641_; 
lean_dec(v___x_4634_);
lean_dec(v_receivers_4633_);
lean_dec(v_receiverId_4619_);
v___x_4641_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__1___closed__0));
return v___x_4641_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__2___boxed(lean_object* v_receiverId_4642_, lean_object* v_a_4643_, lean_object* v_x_4644_, lean_object* v___y_4645_){
_start:
{
lean_object* v_res_4646_; 
v_res_4646_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__2(v_receiverId_4642_, v_a_4643_, v_x_4644_);
lean_dec(v_a_4643_);
return v_res_4646_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg(lean_object* v_receiverId_4647_, lean_object* v_a_4648_){
_start:
{
lean_object* v___f_4650_; lean_object* v___x_4651_; uint8_t v___x_4652_; lean_object* v___x_4653_; lean_object* v___x_4654_; lean_object* v___x_4655_; lean_object* v___x_4656_; 
lean_inc(v_a_4648_);
v___f_4650_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_4650_, 0, v_receiverId_4647_);
lean_closure_set(v___f_4650_, 1, v_a_4648_);
v___x_4651_ = lean_unsigned_to_nat(0u);
v___x_4652_ = 0;
v___x_4653_ = lean_st_ref_get(v_a_4648_);
v___x_4654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4654_, 0, v___x_4653_);
v___x_4655_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4655_, 0, v___x_4654_);
v___x_4656_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4651_, v___x_4652_, v___x_4655_, v___f_4650_);
return v___x_4656_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___boxed(lean_object* v_receiverId_4657_, lean_object* v_a_4658_, lean_object* v___y_4659_){
_start:
{
lean_object* v_res_4660_; 
v_res_4660_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg(v_receiverId_4657_, v_a_4658_);
lean_dec(v_a_4658_);
return v_res_4660_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__5(lean_object* v_id_4665_, lean_object* v___y_4666_, lean_object* v___f_4667_, lean_object* v_x_4668_){
_start:
{
if (lean_ptr_tag(v_x_4668_) == 0)
{
lean_object* v_a_4670_; lean_object* v___x_4672_; uint8_t v_isShared_4673_; uint8_t v_isSharedCheck_4678_; 
lean_dec_ref(v___f_4667_);
lean_dec(v_id_4665_);
v_a_4670_ = lean_ctor_get(v_x_4668_, 0);
v_isSharedCheck_4678_ = !lean_is_exclusive(v_x_4668_);
if (v_isSharedCheck_4678_ == 0)
{
v___x_4672_ = v_x_4668_;
v_isShared_4673_ = v_isSharedCheck_4678_;
goto v_resetjp_4671_;
}
else
{
lean_inc(v_a_4670_);
lean_dec(v_x_4668_);
v___x_4672_ = lean_box(0);
v_isShared_4673_ = v_isSharedCheck_4678_;
goto v_resetjp_4671_;
}
v_resetjp_4671_:
{
lean_object* v___x_4675_; 
if (v_isShared_4673_ == 0)
{
v___x_4675_ = v___x_4672_;
goto v_reusejp_4674_;
}
else
{
lean_object* v_reuseFailAlloc_4677_; 
v_reuseFailAlloc_4677_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4677_, 0, v_a_4670_);
v___x_4675_ = v_reuseFailAlloc_4677_;
goto v_reusejp_4674_;
}
v_reusejp_4674_:
{
lean_object* v___x_4676_; 
v___x_4676_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4676_, 0, v___x_4675_);
return v___x_4676_;
}
}
}
else
{
lean_object* v_a_4679_; uint8_t v___x_4680_; 
v_a_4679_ = lean_ctor_get(v_x_4668_, 0);
lean_inc(v_a_4679_);
lean_dec_ref_known(v_x_4668_, 1);
v___x_4680_ = lean_unbox(v_a_4679_);
lean_dec(v_a_4679_);
if (v___x_4680_ == 0)
{
lean_object* v___x_4681_; 
lean_dec_ref(v___f_4667_);
lean_dec(v_id_4665_);
v___x_4681_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__5___closed__1));
return v___x_4681_;
}
else
{
lean_object* v___x_4682_; uint8_t v___x_4683_; lean_object* v___x_4684_; lean_object* v___x_4685_; 
v___x_4682_ = lean_unsigned_to_nat(0u);
v___x_4683_ = 0;
v___x_4684_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg(v_id_4665_, v___y_4666_);
v___x_4685_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4682_, v___x_4683_, v___x_4684_, v___f_4667_);
return v___x_4685_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__5___boxed(lean_object* v_id_4686_, lean_object* v___y_4687_, lean_object* v___f_4688_, lean_object* v_x_4689_, lean_object* v___y_4690_){
_start:
{
lean_object* v_res_4691_; 
v_res_4691_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__5(v_id_4686_, v___y_4687_, v___f_4688_, v_x_4689_);
lean_dec(v___y_4687_);
return v_res_4691_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__6(lean_object* v_val_4692_, lean_object* v_x_4693_){
_start:
{
if (lean_ptr_tag(v_x_4693_) == 0)
{
lean_object* v_a_4695_; lean_object* v___x_4697_; uint8_t v_isShared_4698_; uint8_t v_isSharedCheck_4703_; 
v_a_4695_ = lean_ctor_get(v_x_4693_, 0);
v_isSharedCheck_4703_ = !lean_is_exclusive(v_x_4693_);
if (v_isSharedCheck_4703_ == 0)
{
v___x_4697_ = v_x_4693_;
v_isShared_4698_ = v_isSharedCheck_4703_;
goto v_resetjp_4696_;
}
else
{
lean_inc(v_a_4695_);
lean_dec(v_x_4693_);
v___x_4697_ = lean_box(0);
v_isShared_4698_ = v_isSharedCheck_4703_;
goto v_resetjp_4696_;
}
v_resetjp_4696_:
{
lean_object* v___x_4700_; 
if (v_isShared_4698_ == 0)
{
v___x_4700_ = v___x_4697_;
goto v_reusejp_4699_;
}
else
{
lean_object* v_reuseFailAlloc_4702_; 
v_reuseFailAlloc_4702_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4702_, 0, v_a_4695_);
v___x_4700_ = v_reuseFailAlloc_4702_;
goto v_reusejp_4699_;
}
v_reusejp_4699_:
{
lean_object* v___x_4701_; 
v___x_4701_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4701_, 0, v___x_4700_);
return v___x_4701_;
}
}
}
else
{
lean_object* v_a_4704_; lean_object* v___x_4706_; uint8_t v_isShared_4707_; uint8_t v_isSharedCheck_4715_; 
v_a_4704_ = lean_ctor_get(v_x_4693_, 0);
v_isSharedCheck_4715_ = !lean_is_exclusive(v_x_4693_);
if (v_isSharedCheck_4715_ == 0)
{
v___x_4706_ = v_x_4693_;
v_isShared_4707_ = v_isSharedCheck_4715_;
goto v_resetjp_4705_;
}
else
{
lean_inc(v_a_4704_);
lean_dec(v_x_4693_);
v___x_4706_ = lean_box(0);
v_isShared_4707_ = v_isSharedCheck_4715_;
goto v_resetjp_4705_;
}
v_resetjp_4705_:
{
lean_object* v_pos_4708_; uint8_t v___x_4709_; lean_object* v___x_4710_; lean_object* v___x_4712_; 
v_pos_4708_ = lean_ctor_get(v_a_4704_, 1);
lean_inc(v_pos_4708_);
lean_dec(v_a_4704_);
v___x_4709_ = lean_nat_dec_eq(v_pos_4708_, v_val_4692_);
lean_dec(v_pos_4708_);
v___x_4710_ = lean_box(v___x_4709_);
if (v_isShared_4707_ == 0)
{
lean_ctor_set(v___x_4706_, 0, v___x_4710_);
v___x_4712_ = v___x_4706_;
goto v_reusejp_4711_;
}
else
{
lean_object* v_reuseFailAlloc_4714_; 
v_reuseFailAlloc_4714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4714_, 0, v___x_4710_);
v___x_4712_ = v_reuseFailAlloc_4714_;
goto v_reusejp_4711_;
}
v_reusejp_4711_:
{
lean_object* v___x_4713_; 
v___x_4713_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4713_, 0, v___x_4712_);
return v___x_4713_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__6___boxed(lean_object* v_val_4716_, lean_object* v_x_4717_, lean_object* v___y_4718_){
_start:
{
lean_object* v_res_4719_; 
v_res_4719_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__6(v_val_4716_, v_x_4717_);
lean_dec(v_val_4716_);
return v_res_4719_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__7(lean_object* v___x_4720_, uint8_t v_closed_4721_, lean_object* v___f_4722_, lean_object* v_x_4723_){
_start:
{
if (lean_ptr_tag(v_x_4723_) == 0)
{
lean_object* v_a_4725_; lean_object* v___x_4727_; uint8_t v_isShared_4728_; uint8_t v_isSharedCheck_4733_; 
lean_dec_ref(v___f_4722_);
lean_dec(v___x_4720_);
v_a_4725_ = lean_ctor_get(v_x_4723_, 0);
v_isSharedCheck_4733_ = !lean_is_exclusive(v_x_4723_);
if (v_isSharedCheck_4733_ == 0)
{
v___x_4727_ = v_x_4723_;
v_isShared_4728_ = v_isSharedCheck_4733_;
goto v_resetjp_4726_;
}
else
{
lean_inc(v_a_4725_);
lean_dec(v_x_4723_);
v___x_4727_ = lean_box(0);
v_isShared_4728_ = v_isSharedCheck_4733_;
goto v_resetjp_4726_;
}
v_resetjp_4726_:
{
lean_object* v___x_4730_; 
if (v_isShared_4728_ == 0)
{
v___x_4730_ = v___x_4727_;
goto v_reusejp_4729_;
}
else
{
lean_object* v_reuseFailAlloc_4732_; 
v_reuseFailAlloc_4732_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4732_, 0, v_a_4725_);
v___x_4730_ = v_reuseFailAlloc_4732_;
goto v_reusejp_4729_;
}
v_reusejp_4729_:
{
lean_object* v___x_4731_; 
v___x_4731_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4731_, 0, v___x_4730_);
return v___x_4731_;
}
}
}
else
{
lean_object* v_a_4734_; lean_object* v___x_4736_; uint8_t v_isShared_4737_; uint8_t v_isSharedCheck_4744_; 
v_a_4734_ = lean_ctor_get(v_x_4723_, 0);
v_isSharedCheck_4744_ = !lean_is_exclusive(v_x_4723_);
if (v_isSharedCheck_4744_ == 0)
{
v___x_4736_ = v_x_4723_;
v_isShared_4737_ = v_isSharedCheck_4744_;
goto v_resetjp_4735_;
}
else
{
lean_inc(v_a_4734_);
lean_dec(v_x_4723_);
v___x_4736_ = lean_box(0);
v_isShared_4737_ = v_isSharedCheck_4744_;
goto v_resetjp_4735_;
}
v_resetjp_4735_:
{
lean_object* v___x_4738_; lean_object* v___x_4740_; 
v___x_4738_ = lean_st_ref_get(v_a_4734_);
lean_dec(v_a_4734_);
if (v_isShared_4737_ == 0)
{
lean_ctor_set(v___x_4736_, 0, v___x_4738_);
v___x_4740_ = v___x_4736_;
goto v_reusejp_4739_;
}
else
{
lean_object* v_reuseFailAlloc_4743_; 
v_reuseFailAlloc_4743_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4743_, 0, v___x_4738_);
v___x_4740_ = v_reuseFailAlloc_4743_;
goto v_reusejp_4739_;
}
v_reusejp_4739_:
{
lean_object* v___x_4741_; lean_object* v___x_4742_; 
v___x_4741_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4741_, 0, v___x_4740_);
v___x_4742_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4720_, v_closed_4721_, v___x_4741_, v___f_4722_);
return v___x_4742_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__7___boxed(lean_object* v___x_4745_, lean_object* v_closed_4746_, lean_object* v___f_4747_, lean_object* v_x_4748_, lean_object* v___y_4749_){
_start:
{
uint8_t v_closed_boxed_4750_; lean_object* v_res_4751_; 
v_closed_boxed_4750_ = lean_unbox(v_closed_4746_);
v_res_4751_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__7(v___x_4745_, v_closed_boxed_4750_, v___f_4747_, v_x_4748_);
return v_res_4751_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__8(lean_object* v_id_4752_, lean_object* v___x_4753_, lean_object* v___y_4754_, lean_object* v_x_4755_){
_start:
{
if (lean_ptr_tag(v_x_4755_) == 0)
{
lean_object* v_a_4757_; lean_object* v___x_4759_; uint8_t v_isShared_4760_; uint8_t v_isSharedCheck_4765_; 
lean_dec(v___x_4753_);
v_a_4757_ = lean_ctor_get(v_x_4755_, 0);
v_isSharedCheck_4765_ = !lean_is_exclusive(v_x_4755_);
if (v_isSharedCheck_4765_ == 0)
{
v___x_4759_ = v_x_4755_;
v_isShared_4760_ = v_isSharedCheck_4765_;
goto v_resetjp_4758_;
}
else
{
lean_inc(v_a_4757_);
lean_dec(v_x_4755_);
v___x_4759_ = lean_box(0);
v_isShared_4760_ = v_isSharedCheck_4765_;
goto v_resetjp_4758_;
}
v_resetjp_4758_:
{
lean_object* v___x_4762_; 
if (v_isShared_4760_ == 0)
{
v___x_4762_ = v___x_4759_;
goto v_reusejp_4761_;
}
else
{
lean_object* v_reuseFailAlloc_4764_; 
v_reuseFailAlloc_4764_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4764_, 0, v_a_4757_);
v___x_4762_ = v_reuseFailAlloc_4764_;
goto v_reusejp_4761_;
}
v_reusejp_4761_:
{
lean_object* v___x_4763_; 
v___x_4763_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4763_, 0, v___x_4762_);
return v___x_4763_;
}
}
}
else
{
lean_object* v_a_4766_; lean_object* v___x_4768_; uint8_t v_isShared_4769_; uint8_t v_isSharedCheck_4796_; 
v_a_4766_ = lean_ctor_get(v_x_4755_, 0);
v_isSharedCheck_4796_ = !lean_is_exclusive(v_x_4755_);
if (v_isSharedCheck_4796_ == 0)
{
v___x_4768_ = v_x_4755_;
v_isShared_4769_ = v_isSharedCheck_4796_;
goto v_resetjp_4767_;
}
else
{
lean_inc(v_a_4766_);
lean_dec(v_x_4755_);
v___x_4768_ = lean_box(0);
v_isShared_4769_ = v_isSharedCheck_4796_;
goto v_resetjp_4767_;
}
v_resetjp_4767_:
{
lean_object* v_capacity_4770_; lean_object* v_size_4771_; lean_object* v_receivers_4772_; uint8_t v_closed_4773_; 
v_capacity_4770_ = lean_ctor_get(v_a_4766_, 2);
lean_inc(v_capacity_4770_);
v_size_4771_ = lean_ctor_get(v_a_4766_, 3);
lean_inc(v_size_4771_);
v_receivers_4772_ = lean_ctor_get(v_a_4766_, 7);
lean_inc(v_receivers_4772_);
v_closed_4773_ = lean_ctor_get_uint8(v_a_4766_, sizeof(void*)*10);
lean_dec(v_a_4766_);
if (v_closed_4773_ == 0)
{
lean_object* v___x_4774_; 
v___x_4774_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(v_receivers_4772_, v_id_4752_);
lean_dec(v_receivers_4772_);
if (lean_obj_tag(v___x_4774_) == 1)
{
lean_object* v_val_4775_; lean_object* v___x_4777_; uint8_t v_isShared_4778_; uint8_t v_isSharedCheck_4793_; 
v_val_4775_ = lean_ctor_get(v___x_4774_, 0);
v_isSharedCheck_4793_ = !lean_is_exclusive(v___x_4774_);
if (v_isSharedCheck_4793_ == 0)
{
v___x_4777_ = v___x_4774_;
v_isShared_4778_ = v_isSharedCheck_4793_;
goto v_resetjp_4776_;
}
else
{
lean_inc(v_val_4775_);
lean_dec(v___x_4774_);
v___x_4777_ = lean_box(0);
v_isShared_4778_ = v_isSharedCheck_4793_;
goto v_resetjp_4776_;
}
v_resetjp_4776_:
{
uint8_t v___x_4779_; 
v___x_4779_ = lean_nat_dec_eq(v_size_4771_, v___x_4753_);
lean_dec(v_size_4771_);
if (v___x_4779_ == 0)
{
lean_object* v___f_4780_; lean_object* v___x_4781_; lean_object* v___f_4782_; lean_object* v___x_4783_; lean_object* v___x_4784_; lean_object* v___x_4785_; 
lean_del_object(v___x_4777_);
lean_del_object(v___x_4768_);
lean_inc(v_val_4775_);
v___f_4780_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__6___boxed), 3, 1);
lean_closure_set(v___f_4780_, 0, v_val_4775_);
v___x_4781_ = lean_box(v_closed_4773_);
lean_inc(v___x_4753_);
v___f_4782_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__7___boxed), 5, 3);
lean_closure_set(v___f_4782_, 0, v___x_4753_);
lean_closure_set(v___f_4782_, 1, v___x_4781_);
lean_closure_set(v___f_4782_, 2, v___f_4780_);
v___x_4783_ = lean_nat_mod(v_val_4775_, v_capacity_4770_);
lean_dec(v_capacity_4770_);
lean_dec(v_val_4775_);
v___x_4784_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg(v___x_4783_, v___y_4754_);
v___x_4785_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4753_, v___x_4779_, v___x_4784_, v___f_4782_);
return v___x_4785_;
}
else
{
lean_object* v___x_4786_; lean_object* v___x_4788_; 
lean_dec(v_val_4775_);
lean_dec(v_capacity_4770_);
lean_dec(v___x_4753_);
v___x_4786_ = lean_box(v_closed_4773_);
if (v_isShared_4769_ == 0)
{
lean_ctor_set(v___x_4768_, 0, v___x_4786_);
v___x_4788_ = v___x_4768_;
goto v_reusejp_4787_;
}
else
{
lean_object* v_reuseFailAlloc_4792_; 
v_reuseFailAlloc_4792_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4792_, 0, v___x_4786_);
v___x_4788_ = v_reuseFailAlloc_4792_;
goto v_reusejp_4787_;
}
v_reusejp_4787_:
{
lean_object* v___x_4790_; 
if (v_isShared_4778_ == 0)
{
lean_ctor_set_tag(v___x_4777_, 0);
lean_ctor_set(v___x_4777_, 0, v___x_4788_);
v___x_4790_ = v___x_4777_;
goto v_reusejp_4789_;
}
else
{
lean_object* v_reuseFailAlloc_4791_; 
v_reuseFailAlloc_4791_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4791_, 0, v___x_4788_);
v___x_4790_ = v_reuseFailAlloc_4791_;
goto v_reusejp_4789_;
}
v_reusejp_4789_:
{
return v___x_4790_;
}
}
}
}
}
else
{
lean_object* v___x_4794_; 
lean_dec(v___x_4774_);
lean_dec(v_size_4771_);
lean_dec(v_capacity_4770_);
lean_del_object(v___x_4768_);
lean_dec(v___x_4753_);
v___x_4794_ = ((lean_object*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___closed__1));
return v___x_4794_;
}
}
else
{
lean_object* v___x_4795_; 
lean_dec(v_receivers_4772_);
lean_dec(v_size_4771_);
lean_dec(v_capacity_4770_);
lean_del_object(v___x_4768_);
lean_dec(v___x_4753_);
v___x_4795_ = ((lean_object*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___closed__1));
return v___x_4795_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__8___boxed(lean_object* v_id_4797_, lean_object* v___x_4798_, lean_object* v___y_4799_, lean_object* v_x_4800_, lean_object* v___y_4801_){
_start:
{
lean_object* v_res_4802_; 
v_res_4802_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__8(v_id_4797_, v___x_4798_, v___y_4799_, v_x_4800_);
lean_dec(v___y_4799_);
lean_dec(v_id_4797_);
return v_res_4802_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__9(lean_object* v_id_4803_, lean_object* v___f_4804_, lean_object* v___y_4805_){
_start:
{
lean_object* v___f_4807_; lean_object* v___x_4808_; lean_object* v___f_4809_; uint8_t v___x_4810_; lean_object* v___x_4811_; lean_object* v___x_4812_; lean_object* v___x_4813_; lean_object* v___x_4814_; lean_object* v___x_4815_; 
lean_inc_n(v___y_4805_, 2);
lean_inc(v_id_4803_);
v___f_4807_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__5___boxed), 5, 3);
lean_closure_set(v___f_4807_, 0, v_id_4803_);
lean_closure_set(v___f_4807_, 1, v___y_4805_);
lean_closure_set(v___f_4807_, 2, v___f_4804_);
v___x_4808_ = lean_unsigned_to_nat(0u);
v___f_4809_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__8___boxed), 5, 3);
lean_closure_set(v___f_4809_, 0, v_id_4803_);
lean_closure_set(v___f_4809_, 1, v___x_4808_);
lean_closure_set(v___f_4809_, 2, v___y_4805_);
v___x_4810_ = 0;
v___x_4811_ = lean_st_ref_get(v___y_4805_);
v___x_4812_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4812_, 0, v___x_4811_);
v___x_4813_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4813_, 0, v___x_4812_);
v___x_4814_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4808_, v___x_4810_, v___x_4813_, v___f_4809_);
v___x_4815_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4808_, v___x_4810_, v___x_4814_, v___f_4807_);
return v___x_4815_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__9___boxed(lean_object* v_id_4816_, lean_object* v___f_4817_, lean_object* v___y_4818_, lean_object* v___y_4819_){
_start:
{
lean_object* v_res_4820_; 
v_res_4820_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__9(v_id_4816_, v___f_4817_, v___y_4818_);
lean_dec(v___y_4818_);
return v_res_4820_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg(lean_object* v_ch_4823_){
_start:
{
lean_object* v_state_4824_; lean_object* v_id_4825_; lean_object* v___f_4826_; lean_object* v___f_4827_; lean_object* v___f_4828_; lean_object* v___f_4829_; lean_object* v___x_4830_; lean_object* v___x_4831_; lean_object* v___x_4832_; 
v_state_4824_ = lean_ctor_get(v_ch_4823_, 0);
lean_inc_ref_n(v_state_4824_, 2);
v_id_4825_ = lean_ctor_get(v_ch_4823_, 1);
lean_inc(v_id_4825_);
v___f_4826_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___closed__0));
v___f_4827_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_4827_, 0, v_ch_4823_);
v___f_4828_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___closed__1));
v___f_4829_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__9___boxed), 4, 2);
lean_closure_set(v___f_4829_, 0, v_id_4825_);
lean_closure_set(v___f_4829_, 1, v___f_4828_);
v___x_4830_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___boxed), 5, 4);
lean_closure_set(v___x_4830_, 0, lean_box(0));
lean_closure_set(v___x_4830_, 1, lean_box(0));
lean_closure_set(v___x_4830_, 2, v_state_4824_);
lean_closure_set(v___x_4830_, 3, v___f_4829_);
v___x_4831_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___boxed), 5, 4);
lean_closure_set(v___x_4831_, 0, lean_box(0));
lean_closure_set(v___x_4831_, 1, lean_box(0));
lean_closure_set(v___x_4831_, 2, v_state_4824_);
lean_closure_set(v___x_4831_, 3, v___f_4826_);
v___x_4832_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4832_, 0, v___x_4830_);
lean_ctor_set(v___x_4832_, 1, v___f_4827_);
lean_ctor_set(v___x_4832_, 2, v___x_4831_);
return v___x_4832_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector(lean_object* v_00_u03b1_4833_, lean_object* v_ch_4834_){
_start:
{
lean_object* v___x_4835_; 
v___x_4835_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg(v_ch_4834_);
return v___x_4835_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0(lean_object* v_00_u03b1_4836_, lean_object* v_receiverId_4837_, lean_object* v_a_4838_){
_start:
{
lean_object* v___x_4840_; 
v___x_4840_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg(v_receiverId_4837_, v_a_4838_);
return v___x_4840_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___boxed(lean_object* v_00_u03b1_4841_, lean_object* v_receiverId_4842_, lean_object* v_a_4843_, lean_object* v___y_4844_){
_start:
{
lean_object* v_res_4845_; 
v_res_4845_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0(v_00_u03b1_4841_, v_receiverId_4842_, v_a_4843_);
lean_dec(v_a_4843_);
return v_res_4845_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3(lean_object* v_00_u03b1_4846_, lean_object* v_q_4847_, lean_object* v___y_4848_){
_start:
{
lean_object* v___x_4850_; 
v___x_4850_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg(v_q_4847_, v___y_4848_);
return v___x_4850_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___boxed(lean_object* v_00_u03b1_4851_, lean_object* v_q_4852_, lean_object* v___y_4853_, lean_object* v___y_4854_){
_start:
{
lean_object* v_res_4855_; 
v_res_4855_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3(v_00_u03b1_4851_, v_q_4852_, v___y_4853_);
lean_dec(v___y_4853_);
return v_res_4855_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__3(lean_object* v_00_u03b1_4856_, lean_object* v_slot_4857_, lean_object* v_next_4858_, lean_object* v_a_4859_){
_start:
{
lean_object* v___x_4861_; 
v___x_4861_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__3___redArg(v_slot_4857_, v_next_4858_);
return v___x_4861_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__3___boxed(lean_object* v_00_u03b1_4862_, lean_object* v_slot_4863_, lean_object* v_next_4864_, lean_object* v_a_4865_, lean_object* v___y_4866_){
_start:
{
lean_object* v_res_4867_; 
v_res_4867_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__3(v_00_u03b1_4862_, v_slot_4863_, v_next_4864_, v_a_4865_);
lean_dec(v_a_4865_);
lean_dec(v_next_4864_);
lean_dec(v_slot_4863_);
return v_res_4867_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4(lean_object* v_00_u03b1_4868_, lean_object* v_a_4869_){
_start:
{
lean_object* v___x_4871_; 
v___x_4871_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg(v_a_4869_);
return v___x_4871_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___boxed(lean_object* v_00_u03b1_4872_, lean_object* v_a_4873_, lean_object* v___y_4874_){
_start:
{
lean_object* v_res_4875_; 
v_res_4875_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4(v_00_u03b1_4872_, v_a_4873_);
lean_dec(v_a_4873_);
return v_res_4875_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0(lean_object* v_00_u03b1_4876_, lean_object* v_next_4877_, lean_object* v_a_4878_){
_start:
{
lean_object* v___x_4880_; 
v___x_4880_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg(v_next_4877_, v_a_4878_);
return v___x_4880_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___boxed(lean_object* v_00_u03b1_4881_, lean_object* v_next_4882_, lean_object* v_a_4883_, lean_object* v___y_4884_){
_start:
{
lean_object* v_res_4885_; 
v_res_4885_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0(v_00_u03b1_4881_, v_next_4882_, v_a_4883_);
lean_dec(v_a_4883_);
return v_res_4885_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4(lean_object* v_00_u03b1_4886_, lean_object* v_x_4887_, lean_object* v_x_4888_, lean_object* v___y_4889_){
_start:
{
lean_object* v___x_4891_; 
v___x_4891_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg(v_x_4887_, v_x_4888_);
return v___x_4891_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___boxed(lean_object* v_00_u03b1_4892_, lean_object* v_x_4893_, lean_object* v_x_4894_, lean_object* v___y_4895_, lean_object* v___y_4896_){
_start:
{
lean_object* v_res_4897_; 
v_res_4897_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4(v_00_u03b1_4892_, v_x_4893_, v_x_4894_, v___y_4895_);
lean_dec(v___y_4895_);
return v_res_4897_;
}
}
static lean_object* _init_l_Std_Broadcast_new___auto__1(void){
_start:
{
lean_object* v___x_4898_; 
v___x_4898_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__26, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__26_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__26);
return v___x_4898_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_new___redArg(lean_object* v_capacity_4899_){
_start:
{
lean_object* v___x_4901_; 
v___x_4901_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg(v_capacity_4899_);
return v___x_4901_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_new___redArg___boxed(lean_object* v_capacity_4902_, lean_object* v_a_4903_){
_start:
{
lean_object* v_res_4904_; 
v_res_4904_ = l_Std_Broadcast_new___redArg(v_capacity_4902_);
return v_res_4904_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_new(lean_object* v_00_u03b1_4905_, lean_object* v_capacity_4906_, lean_object* v_h_4907_){
_start:
{
lean_object* v___x_4909_; 
v___x_4909_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg(v_capacity_4906_);
return v___x_4909_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_new___boxed(lean_object* v_00_u03b1_4910_, lean_object* v_capacity_4911_, lean_object* v_h_4912_, lean_object* v_a_4913_){
_start:
{
lean_object* v_res_4914_; 
v_res_4914_ = l_Std_Broadcast_new(v_00_u03b1_4910_, v_capacity_4911_, v_h_4912_);
return v_res_4914_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_trySend___redArg(lean_object* v_ch_4915_, lean_object* v_v_4916_){
_start:
{
lean_object* v___x_4918_; 
v___x_4918_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg(v_ch_4915_, v_v_4916_);
return v___x_4918_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_trySend___redArg___boxed(lean_object* v_ch_4919_, lean_object* v_v_4920_, lean_object* v_a_4921_){
_start:
{
lean_object* v_res_4922_; 
v_res_4922_ = l_Std_Broadcast_trySend___redArg(v_ch_4919_, v_v_4920_);
return v_res_4922_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_trySend(lean_object* v_00_u03b1_4923_, lean_object* v_ch_4924_, lean_object* v_v_4925_){
_start:
{
lean_object* v___x_4927_; 
v___x_4927_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg(v_ch_4924_, v_v_4925_);
return v___x_4927_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_trySend___boxed(lean_object* v_00_u03b1_4928_, lean_object* v_ch_4929_, lean_object* v_v_4930_, lean_object* v_a_4931_){
_start:
{
lean_object* v_res_4932_; 
v_res_4932_ = l_Std_Broadcast_trySend(v_00_u03b1_4928_, v_ch_4929_, v_v_4930_);
return v_res_4932_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Broadcast_subscribe___redArg(lean_object* v_ch_4933_){
_start:
{
lean_object* v___y_4935_; uint8_t v___y_4936_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg(v_ch_4933_);
v___y_4935_ = _res.v0;
v___y_4936_ = _res.v1;
}
if (v___y_4936_ == 0)
{
uint8_t v_tag_4937_; 
v_tag_4937_ = 0;
struct lean_results_1 _res = {v___y_4935_, v_tag_4937_};
return _res;
}
else
{
uint8_t v_tag_4938_; 
v_tag_4938_ = 1;
struct lean_results_1 _res = {v___y_4935_, v_tag_4938_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_subscribe___redArg___boxed(lean_object* v_ch_4939_, lean_object* v_a_4940_){
_start:
{
lean_object* v_res_4941_; 
{
struct lean_results_1 _res = l_Std_Broadcast_subscribe___redArg(v_ch_4939_);
v_res_4941_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4941_, 0, _res.v0);
}
return v_res_4941_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Broadcast_subscribe(lean_object* v_00_u03b1_4942_, lean_object* v_ch_4943_){
_start:
{
lean_object* v___y_4945_; uint8_t v___y_4946_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg(v_ch_4943_);
v___y_4945_ = _res.v0;
v___y_4946_ = _res.v1;
}
if (v___y_4946_ == 0)
{
uint8_t v_tag_4947_; 
v_tag_4947_ = 0;
struct lean_results_1 _res = {v___y_4945_, v_tag_4947_};
return _res;
}
else
{
uint8_t v_tag_4948_; 
v_tag_4948_ = 1;
struct lean_results_1 _res = {v___y_4945_, v_tag_4948_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_subscribe___boxed(lean_object* v_00_u03b1_4949_, lean_object* v_ch_4950_, lean_object* v_a_4951_){
_start:
{
lean_object* v_res_4952_; 
{
struct lean_results_1 _res = l_Std_Broadcast_subscribe(v_00_u03b1_4949_, v_ch_4950_);
v_res_4952_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4952_, 0, _res.v0);
}
return v_res_4952_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Broadcast_close___redArg(lean_object* v_ch_4953_){
_start:
{
lean_object* v___y_4955_; uint8_t v___y_4956_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg(v_ch_4953_);
v___y_4955_ = _res.v0;
v___y_4956_ = _res.v1;
}
if (v___y_4956_ == 0)
{
uint8_t v_tag_4957_; 
v_tag_4957_ = 0;
struct lean_results_1 _res = {v___y_4955_, v_tag_4957_};
return _res;
}
else
{
uint8_t v___x_4958_; 
v___x_4958_ = lean_unbox(v___y_4955_);
lean_dec(v___y_4955_);
switch(v___x_4958_)
{
case 0:
{
lean_object* v___x_4959_; uint8_t v_tag_4960_; 
v___x_4959_ = ((lean_object*)(l_Std_instMonadLiftBroadcastIO___lam__0___closed__0));
v_tag_4960_ = 1;
struct lean_results_1 _res = {v___x_4959_, v_tag_4960_};
return _res;
}
case 1:
{
lean_object* v___x_4961_; uint8_t v_tag_4962_; 
v___x_4961_ = ((lean_object*)(l_Std_instMonadLiftBroadcastIO___lam__0___closed__1));
v_tag_4962_ = 1;
struct lean_results_1 _res = {v___x_4961_, v_tag_4962_};
return _res;
}
case 2:
{
lean_object* v___x_4963_; uint8_t v_tag_4964_; 
v___x_4963_ = ((lean_object*)(l_Std_instMonadLiftBroadcastIO___lam__0___closed__2));
v_tag_4964_ = 1;
struct lean_results_1 _res = {v___x_4963_, v_tag_4964_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_close___redArg___boxed(lean_object* v_ch_4965_, lean_object* v_a_4966_){
_start:
{
lean_object* v_res_4967_; 
{
struct lean_results_1 _res = l_Std_Broadcast_close___redArg(v_ch_4965_);
v_res_4967_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4967_, 0, _res.v0);
}
return v_res_4967_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Broadcast_close(lean_object* v_00_u03b1_4968_, lean_object* v_ch_4969_){
_start:
{
lean_object* v___y_4971_; uint8_t v___y_4972_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg(v_ch_4969_);
v___y_4971_ = _res.v0;
v___y_4972_ = _res.v1;
}
if (v___y_4972_ == 0)
{
uint8_t v_tag_4973_; 
v_tag_4973_ = 0;
struct lean_results_1 _res = {v___y_4971_, v_tag_4973_};
return _res;
}
else
{
uint8_t v___x_4974_; 
v___x_4974_ = lean_unbox(v___y_4971_);
lean_dec(v___y_4971_);
switch(v___x_4974_)
{
case 0:
{
lean_object* v___x_4975_; uint8_t v_tag_4976_; 
v___x_4975_ = ((lean_object*)(l_Std_instMonadLiftBroadcastIO___lam__0___closed__0));
v_tag_4976_ = 1;
struct lean_results_1 _res = {v___x_4975_, v_tag_4976_};
return _res;
}
case 1:
{
lean_object* v___x_4977_; uint8_t v_tag_4978_; 
v___x_4977_ = ((lean_object*)(l_Std_instMonadLiftBroadcastIO___lam__0___closed__1));
v_tag_4978_ = 1;
struct lean_results_1 _res = {v___x_4977_, v_tag_4978_};
return _res;
}
case 2:
{
lean_object* v___x_4979_; uint8_t v_tag_4980_; 
v___x_4979_ = ((lean_object*)(l_Std_instMonadLiftBroadcastIO___lam__0___closed__2));
v_tag_4980_ = 1;
struct lean_results_1 _res = {v___x_4979_, v_tag_4980_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_close___boxed(lean_object* v_00_u03b1_4981_, lean_object* v_ch_4982_, lean_object* v_a_4983_){
_start:
{
lean_object* v_res_4984_; 
{
struct lean_results_1 _res = l_Std_Broadcast_close(v_00_u03b1_4981_, v_ch_4982_);
v_res_4984_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4984_, 0, _res.v0);
}
return v_res_4984_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_send___redArg___lam__0(lean_object* v_x_4985_){
_start:
{
lean_object* v___y_4988_; 
if (lean_ptr_tag(v_x_4985_) == 0)
{
lean_object* v_a_4992_; uint8_t v___x_4993_; 
v_a_4992_ = lean_ctor_get(v_x_4985_, 0);
lean_inc(v_a_4992_);
lean_dec_ref_known(v_x_4985_, 1);
v___x_4993_ = lean_unbox(v_a_4992_);
lean_dec(v_a_4992_);
switch(v___x_4993_)
{
case 0:
{
lean_object* v___x_4994_; 
v___x_4994_ = ((lean_object*)(l_Std_instToStringBroadcastError___lam__0___closed__0));
v___y_4988_ = v___x_4994_;
goto v___jp_4987_;
}
case 1:
{
lean_object* v___x_4995_; 
v___x_4995_ = ((lean_object*)(l_Std_instToStringBroadcastError___lam__0___closed__1));
v___y_4988_ = v___x_4995_;
goto v___jp_4987_;
}
case 2:
{
lean_object* v___x_4996_; 
v___x_4996_ = ((lean_object*)(l_Std_instToStringBroadcastError___lam__0___closed__2));
v___y_4988_ = v___x_4996_;
goto v___jp_4987_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_a_4997_; lean_object* v___x_4999_; uint8_t v_isShared_5000_; uint8_t v_isSharedCheck_5005_; 
v_a_4997_ = lean_ctor_get(v_x_4985_, 0);
v_isSharedCheck_5005_ = !lean_is_exclusive(v_x_4985_);
if (v_isSharedCheck_5005_ == 0)
{
v___x_4999_ = v_x_4985_;
v_isShared_5000_ = v_isSharedCheck_5005_;
goto v_resetjp_4998_;
}
else
{
lean_inc(v_a_4997_);
lean_dec(v_x_4985_);
v___x_4999_ = lean_box(0);
v_isShared_5000_ = v_isSharedCheck_5005_;
goto v_resetjp_4998_;
}
v_resetjp_4998_:
{
lean_object* v___x_5002_; 
if (v_isShared_5000_ == 0)
{
v___x_5002_ = v___x_4999_;
goto v_reusejp_5001_;
}
else
{
lean_object* v_reuseFailAlloc_5004_; 
v_reuseFailAlloc_5004_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5004_, 0, v_a_4997_);
v___x_5002_ = v_reuseFailAlloc_5004_;
goto v_reusejp_5001_;
}
v_reusejp_5001_:
{
lean_object* v___x_5003_; 
v___x_5003_ = lean_task_pure(v___x_5002_);
return v___x_5003_;
}
}
}
v___jp_4987_:
{
lean_object* v___x_4989_; lean_object* v___x_4990_; lean_object* v___x_4991_; 
lean_inc_ref(v___y_4988_);
v___x_4989_ = lean_mk_io_user_error(v___y_4988_);
v___x_4990_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4990_, 0, v___x_4989_);
v___x_4991_ = lean_task_pure(v___x_4990_);
return v___x_4991_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_send___redArg___lam__0___boxed(lean_object* v_x_5006_, lean_object* v___y_5007_){
_start:
{
lean_object* v_res_5008_; 
v_res_5008_ = l_Std_Broadcast_send___redArg___lam__0(v_x_5006_);
return v_res_5008_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_send___redArg(lean_object* v_ch_5010_, lean_object* v_v_5011_){
_start:
{
lean_object* v___f_5013_; lean_object* v___x_5014_; lean_object* v___x_5015_; uint8_t v___x_5016_; lean_object* v___x_5017_; 
v___f_5013_ = ((lean_object*)(l_Std_Broadcast_send___redArg___closed__0));
v___x_5014_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg(v_ch_5010_, v_v_5011_);
v___x_5015_ = lean_unsigned_to_nat(0u);
v___x_5016_ = 1;
v___x_5017_ = lean_io_bind_task(v___x_5014_, v___f_5013_, v___x_5015_, v___x_5016_);
return v___x_5017_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_send___redArg___boxed(lean_object* v_ch_5018_, lean_object* v_v_5019_, lean_object* v_a_5020_){
_start:
{
lean_object* v_res_5021_; 
v_res_5021_ = l_Std_Broadcast_send___redArg(v_ch_5018_, v_v_5019_);
return v_res_5021_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_send(lean_object* v_00_u03b1_5022_, lean_object* v_ch_5023_, lean_object* v_v_5024_){
_start:
{
lean_object* v___f_5026_; lean_object* v___x_5027_; lean_object* v___x_5028_; uint8_t v___x_5029_; lean_object* v___x_5030_; 
v___f_5026_ = ((lean_object*)(l_Std_Broadcast_send___redArg___closed__0));
v___x_5027_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg(v_ch_5023_, v_v_5024_);
v___x_5028_ = lean_unsigned_to_nat(0u);
v___x_5029_ = 1;
v___x_5030_ = lean_io_bind_task(v___x_5027_, v___f_5026_, v___x_5028_, v___x_5029_);
return v___x_5030_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_send___boxed(lean_object* v_00_u03b1_5031_, lean_object* v_ch_5032_, lean_object* v_v_5033_, lean_object* v_a_5034_){
_start:
{
lean_object* v_res_5035_; 
v_res_5035_ = l_Std_Broadcast_send(v_00_u03b1_5031_, v_ch_5032_, v_v_5033_);
return v_res_5035_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_tryRecv___redArg(lean_object* v_ch_5036_){
_start:
{
lean_object* v___x_5038_; 
v___x_5038_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg(v_ch_5036_);
return v___x_5038_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_tryRecv___redArg___boxed(lean_object* v_ch_5039_, lean_object* v_a_5040_){
_start:
{
lean_object* v_res_5041_; 
v_res_5041_ = l_Std_Broadcast_Receiver_tryRecv___redArg(v_ch_5039_);
return v_res_5041_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_tryRecv(lean_object* v_00_u03b1_5042_, lean_object* v_ch_5043_){
_start:
{
lean_object* v___x_5045_; 
v___x_5045_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg(v_ch_5043_);
return v___x_5045_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_tryRecv___boxed(lean_object* v_00_u03b1_5046_, lean_object* v_ch_5047_, lean_object* v_a_5048_){
_start:
{
lean_object* v_res_5049_; 
v_res_5049_ = l_Std_Broadcast_Receiver_tryRecv(v_00_u03b1_5046_, v_ch_5047_);
return v_res_5049_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_recv___redArg(lean_object* v_ch_5050_){
_start:
{
lean_object* v___x_5052_; 
v___x_5052_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg(v_ch_5050_);
return v___x_5052_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_recv___redArg___boxed(lean_object* v_ch_5053_, lean_object* v_a_5054_){
_start:
{
lean_object* v_res_5055_; 
v_res_5055_ = l_Std_Broadcast_Receiver_recv___redArg(v_ch_5053_);
return v_res_5055_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_recv(lean_object* v_00_u03b1_5056_, lean_object* v_inst_5057_, lean_object* v_ch_5058_){
_start:
{
lean_object* v___x_5060_; 
v___x_5060_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg(v_ch_5058_);
return v___x_5060_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_recv___boxed(lean_object* v_00_u03b1_5061_, lean_object* v_inst_5062_, lean_object* v_ch_5063_, lean_object* v_a_5064_){
_start:
{
lean_object* v_res_5065_; 
v_res_5065_ = l_Std_Broadcast_Receiver_recv(v_00_u03b1_5061_, v_inst_5062_, v_ch_5063_);
lean_dec(v_inst_5062_);
return v_res_5065_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_recvSelector___redArg(lean_object* v_ch_5066_){
_start:
{
lean_object* v___x_5067_; 
v___x_5067_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg(v_ch_5066_);
return v___x_5067_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_recvSelector(lean_object* v_00_u03b1_5068_, lean_object* v_inst_5069_, lean_object* v_ch_5070_){
_start:
{
lean_object* v___x_5071_; 
v___x_5071_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg(v_ch_5070_);
return v___x_5071_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_recvSelector___boxed(lean_object* v_00_u03b1_5072_, lean_object* v_inst_5073_, lean_object* v_ch_5074_){
_start:
{
lean_object* v_res_5075_; 
v_res_5075_ = l_Std_Broadcast_Receiver_recvSelector(v_00_u03b1_5072_, v_inst_5073_, v_ch_5074_);
lean_dec(v_inst_5073_);
return v_res_5075_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Broadcast_Receiver_unsubscribe___redArg(lean_object* v_ch_5076_){
_start:
{
return l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg(v_ch_5076_);
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_unsubscribe___redArg___boxed(lean_object* v_ch_5080_, lean_object* v_a_5081_){
_start:
{
lean_object* v_res_5082_; 
{
struct lean_results_1 _res = l_Std_Broadcast_Receiver_unsubscribe___redArg(v_ch_5080_);
v_res_5082_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5082_, 0, _res.v0);
}
return v_res_5082_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Broadcast_Receiver_unsubscribe(lean_object* v_00_u03b1_5083_, lean_object* v_ch_5084_){
_start:
{
return l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg(v_ch_5084_);
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_unsubscribe___boxed(lean_object* v_00_u03b1_5088_, lean_object* v_ch_5089_, lean_object* v_a_5090_){
_start:
{
lean_object* v_res_5091_; 
{
struct lean_results_1 _res = l_Std_Broadcast_Receiver_unsubscribe(v_00_u03b1_5088_, v_ch_5089_);
v_res_5091_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5091_, 0, _res.v0);
}
return v_res_5091_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_forAsync___redArg(lean_object* v_f_5092_, lean_object* v_ch_5093_, lean_object* v_prio_5094_){
_start:
{
lean_object* v___x_5096_; 
v___x_5096_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg(v_f_5092_, v_ch_5093_, v_prio_5094_);
return v___x_5096_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_forAsync___redArg___boxed(lean_object* v_f_5097_, lean_object* v_ch_5098_, lean_object* v_prio_5099_, lean_object* v_a_5100_){
_start:
{
lean_object* v_res_5101_; 
v_res_5101_ = l_Std_Broadcast_Receiver_forAsync___redArg(v_f_5097_, v_ch_5098_, v_prio_5099_);
return v_res_5101_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_forAsync(lean_object* v_00_u03b1_5102_, lean_object* v_f_5103_, lean_object* v_ch_5104_, lean_object* v_prio_5105_){
_start:
{
lean_object* v___x_5107_; 
v___x_5107_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg(v_f_5103_, v_ch_5104_, v_prio_5105_);
return v___x_5107_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_forAsync___boxed(lean_object* v_00_u03b1_5108_, lean_object* v_f_5109_, lean_object* v_ch_5110_, lean_object* v_prio_5111_, lean_object* v_a_5112_){
_start:
{
lean_object* v_res_5113_; 
v_res_5113_ = l_Std_Broadcast_Receiver_forAsync(v_00_u03b1_5108_, v_f_5109_, v_ch_5110_, v_prio_5111_);
return v_res_5113_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___redArg(){
_start:
{
lean_object* v___x_5120_; 
v___x_5120_ = ((lean_object*)(l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___redArg___closed__2));
return v___x_5120_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___redArg___boxed(lean_object* v___dummy_5121_){
_start:
{
lean_object* v_res_5122_; 
v_res_5122_ = l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___redArg();
return v_res_5122_;
}
}
static lean_object* _init_l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___closed__0(void){
_start:
{
lean_object* v___x_5123_; 
v___x_5123_ = l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___redArg();
return v___x_5123_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited(lean_object* v_00_u03b1_5124_, lean_object* v_inst_5125_){
_start:
{
lean_object* v___x_5126_; 
v___x_5126_ = lean_obj_once(&l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___closed__0, &l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___closed__0_once, _init_l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___closed__0);
return v___x_5126_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___boxed(lean_object* v_00_u03b1_5127_, lean_object* v_inst_5128_){
_start:
{
lean_object* v_res_5129_; 
v_res_5129_ = l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited(v_00_u03b1_5127_, v_inst_5128_);
lean_dec(v_inst_5128_);
return v_res_5129_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__0(lean_object* v_a_5130_){
_start:
{
uint8_t v_tag_5131_; 
v_tag_5131_ = 1;
struct lean_results_1 _res = {v_a_5130_, v_tag_5131_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__0___boxed(lean_object* v_a_5132_){
_start:
{
lean_object* v_res_5133_; 
{
struct lean_results_1 _res = l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__0(v_a_5132_);
v_res_5133_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5133_, 0, _res.v0);
}
return v_res_5133_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__1(lean_object* v___f_5134_, lean_object* v_x_5135_){
_start:
{
if (lean_ptr_tag(v_x_5135_) == 0)
{
lean_object* v_a_5137_; lean_object* v___x_5139_; uint8_t v_isShared_5140_; uint8_t v_isSharedCheck_5145_; 
lean_dec_ref(v___f_5134_);
v_a_5137_ = lean_ctor_get(v_x_5135_, 0);
v_isSharedCheck_5145_ = !lean_is_exclusive(v_x_5135_);
if (v_isSharedCheck_5145_ == 0)
{
v___x_5139_ = v_x_5135_;
v_isShared_5140_ = v_isSharedCheck_5145_;
goto v_resetjp_5138_;
}
else
{
lean_inc(v_a_5137_);
lean_dec(v_x_5135_);
v___x_5139_ = lean_box(0);
v_isShared_5140_ = v_isSharedCheck_5145_;
goto v_resetjp_5138_;
}
v_resetjp_5138_:
{
lean_object* v___x_5142_; 
if (v_isShared_5140_ == 0)
{
v___x_5142_ = v___x_5139_;
goto v_reusejp_5141_;
}
else
{
lean_object* v_reuseFailAlloc_5144_; 
v_reuseFailAlloc_5144_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5144_, 0, v_a_5137_);
v___x_5142_ = v_reuseFailAlloc_5144_;
goto v_reusejp_5141_;
}
v_reusejp_5141_:
{
lean_object* v___x_5143_; 
v___x_5143_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5143_, 0, v___x_5142_);
return v___x_5143_;
}
}
}
else
{
lean_object* v_a_5146_; 
v_a_5146_ = lean_ctor_get(v_x_5135_, 0);
lean_inc(v_a_5146_);
lean_dec_ref_known(v_x_5135_, 1);
if (lean_obj_tag(v_a_5146_) == 0)
{
lean_object* v_a_5147_; lean_object* v___x_5149_; uint8_t v_isShared_5150_; uint8_t v_isSharedCheck_5155_; 
lean_dec_ref(v___f_5134_);
v_a_5147_ = lean_ctor_get(v_a_5146_, 0);
v_isSharedCheck_5155_ = !lean_is_exclusive(v_a_5146_);
if (v_isSharedCheck_5155_ == 0)
{
v___x_5149_ = v_a_5146_;
v_isShared_5150_ = v_isSharedCheck_5155_;
goto v_resetjp_5148_;
}
else
{
lean_inc(v_a_5147_);
lean_dec(v_a_5146_);
v___x_5149_ = lean_box(0);
v_isShared_5150_ = v_isSharedCheck_5155_;
goto v_resetjp_5148_;
}
v_resetjp_5148_:
{
lean_object* v___x_5152_; 
if (v_isShared_5150_ == 0)
{
v___x_5152_ = v___x_5149_;
goto v_reusejp_5151_;
}
else
{
lean_object* v_reuseFailAlloc_5154_; 
v_reuseFailAlloc_5154_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5154_, 0, v_a_5147_);
v___x_5152_ = v_reuseFailAlloc_5154_;
goto v_reusejp_5151_;
}
v_reusejp_5151_:
{
lean_object* v___x_5153_; 
v___x_5153_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5153_, 0, v___x_5152_);
return v___x_5153_;
}
}
}
else
{
lean_object* v_a_5156_; lean_object* v___x_5157_; uint8_t v___x_5158_; lean_object* v___x_5159_; lean_object* v___x_5160_; 
v_a_5156_ = lean_ctor_get(v_a_5146_, 0);
lean_inc(v_a_5156_);
lean_dec_ref_known(v_a_5146_, 1);
v___x_5157_ = lean_unsigned_to_nat(0u);
v___x_5158_ = 1;
v___x_5159_ = lean_task_map(v___f_5134_, v_a_5156_, v___x_5157_, v___x_5158_);
v___x_5160_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5160_, 0, v___x_5159_);
return v___x_5160_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__1___boxed(lean_object* v___f_5161_, lean_object* v_x_5162_, lean_object* v___y_5163_){
_start:
{
lean_object* v_res_5164_; 
v_res_5164_ = l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__1(v___f_5161_, v_x_5162_);
return v_res_5164_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__2(lean_object* v___f_5165_, lean_object* v_receiver_5166_){
_start:
{
lean_object* v___x_5168_; uint8_t v___x_5169_; lean_object* v___x_5170_; lean_object* v___x_5171_; lean_object* v___x_5172_; lean_object* v___x_5173_; lean_object* v___x_5174_; 
v___x_5168_ = lean_unsigned_to_nat(0u);
v___x_5169_ = 0;
v___x_5170_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg(v_receiver_5166_);
v___x_5171_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5171_, 0, v___x_5170_);
v___x_5172_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5172_, 0, v___x_5171_);
v___x_5173_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5173_, 0, v___x_5172_);
v___x_5174_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5168_, v___x_5169_, v___x_5173_, v___f_5165_);
return v___x_5174_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__2___boxed(lean_object* v___f_5175_, lean_object* v_receiver_5176_, lean_object* v___y_5177_){
_start:
{
lean_object* v_res_5178_; 
v_res_5178_ = l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__2(v___f_5175_, v_receiver_5176_);
return v_res_5178_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg(){
_start:
{
lean_object* v___f_5185_; 
v___f_5185_ = ((lean_object*)(l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___closed__2));
return v___f_5185_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___boxed(lean_object* v___dummy_5186_){
_start:
{
lean_object* v_res_5187_; 
v_res_5187_ = l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg();
return v_res_5187_;
}
}
static lean_object* _init_l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___closed__0(void){
_start:
{
lean_object* v___x_5188_; 
v___x_5188_ = l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg();
return v___x_5188_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited(lean_object* v_00_u03b1_5189_, lean_object* v_inst_5190_){
_start:
{
lean_object* v___x_5191_; 
v___x_5191_ = lean_obj_once(&l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___closed__0, &l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___closed__0_once, _init_l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___closed__0);
return v___x_5191_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___boxed(lean_object* v_00_u03b1_5192_, lean_object* v_inst_5193_){
_start:
{
lean_object* v_res_5194_; 
v_res_5194_ = l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited(v_00_u03b1_5192_, v_inst_5193_);
lean_dec(v_inst_5193_);
return v_res_5194_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__0(lean_object* v_x_5199_){
_start:
{
if (lean_ptr_tag(v_x_5199_) == 0)
{
lean_object* v_a_5201_; lean_object* v___x_5203_; uint8_t v_isShared_5204_; uint8_t v_isSharedCheck_5209_; 
v_a_5201_ = lean_ctor_get(v_x_5199_, 0);
v_isSharedCheck_5209_ = !lean_is_exclusive(v_x_5199_);
if (v_isSharedCheck_5209_ == 0)
{
v___x_5203_ = v_x_5199_;
v_isShared_5204_ = v_isSharedCheck_5209_;
goto v_resetjp_5202_;
}
else
{
lean_inc(v_a_5201_);
lean_dec(v_x_5199_);
v___x_5203_ = lean_box(0);
v_isShared_5204_ = v_isSharedCheck_5209_;
goto v_resetjp_5202_;
}
v_resetjp_5202_:
{
lean_object* v___x_5206_; 
if (v_isShared_5204_ == 0)
{
v___x_5206_ = v___x_5203_;
goto v_reusejp_5205_;
}
else
{
lean_object* v_reuseFailAlloc_5208_; 
v_reuseFailAlloc_5208_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5208_, 0, v_a_5201_);
v___x_5206_ = v_reuseFailAlloc_5208_;
goto v_reusejp_5205_;
}
v_reusejp_5205_:
{
lean_object* v___x_5207_; 
v___x_5207_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5207_, 0, v___x_5206_);
return v___x_5207_;
}
}
}
else
{
lean_object* v_a_5210_; lean_object* v___x_5211_; lean_object* v___x_5212_; uint8_t v___x_5213_; lean_object* v___x_5214_; lean_object* v___x_5215_; 
v_a_5210_ = lean_ctor_get(v_x_5199_, 0);
lean_inc(v_a_5210_);
lean_dec_ref_known(v_x_5199_, 1);
v___x_5211_ = ((lean_object*)(l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__0___closed__1));
v___x_5212_ = lean_unsigned_to_nat(0u);
v___x_5213_ = 0;
v___x_5214_ = lean_task_map(v___x_5211_, v_a_5210_, v___x_5212_, v___x_5213_);
v___x_5215_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5215_, 0, v___x_5214_);
return v___x_5215_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__0___boxed(lean_object* v_x_5216_, lean_object* v___y_5217_){
_start:
{
lean_object* v_res_5218_; 
v_res_5218_ = l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__0(v_x_5216_);
return v_res_5218_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__2(lean_object* v___f_5219_, lean_object* v___f_5220_, lean_object* v_receiver_5221_, lean_object* v_x_5222_){
_start:
{
lean_object* v___x_5224_; uint8_t v___x_5225_; lean_object* v___x_5226_; uint8_t v___x_5227_; lean_object* v___x_5228_; lean_object* v___x_5229_; lean_object* v___x_5230_; lean_object* v___x_5231_; 
v___x_5224_ = lean_unsigned_to_nat(0u);
v___x_5225_ = 0;
v___x_5226_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg(v_receiver_5221_, v_x_5222_);
v___x_5227_ = 1;
v___x_5228_ = lean_io_bind_task(v___x_5226_, v___f_5219_, v___x_5224_, v___x_5227_);
v___x_5229_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5229_, 0, v___x_5228_);
v___x_5230_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5230_, 0, v___x_5229_);
v___x_5231_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5224_, v___x_5225_, v___x_5230_, v___f_5220_);
return v___x_5231_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__2___boxed(lean_object* v___f_5232_, lean_object* v___f_5233_, lean_object* v_receiver_5234_, lean_object* v_x_5235_, lean_object* v___y_5236_){
_start:
{
lean_object* v_res_5237_; 
v_res_5237_ = l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__2(v___f_5232_, v___f_5233_, v_receiver_5234_, v_x_5235_);
return v_res_5237_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__1(lean_object* v_x_5238_){
_start:
{
lean_object* v___x_5240_; 
v___x_5240_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___closed__1));
return v___x_5240_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__1___boxed(lean_object* v_x_5241_, lean_object* v___y_5242_){
_start:
{
lean_object* v_res_5243_; 
v_res_5243_ = l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__1(v_x_5241_);
lean_dec_ref(v_x_5241_);
return v_res_5243_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__3(lean_object* v___f_5244_, lean_object* v_socket_5245_, lean_object* v_x_5246_, lean_object* v___y_5247_){
_start:
{
lean_object* v___x_5249_; 
v___x_5249_ = lean_apply_3(v___f_5244_, v_socket_5245_, v___y_5247_, lean_box(0));
return v___x_5249_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__3___boxed(lean_object* v___f_5250_, lean_object* v_socket_5251_, lean_object* v_x_5252_, lean_object* v___y_5253_, lean_object* v___y_5254_){
_start:
{
lean_object* v_res_5255_; 
v_res_5255_ = l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__3(v___f_5250_, v_socket_5251_, v_x_5252_, v___y_5253_);
return v_res_5255_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__4(lean_object* v___f_5256_, lean_object* v___x_5257_, lean_object* v_socket_5258_, lean_object* v_data_5259_){
_start:
{
lean_object* v___x_5261_; lean_object* v___x_5262_; lean_object* v___x_5263_; uint8_t v___x_5264_; 
v___x_5261_ = lean_unsigned_to_nat(0u);
v___x_5262_ = lean_array_get_size(v_data_5259_);
v___x_5263_ = lean_box(0);
v___x_5264_ = lean_nat_dec_lt(v___x_5261_, v___x_5262_);
if (v___x_5264_ == 0)
{
lean_object* v___x_5265_; 
lean_dec_ref(v_data_5259_);
lean_dec_ref(v_socket_5258_);
lean_dec_ref(v___x_5257_);
lean_dec_ref(v___f_5256_);
v___x_5265_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___closed__1));
return v___x_5265_;
}
else
{
lean_object* v___f_5266_; size_t v___x_5267_; size_t v___x_5268_; lean_object* v___x_470__overap_5269_; lean_object* v___x_5270_; 
v___f_5266_ = lean_alloc_closure((void*)(l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__3___boxed), 5, 2);
lean_closure_set(v___f_5266_, 0, v___f_5256_);
lean_closure_set(v___f_5266_, 1, v_socket_5258_);
v___x_5267_ = ((size_t)0ULL);
v___x_5268_ = lean_usize_of_nat(v___x_5262_);
v___x_470__overap_5269_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_5257_, v___f_5266_, v_data_5259_, v___x_5267_, v___x_5268_, v___x_5263_);
v___x_5270_ = lean_apply_1(v___x_470__overap_5269_, lean_box(0));
return v___x_5270_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__4___boxed(lean_object* v___f_5271_, lean_object* v___x_5272_, lean_object* v_socket_5273_, lean_object* v_data_5274_, lean_object* v___y_5275_){
_start:
{
lean_object* v_res_5276_; 
v_res_5276_ = l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__4(v___f_5271_, v___x_5272_, v_socket_5273_, v_data_5274_);
return v_res_5276_;
}
}
static lean_object* _init_l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__3(void){
_start:
{
lean_object* v___x_5282_; 
v___x_5282_ = l_Std_Async_EAsync_instMonad___redArg();
return v___x_5282_;
}
}
static lean_object* _init_l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__4(void){
_start:
{
lean_object* v___x_5283_; lean_object* v___f_5284_; lean_object* v___f_5285_; 
v___x_5283_ = lean_obj_once(&l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__3, &l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__3_once, _init_l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__3);
v___f_5284_ = ((lean_object*)(l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__1));
v___f_5285_ = lean_alloc_closure((void*)(l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__4___boxed), 5, 2);
lean_closure_set(v___f_5285_, 0, v___f_5284_);
lean_closure_set(v___f_5285_, 1, v___x_5283_);
return v___f_5285_;
}
}
static lean_object* _init_l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__5(void){
_start:
{
lean_object* v___f_5286_; lean_object* v___f_5287_; lean_object* v___f_5288_; lean_object* v___x_5289_; 
v___f_5286_ = ((lean_object*)(l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__2));
v___f_5287_ = lean_obj_once(&l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__4, &l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__4_once, _init_l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__4);
v___f_5288_ = ((lean_object*)(l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__1));
v___x_5289_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5289_, 0, v___f_5288_);
lean_ctor_set(v___x_5289_, 1, v___f_5287_);
lean_ctor_set(v___x_5289_, 2, v___f_5286_);
return v___x_5289_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg(){
_start:
{
lean_object* v___x_5291_; 
v___x_5291_ = lean_obj_once(&l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__5, &l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__5_once, _init_l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__5);
return v___x_5291_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___boxed(lean_object* v___dummy_5292_){
_start:
{
lean_object* v_res_5293_; 
v_res_5293_ = l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg();
return v_res_5293_;
}
}
static lean_object* _init_l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___closed__0(void){
_start:
{
lean_object* v___x_5294_; 
v___x_5294_ = l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg();
return v___x_5294_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited(lean_object* v_00_u03b1_5295_, lean_object* v_inst_5296_){
_start:
{
lean_object* v___x_5297_; 
v___x_5297_ = lean_obj_once(&l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___closed__0, &l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___closed__0_once, _init_l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___closed__0);
return v___x_5297_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___boxed(lean_object* v_00_u03b1_5298_, lean_object* v_inst_5299_){
_start:
{
lean_object* v_res_5300_; 
v_res_5300_ = l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited(v_00_u03b1_5298_, v_inst_5299_);
lean_dec(v_inst_5299_);
return v_res_5300_;
}
}
static lean_object* _init_l_Std_Broadcast_Sync_new___auto__3(void){
_start:
{
lean_object* v___x_5301_; 
v___x_5301_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__26, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__26_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__26);
return v___x_5301_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_new___redArg(lean_object* v_capacity_5302_){
_start:
{
lean_object* v___x_5304_; 
v___x_5304_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg(v_capacity_5302_);
return v___x_5304_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_new___redArg___boxed(lean_object* v_capacity_5305_, lean_object* v_a_5306_){
_start:
{
lean_object* v_res_5307_; 
v_res_5307_ = l_Std_Broadcast_Sync_new___redArg(v_capacity_5305_);
return v_res_5307_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_new(lean_object* v_00_u03b1_5308_, lean_object* v_capacity_5309_, lean_object* v_h_5310_){
_start:
{
lean_object* v___x_5312_; 
v___x_5312_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg(v_capacity_5309_);
return v___x_5312_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_new___boxed(lean_object* v_00_u03b1_5313_, lean_object* v_capacity_5314_, lean_object* v_h_5315_, lean_object* v_a_5316_){
_start:
{
lean_object* v_res_5317_; 
v_res_5317_ = l_Std_Broadcast_Sync_new(v_00_u03b1_5313_, v_capacity_5314_, v_h_5315_);
return v_res_5317_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_trySend___redArg(lean_object* v_ch_5318_, lean_object* v_v_5319_){
_start:
{
lean_object* v___x_5321_; 
v___x_5321_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg(v_ch_5318_, v_v_5319_);
return v___x_5321_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_trySend___redArg___boxed(lean_object* v_ch_5322_, lean_object* v_v_5323_, lean_object* v_a_5324_){
_start:
{
lean_object* v_res_5325_; 
v_res_5325_ = l_Std_Broadcast_Sync_trySend___redArg(v_ch_5322_, v_v_5323_);
return v_res_5325_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_trySend(lean_object* v_00_u03b1_5326_, lean_object* v_ch_5327_, lean_object* v_v_5328_){
_start:
{
lean_object* v___x_5330_; 
v___x_5330_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg(v_ch_5327_, v_v_5328_);
return v___x_5330_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_trySend___boxed(lean_object* v_00_u03b1_5331_, lean_object* v_ch_5332_, lean_object* v_v_5333_, lean_object* v_a_5334_){
_start:
{
lean_object* v_res_5335_; 
v_res_5335_ = l_Std_Broadcast_Sync_trySend(v_00_u03b1_5331_, v_ch_5332_, v_v_5333_);
return v_res_5335_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Broadcast_Sync_send___redArg(lean_object* v_ch_5337_, lean_object* v_v_5338_){
_start:
{
lean_object* v___f_5340_; lean_object* v___x_5341_; lean_object* v___x_5342_; lean_object* v___x_5343_; uint8_t v___x_5344_; lean_object* v___x_5345_; lean_object* v___x_5346_; 
v___f_5340_ = ((lean_object*)(l_Std_Broadcast_send___redArg___closed__0));
v___x_5341_ = ((lean_object*)(l_Std_Broadcast_Sync_send___redArg___closed__0));
v___x_5342_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg(v_ch_5337_, v_v_5338_);
v___x_5343_ = lean_unsigned_to_nat(0u);
v___x_5344_ = 1;
v___x_5345_ = lean_io_bind_task(v___x_5342_, v___f_5340_, v___x_5343_, v___x_5344_);
v___x_5346_ = lean_io_wait(v___x_5345_);
return l_IO_ofExcept___redArg(v___x_5341_, v___x_5346_);
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_send___redArg___boxed(lean_object* v_ch_5349_, lean_object* v_v_5350_, lean_object* v_a_5351_){
_start:
{
lean_object* v_res_5352_; 
{
struct lean_results_1 _res = l_Std_Broadcast_Sync_send___redArg(v_ch_5349_, v_v_5350_);
v_res_5352_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5352_, 0, _res.v0);
}
return v_res_5352_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Broadcast_Sync_send(lean_object* v_00_u03b1_5353_, lean_object* v_ch_5354_, lean_object* v_v_5355_){
_start:
{
lean_object* v___f_5357_; lean_object* v___x_5358_; lean_object* v___x_5359_; lean_object* v___x_5360_; uint8_t v___x_5361_; lean_object* v___x_5362_; lean_object* v___x_5363_; 
v___f_5357_ = ((lean_object*)(l_Std_Broadcast_send___redArg___closed__0));
v___x_5358_ = ((lean_object*)(l_Std_Broadcast_Sync_send___redArg___closed__0));
v___x_5359_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg(v_ch_5354_, v_v_5355_);
v___x_5360_ = lean_unsigned_to_nat(0u);
v___x_5361_ = 1;
v___x_5362_ = lean_io_bind_task(v___x_5359_, v___f_5357_, v___x_5360_, v___x_5361_);
v___x_5363_ = lean_io_wait(v___x_5362_);
return l_IO_ofExcept___redArg(v___x_5358_, v___x_5363_);
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_send___boxed(lean_object* v_00_u03b1_5366_, lean_object* v_ch_5367_, lean_object* v_v_5368_, lean_object* v_a_5369_){
_start:
{
lean_object* v_res_5370_; 
{
struct lean_results_1 _res = l_Std_Broadcast_Sync_send(v_00_u03b1_5366_, v_ch_5367_, v_v_5368_);
v_res_5370_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5370_, 0, _res.v0);
}
return v_res_5370_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_tryRecv___redArg(lean_object* v_ch_5371_){
_start:
{
lean_object* v___x_5373_; 
v___x_5373_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg(v_ch_5371_);
return v___x_5373_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_tryRecv___redArg___boxed(lean_object* v_ch_5374_, lean_object* v_a_5375_){
_start:
{
lean_object* v_res_5376_; 
v_res_5376_ = l_Std_Broadcast_Sync_Receiver_tryRecv___redArg(v_ch_5374_);
return v_res_5376_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_tryRecv(lean_object* v_00_u03b1_5377_, lean_object* v_ch_5378_){
_start:
{
lean_object* v___x_5380_; 
v___x_5380_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg(v_ch_5378_);
return v___x_5380_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_tryRecv___boxed(lean_object* v_00_u03b1_5381_, lean_object* v_ch_5382_, lean_object* v_a_5383_){
_start:
{
lean_object* v_res_5384_; 
v_res_5384_ = l_Std_Broadcast_Sync_Receiver_tryRecv(v_00_u03b1_5381_, v_ch_5382_);
return v_res_5384_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_recv___redArg(lean_object* v_ch_5385_){
_start:
{
lean_object* v___x_5387_; lean_object* v___x_5388_; 
v___x_5387_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg(v_ch_5385_);
v___x_5388_ = lean_io_wait(v___x_5387_);
return v___x_5388_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_recv___redArg___boxed(lean_object* v_ch_5389_, lean_object* v_a_5390_){
_start:
{
lean_object* v_res_5391_; 
v_res_5391_ = l_Std_Broadcast_Sync_Receiver_recv___redArg(v_ch_5389_);
return v_res_5391_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_recv(lean_object* v_00_u03b1_5392_, lean_object* v_inst_5393_, lean_object* v_ch_5394_){
_start:
{
lean_object* v___x_5396_; 
v___x_5396_ = l_Std_Broadcast_Sync_Receiver_recv___redArg(v_ch_5394_);
return v___x_5396_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_recv___boxed(lean_object* v_00_u03b1_5397_, lean_object* v_inst_5398_, lean_object* v_ch_5399_, lean_object* v_a_5400_){
_start:
{
lean_object* v_res_5401_; 
v_res_5401_ = l_Std_Broadcast_Sync_Receiver_recv(v_00_u03b1_5397_, v_inst_5398_, v_ch_5399_);
lean_dec(v_inst_5398_);
return v_res_5401_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_forIn___redArg___lam__1(lean_object* v_toPure_5402_, lean_object* v_b_5403_, lean_object* v_f_5404_, lean_object* v_toBind_5405_, lean_object* v___f_5406_, lean_object* v_a_5407_){
_start:
{
if (!lean_is_scalar(v_a_5407_))
{
lean_object* v_val_5409_; lean_object* v___x_5410_; lean_object* v___x_5411_; 
lean_dec(v_toPure_5402_);
v_val_5409_ = lean_ctor_get(v_a_5407_, 0);
lean_inc(v_val_5409_);
lean_dec_ref_known(v_a_5407_, 1);
v___x_5410_ = lean_apply_2(v_f_5404_, v_val_5409_, v_b_5403_);
v___x_5411_ = lean_apply_4(v_toBind_5405_, lean_box(0), lean_box(0), v___x_5410_, v___f_5406_);
return v___x_5411_;
}
else
{
lean_object* v___x_5408_; 
lean_dec(v___f_5406_);
lean_dec(v_toBind_5405_);
lean_dec(v_f_5404_);
v___x_5408_ = lean_apply_2(v_toPure_5402_, lean_box(0), v_b_5403_);
return v___x_5408_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_forIn___redArg(lean_object* v_inst_5412_, lean_object* v_inst_5413_, lean_object* v_inst_5414_, lean_object* v_ch_5415_, lean_object* v_f_5416_, lean_object* v_b_5417_){
_start:
{
lean_object* v_toApplicative_5418_; lean_object* v_toBind_5419_; lean_object* v_toPure_5420_; lean_object* v___x_5421_; lean_object* v___x_5422_; lean_object* v___f_5423_; lean_object* v___f_5424_; lean_object* v___x_5425_; 
v_toApplicative_5418_ = lean_ctor_get(v_inst_5413_, 0);
v_toBind_5419_ = lean_ctor_get(v_inst_5413_, 1);
lean_inc_n(v_toBind_5419_, 2);
v_toPure_5420_ = lean_ctor_get(v_toApplicative_5418_, 1);
lean_inc_n(v_toPure_5420_, 2);
lean_inc_ref(v_ch_5415_);
lean_inc(v_inst_5412_);
v___x_5421_ = lean_alloc_closure((void*)(l_Std_Broadcast_Sync_Receiver_recv___boxed), 4, 3);
lean_closure_set(v___x_5421_, 0, lean_box(0));
lean_closure_set(v___x_5421_, 1, v_inst_5412_);
lean_closure_set(v___x_5421_, 2, v_ch_5415_);
lean_inc(v_inst_5414_);
v___x_5422_ = lean_apply_2(v_inst_5414_, lean_box(0), v___x_5421_);
lean_inc(v_f_5416_);
v___f_5423_ = lean_alloc_closure((void*)(l_Std_Broadcast_Sync_Receiver_forIn___redArg___lam__0), 7, 6);
lean_closure_set(v___f_5423_, 0, v_toPure_5420_);
lean_closure_set(v___f_5423_, 1, v_inst_5412_);
lean_closure_set(v___f_5423_, 2, v_inst_5413_);
lean_closure_set(v___f_5423_, 3, v_inst_5414_);
lean_closure_set(v___f_5423_, 4, v_ch_5415_);
lean_closure_set(v___f_5423_, 5, v_f_5416_);
v___f_5424_ = lean_alloc_closure((void*)(l_Std_Broadcast_Sync_Receiver_forIn___redArg___lam__1), 6, 5);
lean_closure_set(v___f_5424_, 0, v_toPure_5420_);
lean_closure_set(v___f_5424_, 1, v_b_5417_);
lean_closure_set(v___f_5424_, 2, v_f_5416_);
lean_closure_set(v___f_5424_, 3, v_toBind_5419_);
lean_closure_set(v___f_5424_, 4, v___f_5423_);
v___x_5425_ = lean_apply_4(v_toBind_5419_, lean_box(0), lean_box(0), v___x_5422_, v___f_5424_);
return v___x_5425_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_forIn___redArg___lam__0(lean_object* v_toPure_5426_, lean_object* v_inst_5427_, lean_object* v_inst_5428_, lean_object* v_inst_5429_, lean_object* v_ch_5430_, lean_object* v_f_5431_, lean_object* v_____do__lift_5432_){
_start:
{
if (lean_ptr_tag(v_____do__lift_5432_) == 0)
{
lean_object* v_a_5433_; lean_object* v___x_5434_; 
lean_dec(v_f_5431_);
lean_dec_ref(v_ch_5430_);
lean_dec(v_inst_5429_);
lean_dec_ref(v_inst_5428_);
lean_dec(v_inst_5427_);
v_a_5433_ = lean_ctor_get(v_____do__lift_5432_, 0);
lean_inc(v_a_5433_);
lean_dec_ref_known(v_____do__lift_5432_, 1);
v___x_5434_ = lean_apply_2(v_toPure_5426_, lean_box(0), v_a_5433_);
return v___x_5434_;
}
else
{
lean_object* v_a_5435_; lean_object* v___x_5436_; 
lean_dec(v_toPure_5426_);
v_a_5435_ = lean_ctor_get(v_____do__lift_5432_, 0);
lean_inc(v_a_5435_);
lean_dec_ref_known(v_____do__lift_5432_, 1);
v___x_5436_ = l_Std_Broadcast_Sync_Receiver_forIn___redArg(v_inst_5427_, v_inst_5428_, v_inst_5429_, v_ch_5430_, v_f_5431_, v_a_5435_);
return v___x_5436_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_forIn(lean_object* v_00_u03b1_5437_, lean_object* v_m_5438_, lean_object* v_00_u03b2_5439_, lean_object* v_inst_5440_, lean_object* v_inst_5441_, lean_object* v_inst_5442_, lean_object* v_ch_5443_, lean_object* v_f_5444_, lean_object* v_b_5445_){
_start:
{
lean_object* v___x_5446_; 
v___x_5446_ = l_Std_Broadcast_Sync_Receiver_forIn___redArg(v_inst_5440_, v_inst_5441_, v_inst_5442_, v_ch_5443_, v_f_5444_, v_b_5445_);
return v___x_5446_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___redArg___lam__0(lean_object* v_inst_5447_, lean_object* v_inst_5448_, lean_object* v_inst_5449_, lean_object* v_00_u03b2_5450_, lean_object* v_ch_5451_, lean_object* v_b_5452_, lean_object* v_f_5453_){
_start:
{
lean_object* v___x_5454_; 
v___x_5454_ = l_Std_Broadcast_Sync_Receiver_forIn___redArg(v_inst_5447_, v_inst_5448_, v_inst_5449_, v_ch_5451_, v_f_5453_, v_b_5452_);
return v___x_5454_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___redArg(lean_object* v_inst_5455_, lean_object* v_inst_5456_, lean_object* v_inst_5457_){
_start:
{
lean_object* v___f_5458_; 
v___f_5458_ = lean_alloc_closure((void*)(l_Std_Broadcast_Sync_Receiver_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___redArg___lam__0), 7, 3);
lean_closure_set(v___f_5458_, 0, v_inst_5455_);
lean_closure_set(v___f_5458_, 1, v_inst_5456_);
lean_closure_set(v___f_5458_, 2, v_inst_5457_);
return v___f_5458_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO(lean_object* v_00_u03b1_5459_, lean_object* v_m_5460_, lean_object* v_inst_5461_, lean_object* v_inst_5462_, lean_object* v_inst_5463_){
_start:
{
lean_object* v___f_5464_; 
v___f_5464_ = lean_alloc_closure((void*)(l_Std_Broadcast_Sync_Receiver_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___redArg___lam__0), 7, 3);
lean_closure_set(v___f_5464_, 0, v_inst_5461_);
lean_closure_set(v___f_5464_, 1, v_inst_5462_);
lean_closure_set(v___f_5464_, 2, v_inst_5463_);
return v___f_5464_;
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
