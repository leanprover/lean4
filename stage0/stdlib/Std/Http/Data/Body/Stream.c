// Lean compiler output
// Module: Std.Http.Data.Body.Stream
// Imports: public import Std.Sync public import Std.Async public import Std.Http.Data.Request public import Std.Http.Data.Response public import Std.Http.Data.Chunk public import Std.Http.Data.Body.Basic public import Std.Http.Data.Body.Any public import Init.Data.ByteArray.Basic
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
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
lean_object* l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_io_promise_resolve(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_io_promise_new();
lean_object* lean_task_map(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_byte_array_size(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_mk_empty_byte_array(lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_byte_array_copy_slice(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_io_basemutex_unlock(lean_object*);
lean_object* lean_io_basemutex_lock(lean_object*);
lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Std_Mutex_new___redArg(lean_object*);
lean_object* lean_io_promise_result_opt(lean_object*);
lean_object* lean_task_pure(lean_object*);
lean_object* l_Std_Async_EAsync_forInCursorSync___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Http_Response_Builder_body___redArg(lean_object*, lean_object*);
lean_object* lean_io_as_task(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Std_Async_Selectable_one___redArg(lean_object*);
lean_object* l_ST_Prim_Ref_set___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ST_Prim_Ref_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_CancellationToken_selector(lean_object*);
uint8_t l_ByteArray_isEmpty(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_IO_Promise_resolve___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg();
lean_object* l_Std_Async_BaseAsync_lift___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_IO_instMonadLiftSTRealWorldBaseIO___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadLiftT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_instMonadLiftTOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Async_EAsync_instMonad___redArg();
lean_object* l_ReaderT_bind___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_add(uint64_t, uint64_t);
uint8_t lean_uint64_dec_lt(uint64_t, uint64_t);
lean_object* l_IO_Promise_new___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_pure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Async_Waiter_race___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_StateRefT_x27_lift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Std_Async_EAsync_instMonadFinally___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Mutex_atomically___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Http_Request_Builder_body___redArg(lean_object*, lean_object*);
lean_object* l_Std_Http_Body_Any_ofBody(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Std_Http_Body_Any_ofBody___redArg(lean_object*, lean_object*);
lean_object* lean_uint64_to_nat(uint64_t);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Std_Http_Chunk_ofByteArray(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_normal_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_normal_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_select_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_select_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve___lam__0(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve___lam__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve___closed__0_value;
LEAN_EXPORT uint8_t l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_joinPieces_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_joinPieces_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldrTR___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_joinPieces_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_joinPieces(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_joinPieces___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Incomplete_push(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Incomplete_toChunk(lean_object*);
LEAN_EXPORT uint8_t l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_resolveInterestWaiter_spec__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_resolveInterestWaiter_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_resolveInterestWaiter(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_resolveInterestWaiter___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Ending_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Ending_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Ending_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Ending_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Ending_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Ending_clean_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Ending_clean_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Ending_failed_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Ending_failed_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Http_Body_instImpl___closed__0_00___x40_Std_Http_Data_Body_Stream_2871211244____hygCtx___hyg_19__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l_Std_Http_Body_instImpl___closed__0_00___x40_Std_Http_Data_Body_Stream_2871211244____hygCtx___hyg_19_ = (const lean_object*)&l_Std_Http_Body_instImpl___closed__0_00___x40_Std_Http_Data_Body_Stream_2871211244____hygCtx___hyg_19__value;
static const lean_string_object l_Std_Http_Body_instImpl___closed__1_00___x40_Std_Http_Data_Body_Stream_2871211244____hygCtx___hyg_19__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Http"};
static const lean_object* l_Std_Http_Body_instImpl___closed__1_00___x40_Std_Http_Data_Body_Stream_2871211244____hygCtx___hyg_19_ = (const lean_object*)&l_Std_Http_Body_instImpl___closed__1_00___x40_Std_Http_Data_Body_Stream_2871211244____hygCtx___hyg_19__value;
static const lean_string_object l_Std_Http_Body_instImpl___closed__2_00___x40_Std_Http_Data_Body_Stream_2871211244____hygCtx___hyg_19__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Body"};
static const lean_object* l_Std_Http_Body_instImpl___closed__2_00___x40_Std_Http_Data_Body_Stream_2871211244____hygCtx___hyg_19_ = (const lean_object*)&l_Std_Http_Body_instImpl___closed__2_00___x40_Std_Http_Data_Body_Stream_2871211244____hygCtx___hyg_19__value;
static const lean_string_object l_Std_Http_Body_instImpl___closed__3_00___x40_Std_Http_Data_Body_Stream_2871211244____hygCtx___hyg_19__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Stream"};
static const lean_object* l_Std_Http_Body_instImpl___closed__3_00___x40_Std_Http_Data_Body_Stream_2871211244____hygCtx___hyg_19_ = (const lean_object*)&l_Std_Http_Body_instImpl___closed__3_00___x40_Std_Http_Data_Body_Stream_2871211244____hygCtx___hyg_19__value;
static const lean_ctor_object l_Std_Http_Body_instImpl___closed__4_00___x40_Std_Http_Data_Body_Stream_2871211244____hygCtx___hyg_19__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Http_Body_instImpl___closed__0_00___x40_Std_Http_Data_Body_Stream_2871211244____hygCtx___hyg_19__value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Std_Http_Body_instImpl___closed__4_00___x40_Std_Http_Data_Body_Stream_2871211244____hygCtx___hyg_19__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Body_instImpl___closed__4_00___x40_Std_Http_Data_Body_Stream_2871211244____hygCtx___hyg_19__value_aux_0),((lean_object*)&l_Std_Http_Body_instImpl___closed__1_00___x40_Std_Http_Data_Body_Stream_2871211244____hygCtx___hyg_19__value),LEAN_SCALAR_PTR_LITERAL(62, 74, 245, 198, 196, 207, 141, 173)}};
static const lean_ctor_object l_Std_Http_Body_instImpl___closed__4_00___x40_Std_Http_Data_Body_Stream_2871211244____hygCtx___hyg_19__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Body_instImpl___closed__4_00___x40_Std_Http_Data_Body_Stream_2871211244____hygCtx___hyg_19__value_aux_1),((lean_object*)&l_Std_Http_Body_instImpl___closed__2_00___x40_Std_Http_Data_Body_Stream_2871211244____hygCtx___hyg_19__value),LEAN_SCALAR_PTR_LITERAL(80, 237, 62, 34, 135, 9, 103, 192)}};
static const lean_ctor_object l_Std_Http_Body_instImpl___closed__4_00___x40_Std_Http_Data_Body_Stream_2871211244____hygCtx___hyg_19__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Body_instImpl___closed__4_00___x40_Std_Http_Data_Body_Stream_2871211244____hygCtx___hyg_19__value_aux_2),((lean_object*)&l_Std_Http_Body_instImpl___closed__3_00___x40_Std_Http_Data_Body_Stream_2871211244____hygCtx___hyg_19__value),LEAN_SCALAR_PTR_LITERAL(35, 197, 133, 196, 74, 182, 137, 145)}};
static const lean_object* l_Std_Http_Body_instImpl___closed__4_00___x40_Std_Http_Data_Body_Stream_2871211244____hygCtx___hyg_19_ = (const lean_object*)&l_Std_Http_Body_instImpl___closed__4_00___x40_Std_Http_Data_Body_Stream_2871211244____hygCtx___hyg_19__value;
LEAN_EXPORT const lean_object* l_Std_Http_Body_instImpl_00___x40_Std_Http_Data_Body_Stream_2871211244____hygCtx___hyg_19_ = (const lean_object*)&l_Std_Http_Body_instImpl___closed__4_00___x40_Std_Http_Data_Body_Stream_2871211244____hygCtx___hyg_19__value;
LEAN_EXPORT const lean_object* l_Std_Http_Body_instTypeNameStream = (const lean_object*)&l_Std_Http_Body_instImpl___closed__4_00___x40_Std_Http_Data_Body_Stream_2871211244____hygCtx___hyg_19__value;
LEAN_EXPORT lean_object* l_Std_Http_Body_mkStream___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_mkStream___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Body_mkStream___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_mkStream___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_mkStream___closed__0 = (const lean_object*)&l_Std_Http_Body_mkStream___closed__0_value;
static const lean_ctor_object l_Std_Http_Body_mkStream___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*7 + 8, .m_other = 7, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Std_Http_Body_mkStream___closed__1 = (const lean_object*)&l_Std_Http_Body_mkStream___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_mkStream();
LEAN_EXPORT lean_object* l_Std_Http_Body_mkStream___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__2(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_Promise_new___boxed, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__3___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__3___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__5(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__9(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__9___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___closed__0_value;
static const lean_closure_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_lift___boxed, .m_arity = 6, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___closed__1 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__4___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__4___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__4___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__4___closed__1 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__4___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__7___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__7___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__7___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__7___closed__1 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__7___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__10___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__10___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__10___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__10___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__10___closed__1 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__10___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__10(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___closed__0 = (const lean_object*)&l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__3___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__2___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__2___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__2___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__2___closed__1 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__2___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__2(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__7___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__7___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__5(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__9(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__2(uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__3(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4___closed__1 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___lam__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Body_Stream_tryRecv___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_tryRecv___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_Stream_tryRecv___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_tryRecv___closed__0_value;
static const lean_closure_object l_Std_Http_Body_Stream_tryRecv___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_tryRecv___lam__2___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_tryRecv___closed__0_value)} };
static const lean_object* l_Std_Http_Body_Stream_tryRecv___closed__1 = (const lean_object*)&l_Std_Http_Body_Stream_tryRecv___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__0___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_Body_Stream_tryRecvBody___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__1___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_tryRecvBody___lam__1___closed__0_value;
static const lean_ctor_object l_Std_Http_Body_Stream_tryRecvBody___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_tryRecvBody___lam__1___closed__0_value)}};
static const lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__1___closed__1 = (const lean_object*)&l_Std_Http_Body_Stream_tryRecvBody___lam__1___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__3___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Body_Stream_tryRecvBody___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_tryRecvBody___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_Stream_tryRecvBody___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_tryRecvBody___closed__0_value;
static const lean_closure_object l_Std_Http_Body_Stream_tryRecvBody___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_tryRecvBody___lam__3___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_tryRecvBody___closed__0_value)} };
static const lean_object* l_Std_Http_Body_Stream_tryRecvBody___closed__1 = (const lean_object*)&l_Std_Http_Body_Stream_tryRecvBody___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__2(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "the promise linked to the consumer was dropped"};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__0___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__0___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__0___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__0___closed__1 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__0___closed__1_value;
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__0___closed__1_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__0___closed__2 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__0___closed__2_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1___lam__0___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "only one blocked consumer is allowed"};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__1 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__1_value;
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__1_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__2 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__2_value;
static lean_once_cell_t l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__3;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___closed__0_value;
static const lean_closure_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___closed__0_value)} };
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___closed__1 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recv___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recv___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Body_Stream_recv___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_recv___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_Stream_recv___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_recv___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recv(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recv___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_close___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_close___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Body_Stream_close___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_close___lam__0___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Std_Http_Body_Stream_close___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_close___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_close(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_close___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Body_Stream_closeIfAbandoned___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_closeIfAbandoned___lam__0___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__1___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_closeIfAbandoned___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__3(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__3___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Body_Stream_closeIfAbandoned___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_closeIfAbandoned___lam__3___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_closeIfAbandoned___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeWithError___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeWithError___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeWithError___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeWithError___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeWithError(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeWithError___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_isClosed___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_isClosed___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Body_Stream_isClosed___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_isClosed___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_Stream_isClosed___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_isClosed___closed__0_value;
static lean_once_cell_t l_Std_Http_Body_Stream_isClosed___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Body_Stream_isClosed___closed__1;
static lean_once_cell_t l_Std_Http_Body_Stream_isClosed___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Body_Stream_isClosed___closed__2;
static const lean_closure_object l_Std_Http_Body_Stream_isClosed___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_BaseAsync_lift___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_Stream_isClosed___closed__3 = (const lean_object*)&l_Std_Http_Body_Stream_isClosed___closed__3_value;
static const lean_closure_object l_Std_Http_Body_Stream_isClosed___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftT___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_Stream_isClosed___closed__4 = (const lean_object*)&l_Std_Http_Body_Stream_isClosed___closed__4_value;
static const lean_closure_object l_Std_Http_Body_Stream_isClosed___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_isClosed___closed__4_value),((lean_object*)&l_Std_Http_Body_Stream_isClosed___closed__3_value)} };
static const lean_object* l_Std_Http_Body_Stream_isClosed___closed__5 = (const lean_object*)&l_Std_Http_Body_Stream_isClosed___closed__5_value;
static lean_once_cell_t l_Std_Http_Body_Stream_isClosed___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Body_Stream_isClosed___closed__6;
static const lean_closure_object l_Std_Http_Body_Stream_isClosed___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_instMonadFinally___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_Stream_isClosed___closed__7 = (const lean_object*)&l_Std_Http_Body_Stream_isClosed___closed__7_value;
static const lean_closure_object l_Std_Http_Body_Stream_isClosed___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_instMonadLiftSTRealWorldBaseIO___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_Stream_isClosed___closed__8 = (const lean_object*)&l_Std_Http_Body_Stream_isClosed___closed__8_value;
static const lean_closure_object l_Std_Http_Body_Stream_isClosed___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_isClosed___closed__4_value),((lean_object*)&l_Std_Http_Body_Stream_isClosed___closed__8_value)} };
static const lean_object* l_Std_Http_Body_Stream_isClosed___closed__9 = (const lean_object*)&l_Std_Http_Body_Stream_isClosed___closed__9_value;
static const lean_closure_object l_Std_Http_Body_Stream_isClosed___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_isClosed___closed__9_value),((lean_object*)&l_Std_Http_Body_Stream_isClosed___closed__3_value)} };
static const lean_object* l_Std_Http_Body_Stream_isClosed___closed__10 = (const lean_object*)&l_Std_Http_Body_Stream_isClosed___closed__10_value;
static lean_once_cell_t l_Std_Http_Body_Stream_isClosed___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Body_Stream_isClosed___closed__11;
static lean_once_cell_t l_Std_Http_Body_Stream_isClosed___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Body_Stream_isClosed___closed__12;
static lean_once_cell_t l_Std_Http_Body_Stream_isClosed___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Body_Stream_isClosed___closed__13;
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_isClosed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_isClosed___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_getKnownSize___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_getKnownSize___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Body_Stream_getKnownSize___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_getKnownSize___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_Stream_getKnownSize___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_getKnownSize___closed__0_value;
static lean_once_cell_t l_Std_Http_Body_Stream_getKnownSize___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Body_Stream_getKnownSize___closed__1;
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_getKnownSize(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_getKnownSize___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_setKnownSize___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_setKnownSize___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_setKnownSize(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_setKnownSize___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_Body_Stream_recvSelector___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__1_value)}};
static const lean_object* l_Std_Http_Body_Stream_recvSelector___lam__3___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_recvSelector___lam__3___closed__0_value;
static const lean_ctor_object l_Std_Http_Body_Stream_recvSelector___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_recvSelector___lam__3___closed__0_value)}};
static const lean_object* l_Std_Http_Body_Stream_recvSelector___lam__3___closed__1 = (const lean_object*)&l_Std_Http_Body_Stream_recvSelector___lam__3___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__3(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__6___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Body_Stream_recvSelector___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_Stream_recvSelector___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_recvSelector___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___redArg___lam__2(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Body_Stream_forIn___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_forIn___redArg___lam__2, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Std_Http_Body_Stream_forIn___redArg___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_forIn___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__2(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Body_Stream_forIn_x27___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_forIn_x27___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_forIn_x27___redArg___closed__0_value;
static const lean_closure_object l_Std_Http_Body_Stream_forIn_x27___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_forIn_x27___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___closed__1 = (const lean_object*)&l_Std_Http_Body_Stream_forIn_x27___redArg___closed__1_value;
static const lean_closure_object l_Std_Http_Body_Stream_forIn_x27___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_forIn_x27___redArg___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___closed__2 = (const lean_object*)&l_Std_Http_Body_Stream_forIn_x27___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Body_Stream_instNextChunkAsync___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_recv___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_Stream_instNextChunkAsync___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_instNextChunkAsync___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Body_Stream_instNextChunkAsync = (const lean_object*)&l_Std_Http_Body_Stream_instNextChunkAsync___closed__0_value;
static const lean_string_object l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "the read was cancelled before the body ended"};
static const lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1___closed__0_value;
static const lean_ctor_object l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1___closed__0_value)}};
static const lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1___closed__1 = (const lean_object*)&l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1___closed__1_value;
static const lean_ctor_object l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1___closed__1_value)}};
static const lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1___closed__2 = (const lean_object*)&l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1___closed__2_value;
static const lean_ctor_object l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1___closed__2_value)}};
static const lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1___closed__3 = (const lean_object*)&l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1___closed__3_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Body_Stream_instNextChunkContextAsync___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_instNextChunkContextAsync___closed__0_value;
static const lean_closure_object l_Std_Http_Body_Stream_instNextChunkContextAsync___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__3___boxed, .m_arity = 6, .m_num_fixed = 3, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_instNextChunkContextAsync___closed__0_value),((lean_object*)&l_Std_Http_Body_Stream_forIn_x27___redArg___closed__0_value),((lean_object*)&l_Std_Http_Body_Stream_forIn_x27___redArg___closed__2_value)} };
static const lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___closed__1 = (const lean_object*)&l_Std_Http_Body_Stream_instNextChunkContextAsync___closed__1_value;
LEAN_EXPORT const lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync = (const lean_object*)&l_Std_Http_Body_Stream_instNextChunkContextAsync___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__1(lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "body exceeded maximum size of "};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__2___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__2___closed__0_value;
static const lean_string_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = " bytes"};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__2___closed__1 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__2___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__2(lean_object*, uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_readAll___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_readAll___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_readAll(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg___lam__1(lean_object*, uint64_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint64_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint64_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_drain___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_drain(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "channel closed"};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0___closed__1 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0___closed__1_value;
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0___closed__1_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0___closed__2 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0___closed__2_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__0___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__0___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__0___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__0___closed__1 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__0___closed__1_value;
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__0___closed__1_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__0___closed__2 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__0___closed__2_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__1___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0___closed__1_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__2___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__2___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__2___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__2___closed__1 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__2___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__3(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__4(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__5(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "only one blocked producer is allowed"};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__1 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__1_value;
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__1_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__2 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__2_value;
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__2_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__3 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__3_value;
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__3_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__4 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__4_value;
static const lean_closure_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__4___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__5 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__5_value;
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0___closed__1_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__6 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__6_value;
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__6_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__7 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__7_value;
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__7_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__8 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__8_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___closed__0_value;
static const lean_closure_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___closed__1 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___closed__1_value;
static const lean_closure_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__2___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___closed__1_value)} };
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___closed__2 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___closed__2_value;
static const lean_closure_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__3, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___closed__3 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___closed__3_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_send___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_send___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_send(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_send___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_Body_Stream_offer___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Http_Body_Stream_offer___lam__0___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_offer___lam__0___closed__0_value;
static const lean_ctor_object l_Std_Http_Body_Stream_offer___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_offer___lam__0___closed__0_value)}};
static const lean_object* l_Std_Http_Body_Stream_offer___lam__0___closed__1 = (const lean_object*)&l_Std_Http_Body_Stream_offer___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__3(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_Body_Stream_offer___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__1_value)}};
static const lean_object* l_Std_Http_Body_Stream_offer___lam__5___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_offer___lam__5___closed__0_value;
static const lean_ctor_object l_Std_Http_Body_Stream_offer___lam__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_offer___lam__5___closed__0_value)}};
static const lean_object* l_Std_Http_Body_Stream_offer___lam__5___closed__1 = (const lean_object*)&l_Std_Http_Body_Stream_offer___lam__5___closed__1_value;
static const lean_ctor_object l_Std_Http_Body_Stream_offer___lam__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_offer___lam__5___closed__1_value)}};
static const lean_object* l_Std_Http_Body_Stream_offer___lam__5___closed__2 = (const lean_object*)&l_Std_Http_Body_Stream_offer___lam__5___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__5(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__4(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__6(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__7(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__8(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_Body_Stream_offer___lam__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0___closed__1_value)}};
static const lean_object* l_Std_Http_Body_Stream_offer___lam__9___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_offer___lam__9___closed__0_value;
static const lean_ctor_object l_Std_Http_Body_Stream_offer___lam__9___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_offer___lam__9___closed__0_value)}};
static const lean_object* l_Std_Http_Body_Stream_offer___lam__9___closed__1 = (const lean_object*)&l_Std_Http_Body_Stream_offer___lam__9___closed__1_value;
static const lean_ctor_object l_Std_Http_Body_Stream_offer___lam__9___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_offer___lam__9___closed__1_value)}};
static const lean_object* l_Std_Http_Body_Stream_offer___lam__9___closed__2 = (const lean_object*)&l_Std_Http_Body_Stream_offer___lam__9___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__9(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__12(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__13(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__14(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__14___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__16(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Body_Stream_offer___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_offer___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_Stream_offer___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_offer___closed__0_value;
static const lean_closure_object l_Std_Http_Body_Stream_offer___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_offer___lam__1___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_Stream_offer___closed__1 = (const lean_object*)&l_Std_Http_Body_Stream_offer___closed__1_value;
static const lean_closure_object l_Std_Http_Body_Stream_offer___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_offer___lam__3___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_Stream_offer___closed__2 = (const lean_object*)&l_Std_Http_Body_Stream_offer___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer(lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__1(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_Body_Stream_trySend___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0___closed__1_value)}};
static const lean_object* l_Std_Http_Body_Stream_trySend___lam__4___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_trySend___lam__4___closed__0_value;
static const lean_ctor_object l_Std_Http_Body_Stream_trySend___lam__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_trySend___lam__4___closed__0_value)}};
static const lean_object* l_Std_Http_Body_Stream_trySend___lam__4___closed__1 = (const lean_object*)&l_Std_Http_Body_Stream_trySend___lam__4___closed__1_value;
static const lean_ctor_object l_Std_Http_Body_Stream_trySend___lam__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_trySend___lam__4___closed__1_value)}};
static const lean_object* l_Std_Http_Body_Stream_trySend___lam__4___closed__2 = (const lean_object*)&l_Std_Http_Body_Stream_trySend___lam__4___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__4(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__5(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__6(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Body_Stream_trySend___lam__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_trySend___lam__1___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l_Std_Http_Body_Stream_trySend___lam__7___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_trySend___lam__7___closed__0_value;
static const lean_ctor_object l_Std_Http_Body_Stream_trySend___lam__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Http_Body_Stream_trySend___lam__7___closed__1 = (const lean_object*)&l_Std_Http_Body_Stream_trySend___lam__7___closed__1_value;
static const lean_ctor_object l_Std_Http_Body_Stream_trySend___lam__7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_trySend___lam__7___closed__1_value)}};
static const lean_object* l_Std_Http_Body_Stream_trySend___lam__7___closed__2 = (const lean_object*)&l_Std_Http_Body_Stream_trySend___lam__7___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Body_Stream_trySend___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_trySend___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_Stream_trySend___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_trySend___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_hasInterest___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_hasInterest___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_hasInterest___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_hasInterest___lam__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Body_Stream_hasInterest___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_hasInterest___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_Stream_hasInterest___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_hasInterest___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_hasInterest(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_hasInterest___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_Body_Stream_interestSelector___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__0___closed__0_value)}};
static const lean_object* l_Std_Http_Body_Stream_interestSelector___lam__0___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_interestSelector___lam__0___closed__0_value;
static const lean_ctor_object l_Std_Http_Body_Stream_interestSelector___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Http_Body_Stream_interestSelector___lam__0___closed__1 = (const lean_object*)&l_Std_Http_Body_Stream_interestSelector___lam__0___closed__1_value;
static const lean_ctor_object l_Std_Http_Body_Stream_interestSelector___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_interestSelector___lam__0___closed__1_value)}};
static const lean_object* l_Std_Http_Body_Stream_interestSelector___lam__0___closed__2 = (const lean_object*)&l_Std_Http_Body_Stream_interestSelector___lam__0___closed__2_value;
static const lean_ctor_object l_Std_Http_Body_Stream_interestSelector___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_interestSelector___lam__0___closed__2_value)}};
static const lean_object* l_Std_Http_Body_Stream_interestSelector___lam__0___closed__3 = (const lean_object*)&l_Std_Http_Body_Stream_interestSelector___lam__0___closed__3_value;
static const lean_ctor_object l_Std_Http_Body_Stream_interestSelector___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Http_Body_Stream_interestSelector___lam__0___closed__4 = (const lean_object*)&l_Std_Http_Body_Stream_interestSelector___lam__0___closed__4_value;
static const lean_ctor_object l_Std_Http_Body_Stream_interestSelector___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_interestSelector___lam__0___closed__4_value)}};
static const lean_object* l_Std_Http_Body_Stream_interestSelector___lam__0___closed__5 = (const lean_object*)&l_Std_Http_Body_Stream_interestSelector___lam__0___closed__5_value;
static const lean_ctor_object l_Std_Http_Body_Stream_interestSelector___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_interestSelector___lam__0___closed__5_value)}};
static const lean_object* l_Std_Http_Body_Stream_interestSelector___lam__0___closed__6 = (const lean_object*)&l_Std_Http_Body_Stream_interestSelector___lam__0___closed__6_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_Http_Body_Stream_interestSelector___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "only one blocked interest selector is allowed"};
static const lean_object* l_Std_Http_Body_Stream_interestSelector___lam__3___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_interestSelector___lam__3___closed__0_value;
static const lean_ctor_object l_Std_Http_Body_Stream_interestSelector___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_interestSelector___lam__3___closed__0_value)}};
static const lean_object* l_Std_Http_Body_Stream_interestSelector___lam__3___closed__1 = (const lean_object*)&l_Std_Http_Body_Stream_interestSelector___lam__3___closed__1_value;
static const lean_ctor_object l_Std_Http_Body_Stream_interestSelector___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_interestSelector___lam__3___closed__1_value)}};
static const lean_object* l_Std_Http_Body_Stream_interestSelector___lam__3___closed__2 = (const lean_object*)&l_Std_Http_Body_Stream_interestSelector___lam__3___closed__2_value;
static const lean_ctor_object l_Std_Http_Body_Stream_interestSelector___lam__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_interestSelector___lam__3___closed__2_value)}};
static const lean_object* l_Std_Http_Body_Stream_interestSelector___lam__3___closed__3 = (const lean_object*)&l_Std_Http_Body_Stream_interestSelector___lam__3___closed__3_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__6___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Body_Stream_interestSelector___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_interestSelector___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_Stream_interestSelector___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_interestSelector___closed__0_value;
static const lean_closure_object l_Std_Http_Body_Stream_interestSelector___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_interestSelector___lam__6___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_interestSelector___closed__0_value)} };
static const lean_object* l_Std_Http_Body_Stream_interestSelector___closed__1 = (const lean_object*)&l_Std_Http_Body_Stream_interestSelector___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector(lean_object*);
static const lean_string_object l_Std_Http_Body_Stream_closedSelector___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "only one blocked closed selector is allowed"};
static const lean_object* l_Std_Http_Body_Stream_closedSelector___lam__1___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_closedSelector___lam__1___closed__0_value;
static const lean_ctor_object l_Std_Http_Body_Stream_closedSelector___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_closedSelector___lam__1___closed__0_value)}};
static const lean_object* l_Std_Http_Body_Stream_closedSelector___lam__1___closed__1 = (const lean_object*)&l_Std_Http_Body_Stream_closedSelector___lam__1___closed__1_value;
static const lean_ctor_object l_Std_Http_Body_Stream_closedSelector___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_closedSelector___lam__1___closed__1_value)}};
static const lean_object* l_Std_Http_Body_Stream_closedSelector___lam__1___closed__2 = (const lean_object*)&l_Std_Http_Body_Stream_closedSelector___lam__1___closed__2_value;
static const lean_ctor_object l_Std_Http_Body_Stream_closedSelector___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_closedSelector___lam__1___closed__2_value)}};
static const lean_object* l_Std_Http_Body_Stream_closedSelector___lam__1___closed__3 = (const lean_object*)&l_Std_Http_Body_Stream_closedSelector___lam__1___closed__3_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_Body_Stream_closedSelector___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Http_Body_Stream_closedSelector___lam__3___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_closedSelector___lam__3___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__3(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__4___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Body_Stream_closedSelector___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_closedSelector___lam__3___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_Stream_closedSelector___closed__0 = (const lean_object*)&l_Std_Http_Body_Stream_closedSelector___closed__0_value;
static const lean_closure_object l_Std_Http_Body_Stream_closedSelector___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_closedSelector___lam__4___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_closedSelector___closed__0_value)} };
static const lean_object* l_Std_Http_Body_Stream_closedSelector___closed__1 = (const lean_object*)&l_Std_Http_Body_Stream_closedSelector___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__3(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__5___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_Body_stream___lam__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Http_Body_stream___lam__6___closed__0 = (const lean_object*)&l_Std_Http_Body_stream___lam__6___closed__0_value;
static const lean_closure_object l_Std_Http_Body_stream___lam__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_stream___lam__5___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Http_Body_stream___lam__6___closed__0_value)} };
static const lean_object* l_Std_Http_Body_stream___lam__6___closed__1 = (const lean_object*)&l_Std_Http_Body_stream___lam__6___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_stream(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_fromBytes___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_fromBytes___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_fromBytes___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_fromBytes___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_fromBytes(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_fromBytes___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_empty___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_empty___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_Body_empty___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Http_Body_empty___lam__2___closed__0 = (const lean_object*)&l_Std_Http_Body_empty___lam__2___closed__0_value;
static const lean_ctor_object l_Std_Http_Body_empty___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Body_empty___lam__2___closed__0_value)}};
static const lean_object* l_Std_Http_Body_empty___lam__2___closed__1 = (const lean_object*)&l_Std_Http_Body_empty___lam__2___closed__1_value;
static const lean_closure_object l_Std_Http_Body_empty___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_stream___lam__5___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Http_Body_empty___lam__2___closed__1_value)} };
static const lean_object* l_Std_Http_Body_empty___lam__2___closed__2 = (const lean_object*)&l_Std_Http_Body_empty___lam__2___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_empty___lam__2(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_empty___lam__2___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Body_empty___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_empty___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_empty___closed__0 = (const lean_object*)&l_Std_Http_Body_empty___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_empty();
LEAN_EXPORT lean_object* l_Std_Http_Body_empty___boxed(lean_object*);
static const lean_closure_object l_Std_Http_Body_instForInAsyncStreamChunk___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_forIn___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_instForInAsyncStreamChunk___closed__0 = (const lean_object*)&l_Std_Http_Body_instForInAsyncStreamChunk___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Body_instForInAsyncStreamChunk = (const lean_object*)&l_Std_Http_Body_instForInAsyncStreamChunk___closed__0_value;
static const lean_closure_object l_Std_Http_Body_instForInContextAsyncStreamChunk___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_forIn_x27___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_instForInContextAsyncStreamChunk___closed__0 = (const lean_object*)&l_Std_Http_Body_instForInContextAsyncStreamChunk___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Body_instForInContextAsyncStreamChunk = (const lean_object*)&l_Std_Http_Body_instForInContextAsyncStreamChunk___closed__0_value;
static const lean_closure_object l_Std_Http_Body_instStream___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_close___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_instStream___closed__0 = (const lean_object*)&l_Std_Http_Body_instStream___closed__0_value;
static const lean_closure_object l_Std_Http_Body_instStream___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_isClosed___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_instStream___closed__1 = (const lean_object*)&l_Std_Http_Body_instStream___closed__1_value;
static const lean_closure_object l_Std_Http_Body_instStream___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_recvSelector, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_instStream___closed__2 = (const lean_object*)&l_Std_Http_Body_instStream___closed__2_value;
static const lean_closure_object l_Std_Http_Body_instStream___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_tryRecvBody___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_instStream___closed__3 = (const lean_object*)&l_Std_Http_Body_instStream___closed__3_value;
static const lean_closure_object l_Std_Http_Body_instStream___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_getKnownSize___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_instStream___closed__4 = (const lean_object*)&l_Std_Http_Body_instStream___closed__4_value;
static const lean_closure_object l_Std_Http_Body_instStream___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Stream_setKnownSize___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_instStream___closed__5 = (const lean_object*)&l_Std_Http_Body_instStream___closed__5_value;
static const lean_ctor_object l_Std_Http_Body_instStream___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*7 + 0, .m_other = 7, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Body_Stream_instNextChunkAsync___closed__0_value),((lean_object*)&l_Std_Http_Body_instStream___closed__0_value),((lean_object*)&l_Std_Http_Body_instStream___closed__1_value),((lean_object*)&l_Std_Http_Body_instStream___closed__2_value),((lean_object*)&l_Std_Http_Body_instStream___closed__3_value),((lean_object*)&l_Std_Http_Body_instStream___closed__4_value),((lean_object*)&l_Std_Http_Body_instStream___closed__5_value)}};
static const lean_object* l_Std_Http_Body_instStream___closed__6 = (const lean_object*)&l_Std_Http_Body_instStream___closed__6_value;
LEAN_EXPORT const lean_object* l_Std_Http_Body_instStream = (const lean_object*)&l_Std_Http_Body_instStream___closed__6_value;
static const lean_closure_object l_Std_Http_Body_instCoeStreamAny___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_Any_ofBody, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Http_Body_instStream___closed__6_value)} };
static const lean_object* l_Std_Http_Body_instCoeStreamAny___closed__0 = (const lean_object*)&l_Std_Http_Body_instCoeStreamAny___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Body_instCoeStreamAny = (const lean_object*)&l_Std_Http_Body_instCoeStreamAny___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_instCoeResponseStreamAny___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Body_instCoeResponseStreamAny___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_instCoeResponseStreamAny___lam__0, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Http_Body_instStream___closed__6_value)} };
static const lean_object* l_Std_Http_Body_instCoeResponseStreamAny___closed__0 = (const lean_object*)&l_Std_Http_Body_instCoeResponseStreamAny___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Body_instCoeResponseStreamAny = (const lean_object*)&l_Std_Http_Body_instCoeResponseStreamAny___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___lam__0___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Http_Body_instStream___closed__6_value)} };
static const lean_object* l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___closed__0 = (const lean_object*)&l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___closed__0_value;
static const lean_closure_object l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___lam__1___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___closed__0_value)} };
static const lean_object* l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___closed__1 = (const lean_object*)&l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___closed__1_value;
LEAN_EXPORT const lean_object* l_Std_Http_Body_instCoeContextAsyncResponseStreamAny = (const lean_object*)&l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_Body_instCoeAsyncResponseStreamContextAsyncAny___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_instCoeAsyncResponseStreamContextAsyncAny___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Body_instCoeAsyncResponseStreamContextAsyncAny___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_instCoeAsyncResponseStreamContextAsyncAny___lam__1___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___closed__0_value)} };
static const lean_object* l_Std_Http_Body_instCoeAsyncResponseStreamContextAsyncAny___closed__0 = (const lean_object*)&l_Std_Http_Body_instCoeAsyncResponseStreamContextAsyncAny___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Body_instCoeAsyncResponseStreamContextAsyncAny = (const lean_object*)&l_Std_Http_Body_instCoeAsyncResponseStreamContextAsyncAny___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_Request_Builder_stream___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Request_Builder_stream___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Request_Builder_stream(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Request_Builder_stream___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Response_Builder_stream___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Response_Builder_stream___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Response_Builder_stream(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Response_Builder_stream___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_ctorIdx___impl(v_x_3_);
lean_dec_ref(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
if (lean_obj_tag(v_t_5_) == 0)
{
lean_object* v_promise_7_; lean_object* v___x_8_; 
v_promise_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_promise_7_);
lean_dec_ref_known(v_t_5_, 1);
v___x_8_ = lean_apply_1(v_k_6_, v_promise_7_);
return v___x_8_;
}
else
{
lean_object* v_finished_9_; lean_object* v___x_10_; 
v_finished_9_ = lean_ctor_get(v_t_5_, 0);
lean_inc_ref(v_finished_9_);
lean_dec_ref_known(v_t_5_, 1);
v___x_10_ = lean_apply_1(v_k_6_, v_finished_9_);
return v___x_10_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_ctorElim(lean_object* v_motive_11_, lean_object* v_ctorIdx_12_, lean_object* v_t_13_, lean_object* v_h_14_, lean_object* v_k_15_){
_start:
{
lean_object* v___x_16_; 
v___x_16_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_ctorElim___redArg(v_t_13_, v_k_15_);
return v___x_16_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_ctorElim___boxed(lean_object* v_motive_17_, lean_object* v_ctorIdx_18_, lean_object* v_t_19_, lean_object* v_h_20_, lean_object* v_k_21_){
_start:
{
lean_object* v_res_22_; 
v_res_22_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_ctorElim(v_motive_17_, v_ctorIdx_18_, v_t_19_, v_h_20_, v_k_21_);
lean_dec(v_ctorIdx_18_);
return v_res_22_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_normal_elim___redArg(lean_object* v_t_23_, lean_object* v_normal_24_){
_start:
{
lean_object* v___x_25_; 
v___x_25_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_ctorElim___redArg(v_t_23_, v_normal_24_);
return v___x_25_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_normal_elim(lean_object* v_motive_26_, lean_object* v_t_27_, lean_object* v_h_28_, lean_object* v_normal_29_){
_start:
{
lean_object* v___x_30_; 
v___x_30_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_ctorElim___redArg(v_t_27_, v_normal_29_);
return v___x_30_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_select_elim___redArg(lean_object* v_t_31_, lean_object* v_select_32_){
_start:
{
lean_object* v___x_33_; 
v___x_33_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_ctorElim___redArg(v_t_31_, v_select_32_);
return v___x_33_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_select_elim(lean_object* v_motive_34_, lean_object* v_t_35_, lean_object* v_h_36_, lean_object* v_select_37_){
_start:
{
lean_object* v___x_38_; 
v___x_38_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_ctorElim___redArg(v_t_35_, v_select_37_);
return v___x_38_;
}
}
LEAN_EXPORT uint8_t l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve_spec__0(lean_object* v_x_39_, lean_object* v_w_40_, lean_object* v_lose_41_){
_start:
{
lean_object* v_finished_43_; lean_object* v_promise_44_; lean_object* v___x_45_; uint8_t v___y_47_; uint8_t v___x_54_; 
v_finished_43_ = lean_ctor_get(v_w_40_, 0);
v_promise_44_ = lean_ctor_get(v_w_40_, 1);
v___x_45_ = lean_st_ref_take(v_finished_43_);
v___x_54_ = lean_unbox(v___x_45_);
lean_dec(v___x_45_);
if (v___x_54_ == 0)
{
uint8_t v___x_55_; 
v___x_55_ = 1;
v___y_47_ = v___x_55_;
goto v___jp_46_;
}
else
{
uint8_t v___x_56_; 
v___x_56_ = 0;
v___y_47_ = v___x_56_;
goto v___jp_46_;
}
v___jp_46_:
{
uint8_t v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; 
v___x_48_ = 1;
v___x_49_ = lean_box(v___x_48_);
v___x_50_ = lean_st_ref_put(v_finished_43_, v___x_49_);
if (v___y_47_ == 0)
{
lean_object* v___x_51_; uint8_t v___x_52_; 
lean_dec_ref(v_x_39_);
v___x_51_ = lean_apply_1(v_lose_41_, lean_box(0));
v___x_52_ = lean_unbox(v___x_51_);
return v___x_52_;
}
else
{
lean_object* v___x_53_; 
lean_dec_ref(v_lose_41_);
v___x_53_ = lean_io_promise_resolve(v_x_39_, v_promise_44_);
return v___y_47_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve_spec__0___boxed(lean_object* v_x_57_, lean_object* v_w_58_, lean_object* v_lose_59_, lean_object* v___y_60_){
_start:
{
uint8_t v_res_61_; lean_object* v_r_62_; 
v_res_61_ = l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve_spec__0(v_x_57_, v_w_58_, v_lose_59_);
lean_dec_ref(v_w_58_);
v_r_62_ = lean_box(v_res_61_);
return v_r_62_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve___lam__0(uint8_t v___x_63_){
_start:
{
return v___x_63_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve___lam__0___boxed(lean_object* v___x_65_, lean_object* v___y_66_){
_start:
{
uint8_t v___x_312__boxed_67_; uint8_t v_res_68_; lean_object* v_r_69_; 
v___x_312__boxed_67_ = lean_unbox(v___x_65_);
v_res_68_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve___lam__0(v___x_312__boxed_67_);
v_r_69_ = lean_box(v_res_68_);
return v_r_69_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve(lean_object* v_c_73_, lean_object* v_x_74_){
_start:
{
if (lean_obj_tag(v_c_73_) == 0)
{
lean_object* v_promise_76_; lean_object* v___x_77_; uint8_t v___x_78_; 
v_promise_76_ = lean_ctor_get(v_c_73_, 0);
v___x_77_ = lean_io_promise_resolve(v_x_74_, v_promise_76_);
v___x_78_ = 1;
return v___x_78_;
}
else
{
lean_object* v_finished_79_; lean_object* v_lose_80_; uint8_t v___x_81_; 
v_finished_79_ = lean_ctor_get(v_c_73_, 0);
v_lose_80_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve___closed__0));
v___x_81_ = l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve_spec__0(v_x_74_, v_finished_79_, v_lose_80_);
return v___x_81_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve___boxed(lean_object* v_c_82_, lean_object* v_x_83_, lean_object* v_a_84_){
_start:
{
uint8_t v_res_85_; lean_object* v_r_86_; 
v_res_85_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve(v_c_82_, v_x_83_);
lean_dec_ref(v_c_82_);
v_r_86_ = lean_box(v_res_85_);
return v_r_86_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_joinPieces_spec__0_spec__0(lean_object* v_as_87_, size_t v_i_88_, size_t v_stop_89_, lean_object* v_b_90_){
_start:
{
uint8_t v___x_91_; 
v___x_91_ = lean_usize_dec_eq(v_i_88_, v_stop_89_);
if (v___x_91_ == 0)
{
size_t v___x_92_; size_t v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; 
v___x_92_ = ((size_t)1ULL);
v___x_93_ = lean_usize_sub(v_i_88_, v___x_92_);
v___x_94_ = lean_array_uget_borrowed(v_as_87_, v___x_93_);
v___x_95_ = lean_unsigned_to_nat(0u);
v___x_96_ = lean_byte_array_size(v_b_90_);
v___x_97_ = lean_byte_array_size(v___x_94_);
v___x_98_ = lean_byte_array_copy_slice(v___x_94_, v___x_95_, v_b_90_, v___x_96_, v___x_97_, v___x_91_);
v_i_88_ = v___x_93_;
v_b_90_ = v___x_98_;
goto _start;
}
else
{
return v_b_90_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_joinPieces_spec__0_spec__0___boxed(lean_object* v_as_100_, lean_object* v_i_101_, lean_object* v_stop_102_, lean_object* v_b_103_){
_start:
{
size_t v_i_boxed_104_; size_t v_stop_boxed_105_; lean_object* v_res_106_; 
v_i_boxed_104_ = lean_unbox_usize(v_i_101_);
lean_dec(v_i_101_);
v_stop_boxed_105_ = lean_unbox_usize(v_stop_102_);
lean_dec(v_stop_102_);
v_res_106_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_joinPieces_spec__0_spec__0(v_as_100_, v_i_boxed_104_, v_stop_boxed_105_, v_b_103_);
lean_dec_ref(v_as_100_);
return v_res_106_;
}
}
LEAN_EXPORT lean_object* l_List_foldrTR___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_joinPieces_spec__0(lean_object* v_init_107_, lean_object* v_l_108_){
_start:
{
lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; uint8_t v___x_112_; 
v___x_109_ = lean_array_mk(v_l_108_);
v___x_110_ = lean_array_get_size(v___x_109_);
v___x_111_ = lean_unsigned_to_nat(0u);
v___x_112_ = lean_nat_dec_lt(v___x_111_, v___x_110_);
if (v___x_112_ == 0)
{
lean_dec_ref(v___x_109_);
return v_init_107_;
}
else
{
size_t v___x_113_; size_t v___x_114_; lean_object* v___x_115_; 
v___x_113_ = lean_usize_of_nat(v___x_110_);
v___x_114_ = ((size_t)0ULL);
v___x_115_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_joinPieces_spec__0_spec__0(v___x_109_, v___x_113_, v___x_114_, v_init_107_);
lean_dec_ref(v___x_109_);
return v___x_115_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_joinPieces(lean_object* v_pieces_116_, lean_object* v_size_117_){
_start:
{
if (lean_obj_tag(v_pieces_116_) == 0)
{
goto v___jp_118_;
}
else
{
lean_object* v_tail_121_; 
v_tail_121_ = lean_ctor_get(v_pieces_116_, 1);
if (lean_obj_tag(v_tail_121_) == 0)
{
lean_object* v_head_122_; 
v_head_122_ = lean_ctor_get(v_pieces_116_, 0);
lean_inc(v_head_122_);
lean_dec_ref_known(v_pieces_116_, 2);
return v_head_122_;
}
else
{
goto v___jp_118_;
}
}
v___jp_118_:
{
lean_object* v___x_119_; lean_object* v___x_120_; 
v___x_119_ = lean_mk_empty_byte_array(v_size_117_);
v___x_120_ = l_List_foldrTR___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_joinPieces_spec__0(v___x_119_, v_pieces_116_);
return v___x_120_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_joinPieces___boxed(lean_object* v_pieces_123_, lean_object* v_size_124_){
_start:
{
lean_object* v_res_125_; 
v_res_125_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_joinPieces(v_pieces_123_, v_size_124_);
lean_dec(v_size_124_);
return v_res_125_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Incomplete_push(lean_object* v_pending_126_, lean_object* v_chunk_127_){
_start:
{
if (lean_obj_tag(v_pending_126_) == 0)
{
lean_object* v_data_128_; lean_object* v_extensions_129_; lean_object* v___x_131_; uint8_t v_isShared_132_; uint8_t v_isSharedCheck_139_; 
v_data_128_ = lean_ctor_get(v_chunk_127_, 0);
v_extensions_129_ = lean_ctor_get(v_chunk_127_, 1);
v_isSharedCheck_139_ = !lean_is_exclusive(v_chunk_127_);
if (v_isSharedCheck_139_ == 0)
{
v___x_131_ = v_chunk_127_;
v_isShared_132_ = v_isSharedCheck_139_;
goto v_resetjp_130_;
}
else
{
lean_inc(v_extensions_129_);
lean_inc(v_data_128_);
lean_dec(v_chunk_127_);
v___x_131_ = lean_box(0);
v_isShared_132_ = v_isSharedCheck_139_;
goto v_resetjp_130_;
}
v_resetjp_130_:
{
lean_object* v___x_133_; lean_object* v___x_135_; 
v___x_133_ = lean_box(0);
lean_inc_ref(v_data_128_);
if (v_isShared_132_ == 0)
{
lean_ctor_set_tag(v___x_131_, 1);
lean_ctor_set(v___x_131_, 1, v___x_133_);
v___x_135_ = v___x_131_;
goto v_reusejp_134_;
}
else
{
lean_object* v_reuseFailAlloc_138_; 
v_reuseFailAlloc_138_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_138_, 0, v_data_128_);
lean_ctor_set(v_reuseFailAlloc_138_, 1, v___x_133_);
v___x_135_ = v_reuseFailAlloc_138_;
goto v_reusejp_134_;
}
v_reusejp_134_:
{
lean_object* v___x_136_; lean_object* v___x_137_; 
v___x_136_ = lean_byte_array_size(v_data_128_);
lean_dec_ref(v_data_128_);
v___x_137_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_137_, 0, v___x_135_);
lean_ctor_set(v___x_137_, 1, v___x_136_);
lean_ctor_set(v___x_137_, 2, v_extensions_129_);
return v___x_137_;
}
}
}
else
{
lean_object* v_val_140_; lean_object* v_data_141_; lean_object* v_extensions_142_; lean_object* v___x_144_; uint8_t v_isShared_145_; uint8_t v_isSharedCheck_167_; 
v_val_140_ = lean_ctor_get(v_pending_126_, 0);
lean_inc(v_val_140_);
lean_dec_ref_known(v_pending_126_, 1);
v_data_141_ = lean_ctor_get(v_chunk_127_, 0);
v_extensions_142_ = lean_ctor_get(v_chunk_127_, 1);
v_isSharedCheck_167_ = !lean_is_exclusive(v_chunk_127_);
if (v_isSharedCheck_167_ == 0)
{
v___x_144_ = v_chunk_127_;
v_isShared_145_ = v_isSharedCheck_167_;
goto v_resetjp_143_;
}
else
{
lean_inc(v_extensions_142_);
lean_inc(v_data_141_);
lean_dec(v_chunk_127_);
v___x_144_ = lean_box(0);
v_isShared_145_ = v_isSharedCheck_167_;
goto v_resetjp_143_;
}
v_resetjp_143_:
{
lean_object* v_pieces_146_; lean_object* v_size_147_; lean_object* v_extensions_148_; lean_object* v___x_150_; uint8_t v_isShared_151_; uint8_t v_isSharedCheck_166_; 
v_pieces_146_ = lean_ctor_get(v_val_140_, 0);
v_size_147_ = lean_ctor_get(v_val_140_, 1);
v_extensions_148_ = lean_ctor_get(v_val_140_, 2);
v_isSharedCheck_166_ = !lean_is_exclusive(v_val_140_);
if (v_isSharedCheck_166_ == 0)
{
v___x_150_ = v_val_140_;
v_isShared_151_ = v_isSharedCheck_166_;
goto v_resetjp_149_;
}
else
{
lean_inc(v_extensions_148_);
lean_inc(v_size_147_);
lean_inc(v_pieces_146_);
lean_dec(v_val_140_);
v___x_150_ = lean_box(0);
v_isShared_151_ = v_isSharedCheck_166_;
goto v_resetjp_149_;
}
v_resetjp_149_:
{
lean_object* v___x_153_; 
lean_inc_ref(v_data_141_);
if (v_isShared_145_ == 0)
{
lean_ctor_set_tag(v___x_144_, 1);
lean_ctor_set(v___x_144_, 1, v_pieces_146_);
v___x_153_ = v___x_144_;
goto v_reusejp_152_;
}
else
{
lean_object* v_reuseFailAlloc_165_; 
v_reuseFailAlloc_165_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_165_, 0, v_data_141_);
lean_ctor_set(v_reuseFailAlloc_165_, 1, v_pieces_146_);
v___x_153_ = v_reuseFailAlloc_165_;
goto v_reusejp_152_;
}
v_reusejp_152_:
{
lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; uint8_t v___x_158_; 
v___x_154_ = lean_byte_array_size(v_data_141_);
lean_dec_ref(v_data_141_);
v___x_155_ = lean_nat_add(v_size_147_, v___x_154_);
lean_dec(v_size_147_);
v___x_156_ = lean_array_get_size(v_extensions_148_);
v___x_157_ = lean_unsigned_to_nat(0u);
v___x_158_ = lean_nat_dec_eq(v___x_156_, v___x_157_);
if (v___x_158_ == 0)
{
lean_object* v___x_160_; 
lean_dec_ref(v_extensions_142_);
if (v_isShared_151_ == 0)
{
lean_ctor_set(v___x_150_, 1, v___x_155_);
lean_ctor_set(v___x_150_, 0, v___x_153_);
v___x_160_ = v___x_150_;
goto v_reusejp_159_;
}
else
{
lean_object* v_reuseFailAlloc_161_; 
v_reuseFailAlloc_161_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_161_, 0, v___x_153_);
lean_ctor_set(v_reuseFailAlloc_161_, 1, v___x_155_);
lean_ctor_set(v_reuseFailAlloc_161_, 2, v_extensions_148_);
v___x_160_ = v_reuseFailAlloc_161_;
goto v_reusejp_159_;
}
v_reusejp_159_:
{
return v___x_160_;
}
}
else
{
lean_object* v___x_163_; 
lean_dec_ref(v_extensions_148_);
if (v_isShared_151_ == 0)
{
lean_ctor_set(v___x_150_, 2, v_extensions_142_);
lean_ctor_set(v___x_150_, 1, v___x_155_);
lean_ctor_set(v___x_150_, 0, v___x_153_);
v___x_163_ = v___x_150_;
goto v_reusejp_162_;
}
else
{
lean_object* v_reuseFailAlloc_164_; 
v_reuseFailAlloc_164_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_164_, 0, v___x_153_);
lean_ctor_set(v_reuseFailAlloc_164_, 1, v___x_155_);
lean_ctor_set(v_reuseFailAlloc_164_, 2, v_extensions_142_);
v___x_163_ = v_reuseFailAlloc_164_;
goto v_reusejp_162_;
}
v_reusejp_162_:
{
return v___x_163_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Incomplete_toChunk(lean_object* v_pending_168_){
_start:
{
lean_object* v_pieces_169_; lean_object* v_size_170_; lean_object* v_extensions_171_; lean_object* v___x_172_; lean_object* v___x_173_; 
v_pieces_169_ = lean_ctor_get(v_pending_168_, 0);
lean_inc(v_pieces_169_);
v_size_170_ = lean_ctor_get(v_pending_168_, 1);
lean_inc(v_size_170_);
v_extensions_171_ = lean_ctor_get(v_pending_168_, 2);
lean_inc_ref(v_extensions_171_);
lean_dec_ref(v_pending_168_);
v___x_172_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_joinPieces(v_pieces_169_, v_size_170_);
lean_dec(v_size_170_);
v___x_173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_173_, 0, v___x_172_);
lean_ctor_set(v___x_173_, 1, v_extensions_171_);
return v___x_173_;
}
}
LEAN_EXPORT uint8_t l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_resolveInterestWaiter_spec__0(uint8_t v_x_174_, lean_object* v_w_175_, lean_object* v_lose_176_){
_start:
{
lean_object* v_finished_178_; lean_object* v_promise_179_; lean_object* v___x_180_; uint8_t v___y_182_; uint8_t v___x_191_; 
v_finished_178_ = lean_ctor_get(v_w_175_, 0);
v_promise_179_ = lean_ctor_get(v_w_175_, 1);
v___x_180_ = lean_st_ref_take(v_finished_178_);
v___x_191_ = lean_unbox(v___x_180_);
lean_dec(v___x_180_);
if (v___x_191_ == 0)
{
uint8_t v___x_192_; 
v___x_192_ = 1;
v___y_182_ = v___x_192_;
goto v___jp_181_;
}
else
{
uint8_t v___x_193_; 
v___x_193_ = 0;
v___y_182_ = v___x_193_;
goto v___jp_181_;
}
v___jp_181_:
{
uint8_t v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; 
v___x_183_ = 1;
v___x_184_ = lean_box(v___x_183_);
v___x_185_ = lean_st_ref_put(v_finished_178_, v___x_184_);
if (v___y_182_ == 0)
{
lean_object* v___x_186_; uint8_t v___x_187_; 
v___x_186_ = lean_apply_1(v_lose_176_, lean_box(0));
v___x_187_ = lean_unbox(v___x_186_);
return v___x_187_;
}
else
{
lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; 
lean_dec_ref(v_lose_176_);
v___x_188_ = lean_box(v_x_174_);
v___x_189_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_189_, 0, v___x_188_);
v___x_190_ = lean_io_promise_resolve(v___x_189_, v_promise_179_);
return v___y_182_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_resolveInterestWaiter_spec__0___boxed(lean_object* v_x_194_, lean_object* v_w_195_, lean_object* v_lose_196_, lean_object* v___y_197_){
_start:
{
uint8_t v_x_boxed_198_; uint8_t v_res_199_; lean_object* v_r_200_; 
v_x_boxed_198_ = lean_unbox(v_x_194_);
v_res_199_ = l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_resolveInterestWaiter_spec__0(v_x_boxed_198_, v_w_195_, v_lose_196_);
lean_dec_ref(v_w_195_);
v_r_200_ = lean_box(v_res_199_);
return v_r_200_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_resolveInterestWaiter(lean_object* v_waiter_201_, uint8_t v_x_202_){
_start:
{
lean_object* v_lose_204_; uint8_t v___x_205_; 
v_lose_204_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve___closed__0));
v___x_205_ = l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_resolveInterestWaiter_spec__0(v_x_202_, v_waiter_201_, v_lose_204_);
return v___x_205_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_resolveInterestWaiter___boxed(lean_object* v_waiter_206_, lean_object* v_x_207_, lean_object* v_a_208_){
_start:
{
uint8_t v_x_boxed_209_; uint8_t v_res_210_; lean_object* v_r_211_; 
v_x_boxed_209_ = lean_unbox(v_x_207_);
v_res_210_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_resolveInterestWaiter(v_waiter_206_, v_x_boxed_209_);
lean_dec_ref(v_waiter_206_);
v_r_211_ = lean_box(v_res_210_);
return v_r_211_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Ending_ctorIdx___impl(lean_object* v_x_212_){
_start:
{
lean_object* v___x_213_; 
v___x_213_ = lean_obj_tag_nat(v_x_212_);
return v___x_213_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Ending_ctorIdx___impl___boxed(lean_object* v_x_214_){
_start:
{
lean_object* v_res_215_; 
v_res_215_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Ending_ctorIdx___impl(v_x_214_);
lean_dec(v_x_214_);
return v_res_215_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Ending_ctorElim___redArg(lean_object* v_t_216_, lean_object* v_k_217_){
_start:
{
if (lean_obj_tag(v_t_216_) == 0)
{
return v_k_217_;
}
else
{
lean_object* v_err_218_; lean_object* v___x_219_; 
v_err_218_ = lean_ctor_get(v_t_216_, 0);
lean_inc(v_err_218_);
lean_dec_ref_known(v_t_216_, 1);
v___x_219_ = lean_apply_1(v_k_217_, v_err_218_);
return v___x_219_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Ending_ctorElim(lean_object* v_motive_220_, lean_object* v_ctorIdx_221_, lean_object* v_t_222_, lean_object* v_h_223_, lean_object* v_k_224_){
_start:
{
lean_object* v___x_225_; 
v___x_225_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Ending_ctorElim___redArg(v_t_222_, v_k_224_);
return v___x_225_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Ending_ctorElim___boxed(lean_object* v_motive_226_, lean_object* v_ctorIdx_227_, lean_object* v_t_228_, lean_object* v_h_229_, lean_object* v_k_230_){
_start:
{
lean_object* v_res_231_; 
v_res_231_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Ending_ctorElim(v_motive_226_, v_ctorIdx_227_, v_t_228_, v_h_229_, v_k_230_);
lean_dec(v_ctorIdx_227_);
return v_res_231_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Ending_clean_elim___redArg(lean_object* v_t_232_, lean_object* v_clean_233_){
_start:
{
lean_object* v___x_234_; 
v___x_234_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Ending_ctorElim___redArg(v_t_232_, v_clean_233_);
return v___x_234_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Ending_clean_elim(lean_object* v_motive_235_, lean_object* v_t_236_, lean_object* v_h_237_, lean_object* v_clean_238_){
_start:
{
lean_object* v___x_239_; 
v___x_239_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Ending_ctorElim___redArg(v_t_236_, v_clean_238_);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Ending_failed_elim___redArg(lean_object* v_t_240_, lean_object* v_failed_241_){
_start:
{
lean_object* v___x_242_; 
v___x_242_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Ending_ctorElim___redArg(v_t_240_, v_failed_241_);
return v___x_242_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Ending_failed_elim(lean_object* v_motive_243_, lean_object* v_t_244_, lean_object* v_h_245_, lean_object* v_failed_246_){
_start:
{
lean_object* v___x_247_; 
v___x_247_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Ending_ctorElim___redArg(v_t_244_, v_failed_246_);
return v___x_247_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_mkStream___lam__0(lean_object* v_x_259_){
_start:
{
if (lean_obj_tag(v_x_259_) == 0)
{
lean_object* v_a_261_; lean_object* v___x_263_; uint8_t v_isShared_264_; uint8_t v_isSharedCheck_269_; 
v_a_261_ = lean_ctor_get(v_x_259_, 0);
v_isSharedCheck_269_ = !lean_is_exclusive(v_x_259_);
if (v_isSharedCheck_269_ == 0)
{
v___x_263_ = v_x_259_;
v_isShared_264_ = v_isSharedCheck_269_;
goto v_resetjp_262_;
}
else
{
lean_inc(v_a_261_);
lean_dec(v_x_259_);
v___x_263_ = lean_box(0);
v_isShared_264_ = v_isSharedCheck_269_;
goto v_resetjp_262_;
}
v_resetjp_262_:
{
lean_object* v___x_266_; 
if (v_isShared_264_ == 0)
{
v___x_266_ = v___x_263_;
goto v_reusejp_265_;
}
else
{
lean_object* v_reuseFailAlloc_268_; 
v_reuseFailAlloc_268_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_268_, 0, v_a_261_);
v___x_266_ = v_reuseFailAlloc_268_;
goto v_reusejp_265_;
}
v_reusejp_265_:
{
lean_object* v___x_267_; 
v___x_267_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_267_, 0, v___x_266_);
return v___x_267_;
}
}
}
else
{
lean_object* v_a_270_; lean_object* v___x_272_; uint8_t v_isShared_273_; uint8_t v_isSharedCheck_278_; 
v_a_270_ = lean_ctor_get(v_x_259_, 0);
v_isSharedCheck_278_ = !lean_is_exclusive(v_x_259_);
if (v_isSharedCheck_278_ == 0)
{
v___x_272_ = v_x_259_;
v_isShared_273_ = v_isSharedCheck_278_;
goto v_resetjp_271_;
}
else
{
lean_inc(v_a_270_);
lean_dec(v_x_259_);
v___x_272_ = lean_box(0);
v_isShared_273_ = v_isSharedCheck_278_;
goto v_resetjp_271_;
}
v_resetjp_271_:
{
lean_object* v___x_275_; 
if (v_isShared_273_ == 0)
{
v___x_275_ = v___x_272_;
goto v_reusejp_274_;
}
else
{
lean_object* v_reuseFailAlloc_277_; 
v_reuseFailAlloc_277_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_277_, 0, v_a_270_);
v___x_275_ = v_reuseFailAlloc_277_;
goto v_reusejp_274_;
}
v_reusejp_274_:
{
lean_object* v___x_276_; 
v___x_276_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_276_, 0, v___x_275_);
return v___x_276_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_mkStream___lam__0___boxed(lean_object* v_x_279_, lean_object* v___y_280_){
_start:
{
lean_object* v_res_281_; 
v_res_281_ = l_Std_Http_Body_mkStream___lam__0(v_x_279_);
return v_res_281_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_mkStream(){
_start:
{
lean_object* v___f_287_; uint8_t v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; 
v___f_287_ = ((lean_object*)(l_Std_Http_Body_mkStream___closed__0));
v___x_288_ = 0;
v___x_289_ = ((lean_object*)(l_Std_Http_Body_mkStream___closed__1));
v___x_290_ = lean_unsigned_to_nat(0u);
v___x_291_ = l_Std_Mutex_new___redArg(v___x_289_);
v___x_292_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_292_, 0, v___x_291_);
v___x_293_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_293_, 0, v___x_292_);
v___x_294_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_290_, v___x_288_, v___x_293_, v___f_287_);
return v___x_294_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_mkStream___boxed(lean_object* v_a_295_){
_start:
{
lean_object* v_res_296_; 
v_res_296_ = l_Std_Http_Body_mkStream();
return v_res_296_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize(lean_object* v_knownSize_297_, lean_object* v_chunk_298_){
_start:
{
if (lean_obj_tag(v_knownSize_297_) == 0)
{
return v_knownSize_297_;
}
else
{
lean_object* v_val_299_; 
v_val_299_ = lean_ctor_get(v_knownSize_297_, 0);
lean_inc(v_val_299_);
if (lean_obj_tag(v_val_299_) == 0)
{
return v_knownSize_297_;
}
else
{
lean_object* v___x_301_; uint8_t v_isShared_302_; uint8_t v_isSharedCheck_317_; 
v_isSharedCheck_317_ = !lean_is_exclusive(v_knownSize_297_);
if (v_isSharedCheck_317_ == 0)
{
lean_object* v_unused_318_; 
v_unused_318_ = lean_ctor_get(v_knownSize_297_, 0);
lean_dec(v_unused_318_);
v___x_301_ = v_knownSize_297_;
v_isShared_302_ = v_isSharedCheck_317_;
goto v_resetjp_300_;
}
else
{
lean_dec(v_knownSize_297_);
v___x_301_ = lean_box(0);
v_isShared_302_ = v_isSharedCheck_317_;
goto v_resetjp_300_;
}
v_resetjp_300_:
{
lean_object* v_n_303_; lean_object* v___x_305_; uint8_t v_isShared_306_; uint8_t v_isSharedCheck_316_; 
v_n_303_ = lean_ctor_get(v_val_299_, 0);
v_isSharedCheck_316_ = !lean_is_exclusive(v_val_299_);
if (v_isSharedCheck_316_ == 0)
{
v___x_305_ = v_val_299_;
v_isShared_306_ = v_isSharedCheck_316_;
goto v_resetjp_304_;
}
else
{
lean_inc(v_n_303_);
lean_dec(v_val_299_);
v___x_305_ = lean_box(0);
v_isShared_306_ = v_isSharedCheck_316_;
goto v_resetjp_304_;
}
v_resetjp_304_:
{
lean_object* v_data_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_311_; 
v_data_307_ = lean_ctor_get(v_chunk_298_, 0);
v___x_308_ = lean_byte_array_size(v_data_307_);
v___x_309_ = lean_nat_sub(v_n_303_, v___x_308_);
lean_dec(v_n_303_);
if (v_isShared_306_ == 0)
{
lean_ctor_set(v___x_305_, 0, v___x_309_);
v___x_311_ = v___x_305_;
goto v_reusejp_310_;
}
else
{
lean_object* v_reuseFailAlloc_315_; 
v_reuseFailAlloc_315_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_315_, 0, v___x_309_);
v___x_311_ = v_reuseFailAlloc_315_;
goto v_reusejp_310_;
}
v_reusejp_310_:
{
lean_object* v___x_313_; 
if (v_isShared_302_ == 0)
{
lean_ctor_set(v___x_301_, 0, v___x_311_);
v___x_313_ = v___x_301_;
goto v_reusejp_312_;
}
else
{
lean_object* v_reuseFailAlloc_314_; 
v_reuseFailAlloc_314_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_314_, 0, v___x_311_);
v___x_313_ = v_reuseFailAlloc_314_;
goto v_reusejp_312_;
}
v_reusejp_312_:
{
return v___x_313_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize___boxed(lean_object* v_knownSize_319_, lean_object* v_chunk_320_){
_start:
{
lean_object* v_res_321_; 
v_res_321_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize(v_knownSize_319_, v_chunk_320_);
lean_dec_ref(v_chunk_320_);
return v_res_321_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__0(lean_object* v_pendingProducer_322_, lean_object* v_pendingConsumer_323_, lean_object* v_interestWaiter_324_, lean_object* v_ended_325_, lean_object* v_knownSize_326_, lean_object* v_pendingIncomplete_327_, uint8_t v_closeAfterProducer_328_, lean_object* v_inst_329_, lean_object* v_closedWaiter_330_, lean_object* v___y_331_){
_start:
{
lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; 
v___x_332_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_332_, 0, v_pendingProducer_322_);
lean_ctor_set(v___x_332_, 1, v_pendingConsumer_323_);
lean_ctor_set(v___x_332_, 2, v_interestWaiter_324_);
lean_ctor_set(v___x_332_, 3, v_closedWaiter_330_);
lean_ctor_set(v___x_332_, 4, v_ended_325_);
lean_ctor_set(v___x_332_, 5, v_knownSize_326_);
lean_ctor_set(v___x_332_, 6, v_pendingIncomplete_327_);
lean_ctor_set_uint8(v___x_332_, sizeof(void*)*7, v_closeAfterProducer_328_);
lean_inc(v___y_331_);
v___x_333_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_set___boxed), 5, 4);
lean_closure_set(v___x_333_, 0, lean_box(0));
lean_closure_set(v___x_333_, 1, lean_box(0));
lean_closure_set(v___x_333_, 2, v___y_331_);
lean_closure_set(v___x_333_, 3, v___x_332_);
v___x_334_ = lean_apply_2(v_inst_329_, lean_box(0), v___x_333_);
return v___x_334_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__0___boxed(lean_object* v_pendingProducer_335_, lean_object* v_pendingConsumer_336_, lean_object* v_interestWaiter_337_, lean_object* v_ended_338_, lean_object* v_knownSize_339_, lean_object* v_pendingIncomplete_340_, lean_object* v_closeAfterProducer_341_, lean_object* v_inst_342_, lean_object* v_closedWaiter_343_, lean_object* v___y_344_){
_start:
{
uint8_t v_closeAfterProducer_boxed_345_; lean_object* v_res_346_; 
v_closeAfterProducer_boxed_345_ = lean_unbox(v_closeAfterProducer_341_);
v_res_346_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__0(v_pendingProducer_335_, v_pendingConsumer_336_, v_interestWaiter_337_, v_ended_338_, v_knownSize_339_, v_pendingIncomplete_340_, v_closeAfterProducer_boxed_345_, v_inst_342_, v_closedWaiter_343_, v___y_344_);
lean_dec(v___y_344_);
return v_res_346_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__1(lean_object* v___f_347_, lean_object* v___y_348_, lean_object* v_a_349_){
_start:
{
lean_object* v___x_350_; 
lean_inc(v___y_348_);
v___x_350_ = lean_apply_2(v___f_347_, v_a_349_, v___y_348_);
return v___x_350_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__1___boxed(lean_object* v___f_351_, lean_object* v___y_352_, lean_object* v_a_353_){
_start:
{
lean_object* v_res_354_; 
v_res_354_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__1(v___f_351_, v___y_352_, v_a_353_);
lean_dec(v___y_352_);
return v_res_354_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__4(lean_object* v_toApplicative_355_, lean_object* v_closedWaiter_356_, lean_object* v_toBind_357_, lean_object* v___f_358_, lean_object* v___f_359_, uint8_t v_a_360_){
_start:
{
if (v_a_360_ == 0)
{
lean_object* v_toPure_361_; lean_object* v___x_362_; lean_object* v___x_363_; 
lean_dec(v___f_359_);
v_toPure_361_ = lean_ctor_get(v_toApplicative_355_, 1);
lean_inc(v_toPure_361_);
lean_dec_ref(v_toApplicative_355_);
v___x_362_ = lean_apply_2(v_toPure_361_, lean_box(0), v_closedWaiter_356_);
v___x_363_ = lean_apply_4(v_toBind_357_, lean_box(0), lean_box(0), v___x_362_, v___f_358_);
return v___x_363_;
}
else
{
lean_object* v_toPure_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; 
lean_dec(v___f_358_);
lean_dec(v_closedWaiter_356_);
v_toPure_364_ = lean_ctor_get(v_toApplicative_355_, 1);
lean_inc(v_toPure_364_);
lean_dec_ref(v_toApplicative_355_);
v___x_365_ = lean_box(0);
v___x_366_ = lean_apply_2(v_toPure_364_, lean_box(0), v___x_365_);
v___x_367_ = lean_apply_4(v_toBind_357_, lean_box(0), lean_box(0), v___x_366_, v___f_359_);
return v___x_367_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__4___boxed(lean_object* v_toApplicative_368_, lean_object* v_closedWaiter_369_, lean_object* v_toBind_370_, lean_object* v___f_371_, lean_object* v___f_372_, lean_object* v_a_373_){
_start:
{
uint8_t v_a_boxed_374_; lean_object* v_res_375_; 
v_a_boxed_374_ = lean_unbox(v_a_373_);
v_res_375_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__4(v_toApplicative_368_, v_closedWaiter_369_, v_toBind_370_, v___f_371_, v___f_372_, v_a_boxed_374_);
return v_res_375_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__2(lean_object* v_pendingProducer_376_, lean_object* v_pendingConsumer_377_, lean_object* v_ended_378_, lean_object* v_knownSize_379_, lean_object* v_pendingIncomplete_380_, uint8_t v_closeAfterProducer_381_, lean_object* v_inst_382_, lean_object* v_closedWaiter_383_, lean_object* v_toApplicative_384_, lean_object* v_toBind_385_, lean_object* v_interestWaiter_386_, lean_object* v___y_387_){
_start:
{
lean_object* v___x_388_; lean_object* v___f_389_; 
v___x_388_ = lean_box(v_closeAfterProducer_381_);
lean_inc(v_inst_382_);
v___f_389_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__0___boxed), 10, 8);
lean_closure_set(v___f_389_, 0, v_pendingProducer_376_);
lean_closure_set(v___f_389_, 1, v_pendingConsumer_377_);
lean_closure_set(v___f_389_, 2, v_interestWaiter_386_);
lean_closure_set(v___f_389_, 3, v_ended_378_);
lean_closure_set(v___f_389_, 4, v_knownSize_379_);
lean_closure_set(v___f_389_, 5, v_pendingIncomplete_380_);
lean_closure_set(v___f_389_, 6, v___x_388_);
lean_closure_set(v___f_389_, 7, v_inst_382_);
if (lean_obj_tag(v_closedWaiter_383_) == 0)
{
lean_object* v_toPure_390_; lean_object* v___f_391_; lean_object* v___x_392_; lean_object* v___x_393_; 
lean_dec(v_inst_382_);
v_toPure_390_ = lean_ctor_get(v_toApplicative_384_, 1);
lean_inc(v_toPure_390_);
lean_dec_ref(v_toApplicative_384_);
lean_inc(v___y_387_);
v___f_391_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_391_, 0, v___f_389_);
lean_closure_set(v___f_391_, 1, v___y_387_);
v___x_392_ = lean_apply_2(v_toPure_390_, lean_box(0), v_closedWaiter_383_);
v___x_393_ = lean_apply_4(v_toBind_385_, lean_box(0), lean_box(0), v___x_392_, v___f_391_);
return v___x_393_;
}
else
{
lean_object* v_val_394_; lean_object* v_finished_395_; lean_object* v___f_396_; lean_object* v___f_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; 
v_val_394_ = lean_ctor_get(v_closedWaiter_383_, 0);
v_finished_395_ = lean_ctor_get(v_val_394_, 0);
lean_inc(v_finished_395_);
lean_inc(v___y_387_);
v___f_396_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_396_, 0, v___f_389_);
lean_closure_set(v___f_396_, 1, v___y_387_);
lean_inc_ref(v___f_396_);
lean_inc(v_toBind_385_);
v___f_397_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__4___boxed), 6, 5);
lean_closure_set(v___f_397_, 0, v_toApplicative_384_);
lean_closure_set(v___f_397_, 1, v_closedWaiter_383_);
lean_closure_set(v___f_397_, 2, v_toBind_385_);
lean_closure_set(v___f_397_, 3, v___f_396_);
lean_closure_set(v___f_397_, 4, v___f_396_);
v___x_398_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_398_, 0, lean_box(0));
lean_closure_set(v___x_398_, 1, lean_box(0));
lean_closure_set(v___x_398_, 2, v_finished_395_);
v___x_399_ = lean_apply_2(v_inst_382_, lean_box(0), v___x_398_);
v___x_400_ = lean_apply_4(v_toBind_385_, lean_box(0), lean_box(0), v___x_399_, v___f_397_);
return v___x_400_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__2___boxed(lean_object* v_pendingProducer_401_, lean_object* v_pendingConsumer_402_, lean_object* v_ended_403_, lean_object* v_knownSize_404_, lean_object* v_pendingIncomplete_405_, lean_object* v_closeAfterProducer_406_, lean_object* v_inst_407_, lean_object* v_closedWaiter_408_, lean_object* v_toApplicative_409_, lean_object* v_toBind_410_, lean_object* v_interestWaiter_411_, lean_object* v___y_412_){
_start:
{
uint8_t v_closeAfterProducer_boxed_413_; lean_object* v_res_414_; 
v_closeAfterProducer_boxed_413_ = lean_unbox(v_closeAfterProducer_406_);
v_res_414_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__2(v_pendingProducer_401_, v_pendingConsumer_402_, v_ended_403_, v_knownSize_404_, v_pendingIncomplete_405_, v_closeAfterProducer_boxed_413_, v_inst_407_, v_closedWaiter_408_, v_toApplicative_409_, v_toBind_410_, v_interestWaiter_411_, v___y_412_);
lean_dec(v___y_412_);
return v_res_414_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__3(lean_object* v___f_415_, lean_object* v___y_416_, lean_object* v_a_417_){
_start:
{
lean_object* v___x_418_; 
lean_inc(v___y_416_);
v___x_418_ = lean_apply_2(v___f_415_, v_a_417_, v___y_416_);
return v___x_418_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__3___boxed(lean_object* v___f_419_, lean_object* v___y_420_, lean_object* v_a_421_){
_start:
{
lean_object* v_res_422_; 
v_res_422_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__3(v___f_419_, v___y_420_, v_a_421_);
lean_dec(v___y_420_);
return v_res_422_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__7(lean_object* v_toApplicative_423_, lean_object* v_interestWaiter_424_, lean_object* v_toBind_425_, lean_object* v___f_426_, lean_object* v___f_427_, uint8_t v_a_428_){
_start:
{
if (v_a_428_ == 0)
{
lean_object* v_toPure_429_; lean_object* v___x_430_; lean_object* v___x_431_; 
lean_dec(v___f_427_);
v_toPure_429_ = lean_ctor_get(v_toApplicative_423_, 1);
lean_inc(v_toPure_429_);
lean_dec_ref(v_toApplicative_423_);
v___x_430_ = lean_apply_2(v_toPure_429_, lean_box(0), v_interestWaiter_424_);
v___x_431_ = lean_apply_4(v_toBind_425_, lean_box(0), lean_box(0), v___x_430_, v___f_426_);
return v___x_431_;
}
else
{
lean_object* v_toPure_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; 
lean_dec(v___f_426_);
lean_dec(v_interestWaiter_424_);
v_toPure_432_ = lean_ctor_get(v_toApplicative_423_, 1);
lean_inc(v_toPure_432_);
lean_dec_ref(v_toApplicative_423_);
v___x_433_ = lean_box(0);
v___x_434_ = lean_apply_2(v_toPure_432_, lean_box(0), v___x_433_);
v___x_435_ = lean_apply_4(v_toBind_425_, lean_box(0), lean_box(0), v___x_434_, v___f_427_);
return v___x_435_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__7___boxed(lean_object* v_toApplicative_436_, lean_object* v_interestWaiter_437_, lean_object* v_toBind_438_, lean_object* v___f_439_, lean_object* v___f_440_, lean_object* v_a_441_){
_start:
{
uint8_t v_a_boxed_442_; lean_object* v_res_443_; 
v_a_boxed_442_ = lean_unbox(v_a_441_);
v_res_443_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__7(v_toApplicative_436_, v_interestWaiter_437_, v_toBind_438_, v___f_439_, v___f_440_, v_a_boxed_442_);
return v_res_443_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__5(lean_object* v_pendingProducer_444_, lean_object* v_ended_445_, lean_object* v_knownSize_446_, lean_object* v_pendingIncomplete_447_, uint8_t v_closeAfterProducer_448_, lean_object* v_inst_449_, lean_object* v_closedWaiter_450_, lean_object* v_toApplicative_451_, lean_object* v_toBind_452_, lean_object* v_interestWaiter_453_, lean_object* v_pendingConsumer_454_, lean_object* v___y_455_){
_start:
{
lean_object* v___x_456_; lean_object* v___f_457_; 
v___x_456_ = lean_box(v_closeAfterProducer_448_);
lean_inc(v_toBind_452_);
lean_inc_ref(v_toApplicative_451_);
lean_inc(v_inst_449_);
v___f_457_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__2___boxed), 12, 10);
lean_closure_set(v___f_457_, 0, v_pendingProducer_444_);
lean_closure_set(v___f_457_, 1, v_pendingConsumer_454_);
lean_closure_set(v___f_457_, 2, v_ended_445_);
lean_closure_set(v___f_457_, 3, v_knownSize_446_);
lean_closure_set(v___f_457_, 4, v_pendingIncomplete_447_);
lean_closure_set(v___f_457_, 5, v___x_456_);
lean_closure_set(v___f_457_, 6, v_inst_449_);
lean_closure_set(v___f_457_, 7, v_closedWaiter_450_);
lean_closure_set(v___f_457_, 8, v_toApplicative_451_);
lean_closure_set(v___f_457_, 9, v_toBind_452_);
if (lean_obj_tag(v_interestWaiter_453_) == 0)
{
lean_object* v_toPure_458_; lean_object* v___f_459_; lean_object* v___x_460_; lean_object* v___x_461_; 
lean_dec(v_inst_449_);
v_toPure_458_ = lean_ctor_get(v_toApplicative_451_, 1);
lean_inc(v_toPure_458_);
lean_dec_ref(v_toApplicative_451_);
lean_inc(v___y_455_);
v___f_459_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__3___boxed), 3, 2);
lean_closure_set(v___f_459_, 0, v___f_457_);
lean_closure_set(v___f_459_, 1, v___y_455_);
v___x_460_ = lean_apply_2(v_toPure_458_, lean_box(0), v_interestWaiter_453_);
v___x_461_ = lean_apply_4(v_toBind_452_, lean_box(0), lean_box(0), v___x_460_, v___f_459_);
return v___x_461_;
}
else
{
lean_object* v_val_462_; lean_object* v_finished_463_; lean_object* v___f_464_; lean_object* v___f_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; 
v_val_462_ = lean_ctor_get(v_interestWaiter_453_, 0);
v_finished_463_ = lean_ctor_get(v_val_462_, 0);
lean_inc(v_finished_463_);
lean_inc(v___y_455_);
v___f_464_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__3___boxed), 3, 2);
lean_closure_set(v___f_464_, 0, v___f_457_);
lean_closure_set(v___f_464_, 1, v___y_455_);
lean_inc_ref(v___f_464_);
lean_inc(v_toBind_452_);
v___f_465_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__7___boxed), 6, 5);
lean_closure_set(v___f_465_, 0, v_toApplicative_451_);
lean_closure_set(v___f_465_, 1, v_interestWaiter_453_);
lean_closure_set(v___f_465_, 2, v_toBind_452_);
lean_closure_set(v___f_465_, 3, v___f_464_);
lean_closure_set(v___f_465_, 4, v___f_464_);
v___x_466_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_466_, 0, lean_box(0));
lean_closure_set(v___x_466_, 1, lean_box(0));
lean_closure_set(v___x_466_, 2, v_finished_463_);
v___x_467_ = lean_apply_2(v_inst_449_, lean_box(0), v___x_466_);
v___x_468_ = lean_apply_4(v_toBind_452_, lean_box(0), lean_box(0), v___x_467_, v___f_465_);
return v___x_468_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__5___boxed(lean_object* v_pendingProducer_469_, lean_object* v_ended_470_, lean_object* v_knownSize_471_, lean_object* v_pendingIncomplete_472_, lean_object* v_closeAfterProducer_473_, lean_object* v_inst_474_, lean_object* v_closedWaiter_475_, lean_object* v_toApplicative_476_, lean_object* v_toBind_477_, lean_object* v_interestWaiter_478_, lean_object* v_pendingConsumer_479_, lean_object* v___y_480_){
_start:
{
uint8_t v_closeAfterProducer_boxed_481_; lean_object* v_res_482_; 
v_closeAfterProducer_boxed_481_ = lean_unbox(v_closeAfterProducer_473_);
v_res_482_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__5(v_pendingProducer_469_, v_ended_470_, v_knownSize_471_, v_pendingIncomplete_472_, v_closeAfterProducer_boxed_481_, v_inst_474_, v_closedWaiter_475_, v_toApplicative_476_, v_toBind_477_, v_interestWaiter_478_, v_pendingConsumer_479_, v___y_480_);
lean_dec(v___y_480_);
return v_res_482_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__6(lean_object* v___f_483_, lean_object* v___y_484_, lean_object* v_a_485_){
_start:
{
lean_object* v___x_486_; 
lean_inc(v___y_484_);
v___x_486_ = lean_apply_2(v___f_483_, v_a_485_, v___y_484_);
return v___x_486_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__6___boxed(lean_object* v___f_487_, lean_object* v___y_488_, lean_object* v_a_489_){
_start:
{
lean_object* v_res_490_; 
v_res_490_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__6(v___f_487_, v___y_488_, v_a_489_);
lean_dec(v___y_488_);
return v_res_490_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__8(lean_object* v___f_491_, lean_object* v_a_492_, lean_object* v_a_493_){
_start:
{
lean_object* v___x_494_; 
lean_inc(v_a_492_);
v___x_494_ = lean_apply_2(v___f_491_, v_a_493_, v_a_492_);
return v___x_494_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__8___boxed(lean_object* v___f_495_, lean_object* v_a_496_, lean_object* v_a_497_){
_start:
{
lean_object* v_res_498_; 
v_res_498_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__8(v___f_495_, v_a_496_, v_a_497_);
lean_dec(v_a_496_);
return v_res_498_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__10(lean_object* v_toApplicative_499_, lean_object* v_pendingConsumer_500_, lean_object* v_toBind_501_, lean_object* v___f_502_, lean_object* v___f_503_, uint8_t v_a_504_){
_start:
{
if (v_a_504_ == 0)
{
lean_object* v_toPure_505_; lean_object* v___x_506_; lean_object* v___x_507_; 
lean_dec(v___f_503_);
v_toPure_505_ = lean_ctor_get(v_toApplicative_499_, 1);
lean_inc(v_toPure_505_);
lean_dec_ref(v_toApplicative_499_);
v___x_506_ = lean_apply_2(v_toPure_505_, lean_box(0), v_pendingConsumer_500_);
v___x_507_ = lean_apply_4(v_toBind_501_, lean_box(0), lean_box(0), v___x_506_, v___f_502_);
return v___x_507_;
}
else
{
lean_object* v_toPure_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; 
lean_dec(v___f_502_);
lean_dec(v_pendingConsumer_500_);
v_toPure_508_ = lean_ctor_get(v_toApplicative_499_, 1);
lean_inc(v_toPure_508_);
lean_dec_ref(v_toApplicative_499_);
v___x_509_ = lean_box(0);
v___x_510_ = lean_apply_2(v_toPure_508_, lean_box(0), v___x_509_);
v___x_511_ = lean_apply_4(v_toBind_501_, lean_box(0), lean_box(0), v___x_510_, v___f_503_);
return v___x_511_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__10___boxed(lean_object* v_toApplicative_512_, lean_object* v_pendingConsumer_513_, lean_object* v_toBind_514_, lean_object* v___f_515_, lean_object* v___f_516_, lean_object* v_a_517_){
_start:
{
uint8_t v_a_boxed_518_; lean_object* v_res_519_; 
v_a_boxed_518_ = lean_unbox(v_a_517_);
v_res_519_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__10(v_toApplicative_512_, v_pendingConsumer_513_, v_toBind_514_, v___f_515_, v___f_516_, v_a_boxed_518_);
return v_res_519_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__9(lean_object* v_inst_520_, lean_object* v_toApplicative_521_, lean_object* v_toBind_522_, lean_object* v_a_523_, lean_object* v_a_524_){
_start:
{
lean_object* v_pendingProducer_525_; lean_object* v_pendingConsumer_526_; lean_object* v_interestWaiter_527_; lean_object* v_closedWaiter_528_; lean_object* v_ended_529_; lean_object* v_knownSize_530_; lean_object* v_pendingIncomplete_531_; uint8_t v_closeAfterProducer_532_; lean_object* v___x_533_; lean_object* v___f_534_; lean_object* v___y_536_; 
v_pendingProducer_525_ = lean_ctor_get(v_a_524_, 0);
lean_inc(v_pendingProducer_525_);
v_pendingConsumer_526_ = lean_ctor_get(v_a_524_, 1);
lean_inc(v_pendingConsumer_526_);
v_interestWaiter_527_ = lean_ctor_get(v_a_524_, 2);
lean_inc(v_interestWaiter_527_);
v_closedWaiter_528_ = lean_ctor_get(v_a_524_, 3);
lean_inc(v_closedWaiter_528_);
v_ended_529_ = lean_ctor_get(v_a_524_, 4);
lean_inc(v_ended_529_);
v_knownSize_530_ = lean_ctor_get(v_a_524_, 5);
lean_inc(v_knownSize_530_);
v_pendingIncomplete_531_ = lean_ctor_get(v_a_524_, 6);
lean_inc(v_pendingIncomplete_531_);
v_closeAfterProducer_532_ = lean_ctor_get_uint8(v_a_524_, sizeof(void*)*7);
lean_dec_ref(v_a_524_);
v___x_533_ = lean_box(v_closeAfterProducer_532_);
lean_inc(v_toBind_522_);
lean_inc_ref(v_toApplicative_521_);
lean_inc(v_inst_520_);
v___f_534_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__5___boxed), 12, 10);
lean_closure_set(v___f_534_, 0, v_pendingProducer_525_);
lean_closure_set(v___f_534_, 1, v_ended_529_);
lean_closure_set(v___f_534_, 2, v_knownSize_530_);
lean_closure_set(v___f_534_, 3, v_pendingIncomplete_531_);
lean_closure_set(v___f_534_, 4, v___x_533_);
lean_closure_set(v___f_534_, 5, v_inst_520_);
lean_closure_set(v___f_534_, 6, v_closedWaiter_528_);
lean_closure_set(v___f_534_, 7, v_toApplicative_521_);
lean_closure_set(v___f_534_, 8, v_toBind_522_);
lean_closure_set(v___f_534_, 9, v_interestWaiter_527_);
if (lean_obj_tag(v_pendingConsumer_526_) == 0)
{
lean_dec(v_inst_520_);
v___y_536_ = v_a_523_;
goto v___jp_535_;
}
else
{
lean_object* v_val_541_; 
v_val_541_ = lean_ctor_get(v_pendingConsumer_526_, 0);
if (lean_obj_tag(v_val_541_) == 0)
{
lean_dec(v_inst_520_);
v___y_536_ = v_a_523_;
goto v___jp_535_;
}
else
{
lean_object* v_finished_542_; lean_object* v_finished_543_; lean_object* v___f_544_; lean_object* v___f_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; 
v_finished_542_ = lean_ctor_get(v_val_541_, 0);
v_finished_543_ = lean_ctor_get(v_finished_542_, 0);
lean_inc(v_finished_543_);
lean_inc(v_a_523_);
v___f_544_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__8___boxed), 3, 2);
lean_closure_set(v___f_544_, 0, v___f_534_);
lean_closure_set(v___f_544_, 1, v_a_523_);
lean_inc_ref(v___f_544_);
lean_inc(v_toBind_522_);
v___f_545_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__10___boxed), 6, 5);
lean_closure_set(v___f_545_, 0, v_toApplicative_521_);
lean_closure_set(v___f_545_, 1, v_pendingConsumer_526_);
lean_closure_set(v___f_545_, 2, v_toBind_522_);
lean_closure_set(v___f_545_, 3, v___f_544_);
lean_closure_set(v___f_545_, 4, v___f_544_);
v___x_546_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_546_, 0, lean_box(0));
lean_closure_set(v___x_546_, 1, lean_box(0));
lean_closure_set(v___x_546_, 2, v_finished_543_);
v___x_547_ = lean_apply_2(v_inst_520_, lean_box(0), v___x_546_);
v___x_548_ = lean_apply_4(v_toBind_522_, lean_box(0), lean_box(0), v___x_547_, v___f_545_);
return v___x_548_;
}
}
v___jp_535_:
{
lean_object* v_toPure_537_; lean_object* v___f_538_; lean_object* v___x_539_; lean_object* v___x_540_; 
v_toPure_537_ = lean_ctor_get(v_toApplicative_521_, 1);
lean_inc(v_toPure_537_);
lean_dec_ref(v_toApplicative_521_);
lean_inc(v___y_536_);
v___f_538_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__6___boxed), 3, 2);
lean_closure_set(v___f_538_, 0, v___f_534_);
lean_closure_set(v___f_538_, 1, v___y_536_);
v___x_539_ = lean_apply_2(v_toPure_537_, lean_box(0), v_pendingConsumer_526_);
v___x_540_ = lean_apply_4(v_toBind_522_, lean_box(0), lean_box(0), v___x_539_, v___f_538_);
return v___x_540_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__9___boxed(lean_object* v_inst_549_, lean_object* v_toApplicative_550_, lean_object* v_toBind_551_, lean_object* v_a_552_, lean_object* v_a_553_){
_start:
{
lean_object* v_res_554_; 
v_res_554_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__9(v_inst_549_, v_toApplicative_550_, v_toBind_551_, v_a_552_, v_a_553_);
lean_dec(v_a_552_);
return v_res_554_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg(lean_object* v_inst_555_, lean_object* v_inst_556_, lean_object* v_a_557_){
_start:
{
lean_object* v_toApplicative_558_; lean_object* v_toBind_559_; lean_object* v___f_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; 
v_toApplicative_558_ = lean_ctor_get(v_inst_555_, 0);
lean_inc_ref(v_toApplicative_558_);
v_toBind_559_ = lean_ctor_get(v_inst_555_, 1);
lean_inc_n(v_toBind_559_, 2);
lean_dec_ref(v_inst_555_);
lean_inc_n(v_a_557_, 2);
lean_inc(v_inst_556_);
v___f_560_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___lam__9___boxed), 5, 4);
lean_closure_set(v___f_560_, 0, v_inst_556_);
lean_closure_set(v___f_560_, 1, v_toApplicative_558_);
lean_closure_set(v___f_560_, 2, v_toBind_559_);
lean_closure_set(v___f_560_, 3, v_a_557_);
v___x_561_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_561_, 0, lean_box(0));
lean_closure_set(v___x_561_, 1, lean_box(0));
lean_closure_set(v___x_561_, 2, v_a_557_);
v___x_562_ = lean_apply_2(v_inst_556_, lean_box(0), v___x_561_);
v___x_563_ = lean_apply_4(v_toBind_559_, lean_box(0), lean_box(0), v___x_562_, v___f_560_);
return v___x_563_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg___boxed(lean_object* v_inst_564_, lean_object* v_inst_565_, lean_object* v_a_566_){
_start:
{
lean_object* v_res_567_; 
v_res_567_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg(v_inst_564_, v_inst_565_, v_a_566_);
lean_dec(v_a_566_);
return v_res_567_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters(lean_object* v_m_568_, lean_object* v_inst_569_, lean_object* v_inst_570_, lean_object* v_a_571_){
_start:
{
lean_object* v___x_572_; 
v___x_572_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___redArg(v_inst_569_, v_inst_570_, v_a_571_);
return v___x_572_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___boxed(lean_object* v_m_573_, lean_object* v_inst_574_, lean_object* v_inst_575_, lean_object* v_a_576_){
_start:
{
lean_object* v_res_577_; 
v_res_577_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters(v_m_573_, v_inst_574_, v_inst_575_, v_a_576_);
lean_dec(v_a_576_);
return v_res_577_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___redArg___lam__0(lean_object* v_pendingProducer_578_, lean_object* v_pendingConsumer_579_, lean_object* v_closedWaiter_580_, lean_object* v_ended_581_, lean_object* v_knownSize_582_, lean_object* v_pendingIncomplete_583_, uint8_t v_closeAfterProducer_584_, lean_object* v_a_585_, lean_object* v_inst_586_, lean_object* v_a_587_){
_start:
{
lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; 
v___x_588_ = lean_box(0);
v___x_589_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_589_, 0, v_pendingProducer_578_);
lean_ctor_set(v___x_589_, 1, v_pendingConsumer_579_);
lean_ctor_set(v___x_589_, 2, v___x_588_);
lean_ctor_set(v___x_589_, 3, v_closedWaiter_580_);
lean_ctor_set(v___x_589_, 4, v_ended_581_);
lean_ctor_set(v___x_589_, 5, v_knownSize_582_);
lean_ctor_set(v___x_589_, 6, v_pendingIncomplete_583_);
lean_ctor_set_uint8(v___x_589_, sizeof(void*)*7, v_closeAfterProducer_584_);
lean_inc(v_a_585_);
v___x_590_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_set___boxed), 5, 4);
lean_closure_set(v___x_590_, 0, lean_box(0));
lean_closure_set(v___x_590_, 1, lean_box(0));
lean_closure_set(v___x_590_, 2, v_a_585_);
lean_closure_set(v___x_590_, 3, v___x_589_);
v___x_591_ = lean_apply_2(v_inst_586_, lean_box(0), v___x_590_);
return v___x_591_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___redArg___lam__0___boxed(lean_object* v_pendingProducer_592_, lean_object* v_pendingConsumer_593_, lean_object* v_closedWaiter_594_, lean_object* v_ended_595_, lean_object* v_knownSize_596_, lean_object* v_pendingIncomplete_597_, lean_object* v_closeAfterProducer_598_, lean_object* v_a_599_, lean_object* v_inst_600_, lean_object* v_a_601_){
_start:
{
uint8_t v_closeAfterProducer_boxed_602_; lean_object* v_res_603_; 
v_closeAfterProducer_boxed_602_ = lean_unbox(v_closeAfterProducer_598_);
v_res_603_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___redArg___lam__0(v_pendingProducer_592_, v_pendingConsumer_593_, v_closedWaiter_594_, v_ended_595_, v_knownSize_596_, v_pendingIncomplete_597_, v_closeAfterProducer_boxed_602_, v_a_599_, v_inst_600_, v_a_601_);
lean_dec(v_a_599_);
return v_res_603_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___redArg___lam__1(lean_object* v_toApplicative_604_, lean_object* v_a_605_, lean_object* v_inst_606_, lean_object* v_inst_607_, lean_object* v_toBind_608_, lean_object* v_a_609_){
_start:
{
lean_object* v_interestWaiter_610_; 
v_interestWaiter_610_ = lean_ctor_get(v_a_609_, 2);
lean_inc(v_interestWaiter_610_);
if (lean_obj_tag(v_interestWaiter_610_) == 0)
{
lean_object* v_toPure_611_; lean_object* v___x_612_; lean_object* v___x_613_; 
lean_dec_ref(v_a_609_);
lean_dec(v_toBind_608_);
lean_dec(v_inst_607_);
lean_dec(v_inst_606_);
v_toPure_611_ = lean_ctor_get(v_toApplicative_604_, 1);
lean_inc(v_toPure_611_);
lean_dec_ref(v_toApplicative_604_);
v___x_612_ = lean_box(0);
v___x_613_ = lean_apply_2(v_toPure_611_, lean_box(0), v___x_612_);
return v___x_613_;
}
else
{
lean_object* v_toFunctor_614_; lean_object* v_pendingProducer_615_; lean_object* v_pendingConsumer_616_; lean_object* v_closedWaiter_617_; lean_object* v_ended_618_; lean_object* v_knownSize_619_; lean_object* v_pendingIncomplete_620_; uint8_t v_closeAfterProducer_621_; lean_object* v_val_622_; lean_object* v_mapConst_623_; lean_object* v___x_624_; lean_object* v___f_625_; uint8_t v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; 
v_toFunctor_614_ = lean_ctor_get(v_toApplicative_604_, 0);
lean_inc_ref(v_toFunctor_614_);
lean_dec_ref(v_toApplicative_604_);
v_pendingProducer_615_ = lean_ctor_get(v_a_609_, 0);
lean_inc(v_pendingProducer_615_);
v_pendingConsumer_616_ = lean_ctor_get(v_a_609_, 1);
lean_inc(v_pendingConsumer_616_);
v_closedWaiter_617_ = lean_ctor_get(v_a_609_, 3);
lean_inc(v_closedWaiter_617_);
v_ended_618_ = lean_ctor_get(v_a_609_, 4);
lean_inc(v_ended_618_);
v_knownSize_619_ = lean_ctor_get(v_a_609_, 5);
lean_inc(v_knownSize_619_);
v_pendingIncomplete_620_ = lean_ctor_get(v_a_609_, 6);
lean_inc(v_pendingIncomplete_620_);
v_closeAfterProducer_621_ = lean_ctor_get_uint8(v_a_609_, sizeof(void*)*7);
lean_dec_ref(v_a_609_);
v_val_622_ = lean_ctor_get(v_interestWaiter_610_, 0);
lean_inc(v_val_622_);
lean_dec_ref_known(v_interestWaiter_610_, 1);
v_mapConst_623_ = lean_ctor_get(v_toFunctor_614_, 1);
lean_inc(v_mapConst_623_);
lean_dec_ref(v_toFunctor_614_);
v___x_624_ = lean_box(v_closeAfterProducer_621_);
lean_inc(v_a_605_);
v___f_625_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___redArg___lam__0___boxed), 10, 9);
lean_closure_set(v___f_625_, 0, v_pendingProducer_615_);
lean_closure_set(v___f_625_, 1, v_pendingConsumer_616_);
lean_closure_set(v___f_625_, 2, v_closedWaiter_617_);
lean_closure_set(v___f_625_, 3, v_ended_618_);
lean_closure_set(v___f_625_, 4, v_knownSize_619_);
lean_closure_set(v___f_625_, 5, v_pendingIncomplete_620_);
lean_closure_set(v___f_625_, 6, v___x_624_);
lean_closure_set(v___f_625_, 7, v_a_605_);
lean_closure_set(v___f_625_, 8, v_inst_606_);
v___x_626_ = 1;
v___x_627_ = lean_box(v___x_626_);
v___x_628_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_resolveInterestWaiter___boxed), 3, 2);
lean_closure_set(v___x_628_, 0, v_val_622_);
lean_closure_set(v___x_628_, 1, v___x_627_);
v___x_629_ = lean_apply_2(v_inst_607_, lean_box(0), v___x_628_);
v___x_630_ = lean_box(0);
v___x_631_ = lean_apply_4(v_mapConst_623_, lean_box(0), lean_box(0), v___x_630_, v___x_629_);
v___x_632_ = lean_apply_4(v_toBind_608_, lean_box(0), lean_box(0), v___x_631_, v___f_625_);
return v___x_632_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___redArg___lam__1___boxed(lean_object* v_toApplicative_633_, lean_object* v_a_634_, lean_object* v_inst_635_, lean_object* v_inst_636_, lean_object* v_toBind_637_, lean_object* v_a_638_){
_start:
{
lean_object* v_res_639_; 
v_res_639_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___redArg___lam__1(v_toApplicative_633_, v_a_634_, v_inst_635_, v_inst_636_, v_toBind_637_, v_a_638_);
lean_dec(v_a_634_);
return v_res_639_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___redArg(lean_object* v_inst_640_, lean_object* v_inst_641_, lean_object* v_inst_642_, lean_object* v_a_643_){
_start:
{
lean_object* v_toApplicative_644_; lean_object* v_toBind_645_; lean_object* v___f_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; 
v_toApplicative_644_ = lean_ctor_get(v_inst_640_, 0);
lean_inc_ref(v_toApplicative_644_);
v_toBind_645_ = lean_ctor_get(v_inst_640_, 1);
lean_inc_n(v_toBind_645_, 2);
lean_dec_ref(v_inst_640_);
lean_inc(v_inst_641_);
lean_inc_n(v_a_643_, 2);
v___f_646_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___redArg___lam__1___boxed), 6, 5);
lean_closure_set(v___f_646_, 0, v_toApplicative_644_);
lean_closure_set(v___f_646_, 1, v_a_643_);
lean_closure_set(v___f_646_, 2, v_inst_641_);
lean_closure_set(v___f_646_, 3, v_inst_642_);
lean_closure_set(v___f_646_, 4, v_toBind_645_);
v___x_647_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_647_, 0, lean_box(0));
lean_closure_set(v___x_647_, 1, lean_box(0));
lean_closure_set(v___x_647_, 2, v_a_643_);
v___x_648_ = lean_apply_2(v_inst_641_, lean_box(0), v___x_647_);
v___x_649_ = lean_apply_4(v_toBind_645_, lean_box(0), lean_box(0), v___x_648_, v___f_646_);
return v___x_649_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___redArg___boxed(lean_object* v_inst_650_, lean_object* v_inst_651_, lean_object* v_inst_652_, lean_object* v_a_653_){
_start:
{
lean_object* v_res_654_; 
v_res_654_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___redArg(v_inst_650_, v_inst_651_, v_inst_652_, v_a_653_);
lean_dec(v_a_653_);
return v_res_654_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest(lean_object* v_m_655_, lean_object* v_inst_656_, lean_object* v_inst_657_, lean_object* v_inst_658_, lean_object* v_a_659_){
_start:
{
lean_object* v___x_660_; 
v___x_660_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___redArg(v_inst_656_, v_inst_657_, v_inst_658_, v_a_659_);
return v___x_660_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___boxed(lean_object* v_m_661_, lean_object* v_inst_662_, lean_object* v_inst_663_, lean_object* v_inst_664_, lean_object* v_a_665_){
_start:
{
lean_object* v_res_666_; 
v_res_666_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest(v_m_661_, v_inst_662_, v_inst_663_, v_inst_664_, v_a_665_);
lean_dec(v_a_665_);
return v_res_666_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___redArg___lam__0(lean_object* v_toApplicative_667_, lean_object* v_a_668_){
_start:
{
uint8_t v___y_670_; lean_object* v_pendingProducer_674_; 
v_pendingProducer_674_ = lean_ctor_get(v_a_668_, 0);
if (lean_obj_tag(v_pendingProducer_674_) == 0)
{
lean_object* v_ended_675_; 
v_ended_675_ = lean_ctor_get(v_a_668_, 4);
if (lean_obj_tag(v_ended_675_) == 0)
{
uint8_t v___x_676_; 
v___x_676_ = 0;
v___y_670_ = v___x_676_;
goto v___jp_669_;
}
else
{
uint8_t v___x_677_; 
v___x_677_ = 1;
v___y_670_ = v___x_677_;
goto v___jp_669_;
}
}
else
{
uint8_t v___x_678_; 
v___x_678_ = 1;
v___y_670_ = v___x_678_;
goto v___jp_669_;
}
v___jp_669_:
{
lean_object* v_toPure_671_; lean_object* v___x_672_; lean_object* v___x_673_; 
v_toPure_671_ = lean_ctor_get(v_toApplicative_667_, 1);
lean_inc(v_toPure_671_);
lean_dec_ref(v_toApplicative_667_);
v___x_672_ = lean_box(v___y_670_);
v___x_673_ = lean_apply_2(v_toPure_671_, lean_box(0), v___x_672_);
return v___x_673_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___redArg___lam__0___boxed(lean_object* v_toApplicative_679_, lean_object* v_a_680_){
_start:
{
lean_object* v_res_681_; 
v_res_681_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___redArg___lam__0(v_toApplicative_679_, v_a_680_);
lean_dec_ref(v_a_680_);
return v_res_681_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___redArg(lean_object* v_inst_682_, lean_object* v_inst_683_, lean_object* v_a_684_){
_start:
{
lean_object* v_toApplicative_685_; lean_object* v_toBind_686_; lean_object* v___f_687_; lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; 
v_toApplicative_685_ = lean_ctor_get(v_inst_682_, 0);
lean_inc_ref(v_toApplicative_685_);
v_toBind_686_ = lean_ctor_get(v_inst_682_, 1);
lean_inc(v_toBind_686_);
lean_dec_ref(v_inst_682_);
v___f_687_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_687_, 0, v_toApplicative_685_);
lean_inc(v_a_684_);
v___x_688_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_688_, 0, lean_box(0));
lean_closure_set(v___x_688_, 1, lean_box(0));
lean_closure_set(v___x_688_, 2, v_a_684_);
v___x_689_ = lean_apply_2(v_inst_683_, lean_box(0), v___x_688_);
v___x_690_ = lean_apply_4(v_toBind_686_, lean_box(0), lean_box(0), v___x_689_, v___f_687_);
return v___x_690_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___redArg___boxed(lean_object* v_inst_691_, lean_object* v_inst_692_, lean_object* v_a_693_){
_start:
{
lean_object* v_res_694_; 
v_res_694_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___redArg(v_inst_691_, v_inst_692_, v_a_693_);
lean_dec(v_a_693_);
return v_res_694_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27(lean_object* v_m_695_, lean_object* v_inst_696_, lean_object* v_inst_697_, lean_object* v_a_698_){
_start:
{
lean_object* v___x_699_; 
v___x_699_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___redArg(v_inst_696_, v_inst_697_, v_a_698_);
return v___x_699_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___boxed(lean_object* v_m_700_, lean_object* v_inst_701_, lean_object* v_inst_702_, lean_object* v_a_703_){
_start:
{
lean_object* v_res_704_; 
v_res_704_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27(v_m_700_, v_inst_701_, v_inst_702_, v_a_703_);
lean_dec(v_a_703_);
return v_res_704_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___redArg___lam__0(lean_object* v_toApplicative_705_, lean_object* v_a_706_){
_start:
{
uint8_t v___y_708_; lean_object* v_pendingConsumer_712_; 
v_pendingConsumer_712_ = lean_ctor_get(v_a_706_, 1);
if (lean_obj_tag(v_pendingConsumer_712_) == 0)
{
uint8_t v___x_713_; 
v___x_713_ = 0;
v___y_708_ = v___x_713_;
goto v___jp_707_;
}
else
{
uint8_t v___x_714_; 
v___x_714_ = 1;
v___y_708_ = v___x_714_;
goto v___jp_707_;
}
v___jp_707_:
{
lean_object* v_toPure_709_; lean_object* v___x_710_; lean_object* v___x_711_; 
v_toPure_709_ = lean_ctor_get(v_toApplicative_705_, 1);
lean_inc(v_toPure_709_);
lean_dec_ref(v_toApplicative_705_);
v___x_710_ = lean_box(v___y_708_);
v___x_711_ = lean_apply_2(v_toPure_709_, lean_box(0), v___x_710_);
return v___x_711_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___redArg___lam__0___boxed(lean_object* v_toApplicative_715_, lean_object* v_a_716_){
_start:
{
lean_object* v_res_717_; 
v_res_717_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___redArg___lam__0(v_toApplicative_715_, v_a_716_);
lean_dec_ref(v_a_716_);
return v_res_717_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___redArg(lean_object* v_inst_718_, lean_object* v_inst_719_, lean_object* v_a_720_){
_start:
{
lean_object* v_toApplicative_721_; lean_object* v_toBind_722_; lean_object* v___f_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; 
v_toApplicative_721_ = lean_ctor_get(v_inst_718_, 0);
lean_inc_ref(v_toApplicative_721_);
v_toBind_722_ = lean_ctor_get(v_inst_718_, 1);
lean_inc(v_toBind_722_);
lean_dec_ref(v_inst_718_);
v___f_723_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_723_, 0, v_toApplicative_721_);
lean_inc(v_a_720_);
v___x_724_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_724_, 0, lean_box(0));
lean_closure_set(v___x_724_, 1, lean_box(0));
lean_closure_set(v___x_724_, 2, v_a_720_);
v___x_725_ = lean_apply_2(v_inst_719_, lean_box(0), v___x_724_);
v___x_726_ = lean_apply_4(v_toBind_722_, lean_box(0), lean_box(0), v___x_725_, v___f_723_);
return v___x_726_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___redArg___boxed(lean_object* v_inst_727_, lean_object* v_inst_728_, lean_object* v_a_729_){
_start:
{
lean_object* v_res_730_; 
v_res_730_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___redArg(v_inst_727_, v_inst_728_, v_a_729_);
lean_dec(v_a_729_);
return v_res_730_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27(lean_object* v_m_731_, lean_object* v_inst_732_, lean_object* v_inst_733_, lean_object* v_a_734_){
_start:
{
lean_object* v___x_735_; 
v___x_735_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___redArg(v_inst_732_, v_inst_733_, v_a_734_);
return v___x_735_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___boxed(lean_object* v_m_736_, lean_object* v_inst_737_, lean_object* v_inst_738_, lean_object* v_a_739_){
_start:
{
lean_object* v_res_740_; 
v_res_740_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27(v_m_736_, v_inst_737_, v_inst_738_, v_a_739_);
lean_dec(v_a_739_);
return v_res_740_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__0(lean_object* v_val_741_){
_start:
{
lean_object* v___x_742_; 
v___x_742_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_742_, 0, v_val_741_);
return v___x_742_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__1(lean_object* v_ending_743_, lean_object* v_knownSize_744_, uint8_t v___x_745_, lean_object* v___y_746_, lean_object* v_inst_747_, lean_object* v_a_748_){
_start:
{
lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; 
v___x_749_ = lean_box(0);
v___x_750_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_750_, 0, v_ending_743_);
v___x_751_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_751_, 0, v_a_748_);
lean_ctor_set(v___x_751_, 1, v___x_749_);
lean_ctor_set(v___x_751_, 2, v___x_749_);
lean_ctor_set(v___x_751_, 3, v___x_749_);
lean_ctor_set(v___x_751_, 4, v___x_750_);
lean_ctor_set(v___x_751_, 5, v_knownSize_744_);
lean_ctor_set(v___x_751_, 6, v___x_749_);
lean_ctor_set_uint8(v___x_751_, sizeof(void*)*7, v___x_745_);
lean_inc(v___y_746_);
v___x_752_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_set___boxed), 5, 4);
lean_closure_set(v___x_752_, 0, lean_box(0));
lean_closure_set(v___x_752_, 1, lean_box(0));
lean_closure_set(v___x_752_, 2, v___y_746_);
lean_closure_set(v___x_752_, 3, v___x_751_);
v___x_753_ = lean_apply_2(v_inst_747_, lean_box(0), v___x_752_);
return v___x_753_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__1___boxed(lean_object* v_ending_754_, lean_object* v_knownSize_755_, lean_object* v___x_756_, lean_object* v___y_757_, lean_object* v_inst_758_, lean_object* v_a_759_){
_start:
{
uint8_t v___x_1685__boxed_760_; lean_object* v_res_761_; 
v___x_1685__boxed_760_ = lean_unbox(v___x_756_);
v_res_761_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__1(v_ending_754_, v_knownSize_755_, v___x_1685__boxed_760_, v___y_757_, v_inst_758_, v_a_759_);
lean_dec(v___y_757_);
return v_res_761_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__2(lean_object* v_val_762_, lean_object* v_toPure_763_, lean_object* v_a_764_){
_start:
{
lean_object* v___x_765_; lean_object* v___x_766_; 
v___x_765_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_765_, 0, v_val_762_);
lean_ctor_set(v___x_765_, 1, v_a_764_);
v___x_766_ = lean_apply_2(v_toPure_763_, lean_box(0), v___x_765_);
return v___x_766_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__3(lean_object* v_ending_768_, lean_object* v_knownSize_769_, uint8_t v___x_770_, lean_object* v_inst_771_, lean_object* v_leftover_772_, lean_object* v_toApplicative_773_, lean_object* v_toBind_774_, lean_object* v_inst_775_, lean_object* v___f_776_, lean_object* v_____r_777_, lean_object* v___y_778_){
_start:
{
lean_object* v___x_779_; lean_object* v___f_780_; 
v___x_779_ = lean_box(v___x_770_);
lean_inc(v___y_778_);
v___f_780_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__1___boxed), 6, 5);
lean_closure_set(v___f_780_, 0, v_ending_768_);
lean_closure_set(v___f_780_, 1, v_knownSize_769_);
lean_closure_set(v___f_780_, 2, v___x_779_);
lean_closure_set(v___f_780_, 3, v___y_778_);
lean_closure_set(v___f_780_, 4, v_inst_771_);
if (lean_obj_tag(v_leftover_772_) == 0)
{
lean_object* v_toPure_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; 
lean_dec_ref(v___f_776_);
lean_dec(v_inst_775_);
v_toPure_781_ = lean_ctor_get(v_toApplicative_773_, 1);
lean_inc(v_toPure_781_);
lean_dec_ref(v_toApplicative_773_);
v___x_782_ = lean_box(0);
v___x_783_ = lean_apply_2(v_toPure_781_, lean_box(0), v___x_782_);
v___x_784_ = lean_apply_4(v_toBind_774_, lean_box(0), lean_box(0), v___x_783_, v___f_780_);
return v___x_784_;
}
else
{
lean_object* v_toFunctor_785_; lean_object* v_val_786_; lean_object* v_toPure_787_; lean_object* v_map_788_; lean_object* v___f_789_; lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; 
v_toFunctor_785_ = lean_ctor_get(v_toApplicative_773_, 0);
lean_inc_ref(v_toFunctor_785_);
v_val_786_ = lean_ctor_get(v_leftover_772_, 0);
lean_inc(v_val_786_);
lean_dec_ref_known(v_leftover_772_, 1);
v_toPure_787_ = lean_ctor_get(v_toApplicative_773_, 1);
lean_inc(v_toPure_787_);
lean_dec_ref(v_toApplicative_773_);
v_map_788_ = lean_ctor_get(v_toFunctor_785_, 0);
lean_inc(v_map_788_);
lean_dec_ref(v_toFunctor_785_);
v___f_789_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__2), 3, 2);
lean_closure_set(v___f_789_, 0, v_val_786_);
lean_closure_set(v___f_789_, 1, v_toPure_787_);
v___x_790_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__3___closed__0));
v___x_791_ = lean_apply_2(v_inst_775_, lean_box(0), v___x_790_);
lean_inc(v_toBind_774_);
v___x_792_ = lean_apply_4(v_toBind_774_, lean_box(0), lean_box(0), v___x_791_, v___f_789_);
v___x_793_ = lean_apply_4(v_map_788_, lean_box(0), lean_box(0), v___f_776_, v___x_792_);
v___x_794_ = lean_apply_4(v_toBind_774_, lean_box(0), lean_box(0), v___x_793_, v___f_780_);
return v___x_794_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__3___boxed(lean_object* v_ending_795_, lean_object* v_knownSize_796_, lean_object* v___x_797_, lean_object* v_inst_798_, lean_object* v_leftover_799_, lean_object* v_toApplicative_800_, lean_object* v_toBind_801_, lean_object* v_inst_802_, lean_object* v___f_803_, lean_object* v_____r_804_, lean_object* v___y_805_){
_start:
{
uint8_t v___x_1712__boxed_806_; lean_object* v_res_807_; 
v___x_1712__boxed_806_ = lean_unbox(v___x_797_);
v_res_807_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__3(v_ending_795_, v_knownSize_796_, v___x_1712__boxed_806_, v_inst_798_, v_leftover_799_, v_toApplicative_800_, v_toBind_801_, v_inst_802_, v___f_803_, v_____r_804_, v___y_805_);
lean_dec(v___y_805_);
return v_res_807_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__4(lean_object* v___f_808_, lean_object* v___y_809_, lean_object* v_a_810_){
_start:
{
lean_object* v___x_811_; 
lean_inc(v___y_809_);
v___x_811_ = lean_apply_2(v___f_808_, v_a_810_, v___y_809_);
return v___x_811_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__4___boxed(lean_object* v___f_812_, lean_object* v___y_813_, lean_object* v_a_814_){
_start:
{
lean_object* v_res_815_; 
v_res_815_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__4(v___f_812_, v___y_813_, v_a_814_);
lean_dec(v___y_813_);
return v_res_815_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__5(lean_object* v_pendingProducer_816_, lean_object* v___f_817_, lean_object* v_toApplicative_818_, uint8_t v___x_819_, lean_object* v_inst_820_, lean_object* v_toBind_821_, lean_object* v_____r_822_, lean_object* v___y_823_){
_start:
{
if (lean_obj_tag(v_pendingProducer_816_) == 0)
{
lean_object* v___x_824_; lean_object* v___x_825_; 
lean_dec(v_toBind_821_);
lean_dec(v_inst_820_);
lean_dec_ref(v_toApplicative_818_);
v___x_824_ = lean_box(0);
lean_inc(v___y_823_);
v___x_825_ = lean_apply_2(v___f_817_, v___x_824_, v___y_823_);
return v___x_825_;
}
else
{
lean_object* v_val_826_; lean_object* v_toFunctor_827_; lean_object* v_done_828_; lean_object* v_mapConst_829_; lean_object* v___f_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; 
v_val_826_ = lean_ctor_get(v_pendingProducer_816_, 0);
lean_inc(v_val_826_);
lean_dec_ref_known(v_pendingProducer_816_, 1);
v_toFunctor_827_ = lean_ctor_get(v_toApplicative_818_, 0);
lean_inc_ref(v_toFunctor_827_);
lean_dec_ref(v_toApplicative_818_);
v_done_828_ = lean_ctor_get(v_val_826_, 1);
lean_inc(v_done_828_);
lean_dec(v_val_826_);
v_mapConst_829_ = lean_ctor_get(v_toFunctor_827_, 1);
lean_inc(v_mapConst_829_);
lean_dec_ref(v_toFunctor_827_);
lean_inc(v___y_823_);
v___f_830_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__4___boxed), 3, 2);
lean_closure_set(v___f_830_, 0, v___f_817_);
lean_closure_set(v___f_830_, 1, v___y_823_);
v___x_831_ = lean_box(v___x_819_);
v___x_832_ = lean_alloc_closure((void*)(l_IO_Promise_resolve___boxed), 4, 3);
lean_closure_set(v___x_832_, 0, lean_box(0));
lean_closure_set(v___x_832_, 1, v___x_831_);
lean_closure_set(v___x_832_, 2, v_done_828_);
v___x_833_ = lean_apply_2(v_inst_820_, lean_box(0), v___x_832_);
v___x_834_ = lean_box(0);
v___x_835_ = lean_apply_4(v_mapConst_829_, lean_box(0), lean_box(0), v___x_834_, v___x_833_);
v___x_836_ = lean_apply_4(v_toBind_821_, lean_box(0), lean_box(0), v___x_835_, v___f_830_);
return v___x_836_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__5___boxed(lean_object* v_pendingProducer_837_, lean_object* v___f_838_, lean_object* v_toApplicative_839_, lean_object* v___x_840_, lean_object* v_inst_841_, lean_object* v_toBind_842_, lean_object* v_____r_843_, lean_object* v___y_844_){
_start:
{
uint8_t v___x_1764__boxed_845_; lean_object* v_res_846_; 
v___x_1764__boxed_845_ = lean_unbox(v___x_840_);
v_res_846_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__5(v_pendingProducer_837_, v___f_838_, v_toApplicative_839_, v___x_1764__boxed_845_, v_inst_841_, v_toBind_842_, v_____r_843_, v___y_844_);
lean_dec(v___y_844_);
return v_res_846_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__7(lean_object* v___x_847_, lean_object* v_inst_848_, lean_object* v_promise_849_, lean_object* v___y_850_){
_start:
{
lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; 
v___x_851_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_851_, 0, v___x_847_);
v___x_852_ = lean_alloc_closure((void*)(l_IO_Promise_resolve___boxed), 4, 3);
lean_closure_set(v___x_852_, 0, lean_box(0));
lean_closure_set(v___x_852_, 1, v___x_851_);
lean_closure_set(v___x_852_, 2, v_promise_849_);
v___x_853_ = lean_apply_2(v_inst_848_, lean_box(0), v___x_852_);
return v___x_853_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__7___boxed(lean_object* v___x_854_, lean_object* v_inst_855_, lean_object* v_promise_856_, lean_object* v___y_857_){
_start:
{
lean_object* v_res_858_; 
v_res_858_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__7(v___x_854_, v_inst_855_, v_promise_856_, v___y_857_);
lean_dec(v___y_857_);
return v_res_858_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__6(lean_object* v_closedWaiter_859_, lean_object* v___f_860_, lean_object* v_inst_861_, lean_object* v_inst_862_, lean_object* v___x_863_, lean_object* v___f_864_, lean_object* v_toBind_865_, lean_object* v_____r_866_, lean_object* v___y_867_){
_start:
{
if (lean_obj_tag(v_closedWaiter_859_) == 0)
{
lean_object* v___x_868_; lean_object* v___x_869_; 
lean_dec(v_toBind_865_);
lean_dec(v___f_864_);
lean_dec_ref(v___x_863_);
lean_dec_ref(v_inst_862_);
lean_dec(v_inst_861_);
v___x_868_ = lean_box(0);
lean_inc(v___y_867_);
v___x_869_ = lean_apply_2(v___f_860_, v___x_868_, v___y_867_);
return v___x_869_;
}
else
{
lean_object* v_val_870_; lean_object* v___f_871_; lean_object* v___x_872_; lean_object* v___f_873_; lean_object* v___x_874_; lean_object* v___x_1600__overap_875_; lean_object* v___x_876_; lean_object* v___x_877_; 
v_val_870_ = lean_ctor_get(v_closedWaiter_859_, 0);
lean_inc(v_val_870_);
lean_dec_ref_known(v_closedWaiter_859_, 1);
lean_inc_n(v___y_867_, 2);
v___f_871_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__4___boxed), 3, 2);
lean_closure_set(v___f_871_, 0, v___f_860_);
lean_closure_set(v___f_871_, 1, v___y_867_);
v___x_872_ = lean_box(0);
v___f_873_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__7___boxed), 4, 2);
lean_closure_set(v___f_873_, 0, v___x_872_);
lean_closure_set(v___f_873_, 1, v_inst_861_);
v___x_874_ = lean_alloc_closure((void*)(l_ReaderT_pure___boxed), 6, 5);
lean_closure_set(v___x_874_, 0, lean_box(0));
lean_closure_set(v___x_874_, 1, lean_box(0));
lean_closure_set(v___x_874_, 2, v_inst_862_);
lean_closure_set(v___x_874_, 3, lean_box(0));
lean_closure_set(v___x_874_, 4, v___x_872_);
v___x_1600__overap_875_ = l_Std_Async_Waiter_race___redArg(v___x_863_, v___f_864_, v_val_870_, v___x_874_, v___f_873_);
v___x_876_ = lean_apply_1(v___x_1600__overap_875_, v___y_867_);
v___x_877_ = lean_apply_4(v_toBind_865_, lean_box(0), lean_box(0), v___x_876_, v___f_871_);
return v___x_877_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__6___boxed(lean_object* v_closedWaiter_878_, lean_object* v___f_879_, lean_object* v_inst_880_, lean_object* v_inst_881_, lean_object* v___x_882_, lean_object* v___f_883_, lean_object* v_toBind_884_, lean_object* v_____r_885_, lean_object* v___y_886_){
_start:
{
lean_object* v_res_887_; 
v_res_887_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__6(v_closedWaiter_878_, v___f_879_, v_inst_880_, v_inst_881_, v___x_882_, v___f_883_, v_toBind_884_, v_____r_885_, v___y_886_);
lean_dec(v___y_886_);
return v_res_887_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__9(lean_object* v_ending_888_, uint8_t v___x_889_, lean_object* v_inst_890_, lean_object* v_toApplicative_891_, lean_object* v_toBind_892_, lean_object* v_inst_893_, lean_object* v___f_894_, lean_object* v_pendingProducer_895_, lean_object* v_closedWaiter_896_, lean_object* v_inst_897_, lean_object* v___x_898_, lean_object* v___f_899_, lean_object* v_interestWaiter_900_, lean_object* v_____r_901_, lean_object* v_leftover_902_, lean_object* v_knownSize_903_, lean_object* v___y_904_){
_start:
{
lean_object* v___x_905_; lean_object* v___f_906_; lean_object* v___x_907_; lean_object* v___f_908_; lean_object* v___f_909_; 
v___x_905_ = lean_box(v___x_889_);
lean_inc_n(v_inst_893_, 3);
lean_inc_n(v_toBind_892_, 3);
lean_inc_ref_n(v_toApplicative_891_, 2);
v___f_906_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__3___boxed), 11, 9);
lean_closure_set(v___f_906_, 0, v_ending_888_);
lean_closure_set(v___f_906_, 1, v_knownSize_903_);
lean_closure_set(v___f_906_, 2, v___x_905_);
lean_closure_set(v___f_906_, 3, v_inst_890_);
lean_closure_set(v___f_906_, 4, v_leftover_902_);
lean_closure_set(v___f_906_, 5, v_toApplicative_891_);
lean_closure_set(v___f_906_, 6, v_toBind_892_);
lean_closure_set(v___f_906_, 7, v_inst_893_);
lean_closure_set(v___f_906_, 8, v___f_894_);
v___x_907_ = lean_box(v___x_889_);
v___f_908_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__5___boxed), 8, 6);
lean_closure_set(v___f_908_, 0, v_pendingProducer_895_);
lean_closure_set(v___f_908_, 1, v___f_906_);
lean_closure_set(v___f_908_, 2, v_toApplicative_891_);
lean_closure_set(v___f_908_, 3, v___x_907_);
lean_closure_set(v___f_908_, 4, v_inst_893_);
lean_closure_set(v___f_908_, 5, v_toBind_892_);
lean_inc(v___f_899_);
lean_inc_ref(v___x_898_);
lean_inc_ref(v_inst_897_);
lean_inc_ref(v___f_908_);
lean_inc(v_closedWaiter_896_);
v___f_909_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__6___boxed), 9, 7);
lean_closure_set(v___f_909_, 0, v_closedWaiter_896_);
lean_closure_set(v___f_909_, 1, v___f_908_);
lean_closure_set(v___f_909_, 2, v_inst_893_);
lean_closure_set(v___f_909_, 3, v_inst_897_);
lean_closure_set(v___f_909_, 4, v___x_898_);
lean_closure_set(v___f_909_, 5, v___f_899_);
lean_closure_set(v___f_909_, 6, v_toBind_892_);
if (lean_obj_tag(v_interestWaiter_900_) == 0)
{
lean_object* v___x_910_; lean_object* v___x_911_; 
lean_dec_ref(v___f_909_);
lean_dec_ref(v_toApplicative_891_);
v___x_910_ = lean_box(0);
v___x_911_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__6(v_closedWaiter_896_, v___f_908_, v_inst_893_, v_inst_897_, v___x_898_, v___f_899_, v_toBind_892_, v___x_910_, v___y_904_);
return v___x_911_;
}
else
{
lean_object* v_toFunctor_912_; lean_object* v_val_913_; lean_object* v_mapConst_914_; lean_object* v___f_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; 
lean_dec_ref(v___f_908_);
lean_dec(v___f_899_);
lean_dec_ref(v___x_898_);
lean_dec_ref(v_inst_897_);
lean_dec(v_closedWaiter_896_);
v_toFunctor_912_ = lean_ctor_get(v_toApplicative_891_, 0);
lean_inc_ref(v_toFunctor_912_);
lean_dec_ref(v_toApplicative_891_);
v_val_913_ = lean_ctor_get(v_interestWaiter_900_, 0);
lean_inc(v_val_913_);
lean_dec_ref_known(v_interestWaiter_900_, 1);
v_mapConst_914_ = lean_ctor_get(v_toFunctor_912_, 1);
lean_inc(v_mapConst_914_);
lean_dec_ref(v_toFunctor_912_);
lean_inc(v___y_904_);
v___f_915_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__4___boxed), 3, 2);
lean_closure_set(v___f_915_, 0, v___f_909_);
lean_closure_set(v___f_915_, 1, v___y_904_);
v___x_916_ = lean_box(v___x_889_);
v___x_917_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_resolveInterestWaiter___boxed), 3, 2);
lean_closure_set(v___x_917_, 0, v_val_913_);
lean_closure_set(v___x_917_, 1, v___x_916_);
v___x_918_ = lean_apply_2(v_inst_893_, lean_box(0), v___x_917_);
v___x_919_ = lean_box(0);
v___x_920_ = lean_apply_4(v_mapConst_914_, lean_box(0), lean_box(0), v___x_919_, v___x_918_);
v___x_921_ = lean_apply_4(v_toBind_892_, lean_box(0), lean_box(0), v___x_920_, v___f_915_);
return v___x_921_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__9___boxed(lean_object** _args){
lean_object* v_ending_922_ = _args[0];
lean_object* v___x_923_ = _args[1];
lean_object* v_inst_924_ = _args[2];
lean_object* v_toApplicative_925_ = _args[3];
lean_object* v_toBind_926_ = _args[4];
lean_object* v_inst_927_ = _args[5];
lean_object* v___f_928_ = _args[6];
lean_object* v_pendingProducer_929_ = _args[7];
lean_object* v_closedWaiter_930_ = _args[8];
lean_object* v_inst_931_ = _args[9];
lean_object* v___x_932_ = _args[10];
lean_object* v___f_933_ = _args[11];
lean_object* v_interestWaiter_934_ = _args[12];
lean_object* v_____r_935_ = _args[13];
lean_object* v_leftover_936_ = _args[14];
lean_object* v_knownSize_937_ = _args[15];
lean_object* v___y_938_ = _args[16];
_start:
{
uint8_t v___x_1852__boxed_939_; lean_object* v_res_940_; 
v___x_1852__boxed_939_ = lean_unbox(v___x_923_);
v_res_940_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__9(v_ending_922_, v___x_1852__boxed_939_, v_inst_924_, v_toApplicative_925_, v_toBind_926_, v_inst_927_, v___f_928_, v_pendingProducer_929_, v_closedWaiter_930_, v_inst_931_, v___x_932_, v___f_933_, v_interestWaiter_934_, v_____r_935_, v_leftover_936_, v_knownSize_937_, v___y_938_);
lean_dec(v___y_938_);
return v_res_940_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__8(lean_object* v___f_941_, lean_object* v___y_942_, lean_object* v_knownSize_943_, lean_object* v_a_944_, lean_object* v_a_945_){
_start:
{
lean_object* v___x_946_; 
lean_inc(v_a_944_);
v___x_946_ = lean_apply_4(v___f_941_, v_a_945_, v___y_942_, v_knownSize_943_, v_a_944_);
return v___x_946_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__8___boxed(lean_object* v___f_947_, lean_object* v___y_948_, lean_object* v_knownSize_949_, lean_object* v_a_950_, lean_object* v_a_951_){
_start:
{
lean_object* v_res_952_; 
v_res_952_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__8(v___f_947_, v___y_948_, v_knownSize_949_, v_a_950_, v_a_951_);
lean_dec(v_a_950_);
return v_res_952_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__10(lean_object* v___f_953_, lean_object* v___y_954_, lean_object* v_knownSize_955_, lean_object* v_a_956_, lean_object* v_val_957_, uint8_t v_a_958_){
_start:
{
if (v_a_958_ == 0)
{
lean_object* v___x_959_; lean_object* v___x_960_; 
v___x_959_ = lean_box(0);
lean_inc(v_a_956_);
v___x_960_ = lean_apply_4(v___f_953_, v___x_959_, v___y_954_, v_knownSize_955_, v_a_956_);
return v___x_960_;
}
else
{
lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; 
lean_dec(v___y_954_);
v___x_961_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize(v_knownSize_955_, v_val_957_);
v___x_962_ = lean_box(0);
v___x_963_ = lean_box(0);
lean_inc(v_a_956_);
v___x_964_ = lean_apply_4(v___f_953_, v___x_963_, v___x_962_, v___x_961_, v_a_956_);
return v___x_964_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__10___boxed(lean_object* v___f_965_, lean_object* v___y_966_, lean_object* v_knownSize_967_, lean_object* v_a_968_, lean_object* v_val_969_, lean_object* v_a_970_){
_start:
{
uint8_t v_a_boxed_971_; lean_object* v_res_972_; 
v_a_boxed_971_ = lean_unbox(v_a_970_);
v_res_972_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__10(v___f_965_, v___y_966_, v_knownSize_967_, v_a_968_, v_val_969_, v_a_boxed_971_);
lean_dec_ref(v_val_969_);
lean_dec(v_a_968_);
return v_res_972_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__11(lean_object* v_toApplicative_973_, lean_object* v_inst_974_, lean_object* v_toBind_975_, lean_object* v_ending_976_, lean_object* v_inst_977_, lean_object* v___f_978_, lean_object* v_inst_979_, lean_object* v___x_980_, lean_object* v___f_981_, lean_object* v_a_982_, lean_object* v_a_983_){
_start:
{
lean_object* v___y_985_; lean_object* v___y_986_; lean_object* v___y_987_; lean_object* v_ended_995_; 
v_ended_995_ = lean_ctor_get(v_a_983_, 4);
if (lean_obj_tag(v_ended_995_) == 0)
{
lean_object* v_pendingProducer_996_; lean_object* v_pendingConsumer_997_; lean_object* v_interestWaiter_998_; lean_object* v_closedWaiter_999_; lean_object* v_knownSize_1000_; lean_object* v_pendingIncomplete_1001_; uint8_t v___x_1002_; lean_object* v___x_1003_; lean_object* v___f_1004_; lean_object* v___y_1006_; 
v_pendingProducer_996_ = lean_ctor_get(v_a_983_, 0);
lean_inc_n(v_pendingProducer_996_, 2);
v_pendingConsumer_997_ = lean_ctor_get(v_a_983_, 1);
lean_inc(v_pendingConsumer_997_);
v_interestWaiter_998_ = lean_ctor_get(v_a_983_, 2);
lean_inc_n(v_interestWaiter_998_, 2);
v_closedWaiter_999_ = lean_ctor_get(v_a_983_, 3);
lean_inc_n(v_closedWaiter_999_, 2);
v_knownSize_1000_ = lean_ctor_get(v_a_983_, 5);
lean_inc(v_knownSize_1000_);
v_pendingIncomplete_1001_ = lean_ctor_get(v_a_983_, 6);
lean_inc(v_pendingIncomplete_1001_);
lean_dec_ref(v_a_983_);
v___x_1002_ = 0;
v___x_1003_ = lean_box(v___x_1002_);
lean_inc(v___f_981_);
lean_inc_ref(v___x_980_);
lean_inc_ref(v_inst_979_);
lean_inc_ref(v___f_978_);
lean_inc(v_inst_974_);
lean_inc(v_toBind_975_);
lean_inc_ref(v_toApplicative_973_);
lean_inc(v_inst_977_);
lean_inc(v_ending_976_);
v___f_1004_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__9___boxed), 17, 13);
lean_closure_set(v___f_1004_, 0, v_ending_976_);
lean_closure_set(v___f_1004_, 1, v___x_1003_);
lean_closure_set(v___f_1004_, 2, v_inst_977_);
lean_closure_set(v___f_1004_, 3, v_toApplicative_973_);
lean_closure_set(v___f_1004_, 4, v_toBind_975_);
lean_closure_set(v___f_1004_, 5, v_inst_974_);
lean_closure_set(v___f_1004_, 6, v___f_978_);
lean_closure_set(v___f_1004_, 7, v_pendingProducer_996_);
lean_closure_set(v___f_1004_, 8, v_closedWaiter_999_);
lean_closure_set(v___f_1004_, 9, v_inst_979_);
lean_closure_set(v___f_1004_, 10, v___x_980_);
lean_closure_set(v___f_1004_, 11, v___f_981_);
lean_closure_set(v___f_1004_, 12, v_interestWaiter_998_);
if (lean_obj_tag(v_pendingProducer_996_) == 0)
{
if (lean_obj_tag(v_pendingIncomplete_1001_) == 0)
{
lean_object* v___x_1039_; 
v___x_1039_ = lean_box(0);
v___y_1006_ = v___x_1039_;
goto v___jp_1005_;
}
else
{
lean_object* v_val_1040_; lean_object* v___x_1042_; uint8_t v_isShared_1043_; uint8_t v_isSharedCheck_1053_; 
v_val_1040_ = lean_ctor_get(v_pendingIncomplete_1001_, 0);
v_isSharedCheck_1053_ = !lean_is_exclusive(v_pendingIncomplete_1001_);
if (v_isSharedCheck_1053_ == 0)
{
v___x_1042_ = v_pendingIncomplete_1001_;
v_isShared_1043_ = v_isSharedCheck_1053_;
goto v_resetjp_1041_;
}
else
{
lean_inc(v_val_1040_);
lean_dec(v_pendingIncomplete_1001_);
v___x_1042_ = lean_box(0);
v_isShared_1043_ = v_isSharedCheck_1053_;
goto v_resetjp_1041_;
}
v_resetjp_1041_:
{
lean_object* v___x_1044_; lean_object* v_data_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; uint8_t v___x_1048_; 
v___x_1044_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Incomplete_toChunk(v_val_1040_);
v_data_1045_ = lean_ctor_get(v___x_1044_, 0);
v___x_1046_ = lean_unsigned_to_nat(0u);
v___x_1047_ = lean_byte_array_size(v_data_1045_);
v___x_1048_ = lean_nat_dec_lt(v___x_1046_, v___x_1047_);
if (v___x_1048_ == 0)
{
lean_object* v___x_1049_; 
lean_dec_ref(v___x_1044_);
lean_del_object(v___x_1042_);
v___x_1049_ = lean_box(0);
v___y_1006_ = v___x_1049_;
goto v___jp_1005_;
}
else
{
lean_object* v___x_1051_; 
if (v_isShared_1043_ == 0)
{
lean_ctor_set(v___x_1042_, 0, v___x_1044_);
v___x_1051_ = v___x_1042_;
goto v_reusejp_1050_;
}
else
{
lean_object* v_reuseFailAlloc_1052_; 
v_reuseFailAlloc_1052_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1052_, 0, v___x_1044_);
v___x_1051_ = v_reuseFailAlloc_1052_;
goto v_reusejp_1050_;
}
v_reusejp_1050_:
{
v___y_1006_ = v___x_1051_;
goto v___jp_1005_;
}
}
}
}
}
else
{
lean_object* v___x_1054_; 
lean_dec(v_pendingIncomplete_1001_);
v___x_1054_ = lean_box(0);
v___y_1006_ = v___x_1054_;
goto v___jp_1005_;
}
v___jp_1005_:
{
if (lean_obj_tag(v_pendingConsumer_997_) == 0)
{
lean_object* v___x_1007_; lean_object* v___x_1008_; 
lean_dec_ref(v___f_1004_);
v___x_1007_ = lean_box(0);
v___x_1008_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__9(v_ending_976_, v___x_1002_, v_inst_977_, v_toApplicative_973_, v_toBind_975_, v_inst_974_, v___f_978_, v_pendingProducer_996_, v_closedWaiter_999_, v_inst_979_, v___x_980_, v___f_981_, v_interestWaiter_998_, v___x_1007_, v___y_1006_, v_knownSize_1000_, v_a_982_);
return v___x_1008_;
}
else
{
lean_dec(v_closedWaiter_999_);
lean_dec(v_interestWaiter_998_);
lean_dec(v_pendingProducer_996_);
lean_dec(v___f_981_);
lean_dec_ref(v___x_980_);
lean_dec_ref(v_inst_979_);
lean_dec_ref(v___f_978_);
lean_dec(v_inst_977_);
if (lean_obj_tag(v___y_1006_) == 0)
{
lean_object* v_val_1009_; lean_object* v___x_1011_; uint8_t v_isShared_1012_; uint8_t v_isSharedCheck_1025_; 
v_val_1009_ = lean_ctor_get(v_pendingConsumer_997_, 0);
v_isSharedCheck_1025_ = !lean_is_exclusive(v_pendingConsumer_997_);
if (v_isSharedCheck_1025_ == 0)
{
v___x_1011_ = v_pendingConsumer_997_;
v_isShared_1012_ = v_isSharedCheck_1025_;
goto v_resetjp_1010_;
}
else
{
lean_inc(v_val_1009_);
lean_dec(v_pendingConsumer_997_);
v___x_1011_ = lean_box(0);
v_isShared_1012_ = v_isSharedCheck_1025_;
goto v_resetjp_1010_;
}
v_resetjp_1010_:
{
lean_object* v___f_1013_; 
lean_inc(v_a_982_);
v___f_1013_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__8___boxed), 5, 4);
lean_closure_set(v___f_1013_, 0, v___f_1004_);
lean_closure_set(v___f_1013_, 1, v___y_1006_);
lean_closure_set(v___f_1013_, 2, v_knownSize_1000_);
lean_closure_set(v___f_1013_, 3, v_a_982_);
if (lean_obj_tag(v_ending_976_) == 0)
{
lean_object* v___x_1015_; 
if (v_isShared_1012_ == 0)
{
lean_ctor_set(v___x_1011_, 0, v___y_1006_);
v___x_1015_ = v___x_1011_;
goto v_reusejp_1014_;
}
else
{
lean_object* v_reuseFailAlloc_1016_; 
v_reuseFailAlloc_1016_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1016_, 0, v___y_1006_);
v___x_1015_ = v_reuseFailAlloc_1016_;
goto v_reusejp_1014_;
}
v_reusejp_1014_:
{
v___y_985_ = v___f_1013_;
v___y_986_ = v_val_1009_;
v___y_987_ = v___x_1015_;
goto v___jp_984_;
}
}
else
{
lean_object* v_err_1017_; lean_object* v___x_1019_; uint8_t v_isShared_1020_; uint8_t v_isSharedCheck_1024_; 
lean_del_object(v___x_1011_);
v_err_1017_ = lean_ctor_get(v_ending_976_, 0);
v_isSharedCheck_1024_ = !lean_is_exclusive(v_ending_976_);
if (v_isSharedCheck_1024_ == 0)
{
v___x_1019_ = v_ending_976_;
v_isShared_1020_ = v_isSharedCheck_1024_;
goto v_resetjp_1018_;
}
else
{
lean_inc(v_err_1017_);
lean_dec(v_ending_976_);
v___x_1019_ = lean_box(0);
v_isShared_1020_ = v_isSharedCheck_1024_;
goto v_resetjp_1018_;
}
v_resetjp_1018_:
{
lean_object* v___x_1022_; 
if (v_isShared_1020_ == 0)
{
lean_ctor_set_tag(v___x_1019_, 0);
v___x_1022_ = v___x_1019_;
goto v_reusejp_1021_;
}
else
{
lean_object* v_reuseFailAlloc_1023_; 
v_reuseFailAlloc_1023_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1023_, 0, v_err_1017_);
v___x_1022_ = v_reuseFailAlloc_1023_;
goto v_reusejp_1021_;
}
v_reusejp_1021_:
{
v___y_985_ = v___f_1013_;
v___y_986_ = v_val_1009_;
v___y_987_ = v___x_1022_;
goto v___jp_984_;
}
}
}
}
}
else
{
lean_object* v_val_1026_; lean_object* v___x_1028_; uint8_t v_isShared_1029_; uint8_t v_isSharedCheck_1038_; 
lean_dec(v_ending_976_);
lean_dec_ref(v_toApplicative_973_);
v_val_1026_ = lean_ctor_get(v_pendingConsumer_997_, 0);
v_isSharedCheck_1038_ = !lean_is_exclusive(v_pendingConsumer_997_);
if (v_isSharedCheck_1038_ == 0)
{
v___x_1028_ = v_pendingConsumer_997_;
v_isShared_1029_ = v_isSharedCheck_1038_;
goto v_resetjp_1027_;
}
else
{
lean_inc(v_val_1026_);
lean_dec(v_pendingConsumer_997_);
v___x_1028_ = lean_box(0);
v_isShared_1029_ = v_isSharedCheck_1038_;
goto v_resetjp_1027_;
}
v_resetjp_1027_:
{
lean_object* v_val_1030_; lean_object* v___f_1031_; lean_object* v___x_1033_; 
v_val_1030_ = lean_ctor_get(v___y_1006_, 0);
lean_inc(v_val_1030_);
lean_inc(v_a_982_);
lean_inc_ref(v___y_1006_);
v___f_1031_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__10___boxed), 6, 5);
lean_closure_set(v___f_1031_, 0, v___f_1004_);
lean_closure_set(v___f_1031_, 1, v___y_1006_);
lean_closure_set(v___f_1031_, 2, v_knownSize_1000_);
lean_closure_set(v___f_1031_, 3, v_a_982_);
lean_closure_set(v___f_1031_, 4, v_val_1030_);
if (v_isShared_1029_ == 0)
{
lean_ctor_set(v___x_1028_, 0, v___y_1006_);
v___x_1033_ = v___x_1028_;
goto v_reusejp_1032_;
}
else
{
lean_object* v_reuseFailAlloc_1037_; 
v_reuseFailAlloc_1037_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1037_, 0, v___y_1006_);
v___x_1033_ = v_reuseFailAlloc_1037_;
goto v_reusejp_1032_;
}
v_reusejp_1032_:
{
lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; 
v___x_1034_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve___boxed), 3, 2);
lean_closure_set(v___x_1034_, 0, v_val_1026_);
lean_closure_set(v___x_1034_, 1, v___x_1033_);
v___x_1035_ = lean_apply_2(v_inst_974_, lean_box(0), v___x_1034_);
v___x_1036_ = lean_apply_4(v_toBind_975_, lean_box(0), lean_box(0), v___x_1035_, v___f_1031_);
return v___x_1036_;
}
}
}
}
}
}
else
{
lean_object* v_toPure_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; 
lean_dec_ref(v_a_983_);
lean_dec(v___f_981_);
lean_dec_ref(v___x_980_);
lean_dec_ref(v_inst_979_);
lean_dec_ref(v___f_978_);
lean_dec(v_inst_977_);
lean_dec(v_ending_976_);
lean_dec(v_toBind_975_);
lean_dec(v_inst_974_);
v_toPure_1055_ = lean_ctor_get(v_toApplicative_973_, 1);
lean_inc(v_toPure_1055_);
lean_dec_ref(v_toApplicative_973_);
v___x_1056_ = lean_box(0);
v___x_1057_ = lean_apply_2(v_toPure_1055_, lean_box(0), v___x_1056_);
return v___x_1057_;
}
v___jp_984_:
{
lean_object* v_toFunctor_988_; lean_object* v_mapConst_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; 
v_toFunctor_988_ = lean_ctor_get(v_toApplicative_973_, 0);
lean_inc_ref(v_toFunctor_988_);
lean_dec_ref(v_toApplicative_973_);
v_mapConst_989_ = lean_ctor_get(v_toFunctor_988_, 1);
lean_inc(v_mapConst_989_);
lean_dec_ref(v_toFunctor_988_);
v___x_990_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve___boxed), 3, 2);
lean_closure_set(v___x_990_, 0, v___y_986_);
lean_closure_set(v___x_990_, 1, v___y_987_);
v___x_991_ = lean_apply_2(v_inst_974_, lean_box(0), v___x_990_);
v___x_992_ = lean_box(0);
v___x_993_ = lean_apply_4(v_mapConst_989_, lean_box(0), lean_box(0), v___x_992_, v___x_991_);
v___x_994_ = lean_apply_4(v_toBind_975_, lean_box(0), lean_box(0), v___x_993_, v___y_985_);
return v___x_994_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__11___boxed(lean_object* v_toApplicative_1058_, lean_object* v_inst_1059_, lean_object* v_toBind_1060_, lean_object* v_ending_1061_, lean_object* v_inst_1062_, lean_object* v___f_1063_, lean_object* v_inst_1064_, lean_object* v___x_1065_, lean_object* v___f_1066_, lean_object* v_a_1067_, lean_object* v_a_1068_){
_start:
{
lean_object* v_res_1069_; 
v_res_1069_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__11(v_toApplicative_1058_, v_inst_1059_, v_toBind_1060_, v_ending_1061_, v_inst_1062_, v___f_1063_, v_inst_1064_, v___x_1065_, v___f_1066_, v_a_1067_, v_a_1068_);
lean_dec(v_a_1067_);
return v_res_1069_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg(lean_object* v_inst_1072_, lean_object* v_inst_1073_, lean_object* v_inst_1074_, lean_object* v_ending_1075_, lean_object* v_a_1076_){
_start:
{
lean_object* v___x_1077_; lean_object* v_toApplicative_1078_; lean_object* v_toBind_1079_; lean_object* v___f_1080_; lean_object* v___x_1081_; lean_object* v___f_1082_; lean_object* v___f_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; 
lean_inc_ref(v_inst_1072_);
v___x_1077_ = l_StateRefT_x27_instMonad___redArg(v_inst_1072_);
v_toApplicative_1078_ = lean_ctor_get(v_inst_1072_, 0);
lean_inc_ref(v_toApplicative_1078_);
v_toBind_1079_ = lean_ctor_get(v_inst_1072_, 1);
lean_inc_n(v_toBind_1079_, 2);
v___f_1080_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___closed__0));
v___x_1081_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___closed__1));
lean_inc_n(v_inst_1073_, 2);
v___f_1082_ = lean_alloc_closure((void*)(l_instMonadLiftTOfMonadLift___redArg___lam__0), 4, 2);
lean_closure_set(v___f_1082_, 0, v_inst_1073_);
lean_closure_set(v___f_1082_, 1, v___x_1081_);
lean_inc_n(v_a_1076_, 2);
v___f_1083_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__11___boxed), 11, 10);
lean_closure_set(v___f_1083_, 0, v_toApplicative_1078_);
lean_closure_set(v___f_1083_, 1, v_inst_1074_);
lean_closure_set(v___f_1083_, 2, v_toBind_1079_);
lean_closure_set(v___f_1083_, 3, v_ending_1075_);
lean_closure_set(v___f_1083_, 4, v_inst_1073_);
lean_closure_set(v___f_1083_, 5, v___f_1080_);
lean_closure_set(v___f_1083_, 6, v_inst_1072_);
lean_closure_set(v___f_1083_, 7, v___x_1077_);
lean_closure_set(v___f_1083_, 8, v___f_1082_);
lean_closure_set(v___f_1083_, 9, v_a_1076_);
v___x_1084_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1084_, 0, lean_box(0));
lean_closure_set(v___x_1084_, 1, lean_box(0));
lean_closure_set(v___x_1084_, 2, v_a_1076_);
v___x_1085_ = lean_apply_2(v_inst_1073_, lean_box(0), v___x_1084_);
v___x_1086_ = lean_apply_4(v_toBind_1079_, lean_box(0), lean_box(0), v___x_1085_, v___f_1083_);
return v___x_1086_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___boxed(lean_object* v_inst_1087_, lean_object* v_inst_1088_, lean_object* v_inst_1089_, lean_object* v_ending_1090_, lean_object* v_a_1091_){
_start:
{
lean_object* v_res_1092_; 
v_res_1092_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg(v_inst_1087_, v_inst_1088_, v_inst_1089_, v_ending_1090_, v_a_1091_);
lean_dec(v_a_1091_);
return v_res_1092_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27(lean_object* v_m_1093_, lean_object* v_inst_1094_, lean_object* v_inst_1095_, lean_object* v_inst_1096_, lean_object* v_ending_1097_, lean_object* v_a_1098_){
_start:
{
lean_object* v___x_1099_; 
v___x_1099_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg(v_inst_1094_, v_inst_1095_, v_inst_1096_, v_ending_1097_, v_a_1098_);
return v___x_1099_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___boxed(lean_object* v_m_1100_, lean_object* v_inst_1101_, lean_object* v_inst_1102_, lean_object* v_inst_1103_, lean_object* v_ending_1104_, lean_object* v_a_1105_){
_start:
{
lean_object* v_res_1106_; 
v_res_1106_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27(v_m_1100_, v_inst_1101_, v_inst_1102_, v_inst_1103_, v_ending_1104_, v_a_1105_);
lean_dec(v_a_1105_);
return v_res_1106_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__0(lean_object* v_toApplicative_1107_, lean_object* v_chunk_1108_, lean_object* v_____r_1109_, lean_object* v___y_1110_){
_start:
{
lean_object* v_toPure_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; 
v_toPure_1111_ = lean_ctor_get(v_toApplicative_1107_, 1);
lean_inc(v_toPure_1111_);
lean_dec_ref(v_toApplicative_1107_);
v___x_1112_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1112_, 0, v_chunk_1108_);
v___x_1113_ = lean_apply_2(v_toPure_1111_, lean_box(0), v___x_1112_);
return v___x_1113_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__0___boxed(lean_object* v_toApplicative_1114_, lean_object* v_chunk_1115_, lean_object* v_____r_1116_, lean_object* v___y_1117_){
_start:
{
lean_object* v_res_1118_; 
v_res_1118_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__0(v_toApplicative_1114_, v_chunk_1115_, v_____r_1116_, v___y_1117_);
lean_dec(v___y_1117_);
return v_res_1118_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__1(lean_object* v___f_1119_, lean_object* v_a_1120_, lean_object* v_a_1121_){
_start:
{
lean_object* v___x_1122_; 
lean_inc(v_a_1120_);
v___x_1122_ = lean_apply_2(v___f_1119_, v_a_1121_, v_a_1120_);
return v___x_1122_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__1___boxed(lean_object* v___f_1123_, lean_object* v_a_1124_, lean_object* v_a_1125_){
_start:
{
lean_object* v_res_1126_; 
v_res_1126_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__1(v___f_1123_, v_a_1124_, v_a_1125_);
lean_dec(v_a_1124_);
return v_res_1126_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__2(uint8_t v_closeAfterProducer_1127_, lean_object* v___f_1128_, lean_object* v_a_1129_, lean_object* v_inst_1130_, lean_object* v_inst_1131_, lean_object* v_inst_1132_, lean_object* v_toBind_1133_, lean_object* v___f_1134_, lean_object* v_a_1135_){
_start:
{
if (v_closeAfterProducer_1127_ == 0)
{
lean_object* v___x_1136_; lean_object* v___x_1137_; 
lean_dec(v___f_1134_);
lean_dec(v_toBind_1133_);
lean_dec(v_inst_1132_);
lean_dec(v_inst_1131_);
lean_dec_ref(v_inst_1130_);
v___x_1136_ = lean_box(0);
lean_inc(v_a_1129_);
v___x_1137_ = lean_apply_2(v___f_1128_, v___x_1136_, v_a_1129_);
return v___x_1137_;
}
else
{
lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; 
lean_dec(v___f_1128_);
v___x_1138_ = lean_box(0);
v___x_1139_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg(v_inst_1130_, v_inst_1131_, v_inst_1132_, v___x_1138_, v_a_1129_);
v___x_1140_ = lean_apply_4(v_toBind_1133_, lean_box(0), lean_box(0), v___x_1139_, v___f_1134_);
return v___x_1140_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__2___boxed(lean_object* v_closeAfterProducer_1141_, lean_object* v___f_1142_, lean_object* v_a_1143_, lean_object* v_inst_1144_, lean_object* v_inst_1145_, lean_object* v_inst_1146_, lean_object* v_toBind_1147_, lean_object* v___f_1148_, lean_object* v_a_1149_){
_start:
{
uint8_t v_closeAfterProducer_boxed_1150_; lean_object* v_res_1151_; 
v_closeAfterProducer_boxed_1150_ = lean_unbox(v_closeAfterProducer_1141_);
v_res_1151_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__2(v_closeAfterProducer_boxed_1150_, v___f_1142_, v_a_1143_, v_inst_1144_, v_inst_1145_, v_inst_1146_, v_toBind_1147_, v___f_1148_, v_a_1149_);
lean_dec(v_a_1143_);
return v_res_1151_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__3(lean_object* v_toApplicative_1152_, lean_object* v_done_1153_, lean_object* v_inst_1154_, lean_object* v_toBind_1155_, lean_object* v___f_1156_, lean_object* v_a_1157_){
_start:
{
lean_object* v_toFunctor_1158_; lean_object* v_mapConst_1159_; uint8_t v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; 
v_toFunctor_1158_ = lean_ctor_get(v_toApplicative_1152_, 0);
lean_inc_ref(v_toFunctor_1158_);
lean_dec_ref(v_toApplicative_1152_);
v_mapConst_1159_ = lean_ctor_get(v_toFunctor_1158_, 1);
lean_inc(v_mapConst_1159_);
lean_dec_ref(v_toFunctor_1158_);
v___x_1160_ = 1;
v___x_1161_ = lean_box(v___x_1160_);
v___x_1162_ = lean_alloc_closure((void*)(l_IO_Promise_resolve___boxed), 4, 3);
lean_closure_set(v___x_1162_, 0, lean_box(0));
lean_closure_set(v___x_1162_, 1, v___x_1161_);
lean_closure_set(v___x_1162_, 2, v_done_1153_);
v___x_1163_ = lean_apply_2(v_inst_1154_, lean_box(0), v___x_1162_);
v___x_1164_ = lean_box(0);
v___x_1165_ = lean_apply_4(v_mapConst_1159_, lean_box(0), lean_box(0), v___x_1164_, v___x_1163_);
v___x_1166_ = lean_apply_4(v_toBind_1155_, lean_box(0), lean_box(0), v___x_1165_, v___f_1156_);
return v___x_1166_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__4(lean_object* v_toApplicative_1167_, lean_object* v_a_1168_, lean_object* v_inst_1169_, lean_object* v_inst_1170_, lean_object* v_inst_1171_, lean_object* v_toBind_1172_, lean_object* v_a_1173_){
_start:
{
lean_object* v_pendingProducer_1174_; 
v_pendingProducer_1174_ = lean_ctor_get(v_a_1173_, 0);
if (lean_obj_tag(v_pendingProducer_1174_) == 0)
{
lean_object* v_toPure_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; 
lean_dec_ref(v_a_1173_);
lean_dec(v_toBind_1172_);
lean_dec(v_inst_1171_);
lean_dec(v_inst_1170_);
lean_dec_ref(v_inst_1169_);
v_toPure_1175_ = lean_ctor_get(v_toApplicative_1167_, 1);
lean_inc(v_toPure_1175_);
lean_dec_ref(v_toApplicative_1167_);
v___x_1176_ = lean_box(0);
v___x_1177_ = lean_apply_2(v_toPure_1175_, lean_box(0), v___x_1176_);
return v___x_1177_;
}
else
{
lean_object* v_val_1178_; lean_object* v_pendingConsumer_1179_; lean_object* v_interestWaiter_1180_; lean_object* v_closedWaiter_1181_; lean_object* v_ended_1182_; lean_object* v_knownSize_1183_; lean_object* v_pendingIncomplete_1184_; uint8_t v_closeAfterProducer_1185_; lean_object* v___x_1187_; uint8_t v_isShared_1188_; uint8_t v_isSharedCheck_1205_; 
v_val_1178_ = lean_ctor_get(v_pendingProducer_1174_, 0);
lean_inc(v_val_1178_);
v_pendingConsumer_1179_ = lean_ctor_get(v_a_1173_, 1);
v_interestWaiter_1180_ = lean_ctor_get(v_a_1173_, 2);
v_closedWaiter_1181_ = lean_ctor_get(v_a_1173_, 3);
v_ended_1182_ = lean_ctor_get(v_a_1173_, 4);
v_knownSize_1183_ = lean_ctor_get(v_a_1173_, 5);
v_pendingIncomplete_1184_ = lean_ctor_get(v_a_1173_, 6);
v_closeAfterProducer_1185_ = lean_ctor_get_uint8(v_a_1173_, sizeof(void*)*7);
v_isSharedCheck_1205_ = !lean_is_exclusive(v_a_1173_);
if (v_isSharedCheck_1205_ == 0)
{
lean_object* v_unused_1206_; 
v_unused_1206_ = lean_ctor_get(v_a_1173_, 0);
lean_dec(v_unused_1206_);
v___x_1187_ = v_a_1173_;
v_isShared_1188_ = v_isSharedCheck_1205_;
goto v_resetjp_1186_;
}
else
{
lean_inc(v_pendingIncomplete_1184_);
lean_inc(v_knownSize_1183_);
lean_inc(v_ended_1182_);
lean_inc(v_closedWaiter_1181_);
lean_inc(v_interestWaiter_1180_);
lean_inc(v_pendingConsumer_1179_);
lean_dec(v_a_1173_);
v___x_1187_ = lean_box(0);
v_isShared_1188_ = v_isSharedCheck_1205_;
goto v_resetjp_1186_;
}
v_resetjp_1186_:
{
lean_object* v_chunk_1189_; lean_object* v_done_1190_; lean_object* v___x_1191_; lean_object* v___f_1192_; lean_object* v___f_1193_; lean_object* v___x_1194_; lean_object* v___f_1195_; lean_object* v___f_1196_; lean_object* v___x_1197_; uint8_t v___x_1198_; lean_object* v___x_1200_; 
v_chunk_1189_ = lean_ctor_get(v_val_1178_, 0);
lean_inc_ref_n(v_chunk_1189_, 2);
v_done_1190_ = lean_ctor_get(v_val_1178_, 1);
lean_inc(v_done_1190_);
lean_dec(v_val_1178_);
v___x_1191_ = lean_box(0);
lean_inc_ref(v_toApplicative_1167_);
v___f_1192_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_1192_, 0, v_toApplicative_1167_);
lean_closure_set(v___f_1192_, 1, v_chunk_1189_);
lean_inc_n(v_a_1168_, 2);
lean_inc_ref(v___f_1192_);
v___f_1193_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_1193_, 0, v___f_1192_);
lean_closure_set(v___f_1193_, 1, v_a_1168_);
v___x_1194_ = lean_box(v_closeAfterProducer_1185_);
lean_inc_n(v_toBind_1172_, 2);
lean_inc(v_inst_1171_);
lean_inc(v_inst_1170_);
v___f_1195_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__2___boxed), 9, 8);
lean_closure_set(v___f_1195_, 0, v___x_1194_);
lean_closure_set(v___f_1195_, 1, v___f_1192_);
lean_closure_set(v___f_1195_, 2, v_a_1168_);
lean_closure_set(v___f_1195_, 3, v_inst_1169_);
lean_closure_set(v___f_1195_, 4, v_inst_1170_);
lean_closure_set(v___f_1195_, 5, v_inst_1171_);
lean_closure_set(v___f_1195_, 6, v_toBind_1172_);
lean_closure_set(v___f_1195_, 7, v___f_1193_);
v___f_1196_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__3), 6, 5);
lean_closure_set(v___f_1196_, 0, v_toApplicative_1167_);
lean_closure_set(v___f_1196_, 1, v_done_1190_);
lean_closure_set(v___f_1196_, 2, v_inst_1171_);
lean_closure_set(v___f_1196_, 3, v_toBind_1172_);
lean_closure_set(v___f_1196_, 4, v___f_1195_);
v___x_1197_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize(v_knownSize_1183_, v_chunk_1189_);
lean_dec_ref(v_chunk_1189_);
v___x_1198_ = 0;
if (v_isShared_1188_ == 0)
{
lean_ctor_set(v___x_1187_, 5, v___x_1197_);
lean_ctor_set(v___x_1187_, 0, v___x_1191_);
v___x_1200_ = v___x_1187_;
goto v_reusejp_1199_;
}
else
{
lean_object* v_reuseFailAlloc_1204_; 
v_reuseFailAlloc_1204_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_1204_, 0, v___x_1191_);
lean_ctor_set(v_reuseFailAlloc_1204_, 1, v_pendingConsumer_1179_);
lean_ctor_set(v_reuseFailAlloc_1204_, 2, v_interestWaiter_1180_);
lean_ctor_set(v_reuseFailAlloc_1204_, 3, v_closedWaiter_1181_);
lean_ctor_set(v_reuseFailAlloc_1204_, 4, v_ended_1182_);
lean_ctor_set(v_reuseFailAlloc_1204_, 5, v___x_1197_);
lean_ctor_set(v_reuseFailAlloc_1204_, 6, v_pendingIncomplete_1184_);
v___x_1200_ = v_reuseFailAlloc_1204_;
goto v_reusejp_1199_;
}
v_reusejp_1199_:
{
lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; 
lean_ctor_set_uint8(v___x_1200_, sizeof(void*)*7, v___x_1198_);
lean_inc(v_a_1168_);
v___x_1201_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_set___boxed), 5, 4);
lean_closure_set(v___x_1201_, 0, lean_box(0));
lean_closure_set(v___x_1201_, 1, lean_box(0));
lean_closure_set(v___x_1201_, 2, v_a_1168_);
lean_closure_set(v___x_1201_, 3, v___x_1200_);
v___x_1202_ = lean_apply_2(v_inst_1170_, lean_box(0), v___x_1201_);
v___x_1203_ = lean_apply_4(v_toBind_1172_, lean_box(0), lean_box(0), v___x_1202_, v___f_1196_);
return v___x_1203_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__4___boxed(lean_object* v_toApplicative_1207_, lean_object* v_a_1208_, lean_object* v_inst_1209_, lean_object* v_inst_1210_, lean_object* v_inst_1211_, lean_object* v_toBind_1212_, lean_object* v_a_1213_){
_start:
{
lean_object* v_res_1214_; 
v_res_1214_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__4(v_toApplicative_1207_, v_a_1208_, v_inst_1209_, v_inst_1210_, v_inst_1211_, v_toBind_1212_, v_a_1213_);
lean_dec(v_a_1208_);
return v_res_1214_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg(lean_object* v_inst_1215_, lean_object* v_inst_1216_, lean_object* v_inst_1217_, lean_object* v_a_1218_){
_start:
{
lean_object* v_toApplicative_1219_; lean_object* v_toBind_1220_; lean_object* v___f_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; 
v_toApplicative_1219_ = lean_ctor_get(v_inst_1215_, 0);
lean_inc_ref(v_toApplicative_1219_);
v_toBind_1220_ = lean_ctor_get(v_inst_1215_, 1);
lean_inc_n(v_toBind_1220_, 2);
lean_inc(v_inst_1216_);
lean_inc_n(v_a_1218_, 2);
v___f_1221_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__4___boxed), 7, 6);
lean_closure_set(v___f_1221_, 0, v_toApplicative_1219_);
lean_closure_set(v___f_1221_, 1, v_a_1218_);
lean_closure_set(v___f_1221_, 2, v_inst_1215_);
lean_closure_set(v___f_1221_, 3, v_inst_1216_);
lean_closure_set(v___f_1221_, 4, v_inst_1217_);
lean_closure_set(v___f_1221_, 5, v_toBind_1220_);
v___x_1222_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1222_, 0, lean_box(0));
lean_closure_set(v___x_1222_, 1, lean_box(0));
lean_closure_set(v___x_1222_, 2, v_a_1218_);
v___x_1223_ = lean_apply_2(v_inst_1216_, lean_box(0), v___x_1222_);
v___x_1224_ = lean_apply_4(v_toBind_1220_, lean_box(0), lean_box(0), v___x_1223_, v___f_1221_);
return v___x_1224_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___boxed(lean_object* v_inst_1225_, lean_object* v_inst_1226_, lean_object* v_inst_1227_, lean_object* v_a_1228_){
_start:
{
lean_object* v_res_1229_; 
v_res_1229_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg(v_inst_1225_, v_inst_1226_, v_inst_1227_, v_a_1228_);
lean_dec(v_a_1228_);
return v_res_1229_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27(lean_object* v_m_1230_, lean_object* v_inst_1231_, lean_object* v_inst_1232_, lean_object* v_inst_1233_, lean_object* v_a_1234_){
_start:
{
lean_object* v___x_1235_; 
v___x_1235_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg(v_inst_1231_, v_inst_1232_, v_inst_1233_, v_a_1234_);
return v___x_1235_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___boxed(lean_object* v_m_1236_, lean_object* v_inst_1237_, lean_object* v_inst_1238_, lean_object* v_inst_1239_, lean_object* v_a_1240_){
_start:
{
lean_object* v_res_1241_; 
v_res_1241_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27(v_m_1236_, v_inst_1237_, v_inst_1238_, v_inst_1239_, v_a_1240_);
lean_dec(v_a_1240_);
return v_res_1241_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___lam__0(lean_object* v_toApplicative_1242_, lean_object* v_a_1243_, lean_object* v_a_1244_){
_start:
{
lean_object* v_ended_1249_; 
v_ended_1249_ = lean_ctor_get(v_a_1244_, 4);
lean_inc(v_ended_1249_);
lean_dec_ref(v_a_1244_);
if (lean_obj_tag(v_ended_1249_) == 0)
{
goto v___jp_1245_;
}
else
{
lean_object* v_val_1250_; 
v_val_1250_ = lean_ctor_get(v_ended_1249_, 0);
lean_inc(v_val_1250_);
lean_dec_ref_known(v_ended_1249_, 1);
if (lean_obj_tag(v_val_1250_) == 0)
{
goto v___jp_1245_;
}
else
{
lean_object* v_err_1251_; lean_object* v___x_1253_; uint8_t v_isShared_1254_; uint8_t v_isSharedCheck_1260_; 
lean_dec(v_a_1243_);
v_err_1251_ = lean_ctor_get(v_val_1250_, 0);
v_isSharedCheck_1260_ = !lean_is_exclusive(v_val_1250_);
if (v_isSharedCheck_1260_ == 0)
{
v___x_1253_ = v_val_1250_;
v_isShared_1254_ = v_isSharedCheck_1260_;
goto v_resetjp_1252_;
}
else
{
lean_inc(v_err_1251_);
lean_dec(v_val_1250_);
v___x_1253_ = lean_box(0);
v_isShared_1254_ = v_isSharedCheck_1260_;
goto v_resetjp_1252_;
}
v_resetjp_1252_:
{
lean_object* v_toPure_1255_; lean_object* v___x_1257_; 
v_toPure_1255_ = lean_ctor_get(v_toApplicative_1242_, 1);
lean_inc(v_toPure_1255_);
lean_dec_ref(v_toApplicative_1242_);
if (v_isShared_1254_ == 0)
{
lean_ctor_set_tag(v___x_1253_, 0);
v___x_1257_ = v___x_1253_;
goto v_reusejp_1256_;
}
else
{
lean_object* v_reuseFailAlloc_1259_; 
v_reuseFailAlloc_1259_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1259_, 0, v_err_1251_);
v___x_1257_ = v_reuseFailAlloc_1259_;
goto v_reusejp_1256_;
}
v_reusejp_1256_:
{
lean_object* v___x_1258_; 
v___x_1258_ = lean_apply_2(v_toPure_1255_, lean_box(0), v___x_1257_);
return v___x_1258_;
}
}
}
}
v___jp_1245_:
{
lean_object* v_toPure_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; 
v_toPure_1246_ = lean_ctor_get(v_toApplicative_1242_, 1);
lean_inc(v_toPure_1246_);
lean_dec_ref(v_toApplicative_1242_);
v___x_1247_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1247_, 0, v_a_1243_);
v___x_1248_ = lean_apply_2(v_toPure_1246_, lean_box(0), v___x_1247_);
return v___x_1248_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___lam__1(lean_object* v_toApplicative_1261_, lean_object* v_a_1262_, lean_object* v_inst_1263_, lean_object* v_toBind_1264_, lean_object* v_a_1265_){
_start:
{
if (lean_obj_tag(v_a_1265_) == 0)
{
lean_object* v___f_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; 
v___f_1266_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1266_, 0, v_toApplicative_1261_);
lean_closure_set(v___f_1266_, 1, v_a_1265_);
lean_inc(v_a_1262_);
v___x_1267_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1267_, 0, lean_box(0));
lean_closure_set(v___x_1267_, 1, lean_box(0));
lean_closure_set(v___x_1267_, 2, v_a_1262_);
v___x_1268_ = lean_apply_2(v_inst_1263_, lean_box(0), v___x_1267_);
v___x_1269_ = lean_apply_4(v_toBind_1264_, lean_box(0), lean_box(0), v___x_1268_, v___f_1266_);
return v___x_1269_;
}
else
{
lean_object* v_toPure_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; 
lean_dec(v_toBind_1264_);
lean_dec(v_inst_1263_);
v_toPure_1270_ = lean_ctor_get(v_toApplicative_1261_, 1);
lean_inc(v_toPure_1270_);
lean_dec_ref(v_toApplicative_1261_);
v___x_1271_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1271_, 0, v_a_1265_);
v___x_1272_ = lean_apply_2(v_toPure_1270_, lean_box(0), v___x_1271_);
return v___x_1272_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___lam__1___boxed(lean_object* v_toApplicative_1273_, lean_object* v_a_1274_, lean_object* v_inst_1275_, lean_object* v_toBind_1276_, lean_object* v_a_1277_){
_start:
{
lean_object* v_res_1278_; 
v_res_1278_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___lam__1(v_toApplicative_1273_, v_a_1274_, v_inst_1275_, v_toBind_1276_, v_a_1277_);
lean_dec(v_a_1274_);
return v_res_1278_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg(lean_object* v_inst_1279_, lean_object* v_inst_1280_, lean_object* v_inst_1281_, lean_object* v_a_1282_){
_start:
{
lean_object* v_toApplicative_1283_; lean_object* v_toBind_1284_; lean_object* v___f_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; 
v_toApplicative_1283_ = lean_ctor_get(v_inst_1279_, 0);
v_toBind_1284_ = lean_ctor_get(v_inst_1279_, 1);
lean_inc_n(v_toBind_1284_, 2);
lean_inc(v_inst_1280_);
lean_inc(v_a_1282_);
lean_inc_ref(v_toApplicative_1283_);
v___f_1285_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_1285_, 0, v_toApplicative_1283_);
lean_closure_set(v___f_1285_, 1, v_a_1282_);
lean_closure_set(v___f_1285_, 2, v_inst_1280_);
lean_closure_set(v___f_1285_, 3, v_toBind_1284_);
v___x_1286_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg(v_inst_1279_, v_inst_1280_, v_inst_1281_, v_a_1282_);
v___x_1287_ = lean_apply_4(v_toBind_1284_, lean_box(0), lean_box(0), v___x_1286_, v___f_1285_);
return v___x_1287_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___boxed(lean_object* v_inst_1288_, lean_object* v_inst_1289_, lean_object* v_inst_1290_, lean_object* v_a_1291_){
_start:
{
lean_object* v_res_1292_; 
v_res_1292_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg(v_inst_1288_, v_inst_1289_, v_inst_1290_, v_a_1291_);
lean_dec(v_a_1291_);
return v_res_1292_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27(lean_object* v_m_1293_, lean_object* v_inst_1294_, lean_object* v_inst_1295_, lean_object* v_inst_1296_, lean_object* v_a_1297_){
_start:
{
lean_object* v___x_1298_; 
v___x_1298_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg(v_inst_1294_, v_inst_1295_, v_inst_1296_, v_a_1297_);
return v___x_1298_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___boxed(lean_object* v_m_1299_, lean_object* v_inst_1300_, lean_object* v_inst_1301_, lean_object* v_inst_1302_, lean_object* v_a_1303_){
_start:
{
lean_object* v_res_1304_; 
v_res_1304_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27(v_m_1299_, v_inst_1300_, v_inst_1301_, v_inst_1302_, v_a_1303_);
lean_dec(v_a_1303_);
return v_res_1304_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0(lean_object* v_pendingProducer_1309_, lean_object* v_pendingConsumer_1310_, lean_object* v_interestWaiter_1311_, lean_object* v_ended_1312_, lean_object* v_knownSize_1313_, lean_object* v_pendingIncomplete_1314_, uint8_t v_closeAfterProducer_1315_, lean_object* v_closedWaiter_1316_, lean_object* v___y_1317_){
_start:
{
lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; 
v___x_1319_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_1319_, 0, v_pendingProducer_1309_);
lean_ctor_set(v___x_1319_, 1, v_pendingConsumer_1310_);
lean_ctor_set(v___x_1319_, 2, v_interestWaiter_1311_);
lean_ctor_set(v___x_1319_, 3, v_closedWaiter_1316_);
lean_ctor_set(v___x_1319_, 4, v_ended_1312_);
lean_ctor_set(v___x_1319_, 5, v_knownSize_1313_);
lean_ctor_set(v___x_1319_, 6, v_pendingIncomplete_1314_);
lean_ctor_set_uint8(v___x_1319_, sizeof(void*)*7, v_closeAfterProducer_1315_);
v___x_1320_ = lean_st_ref_swap(v___y_1317_, v___x_1319_);
lean_dec(v___x_1320_);
v___x_1321_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_1321_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___boxed(lean_object* v_pendingProducer_1322_, lean_object* v_pendingConsumer_1323_, lean_object* v_interestWaiter_1324_, lean_object* v_ended_1325_, lean_object* v_knownSize_1326_, lean_object* v_pendingIncomplete_1327_, lean_object* v_closeAfterProducer_1328_, lean_object* v_closedWaiter_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_){
_start:
{
uint8_t v_closeAfterProducer_boxed_1332_; lean_object* v_res_1333_; 
v_closeAfterProducer_boxed_1332_ = lean_unbox(v_closeAfterProducer_1328_);
v_res_1333_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0(v_pendingProducer_1322_, v_pendingConsumer_1323_, v_interestWaiter_1324_, v_ended_1325_, v_knownSize_1326_, v_pendingIncomplete_1327_, v_closeAfterProducer_boxed_1332_, v_closedWaiter_1329_, v___y_1330_);
lean_dec(v___y_1330_);
return v_res_1333_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__1(lean_object* v___f_1334_, lean_object* v___y_1335_, lean_object* v_x_1336_){
_start:
{
if (lean_obj_tag(v_x_1336_) == 0)
{
lean_object* v_a_1338_; lean_object* v___x_1340_; uint8_t v_isShared_1341_; uint8_t v_isSharedCheck_1346_; 
lean_dec_ref(v___f_1334_);
v_a_1338_ = lean_ctor_get(v_x_1336_, 0);
v_isSharedCheck_1346_ = !lean_is_exclusive(v_x_1336_);
if (v_isSharedCheck_1346_ == 0)
{
v___x_1340_ = v_x_1336_;
v_isShared_1341_ = v_isSharedCheck_1346_;
goto v_resetjp_1339_;
}
else
{
lean_inc(v_a_1338_);
lean_dec(v_x_1336_);
v___x_1340_ = lean_box(0);
v_isShared_1341_ = v_isSharedCheck_1346_;
goto v_resetjp_1339_;
}
v_resetjp_1339_:
{
lean_object* v___x_1343_; 
if (v_isShared_1341_ == 0)
{
v___x_1343_ = v___x_1340_;
goto v_reusejp_1342_;
}
else
{
lean_object* v_reuseFailAlloc_1345_; 
v_reuseFailAlloc_1345_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1345_, 0, v_a_1338_);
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
else
{
lean_object* v_a_1347_; lean_object* v___x_1348_; 
v_a_1347_ = lean_ctor_get(v_x_1336_, 0);
lean_inc(v_a_1347_);
lean_dec_ref_known(v_x_1336_, 1);
lean_inc(v___y_1335_);
v___x_1348_ = lean_apply_3(v___f_1334_, v_a_1347_, v___y_1335_, lean_box(0));
return v___x_1348_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__1___boxed(lean_object* v___f_1349_, lean_object* v___y_1350_, lean_object* v_x_1351_, lean_object* v___y_1352_){
_start:
{
lean_object* v_res_1353_; 
v_res_1353_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__1(v___f_1349_, v___y_1350_, v_x_1351_);
lean_dec(v___y_1350_);
return v_res_1353_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__4(lean_object* v_closedWaiter_1358_, lean_object* v___f_1359_, lean_object* v___f_1360_, lean_object* v_x_1361_){
_start:
{
if (lean_obj_tag(v_x_1361_) == 0)
{
lean_object* v_a_1363_; lean_object* v___x_1365_; uint8_t v_isShared_1366_; uint8_t v_isSharedCheck_1371_; 
lean_dec_ref(v___f_1360_);
lean_dec_ref(v___f_1359_);
lean_dec(v_closedWaiter_1358_);
v_a_1363_ = lean_ctor_get(v_x_1361_, 0);
v_isSharedCheck_1371_ = !lean_is_exclusive(v_x_1361_);
if (v_isSharedCheck_1371_ == 0)
{
v___x_1365_ = v_x_1361_;
v_isShared_1366_ = v_isSharedCheck_1371_;
goto v_resetjp_1364_;
}
else
{
lean_inc(v_a_1363_);
lean_dec(v_x_1361_);
v___x_1365_ = lean_box(0);
v_isShared_1366_ = v_isSharedCheck_1371_;
goto v_resetjp_1364_;
}
v_resetjp_1364_:
{
lean_object* v___x_1368_; 
if (v_isShared_1366_ == 0)
{
v___x_1368_ = v___x_1365_;
goto v_reusejp_1367_;
}
else
{
lean_object* v_reuseFailAlloc_1370_; 
v_reuseFailAlloc_1370_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1370_, 0, v_a_1363_);
v___x_1368_ = v_reuseFailAlloc_1370_;
goto v_reusejp_1367_;
}
v_reusejp_1367_:
{
lean_object* v___x_1369_; 
v___x_1369_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1369_, 0, v___x_1368_);
return v___x_1369_;
}
}
}
else
{
lean_object* v_a_1372_; lean_object* v___x_1374_; uint8_t v_isShared_1375_; uint8_t v_isSharedCheck_1388_; 
v_a_1372_ = lean_ctor_get(v_x_1361_, 0);
v_isSharedCheck_1388_ = !lean_is_exclusive(v_x_1361_);
if (v_isSharedCheck_1388_ == 0)
{
v___x_1374_ = v_x_1361_;
v_isShared_1375_ = v_isSharedCheck_1388_;
goto v_resetjp_1373_;
}
else
{
lean_inc(v_a_1372_);
lean_dec(v_x_1361_);
v___x_1374_ = lean_box(0);
v_isShared_1375_ = v_isSharedCheck_1388_;
goto v_resetjp_1373_;
}
v_resetjp_1373_:
{
uint8_t v___x_1376_; 
v___x_1376_ = lean_unbox(v_a_1372_);
if (v___x_1376_ == 0)
{
lean_object* v___x_1377_; lean_object* v___x_1379_; 
lean_dec_ref(v___f_1360_);
v___x_1377_ = lean_unsigned_to_nat(0u);
if (v_isShared_1375_ == 0)
{
lean_ctor_set(v___x_1374_, 0, v_closedWaiter_1358_);
v___x_1379_ = v___x_1374_;
goto v_reusejp_1378_;
}
else
{
lean_object* v_reuseFailAlloc_1383_; 
v_reuseFailAlloc_1383_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1383_, 0, v_closedWaiter_1358_);
v___x_1379_ = v_reuseFailAlloc_1383_;
goto v_reusejp_1378_;
}
v_reusejp_1378_:
{
lean_object* v___x_1380_; uint8_t v___x_1381_; lean_object* v___x_1382_; 
v___x_1380_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1380_, 0, v___x_1379_);
v___x_1381_ = lean_unbox(v_a_1372_);
lean_dec(v_a_1372_);
v___x_1382_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1377_, v___x_1381_, v___x_1380_, v___f_1359_);
return v___x_1382_;
}
}
else
{
lean_object* v___x_1384_; uint8_t v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; 
lean_del_object(v___x_1374_);
lean_dec(v_a_1372_);
lean_dec_ref(v___f_1359_);
lean_dec(v_closedWaiter_1358_);
v___x_1384_ = lean_unsigned_to_nat(0u);
v___x_1385_ = 0;
v___x_1386_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__4___closed__1));
v___x_1387_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1384_, v___x_1385_, v___x_1386_, v___f_1360_);
return v___x_1387_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__4___boxed(lean_object* v_closedWaiter_1389_, lean_object* v___f_1390_, lean_object* v___f_1391_, lean_object* v_x_1392_, lean_object* v___y_1393_){
_start:
{
lean_object* v_res_1394_; 
v_res_1394_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__4(v_closedWaiter_1389_, v___f_1390_, v___f_1391_, v_x_1392_);
return v_res_1394_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__2(lean_object* v_pendingProducer_1395_, lean_object* v_pendingConsumer_1396_, lean_object* v_ended_1397_, lean_object* v_knownSize_1398_, lean_object* v_pendingIncomplete_1399_, uint8_t v_closeAfterProducer_1400_, lean_object* v_closedWaiter_1401_, lean_object* v_interestWaiter_1402_, lean_object* v___y_1403_){
_start:
{
lean_object* v___x_1405_; lean_object* v___f_1406_; 
v___x_1405_ = lean_box(v_closeAfterProducer_1400_);
v___f_1406_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___boxed), 10, 7);
lean_closure_set(v___f_1406_, 0, v_pendingProducer_1395_);
lean_closure_set(v___f_1406_, 1, v_pendingConsumer_1396_);
lean_closure_set(v___f_1406_, 2, v_interestWaiter_1402_);
lean_closure_set(v___f_1406_, 3, v_ended_1397_);
lean_closure_set(v___f_1406_, 4, v_knownSize_1398_);
lean_closure_set(v___f_1406_, 5, v_pendingIncomplete_1399_);
lean_closure_set(v___f_1406_, 6, v___x_1405_);
if (lean_obj_tag(v_closedWaiter_1401_) == 0)
{
lean_object* v___f_1407_; lean_object* v___x_1408_; uint8_t v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; 
lean_inc(v___y_1403_);
v___f_1407_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1407_, 0, v___f_1406_);
lean_closure_set(v___f_1407_, 1, v___y_1403_);
v___x_1408_ = lean_unsigned_to_nat(0u);
v___x_1409_ = 0;
v___x_1410_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1410_, 0, v_closedWaiter_1401_);
v___x_1411_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1411_, 0, v___x_1410_);
v___x_1412_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1408_, v___x_1409_, v___x_1411_, v___f_1407_);
return v___x_1412_;
}
else
{
lean_object* v_val_1413_; lean_object* v_finished_1414_; lean_object* v___f_1415_; lean_object* v___f_1416_; lean_object* v___x_1417_; uint8_t v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; 
v_val_1413_ = lean_ctor_get(v_closedWaiter_1401_, 0);
v_finished_1414_ = lean_ctor_get(v_val_1413_, 0);
lean_inc(v_finished_1414_);
lean_inc(v___y_1403_);
v___f_1415_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1415_, 0, v___f_1406_);
lean_closure_set(v___f_1415_, 1, v___y_1403_);
lean_inc_ref(v___f_1415_);
v___f_1416_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__4___boxed), 5, 3);
lean_closure_set(v___f_1416_, 0, v_closedWaiter_1401_);
lean_closure_set(v___f_1416_, 1, v___f_1415_);
lean_closure_set(v___f_1416_, 2, v___f_1415_);
v___x_1417_ = lean_unsigned_to_nat(0u);
v___x_1418_ = 0;
v___x_1419_ = lean_st_ref_get(v_finished_1414_);
lean_dec(v_finished_1414_);
v___x_1420_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1420_, 0, v___x_1419_);
v___x_1421_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1421_, 0, v___x_1420_);
v___x_1422_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1417_, v___x_1418_, v___x_1421_, v___f_1416_);
return v___x_1422_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__2___boxed(lean_object* v_pendingProducer_1423_, lean_object* v_pendingConsumer_1424_, lean_object* v_ended_1425_, lean_object* v_knownSize_1426_, lean_object* v_pendingIncomplete_1427_, lean_object* v_closeAfterProducer_1428_, lean_object* v_closedWaiter_1429_, lean_object* v_interestWaiter_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_){
_start:
{
uint8_t v_closeAfterProducer_boxed_1433_; lean_object* v_res_1434_; 
v_closeAfterProducer_boxed_1433_ = lean_unbox(v_closeAfterProducer_1428_);
v_res_1434_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__2(v_pendingProducer_1423_, v_pendingConsumer_1424_, v_ended_1425_, v_knownSize_1426_, v_pendingIncomplete_1427_, v_closeAfterProducer_boxed_1433_, v_closedWaiter_1429_, v_interestWaiter_1430_, v___y_1431_);
lean_dec(v___y_1431_);
return v_res_1434_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__3(lean_object* v___f_1435_, lean_object* v___y_1436_, lean_object* v_x_1437_){
_start:
{
if (lean_obj_tag(v_x_1437_) == 0)
{
lean_object* v_a_1439_; lean_object* v___x_1441_; uint8_t v_isShared_1442_; uint8_t v_isSharedCheck_1447_; 
lean_dec_ref(v___f_1435_);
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
lean_object* v_a_1448_; lean_object* v___x_1449_; 
v_a_1448_ = lean_ctor_get(v_x_1437_, 0);
lean_inc(v_a_1448_);
lean_dec_ref_known(v_x_1437_, 1);
lean_inc(v___y_1436_);
v___x_1449_ = lean_apply_3(v___f_1435_, v_a_1448_, v___y_1436_, lean_box(0));
return v___x_1449_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__3___boxed(lean_object* v___f_1450_, lean_object* v___y_1451_, lean_object* v_x_1452_, lean_object* v___y_1453_){
_start:
{
lean_object* v_res_1454_; 
v_res_1454_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__3(v___f_1450_, v___y_1451_, v_x_1452_);
lean_dec(v___y_1451_);
return v_res_1454_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__7(lean_object* v_interestWaiter_1459_, lean_object* v___f_1460_, lean_object* v___f_1461_, lean_object* v_x_1462_){
_start:
{
if (lean_obj_tag(v_x_1462_) == 0)
{
lean_object* v_a_1464_; lean_object* v___x_1466_; uint8_t v_isShared_1467_; uint8_t v_isSharedCheck_1472_; 
lean_dec_ref(v___f_1461_);
lean_dec_ref(v___f_1460_);
lean_dec(v_interestWaiter_1459_);
v_a_1464_ = lean_ctor_get(v_x_1462_, 0);
v_isSharedCheck_1472_ = !lean_is_exclusive(v_x_1462_);
if (v_isSharedCheck_1472_ == 0)
{
v___x_1466_ = v_x_1462_;
v_isShared_1467_ = v_isSharedCheck_1472_;
goto v_resetjp_1465_;
}
else
{
lean_inc(v_a_1464_);
lean_dec(v_x_1462_);
v___x_1466_ = lean_box(0);
v_isShared_1467_ = v_isSharedCheck_1472_;
goto v_resetjp_1465_;
}
v_resetjp_1465_:
{
lean_object* v___x_1469_; 
if (v_isShared_1467_ == 0)
{
v___x_1469_ = v___x_1466_;
goto v_reusejp_1468_;
}
else
{
lean_object* v_reuseFailAlloc_1471_; 
v_reuseFailAlloc_1471_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1471_, 0, v_a_1464_);
v___x_1469_ = v_reuseFailAlloc_1471_;
goto v_reusejp_1468_;
}
v_reusejp_1468_:
{
lean_object* v___x_1470_; 
v___x_1470_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1470_, 0, v___x_1469_);
return v___x_1470_;
}
}
}
else
{
lean_object* v_a_1473_; lean_object* v___x_1475_; uint8_t v_isShared_1476_; uint8_t v_isSharedCheck_1489_; 
v_a_1473_ = lean_ctor_get(v_x_1462_, 0);
v_isSharedCheck_1489_ = !lean_is_exclusive(v_x_1462_);
if (v_isSharedCheck_1489_ == 0)
{
v___x_1475_ = v_x_1462_;
v_isShared_1476_ = v_isSharedCheck_1489_;
goto v_resetjp_1474_;
}
else
{
lean_inc(v_a_1473_);
lean_dec(v_x_1462_);
v___x_1475_ = lean_box(0);
v_isShared_1476_ = v_isSharedCheck_1489_;
goto v_resetjp_1474_;
}
v_resetjp_1474_:
{
uint8_t v___x_1477_; 
v___x_1477_ = lean_unbox(v_a_1473_);
if (v___x_1477_ == 0)
{
lean_object* v___x_1478_; lean_object* v___x_1480_; 
lean_dec_ref(v___f_1461_);
v___x_1478_ = lean_unsigned_to_nat(0u);
if (v_isShared_1476_ == 0)
{
lean_ctor_set(v___x_1475_, 0, v_interestWaiter_1459_);
v___x_1480_ = v___x_1475_;
goto v_reusejp_1479_;
}
else
{
lean_object* v_reuseFailAlloc_1484_; 
v_reuseFailAlloc_1484_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1484_, 0, v_interestWaiter_1459_);
v___x_1480_ = v_reuseFailAlloc_1484_;
goto v_reusejp_1479_;
}
v_reusejp_1479_:
{
lean_object* v___x_1481_; uint8_t v___x_1482_; lean_object* v___x_1483_; 
v___x_1481_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1481_, 0, v___x_1480_);
v___x_1482_ = lean_unbox(v_a_1473_);
lean_dec(v_a_1473_);
v___x_1483_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1478_, v___x_1482_, v___x_1481_, v___f_1460_);
return v___x_1483_;
}
}
else
{
lean_object* v___x_1485_; uint8_t v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; 
lean_del_object(v___x_1475_);
lean_dec(v_a_1473_);
lean_dec_ref(v___f_1460_);
lean_dec(v_interestWaiter_1459_);
v___x_1485_ = lean_unsigned_to_nat(0u);
v___x_1486_ = 0;
v___x_1487_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__7___closed__1));
v___x_1488_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1485_, v___x_1486_, v___x_1487_, v___f_1461_);
return v___x_1488_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__7___boxed(lean_object* v_interestWaiter_1490_, lean_object* v___f_1491_, lean_object* v___f_1492_, lean_object* v_x_1493_, lean_object* v___y_1494_){
_start:
{
lean_object* v_res_1495_; 
v_res_1495_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__7(v_interestWaiter_1490_, v___f_1491_, v___f_1492_, v_x_1493_);
return v_res_1495_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__5(lean_object* v_pendingProducer_1496_, lean_object* v_ended_1497_, lean_object* v_knownSize_1498_, lean_object* v_pendingIncomplete_1499_, uint8_t v_closeAfterProducer_1500_, lean_object* v_closedWaiter_1501_, lean_object* v_interestWaiter_1502_, lean_object* v_pendingConsumer_1503_, lean_object* v___y_1504_){
_start:
{
lean_object* v___x_1506_; lean_object* v___f_1507_; 
v___x_1506_ = lean_box(v_closeAfterProducer_1500_);
v___f_1507_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__2___boxed), 10, 7);
lean_closure_set(v___f_1507_, 0, v_pendingProducer_1496_);
lean_closure_set(v___f_1507_, 1, v_pendingConsumer_1503_);
lean_closure_set(v___f_1507_, 2, v_ended_1497_);
lean_closure_set(v___f_1507_, 3, v_knownSize_1498_);
lean_closure_set(v___f_1507_, 4, v_pendingIncomplete_1499_);
lean_closure_set(v___f_1507_, 5, v___x_1506_);
lean_closure_set(v___f_1507_, 6, v_closedWaiter_1501_);
if (lean_obj_tag(v_interestWaiter_1502_) == 0)
{
lean_object* v___f_1508_; lean_object* v___x_1509_; uint8_t v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; 
lean_inc(v___y_1504_);
v___f_1508_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__3___boxed), 4, 2);
lean_closure_set(v___f_1508_, 0, v___f_1507_);
lean_closure_set(v___f_1508_, 1, v___y_1504_);
v___x_1509_ = lean_unsigned_to_nat(0u);
v___x_1510_ = 0;
v___x_1511_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1511_, 0, v_interestWaiter_1502_);
v___x_1512_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1512_, 0, v___x_1511_);
v___x_1513_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1509_, v___x_1510_, v___x_1512_, v___f_1508_);
return v___x_1513_;
}
else
{
lean_object* v_val_1514_; lean_object* v_finished_1515_; lean_object* v___f_1516_; lean_object* v___f_1517_; lean_object* v___x_1518_; uint8_t v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; 
v_val_1514_ = lean_ctor_get(v_interestWaiter_1502_, 0);
v_finished_1515_ = lean_ctor_get(v_val_1514_, 0);
lean_inc(v_finished_1515_);
lean_inc(v___y_1504_);
v___f_1516_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__3___boxed), 4, 2);
lean_closure_set(v___f_1516_, 0, v___f_1507_);
lean_closure_set(v___f_1516_, 1, v___y_1504_);
lean_inc_ref(v___f_1516_);
v___f_1517_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__7___boxed), 5, 3);
lean_closure_set(v___f_1517_, 0, v_interestWaiter_1502_);
lean_closure_set(v___f_1517_, 1, v___f_1516_);
lean_closure_set(v___f_1517_, 2, v___f_1516_);
v___x_1518_ = lean_unsigned_to_nat(0u);
v___x_1519_ = 0;
v___x_1520_ = lean_st_ref_get(v_finished_1515_);
lean_dec(v_finished_1515_);
v___x_1521_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1521_, 0, v___x_1520_);
v___x_1522_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1522_, 0, v___x_1521_);
v___x_1523_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1518_, v___x_1519_, v___x_1522_, v___f_1517_);
return v___x_1523_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__5___boxed(lean_object* v_pendingProducer_1524_, lean_object* v_ended_1525_, lean_object* v_knownSize_1526_, lean_object* v_pendingIncomplete_1527_, lean_object* v_closeAfterProducer_1528_, lean_object* v_closedWaiter_1529_, lean_object* v_interestWaiter_1530_, lean_object* v_pendingConsumer_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_){
_start:
{
uint8_t v_closeAfterProducer_boxed_1534_; lean_object* v_res_1535_; 
v_closeAfterProducer_boxed_1534_ = lean_unbox(v_closeAfterProducer_1528_);
v_res_1535_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__5(v_pendingProducer_1524_, v_ended_1525_, v_knownSize_1526_, v_pendingIncomplete_1527_, v_closeAfterProducer_boxed_1534_, v_closedWaiter_1529_, v_interestWaiter_1530_, v_pendingConsumer_1531_, v___y_1532_);
lean_dec(v___y_1532_);
return v_res_1535_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__6(lean_object* v___f_1536_, lean_object* v___y_1537_, lean_object* v_x_1538_){
_start:
{
if (lean_obj_tag(v_x_1538_) == 0)
{
lean_object* v_a_1540_; lean_object* v___x_1542_; uint8_t v_isShared_1543_; uint8_t v_isSharedCheck_1548_; 
lean_dec_ref(v___f_1536_);
v_a_1540_ = lean_ctor_get(v_x_1538_, 0);
v_isSharedCheck_1548_ = !lean_is_exclusive(v_x_1538_);
if (v_isSharedCheck_1548_ == 0)
{
v___x_1542_ = v_x_1538_;
v_isShared_1543_ = v_isSharedCheck_1548_;
goto v_resetjp_1541_;
}
else
{
lean_inc(v_a_1540_);
lean_dec(v_x_1538_);
v___x_1542_ = lean_box(0);
v_isShared_1543_ = v_isSharedCheck_1548_;
goto v_resetjp_1541_;
}
v_resetjp_1541_:
{
lean_object* v___x_1545_; 
if (v_isShared_1543_ == 0)
{
v___x_1545_ = v___x_1542_;
goto v_reusejp_1544_;
}
else
{
lean_object* v_reuseFailAlloc_1547_; 
v_reuseFailAlloc_1547_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1547_, 0, v_a_1540_);
v___x_1545_ = v_reuseFailAlloc_1547_;
goto v_reusejp_1544_;
}
v_reusejp_1544_:
{
lean_object* v___x_1546_; 
v___x_1546_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1546_, 0, v___x_1545_);
return v___x_1546_;
}
}
}
else
{
lean_object* v_a_1549_; lean_object* v___x_1550_; 
v_a_1549_ = lean_ctor_get(v_x_1538_, 0);
lean_inc(v_a_1549_);
lean_dec_ref_known(v_x_1538_, 1);
lean_inc(v___y_1537_);
v___x_1550_ = lean_apply_3(v___f_1536_, v_a_1549_, v___y_1537_, lean_box(0));
return v___x_1550_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__6___boxed(lean_object* v___f_1551_, lean_object* v___y_1552_, lean_object* v_x_1553_, lean_object* v___y_1554_){
_start:
{
lean_object* v_res_1555_; 
v_res_1555_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__6(v___f_1551_, v___y_1552_, v_x_1553_);
lean_dec(v___y_1552_);
return v_res_1555_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__8(lean_object* v___f_1556_, lean_object* v_a_1557_, lean_object* v_x_1558_){
_start:
{
if (lean_obj_tag(v_x_1558_) == 0)
{
lean_object* v_a_1560_; lean_object* v___x_1562_; uint8_t v_isShared_1563_; uint8_t v_isSharedCheck_1568_; 
lean_dec_ref(v___f_1556_);
v_a_1560_ = lean_ctor_get(v_x_1558_, 0);
v_isSharedCheck_1568_ = !lean_is_exclusive(v_x_1558_);
if (v_isSharedCheck_1568_ == 0)
{
v___x_1562_ = v_x_1558_;
v_isShared_1563_ = v_isSharedCheck_1568_;
goto v_resetjp_1561_;
}
else
{
lean_inc(v_a_1560_);
lean_dec(v_x_1558_);
v___x_1562_ = lean_box(0);
v_isShared_1563_ = v_isSharedCheck_1568_;
goto v_resetjp_1561_;
}
v_resetjp_1561_:
{
lean_object* v___x_1565_; 
if (v_isShared_1563_ == 0)
{
v___x_1565_ = v___x_1562_;
goto v_reusejp_1564_;
}
else
{
lean_object* v_reuseFailAlloc_1567_; 
v_reuseFailAlloc_1567_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1567_, 0, v_a_1560_);
v___x_1565_ = v_reuseFailAlloc_1567_;
goto v_reusejp_1564_;
}
v_reusejp_1564_:
{
lean_object* v___x_1566_; 
v___x_1566_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1566_, 0, v___x_1565_);
return v___x_1566_;
}
}
}
else
{
lean_object* v_a_1569_; lean_object* v___x_1570_; 
v_a_1569_ = lean_ctor_get(v_x_1558_, 0);
lean_inc(v_a_1569_);
lean_dec_ref_known(v_x_1558_, 1);
lean_inc(v_a_1557_);
v___x_1570_ = lean_apply_3(v___f_1556_, v_a_1569_, v_a_1557_, lean_box(0));
return v___x_1570_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__8___boxed(lean_object* v___f_1571_, lean_object* v_a_1572_, lean_object* v_x_1573_, lean_object* v___y_1574_){
_start:
{
lean_object* v_res_1575_; 
v_res_1575_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__8(v___f_1571_, v_a_1572_, v_x_1573_);
lean_dec(v_a_1572_);
return v_res_1575_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__10(lean_object* v_pendingConsumer_1580_, lean_object* v___f_1581_, lean_object* v___f_1582_, lean_object* v_x_1583_){
_start:
{
if (lean_obj_tag(v_x_1583_) == 0)
{
lean_object* v_a_1585_; lean_object* v___x_1587_; uint8_t v_isShared_1588_; uint8_t v_isSharedCheck_1593_; 
lean_dec_ref(v___f_1582_);
lean_dec_ref(v___f_1581_);
lean_dec(v_pendingConsumer_1580_);
v_a_1585_ = lean_ctor_get(v_x_1583_, 0);
v_isSharedCheck_1593_ = !lean_is_exclusive(v_x_1583_);
if (v_isSharedCheck_1593_ == 0)
{
v___x_1587_ = v_x_1583_;
v_isShared_1588_ = v_isSharedCheck_1593_;
goto v_resetjp_1586_;
}
else
{
lean_inc(v_a_1585_);
lean_dec(v_x_1583_);
v___x_1587_ = lean_box(0);
v_isShared_1588_ = v_isSharedCheck_1593_;
goto v_resetjp_1586_;
}
v_resetjp_1586_:
{
lean_object* v___x_1590_; 
if (v_isShared_1588_ == 0)
{
v___x_1590_ = v___x_1587_;
goto v_reusejp_1589_;
}
else
{
lean_object* v_reuseFailAlloc_1592_; 
v_reuseFailAlloc_1592_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1592_, 0, v_a_1585_);
v___x_1590_ = v_reuseFailAlloc_1592_;
goto v_reusejp_1589_;
}
v_reusejp_1589_:
{
lean_object* v___x_1591_; 
v___x_1591_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1591_, 0, v___x_1590_);
return v___x_1591_;
}
}
}
else
{
lean_object* v_a_1594_; lean_object* v___x_1596_; uint8_t v_isShared_1597_; uint8_t v_isSharedCheck_1610_; 
v_a_1594_ = lean_ctor_get(v_x_1583_, 0);
v_isSharedCheck_1610_ = !lean_is_exclusive(v_x_1583_);
if (v_isSharedCheck_1610_ == 0)
{
v___x_1596_ = v_x_1583_;
v_isShared_1597_ = v_isSharedCheck_1610_;
goto v_resetjp_1595_;
}
else
{
lean_inc(v_a_1594_);
lean_dec(v_x_1583_);
v___x_1596_ = lean_box(0);
v_isShared_1597_ = v_isSharedCheck_1610_;
goto v_resetjp_1595_;
}
v_resetjp_1595_:
{
uint8_t v___x_1598_; 
v___x_1598_ = lean_unbox(v_a_1594_);
if (v___x_1598_ == 0)
{
lean_object* v___x_1599_; lean_object* v___x_1601_; 
lean_dec_ref(v___f_1582_);
v___x_1599_ = lean_unsigned_to_nat(0u);
if (v_isShared_1597_ == 0)
{
lean_ctor_set(v___x_1596_, 0, v_pendingConsumer_1580_);
v___x_1601_ = v___x_1596_;
goto v_reusejp_1600_;
}
else
{
lean_object* v_reuseFailAlloc_1605_; 
v_reuseFailAlloc_1605_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1605_, 0, v_pendingConsumer_1580_);
v___x_1601_ = v_reuseFailAlloc_1605_;
goto v_reusejp_1600_;
}
v_reusejp_1600_:
{
lean_object* v___x_1602_; uint8_t v___x_1603_; lean_object* v___x_1604_; 
v___x_1602_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1602_, 0, v___x_1601_);
v___x_1603_ = lean_unbox(v_a_1594_);
lean_dec(v_a_1594_);
v___x_1604_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1599_, v___x_1603_, v___x_1602_, v___f_1581_);
return v___x_1604_;
}
}
else
{
lean_object* v___x_1606_; uint8_t v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; 
lean_del_object(v___x_1596_);
lean_dec(v_a_1594_);
lean_dec_ref(v___f_1581_);
lean_dec(v_pendingConsumer_1580_);
v___x_1606_ = lean_unsigned_to_nat(0u);
v___x_1607_ = 0;
v___x_1608_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__10___closed__1));
v___x_1609_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1606_, v___x_1607_, v___x_1608_, v___f_1582_);
return v___x_1609_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__10___boxed(lean_object* v_pendingConsumer_1611_, lean_object* v___f_1612_, lean_object* v___f_1613_, lean_object* v_x_1614_, lean_object* v___y_1615_){
_start:
{
lean_object* v_res_1616_; 
v_res_1616_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__10(v_pendingConsumer_1611_, v___f_1612_, v___f_1613_, v_x_1614_);
return v_res_1616_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__9(lean_object* v_a_1617_, lean_object* v_x_1618_){
_start:
{
if (lean_obj_tag(v_x_1618_) == 0)
{
lean_object* v_a_1620_; lean_object* v___x_1622_; uint8_t v_isShared_1623_; uint8_t v_isSharedCheck_1628_; 
v_a_1620_ = lean_ctor_get(v_x_1618_, 0);
v_isSharedCheck_1628_ = !lean_is_exclusive(v_x_1618_);
if (v_isSharedCheck_1628_ == 0)
{
v___x_1622_ = v_x_1618_;
v_isShared_1623_ = v_isSharedCheck_1628_;
goto v_resetjp_1621_;
}
else
{
lean_inc(v_a_1620_);
lean_dec(v_x_1618_);
v___x_1622_ = lean_box(0);
v_isShared_1623_ = v_isSharedCheck_1628_;
goto v_resetjp_1621_;
}
v_resetjp_1621_:
{
lean_object* v___x_1625_; 
if (v_isShared_1623_ == 0)
{
v___x_1625_ = v___x_1622_;
goto v_reusejp_1624_;
}
else
{
lean_object* v_reuseFailAlloc_1627_; 
v_reuseFailAlloc_1627_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1627_, 0, v_a_1620_);
v___x_1625_ = v_reuseFailAlloc_1627_;
goto v_reusejp_1624_;
}
v_reusejp_1624_:
{
lean_object* v___x_1626_; 
v___x_1626_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1626_, 0, v___x_1625_);
return v___x_1626_;
}
}
}
else
{
lean_object* v_a_1629_; lean_object* v___x_1631_; uint8_t v_isShared_1632_; uint8_t v_isSharedCheck_1670_; 
v_a_1629_ = lean_ctor_get(v_x_1618_, 0);
v_isSharedCheck_1670_ = !lean_is_exclusive(v_x_1618_);
if (v_isSharedCheck_1670_ == 0)
{
v___x_1631_ = v_x_1618_;
v_isShared_1632_ = v_isSharedCheck_1670_;
goto v_resetjp_1630_;
}
else
{
lean_inc(v_a_1629_);
lean_dec(v_x_1618_);
v___x_1631_ = lean_box(0);
v_isShared_1632_ = v_isSharedCheck_1670_;
goto v_resetjp_1630_;
}
v_resetjp_1630_:
{
lean_object* v_pendingProducer_1633_; lean_object* v_pendingConsumer_1634_; lean_object* v_interestWaiter_1635_; lean_object* v_closedWaiter_1636_; lean_object* v_ended_1637_; lean_object* v_knownSize_1638_; lean_object* v_pendingIncomplete_1639_; uint8_t v_closeAfterProducer_1640_; lean_object* v___x_1641_; lean_object* v___f_1642_; lean_object* v___y_1644_; 
v_pendingProducer_1633_ = lean_ctor_get(v_a_1629_, 0);
lean_inc(v_pendingProducer_1633_);
v_pendingConsumer_1634_ = lean_ctor_get(v_a_1629_, 1);
lean_inc(v_pendingConsumer_1634_);
v_interestWaiter_1635_ = lean_ctor_get(v_a_1629_, 2);
lean_inc(v_interestWaiter_1635_);
v_closedWaiter_1636_ = lean_ctor_get(v_a_1629_, 3);
lean_inc(v_closedWaiter_1636_);
v_ended_1637_ = lean_ctor_get(v_a_1629_, 4);
lean_inc(v_ended_1637_);
v_knownSize_1638_ = lean_ctor_get(v_a_1629_, 5);
lean_inc(v_knownSize_1638_);
v_pendingIncomplete_1639_ = lean_ctor_get(v_a_1629_, 6);
lean_inc(v_pendingIncomplete_1639_);
v_closeAfterProducer_1640_ = lean_ctor_get_uint8(v_a_1629_, sizeof(void*)*7);
lean_dec(v_a_1629_);
v___x_1641_ = lean_box(v_closeAfterProducer_1640_);
v___f_1642_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__5___boxed), 10, 7);
lean_closure_set(v___f_1642_, 0, v_pendingProducer_1633_);
lean_closure_set(v___f_1642_, 1, v_ended_1637_);
lean_closure_set(v___f_1642_, 2, v_knownSize_1638_);
lean_closure_set(v___f_1642_, 3, v_pendingIncomplete_1639_);
lean_closure_set(v___f_1642_, 4, v___x_1641_);
lean_closure_set(v___f_1642_, 5, v_closedWaiter_1636_);
lean_closure_set(v___f_1642_, 6, v_interestWaiter_1635_);
if (lean_obj_tag(v_pendingConsumer_1634_) == 0)
{
v___y_1644_ = v_a_1617_;
goto v___jp_1643_;
}
else
{
lean_object* v_val_1653_; 
v_val_1653_ = lean_ctor_get(v_pendingConsumer_1634_, 0);
lean_inc(v_val_1653_);
if (lean_obj_tag(v_val_1653_) == 0)
{
lean_dec_ref_known(v_val_1653_, 1);
v___y_1644_ = v_a_1617_;
goto v___jp_1643_;
}
else
{
lean_object* v_finished_1654_; lean_object* v___x_1656_; uint8_t v_isShared_1657_; uint8_t v_isSharedCheck_1669_; 
lean_del_object(v___x_1631_);
v_finished_1654_ = lean_ctor_get(v_val_1653_, 0);
v_isSharedCheck_1669_ = !lean_is_exclusive(v_val_1653_);
if (v_isSharedCheck_1669_ == 0)
{
v___x_1656_ = v_val_1653_;
v_isShared_1657_ = v_isSharedCheck_1669_;
goto v_resetjp_1655_;
}
else
{
lean_inc(v_finished_1654_);
lean_dec(v_val_1653_);
v___x_1656_ = lean_box(0);
v_isShared_1657_ = v_isSharedCheck_1669_;
goto v_resetjp_1655_;
}
v_resetjp_1655_:
{
lean_object* v_finished_1658_; lean_object* v___f_1659_; lean_object* v___f_1660_; lean_object* v___x_1661_; uint8_t v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1665_; 
v_finished_1658_ = lean_ctor_get(v_finished_1654_, 0);
lean_inc(v_finished_1658_);
lean_dec_ref(v_finished_1654_);
lean_inc(v_a_1617_);
v___f_1659_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__8___boxed), 4, 2);
lean_closure_set(v___f_1659_, 0, v___f_1642_);
lean_closure_set(v___f_1659_, 1, v_a_1617_);
lean_inc_ref(v___f_1659_);
v___f_1660_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__10___boxed), 5, 3);
lean_closure_set(v___f_1660_, 0, v_pendingConsumer_1634_);
lean_closure_set(v___f_1660_, 1, v___f_1659_);
lean_closure_set(v___f_1660_, 2, v___f_1659_);
v___x_1661_ = lean_unsigned_to_nat(0u);
v___x_1662_ = 0;
v___x_1663_ = lean_st_ref_get(v_finished_1658_);
lean_dec(v_finished_1658_);
if (v_isShared_1657_ == 0)
{
lean_ctor_set(v___x_1656_, 0, v___x_1663_);
v___x_1665_ = v___x_1656_;
goto v_reusejp_1664_;
}
else
{
lean_object* v_reuseFailAlloc_1668_; 
v_reuseFailAlloc_1668_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1668_, 0, v___x_1663_);
v___x_1665_ = v_reuseFailAlloc_1668_;
goto v_reusejp_1664_;
}
v_reusejp_1664_:
{
lean_object* v___x_1666_; lean_object* v___x_1667_; 
v___x_1666_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1666_, 0, v___x_1665_);
v___x_1667_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1661_, v___x_1662_, v___x_1666_, v___f_1660_);
return v___x_1667_;
}
}
}
}
v___jp_1643_:
{
lean_object* v___f_1645_; lean_object* v___x_1646_; uint8_t v___x_1647_; lean_object* v___x_1649_; 
lean_inc(v___y_1644_);
v___f_1645_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__6___boxed), 4, 2);
lean_closure_set(v___f_1645_, 0, v___f_1642_);
lean_closure_set(v___f_1645_, 1, v___y_1644_);
v___x_1646_ = lean_unsigned_to_nat(0u);
v___x_1647_ = 0;
if (v_isShared_1632_ == 0)
{
lean_ctor_set(v___x_1631_, 0, v_pendingConsumer_1634_);
v___x_1649_ = v___x_1631_;
goto v_reusejp_1648_;
}
else
{
lean_object* v_reuseFailAlloc_1652_; 
v_reuseFailAlloc_1652_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1652_, 0, v_pendingConsumer_1634_);
v___x_1649_ = v_reuseFailAlloc_1652_;
goto v_reusejp_1648_;
}
v_reusejp_1648_:
{
lean_object* v___x_1650_; lean_object* v___x_1651_; 
v___x_1650_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1650_, 0, v___x_1649_);
v___x_1651_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1646_, v___x_1647_, v___x_1650_, v___f_1645_);
return v___x_1651_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__9___boxed(lean_object* v_a_1671_, lean_object* v_x_1672_, lean_object* v___y_1673_){
_start:
{
lean_object* v_res_1674_; 
v_res_1674_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__9(v_a_1671_, v_x_1672_);
lean_dec(v_a_1671_);
return v_res_1674_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(lean_object* v_a_1675_){
_start:
{
lean_object* v___f_1677_; lean_object* v___x_1678_; uint8_t v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; 
lean_inc(v_a_1675_);
v___f_1677_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__9___boxed), 3, 1);
lean_closure_set(v___f_1677_, 0, v_a_1675_);
v___x_1678_ = lean_unsigned_to_nat(0u);
v___x_1679_ = 0;
v___x_1680_ = lean_st_ref_get(v_a_1675_);
v___x_1681_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1681_, 0, v___x_1680_);
v___x_1682_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1682_, 0, v___x_1681_);
v___x_1683_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1678_, v___x_1679_, v___x_1682_, v___f_1677_);
return v___x_1683_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___boxed(lean_object* v_a_1684_, lean_object* v___y_1685_){
_start:
{
lean_object* v_res_1686_; 
v_res_1686_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v_a_1684_);
lean_dec(v_a_1684_);
return v_res_1686_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__0(lean_object* v___y_1687_){
_start:
{
if (lean_obj_tag(v___y_1687_) == 0)
{
lean_object* v_a_1688_; lean_object* v___x_1690_; uint8_t v_isShared_1691_; uint8_t v_isSharedCheck_1695_; 
v_a_1688_ = lean_ctor_get(v___y_1687_, 0);
v_isSharedCheck_1695_ = !lean_is_exclusive(v___y_1687_);
if (v_isSharedCheck_1695_ == 0)
{
v___x_1690_ = v___y_1687_;
v_isShared_1691_ = v_isSharedCheck_1695_;
goto v_resetjp_1689_;
}
else
{
lean_inc(v_a_1688_);
lean_dec(v___y_1687_);
v___x_1690_ = lean_box(0);
v_isShared_1691_ = v_isSharedCheck_1695_;
goto v_resetjp_1689_;
}
v_resetjp_1689_:
{
lean_object* v___x_1693_; 
if (v_isShared_1691_ == 0)
{
v___x_1693_ = v___x_1690_;
goto v_reusejp_1692_;
}
else
{
lean_object* v_reuseFailAlloc_1694_; 
v_reuseFailAlloc_1694_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1694_, 0, v_a_1688_);
v___x_1693_ = v_reuseFailAlloc_1694_;
goto v_reusejp_1692_;
}
v_reusejp_1692_:
{
return v___x_1693_;
}
}
}
else
{
lean_object* v_a_1696_; lean_object* v___x_1698_; uint8_t v_isShared_1699_; uint8_t v_isSharedCheck_1704_; 
v_a_1696_ = lean_ctor_get(v___y_1687_, 0);
v_isSharedCheck_1704_ = !lean_is_exclusive(v___y_1687_);
if (v_isSharedCheck_1704_ == 0)
{
v___x_1698_ = v___y_1687_;
v_isShared_1699_ = v_isSharedCheck_1704_;
goto v_resetjp_1697_;
}
else
{
lean_inc(v_a_1696_);
lean_dec(v___y_1687_);
v___x_1698_ = lean_box(0);
v_isShared_1699_ = v_isSharedCheck_1704_;
goto v_resetjp_1697_;
}
v_resetjp_1697_:
{
lean_object* v_fst_1700_; lean_object* v___x_1702_; 
v_fst_1700_ = lean_ctor_get(v_a_1696_, 0);
lean_inc(v_fst_1700_);
lean_dec(v_a_1696_);
if (v_isShared_1699_ == 0)
{
lean_ctor_set(v___x_1698_, 0, v_fst_1700_);
v___x_1702_ = v___x_1698_;
goto v_reusejp_1701_;
}
else
{
lean_object* v_reuseFailAlloc_1703_; 
v_reuseFailAlloc_1703_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1703_, 0, v_fst_1700_);
v___x_1702_ = v_reuseFailAlloc_1703_;
goto v_reusejp_1701_;
}
v_reusejp_1701_:
{
return v___x_1702_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__1(lean_object* v_mutex_1705_, lean_object* v_x_1706_){
_start:
{
lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; 
v___x_1708_ = lean_io_basemutex_unlock(v_mutex_1705_);
v___x_1709_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1709_, 0, v___x_1708_);
v___x_1710_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1710_, 0, v___x_1709_);
return v___x_1710_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__1___boxed(lean_object* v_mutex_1711_, lean_object* v_x_1712_, lean_object* v___y_1713_){
_start:
{
lean_object* v_res_1714_; 
v_res_1714_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__1(v_mutex_1711_, v_x_1712_);
lean_dec(v_x_1712_);
lean_dec(v_mutex_1711_);
return v_res_1714_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__2(lean_object* v_k_1715_, lean_object* v_ref_1716_, lean_object* v_x_1717_){
_start:
{
if (lean_obj_tag(v_x_1717_) == 0)
{
lean_object* v_a_1719_; lean_object* v___x_1721_; uint8_t v_isShared_1722_; uint8_t v_isSharedCheck_1727_; 
lean_dec(v_ref_1716_);
lean_dec_ref(v_k_1715_);
v_a_1719_ = lean_ctor_get(v_x_1717_, 0);
v_isSharedCheck_1727_ = !lean_is_exclusive(v_x_1717_);
if (v_isSharedCheck_1727_ == 0)
{
v___x_1721_ = v_x_1717_;
v_isShared_1722_ = v_isSharedCheck_1727_;
goto v_resetjp_1720_;
}
else
{
lean_inc(v_a_1719_);
lean_dec(v_x_1717_);
v___x_1721_ = lean_box(0);
v_isShared_1722_ = v_isSharedCheck_1727_;
goto v_resetjp_1720_;
}
v_resetjp_1720_:
{
lean_object* v___x_1724_; 
if (v_isShared_1722_ == 0)
{
v___x_1724_ = v___x_1721_;
goto v_reusejp_1723_;
}
else
{
lean_object* v_reuseFailAlloc_1726_; 
v_reuseFailAlloc_1726_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1726_, 0, v_a_1719_);
v___x_1724_ = v_reuseFailAlloc_1726_;
goto v_reusejp_1723_;
}
v_reusejp_1723_:
{
lean_object* v___x_1725_; 
v___x_1725_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1725_, 0, v___x_1724_);
return v___x_1725_;
}
}
}
else
{
lean_object* v___x_1728_; 
lean_dec_ref_known(v_x_1717_, 1);
v___x_1728_ = lean_apply_2(v_k_1715_, v_ref_1716_, lean_box(0));
return v___x_1728_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__2___boxed(lean_object* v_k_1729_, lean_object* v_ref_1730_, lean_object* v_x_1731_, lean_object* v___y_1732_){
_start:
{
lean_object* v_res_1733_; 
v_res_1733_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__2(v_k_1729_, v_ref_1730_, v_x_1731_);
return v_res_1733_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__3(lean_object* v_mutex_1734_, lean_object* v___f_1735_){
_start:
{
lean_object* v___x_1737_; uint8_t v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; 
v___x_1737_ = lean_unsigned_to_nat(0u);
v___x_1738_ = 0;
v___x_1739_ = lean_io_basemutex_lock(v_mutex_1734_);
v___x_1740_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1740_, 0, v___x_1739_);
v___x_1741_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1741_, 0, v___x_1740_);
v___x_1742_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1737_, v___x_1738_, v___x_1741_, v___f_1735_);
return v___x_1742_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__3___boxed(lean_object* v_mutex_1743_, lean_object* v___f_1744_, lean_object* v___y_1745_){
_start:
{
lean_object* v_res_1746_; 
v_res_1746_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__3(v_mutex_1743_, v___f_1744_);
lean_dec(v_mutex_1743_);
return v_res_1746_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(lean_object* v_mutex_1748_, lean_object* v_k_1749_){
_start:
{
lean_object* v_ref_1751_; lean_object* v_mutex_1752_; lean_object* v___f_1753_; lean_object* v___f_1754_; lean_object* v___f_1755_; lean_object* v___f_1756_; lean_object* v___x_1757_; uint8_t v___x_1758_; lean_object* v___x_1759_; lean_object* v___y_1761_; 
v_ref_1751_ = lean_ctor_get(v_mutex_1748_, 0);
lean_inc(v_ref_1751_);
v_mutex_1752_ = lean_ctor_get(v_mutex_1748_, 1);
lean_inc_n(v_mutex_1752_, 2);
lean_dec_ref(v_mutex_1748_);
v___f_1753_ = ((lean_object*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___closed__0));
v___f_1754_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_1754_, 0, v_mutex_1752_);
v___f_1755_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_1755_, 0, v_k_1749_);
lean_closure_set(v___f_1755_, 1, v_ref_1751_);
v___f_1756_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__3___boxed), 3, 2);
lean_closure_set(v___f_1756_, 0, v_mutex_1752_);
lean_closure_set(v___f_1756_, 1, v___f_1755_);
v___x_1757_ = lean_unsigned_to_nat(0u);
v___x_1758_ = 0;
v___x_1759_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___f_1756_, v___f_1754_, v___x_1757_, v___x_1758_);
if (lean_obj_tag(v___x_1759_) == 0)
{
lean_object* v_a_1763_; 
v_a_1763_ = lean_ctor_get(v___x_1759_, 0);
lean_inc(v_a_1763_);
lean_dec_ref_known(v___x_1759_, 1);
if (lean_obj_tag(v_a_1763_) == 0)
{
lean_object* v_a_1764_; lean_object* v___x_1766_; uint8_t v_isShared_1767_; uint8_t v_isSharedCheck_1771_; 
v_a_1764_ = lean_ctor_get(v_a_1763_, 0);
v_isSharedCheck_1771_ = !lean_is_exclusive(v_a_1763_);
if (v_isSharedCheck_1771_ == 0)
{
v___x_1766_ = v_a_1763_;
v_isShared_1767_ = v_isSharedCheck_1771_;
goto v_resetjp_1765_;
}
else
{
lean_inc(v_a_1764_);
lean_dec(v_a_1763_);
v___x_1766_ = lean_box(0);
v_isShared_1767_ = v_isSharedCheck_1771_;
goto v_resetjp_1765_;
}
v_resetjp_1765_:
{
lean_object* v___x_1769_; 
if (v_isShared_1767_ == 0)
{
v___x_1769_ = v___x_1766_;
goto v_reusejp_1768_;
}
else
{
lean_object* v_reuseFailAlloc_1770_; 
v_reuseFailAlloc_1770_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1770_, 0, v_a_1764_);
v___x_1769_ = v_reuseFailAlloc_1770_;
goto v_reusejp_1768_;
}
v_reusejp_1768_:
{
v___y_1761_ = v___x_1769_;
goto v___jp_1760_;
}
}
}
else
{
lean_object* v_a_1772_; lean_object* v___x_1774_; uint8_t v_isShared_1775_; uint8_t v_isSharedCheck_1780_; 
v_a_1772_ = lean_ctor_get(v_a_1763_, 0);
v_isSharedCheck_1780_ = !lean_is_exclusive(v_a_1763_);
if (v_isSharedCheck_1780_ == 0)
{
v___x_1774_ = v_a_1763_;
v_isShared_1775_ = v_isSharedCheck_1780_;
goto v_resetjp_1773_;
}
else
{
lean_inc(v_a_1772_);
lean_dec(v_a_1763_);
v___x_1774_ = lean_box(0);
v_isShared_1775_ = v_isSharedCheck_1780_;
goto v_resetjp_1773_;
}
v_resetjp_1773_:
{
lean_object* v_fst_1776_; lean_object* v___x_1778_; 
v_fst_1776_ = lean_ctor_get(v_a_1772_, 0);
lean_inc(v_fst_1776_);
lean_dec(v_a_1772_);
if (v_isShared_1775_ == 0)
{
lean_ctor_set(v___x_1774_, 0, v_fst_1776_);
v___x_1778_ = v___x_1774_;
goto v_reusejp_1777_;
}
else
{
lean_object* v_reuseFailAlloc_1779_; 
v_reuseFailAlloc_1779_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1779_, 0, v_fst_1776_);
v___x_1778_ = v_reuseFailAlloc_1779_;
goto v_reusejp_1777_;
}
v_reusejp_1777_:
{
v___y_1761_ = v___x_1778_;
goto v___jp_1760_;
}
}
}
}
else
{
lean_object* v_a_1781_; lean_object* v___x_1783_; uint8_t v_isShared_1784_; uint8_t v_isSharedCheck_1789_; 
v_a_1781_ = lean_ctor_get(v___x_1759_, 0);
v_isSharedCheck_1789_ = !lean_is_exclusive(v___x_1759_);
if (v_isSharedCheck_1789_ == 0)
{
v___x_1783_ = v___x_1759_;
v_isShared_1784_ = v_isSharedCheck_1789_;
goto v_resetjp_1782_;
}
else
{
lean_inc(v_a_1781_);
lean_dec(v___x_1759_);
v___x_1783_ = lean_box(0);
v_isShared_1784_ = v_isSharedCheck_1789_;
goto v_resetjp_1782_;
}
v_resetjp_1782_:
{
lean_object* v___x_1785_; lean_object* v___x_1787_; 
v___x_1785_ = lean_task_map(v___f_1753_, v_a_1781_, v___x_1757_, v___x_1758_);
if (v_isShared_1784_ == 0)
{
lean_ctor_set(v___x_1783_, 0, v___x_1785_);
v___x_1787_ = v___x_1783_;
goto v_reusejp_1786_;
}
else
{
lean_object* v_reuseFailAlloc_1788_; 
v_reuseFailAlloc_1788_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1788_, 0, v___x_1785_);
v___x_1787_ = v_reuseFailAlloc_1788_;
goto v_reusejp_1786_;
}
v_reusejp_1786_:
{
return v___x_1787_;
}
}
}
v___jp_1760_:
{
lean_object* v___x_1762_; 
v___x_1762_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1762_, 0, v___y_1761_);
return v___x_1762_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___boxed(lean_object* v_mutex_1790_, lean_object* v_k_1791_, lean_object* v___y_1792_){
_start:
{
lean_object* v_res_1793_; 
v_res_1793_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_mutex_1790_, v_k_1791_);
return v_res_1793_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2(lean_object* v_00_u03b1_1794_, lean_object* v_00_u03b2_1795_, lean_object* v_mutex_1796_, lean_object* v_k_1797_){
_start:
{
lean_object* v___x_1799_; 
v___x_1799_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_mutex_1796_, v_k_1797_);
return v___x_1799_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___boxed(lean_object* v_00_u03b1_1800_, lean_object* v_00_u03b2_1801_, lean_object* v_mutex_1802_, lean_object* v_k_1803_, lean_object* v___y_1804_){
_start:
{
lean_object* v_res_1805_; 
v_res_1805_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2(v_00_u03b1_1800_, v_00_u03b2_1801_, v_mutex_1802_, v_k_1803_);
return v_res_1805_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___lam__0(lean_object* v_x_1806_){
_start:
{
if (lean_obj_tag(v_x_1806_) == 0)
{
lean_object* v_a_1808_; lean_object* v___x_1810_; uint8_t v_isShared_1811_; uint8_t v_isSharedCheck_1816_; 
v_a_1808_ = lean_ctor_get(v_x_1806_, 0);
v_isSharedCheck_1816_ = !lean_is_exclusive(v_x_1806_);
if (v_isSharedCheck_1816_ == 0)
{
v___x_1810_ = v_x_1806_;
v_isShared_1811_ = v_isSharedCheck_1816_;
goto v_resetjp_1809_;
}
else
{
lean_inc(v_a_1808_);
lean_dec(v_x_1806_);
v___x_1810_ = lean_box(0);
v_isShared_1811_ = v_isSharedCheck_1816_;
goto v_resetjp_1809_;
}
v_resetjp_1809_:
{
lean_object* v___x_1813_; 
if (v_isShared_1811_ == 0)
{
v___x_1813_ = v___x_1810_;
goto v_reusejp_1812_;
}
else
{
lean_object* v_reuseFailAlloc_1815_; 
v_reuseFailAlloc_1815_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1815_, 0, v_a_1808_);
v___x_1813_ = v_reuseFailAlloc_1815_;
goto v_reusejp_1812_;
}
v_reusejp_1812_:
{
lean_object* v___x_1814_; 
v___x_1814_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1814_, 0, v___x_1813_);
return v___x_1814_;
}
}
}
else
{
lean_object* v_a_1817_; lean_object* v___x_1818_; 
v_a_1817_ = lean_ctor_get(v_x_1806_, 0);
lean_inc(v_a_1817_);
lean_dec_ref_known(v_x_1806_, 1);
v___x_1818_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1818_, 0, v_a_1817_);
return v___x_1818_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___lam__0___boxed(lean_object* v_x_1819_, lean_object* v___y_1820_){
_start:
{
lean_object* v_res_1821_; 
v_res_1821_ = l_Std_Http_Body_Stream_tryRecv___lam__0(v_x_1819_);
return v_res_1821_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__0(lean_object* v_x_1822_, lean_object* v_x_1823_){
_start:
{
if (lean_obj_tag(v_x_1823_) == 0)
{
lean_object* v_a_1828_; lean_object* v___x_1830_; uint8_t v_isShared_1831_; uint8_t v_isSharedCheck_1836_; 
lean_dec_ref(v_x_1822_);
v_a_1828_ = lean_ctor_get(v_x_1823_, 0);
v_isSharedCheck_1836_ = !lean_is_exclusive(v_x_1823_);
if (v_isSharedCheck_1836_ == 0)
{
v___x_1830_ = v_x_1823_;
v_isShared_1831_ = v_isSharedCheck_1836_;
goto v_resetjp_1829_;
}
else
{
lean_inc(v_a_1828_);
lean_dec(v_x_1823_);
v___x_1830_ = lean_box(0);
v_isShared_1831_ = v_isSharedCheck_1836_;
goto v_resetjp_1829_;
}
v_resetjp_1829_:
{
lean_object* v___x_1833_; 
if (v_isShared_1831_ == 0)
{
v___x_1833_ = v___x_1830_;
goto v_reusejp_1832_;
}
else
{
lean_object* v_reuseFailAlloc_1835_; 
v_reuseFailAlloc_1835_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1835_, 0, v_a_1828_);
v___x_1833_ = v_reuseFailAlloc_1835_;
goto v_reusejp_1832_;
}
v_reusejp_1832_:
{
lean_object* v___x_1834_; 
v___x_1834_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1834_, 0, v___x_1833_);
return v___x_1834_;
}
}
}
else
{
lean_object* v_a_1837_; lean_object* v___x_1839_; uint8_t v_isShared_1840_; uint8_t v_isSharedCheck_1861_; 
v_a_1837_ = lean_ctor_get(v_x_1823_, 0);
v_isSharedCheck_1861_ = !lean_is_exclusive(v_x_1823_);
if (v_isSharedCheck_1861_ == 0)
{
v___x_1839_ = v_x_1823_;
v_isShared_1840_ = v_isSharedCheck_1861_;
goto v_resetjp_1838_;
}
else
{
lean_inc(v_a_1837_);
lean_dec(v_x_1823_);
v___x_1839_ = lean_box(0);
v_isShared_1840_ = v_isSharedCheck_1861_;
goto v_resetjp_1838_;
}
v_resetjp_1838_:
{
lean_object* v_ended_1841_; 
v_ended_1841_ = lean_ctor_get(v_a_1837_, 4);
lean_inc(v_ended_1841_);
lean_dec(v_a_1837_);
if (lean_obj_tag(v_ended_1841_) == 0)
{
lean_del_object(v___x_1839_);
goto v___jp_1825_;
}
else
{
lean_object* v_val_1842_; lean_object* v___x_1844_; uint8_t v_isShared_1845_; uint8_t v_isSharedCheck_1860_; 
v_val_1842_ = lean_ctor_get(v_ended_1841_, 0);
v_isSharedCheck_1860_ = !lean_is_exclusive(v_ended_1841_);
if (v_isSharedCheck_1860_ == 0)
{
v___x_1844_ = v_ended_1841_;
v_isShared_1845_ = v_isSharedCheck_1860_;
goto v_resetjp_1843_;
}
else
{
lean_inc(v_val_1842_);
lean_dec(v_ended_1841_);
v___x_1844_ = lean_box(0);
v_isShared_1845_ = v_isSharedCheck_1860_;
goto v_resetjp_1843_;
}
v_resetjp_1843_:
{
if (lean_obj_tag(v_val_1842_) == 0)
{
lean_del_object(v___x_1844_);
lean_del_object(v___x_1839_);
goto v___jp_1825_;
}
else
{
lean_object* v_err_1846_; lean_object* v___x_1848_; uint8_t v_isShared_1849_; uint8_t v_isSharedCheck_1859_; 
lean_dec_ref(v_x_1822_);
v_err_1846_ = lean_ctor_get(v_val_1842_, 0);
v_isSharedCheck_1859_ = !lean_is_exclusive(v_val_1842_);
if (v_isSharedCheck_1859_ == 0)
{
v___x_1848_ = v_val_1842_;
v_isShared_1849_ = v_isSharedCheck_1859_;
goto v_resetjp_1847_;
}
else
{
lean_inc(v_err_1846_);
lean_dec(v_val_1842_);
v___x_1848_ = lean_box(0);
v_isShared_1849_ = v_isSharedCheck_1859_;
goto v_resetjp_1847_;
}
v_resetjp_1847_:
{
lean_object* v___x_1851_; 
if (v_isShared_1840_ == 0)
{
lean_ctor_set_tag(v___x_1839_, 0);
lean_ctor_set(v___x_1839_, 0, v_err_1846_);
v___x_1851_ = v___x_1839_;
goto v_reusejp_1850_;
}
else
{
lean_object* v_reuseFailAlloc_1858_; 
v_reuseFailAlloc_1858_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1858_, 0, v_err_1846_);
v___x_1851_ = v_reuseFailAlloc_1858_;
goto v_reusejp_1850_;
}
v_reusejp_1850_:
{
lean_object* v___x_1853_; 
if (v_isShared_1849_ == 0)
{
lean_ctor_set(v___x_1848_, 0, v___x_1851_);
v___x_1853_ = v___x_1848_;
goto v_reusejp_1852_;
}
else
{
lean_object* v_reuseFailAlloc_1857_; 
v_reuseFailAlloc_1857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1857_, 0, v___x_1851_);
v___x_1853_ = v_reuseFailAlloc_1857_;
goto v_reusejp_1852_;
}
v_reusejp_1852_:
{
lean_object* v___x_1855_; 
if (v_isShared_1845_ == 0)
{
lean_ctor_set_tag(v___x_1844_, 0);
lean_ctor_set(v___x_1844_, 0, v___x_1853_);
v___x_1855_ = v___x_1844_;
goto v_reusejp_1854_;
}
else
{
lean_object* v_reuseFailAlloc_1856_; 
v_reuseFailAlloc_1856_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1856_, 0, v___x_1853_);
v___x_1855_ = v_reuseFailAlloc_1856_;
goto v_reusejp_1854_;
}
v_reusejp_1854_:
{
return v___x_1855_;
}
}
}
}
}
}
}
}
}
v___jp_1825_:
{
lean_object* v___x_1826_; lean_object* v___x_1827_; 
v___x_1826_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1826_, 0, v_x_1822_);
v___x_1827_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1827_, 0, v___x_1826_);
return v___x_1827_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__0___boxed(lean_object* v_x_1862_, lean_object* v_x_1863_, lean_object* v___y_1864_){
_start:
{
lean_object* v_res_1865_; 
v_res_1865_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__0(v_x_1862_, v_x_1863_);
return v_res_1865_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__1(lean_object* v_a_1866_, lean_object* v_x_1867_){
_start:
{
if (lean_obj_tag(v_x_1867_) == 0)
{
lean_object* v_a_1869_; lean_object* v___x_1871_; uint8_t v_isShared_1872_; uint8_t v_isSharedCheck_1877_; 
v_a_1869_ = lean_ctor_get(v_x_1867_, 0);
v_isSharedCheck_1877_ = !lean_is_exclusive(v_x_1867_);
if (v_isSharedCheck_1877_ == 0)
{
v___x_1871_ = v_x_1867_;
v_isShared_1872_ = v_isSharedCheck_1877_;
goto v_resetjp_1870_;
}
else
{
lean_inc(v_a_1869_);
lean_dec(v_x_1867_);
v___x_1871_ = lean_box(0);
v_isShared_1872_ = v_isSharedCheck_1877_;
goto v_resetjp_1870_;
}
v_resetjp_1870_:
{
lean_object* v___x_1874_; 
if (v_isShared_1872_ == 0)
{
v___x_1874_ = v___x_1871_;
goto v_reusejp_1873_;
}
else
{
lean_object* v_reuseFailAlloc_1876_; 
v_reuseFailAlloc_1876_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1876_, 0, v_a_1869_);
v___x_1874_ = v_reuseFailAlloc_1876_;
goto v_reusejp_1873_;
}
v_reusejp_1873_:
{
lean_object* v___x_1875_; 
v___x_1875_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1875_, 0, v___x_1874_);
return v___x_1875_;
}
}
}
else
{
lean_object* v_a_1878_; 
v_a_1878_ = lean_ctor_get(v_x_1867_, 0);
lean_inc(v_a_1878_);
if (lean_obj_tag(v_a_1878_) == 0)
{
lean_object* v___f_1879_; lean_object* v___x_1880_; uint8_t v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; 
v___f_1879_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1879_, 0, v_x_1867_);
v___x_1880_ = lean_unsigned_to_nat(0u);
v___x_1881_ = 0;
v___x_1882_ = lean_st_ref_get(v_a_1866_);
v___x_1883_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1883_, 0, v___x_1882_);
v___x_1884_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1884_, 0, v___x_1883_);
v___x_1885_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1880_, v___x_1881_, v___x_1884_, v___f_1879_);
return v___x_1885_;
}
else
{
lean_object* v___x_1887_; uint8_t v_isShared_1888_; uint8_t v_isSharedCheck_1893_; 
v_isSharedCheck_1893_ = !lean_is_exclusive(v_a_1878_);
if (v_isSharedCheck_1893_ == 0)
{
lean_object* v_unused_1894_; 
v_unused_1894_ = lean_ctor_get(v_a_1878_, 0);
lean_dec(v_unused_1894_);
v___x_1887_ = v_a_1878_;
v_isShared_1888_ = v_isSharedCheck_1893_;
goto v_resetjp_1886_;
}
else
{
lean_dec(v_a_1878_);
v___x_1887_ = lean_box(0);
v_isShared_1888_ = v_isSharedCheck_1893_;
goto v_resetjp_1886_;
}
v_resetjp_1886_:
{
lean_object* v___x_1890_; 
if (v_isShared_1888_ == 0)
{
lean_ctor_set(v___x_1887_, 0, v_x_1867_);
v___x_1890_ = v___x_1887_;
goto v_reusejp_1889_;
}
else
{
lean_object* v_reuseFailAlloc_1892_; 
v_reuseFailAlloc_1892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1892_, 0, v_x_1867_);
v___x_1890_ = v_reuseFailAlloc_1892_;
goto v_reusejp_1889_;
}
v_reusejp_1889_:
{
lean_object* v___x_1891_; 
v___x_1891_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1891_, 0, v___x_1890_);
return v___x_1891_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__1___boxed(lean_object* v_a_1895_, lean_object* v_x_1896_, lean_object* v___y_1897_){
_start:
{
lean_object* v_res_1898_; 
v_res_1898_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__1(v_a_1895_, v_x_1896_);
lean_dec(v_a_1895_);
return v_res_1898_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__1(lean_object* v___f_1899_, lean_object* v_a_1900_, lean_object* v_x_1901_){
_start:
{
if (lean_obj_tag(v_x_1901_) == 0)
{
lean_object* v_a_1903_; lean_object* v___x_1905_; uint8_t v_isShared_1906_; uint8_t v_isSharedCheck_1911_; 
lean_dec_ref(v___f_1899_);
v_a_1903_ = lean_ctor_get(v_x_1901_, 0);
v_isSharedCheck_1911_ = !lean_is_exclusive(v_x_1901_);
if (v_isSharedCheck_1911_ == 0)
{
v___x_1905_ = v_x_1901_;
v_isShared_1906_ = v_isSharedCheck_1911_;
goto v_resetjp_1904_;
}
else
{
lean_inc(v_a_1903_);
lean_dec(v_x_1901_);
v___x_1905_ = lean_box(0);
v_isShared_1906_ = v_isSharedCheck_1911_;
goto v_resetjp_1904_;
}
v_resetjp_1904_:
{
lean_object* v___x_1908_; 
if (v_isShared_1906_ == 0)
{
v___x_1908_ = v___x_1905_;
goto v_reusejp_1907_;
}
else
{
lean_object* v_reuseFailAlloc_1910_; 
v_reuseFailAlloc_1910_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1910_, 0, v_a_1903_);
v___x_1908_ = v_reuseFailAlloc_1910_;
goto v_reusejp_1907_;
}
v_reusejp_1907_:
{
lean_object* v___x_1909_; 
v___x_1909_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1909_, 0, v___x_1908_);
return v___x_1909_;
}
}
}
else
{
lean_object* v_a_1912_; lean_object* v___x_1913_; 
v_a_1912_ = lean_ctor_get(v_x_1901_, 0);
lean_inc(v_a_1912_);
lean_dec_ref_known(v_x_1901_, 1);
lean_inc(v_a_1900_);
v___x_1913_ = lean_apply_3(v___f_1899_, v_a_1912_, v_a_1900_, lean_box(0));
return v___x_1913_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__1___boxed(lean_object* v___f_1914_, lean_object* v_a_1915_, lean_object* v_x_1916_, lean_object* v___y_1917_){
_start:
{
lean_object* v_res_1918_; 
v_res_1918_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__1(v___f_1914_, v_a_1915_, v_x_1916_);
lean_dec(v_a_1915_);
return v_res_1918_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__0(lean_object* v___y_1919_){
_start:
{
if (lean_obj_tag(v___y_1919_) == 0)
{
lean_object* v_a_1920_; lean_object* v___x_1922_; uint8_t v_isShared_1923_; uint8_t v_isSharedCheck_1927_; 
v_a_1920_ = lean_ctor_get(v___y_1919_, 0);
v_isSharedCheck_1927_ = !lean_is_exclusive(v___y_1919_);
if (v_isSharedCheck_1927_ == 0)
{
v___x_1922_ = v___y_1919_;
v_isShared_1923_ = v_isSharedCheck_1927_;
goto v_resetjp_1921_;
}
else
{
lean_inc(v_a_1920_);
lean_dec(v___y_1919_);
v___x_1922_ = lean_box(0);
v_isShared_1923_ = v_isSharedCheck_1927_;
goto v_resetjp_1921_;
}
v_resetjp_1921_:
{
lean_object* v___x_1925_; 
if (v_isShared_1923_ == 0)
{
v___x_1925_ = v___x_1922_;
goto v_reusejp_1924_;
}
else
{
lean_object* v_reuseFailAlloc_1926_; 
v_reuseFailAlloc_1926_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1926_, 0, v_a_1920_);
v___x_1925_ = v_reuseFailAlloc_1926_;
goto v_reusejp_1924_;
}
v_reusejp_1924_:
{
return v___x_1925_;
}
}
}
else
{
lean_object* v_a_1928_; lean_object* v___x_1930_; uint8_t v_isShared_1931_; uint8_t v_isSharedCheck_1936_; 
v_a_1928_ = lean_ctor_get(v___y_1919_, 0);
v_isSharedCheck_1936_ = !lean_is_exclusive(v___y_1919_);
if (v_isSharedCheck_1936_ == 0)
{
v___x_1930_ = v___y_1919_;
v_isShared_1931_ = v_isSharedCheck_1936_;
goto v_resetjp_1929_;
}
else
{
lean_inc(v_a_1928_);
lean_dec(v___y_1919_);
v___x_1930_ = lean_box(0);
v_isShared_1931_ = v_isSharedCheck_1936_;
goto v_resetjp_1929_;
}
v_resetjp_1929_:
{
lean_object* v___x_1932_; lean_object* v___x_1934_; 
v___x_1932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1932_, 0, v_a_1928_);
if (v_isShared_1931_ == 0)
{
lean_ctor_set(v___x_1930_, 0, v___x_1932_);
v___x_1934_ = v___x_1930_;
goto v_reusejp_1933_;
}
else
{
lean_object* v_reuseFailAlloc_1935_; 
v_reuseFailAlloc_1935_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1935_, 0, v___x_1932_);
v___x_1934_ = v_reuseFailAlloc_1935_;
goto v_reusejp_1933_;
}
v_reusejp_1933_:
{
return v___x_1934_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__8(lean_object* v___f_1937_, lean_object* v___y_1938_, lean_object* v_knownSize_1939_, lean_object* v_a_1940_, lean_object* v_x_1941_){
_start:
{
if (lean_obj_tag(v_x_1941_) == 0)
{
lean_object* v___x_1943_; 
lean_dec(v_knownSize_1939_);
lean_dec(v___y_1938_);
lean_dec_ref(v___f_1937_);
v___x_1943_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1943_, 0, v_x_1941_);
return v___x_1943_;
}
else
{
lean_object* v_a_1944_; lean_object* v___x_1945_; 
v_a_1944_ = lean_ctor_get(v_x_1941_, 0);
lean_inc(v_a_1944_);
lean_dec_ref_known(v_x_1941_, 1);
lean_inc(v_a_1940_);
v___x_1945_ = lean_apply_5(v___f_1937_, v_a_1944_, v___y_1938_, v_knownSize_1939_, v_a_1940_, lean_box(0));
return v___x_1945_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__8___boxed(lean_object* v___f_1946_, lean_object* v___y_1947_, lean_object* v_knownSize_1948_, lean_object* v_a_1949_, lean_object* v_x_1950_, lean_object* v___y_1951_){
_start:
{
lean_object* v_res_1952_; 
v_res_1952_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__8(v___f_1946_, v___y_1947_, v_knownSize_1948_, v_a_1949_, v_x_1950_);
lean_dec(v_a_1949_);
return v_res_1952_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__4(lean_object* v___f_1953_, lean_object* v___y_1954_, lean_object* v_x_1955_){
_start:
{
if (lean_obj_tag(v_x_1955_) == 0)
{
lean_object* v___x_1957_; 
lean_dec_ref(v___f_1953_);
v___x_1957_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1957_, 0, v_x_1955_);
return v___x_1957_;
}
else
{
lean_object* v_a_1958_; lean_object* v___x_1959_; 
v_a_1958_ = lean_ctor_get(v_x_1955_, 0);
lean_inc(v_a_1958_);
lean_dec_ref_known(v_x_1955_, 1);
lean_inc(v___y_1954_);
v___x_1959_ = lean_apply_3(v___f_1953_, v_a_1958_, v___y_1954_, lean_box(0));
return v___x_1959_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__4___boxed(lean_object* v___f_1960_, lean_object* v___y_1961_, lean_object* v_x_1962_, lean_object* v___y_1963_){
_start:
{
lean_object* v_res_1964_; 
v_res_1964_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__4(v___f_1960_, v___y_1961_, v_x_1962_);
lean_dec(v___y_1961_);
return v_res_1964_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__1(lean_object* v_ending_1965_, lean_object* v_knownSize_1966_, uint8_t v___x_1967_, lean_object* v___y_1968_, lean_object* v_x_1969_){
_start:
{
if (lean_obj_tag(v_x_1969_) == 0)
{
lean_object* v_a_1971_; lean_object* v___x_1973_; uint8_t v_isShared_1974_; uint8_t v_isSharedCheck_1979_; 
lean_dec(v_knownSize_1966_);
lean_dec(v_ending_1965_);
v_a_1971_ = lean_ctor_get(v_x_1969_, 0);
v_isSharedCheck_1979_ = !lean_is_exclusive(v_x_1969_);
if (v_isSharedCheck_1979_ == 0)
{
v___x_1973_ = v_x_1969_;
v_isShared_1974_ = v_isSharedCheck_1979_;
goto v_resetjp_1972_;
}
else
{
lean_inc(v_a_1971_);
lean_dec(v_x_1969_);
v___x_1973_ = lean_box(0);
v_isShared_1974_ = v_isSharedCheck_1979_;
goto v_resetjp_1972_;
}
v_resetjp_1972_:
{
lean_object* v___x_1976_; 
if (v_isShared_1974_ == 0)
{
v___x_1976_ = v___x_1973_;
goto v_reusejp_1975_;
}
else
{
lean_object* v_reuseFailAlloc_1978_; 
v_reuseFailAlloc_1978_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1978_, 0, v_a_1971_);
v___x_1976_ = v_reuseFailAlloc_1978_;
goto v_reusejp_1975_;
}
v_reusejp_1975_:
{
lean_object* v___x_1977_; 
v___x_1977_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1977_, 0, v___x_1976_);
return v___x_1977_;
}
}
}
else
{
lean_object* v_a_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; 
v_a_1980_ = lean_ctor_get(v_x_1969_, 0);
lean_inc(v_a_1980_);
lean_dec_ref_known(v_x_1969_, 1);
v___x_1981_ = lean_box(0);
v___x_1982_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1982_, 0, v_ending_1965_);
v___x_1983_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_1983_, 0, v_a_1980_);
lean_ctor_set(v___x_1983_, 1, v___x_1981_);
lean_ctor_set(v___x_1983_, 2, v___x_1981_);
lean_ctor_set(v___x_1983_, 3, v___x_1981_);
lean_ctor_set(v___x_1983_, 4, v___x_1982_);
lean_ctor_set(v___x_1983_, 5, v_knownSize_1966_);
lean_ctor_set(v___x_1983_, 6, v___x_1981_);
lean_ctor_set_uint8(v___x_1983_, sizeof(void*)*7, v___x_1967_);
v___x_1984_ = lean_st_ref_swap(v___y_1968_, v___x_1983_);
lean_dec(v___x_1984_);
v___x_1985_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_1985_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__1___boxed(lean_object* v_ending_1986_, lean_object* v_knownSize_1987_, lean_object* v___x_1988_, lean_object* v___y_1989_, lean_object* v_x_1990_, lean_object* v___y_1991_){
_start:
{
uint8_t v___x_13316__boxed_1992_; lean_object* v_res_1993_; 
v___x_13316__boxed_1992_ = lean_unbox(v___x_1988_);
v_res_1993_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__1(v_ending_1986_, v_knownSize_1987_, v___x_13316__boxed_1992_, v___y_1989_, v_x_1990_);
lean_dec(v___y_1989_);
return v_res_1993_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__3(lean_object* v_val_1994_, lean_object* v_x_1995_){
_start:
{
if (lean_obj_tag(v_x_1995_) == 0)
{
lean_object* v_a_1997_; lean_object* v___x_1999_; uint8_t v_isShared_2000_; uint8_t v_isSharedCheck_2005_; 
lean_dec_ref(v_val_1994_);
v_a_1997_ = lean_ctor_get(v_x_1995_, 0);
v_isSharedCheck_2005_ = !lean_is_exclusive(v_x_1995_);
if (v_isSharedCheck_2005_ == 0)
{
v___x_1999_ = v_x_1995_;
v_isShared_2000_ = v_isSharedCheck_2005_;
goto v_resetjp_1998_;
}
else
{
lean_inc(v_a_1997_);
lean_dec(v_x_1995_);
v___x_1999_ = lean_box(0);
v_isShared_2000_ = v_isSharedCheck_2005_;
goto v_resetjp_1998_;
}
v_resetjp_1998_:
{
lean_object* v___x_2002_; 
if (v_isShared_2000_ == 0)
{
v___x_2002_ = v___x_1999_;
goto v_reusejp_2001_;
}
else
{
lean_object* v_reuseFailAlloc_2004_; 
v_reuseFailAlloc_2004_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2004_, 0, v_a_1997_);
v___x_2002_ = v_reuseFailAlloc_2004_;
goto v_reusejp_2001_;
}
v_reusejp_2001_:
{
lean_object* v___x_2003_; 
v___x_2003_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2003_, 0, v___x_2002_);
return v___x_2003_;
}
}
}
else
{
lean_object* v_a_2006_; lean_object* v___x_2008_; uint8_t v_isShared_2009_; uint8_t v_isSharedCheck_2015_; 
v_a_2006_ = lean_ctor_get(v_x_1995_, 0);
v_isSharedCheck_2015_ = !lean_is_exclusive(v_x_1995_);
if (v_isSharedCheck_2015_ == 0)
{
v___x_2008_ = v_x_1995_;
v_isShared_2009_ = v_isSharedCheck_2015_;
goto v_resetjp_2007_;
}
else
{
lean_inc(v_a_2006_);
lean_dec(v_x_1995_);
v___x_2008_ = lean_box(0);
v_isShared_2009_ = v_isSharedCheck_2015_;
goto v_resetjp_2007_;
}
v_resetjp_2007_:
{
lean_object* v___x_2010_; lean_object* v___x_2012_; 
v___x_2010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2010_, 0, v_val_1994_);
lean_ctor_set(v___x_2010_, 1, v_a_2006_);
if (v_isShared_2009_ == 0)
{
lean_ctor_set(v___x_2008_, 0, v___x_2010_);
v___x_2012_ = v___x_2008_;
goto v_reusejp_2011_;
}
else
{
lean_object* v_reuseFailAlloc_2014_; 
v_reuseFailAlloc_2014_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2014_, 0, v___x_2010_);
v___x_2012_ = v_reuseFailAlloc_2014_;
goto v_reusejp_2011_;
}
v_reusejp_2011_:
{
lean_object* v___x_2013_; 
v___x_2013_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2013_, 0, v___x_2012_);
return v___x_2013_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__3___boxed(lean_object* v_val_2016_, lean_object* v_x_2017_, lean_object* v___y_2018_){
_start:
{
lean_object* v_res_2019_; 
v_res_2019_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__3(v_val_2016_, v_x_2017_);
return v_res_2019_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__2(lean_object* v_leftover_2024_, lean_object* v_ending_2025_, lean_object* v_knownSize_2026_, uint8_t v___x_2027_, lean_object* v___f_2028_, lean_object* v_____r_2029_, lean_object* v___y_2030_){
_start:
{
if (lean_obj_tag(v_leftover_2024_) == 0)
{
lean_object* v___x_2032_; lean_object* v___f_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; 
lean_dec_ref(v___f_2028_);
v___x_2032_ = lean_box(v___x_2027_);
lean_inc(v___y_2030_);
v___f_2033_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__1___boxed), 6, 4);
lean_closure_set(v___f_2033_, 0, v_ending_2025_);
lean_closure_set(v___f_2033_, 1, v_knownSize_2026_);
lean_closure_set(v___f_2033_, 2, v___x_2032_);
lean_closure_set(v___f_2033_, 3, v___y_2030_);
v___x_2034_ = lean_unsigned_to_nat(0u);
v___x_2035_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__2___closed__1));
v___x_2036_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2034_, v___x_2027_, v___x_2035_, v___f_2033_);
return v___x_2036_;
}
else
{
lean_object* v_val_2037_; lean_object* v___x_2039_; uint8_t v_isShared_2040_; uint8_t v_isSharedCheck_2083_; 
v_val_2037_ = lean_ctor_get(v_leftover_2024_, 0);
v_isSharedCheck_2083_ = !lean_is_exclusive(v_leftover_2024_);
if (v_isSharedCheck_2083_ == 0)
{
v___x_2039_ = v_leftover_2024_;
v_isShared_2040_ = v_isSharedCheck_2083_;
goto v_resetjp_2038_;
}
else
{
lean_inc(v_val_2037_);
lean_dec(v_leftover_2024_);
v___x_2039_ = lean_box(0);
v_isShared_2040_ = v_isSharedCheck_2083_;
goto v_resetjp_2038_;
}
v_resetjp_2038_:
{
lean_object* v___x_2041_; lean_object* v___f_2042_; lean_object* v___f_2043_; lean_object* v___x_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v___x_2048_; lean_object* v___y_2050_; 
v___x_2041_ = lean_box(v___x_2027_);
lean_inc(v___y_2030_);
v___f_2042_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__1___boxed), 6, 4);
lean_closure_set(v___f_2042_, 0, v_ending_2025_);
lean_closure_set(v___f_2042_, 1, v_knownSize_2026_);
lean_closure_set(v___f_2042_, 2, v___x_2041_);
lean_closure_set(v___f_2042_, 3, v___y_2030_);
v___f_2043_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__3___boxed), 3, 1);
lean_closure_set(v___f_2043_, 0, v_val_2037_);
v___x_2044_ = lean_unsigned_to_nat(0u);
v___x_2045_ = lean_io_promise_new();
v___x_2046_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2046_, 0, v___x_2045_);
v___x_2047_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2047_, 0, v___x_2046_);
v___x_2048_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2044_, v___x_2027_, v___x_2047_, v___f_2043_);
if (lean_obj_tag(v___x_2048_) == 0)
{
lean_object* v_a_2053_; 
lean_dec_ref(v___f_2028_);
v_a_2053_ = lean_ctor_get(v___x_2048_, 0);
lean_inc(v_a_2053_);
lean_dec_ref_known(v___x_2048_, 1);
if (lean_obj_tag(v_a_2053_) == 0)
{
lean_object* v_a_2054_; lean_object* v___x_2056_; uint8_t v_isShared_2057_; uint8_t v_isSharedCheck_2061_; 
lean_del_object(v___x_2039_);
v_a_2054_ = lean_ctor_get(v_a_2053_, 0);
v_isSharedCheck_2061_ = !lean_is_exclusive(v_a_2053_);
if (v_isSharedCheck_2061_ == 0)
{
v___x_2056_ = v_a_2053_;
v_isShared_2057_ = v_isSharedCheck_2061_;
goto v_resetjp_2055_;
}
else
{
lean_inc(v_a_2054_);
lean_dec(v_a_2053_);
v___x_2056_ = lean_box(0);
v_isShared_2057_ = v_isSharedCheck_2061_;
goto v_resetjp_2055_;
}
v_resetjp_2055_:
{
lean_object* v___x_2059_; 
if (v_isShared_2057_ == 0)
{
v___x_2059_ = v___x_2056_;
goto v_reusejp_2058_;
}
else
{
lean_object* v_reuseFailAlloc_2060_; 
v_reuseFailAlloc_2060_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2060_, 0, v_a_2054_);
v___x_2059_ = v_reuseFailAlloc_2060_;
goto v_reusejp_2058_;
}
v_reusejp_2058_:
{
v___y_2050_ = v___x_2059_;
goto v___jp_2049_;
}
}
}
else
{
lean_object* v_a_2062_; lean_object* v___x_2064_; uint8_t v_isShared_2065_; uint8_t v_isSharedCheck_2072_; 
v_a_2062_ = lean_ctor_get(v_a_2053_, 0);
v_isSharedCheck_2072_ = !lean_is_exclusive(v_a_2053_);
if (v_isSharedCheck_2072_ == 0)
{
v___x_2064_ = v_a_2053_;
v_isShared_2065_ = v_isSharedCheck_2072_;
goto v_resetjp_2063_;
}
else
{
lean_inc(v_a_2062_);
lean_dec(v_a_2053_);
v___x_2064_ = lean_box(0);
v_isShared_2065_ = v_isSharedCheck_2072_;
goto v_resetjp_2063_;
}
v_resetjp_2063_:
{
lean_object* v___x_2067_; 
if (v_isShared_2040_ == 0)
{
lean_ctor_set(v___x_2039_, 0, v_a_2062_);
v___x_2067_ = v___x_2039_;
goto v_reusejp_2066_;
}
else
{
lean_object* v_reuseFailAlloc_2071_; 
v_reuseFailAlloc_2071_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2071_, 0, v_a_2062_);
v___x_2067_ = v_reuseFailAlloc_2071_;
goto v_reusejp_2066_;
}
v_reusejp_2066_:
{
lean_object* v___x_2069_; 
if (v_isShared_2065_ == 0)
{
lean_ctor_set(v___x_2064_, 0, v___x_2067_);
v___x_2069_ = v___x_2064_;
goto v_reusejp_2068_;
}
else
{
lean_object* v_reuseFailAlloc_2070_; 
v_reuseFailAlloc_2070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2070_, 0, v___x_2067_);
v___x_2069_ = v_reuseFailAlloc_2070_;
goto v_reusejp_2068_;
}
v_reusejp_2068_:
{
v___y_2050_ = v___x_2069_;
goto v___jp_2049_;
}
}
}
}
}
else
{
lean_object* v_a_2073_; lean_object* v___x_2075_; uint8_t v_isShared_2076_; uint8_t v_isSharedCheck_2082_; 
lean_del_object(v___x_2039_);
v_a_2073_ = lean_ctor_get(v___x_2048_, 0);
v_isSharedCheck_2082_ = !lean_is_exclusive(v___x_2048_);
if (v_isSharedCheck_2082_ == 0)
{
v___x_2075_ = v___x_2048_;
v_isShared_2076_ = v_isSharedCheck_2082_;
goto v_resetjp_2074_;
}
else
{
lean_inc(v_a_2073_);
lean_dec(v___x_2048_);
v___x_2075_ = lean_box(0);
v_isShared_2076_ = v_isSharedCheck_2082_;
goto v_resetjp_2074_;
}
v_resetjp_2074_:
{
lean_object* v___x_2077_; lean_object* v___x_2079_; 
v___x_2077_ = lean_task_map(v___f_2028_, v_a_2073_, v___x_2044_, v___x_2027_);
if (v_isShared_2076_ == 0)
{
lean_ctor_set(v___x_2075_, 0, v___x_2077_);
v___x_2079_ = v___x_2075_;
goto v_reusejp_2078_;
}
else
{
lean_object* v_reuseFailAlloc_2081_; 
v_reuseFailAlloc_2081_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2081_, 0, v___x_2077_);
v___x_2079_ = v_reuseFailAlloc_2081_;
goto v_reusejp_2078_;
}
v_reusejp_2078_:
{
lean_object* v___x_2080_; 
v___x_2080_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2044_, v___x_2027_, v___x_2079_, v___f_2042_);
return v___x_2080_;
}
}
}
v___jp_2049_:
{
lean_object* v___x_2051_; lean_object* v___x_2052_; 
v___x_2051_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2051_, 0, v___y_2050_);
v___x_2052_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2044_, v___x_2027_, v___x_2051_, v___f_2042_);
return v___x_2052_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__2___boxed(lean_object* v_leftover_2084_, lean_object* v_ending_2085_, lean_object* v_knownSize_2086_, lean_object* v___x_2087_, lean_object* v___f_2088_, lean_object* v_____r_2089_, lean_object* v___y_2090_, lean_object* v___y_2091_){
_start:
{
uint8_t v___x_13415__boxed_2092_; lean_object* v_res_2093_; 
v___x_13415__boxed_2092_ = lean_unbox(v___x_2087_);
v_res_2093_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__2(v_leftover_2084_, v_ending_2085_, v_knownSize_2086_, v___x_13415__boxed_2092_, v___f_2088_, v_____r_2089_, v___y_2090_);
lean_dec(v___y_2090_);
return v_res_2093_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4___lam__0(lean_object* v_lose_2094_, lean_object* v___y_2095_, lean_object* v___x_2096_, lean_object* v_promise_2097_, lean_object* v_x_2098_){
_start:
{
if (lean_obj_tag(v_x_2098_) == 0)
{
lean_object* v_a_2100_; lean_object* v___x_2102_; uint8_t v_isShared_2103_; uint8_t v_isSharedCheck_2108_; 
lean_dec_ref(v_lose_2094_);
v_a_2100_ = lean_ctor_get(v_x_2098_, 0);
v_isSharedCheck_2108_ = !lean_is_exclusive(v_x_2098_);
if (v_isSharedCheck_2108_ == 0)
{
v___x_2102_ = v_x_2098_;
v_isShared_2103_ = v_isSharedCheck_2108_;
goto v_resetjp_2101_;
}
else
{
lean_inc(v_a_2100_);
lean_dec(v_x_2098_);
v___x_2102_ = lean_box(0);
v_isShared_2103_ = v_isSharedCheck_2108_;
goto v_resetjp_2101_;
}
v_resetjp_2101_:
{
lean_object* v___x_2105_; 
if (v_isShared_2103_ == 0)
{
v___x_2105_ = v___x_2102_;
goto v_reusejp_2104_;
}
else
{
lean_object* v_reuseFailAlloc_2107_; 
v_reuseFailAlloc_2107_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2107_, 0, v_a_2100_);
v___x_2105_ = v_reuseFailAlloc_2107_;
goto v_reusejp_2104_;
}
v_reusejp_2104_:
{
lean_object* v___x_2106_; 
v___x_2106_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2106_, 0, v___x_2105_);
return v___x_2106_;
}
}
}
else
{
lean_object* v_a_2109_; lean_object* v___x_2111_; uint8_t v_isShared_2112_; uint8_t v_isSharedCheck_2121_; 
v_a_2109_ = lean_ctor_get(v_x_2098_, 0);
v_isSharedCheck_2121_ = !lean_is_exclusive(v_x_2098_);
if (v_isSharedCheck_2121_ == 0)
{
v___x_2111_ = v_x_2098_;
v_isShared_2112_ = v_isSharedCheck_2121_;
goto v_resetjp_2110_;
}
else
{
lean_inc(v_a_2109_);
lean_dec(v_x_2098_);
v___x_2111_ = lean_box(0);
v_isShared_2112_ = v_isSharedCheck_2121_;
goto v_resetjp_2110_;
}
v_resetjp_2110_:
{
uint8_t v___x_2113_; 
v___x_2113_ = lean_unbox(v_a_2109_);
lean_dec(v_a_2109_);
if (v___x_2113_ == 0)
{
lean_object* v___x_2114_; 
lean_del_object(v___x_2111_);
lean_inc(v___y_2095_);
v___x_2114_ = lean_apply_2(v_lose_2094_, v___y_2095_, lean_box(0));
return v___x_2114_;
}
else
{
lean_object* v___x_2116_; 
lean_dec_ref(v_lose_2094_);
if (v_isShared_2112_ == 0)
{
lean_ctor_set(v___x_2111_, 0, v___x_2096_);
v___x_2116_ = v___x_2111_;
goto v_reusejp_2115_;
}
else
{
lean_object* v_reuseFailAlloc_2120_; 
v_reuseFailAlloc_2120_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2120_, 0, v___x_2096_);
v___x_2116_ = v_reuseFailAlloc_2120_;
goto v_reusejp_2115_;
}
v_reusejp_2115_:
{
lean_object* v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; 
v___x_2117_ = lean_io_promise_resolve(v___x_2116_, v_promise_2097_);
v___x_2118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2118_, 0, v___x_2117_);
v___x_2119_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2119_, 0, v___x_2118_);
return v___x_2119_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4___lam__0___boxed(lean_object* v_lose_2122_, lean_object* v___y_2123_, lean_object* v___x_2124_, lean_object* v_promise_2125_, lean_object* v_x_2126_, lean_object* v___y_2127_){
_start:
{
lean_object* v_res_2128_; 
v_res_2128_ = l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4___lam__0(v_lose_2122_, v___y_2123_, v___x_2124_, v_promise_2125_, v_x_2126_);
lean_dec(v_promise_2125_);
lean_dec(v___y_2123_);
return v_res_2128_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4(lean_object* v_w_2129_, lean_object* v_lose_2130_, lean_object* v___y_2131_){
_start:
{
lean_object* v_finished_2133_; lean_object* v_promise_2134_; lean_object* v___x_2135_; lean_object* v___f_2136_; lean_object* v___x_2137_; uint8_t v___x_2138_; lean_object* v___x_2139_; uint8_t v___y_2141_; uint8_t v___x_2149_; 
v_finished_2133_ = lean_ctor_get(v_w_2129_, 0);
lean_inc(v_finished_2133_);
v_promise_2134_ = lean_ctor_get(v_w_2129_, 1);
lean_inc(v_promise_2134_);
lean_dec_ref(v_w_2129_);
v___x_2135_ = lean_box(0);
lean_inc(v___y_2131_);
v___f_2136_ = lean_alloc_closure((void*)(l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4___lam__0___boxed), 6, 4);
lean_closure_set(v___f_2136_, 0, v_lose_2130_);
lean_closure_set(v___f_2136_, 1, v___y_2131_);
lean_closure_set(v___f_2136_, 2, v___x_2135_);
lean_closure_set(v___f_2136_, 3, v_promise_2134_);
v___x_2137_ = lean_unsigned_to_nat(0u);
v___x_2138_ = 0;
v___x_2139_ = lean_st_ref_take(v_finished_2133_);
v___x_2149_ = lean_unbox(v___x_2139_);
lean_dec(v___x_2139_);
if (v___x_2149_ == 0)
{
uint8_t v___x_2150_; 
v___x_2150_ = 1;
v___y_2141_ = v___x_2150_;
goto v___jp_2140_;
}
else
{
v___y_2141_ = v___x_2138_;
goto v___jp_2140_;
}
v___jp_2140_:
{
uint8_t v___x_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; 
v___x_2142_ = 1;
v___x_2143_ = lean_box(v___x_2142_);
v___x_2144_ = lean_st_ref_put(v_finished_2133_, v___x_2143_);
lean_dec(v_finished_2133_);
v___x_2145_ = lean_box(v___y_2141_);
v___x_2146_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2146_, 0, v___x_2145_);
v___x_2147_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2147_, 0, v___x_2146_);
v___x_2148_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2137_, v___x_2138_, v___x_2147_, v___f_2136_);
return v___x_2148_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4___boxed(lean_object* v_w_2151_, lean_object* v_lose_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_){
_start:
{
lean_object* v_res_2155_; 
v_res_2155_ = l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4(v_w_2151_, v_lose_2152_, v___y_2153_);
lean_dec(v___y_2153_);
return v_res_2155_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__7(lean_object* v___x_2156_, lean_object* v___y_2157_){
_start:
{
lean_object* v___x_2159_; lean_object* v___x_2160_; 
v___x_2159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2159_, 0, v___x_2156_);
v___x_2160_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2160_, 0, v___x_2159_);
return v___x_2160_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__7___boxed(lean_object* v___x_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_){
_start:
{
lean_object* v_res_2164_; 
v_res_2164_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__7(v___x_2161_, v___y_2162_);
lean_dec(v___y_2162_);
return v_res_2164_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6(lean_object* v_closedWaiter_2167_, lean_object* v___f_2168_, uint8_t v___x_2169_, lean_object* v_____r_2170_, lean_object* v___y_2171_){
_start:
{
if (lean_obj_tag(v_closedWaiter_2167_) == 0)
{
lean_object* v___x_2173_; lean_object* v___x_2174_; 
v___x_2173_ = lean_box(0);
lean_inc(v___y_2171_);
v___x_2174_ = lean_apply_3(v___f_2168_, v___x_2173_, v___y_2171_, lean_box(0));
return v___x_2174_;
}
else
{
lean_object* v_val_2175_; lean_object* v___f_2176_; lean_object* v___f_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; 
v_val_2175_ = lean_ctor_get(v_closedWaiter_2167_, 0);
lean_inc(v_val_2175_);
lean_dec_ref_known(v_closedWaiter_2167_, 1);
lean_inc(v___y_2171_);
v___f_2176_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__4___boxed), 4, 2);
lean_closure_set(v___f_2176_, 0, v___f_2168_);
lean_closure_set(v___f_2176_, 1, v___y_2171_);
v___f_2177_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6___closed__0));
v___x_2178_ = lean_unsigned_to_nat(0u);
v___x_2179_ = l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4(v_val_2175_, v___f_2177_, v___y_2171_);
v___x_2180_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2178_, v___x_2169_, v___x_2179_, v___f_2176_);
return v___x_2180_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6___boxed(lean_object* v_closedWaiter_2181_, lean_object* v___f_2182_, lean_object* v___x_2183_, lean_object* v_____r_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_){
_start:
{
uint8_t v___x_13650__boxed_2187_; lean_object* v_res_2188_; 
v___x_13650__boxed_2187_ = lean_unbox(v___x_2183_);
v_res_2188_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6(v_closedWaiter_2181_, v___f_2182_, v___x_13650__boxed_2187_, v_____r_2184_, v___y_2185_);
lean_dec(v___y_2185_);
return v_res_2188_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__5(lean_object* v_pendingProducer_2189_, lean_object* v___f_2190_, uint8_t v___x_2191_, lean_object* v_____r_2192_, lean_object* v___y_2193_){
_start:
{
if (lean_obj_tag(v_pendingProducer_2189_) == 0)
{
lean_object* v___x_2195_; lean_object* v___x_2196_; 
v___x_2195_ = lean_box(0);
lean_inc(v___y_2193_);
v___x_2196_ = lean_apply_3(v___f_2190_, v___x_2195_, v___y_2193_, lean_box(0));
return v___x_2196_;
}
else
{
lean_object* v_val_2197_; lean_object* v_done_2198_; lean_object* v___f_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; 
v_val_2197_ = lean_ctor_get(v_pendingProducer_2189_, 0);
v_done_2198_ = lean_ctor_get(v_val_2197_, 1);
lean_inc(v___y_2193_);
v___f_2199_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__4___boxed), 4, 2);
lean_closure_set(v___f_2199_, 0, v___f_2190_);
lean_closure_set(v___f_2199_, 1, v___y_2193_);
v___x_2200_ = lean_unsigned_to_nat(0u);
v___x_2201_ = lean_box(v___x_2191_);
v___x_2202_ = lean_io_promise_resolve(v___x_2201_, v_done_2198_);
v___x_2203_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_2204_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2200_, v___x_2191_, v___x_2203_, v___f_2199_);
return v___x_2204_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__5___boxed(lean_object* v_pendingProducer_2205_, lean_object* v___f_2206_, lean_object* v___x_2207_, lean_object* v_____r_2208_, lean_object* v___y_2209_, lean_object* v___y_2210_){
_start:
{
uint8_t v___x_13687__boxed_2211_; lean_object* v_res_2212_; 
v___x_13687__boxed_2211_ = lean_unbox(v___x_2207_);
v_res_2212_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__5(v_pendingProducer_2205_, v___f_2206_, v___x_13687__boxed_2211_, v_____r_2208_, v___y_2209_);
lean_dec(v___y_2209_);
lean_dec(v_pendingProducer_2205_);
return v_res_2212_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__9(lean_object* v_ending_2213_, uint8_t v___x_2214_, lean_object* v___f_2215_, lean_object* v_pendingProducer_2216_, lean_object* v_closedWaiter_2217_, lean_object* v_interestWaiter_2218_, lean_object* v_____r_2219_, lean_object* v_leftover_2220_, lean_object* v_knownSize_2221_, lean_object* v___y_2222_){
_start:
{
lean_object* v___x_2224_; lean_object* v___f_2225_; lean_object* v___x_2226_; lean_object* v___f_2227_; lean_object* v___x_2228_; lean_object* v___f_2229_; 
v___x_2224_ = lean_box(v___x_2214_);
v___f_2225_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__2___boxed), 8, 5);
lean_closure_set(v___f_2225_, 0, v_leftover_2220_);
lean_closure_set(v___f_2225_, 1, v_ending_2213_);
lean_closure_set(v___f_2225_, 2, v_knownSize_2221_);
lean_closure_set(v___f_2225_, 3, v___x_2224_);
lean_closure_set(v___f_2225_, 4, v___f_2215_);
v___x_2226_ = lean_box(v___x_2214_);
v___f_2227_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__5___boxed), 6, 3);
lean_closure_set(v___f_2227_, 0, v_pendingProducer_2216_);
lean_closure_set(v___f_2227_, 1, v___f_2225_);
lean_closure_set(v___f_2227_, 2, v___x_2226_);
v___x_2228_ = lean_box(v___x_2214_);
lean_inc_ref(v___f_2227_);
lean_inc(v_closedWaiter_2217_);
v___f_2229_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6___boxed), 6, 3);
lean_closure_set(v___f_2229_, 0, v_closedWaiter_2217_);
lean_closure_set(v___f_2229_, 1, v___f_2227_);
lean_closure_set(v___f_2229_, 2, v___x_2228_);
if (lean_obj_tag(v_interestWaiter_2218_) == 0)
{
lean_object* v___x_2230_; lean_object* v___x_2231_; 
lean_dec_ref(v___f_2229_);
v___x_2230_ = lean_box(0);
v___x_2231_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6(v_closedWaiter_2217_, v___f_2227_, v___x_2214_, v___x_2230_, v___y_2222_);
return v___x_2231_;
}
else
{
lean_object* v_val_2232_; lean_object* v___f_2233_; lean_object* v___x_2234_; uint8_t v___x_2235_; lean_object* v___x_2236_; lean_object* v___x_2237_; 
lean_dec_ref(v___f_2227_);
lean_dec(v_closedWaiter_2217_);
v_val_2232_ = lean_ctor_get(v_interestWaiter_2218_, 0);
lean_inc(v___y_2222_);
v___f_2233_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__4___boxed), 4, 2);
lean_closure_set(v___f_2233_, 0, v___f_2229_);
lean_closure_set(v___f_2233_, 1, v___y_2222_);
v___x_2234_ = lean_unsigned_to_nat(0u);
v___x_2235_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_resolveInterestWaiter(v_val_2232_, v___x_2214_);
v___x_2236_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_2237_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2234_, v___x_2214_, v___x_2236_, v___f_2233_);
return v___x_2237_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__9___boxed(lean_object* v_ending_2238_, lean_object* v___x_2239_, lean_object* v___f_2240_, lean_object* v_pendingProducer_2241_, lean_object* v_closedWaiter_2242_, lean_object* v_interestWaiter_2243_, lean_object* v_____r_2244_, lean_object* v_leftover_2245_, lean_object* v_knownSize_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_){
_start:
{
uint8_t v___x_13725__boxed_2249_; lean_object* v_res_2250_; 
v___x_13725__boxed_2249_ = lean_unbox(v___x_2239_);
v_res_2250_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__9(v_ending_2238_, v___x_13725__boxed_2249_, v___f_2240_, v_pendingProducer_2241_, v_closedWaiter_2242_, v_interestWaiter_2243_, v_____r_2244_, v_leftover_2245_, v_knownSize_2246_, v___y_2247_);
lean_dec(v___y_2247_);
lean_dec(v_interestWaiter_2243_);
return v_res_2250_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__10(lean_object* v___f_2251_, lean_object* v___y_2252_, lean_object* v_knownSize_2253_, lean_object* v_a_2254_, lean_object* v_val_2255_, lean_object* v_x_2256_){
_start:
{
if (lean_obj_tag(v_x_2256_) == 0)
{
lean_object* v_a_2258_; lean_object* v___x_2260_; uint8_t v_isShared_2261_; uint8_t v_isSharedCheck_2266_; 
lean_dec(v_knownSize_2253_);
lean_dec(v___y_2252_);
lean_dec_ref(v___f_2251_);
v_a_2258_ = lean_ctor_get(v_x_2256_, 0);
v_isSharedCheck_2266_ = !lean_is_exclusive(v_x_2256_);
if (v_isSharedCheck_2266_ == 0)
{
v___x_2260_ = v_x_2256_;
v_isShared_2261_ = v_isSharedCheck_2266_;
goto v_resetjp_2259_;
}
else
{
lean_inc(v_a_2258_);
lean_dec(v_x_2256_);
v___x_2260_ = lean_box(0);
v_isShared_2261_ = v_isSharedCheck_2266_;
goto v_resetjp_2259_;
}
v_resetjp_2259_:
{
lean_object* v___x_2263_; 
if (v_isShared_2261_ == 0)
{
v___x_2263_ = v___x_2260_;
goto v_reusejp_2262_;
}
else
{
lean_object* v_reuseFailAlloc_2265_; 
v_reuseFailAlloc_2265_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2265_, 0, v_a_2258_);
v___x_2263_ = v_reuseFailAlloc_2265_;
goto v_reusejp_2262_;
}
v_reusejp_2262_:
{
lean_object* v___x_2264_; 
v___x_2264_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2264_, 0, v___x_2263_);
return v___x_2264_;
}
}
}
else
{
lean_object* v_a_2267_; uint8_t v___x_2268_; 
v_a_2267_ = lean_ctor_get(v_x_2256_, 0);
lean_inc(v_a_2267_);
lean_dec_ref_known(v_x_2256_, 1);
v___x_2268_ = lean_unbox(v_a_2267_);
lean_dec(v_a_2267_);
if (v___x_2268_ == 0)
{
lean_object* v___x_2269_; lean_object* v___x_2270_; 
v___x_2269_ = lean_box(0);
lean_inc(v_a_2254_);
v___x_2270_ = lean_apply_5(v___f_2251_, v___x_2269_, v___y_2252_, v_knownSize_2253_, v_a_2254_, lean_box(0));
return v___x_2270_;
}
else
{
lean_object* v___x_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; 
lean_dec(v___y_2252_);
v___x_2271_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize(v_knownSize_2253_, v_val_2255_);
v___x_2272_ = lean_box(0);
v___x_2273_ = lean_box(0);
lean_inc(v_a_2254_);
v___x_2274_ = lean_apply_5(v___f_2251_, v___x_2273_, v___x_2272_, v___x_2271_, v_a_2254_, lean_box(0));
return v___x_2274_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__10___boxed(lean_object* v___f_2275_, lean_object* v___y_2276_, lean_object* v_knownSize_2277_, lean_object* v_a_2278_, lean_object* v_val_2279_, lean_object* v_x_2280_, lean_object* v___y_2281_){
_start:
{
lean_object* v_res_2282_; 
v_res_2282_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__10(v___f_2275_, v___y_2276_, v_knownSize_2277_, v_a_2278_, v_val_2279_, v_x_2280_);
lean_dec_ref(v_val_2279_);
lean_dec(v_a_2278_);
return v_res_2282_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__11(lean_object* v_ending_2283_, lean_object* v___f_2284_, lean_object* v_a_2285_, lean_object* v_x_2286_){
_start:
{
if (lean_obj_tag(v_x_2286_) == 0)
{
lean_object* v_a_2288_; lean_object* v___x_2290_; uint8_t v_isShared_2291_; uint8_t v_isSharedCheck_2296_; 
lean_dec_ref(v___f_2284_);
lean_dec(v_ending_2283_);
v_a_2288_ = lean_ctor_get(v_x_2286_, 0);
v_isSharedCheck_2296_ = !lean_is_exclusive(v_x_2286_);
if (v_isSharedCheck_2296_ == 0)
{
v___x_2290_ = v_x_2286_;
v_isShared_2291_ = v_isSharedCheck_2296_;
goto v_resetjp_2289_;
}
else
{
lean_inc(v_a_2288_);
lean_dec(v_x_2286_);
v___x_2290_ = lean_box(0);
v_isShared_2291_ = v_isSharedCheck_2296_;
goto v_resetjp_2289_;
}
v_resetjp_2289_:
{
lean_object* v___x_2293_; 
if (v_isShared_2291_ == 0)
{
v___x_2293_ = v___x_2290_;
goto v_reusejp_2292_;
}
else
{
lean_object* v_reuseFailAlloc_2295_; 
v_reuseFailAlloc_2295_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2295_, 0, v_a_2288_);
v___x_2293_ = v_reuseFailAlloc_2295_;
goto v_reusejp_2292_;
}
v_reusejp_2292_:
{
lean_object* v___x_2294_; 
v___x_2294_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2294_, 0, v___x_2293_);
return v___x_2294_;
}
}
}
else
{
lean_object* v_a_2297_; lean_object* v___x_2299_; uint8_t v_isShared_2300_; uint8_t v_isSharedCheck_2374_; 
v_a_2297_ = lean_ctor_get(v_x_2286_, 0);
v_isSharedCheck_2374_ = !lean_is_exclusive(v_x_2286_);
if (v_isSharedCheck_2374_ == 0)
{
v___x_2299_ = v_x_2286_;
v_isShared_2300_ = v_isSharedCheck_2374_;
goto v_resetjp_2298_;
}
else
{
lean_inc(v_a_2297_);
lean_dec(v_x_2286_);
v___x_2299_ = lean_box(0);
v_isShared_2300_ = v_isSharedCheck_2374_;
goto v_resetjp_2298_;
}
v_resetjp_2298_:
{
lean_object* v_ended_2301_; 
v_ended_2301_ = lean_ctor_get(v_a_2297_, 4);
if (lean_obj_tag(v_ended_2301_) == 0)
{
lean_object* v_pendingProducer_2302_; lean_object* v_pendingConsumer_2303_; lean_object* v_interestWaiter_2304_; lean_object* v_closedWaiter_2305_; lean_object* v_knownSize_2306_; lean_object* v_pendingIncomplete_2307_; uint8_t v___x_2308_; lean_object* v___y_2310_; lean_object* v___y_2311_; lean_object* v___y_2312_; lean_object* v___x_2317_; lean_object* v___f_2318_; lean_object* v___y_2320_; 
v_pendingProducer_2302_ = lean_ctor_get(v_a_2297_, 0);
lean_inc_n(v_pendingProducer_2302_, 2);
v_pendingConsumer_2303_ = lean_ctor_get(v_a_2297_, 1);
lean_inc(v_pendingConsumer_2303_);
v_interestWaiter_2304_ = lean_ctor_get(v_a_2297_, 2);
lean_inc_n(v_interestWaiter_2304_, 2);
v_closedWaiter_2305_ = lean_ctor_get(v_a_2297_, 3);
lean_inc_n(v_closedWaiter_2305_, 2);
v_knownSize_2306_ = lean_ctor_get(v_a_2297_, 5);
lean_inc(v_knownSize_2306_);
v_pendingIncomplete_2307_ = lean_ctor_get(v_a_2297_, 6);
lean_inc(v_pendingIncomplete_2307_);
lean_dec(v_a_2297_);
v___x_2308_ = 0;
v___x_2317_ = lean_box(v___x_2308_);
lean_inc_ref(v___f_2284_);
lean_inc(v_ending_2283_);
v___f_2318_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__9___boxed), 11, 6);
lean_closure_set(v___f_2318_, 0, v_ending_2283_);
lean_closure_set(v___f_2318_, 1, v___x_2317_);
lean_closure_set(v___f_2318_, 2, v___f_2284_);
lean_closure_set(v___f_2318_, 3, v_pendingProducer_2302_);
lean_closure_set(v___f_2318_, 4, v_closedWaiter_2305_);
lean_closure_set(v___f_2318_, 5, v_interestWaiter_2304_);
if (lean_obj_tag(v_pendingProducer_2302_) == 0)
{
if (lean_obj_tag(v_pendingIncomplete_2307_) == 0)
{
lean_object* v___x_2357_; 
v___x_2357_ = lean_box(0);
v___y_2320_ = v___x_2357_;
goto v___jp_2319_;
}
else
{
lean_object* v_val_2358_; lean_object* v___x_2360_; uint8_t v_isShared_2361_; uint8_t v_isSharedCheck_2371_; 
v_val_2358_ = lean_ctor_get(v_pendingIncomplete_2307_, 0);
v_isSharedCheck_2371_ = !lean_is_exclusive(v_pendingIncomplete_2307_);
if (v_isSharedCheck_2371_ == 0)
{
v___x_2360_ = v_pendingIncomplete_2307_;
v_isShared_2361_ = v_isSharedCheck_2371_;
goto v_resetjp_2359_;
}
else
{
lean_inc(v_val_2358_);
lean_dec(v_pendingIncomplete_2307_);
v___x_2360_ = lean_box(0);
v_isShared_2361_ = v_isSharedCheck_2371_;
goto v_resetjp_2359_;
}
v_resetjp_2359_:
{
lean_object* v___x_2362_; lean_object* v_data_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; uint8_t v___x_2366_; 
v___x_2362_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Incomplete_toChunk(v_val_2358_);
v_data_2363_ = lean_ctor_get(v___x_2362_, 0);
v___x_2364_ = lean_unsigned_to_nat(0u);
v___x_2365_ = lean_byte_array_size(v_data_2363_);
v___x_2366_ = lean_nat_dec_lt(v___x_2364_, v___x_2365_);
if (v___x_2366_ == 0)
{
lean_object* v___x_2367_; 
lean_dec_ref(v___x_2362_);
lean_del_object(v___x_2360_);
v___x_2367_ = lean_box(0);
v___y_2320_ = v___x_2367_;
goto v___jp_2319_;
}
else
{
lean_object* v___x_2369_; 
if (v_isShared_2361_ == 0)
{
lean_ctor_set(v___x_2360_, 0, v___x_2362_);
v___x_2369_ = v___x_2360_;
goto v_reusejp_2368_;
}
else
{
lean_object* v_reuseFailAlloc_2370_; 
v_reuseFailAlloc_2370_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2370_, 0, v___x_2362_);
v___x_2369_ = v_reuseFailAlloc_2370_;
goto v_reusejp_2368_;
}
v_reusejp_2368_:
{
v___y_2320_ = v___x_2369_;
goto v___jp_2319_;
}
}
}
}
}
else
{
lean_object* v___x_2372_; 
lean_dec(v_pendingIncomplete_2307_);
v___x_2372_ = lean_box(0);
v___y_2320_ = v___x_2372_;
goto v___jp_2319_;
}
v___jp_2309_:
{
lean_object* v___x_2313_; uint8_t v___x_2314_; lean_object* v___x_2315_; lean_object* v___x_2316_; 
v___x_2313_ = lean_unsigned_to_nat(0u);
v___x_2314_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve(v___y_2311_, v___y_2312_);
lean_dec_ref(v___y_2311_);
v___x_2315_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_2316_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2313_, v___x_2308_, v___x_2315_, v___y_2310_);
return v___x_2316_;
}
v___jp_2319_:
{
if (lean_obj_tag(v_pendingConsumer_2303_) == 0)
{
lean_object* v___x_2321_; lean_object* v___x_2322_; 
lean_dec_ref(v___f_2318_);
lean_del_object(v___x_2299_);
v___x_2321_ = lean_box(0);
v___x_2322_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__9(v_ending_2283_, v___x_2308_, v___f_2284_, v_pendingProducer_2302_, v_closedWaiter_2305_, v_interestWaiter_2304_, v___x_2321_, v___y_2320_, v_knownSize_2306_, v_a_2285_);
lean_dec(v_interestWaiter_2304_);
return v___x_2322_;
}
else
{
lean_dec(v_closedWaiter_2305_);
lean_dec(v_interestWaiter_2304_);
lean_dec(v_pendingProducer_2302_);
lean_dec_ref(v___f_2284_);
if (lean_obj_tag(v___y_2320_) == 0)
{
lean_object* v_val_2323_; lean_object* v___f_2324_; 
v_val_2323_ = lean_ctor_get(v_pendingConsumer_2303_, 0);
lean_inc(v_val_2323_);
lean_dec_ref_known(v_pendingConsumer_2303_, 1);
lean_inc(v_a_2285_);
v___f_2324_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__8___boxed), 6, 4);
lean_closure_set(v___f_2324_, 0, v___f_2318_);
lean_closure_set(v___f_2324_, 1, v___y_2320_);
lean_closure_set(v___f_2324_, 2, v_knownSize_2306_);
lean_closure_set(v___f_2324_, 3, v_a_2285_);
if (lean_obj_tag(v_ending_2283_) == 0)
{
lean_object* v___x_2326_; 
if (v_isShared_2300_ == 0)
{
lean_ctor_set(v___x_2299_, 0, v___y_2320_);
v___x_2326_ = v___x_2299_;
goto v_reusejp_2325_;
}
else
{
lean_object* v_reuseFailAlloc_2327_; 
v_reuseFailAlloc_2327_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2327_, 0, v___y_2320_);
v___x_2326_ = v_reuseFailAlloc_2327_;
goto v_reusejp_2325_;
}
v_reusejp_2325_:
{
v___y_2310_ = v___f_2324_;
v___y_2311_ = v_val_2323_;
v___y_2312_ = v___x_2326_;
goto v___jp_2309_;
}
}
else
{
lean_object* v_err_2328_; lean_object* v___x_2330_; 
v_err_2328_ = lean_ctor_get(v_ending_2283_, 0);
lean_inc(v_err_2328_);
lean_dec_ref_known(v_ending_2283_, 1);
if (v_isShared_2300_ == 0)
{
lean_ctor_set_tag(v___x_2299_, 0);
lean_ctor_set(v___x_2299_, 0, v_err_2328_);
v___x_2330_ = v___x_2299_;
goto v_reusejp_2329_;
}
else
{
lean_object* v_reuseFailAlloc_2331_; 
v_reuseFailAlloc_2331_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2331_, 0, v_err_2328_);
v___x_2330_ = v_reuseFailAlloc_2331_;
goto v_reusejp_2329_;
}
v_reusejp_2329_:
{
v___y_2310_ = v___f_2324_;
v___y_2311_ = v_val_2323_;
v___y_2312_ = v___x_2330_;
goto v___jp_2309_;
}
}
}
else
{
lean_object* v_val_2332_; lean_object* v___x_2334_; uint8_t v_isShared_2335_; uint8_t v_isSharedCheck_2356_; 
lean_dec(v_ending_2283_);
v_val_2332_ = lean_ctor_get(v_pendingConsumer_2303_, 0);
v_isSharedCheck_2356_ = !lean_is_exclusive(v_pendingConsumer_2303_);
if (v_isSharedCheck_2356_ == 0)
{
v___x_2334_ = v_pendingConsumer_2303_;
v_isShared_2335_ = v_isSharedCheck_2356_;
goto v_resetjp_2333_;
}
else
{
lean_inc(v_val_2332_);
lean_dec(v_pendingConsumer_2303_);
v___x_2334_ = lean_box(0);
v_isShared_2335_ = v_isSharedCheck_2356_;
goto v_resetjp_2333_;
}
v_resetjp_2333_:
{
lean_object* v_val_2336_; lean_object* v___f_2337_; lean_object* v___x_2339_; 
v_val_2336_ = lean_ctor_get(v___y_2320_, 0);
lean_inc(v_val_2336_);
lean_inc(v_a_2285_);
lean_inc_ref_n(v___y_2320_, 2);
v___f_2337_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__10___boxed), 7, 5);
lean_closure_set(v___f_2337_, 0, v___f_2318_);
lean_closure_set(v___f_2337_, 1, v___y_2320_);
lean_closure_set(v___f_2337_, 2, v_knownSize_2306_);
lean_closure_set(v___f_2337_, 3, v_a_2285_);
lean_closure_set(v___f_2337_, 4, v_val_2336_);
if (v_isShared_2300_ == 0)
{
lean_ctor_set(v___x_2299_, 0, v___y_2320_);
v___x_2339_ = v___x_2299_;
goto v_reusejp_2338_;
}
else
{
lean_object* v_reuseFailAlloc_2355_; 
v_reuseFailAlloc_2355_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2355_, 0, v___y_2320_);
v___x_2339_ = v_reuseFailAlloc_2355_;
goto v_reusejp_2338_;
}
v_reusejp_2338_:
{
lean_object* v___x_2341_; uint8_t v_isShared_2342_; uint8_t v_isSharedCheck_2353_; 
v_isSharedCheck_2353_ = !lean_is_exclusive(v___y_2320_);
if (v_isSharedCheck_2353_ == 0)
{
lean_object* v_unused_2354_; 
v_unused_2354_ = lean_ctor_get(v___y_2320_, 0);
lean_dec(v_unused_2354_);
v___x_2341_ = v___y_2320_;
v_isShared_2342_ = v_isSharedCheck_2353_;
goto v_resetjp_2340_;
}
else
{
lean_dec(v___y_2320_);
v___x_2341_ = lean_box(0);
v_isShared_2342_ = v_isSharedCheck_2353_;
goto v_resetjp_2340_;
}
v_resetjp_2340_:
{
lean_object* v___x_2343_; uint8_t v___x_2344_; lean_object* v___x_2345_; lean_object* v___x_2347_; 
v___x_2343_ = lean_unsigned_to_nat(0u);
v___x_2344_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve(v_val_2332_, v___x_2339_);
lean_dec(v_val_2332_);
v___x_2345_ = lean_box(v___x_2344_);
if (v_isShared_2342_ == 0)
{
lean_ctor_set(v___x_2341_, 0, v___x_2345_);
v___x_2347_ = v___x_2341_;
goto v_reusejp_2346_;
}
else
{
lean_object* v_reuseFailAlloc_2352_; 
v_reuseFailAlloc_2352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2352_, 0, v___x_2345_);
v___x_2347_ = v_reuseFailAlloc_2352_;
goto v_reusejp_2346_;
}
v_reusejp_2346_:
{
lean_object* v___x_2349_; 
if (v_isShared_2335_ == 0)
{
lean_ctor_set_tag(v___x_2334_, 0);
lean_ctor_set(v___x_2334_, 0, v___x_2347_);
v___x_2349_ = v___x_2334_;
goto v_reusejp_2348_;
}
else
{
lean_object* v_reuseFailAlloc_2351_; 
v_reuseFailAlloc_2351_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2351_, 0, v___x_2347_);
v___x_2349_ = v_reuseFailAlloc_2351_;
goto v_reusejp_2348_;
}
v_reusejp_2348_:
{
lean_object* v___x_2350_; 
v___x_2350_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2343_, v___x_2308_, v___x_2349_, v___f_2337_);
return v___x_2350_;
}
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
lean_object* v___x_2373_; 
lean_del_object(v___x_2299_);
lean_dec(v_a_2297_);
lean_dec_ref(v___f_2284_);
lean_dec(v_ending_2283_);
v___x_2373_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_2373_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__11___boxed(lean_object* v_ending_2375_, lean_object* v___f_2376_, lean_object* v_a_2377_, lean_object* v_x_2378_, lean_object* v___y_2379_){
_start:
{
lean_object* v_res_2380_; 
v_res_2380_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__11(v_ending_2375_, v___f_2376_, v_a_2377_, v_x_2378_);
lean_dec(v_a_2377_);
return v_res_2380_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3(lean_object* v_ending_2382_, lean_object* v_a_2383_){
_start:
{
lean_object* v___f_2385_; lean_object* v___f_2386_; lean_object* v___x_2387_; uint8_t v___x_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; 
v___f_2385_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___closed__0));
lean_inc(v_a_2383_);
v___f_2386_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__11___boxed), 5, 3);
lean_closure_set(v___f_2386_, 0, v_ending_2382_);
lean_closure_set(v___f_2386_, 1, v___f_2385_);
lean_closure_set(v___f_2386_, 2, v_a_2383_);
v___x_2387_ = lean_unsigned_to_nat(0u);
v___x_2388_ = 0;
v___x_2389_ = lean_st_ref_get(v_a_2383_);
v___x_2390_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2390_, 0, v___x_2389_);
v___x_2391_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2391_, 0, v___x_2390_);
v___x_2392_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2387_, v___x_2388_, v___x_2391_, v___f_2386_);
return v___x_2392_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___boxed(lean_object* v_ending_2393_, lean_object* v_a_2394_, lean_object* v___y_2395_){
_start:
{
lean_object* v_res_2396_; 
v_res_2396_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3(v_ending_2393_, v_a_2394_);
lean_dec(v_a_2394_);
return v_res_2396_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__2(uint8_t v_closeAfterProducer_2397_, lean_object* v___f_2398_, lean_object* v___x_2399_, lean_object* v_a_2400_, uint8_t v___x_2401_, lean_object* v___f_2402_, lean_object* v_x_2403_){
_start:
{
if (lean_obj_tag(v_x_2403_) == 0)
{
lean_object* v_a_2405_; lean_object* v___x_2407_; uint8_t v_isShared_2408_; uint8_t v_isSharedCheck_2413_; 
lean_dec_ref(v___f_2402_);
lean_dec_ref(v___f_2398_);
v_a_2405_ = lean_ctor_get(v_x_2403_, 0);
v_isSharedCheck_2413_ = !lean_is_exclusive(v_x_2403_);
if (v_isSharedCheck_2413_ == 0)
{
v___x_2407_ = v_x_2403_;
v_isShared_2408_ = v_isSharedCheck_2413_;
goto v_resetjp_2406_;
}
else
{
lean_inc(v_a_2405_);
lean_dec(v_x_2403_);
v___x_2407_ = lean_box(0);
v_isShared_2408_ = v_isSharedCheck_2413_;
goto v_resetjp_2406_;
}
v_resetjp_2406_:
{
lean_object* v___x_2410_; 
if (v_isShared_2408_ == 0)
{
v___x_2410_ = v___x_2407_;
goto v_reusejp_2409_;
}
else
{
lean_object* v_reuseFailAlloc_2412_; 
v_reuseFailAlloc_2412_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2412_, 0, v_a_2405_);
v___x_2410_ = v_reuseFailAlloc_2412_;
goto v_reusejp_2409_;
}
v_reusejp_2409_:
{
lean_object* v___x_2411_; 
v___x_2411_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2411_, 0, v___x_2410_);
return v___x_2411_;
}
}
}
else
{
lean_dec_ref_known(v_x_2403_, 1);
if (v_closeAfterProducer_2397_ == 0)
{
lean_object* v___x_2414_; 
lean_dec_ref(v___f_2402_);
lean_inc(v_a_2400_);
v___x_2414_ = lean_apply_3(v___f_2398_, v___x_2399_, v_a_2400_, lean_box(0));
return v___x_2414_;
}
else
{
lean_object* v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; 
lean_dec_ref(v___f_2398_);
v___x_2415_ = lean_box(0);
v___x_2416_ = lean_unsigned_to_nat(0u);
v___x_2417_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3(v___x_2415_, v_a_2400_);
v___x_2418_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2416_, v___x_2401_, v___x_2417_, v___f_2402_);
return v___x_2418_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__2___boxed(lean_object* v_closeAfterProducer_2419_, lean_object* v___f_2420_, lean_object* v___x_2421_, lean_object* v_a_2422_, lean_object* v___x_2423_, lean_object* v___f_2424_, lean_object* v_x_2425_, lean_object* v___y_2426_){
_start:
{
uint8_t v_closeAfterProducer_boxed_2427_; uint8_t v___x_14025__boxed_2428_; lean_object* v_res_2429_; 
v_closeAfterProducer_boxed_2427_ = lean_unbox(v_closeAfterProducer_2419_);
v___x_14025__boxed_2428_ = lean_unbox(v___x_2423_);
v_res_2429_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__2(v_closeAfterProducer_boxed_2427_, v___f_2420_, v___x_2421_, v_a_2422_, v___x_14025__boxed_2428_, v___f_2424_, v_x_2425_);
lean_dec(v_a_2422_);
return v_res_2429_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__3(uint8_t v_closeAfterProducer_2430_, lean_object* v___f_2431_, lean_object* v_a_2432_, uint8_t v___x_2433_, lean_object* v___f_2434_, lean_object* v_done_2435_, lean_object* v_x_2436_){
_start:
{
if (lean_obj_tag(v_x_2436_) == 0)
{
lean_object* v_a_2438_; lean_object* v___x_2440_; uint8_t v_isShared_2441_; uint8_t v_isSharedCheck_2446_; 
lean_dec_ref(v___f_2434_);
lean_dec_ref(v___f_2431_);
v_a_2438_ = lean_ctor_get(v_x_2436_, 0);
v_isSharedCheck_2446_ = !lean_is_exclusive(v_x_2436_);
if (v_isSharedCheck_2446_ == 0)
{
v___x_2440_ = v_x_2436_;
v_isShared_2441_ = v_isSharedCheck_2446_;
goto v_resetjp_2439_;
}
else
{
lean_inc(v_a_2438_);
lean_dec(v_x_2436_);
v___x_2440_ = lean_box(0);
v_isShared_2441_ = v_isSharedCheck_2446_;
goto v_resetjp_2439_;
}
v_resetjp_2439_:
{
lean_object* v___x_2443_; 
if (v_isShared_2441_ == 0)
{
v___x_2443_ = v___x_2440_;
goto v_reusejp_2442_;
}
else
{
lean_object* v_reuseFailAlloc_2445_; 
v_reuseFailAlloc_2445_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2445_, 0, v_a_2438_);
v___x_2443_ = v_reuseFailAlloc_2445_;
goto v_reusejp_2442_;
}
v_reusejp_2442_:
{
lean_object* v___x_2444_; 
v___x_2444_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2444_, 0, v___x_2443_);
return v___x_2444_;
}
}
}
else
{
uint8_t v___x_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; lean_object* v___x_2450_; lean_object* v___f_2451_; lean_object* v___x_2452_; lean_object* v___x_2453_; lean_object* v___x_2454_; lean_object* v___x_2455_; lean_object* v___x_2456_; 
lean_dec_ref_known(v_x_2436_, 1);
v___x_2447_ = 1;
v___x_2448_ = lean_box(0);
v___x_2449_ = lean_box(v_closeAfterProducer_2430_);
v___x_2450_ = lean_box(v___x_2433_);
lean_inc(v_a_2432_);
v___f_2451_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__2___boxed), 8, 6);
lean_closure_set(v___f_2451_, 0, v___x_2449_);
lean_closure_set(v___f_2451_, 1, v___f_2431_);
lean_closure_set(v___f_2451_, 2, v___x_2448_);
lean_closure_set(v___f_2451_, 3, v_a_2432_);
lean_closure_set(v___f_2451_, 4, v___x_2450_);
lean_closure_set(v___f_2451_, 5, v___f_2434_);
v___x_2452_ = lean_unsigned_to_nat(0u);
v___x_2453_ = lean_box(v___x_2447_);
v___x_2454_ = lean_io_promise_resolve(v___x_2453_, v_done_2435_);
v___x_2455_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_2456_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2452_, v___x_2433_, v___x_2455_, v___f_2451_);
return v___x_2456_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__3___boxed(lean_object* v_closeAfterProducer_2457_, lean_object* v___f_2458_, lean_object* v_a_2459_, lean_object* v___x_2460_, lean_object* v___f_2461_, lean_object* v_done_2462_, lean_object* v_x_2463_, lean_object* v___y_2464_){
_start:
{
uint8_t v_closeAfterProducer_boxed_2465_; uint8_t v___x_14074__boxed_2466_; lean_object* v_res_2467_; 
v_closeAfterProducer_boxed_2465_ = lean_unbox(v_closeAfterProducer_2457_);
v___x_14074__boxed_2466_ = lean_unbox(v___x_2460_);
v_res_2467_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__3(v_closeAfterProducer_boxed_2465_, v___f_2458_, v_a_2459_, v___x_14074__boxed_2466_, v___f_2461_, v_done_2462_, v_x_2463_);
lean_dec(v_done_2462_);
lean_dec(v_a_2459_);
return v_res_2467_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__0(lean_object* v_chunk_2468_, lean_object* v_____r_2469_, lean_object* v___y_2470_){
_start:
{
lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; 
v___x_2472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2472_, 0, v_chunk_2468_);
v___x_2473_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2473_, 0, v___x_2472_);
v___x_2474_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2474_, 0, v___x_2473_);
return v___x_2474_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__0___boxed(lean_object* v_chunk_2475_, lean_object* v_____r_2476_, lean_object* v___y_2477_, lean_object* v___y_2478_){
_start:
{
lean_object* v_res_2479_; 
v_res_2479_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__0(v_chunk_2475_, v_____r_2476_, v___y_2477_);
lean_dec(v___y_2477_);
return v_res_2479_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4(lean_object* v_a_2484_, lean_object* v_x_2485_){
_start:
{
if (lean_obj_tag(v_x_2485_) == 0)
{
lean_object* v_a_2487_; lean_object* v___x_2489_; uint8_t v_isShared_2490_; uint8_t v_isSharedCheck_2495_; 
v_a_2487_ = lean_ctor_get(v_x_2485_, 0);
v_isSharedCheck_2495_ = !lean_is_exclusive(v_x_2485_);
if (v_isSharedCheck_2495_ == 0)
{
v___x_2489_ = v_x_2485_;
v_isShared_2490_ = v_isSharedCheck_2495_;
goto v_resetjp_2488_;
}
else
{
lean_inc(v_a_2487_);
lean_dec(v_x_2485_);
v___x_2489_ = lean_box(0);
v_isShared_2490_ = v_isSharedCheck_2495_;
goto v_resetjp_2488_;
}
v_resetjp_2488_:
{
lean_object* v___x_2492_; 
if (v_isShared_2490_ == 0)
{
v___x_2492_ = v___x_2489_;
goto v_reusejp_2491_;
}
else
{
lean_object* v_reuseFailAlloc_2494_; 
v_reuseFailAlloc_2494_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2494_, 0, v_a_2487_);
v___x_2492_ = v_reuseFailAlloc_2494_;
goto v_reusejp_2491_;
}
v_reusejp_2491_:
{
lean_object* v___x_2493_; 
v___x_2493_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2493_, 0, v___x_2492_);
return v___x_2493_;
}
}
}
else
{
lean_object* v_a_2496_; lean_object* v_pendingProducer_2497_; 
v_a_2496_ = lean_ctor_get(v_x_2485_, 0);
lean_inc(v_a_2496_);
lean_dec_ref_known(v_x_2485_, 1);
v_pendingProducer_2497_ = lean_ctor_get(v_a_2496_, 0);
if (lean_obj_tag(v_pendingProducer_2497_) == 0)
{
lean_object* v___x_2498_; 
lean_dec(v_a_2496_);
v___x_2498_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4___closed__1));
return v___x_2498_;
}
else
{
lean_object* v_val_2499_; lean_object* v_pendingConsumer_2500_; lean_object* v_interestWaiter_2501_; lean_object* v_closedWaiter_2502_; lean_object* v_ended_2503_; lean_object* v_knownSize_2504_; lean_object* v_pendingIncomplete_2505_; uint8_t v_closeAfterProducer_2506_; lean_object* v___x_2508_; uint8_t v_isShared_2509_; uint8_t v_isSharedCheck_2527_; 
v_val_2499_ = lean_ctor_get(v_pendingProducer_2497_, 0);
lean_inc(v_val_2499_);
v_pendingConsumer_2500_ = lean_ctor_get(v_a_2496_, 1);
v_interestWaiter_2501_ = lean_ctor_get(v_a_2496_, 2);
v_closedWaiter_2502_ = lean_ctor_get(v_a_2496_, 3);
v_ended_2503_ = lean_ctor_get(v_a_2496_, 4);
v_knownSize_2504_ = lean_ctor_get(v_a_2496_, 5);
v_pendingIncomplete_2505_ = lean_ctor_get(v_a_2496_, 6);
v_closeAfterProducer_2506_ = lean_ctor_get_uint8(v_a_2496_, sizeof(void*)*7);
v_isSharedCheck_2527_ = !lean_is_exclusive(v_a_2496_);
if (v_isSharedCheck_2527_ == 0)
{
lean_object* v_unused_2528_; 
v_unused_2528_ = lean_ctor_get(v_a_2496_, 0);
lean_dec(v_unused_2528_);
v___x_2508_ = v_a_2496_;
v_isShared_2509_ = v_isSharedCheck_2527_;
goto v_resetjp_2507_;
}
else
{
lean_inc(v_pendingIncomplete_2505_);
lean_inc(v_knownSize_2504_);
lean_inc(v_ended_2503_);
lean_inc(v_closedWaiter_2502_);
lean_inc(v_interestWaiter_2501_);
lean_inc(v_pendingConsumer_2500_);
lean_dec(v_a_2496_);
v___x_2508_ = lean_box(0);
v_isShared_2509_ = v_isSharedCheck_2527_;
goto v_resetjp_2507_;
}
v_resetjp_2507_:
{
lean_object* v_chunk_2510_; lean_object* v_done_2511_; lean_object* v___x_2512_; lean_object* v___f_2513_; lean_object* v___f_2514_; lean_object* v___x_2515_; uint8_t v___x_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___f_2519_; lean_object* v___x_2521_; 
v_chunk_2510_ = lean_ctor_get(v_val_2499_, 0);
lean_inc_ref_n(v_chunk_2510_, 2);
v_done_2511_ = lean_ctor_get(v_val_2499_, 1);
lean_inc(v_done_2511_);
lean_dec(v_val_2499_);
v___x_2512_ = lean_box(0);
v___f_2513_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2513_, 0, v_chunk_2510_);
lean_inc_n(v_a_2484_, 2);
lean_inc_ref(v___f_2513_);
v___f_2514_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2514_, 0, v___f_2513_);
lean_closure_set(v___f_2514_, 1, v_a_2484_);
v___x_2515_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize(v_knownSize_2504_, v_chunk_2510_);
lean_dec_ref(v_chunk_2510_);
v___x_2516_ = 0;
v___x_2517_ = lean_box(v_closeAfterProducer_2506_);
v___x_2518_ = lean_box(v___x_2516_);
v___f_2519_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__3___boxed), 8, 6);
lean_closure_set(v___f_2519_, 0, v___x_2517_);
lean_closure_set(v___f_2519_, 1, v___f_2513_);
lean_closure_set(v___f_2519_, 2, v_a_2484_);
lean_closure_set(v___f_2519_, 3, v___x_2518_);
lean_closure_set(v___f_2519_, 4, v___f_2514_);
lean_closure_set(v___f_2519_, 5, v_done_2511_);
if (v_isShared_2509_ == 0)
{
lean_ctor_set(v___x_2508_, 5, v___x_2515_);
lean_ctor_set(v___x_2508_, 0, v___x_2512_);
v___x_2521_ = v___x_2508_;
goto v_reusejp_2520_;
}
else
{
lean_object* v_reuseFailAlloc_2526_; 
v_reuseFailAlloc_2526_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2526_, 0, v___x_2512_);
lean_ctor_set(v_reuseFailAlloc_2526_, 1, v_pendingConsumer_2500_);
lean_ctor_set(v_reuseFailAlloc_2526_, 2, v_interestWaiter_2501_);
lean_ctor_set(v_reuseFailAlloc_2526_, 3, v_closedWaiter_2502_);
lean_ctor_set(v_reuseFailAlloc_2526_, 4, v_ended_2503_);
lean_ctor_set(v_reuseFailAlloc_2526_, 5, v___x_2515_);
lean_ctor_set(v_reuseFailAlloc_2526_, 6, v_pendingIncomplete_2505_);
v___x_2521_ = v_reuseFailAlloc_2526_;
goto v_reusejp_2520_;
}
v_reusejp_2520_:
{
lean_object* v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; lean_object* v___x_2525_; 
lean_ctor_set_uint8(v___x_2521_, sizeof(void*)*7, v___x_2516_);
v___x_2522_ = lean_unsigned_to_nat(0u);
v___x_2523_ = lean_st_ref_swap(v_a_2484_, v___x_2521_);
lean_dec(v___x_2523_);
v___x_2524_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_2525_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2522_, v___x_2516_, v___x_2524_, v___f_2519_);
return v___x_2525_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4___boxed(lean_object* v_a_2529_, lean_object* v_x_2530_, lean_object* v___y_2531_){
_start:
{
lean_object* v_res_2532_; 
v_res_2532_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4(v_a_2529_, v_x_2530_);
lean_dec(v_a_2529_);
return v_res_2532_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0(lean_object* v_a_2533_){
_start:
{
lean_object* v___f_2535_; lean_object* v___x_2536_; uint8_t v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; lean_object* v___x_2541_; 
lean_inc(v_a_2533_);
v___f_2535_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4___boxed), 3, 1);
lean_closure_set(v___f_2535_, 0, v_a_2533_);
v___x_2536_ = lean_unsigned_to_nat(0u);
v___x_2537_ = 0;
v___x_2538_ = lean_st_ref_get(v_a_2533_);
v___x_2539_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2539_, 0, v___x_2538_);
v___x_2540_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2540_, 0, v___x_2539_);
v___x_2541_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2536_, v___x_2537_, v___x_2540_, v___f_2535_);
return v___x_2541_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___boxed(lean_object* v_a_2542_, lean_object* v___y_2543_){
_start:
{
lean_object* v_res_2544_; 
v_res_2544_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0(v_a_2542_);
lean_dec(v_a_2542_);
return v_res_2544_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0(lean_object* v_a_2545_){
_start:
{
lean_object* v___f_2547_; lean_object* v___x_2548_; uint8_t v___x_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; 
lean_inc(v_a_2545_);
v___f_2547_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__1___boxed), 3, 1);
lean_closure_set(v___f_2547_, 0, v_a_2545_);
v___x_2548_ = lean_unsigned_to_nat(0u);
v___x_2549_ = 0;
v___x_2550_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0(v_a_2545_);
v___x_2551_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2548_, v___x_2549_, v___x_2550_, v___f_2547_);
return v___x_2551_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___boxed(lean_object* v_a_2552_, lean_object* v___y_2553_){
_start:
{
lean_object* v_res_2554_; 
v_res_2554_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0(v_a_2552_);
lean_dec(v_a_2552_);
return v_res_2554_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___lam__1(lean_object* v___y_2555_, lean_object* v___f_2556_, lean_object* v_x_2557_){
_start:
{
if (lean_obj_tag(v_x_2557_) == 0)
{
lean_object* v_a_2559_; lean_object* v___x_2561_; uint8_t v_isShared_2562_; uint8_t v_isSharedCheck_2567_; 
lean_dec_ref(v___f_2556_);
v_a_2559_ = lean_ctor_get(v_x_2557_, 0);
v_isSharedCheck_2567_ = !lean_is_exclusive(v_x_2557_);
if (v_isSharedCheck_2567_ == 0)
{
v___x_2561_ = v_x_2557_;
v_isShared_2562_ = v_isSharedCheck_2567_;
goto v_resetjp_2560_;
}
else
{
lean_inc(v_a_2559_);
lean_dec(v_x_2557_);
v___x_2561_ = lean_box(0);
v_isShared_2562_ = v_isSharedCheck_2567_;
goto v_resetjp_2560_;
}
v_resetjp_2560_:
{
lean_object* v___x_2564_; 
if (v_isShared_2562_ == 0)
{
v___x_2564_ = v___x_2561_;
goto v_reusejp_2563_;
}
else
{
lean_object* v_reuseFailAlloc_2566_; 
v_reuseFailAlloc_2566_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2566_, 0, v_a_2559_);
v___x_2564_ = v_reuseFailAlloc_2566_;
goto v_reusejp_2563_;
}
v_reusejp_2563_:
{
lean_object* v___x_2565_; 
v___x_2565_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2565_, 0, v___x_2564_);
return v___x_2565_;
}
}
}
else
{
lean_object* v___x_2568_; uint8_t v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; 
lean_dec_ref_known(v_x_2557_, 1);
v___x_2568_ = lean_unsigned_to_nat(0u);
v___x_2569_ = 0;
v___x_2570_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0(v___y_2555_);
v___x_2571_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2568_, v___x_2569_, v___x_2570_, v___f_2556_);
return v___x_2571_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___lam__1___boxed(lean_object* v___y_2572_, lean_object* v___f_2573_, lean_object* v_x_2574_, lean_object* v___y_2575_){
_start:
{
lean_object* v_res_2576_; 
v_res_2576_ = l_Std_Http_Body_Stream_tryRecv___lam__1(v___y_2572_, v___f_2573_, v_x_2574_);
lean_dec(v___y_2572_);
return v_res_2576_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___lam__2(lean_object* v___f_2577_, lean_object* v___y_2578_){
_start:
{
lean_object* v___f_2580_; lean_object* v___x_2581_; uint8_t v___x_2582_; lean_object* v___x_2583_; lean_object* v___x_2584_; 
lean_inc(v___y_2578_);
v___f_2580_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_tryRecv___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2580_, 0, v___y_2578_);
lean_closure_set(v___f_2580_, 1, v___f_2577_);
v___x_2581_ = lean_unsigned_to_nat(0u);
v___x_2582_ = 0;
v___x_2583_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_2578_);
v___x_2584_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2581_, v___x_2582_, v___x_2583_, v___f_2580_);
return v___x_2584_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___lam__2___boxed(lean_object* v___f_2585_, lean_object* v___y_2586_, lean_object* v___y_2587_){
_start:
{
lean_object* v_res_2588_; 
v_res_2588_ = l_Std_Http_Body_Stream_tryRecv___lam__2(v___f_2585_, v___y_2586_);
lean_dec(v___y_2586_);
return v_res_2588_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv(lean_object* v_stream_2592_){
_start:
{
lean_object* v___f_2594_; lean_object* v___x_2595_; 
v___f_2594_ = ((lean_object*)(l_Std_Http_Body_Stream_tryRecv___closed__1));
v___x_2595_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_2592_, v___f_2594_);
return v___x_2595_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___boxed(lean_object* v_stream_2596_, lean_object* v_a_2597_){
_start:
{
lean_object* v_res_2598_; 
v_res_2598_ = l_Std_Http_Body_Stream_tryRecv(v_stream_2596_);
return v_res_2598_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0___lam__0(lean_object* v_x_2599_){
_start:
{
uint8_t v___y_2602_; 
if (lean_obj_tag(v_x_2599_) == 0)
{
lean_object* v_a_2606_; lean_object* v___x_2608_; uint8_t v_isShared_2609_; uint8_t v_isSharedCheck_2614_; 
v_a_2606_ = lean_ctor_get(v_x_2599_, 0);
v_isSharedCheck_2614_ = !lean_is_exclusive(v_x_2599_);
if (v_isSharedCheck_2614_ == 0)
{
v___x_2608_ = v_x_2599_;
v_isShared_2609_ = v_isSharedCheck_2614_;
goto v_resetjp_2607_;
}
else
{
lean_inc(v_a_2606_);
lean_dec(v_x_2599_);
v___x_2608_ = lean_box(0);
v_isShared_2609_ = v_isSharedCheck_2614_;
goto v_resetjp_2607_;
}
v_resetjp_2607_:
{
lean_object* v___x_2611_; 
if (v_isShared_2609_ == 0)
{
v___x_2611_ = v___x_2608_;
goto v_reusejp_2610_;
}
else
{
lean_object* v_reuseFailAlloc_2613_; 
v_reuseFailAlloc_2613_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2613_, 0, v_a_2606_);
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
else
{
lean_object* v_a_2615_; lean_object* v_pendingProducer_2616_; 
v_a_2615_ = lean_ctor_get(v_x_2599_, 0);
lean_inc(v_a_2615_);
lean_dec_ref_known(v_x_2599_, 1);
v_pendingProducer_2616_ = lean_ctor_get(v_a_2615_, 0);
if (lean_obj_tag(v_pendingProducer_2616_) == 0)
{
lean_object* v_ended_2617_; 
v_ended_2617_ = lean_ctor_get(v_a_2615_, 4);
lean_inc(v_ended_2617_);
lean_dec(v_a_2615_);
if (lean_obj_tag(v_ended_2617_) == 0)
{
uint8_t v___x_2618_; 
v___x_2618_ = 0;
v___y_2602_ = v___x_2618_;
goto v___jp_2601_;
}
else
{
uint8_t v___x_2619_; 
lean_dec_ref_known(v_ended_2617_, 1);
v___x_2619_ = 1;
v___y_2602_ = v___x_2619_;
goto v___jp_2601_;
}
}
else
{
uint8_t v___x_2620_; 
lean_dec(v_a_2615_);
v___x_2620_ = 1;
v___y_2602_ = v___x_2620_;
goto v___jp_2601_;
}
}
v___jp_2601_:
{
lean_object* v___x_2603_; lean_object* v___x_2604_; lean_object* v___x_2605_; 
v___x_2603_ = lean_box(v___y_2602_);
v___x_2604_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2604_, 0, v___x_2603_);
v___x_2605_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2605_, 0, v___x_2604_);
return v___x_2605_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0___lam__0___boxed(lean_object* v_x_2621_, lean_object* v___y_2622_){
_start:
{
lean_object* v_res_2623_; 
v_res_2623_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0___lam__0(v_x_2621_);
return v_res_2623_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0(lean_object* v_a_2625_){
_start:
{
lean_object* v___f_2627_; lean_object* v___x_2628_; uint8_t v___x_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; 
v___f_2627_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0___closed__0));
v___x_2628_ = lean_unsigned_to_nat(0u);
v___x_2629_ = 0;
v___x_2630_ = lean_st_ref_get(v_a_2625_);
v___x_2631_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2631_, 0, v___x_2630_);
v___x_2632_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2632_, 0, v___x_2631_);
v___x_2633_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2628_, v___x_2629_, v___x_2632_, v___f_2627_);
return v___x_2633_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0___boxed(lean_object* v_a_2634_, lean_object* v___y_2635_){
_start:
{
lean_object* v_res_2636_; 
v_res_2636_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0(v_a_2634_);
lean_dec(v_a_2634_);
return v_res_2636_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__0(lean_object* v_x_2637_){
_start:
{
if (lean_obj_tag(v_x_2637_) == 0)
{
lean_object* v_a_2639_; lean_object* v___x_2641_; uint8_t v_isShared_2642_; uint8_t v_isSharedCheck_2647_; 
v_a_2639_ = lean_ctor_get(v_x_2637_, 0);
v_isSharedCheck_2647_ = !lean_is_exclusive(v_x_2637_);
if (v_isSharedCheck_2647_ == 0)
{
v___x_2641_ = v_x_2637_;
v_isShared_2642_ = v_isSharedCheck_2647_;
goto v_resetjp_2640_;
}
else
{
lean_inc(v_a_2639_);
lean_dec(v_x_2637_);
v___x_2641_ = lean_box(0);
v_isShared_2642_ = v_isSharedCheck_2647_;
goto v_resetjp_2640_;
}
v_resetjp_2640_:
{
lean_object* v___x_2644_; 
if (v_isShared_2642_ == 0)
{
v___x_2644_ = v___x_2641_;
goto v_reusejp_2643_;
}
else
{
lean_object* v_reuseFailAlloc_2646_; 
v_reuseFailAlloc_2646_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2646_, 0, v_a_2639_);
v___x_2644_ = v_reuseFailAlloc_2646_;
goto v_reusejp_2643_;
}
v_reusejp_2643_:
{
lean_object* v___x_2645_; 
v___x_2645_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2645_, 0, v___x_2644_);
return v___x_2645_;
}
}
}
else
{
lean_object* v_a_2648_; 
v_a_2648_ = lean_ctor_get(v_x_2637_, 0);
lean_inc(v_a_2648_);
lean_dec_ref_known(v_x_2637_, 1);
if (lean_obj_tag(v_a_2648_) == 0)
{
lean_object* v_a_2649_; lean_object* v___x_2651_; uint8_t v_isShared_2652_; uint8_t v_isSharedCheck_2657_; 
v_a_2649_ = lean_ctor_get(v_a_2648_, 0);
v_isSharedCheck_2657_ = !lean_is_exclusive(v_a_2648_);
if (v_isSharedCheck_2657_ == 0)
{
v___x_2651_ = v_a_2648_;
v_isShared_2652_ = v_isSharedCheck_2657_;
goto v_resetjp_2650_;
}
else
{
lean_inc(v_a_2649_);
lean_dec(v_a_2648_);
v___x_2651_ = lean_box(0);
v_isShared_2652_ = v_isSharedCheck_2657_;
goto v_resetjp_2650_;
}
v_resetjp_2650_:
{
lean_object* v___x_2654_; 
if (v_isShared_2652_ == 0)
{
v___x_2654_ = v___x_2651_;
goto v_reusejp_2653_;
}
else
{
lean_object* v_reuseFailAlloc_2656_; 
v_reuseFailAlloc_2656_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2656_, 0, v_a_2649_);
v___x_2654_ = v_reuseFailAlloc_2656_;
goto v_reusejp_2653_;
}
v_reusejp_2653_:
{
lean_object* v___x_2655_; 
v___x_2655_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2655_, 0, v___x_2654_);
return v___x_2655_;
}
}
}
else
{
lean_object* v_a_2658_; lean_object* v___x_2660_; uint8_t v_isShared_2661_; uint8_t v_isSharedCheck_2667_; 
v_a_2658_ = lean_ctor_get(v_a_2648_, 0);
v_isSharedCheck_2667_ = !lean_is_exclusive(v_a_2648_);
if (v_isSharedCheck_2667_ == 0)
{
v___x_2660_ = v_a_2648_;
v_isShared_2661_ = v_isSharedCheck_2667_;
goto v_resetjp_2659_;
}
else
{
lean_inc(v_a_2658_);
lean_dec(v_a_2648_);
v___x_2660_ = lean_box(0);
v_isShared_2661_ = v_isSharedCheck_2667_;
goto v_resetjp_2659_;
}
v_resetjp_2659_:
{
lean_object* v___x_2662_; lean_object* v___x_2664_; 
v___x_2662_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2662_, 0, v_a_2658_);
if (v_isShared_2661_ == 0)
{
lean_ctor_set(v___x_2660_, 0, v___x_2662_);
v___x_2664_ = v___x_2660_;
goto v_reusejp_2663_;
}
else
{
lean_object* v_reuseFailAlloc_2666_; 
v_reuseFailAlloc_2666_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2666_, 0, v___x_2662_);
v___x_2664_ = v_reuseFailAlloc_2666_;
goto v_reusejp_2663_;
}
v_reusejp_2663_:
{
lean_object* v___x_2665_; 
v___x_2665_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2665_, 0, v___x_2664_);
return v___x_2665_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__0___boxed(lean_object* v_x_2668_, lean_object* v___y_2669_){
_start:
{
lean_object* v_res_2670_; 
v_res_2670_ = l_Std_Http_Body_Stream_tryRecvBody___lam__0(v_x_2668_);
return v_res_2670_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__1(lean_object* v___y_2675_, lean_object* v___f_2676_, lean_object* v_x_2677_){
_start:
{
if (lean_obj_tag(v_x_2677_) == 0)
{
lean_object* v_a_2679_; lean_object* v___x_2681_; uint8_t v_isShared_2682_; uint8_t v_isSharedCheck_2687_; 
lean_dec_ref(v___f_2676_);
v_a_2679_ = lean_ctor_get(v_x_2677_, 0);
v_isSharedCheck_2687_ = !lean_is_exclusive(v_x_2677_);
if (v_isSharedCheck_2687_ == 0)
{
v___x_2681_ = v_x_2677_;
v_isShared_2682_ = v_isSharedCheck_2687_;
goto v_resetjp_2680_;
}
else
{
lean_inc(v_a_2679_);
lean_dec(v_x_2677_);
v___x_2681_ = lean_box(0);
v_isShared_2682_ = v_isSharedCheck_2687_;
goto v_resetjp_2680_;
}
v_resetjp_2680_:
{
lean_object* v___x_2684_; 
if (v_isShared_2682_ == 0)
{
v___x_2684_ = v___x_2681_;
goto v_reusejp_2683_;
}
else
{
lean_object* v_reuseFailAlloc_2686_; 
v_reuseFailAlloc_2686_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2686_, 0, v_a_2679_);
v___x_2684_ = v_reuseFailAlloc_2686_;
goto v_reusejp_2683_;
}
v_reusejp_2683_:
{
lean_object* v___x_2685_; 
v___x_2685_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2685_, 0, v___x_2684_);
return v___x_2685_;
}
}
}
else
{
lean_object* v_a_2688_; uint8_t v___x_2689_; 
v_a_2688_ = lean_ctor_get(v_x_2677_, 0);
lean_inc(v_a_2688_);
lean_dec_ref_known(v_x_2677_, 1);
v___x_2689_ = lean_unbox(v_a_2688_);
lean_dec(v_a_2688_);
if (v___x_2689_ == 0)
{
lean_object* v___x_2690_; 
lean_dec_ref(v___f_2676_);
v___x_2690_ = ((lean_object*)(l_Std_Http_Body_Stream_tryRecvBody___lam__1___closed__1));
return v___x_2690_;
}
else
{
lean_object* v___x_2691_; uint8_t v___x_2692_; lean_object* v___x_2693_; lean_object* v___x_2694_; 
v___x_2691_ = lean_unsigned_to_nat(0u);
v___x_2692_ = 0;
v___x_2693_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0(v___y_2675_);
v___x_2694_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2691_, v___x_2692_, v___x_2693_, v___f_2676_);
return v___x_2694_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__1___boxed(lean_object* v___y_2695_, lean_object* v___f_2696_, lean_object* v_x_2697_, lean_object* v___y_2698_){
_start:
{
lean_object* v_res_2699_; 
v_res_2699_ = l_Std_Http_Body_Stream_tryRecvBody___lam__1(v___y_2695_, v___f_2696_, v_x_2697_);
lean_dec(v___y_2695_);
return v_res_2699_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__2(lean_object* v___y_2700_, lean_object* v___f_2701_, lean_object* v_x_2702_){
_start:
{
if (lean_obj_tag(v_x_2702_) == 0)
{
lean_object* v_a_2704_; lean_object* v___x_2706_; uint8_t v_isShared_2707_; uint8_t v_isSharedCheck_2712_; 
lean_dec_ref(v___f_2701_);
v_a_2704_ = lean_ctor_get(v_x_2702_, 0);
v_isSharedCheck_2712_ = !lean_is_exclusive(v_x_2702_);
if (v_isSharedCheck_2712_ == 0)
{
v___x_2706_ = v_x_2702_;
v_isShared_2707_ = v_isSharedCheck_2712_;
goto v_resetjp_2705_;
}
else
{
lean_inc(v_a_2704_);
lean_dec(v_x_2702_);
v___x_2706_ = lean_box(0);
v_isShared_2707_ = v_isSharedCheck_2712_;
goto v_resetjp_2705_;
}
v_resetjp_2705_:
{
lean_object* v___x_2709_; 
if (v_isShared_2707_ == 0)
{
v___x_2709_ = v___x_2706_;
goto v_reusejp_2708_;
}
else
{
lean_object* v_reuseFailAlloc_2711_; 
v_reuseFailAlloc_2711_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2711_, 0, v_a_2704_);
v___x_2709_ = v_reuseFailAlloc_2711_;
goto v_reusejp_2708_;
}
v_reusejp_2708_:
{
lean_object* v___x_2710_; 
v___x_2710_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2710_, 0, v___x_2709_);
return v___x_2710_;
}
}
}
else
{
lean_object* v___x_2713_; uint8_t v___x_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; 
lean_dec_ref_known(v_x_2702_, 1);
v___x_2713_ = lean_unsigned_to_nat(0u);
v___x_2714_ = 0;
v___x_2715_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0(v___y_2700_);
v___x_2716_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2713_, v___x_2714_, v___x_2715_, v___f_2701_);
return v___x_2716_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__2___boxed(lean_object* v___y_2717_, lean_object* v___f_2718_, lean_object* v_x_2719_, lean_object* v___y_2720_){
_start:
{
lean_object* v_res_2721_; 
v_res_2721_ = l_Std_Http_Body_Stream_tryRecvBody___lam__2(v___y_2717_, v___f_2718_, v_x_2719_);
lean_dec(v___y_2717_);
return v_res_2721_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__3(lean_object* v___f_2722_, lean_object* v___y_2723_){
_start:
{
lean_object* v___f_2725_; lean_object* v___f_2726_; lean_object* v___x_2727_; uint8_t v___x_2728_; lean_object* v___x_2729_; lean_object* v___x_2730_; 
lean_inc_n(v___y_2723_, 2);
v___f_2725_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_tryRecvBody___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2725_, 0, v___y_2723_);
lean_closure_set(v___f_2725_, 1, v___f_2722_);
v___f_2726_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_tryRecvBody___lam__2___boxed), 4, 2);
lean_closure_set(v___f_2726_, 0, v___y_2723_);
lean_closure_set(v___f_2726_, 1, v___f_2725_);
v___x_2727_ = lean_unsigned_to_nat(0u);
v___x_2728_ = 0;
v___x_2729_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_2723_);
v___x_2730_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2727_, v___x_2728_, v___x_2729_, v___f_2726_);
return v___x_2730_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__3___boxed(lean_object* v___f_2731_, lean_object* v___y_2732_, lean_object* v___y_2733_){
_start:
{
lean_object* v_res_2734_; 
v_res_2734_ = l_Std_Http_Body_Stream_tryRecvBody___lam__3(v___f_2731_, v___y_2732_);
lean_dec(v___y_2732_);
return v_res_2734_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody(lean_object* v_stream_2738_){
_start:
{
lean_object* v___f_2740_; lean_object* v___x_2741_; 
v___f_2740_ = ((lean_object*)(l_Std_Http_Body_Stream_tryRecvBody___closed__1));
v___x_2741_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_2738_, v___f_2740_);
return v___x_2741_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___boxed(lean_object* v_stream_2742_, lean_object* v_a_2743_){
_start:
{
lean_object* v_res_2744_; 
v_res_2744_ = l_Std_Http_Body_Stream_tryRecvBody(v_stream_2742_);
return v_res_2744_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__0(lean_object* v_a_2745_){
_start:
{
lean_object* v___x_2747_; lean_object* v_pendingProducer_2748_; lean_object* v_pendingConsumer_2749_; lean_object* v_interestWaiter_2750_; lean_object* v_closedWaiter_2751_; lean_object* v_ended_2752_; lean_object* v_knownSize_2753_; lean_object* v_pendingIncomplete_2754_; uint8_t v_closeAfterProducer_2755_; lean_object* v___x_2757_; uint8_t v_isShared_2758_; uint8_t v_isSharedCheck_2792_; 
v___x_2747_ = lean_st_ref_get(v_a_2745_);
v_pendingProducer_2748_ = lean_ctor_get(v___x_2747_, 0);
v_pendingConsumer_2749_ = lean_ctor_get(v___x_2747_, 1);
v_interestWaiter_2750_ = lean_ctor_get(v___x_2747_, 2);
v_closedWaiter_2751_ = lean_ctor_get(v___x_2747_, 3);
v_ended_2752_ = lean_ctor_get(v___x_2747_, 4);
v_knownSize_2753_ = lean_ctor_get(v___x_2747_, 5);
v_pendingIncomplete_2754_ = lean_ctor_get(v___x_2747_, 6);
v_closeAfterProducer_2755_ = lean_ctor_get_uint8(v___x_2747_, sizeof(void*)*7);
v_isSharedCheck_2792_ = !lean_is_exclusive(v___x_2747_);
if (v_isSharedCheck_2792_ == 0)
{
v___x_2757_ = v___x_2747_;
v_isShared_2758_ = v_isSharedCheck_2792_;
goto v_resetjp_2756_;
}
else
{
lean_inc(v_pendingIncomplete_2754_);
lean_inc(v_knownSize_2753_);
lean_inc(v_ended_2752_);
lean_inc(v_closedWaiter_2751_);
lean_inc(v_interestWaiter_2750_);
lean_inc(v_pendingConsumer_2749_);
lean_inc(v_pendingProducer_2748_);
lean_dec(v___x_2747_);
v___x_2757_ = lean_box(0);
v_isShared_2758_ = v_isSharedCheck_2792_;
goto v_resetjp_2756_;
}
v_resetjp_2756_:
{
lean_object* v___y_2760_; lean_object* v___y_2761_; lean_object* v_closedWaiter_2762_; lean_object* v___y_2763_; lean_object* v___y_2770_; lean_object* v_interestWaiter_2771_; lean_object* v___y_2772_; lean_object* v_pendingConsumer_2779_; lean_object* v___y_2780_; 
if (lean_obj_tag(v_pendingConsumer_2749_) == 0)
{
v_pendingConsumer_2779_ = v_pendingConsumer_2749_;
v___y_2780_ = v_a_2745_;
goto v___jp_2778_;
}
else
{
lean_object* v_val_2786_; 
v_val_2786_ = lean_ctor_get(v_pendingConsumer_2749_, 0);
if (lean_obj_tag(v_val_2786_) == 0)
{
v_pendingConsumer_2779_ = v_pendingConsumer_2749_;
v___y_2780_ = v_a_2745_;
goto v___jp_2778_;
}
else
{
lean_object* v_finished_2787_; lean_object* v_finished_2788_; lean_object* v___x_2789_; uint8_t v___x_2790_; 
v_finished_2787_ = lean_ctor_get(v_val_2786_, 0);
v_finished_2788_ = lean_ctor_get(v_finished_2787_, 0);
v___x_2789_ = lean_st_ref_get(v_finished_2788_);
v___x_2790_ = lean_unbox(v___x_2789_);
lean_dec(v___x_2789_);
if (v___x_2790_ == 0)
{
v_pendingConsumer_2779_ = v_pendingConsumer_2749_;
v___y_2780_ = v_a_2745_;
goto v___jp_2778_;
}
else
{
lean_object* v___x_2791_; 
lean_dec_ref_known(v_pendingConsumer_2749_, 1);
v___x_2791_ = lean_box(0);
v_pendingConsumer_2779_ = v___x_2791_;
v___y_2780_ = v_a_2745_;
goto v___jp_2778_;
}
}
}
v___jp_2759_:
{
lean_object* v___x_2765_; 
if (v_isShared_2758_ == 0)
{
lean_ctor_set(v___x_2757_, 3, v_closedWaiter_2762_);
lean_ctor_set(v___x_2757_, 2, v___y_2760_);
lean_ctor_set(v___x_2757_, 1, v___y_2761_);
v___x_2765_ = v___x_2757_;
goto v_reusejp_2764_;
}
else
{
lean_object* v_reuseFailAlloc_2768_; 
v_reuseFailAlloc_2768_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2768_, 0, v_pendingProducer_2748_);
lean_ctor_set(v_reuseFailAlloc_2768_, 1, v___y_2761_);
lean_ctor_set(v_reuseFailAlloc_2768_, 2, v___y_2760_);
lean_ctor_set(v_reuseFailAlloc_2768_, 3, v_closedWaiter_2762_);
lean_ctor_set(v_reuseFailAlloc_2768_, 4, v_ended_2752_);
lean_ctor_set(v_reuseFailAlloc_2768_, 5, v_knownSize_2753_);
lean_ctor_set(v_reuseFailAlloc_2768_, 6, v_pendingIncomplete_2754_);
lean_ctor_set_uint8(v_reuseFailAlloc_2768_, sizeof(void*)*7, v_closeAfterProducer_2755_);
v___x_2765_ = v_reuseFailAlloc_2768_;
goto v_reusejp_2764_;
}
v_reusejp_2764_:
{
lean_object* v___x_2766_; lean_object* v___x_2767_; 
v___x_2766_ = lean_box(0);
v___x_2767_ = lean_st_ref_swap(v___y_2763_, v___x_2765_);
lean_dec(v___x_2767_);
return v___x_2766_;
}
}
v___jp_2769_:
{
if (lean_obj_tag(v_closedWaiter_2751_) == 0)
{
v___y_2760_ = v_interestWaiter_2771_;
v___y_2761_ = v___y_2770_;
v_closedWaiter_2762_ = v_closedWaiter_2751_;
v___y_2763_ = v___y_2772_;
goto v___jp_2759_;
}
else
{
lean_object* v_val_2773_; lean_object* v_finished_2774_; lean_object* v___x_2775_; uint8_t v___x_2776_; 
v_val_2773_ = lean_ctor_get(v_closedWaiter_2751_, 0);
v_finished_2774_ = lean_ctor_get(v_val_2773_, 0);
v___x_2775_ = lean_st_ref_get(v_finished_2774_);
v___x_2776_ = lean_unbox(v___x_2775_);
lean_dec(v___x_2775_);
if (v___x_2776_ == 0)
{
v___y_2760_ = v_interestWaiter_2771_;
v___y_2761_ = v___y_2770_;
v_closedWaiter_2762_ = v_closedWaiter_2751_;
v___y_2763_ = v___y_2772_;
goto v___jp_2759_;
}
else
{
lean_object* v___x_2777_; 
lean_dec_ref_known(v_closedWaiter_2751_, 1);
v___x_2777_ = lean_box(0);
v___y_2760_ = v_interestWaiter_2771_;
v___y_2761_ = v___y_2770_;
v_closedWaiter_2762_ = v___x_2777_;
v___y_2763_ = v___y_2772_;
goto v___jp_2759_;
}
}
}
v___jp_2778_:
{
if (lean_obj_tag(v_interestWaiter_2750_) == 0)
{
v___y_2770_ = v_pendingConsumer_2779_;
v_interestWaiter_2771_ = v_interestWaiter_2750_;
v___y_2772_ = v___y_2780_;
goto v___jp_2769_;
}
else
{
lean_object* v_val_2781_; lean_object* v_finished_2782_; lean_object* v___x_2783_; uint8_t v___x_2784_; 
v_val_2781_ = lean_ctor_get(v_interestWaiter_2750_, 0);
v_finished_2782_ = lean_ctor_get(v_val_2781_, 0);
v___x_2783_ = lean_st_ref_get(v_finished_2782_);
v___x_2784_ = lean_unbox(v___x_2783_);
lean_dec(v___x_2783_);
if (v___x_2784_ == 0)
{
v___y_2770_ = v_pendingConsumer_2779_;
v_interestWaiter_2771_ = v_interestWaiter_2750_;
v___y_2772_ = v___y_2780_;
goto v___jp_2769_;
}
else
{
lean_object* v___x_2785_; 
lean_dec_ref_known(v_interestWaiter_2750_, 1);
v___x_2785_ = lean_box(0);
v___y_2770_ = v_pendingConsumer_2779_;
v_interestWaiter_2771_ = v___x_2785_;
v___y_2772_ = v___y_2780_;
goto v___jp_2769_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__0___boxed(lean_object* v_a_2793_, lean_object* v___y_2794_){
_start:
{
lean_object* v_res_2795_; 
v_res_2795_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__0(v_a_2793_);
lean_dec(v_a_2793_);
return v_res_2795_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__2(lean_object* v_a_2796_){
_start:
{
lean_object* v___x_2798_; lean_object* v_interestWaiter_2799_; 
v___x_2798_ = lean_st_ref_get(v_a_2796_);
v_interestWaiter_2799_ = lean_ctor_get(v___x_2798_, 2);
lean_inc(v_interestWaiter_2799_);
if (lean_obj_tag(v_interestWaiter_2799_) == 0)
{
lean_object* v___x_2800_; 
lean_dec(v___x_2798_);
v___x_2800_ = lean_box(0);
return v___x_2800_;
}
else
{
lean_object* v_pendingProducer_2801_; lean_object* v_pendingConsumer_2802_; lean_object* v_closedWaiter_2803_; lean_object* v_ended_2804_; lean_object* v_knownSize_2805_; lean_object* v_pendingIncomplete_2806_; uint8_t v_closeAfterProducer_2807_; lean_object* v___x_2809_; uint8_t v_isShared_2810_; uint8_t v_isSharedCheck_2820_; 
v_pendingProducer_2801_ = lean_ctor_get(v___x_2798_, 0);
v_pendingConsumer_2802_ = lean_ctor_get(v___x_2798_, 1);
v_closedWaiter_2803_ = lean_ctor_get(v___x_2798_, 3);
v_ended_2804_ = lean_ctor_get(v___x_2798_, 4);
v_knownSize_2805_ = lean_ctor_get(v___x_2798_, 5);
v_pendingIncomplete_2806_ = lean_ctor_get(v___x_2798_, 6);
v_closeAfterProducer_2807_ = lean_ctor_get_uint8(v___x_2798_, sizeof(void*)*7);
v_isSharedCheck_2820_ = !lean_is_exclusive(v___x_2798_);
if (v_isSharedCheck_2820_ == 0)
{
lean_object* v_unused_2821_; 
v_unused_2821_ = lean_ctor_get(v___x_2798_, 2);
lean_dec(v_unused_2821_);
v___x_2809_ = v___x_2798_;
v_isShared_2810_ = v_isSharedCheck_2820_;
goto v_resetjp_2808_;
}
else
{
lean_inc(v_pendingIncomplete_2806_);
lean_inc(v_knownSize_2805_);
lean_inc(v_ended_2804_);
lean_inc(v_closedWaiter_2803_);
lean_inc(v_pendingConsumer_2802_);
lean_inc(v_pendingProducer_2801_);
lean_dec(v___x_2798_);
v___x_2809_ = lean_box(0);
v_isShared_2810_ = v_isSharedCheck_2820_;
goto v_resetjp_2808_;
}
v_resetjp_2808_:
{
lean_object* v_val_2811_; uint8_t v___x_2812_; uint8_t v___x_2813_; lean_object* v___x_2814_; lean_object* v___x_2816_; 
v_val_2811_ = lean_ctor_get(v_interestWaiter_2799_, 0);
lean_inc(v_val_2811_);
lean_dec_ref_known(v_interestWaiter_2799_, 1);
v___x_2812_ = 1;
v___x_2813_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_resolveInterestWaiter(v_val_2811_, v___x_2812_);
lean_dec(v_val_2811_);
v___x_2814_ = lean_box(0);
if (v_isShared_2810_ == 0)
{
lean_ctor_set(v___x_2809_, 2, v___x_2814_);
v___x_2816_ = v___x_2809_;
goto v_reusejp_2815_;
}
else
{
lean_object* v_reuseFailAlloc_2819_; 
v_reuseFailAlloc_2819_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2819_, 0, v_pendingProducer_2801_);
lean_ctor_set(v_reuseFailAlloc_2819_, 1, v_pendingConsumer_2802_);
lean_ctor_set(v_reuseFailAlloc_2819_, 2, v___x_2814_);
lean_ctor_set(v_reuseFailAlloc_2819_, 3, v_closedWaiter_2803_);
lean_ctor_set(v_reuseFailAlloc_2819_, 4, v_ended_2804_);
lean_ctor_set(v_reuseFailAlloc_2819_, 5, v_knownSize_2805_);
lean_ctor_set(v_reuseFailAlloc_2819_, 6, v_pendingIncomplete_2806_);
lean_ctor_set_uint8(v_reuseFailAlloc_2819_, sizeof(void*)*7, v_closeAfterProducer_2807_);
v___x_2816_ = v_reuseFailAlloc_2819_;
goto v_reusejp_2815_;
}
v_reusejp_2815_:
{
lean_object* v___x_2817_; lean_object* v___x_2818_; 
v___x_2817_ = lean_box(0);
v___x_2818_ = lean_st_ref_swap(v_a_2796_, v___x_2816_);
lean_dec(v___x_2818_);
return v___x_2817_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__2___boxed(lean_object* v_a_2822_, lean_object* v___y_2823_){
_start:
{
lean_object* v_res_2824_; 
v_res_2824_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__2(v_a_2822_);
lean_dec(v_a_2822_);
return v_res_2824_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3___redArg(lean_object* v_mutex_2825_, lean_object* v_k_2826_){
_start:
{
lean_object* v_ref_2828_; lean_object* v_mutex_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; 
v_ref_2828_ = lean_ctor_get(v_mutex_2825_, 0);
lean_inc(v_ref_2828_);
v_mutex_2829_ = lean_ctor_get(v_mutex_2825_, 1);
lean_inc(v_mutex_2829_);
lean_dec_ref(v_mutex_2825_);
v___x_2830_ = lean_io_basemutex_lock(v_mutex_2829_);
v___x_2831_ = lean_apply_2(v_k_2826_, v_ref_2828_, lean_box(0));
v___x_2832_ = lean_io_basemutex_unlock(v_mutex_2829_);
lean_dec(v_mutex_2829_);
return v___x_2831_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3___redArg___boxed(lean_object* v_mutex_2833_, lean_object* v_k_2834_, lean_object* v___y_2835_){
_start:
{
lean_object* v_res_2836_; 
v_res_2836_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3___redArg(v_mutex_2833_, v_k_2834_);
return v_res_2836_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3(lean_object* v_00_u03b1_2837_, lean_object* v_00_u03b2_2838_, lean_object* v_mutex_2839_, lean_object* v_k_2840_){
_start:
{
lean_object* v___x_2842_; 
v___x_2842_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3___redArg(v_mutex_2839_, v_k_2840_);
return v___x_2842_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3___boxed(lean_object* v_00_u03b1_2843_, lean_object* v_00_u03b2_2844_, lean_object* v_mutex_2845_, lean_object* v_k_2846_, lean_object* v___y_2847_){
_start:
{
lean_object* v_res_2848_; 
v_res_2848_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3(v_00_u03b1_2843_, v_00_u03b2_2844_, v_mutex_2845_, v_k_2846_);
return v_res_2848_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__0(lean_object* v_x_2854_){
_start:
{
if (lean_obj_tag(v_x_2854_) == 0)
{
lean_object* v___x_2855_; 
v___x_2855_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__0___closed__2));
return v___x_2855_;
}
else
{
lean_object* v_val_2856_; 
v_val_2856_ = lean_ctor_get(v_x_2854_, 0);
lean_inc(v_val_2856_);
return v_val_2856_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__0___boxed(lean_object* v_x_2857_){
_start:
{
lean_object* v_res_2858_; 
v_res_2858_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__0(v_x_2857_);
lean_dec(v_x_2857_);
return v_res_2858_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1___lam__0(lean_object* v___x_2859_, lean_object* v___y_2860_){
_start:
{
return v___x_2859_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1___lam__0___boxed(lean_object* v___x_2862_, lean_object* v___y_2863_, lean_object* v___y_2864_){
_start:
{
lean_object* v_res_2865_; 
v_res_2865_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1___lam__0(v___x_2862_, v___y_2863_);
lean_dec(v___y_2863_);
return v_res_2865_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1_spec__4(lean_object* v_w_2866_, lean_object* v_lose_2867_, lean_object* v___y_2868_){
_start:
{
lean_object* v_finished_2870_; lean_object* v_promise_2871_; lean_object* v___x_2872_; uint8_t v___y_2874_; uint8_t v___x_2881_; 
v_finished_2870_ = lean_ctor_get(v_w_2866_, 0);
v_promise_2871_ = lean_ctor_get(v_w_2866_, 1);
v___x_2872_ = lean_st_ref_take(v_finished_2870_);
v___x_2881_ = lean_unbox(v___x_2872_);
lean_dec(v___x_2872_);
if (v___x_2881_ == 0)
{
uint8_t v___x_2882_; 
v___x_2882_ = 1;
v___y_2874_ = v___x_2882_;
goto v___jp_2873_;
}
else
{
uint8_t v___x_2883_; 
v___x_2883_ = 0;
v___y_2874_ = v___x_2883_;
goto v___jp_2873_;
}
v___jp_2873_:
{
uint8_t v___x_2875_; lean_object* v___x_2876_; lean_object* v___x_2877_; 
v___x_2875_ = 1;
v___x_2876_ = lean_box(v___x_2875_);
v___x_2877_ = lean_st_ref_put(v_finished_2870_, v___x_2876_);
if (v___y_2874_ == 0)
{
lean_object* v___x_2878_; 
lean_inc(v___y_2868_);
v___x_2878_ = lean_apply_2(v_lose_2867_, v___y_2868_, lean_box(0));
return v___x_2878_;
}
else
{
lean_object* v___x_2879_; lean_object* v___x_2880_; 
lean_dec_ref(v_lose_2867_);
v___x_2879_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__0));
v___x_2880_ = lean_io_promise_resolve(v___x_2879_, v_promise_2871_);
return v___x_2880_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1_spec__4___boxed(lean_object* v_w_2884_, lean_object* v_lose_2885_, lean_object* v___y_2886_, lean_object* v___y_2887_){
_start:
{
lean_object* v_res_2888_; 
v_res_2888_ = l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1_spec__4(v_w_2884_, v_lose_2885_, v___y_2886_);
lean_dec(v___y_2886_);
lean_dec_ref(v_w_2884_);
return v_res_2888_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1(lean_object* v_ending_2891_, lean_object* v_a_2892_){
_start:
{
lean_object* v___x_2894_; lean_object* v_ended_2895_; 
v___x_2894_ = lean_st_ref_get(v_a_2892_);
v_ended_2895_ = lean_ctor_get(v___x_2894_, 4);
if (lean_obj_tag(v_ended_2895_) == 0)
{
lean_object* v_pendingProducer_2896_; lean_object* v_pendingConsumer_2897_; lean_object* v_interestWaiter_2898_; lean_object* v_closedWaiter_2899_; lean_object* v_knownSize_2900_; lean_object* v_pendingIncomplete_2901_; lean_object* v___x_2903_; uint8_t v_isShared_2904_; uint8_t v_isSharedCheck_3007_; 
v_pendingProducer_2896_ = lean_ctor_get(v___x_2894_, 0);
v_pendingConsumer_2897_ = lean_ctor_get(v___x_2894_, 1);
v_interestWaiter_2898_ = lean_ctor_get(v___x_2894_, 2);
v_closedWaiter_2899_ = lean_ctor_get(v___x_2894_, 3);
v_knownSize_2900_ = lean_ctor_get(v___x_2894_, 5);
v_pendingIncomplete_2901_ = lean_ctor_get(v___x_2894_, 6);
v_isSharedCheck_3007_ = !lean_is_exclusive(v___x_2894_);
if (v_isSharedCheck_3007_ == 0)
{
lean_object* v_unused_3008_; 
v_unused_3008_ = lean_ctor_get(v___x_2894_, 4);
lean_dec(v_unused_3008_);
v___x_2903_ = v___x_2894_;
v_isShared_2904_ = v_isSharedCheck_3007_;
goto v_resetjp_2902_;
}
else
{
lean_inc(v_pendingIncomplete_2901_);
lean_inc(v_knownSize_2900_);
lean_inc(v_closedWaiter_2899_);
lean_inc(v_interestWaiter_2898_);
lean_inc(v_pendingConsumer_2897_);
lean_inc(v_pendingProducer_2896_);
lean_dec(v___x_2894_);
v___x_2903_ = lean_box(0);
v_isShared_2904_ = v_isSharedCheck_3007_;
goto v_resetjp_2902_;
}
v_resetjp_2902_:
{
uint8_t v___x_2905_; lean_object* v___y_2907_; lean_object* v___y_2908_; lean_object* v___y_2909_; lean_object* v___y_2935_; lean_object* v___y_2936_; lean_object* v___y_2937_; lean_object* v___y_2943_; lean_object* v___y_2944_; lean_object* v___y_2945_; lean_object* v_leftover_2950_; lean_object* v_knownSize_2951_; lean_object* v___y_2952_; lean_object* v___y_2956_; lean_object* v___y_2957_; lean_object* v___y_2958_; lean_object* v___y_2961_; 
v___x_2905_ = 0;
if (lean_obj_tag(v_pendingProducer_2896_) == 0)
{
if (lean_obj_tag(v_pendingIncomplete_2901_) == 0)
{
lean_object* v___x_2991_; 
v___x_2991_ = lean_box(0);
v___y_2961_ = v___x_2991_;
goto v___jp_2960_;
}
else
{
lean_object* v_val_2992_; lean_object* v___x_2994_; uint8_t v_isShared_2995_; uint8_t v_isSharedCheck_3005_; 
v_val_2992_ = lean_ctor_get(v_pendingIncomplete_2901_, 0);
v_isSharedCheck_3005_ = !lean_is_exclusive(v_pendingIncomplete_2901_);
if (v_isSharedCheck_3005_ == 0)
{
v___x_2994_ = v_pendingIncomplete_2901_;
v_isShared_2995_ = v_isSharedCheck_3005_;
goto v_resetjp_2993_;
}
else
{
lean_inc(v_val_2992_);
lean_dec(v_pendingIncomplete_2901_);
v___x_2994_ = lean_box(0);
v_isShared_2995_ = v_isSharedCheck_3005_;
goto v_resetjp_2993_;
}
v_resetjp_2993_:
{
lean_object* v___x_2996_; lean_object* v_data_2997_; lean_object* v___x_2998_; lean_object* v___x_2999_; uint8_t v___x_3000_; 
v___x_2996_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Incomplete_toChunk(v_val_2992_);
v_data_2997_ = lean_ctor_get(v___x_2996_, 0);
v___x_2998_ = lean_unsigned_to_nat(0u);
v___x_2999_ = lean_byte_array_size(v_data_2997_);
v___x_3000_ = lean_nat_dec_lt(v___x_2998_, v___x_2999_);
if (v___x_3000_ == 0)
{
lean_object* v___x_3001_; 
lean_dec_ref(v___x_2996_);
lean_del_object(v___x_2994_);
v___x_3001_ = lean_box(0);
v___y_2961_ = v___x_3001_;
goto v___jp_2960_;
}
else
{
lean_object* v___x_3003_; 
if (v_isShared_2995_ == 0)
{
lean_ctor_set(v___x_2994_, 0, v___x_2996_);
v___x_3003_ = v___x_2994_;
goto v_reusejp_3002_;
}
else
{
lean_object* v_reuseFailAlloc_3004_; 
v_reuseFailAlloc_3004_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3004_, 0, v___x_2996_);
v___x_3003_ = v_reuseFailAlloc_3004_;
goto v_reusejp_3002_;
}
v_reusejp_3002_:
{
v___y_2961_ = v___x_3003_;
goto v___jp_2960_;
}
}
}
}
}
else
{
lean_object* v___x_3006_; 
lean_dec(v_pendingIncomplete_2901_);
v___x_3006_ = lean_box(0);
v___y_2961_ = v___x_3006_;
goto v___jp_2960_;
}
v___jp_2906_:
{
if (lean_obj_tag(v___y_2907_) == 0)
{
lean_object* v___x_2910_; lean_object* v___x_2911_; lean_object* v___x_2913_; 
v___x_2910_ = lean_box(0);
v___x_2911_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2911_, 0, v_ending_2891_);
if (v_isShared_2904_ == 0)
{
lean_ctor_set(v___x_2903_, 6, v___x_2910_);
lean_ctor_set(v___x_2903_, 5, v___y_2908_);
lean_ctor_set(v___x_2903_, 4, v___x_2911_);
lean_ctor_set(v___x_2903_, 3, v___x_2910_);
lean_ctor_set(v___x_2903_, 2, v___x_2910_);
lean_ctor_set(v___x_2903_, 1, v___x_2910_);
lean_ctor_set(v___x_2903_, 0, v___x_2910_);
v___x_2913_ = v___x_2903_;
goto v_reusejp_2912_;
}
else
{
lean_object* v_reuseFailAlloc_2916_; 
v_reuseFailAlloc_2916_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2916_, 0, v___x_2910_);
lean_ctor_set(v_reuseFailAlloc_2916_, 1, v___x_2910_);
lean_ctor_set(v_reuseFailAlloc_2916_, 2, v___x_2910_);
lean_ctor_set(v_reuseFailAlloc_2916_, 3, v___x_2910_);
lean_ctor_set(v_reuseFailAlloc_2916_, 4, v___x_2911_);
lean_ctor_set(v_reuseFailAlloc_2916_, 5, v___y_2908_);
lean_ctor_set(v_reuseFailAlloc_2916_, 6, v___x_2910_);
v___x_2913_ = v_reuseFailAlloc_2916_;
goto v_reusejp_2912_;
}
v_reusejp_2912_:
{
lean_object* v___x_2914_; lean_object* v___x_2915_; 
lean_ctor_set_uint8(v___x_2913_, sizeof(void*)*7, v___x_2905_);
v___x_2914_ = lean_box(0);
v___x_2915_ = lean_st_ref_swap(v___y_2909_, v___x_2913_);
lean_dec(v___x_2915_);
return v___x_2914_;
}
}
else
{
lean_object* v_val_2917_; lean_object* v___x_2919_; uint8_t v_isShared_2920_; uint8_t v_isSharedCheck_2933_; 
v_val_2917_ = lean_ctor_get(v___y_2907_, 0);
v_isSharedCheck_2933_ = !lean_is_exclusive(v___y_2907_);
if (v_isSharedCheck_2933_ == 0)
{
v___x_2919_ = v___y_2907_;
v_isShared_2920_ = v_isSharedCheck_2933_;
goto v_resetjp_2918_;
}
else
{
lean_inc(v_val_2917_);
lean_dec(v___y_2907_);
v___x_2919_ = lean_box(0);
v_isShared_2920_ = v_isSharedCheck_2933_;
goto v_resetjp_2918_;
}
v_resetjp_2918_:
{
lean_object* v___x_2921_; lean_object* v___x_2922_; lean_object* v___x_2924_; 
v___x_2921_ = lean_io_promise_new();
v___x_2922_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2922_, 0, v_val_2917_);
lean_ctor_set(v___x_2922_, 1, v___x_2921_);
if (v_isShared_2920_ == 0)
{
lean_ctor_set(v___x_2919_, 0, v___x_2922_);
v___x_2924_ = v___x_2919_;
goto v_reusejp_2923_;
}
else
{
lean_object* v_reuseFailAlloc_2932_; 
v_reuseFailAlloc_2932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2932_, 0, v___x_2922_);
v___x_2924_ = v_reuseFailAlloc_2932_;
goto v_reusejp_2923_;
}
v_reusejp_2923_:
{
lean_object* v___x_2925_; lean_object* v___x_2926_; lean_object* v___x_2928_; 
v___x_2925_ = lean_box(0);
v___x_2926_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2926_, 0, v_ending_2891_);
if (v_isShared_2904_ == 0)
{
lean_ctor_set(v___x_2903_, 6, v___x_2925_);
lean_ctor_set(v___x_2903_, 5, v___y_2908_);
lean_ctor_set(v___x_2903_, 4, v___x_2926_);
lean_ctor_set(v___x_2903_, 3, v___x_2925_);
lean_ctor_set(v___x_2903_, 2, v___x_2925_);
lean_ctor_set(v___x_2903_, 1, v___x_2925_);
lean_ctor_set(v___x_2903_, 0, v___x_2924_);
v___x_2928_ = v___x_2903_;
goto v_reusejp_2927_;
}
else
{
lean_object* v_reuseFailAlloc_2931_; 
v_reuseFailAlloc_2931_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2931_, 0, v___x_2924_);
lean_ctor_set(v_reuseFailAlloc_2931_, 1, v___x_2925_);
lean_ctor_set(v_reuseFailAlloc_2931_, 2, v___x_2925_);
lean_ctor_set(v_reuseFailAlloc_2931_, 3, v___x_2925_);
lean_ctor_set(v_reuseFailAlloc_2931_, 4, v___x_2926_);
lean_ctor_set(v_reuseFailAlloc_2931_, 5, v___y_2908_);
lean_ctor_set(v_reuseFailAlloc_2931_, 6, v___x_2925_);
v___x_2928_ = v_reuseFailAlloc_2931_;
goto v_reusejp_2927_;
}
v_reusejp_2927_:
{
lean_object* v___x_2929_; lean_object* v___x_2930_; 
lean_ctor_set_uint8(v___x_2928_, sizeof(void*)*7, v___x_2905_);
v___x_2929_ = lean_box(0);
v___x_2930_ = lean_st_ref_swap(v___y_2909_, v___x_2928_);
lean_dec(v___x_2930_);
return v___x_2929_;
}
}
}
}
}
v___jp_2934_:
{
if (lean_obj_tag(v_pendingProducer_2896_) == 0)
{
v___y_2907_ = v___y_2935_;
v___y_2908_ = v___y_2936_;
v___y_2909_ = v___y_2937_;
goto v___jp_2906_;
}
else
{
lean_object* v_val_2938_; lean_object* v_done_2939_; lean_object* v___x_2940_; lean_object* v___x_2941_; 
v_val_2938_ = lean_ctor_get(v_pendingProducer_2896_, 0);
lean_inc(v_val_2938_);
lean_dec_ref_known(v_pendingProducer_2896_, 1);
v_done_2939_ = lean_ctor_get(v_val_2938_, 1);
lean_inc(v_done_2939_);
lean_dec(v_val_2938_);
v___x_2940_ = lean_box(v___x_2905_);
v___x_2941_ = lean_io_promise_resolve(v___x_2940_, v_done_2939_);
lean_dec(v_done_2939_);
v___y_2907_ = v___y_2935_;
v___y_2908_ = v___y_2936_;
v___y_2909_ = v___y_2937_;
goto v___jp_2906_;
}
}
v___jp_2942_:
{
if (lean_obj_tag(v_closedWaiter_2899_) == 0)
{
v___y_2935_ = v___y_2943_;
v___y_2936_ = v___y_2944_;
v___y_2937_ = v___y_2945_;
goto v___jp_2934_;
}
else
{
lean_object* v_val_2946_; lean_object* v___f_2947_; lean_object* v___x_2948_; 
v_val_2946_ = lean_ctor_get(v_closedWaiter_2899_, 0);
lean_inc(v_val_2946_);
lean_dec_ref_known(v_closedWaiter_2899_, 1);
v___f_2947_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1___closed__0));
v___x_2948_ = l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1_spec__4(v_val_2946_, v___f_2947_, v___y_2945_);
lean_dec(v_val_2946_);
v___y_2935_ = v___y_2943_;
v___y_2936_ = v___y_2944_;
v___y_2937_ = v___y_2945_;
goto v___jp_2934_;
}
}
v___jp_2949_:
{
if (lean_obj_tag(v_interestWaiter_2898_) == 0)
{
v___y_2943_ = v_leftover_2950_;
v___y_2944_ = v_knownSize_2951_;
v___y_2945_ = v___y_2952_;
goto v___jp_2942_;
}
else
{
lean_object* v_val_2953_; uint8_t v___x_2954_; 
v_val_2953_ = lean_ctor_get(v_interestWaiter_2898_, 0);
lean_inc(v_val_2953_);
lean_dec_ref_known(v_interestWaiter_2898_, 1);
v___x_2954_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_resolveInterestWaiter(v_val_2953_, v___x_2905_);
lean_dec(v_val_2953_);
v___y_2943_ = v_leftover_2950_;
v___y_2944_ = v_knownSize_2951_;
v___y_2945_ = v___y_2952_;
goto v___jp_2942_;
}
}
v___jp_2955_:
{
uint8_t v___x_2959_; 
v___x_2959_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve(v___y_2957_, v___y_2958_);
lean_dec_ref(v___y_2957_);
v_leftover_2950_ = v___y_2956_;
v_knownSize_2951_ = v_knownSize_2900_;
v___y_2952_ = v_a_2892_;
goto v___jp_2949_;
}
v___jp_2960_:
{
if (lean_obj_tag(v_pendingConsumer_2897_) == 0)
{
v_leftover_2950_ = v___y_2961_;
v_knownSize_2951_ = v_knownSize_2900_;
v___y_2952_ = v_a_2892_;
goto v___jp_2949_;
}
else
{
if (lean_obj_tag(v___y_2961_) == 0)
{
if (lean_obj_tag(v_ending_2891_) == 0)
{
lean_object* v_val_2962_; lean_object* v___x_2964_; uint8_t v_isShared_2965_; uint8_t v_isSharedCheck_2969_; 
v_val_2962_ = lean_ctor_get(v_pendingConsumer_2897_, 0);
v_isSharedCheck_2969_ = !lean_is_exclusive(v_pendingConsumer_2897_);
if (v_isSharedCheck_2969_ == 0)
{
v___x_2964_ = v_pendingConsumer_2897_;
v_isShared_2965_ = v_isSharedCheck_2969_;
goto v_resetjp_2963_;
}
else
{
lean_inc(v_val_2962_);
lean_dec(v_pendingConsumer_2897_);
v___x_2964_ = lean_box(0);
v_isShared_2965_ = v_isSharedCheck_2969_;
goto v_resetjp_2963_;
}
v_resetjp_2963_:
{
lean_object* v___x_2967_; 
if (v_isShared_2965_ == 0)
{
lean_ctor_set(v___x_2964_, 0, v___y_2961_);
v___x_2967_ = v___x_2964_;
goto v_reusejp_2966_;
}
else
{
lean_object* v_reuseFailAlloc_2968_; 
v_reuseFailAlloc_2968_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2968_, 0, v___y_2961_);
v___x_2967_ = v_reuseFailAlloc_2968_;
goto v_reusejp_2966_;
}
v_reusejp_2966_:
{
v___y_2956_ = v___y_2961_;
v___y_2957_ = v_val_2962_;
v___y_2958_ = v___x_2967_;
goto v___jp_2955_;
}
}
}
else
{
lean_object* v_val_2970_; lean_object* v___x_2972_; uint8_t v_isShared_2973_; uint8_t v_isSharedCheck_2978_; 
v_val_2970_ = lean_ctor_get(v_pendingConsumer_2897_, 0);
v_isSharedCheck_2978_ = !lean_is_exclusive(v_pendingConsumer_2897_);
if (v_isSharedCheck_2978_ == 0)
{
v___x_2972_ = v_pendingConsumer_2897_;
v_isShared_2973_ = v_isSharedCheck_2978_;
goto v_resetjp_2971_;
}
else
{
lean_inc(v_val_2970_);
lean_dec(v_pendingConsumer_2897_);
v___x_2972_ = lean_box(0);
v_isShared_2973_ = v_isSharedCheck_2978_;
goto v_resetjp_2971_;
}
v_resetjp_2971_:
{
lean_object* v_err_2974_; lean_object* v___x_2976_; 
v_err_2974_ = lean_ctor_get(v_ending_2891_, 0);
lean_inc(v_err_2974_);
if (v_isShared_2973_ == 0)
{
lean_ctor_set_tag(v___x_2972_, 0);
lean_ctor_set(v___x_2972_, 0, v_err_2974_);
v___x_2976_ = v___x_2972_;
goto v_reusejp_2975_;
}
else
{
lean_object* v_reuseFailAlloc_2977_; 
v_reuseFailAlloc_2977_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2977_, 0, v_err_2974_);
v___x_2976_ = v_reuseFailAlloc_2977_;
goto v_reusejp_2975_;
}
v_reusejp_2975_:
{
v___y_2956_ = v___y_2961_;
v___y_2957_ = v_val_2970_;
v___y_2958_ = v___x_2976_;
goto v___jp_2955_;
}
}
}
}
else
{
lean_object* v_val_2979_; lean_object* v___x_2981_; uint8_t v_isShared_2982_; uint8_t v_isSharedCheck_2990_; 
v_val_2979_ = lean_ctor_get(v_pendingConsumer_2897_, 0);
v_isSharedCheck_2990_ = !lean_is_exclusive(v_pendingConsumer_2897_);
if (v_isSharedCheck_2990_ == 0)
{
v___x_2981_ = v_pendingConsumer_2897_;
v_isShared_2982_ = v_isSharedCheck_2990_;
goto v_resetjp_2980_;
}
else
{
lean_inc(v_val_2979_);
lean_dec(v_pendingConsumer_2897_);
v___x_2981_ = lean_box(0);
v_isShared_2982_ = v_isSharedCheck_2990_;
goto v_resetjp_2980_;
}
v_resetjp_2980_:
{
lean_object* v_val_2983_; lean_object* v___x_2985_; 
v_val_2983_ = lean_ctor_get(v___y_2961_, 0);
lean_inc_ref(v___y_2961_);
if (v_isShared_2982_ == 0)
{
lean_ctor_set(v___x_2981_, 0, v___y_2961_);
v___x_2985_ = v___x_2981_;
goto v_reusejp_2984_;
}
else
{
lean_object* v_reuseFailAlloc_2989_; 
v_reuseFailAlloc_2989_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2989_, 0, v___y_2961_);
v___x_2985_ = v_reuseFailAlloc_2989_;
goto v_reusejp_2984_;
}
v_reusejp_2984_:
{
uint8_t v___x_2986_; 
v___x_2986_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve(v_val_2979_, v___x_2985_);
lean_dec(v_val_2979_);
if (v___x_2986_ == 0)
{
v_leftover_2950_ = v___y_2961_;
v_knownSize_2951_ = v_knownSize_2900_;
v___y_2952_ = v_a_2892_;
goto v___jp_2949_;
}
else
{
lean_object* v___x_2987_; lean_object* v___x_2988_; 
lean_inc(v_val_2983_);
lean_dec_ref_known(v___y_2961_, 1);
v___x_2987_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize(v_knownSize_2900_, v_val_2983_);
lean_dec(v_val_2983_);
v___x_2988_ = lean_box(0);
v_leftover_2950_ = v___x_2988_;
v_knownSize_2951_ = v___x_2987_;
v___y_2952_ = v_a_2892_;
goto v___jp_2949_;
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
lean_object* v___x_3009_; 
lean_dec(v___x_2894_);
lean_dec(v_ending_2891_);
v___x_3009_ = lean_box(0);
return v___x_3009_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1___boxed(lean_object* v_ending_3010_, lean_object* v_a_3011_, lean_object* v___y_3012_){
_start:
{
lean_object* v_res_3013_; 
v_res_3013_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1(v_ending_3010_, v_a_3011_);
lean_dec(v_a_3011_);
return v_res_3013_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1(lean_object* v_a_3014_){
_start:
{
lean_object* v___x_3016_; lean_object* v_pendingProducer_3017_; 
v___x_3016_ = lean_st_ref_get(v_a_3014_);
v_pendingProducer_3017_ = lean_ctor_get(v___x_3016_, 0);
lean_inc(v_pendingProducer_3017_);
if (lean_obj_tag(v_pendingProducer_3017_) == 0)
{
lean_object* v___x_3018_; 
lean_dec(v___x_3016_);
v___x_3018_ = lean_box(0);
return v___x_3018_;
}
else
{
lean_object* v_val_3019_; lean_object* v___x_3021_; uint8_t v_isShared_3022_; uint8_t v_isSharedCheck_3053_; 
v_val_3019_ = lean_ctor_get(v_pendingProducer_3017_, 0);
v_isSharedCheck_3053_ = !lean_is_exclusive(v_pendingProducer_3017_);
if (v_isSharedCheck_3053_ == 0)
{
v___x_3021_ = v_pendingProducer_3017_;
v_isShared_3022_ = v_isSharedCheck_3053_;
goto v_resetjp_3020_;
}
else
{
lean_inc(v_val_3019_);
lean_dec(v_pendingProducer_3017_);
v___x_3021_ = lean_box(0);
v_isShared_3022_ = v_isSharedCheck_3053_;
goto v_resetjp_3020_;
}
v_resetjp_3020_:
{
lean_object* v_pendingConsumer_3023_; lean_object* v_interestWaiter_3024_; lean_object* v_closedWaiter_3025_; lean_object* v_ended_3026_; lean_object* v_knownSize_3027_; lean_object* v_pendingIncomplete_3028_; uint8_t v_closeAfterProducer_3029_; lean_object* v___x_3031_; uint8_t v_isShared_3032_; uint8_t v_isSharedCheck_3051_; 
v_pendingConsumer_3023_ = lean_ctor_get(v___x_3016_, 1);
v_interestWaiter_3024_ = lean_ctor_get(v___x_3016_, 2);
v_closedWaiter_3025_ = lean_ctor_get(v___x_3016_, 3);
v_ended_3026_ = lean_ctor_get(v___x_3016_, 4);
v_knownSize_3027_ = lean_ctor_get(v___x_3016_, 5);
v_pendingIncomplete_3028_ = lean_ctor_get(v___x_3016_, 6);
v_closeAfterProducer_3029_ = lean_ctor_get_uint8(v___x_3016_, sizeof(void*)*7);
v_isSharedCheck_3051_ = !lean_is_exclusive(v___x_3016_);
if (v_isSharedCheck_3051_ == 0)
{
lean_object* v_unused_3052_; 
v_unused_3052_ = lean_ctor_get(v___x_3016_, 0);
lean_dec(v_unused_3052_);
v___x_3031_ = v___x_3016_;
v_isShared_3032_ = v_isSharedCheck_3051_;
goto v_resetjp_3030_;
}
else
{
lean_inc(v_pendingIncomplete_3028_);
lean_inc(v_knownSize_3027_);
lean_inc(v_ended_3026_);
lean_inc(v_closedWaiter_3025_);
lean_inc(v_interestWaiter_3024_);
lean_inc(v_pendingConsumer_3023_);
lean_dec(v___x_3016_);
v___x_3031_ = lean_box(0);
v_isShared_3032_ = v_isSharedCheck_3051_;
goto v_resetjp_3030_;
}
v_resetjp_3030_:
{
lean_object* v_chunk_3033_; lean_object* v_done_3034_; lean_object* v___x_3039_; lean_object* v___x_3040_; uint8_t v___x_3041_; lean_object* v___x_3043_; 
v_chunk_3033_ = lean_ctor_get(v_val_3019_, 0);
lean_inc_ref(v_chunk_3033_);
v_done_3034_ = lean_ctor_get(v_val_3019_, 1);
lean_inc(v_done_3034_);
lean_dec(v_val_3019_);
v___x_3039_ = lean_box(0);
v___x_3040_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize(v_knownSize_3027_, v_chunk_3033_);
v___x_3041_ = 0;
if (v_isShared_3032_ == 0)
{
lean_ctor_set(v___x_3031_, 5, v___x_3040_);
lean_ctor_set(v___x_3031_, 0, v___x_3039_);
v___x_3043_ = v___x_3031_;
goto v_reusejp_3042_;
}
else
{
lean_object* v_reuseFailAlloc_3050_; 
v_reuseFailAlloc_3050_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_3050_, 0, v___x_3039_);
lean_ctor_set(v_reuseFailAlloc_3050_, 1, v_pendingConsumer_3023_);
lean_ctor_set(v_reuseFailAlloc_3050_, 2, v_interestWaiter_3024_);
lean_ctor_set(v_reuseFailAlloc_3050_, 3, v_closedWaiter_3025_);
lean_ctor_set(v_reuseFailAlloc_3050_, 4, v_ended_3026_);
lean_ctor_set(v_reuseFailAlloc_3050_, 5, v___x_3040_);
lean_ctor_set(v_reuseFailAlloc_3050_, 6, v_pendingIncomplete_3028_);
v___x_3043_ = v_reuseFailAlloc_3050_;
goto v_reusejp_3042_;
}
v___jp_3035_:
{
lean_object* v___x_3037_; 
if (v_isShared_3022_ == 0)
{
lean_ctor_set(v___x_3021_, 0, v_chunk_3033_);
v___x_3037_ = v___x_3021_;
goto v_reusejp_3036_;
}
else
{
lean_object* v_reuseFailAlloc_3038_; 
v_reuseFailAlloc_3038_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3038_, 0, v_chunk_3033_);
v___x_3037_ = v_reuseFailAlloc_3038_;
goto v_reusejp_3036_;
}
v_reusejp_3036_:
{
return v___x_3037_;
}
}
v_reusejp_3042_:
{
lean_object* v___x_3044_; uint8_t v___x_3045_; lean_object* v___x_3046_; lean_object* v___x_3047_; 
lean_ctor_set_uint8(v___x_3043_, sizeof(void*)*7, v___x_3041_);
v___x_3044_ = lean_st_ref_swap(v_a_3014_, v___x_3043_);
lean_dec(v___x_3044_);
v___x_3045_ = 1;
v___x_3046_ = lean_box(v___x_3045_);
v___x_3047_ = lean_io_promise_resolve(v___x_3046_, v_done_3034_);
lean_dec(v_done_3034_);
if (v_closeAfterProducer_3029_ == 0)
{
goto v___jp_3035_;
}
else
{
lean_object* v___x_3048_; lean_object* v___x_3049_; 
v___x_3048_ = lean_box(0);
v___x_3049_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1(v___x_3048_, v_a_3014_);
goto v___jp_3035_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1___boxed(lean_object* v_a_3054_, lean_object* v___y_3055_){
_start:
{
lean_object* v_res_3056_; 
v_res_3056_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1(v_a_3054_);
lean_dec(v_a_3054_);
return v_res_3056_;
}
}
static lean_object* _init_l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__3(void){
_start:
{
lean_object* v___x_3062_; lean_object* v___x_3063_; 
v___x_3062_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__2));
v___x_3063_ = lean_task_pure(v___x_3062_);
return v___x_3063_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1(lean_object* v___f_3064_, lean_object* v___y_3065_){
_start:
{
lean_object* v___x_3067_; lean_object* v___x_3068_; 
v___x_3067_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__0(v___y_3065_);
v___x_3068_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1(v___y_3065_);
if (lean_obj_tag(v___x_3068_) == 0)
{
lean_object* v___x_3069_; lean_object* v_ended_3070_; 
v___x_3069_ = lean_st_ref_get(v___y_3065_);
v_ended_3070_ = lean_ctor_get(v___x_3069_, 4);
lean_inc(v_ended_3070_);
if (lean_obj_tag(v_ended_3070_) == 0)
{
lean_object* v_pendingConsumer_3071_; 
v_pendingConsumer_3071_ = lean_ctor_get(v___x_3069_, 1);
if (lean_obj_tag(v_pendingConsumer_3071_) == 0)
{
lean_object* v_pendingProducer_3072_; lean_object* v_interestWaiter_3073_; lean_object* v_closedWaiter_3074_; lean_object* v_knownSize_3075_; lean_object* v_pendingIncomplete_3076_; uint8_t v_closeAfterProducer_3077_; lean_object* v___x_3079_; uint8_t v_isShared_3080_; uint8_t v_isSharedCheck_3093_; 
v_pendingProducer_3072_ = lean_ctor_get(v___x_3069_, 0);
v_interestWaiter_3073_ = lean_ctor_get(v___x_3069_, 2);
v_closedWaiter_3074_ = lean_ctor_get(v___x_3069_, 3);
v_knownSize_3075_ = lean_ctor_get(v___x_3069_, 5);
v_pendingIncomplete_3076_ = lean_ctor_get(v___x_3069_, 6);
v_closeAfterProducer_3077_ = lean_ctor_get_uint8(v___x_3069_, sizeof(void*)*7);
v_isSharedCheck_3093_ = !lean_is_exclusive(v___x_3069_);
if (v_isSharedCheck_3093_ == 0)
{
lean_object* v_unused_3094_; lean_object* v_unused_3095_; 
v_unused_3094_ = lean_ctor_get(v___x_3069_, 4);
lean_dec(v_unused_3094_);
v_unused_3095_ = lean_ctor_get(v___x_3069_, 1);
lean_dec(v_unused_3095_);
v___x_3079_ = v___x_3069_;
v_isShared_3080_ = v_isSharedCheck_3093_;
goto v_resetjp_3078_;
}
else
{
lean_inc(v_pendingIncomplete_3076_);
lean_inc(v_knownSize_3075_);
lean_inc(v_closedWaiter_3074_);
lean_inc(v_interestWaiter_3073_);
lean_inc(v_pendingProducer_3072_);
lean_dec(v___x_3069_);
v___x_3079_ = lean_box(0);
v_isShared_3080_ = v_isSharedCheck_3093_;
goto v_resetjp_3078_;
}
v_resetjp_3078_:
{
uint8_t v___x_3081_; lean_object* v___x_3082_; lean_object* v___x_3083_; lean_object* v___x_3084_; lean_object* v___x_3086_; 
v___x_3081_ = 1;
v___x_3082_ = lean_io_promise_new();
lean_inc(v___x_3082_);
v___x_3083_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3083_, 0, v___x_3082_);
v___x_3084_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3084_, 0, v___x_3083_);
if (v_isShared_3080_ == 0)
{
lean_ctor_set(v___x_3079_, 1, v___x_3084_);
v___x_3086_ = v___x_3079_;
goto v_reusejp_3085_;
}
else
{
lean_object* v_reuseFailAlloc_3092_; 
v_reuseFailAlloc_3092_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_3092_, 0, v_pendingProducer_3072_);
lean_ctor_set(v_reuseFailAlloc_3092_, 1, v___x_3084_);
lean_ctor_set(v_reuseFailAlloc_3092_, 2, v_interestWaiter_3073_);
lean_ctor_set(v_reuseFailAlloc_3092_, 3, v_closedWaiter_3074_);
lean_ctor_set(v_reuseFailAlloc_3092_, 4, v_ended_3070_);
lean_ctor_set(v_reuseFailAlloc_3092_, 5, v_knownSize_3075_);
lean_ctor_set(v_reuseFailAlloc_3092_, 6, v_pendingIncomplete_3076_);
lean_ctor_set_uint8(v_reuseFailAlloc_3092_, sizeof(void*)*7, v_closeAfterProducer_3077_);
v___x_3086_ = v_reuseFailAlloc_3092_;
goto v_reusejp_3085_;
}
v_reusejp_3085_:
{
lean_object* v___x_3087_; lean_object* v___x_3088_; lean_object* v___x_3089_; lean_object* v___x_3090_; lean_object* v___x_3091_; 
v___x_3087_ = lean_st_ref_swap(v___y_3065_, v___x_3086_);
lean_dec(v___x_3087_);
v___x_3088_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__2(v___y_3065_);
v___x_3089_ = lean_io_promise_result_opt(v___x_3082_);
lean_dec(v___x_3082_);
v___x_3090_ = lean_unsigned_to_nat(0u);
v___x_3091_ = lean_task_map(v___f_3064_, v___x_3089_, v___x_3090_, v___x_3081_);
return v___x_3091_;
}
}
}
else
{
lean_object* v___x_3096_; 
lean_dec(v___x_3069_);
lean_dec_ref(v___f_3064_);
v___x_3096_ = lean_obj_once(&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__3, &l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__3_once, _init_l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__3);
return v___x_3096_;
}
}
else
{
lean_object* v_val_3097_; lean_object* v___x_3099_; uint8_t v_isShared_3100_; uint8_t v_isSharedCheck_3114_; 
lean_dec(v___x_3069_);
lean_dec_ref(v___f_3064_);
v_val_3097_ = lean_ctor_get(v_ended_3070_, 0);
v_isSharedCheck_3114_ = !lean_is_exclusive(v_ended_3070_);
if (v_isSharedCheck_3114_ == 0)
{
v___x_3099_ = v_ended_3070_;
v_isShared_3100_ = v_isSharedCheck_3114_;
goto v_resetjp_3098_;
}
else
{
lean_inc(v_val_3097_);
lean_dec(v_ended_3070_);
v___x_3099_ = lean_box(0);
v_isShared_3100_ = v_isSharedCheck_3114_;
goto v_resetjp_3098_;
}
v_resetjp_3098_:
{
if (lean_obj_tag(v_val_3097_) == 0)
{
lean_object* v___x_3102_; 
if (v_isShared_3100_ == 0)
{
lean_ctor_set(v___x_3099_, 0, v___x_3068_);
v___x_3102_ = v___x_3099_;
goto v_reusejp_3101_;
}
else
{
lean_object* v_reuseFailAlloc_3104_; 
v_reuseFailAlloc_3104_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3104_, 0, v___x_3068_);
v___x_3102_ = v_reuseFailAlloc_3104_;
goto v_reusejp_3101_;
}
v_reusejp_3101_:
{
lean_object* v___x_3103_; 
v___x_3103_ = lean_task_pure(v___x_3102_);
return v___x_3103_;
}
}
else
{
lean_object* v_err_3105_; lean_object* v___x_3107_; uint8_t v_isShared_3108_; uint8_t v_isSharedCheck_3113_; 
lean_del_object(v___x_3099_);
v_err_3105_ = lean_ctor_get(v_val_3097_, 0);
v_isSharedCheck_3113_ = !lean_is_exclusive(v_val_3097_);
if (v_isSharedCheck_3113_ == 0)
{
v___x_3107_ = v_val_3097_;
v_isShared_3108_ = v_isSharedCheck_3113_;
goto v_resetjp_3106_;
}
else
{
lean_inc(v_err_3105_);
lean_dec(v_val_3097_);
v___x_3107_ = lean_box(0);
v_isShared_3108_ = v_isSharedCheck_3113_;
goto v_resetjp_3106_;
}
v_resetjp_3106_:
{
lean_object* v___x_3110_; 
if (v_isShared_3108_ == 0)
{
lean_ctor_set_tag(v___x_3107_, 0);
v___x_3110_ = v___x_3107_;
goto v_reusejp_3109_;
}
else
{
lean_object* v_reuseFailAlloc_3112_; 
v_reuseFailAlloc_3112_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3112_, 0, v_err_3105_);
v___x_3110_ = v_reuseFailAlloc_3112_;
goto v_reusejp_3109_;
}
v_reusejp_3109_:
{
lean_object* v___x_3111_; 
v___x_3111_ = lean_task_pure(v___x_3110_);
return v___x_3111_;
}
}
}
}
}
}
else
{
lean_object* v___x_3115_; lean_object* v___x_3116_; 
lean_dec_ref(v___f_3064_);
v___x_3115_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3115_, 0, v___x_3068_);
v___x_3116_ = lean_task_pure(v___x_3115_);
return v___x_3116_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___boxed(lean_object* v___f_3117_, lean_object* v___y_3118_, lean_object* v___y_3119_){
_start:
{
lean_object* v_res_3120_; 
v_res_3120_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1(v___f_3117_, v___y_3118_);
lean_dec(v___y_3118_);
return v_res_3120_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27(lean_object* v_stream_3124_){
_start:
{
lean_object* v___f_3126_; lean_object* v___x_3127_; 
v___f_3126_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___closed__1));
v___x_3127_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3___redArg(v_stream_3124_, v___f_3126_);
return v___x_3127_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___boxed(lean_object* v_stream_3128_, lean_object* v_a_3129_){
_start:
{
lean_object* v_res_3130_; 
v_res_3130_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27(v_stream_3128_);
return v_res_3130_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recv___lam__0(lean_object* v_x_3131_){
_start:
{
if (lean_obj_tag(v_x_3131_) == 0)
{
lean_object* v_a_3133_; lean_object* v___x_3135_; uint8_t v_isShared_3136_; uint8_t v_isSharedCheck_3141_; 
v_a_3133_ = lean_ctor_get(v_x_3131_, 0);
v_isSharedCheck_3141_ = !lean_is_exclusive(v_x_3131_);
if (v_isSharedCheck_3141_ == 0)
{
v___x_3135_ = v_x_3131_;
v_isShared_3136_ = v_isSharedCheck_3141_;
goto v_resetjp_3134_;
}
else
{
lean_inc(v_a_3133_);
lean_dec(v_x_3131_);
v___x_3135_ = lean_box(0);
v_isShared_3136_ = v_isSharedCheck_3141_;
goto v_resetjp_3134_;
}
v_resetjp_3134_:
{
lean_object* v___x_3138_; 
if (v_isShared_3136_ == 0)
{
v___x_3138_ = v___x_3135_;
goto v_reusejp_3137_;
}
else
{
lean_object* v_reuseFailAlloc_3140_; 
v_reuseFailAlloc_3140_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3140_, 0, v_a_3133_);
v___x_3138_ = v_reuseFailAlloc_3140_;
goto v_reusejp_3137_;
}
v_reusejp_3137_:
{
lean_object* v___x_3139_; 
v___x_3139_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3139_, 0, v___x_3138_);
return v___x_3139_;
}
}
}
else
{
lean_object* v_a_3142_; lean_object* v___x_3143_; 
v_a_3142_ = lean_ctor_get(v_x_3131_, 0);
lean_inc(v_a_3142_);
lean_dec_ref_known(v_x_3131_, 1);
v___x_3143_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3143_, 0, v_a_3142_);
return v___x_3143_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recv___lam__0___boxed(lean_object* v_x_3144_, lean_object* v___y_3145_){
_start:
{
lean_object* v_res_3146_; 
v_res_3146_ = l_Std_Http_Body_Stream_recv___lam__0(v_x_3144_);
return v_res_3146_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recv(lean_object* v_stream_3148_){
_start:
{
lean_object* v___f_3150_; lean_object* v___x_3151_; uint8_t v___x_3152_; lean_object* v___x_3153_; lean_object* v___x_3154_; lean_object* v___x_3155_; lean_object* v___x_3156_; 
v___f_3150_ = ((lean_object*)(l_Std_Http_Body_Stream_recv___closed__0));
v___x_3151_ = lean_unsigned_to_nat(0u);
v___x_3152_ = 0;
v___x_3153_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27(v_stream_3148_);
v___x_3154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3154_, 0, v___x_3153_);
v___x_3155_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3155_, 0, v___x_3154_);
v___x_3156_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3151_, v___x_3152_, v___x_3155_, v___f_3150_);
return v___x_3156_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recv___boxed(lean_object* v_stream_3157_, lean_object* v_a_3158_){
_start:
{
lean_object* v_res_3159_; 
v_res_3159_ = l_Std_Http_Body_Stream_recv(v_stream_3157_);
return v_res_3159_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_close___lam__0(lean_object* v___x_3160_, lean_object* v___y_3161_){
_start:
{
lean_object* v___x_3163_; 
v___x_3163_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3(v___x_3160_, v___y_3161_);
return v___x_3163_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_close___lam__0___boxed(lean_object* v___x_3164_, lean_object* v___y_3165_, lean_object* v___y_3166_){
_start:
{
lean_object* v_res_3167_; 
v_res_3167_ = l_Std_Http_Body_Stream_close___lam__0(v___x_3164_, v___y_3165_);
lean_dec(v___y_3165_);
return v_res_3167_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_close(lean_object* v_stream_3170_){
_start:
{
lean_object* v___f_3172_; lean_object* v___x_3173_; 
v___f_3172_ = ((lean_object*)(l_Std_Http_Body_Stream_close___closed__0));
v___x_3173_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_3170_, v___f_3172_);
return v___x_3173_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_close___boxed(lean_object* v_stream_3174_, lean_object* v_a_3175_){
_start:
{
lean_object* v_res_3176_; 
v_res_3176_ = l_Std_Http_Body_Stream_close(v_stream_3174_);
return v_res_3176_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__0(uint8_t v___x_3177_, lean_object* v_x_3178_){
_start:
{
if (lean_obj_tag(v_x_3178_) == 0)
{
lean_object* v_a_3180_; lean_object* v___x_3182_; uint8_t v_isShared_3183_; uint8_t v_isSharedCheck_3188_; 
v_a_3180_ = lean_ctor_get(v_x_3178_, 0);
v_isSharedCheck_3188_ = !lean_is_exclusive(v_x_3178_);
if (v_isSharedCheck_3188_ == 0)
{
v___x_3182_ = v_x_3178_;
v_isShared_3183_ = v_isSharedCheck_3188_;
goto v_resetjp_3181_;
}
else
{
lean_inc(v_a_3180_);
lean_dec(v_x_3178_);
v___x_3182_ = lean_box(0);
v_isShared_3183_ = v_isSharedCheck_3188_;
goto v_resetjp_3181_;
}
v_resetjp_3181_:
{
lean_object* v___x_3185_; 
if (v_isShared_3183_ == 0)
{
v___x_3185_ = v___x_3182_;
goto v_reusejp_3184_;
}
else
{
lean_object* v_reuseFailAlloc_3187_; 
v_reuseFailAlloc_3187_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3187_, 0, v_a_3180_);
v___x_3185_ = v_reuseFailAlloc_3187_;
goto v_reusejp_3184_;
}
v_reusejp_3184_:
{
lean_object* v___x_3186_; 
v___x_3186_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3186_, 0, v___x_3185_);
return v___x_3186_;
}
}
}
else
{
lean_object* v___x_3190_; uint8_t v_isShared_3191_; uint8_t v_isSharedCheck_3197_; 
v_isSharedCheck_3197_ = !lean_is_exclusive(v_x_3178_);
if (v_isSharedCheck_3197_ == 0)
{
lean_object* v_unused_3198_; 
v_unused_3198_ = lean_ctor_get(v_x_3178_, 0);
lean_dec(v_unused_3198_);
v___x_3190_ = v_x_3178_;
v_isShared_3191_ = v_isSharedCheck_3197_;
goto v_resetjp_3189_;
}
else
{
lean_dec(v_x_3178_);
v___x_3190_ = lean_box(0);
v_isShared_3191_ = v_isSharedCheck_3197_;
goto v_resetjp_3189_;
}
v_resetjp_3189_:
{
lean_object* v___x_3192_; lean_object* v___x_3194_; 
v___x_3192_ = lean_box(v___x_3177_);
if (v_isShared_3191_ == 0)
{
lean_ctor_set(v___x_3190_, 0, v___x_3192_);
v___x_3194_ = v___x_3190_;
goto v_reusejp_3193_;
}
else
{
lean_object* v_reuseFailAlloc_3196_; 
v_reuseFailAlloc_3196_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3196_, 0, v___x_3192_);
v___x_3194_ = v_reuseFailAlloc_3196_;
goto v_reusejp_3193_;
}
v_reusejp_3193_:
{
lean_object* v___x_3195_; 
v___x_3195_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3195_, 0, v___x_3194_);
return v___x_3195_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__0___boxed(lean_object* v___x_3199_, lean_object* v_x_3200_, lean_object* v___y_3201_){
_start:
{
uint8_t v___x_1436__boxed_3202_; lean_object* v_res_3203_; 
v___x_1436__boxed_3202_ = lean_unbox(v___x_3199_);
v_res_3203_ = l_Std_Http_Body_Stream_closeIfAbandoned___lam__0(v___x_1436__boxed_3202_, v_x_3200_);
return v_res_3203_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__1(lean_object* v___y_3207_, lean_object* v_x_3208_){
_start:
{
uint8_t v___y_3211_; 
if (lean_obj_tag(v_x_3208_) == 0)
{
lean_object* v_a_3215_; lean_object* v___x_3217_; uint8_t v_isShared_3218_; uint8_t v_isSharedCheck_3223_; 
v_a_3215_ = lean_ctor_get(v_x_3208_, 0);
v_isSharedCheck_3223_ = !lean_is_exclusive(v_x_3208_);
if (v_isSharedCheck_3223_ == 0)
{
v___x_3217_ = v_x_3208_;
v_isShared_3218_ = v_isSharedCheck_3223_;
goto v_resetjp_3216_;
}
else
{
lean_inc(v_a_3215_);
lean_dec(v_x_3208_);
v___x_3217_ = lean_box(0);
v_isShared_3218_ = v_isSharedCheck_3223_;
goto v_resetjp_3216_;
}
v_resetjp_3216_:
{
lean_object* v___x_3220_; 
if (v_isShared_3218_ == 0)
{
v___x_3220_ = v___x_3217_;
goto v_reusejp_3219_;
}
else
{
lean_object* v_reuseFailAlloc_3222_; 
v_reuseFailAlloc_3222_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3222_, 0, v_a_3215_);
v___x_3220_ = v_reuseFailAlloc_3222_;
goto v_reusejp_3219_;
}
v_reusejp_3219_:
{
lean_object* v___x_3221_; 
v___x_3221_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3221_, 0, v___x_3220_);
return v___x_3221_;
}
}
}
else
{
lean_object* v_a_3224_; lean_object* v_ended_3225_; 
v_a_3224_ = lean_ctor_get(v_x_3208_, 0);
lean_inc(v_a_3224_);
lean_dec_ref_known(v_x_3208_, 1);
v_ended_3225_ = lean_ctor_get(v_a_3224_, 4);
if (lean_obj_tag(v_ended_3225_) == 0)
{
lean_object* v_pendingConsumer_3226_; 
v_pendingConsumer_3226_ = lean_ctor_get(v_a_3224_, 1);
lean_inc(v_pendingConsumer_3226_);
lean_dec(v_a_3224_);
if (lean_obj_tag(v_pendingConsumer_3226_) == 0)
{
lean_object* v___f_3227_; lean_object* v___x_3228_; lean_object* v___x_3229_; uint8_t v___x_3230_; lean_object* v___x_3231_; lean_object* v___x_3232_; 
v___f_3227_ = ((lean_object*)(l_Std_Http_Body_Stream_closeIfAbandoned___lam__1___closed__0));
v___x_3228_ = lean_box(0);
v___x_3229_ = lean_unsigned_to_nat(0u);
v___x_3230_ = 0;
v___x_3231_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3(v___x_3228_, v___y_3207_);
v___x_3232_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3229_, v___x_3230_, v___x_3231_, v___f_3227_);
return v___x_3232_;
}
else
{
uint8_t v___x_3233_; 
lean_dec_ref_known(v_pendingConsumer_3226_, 1);
v___x_3233_ = 0;
v___y_3211_ = v___x_3233_;
goto v___jp_3210_;
}
}
else
{
uint8_t v___x_3234_; 
lean_dec(v_a_3224_);
v___x_3234_ = 0;
v___y_3211_ = v___x_3234_;
goto v___jp_3210_;
}
}
v___jp_3210_:
{
lean_object* v___x_3212_; lean_object* v___x_3213_; lean_object* v___x_3214_; 
v___x_3212_ = lean_box(v___y_3211_);
v___x_3213_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3213_, 0, v___x_3212_);
v___x_3214_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3214_, 0, v___x_3213_);
return v___x_3214_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__1___boxed(lean_object* v___y_3235_, lean_object* v_x_3236_, lean_object* v___y_3237_){
_start:
{
lean_object* v_res_3238_; 
v_res_3238_ = l_Std_Http_Body_Stream_closeIfAbandoned___lam__1(v___y_3235_, v_x_3236_);
lean_dec(v___y_3235_);
return v_res_3238_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__2(lean_object* v___y_3239_, lean_object* v___f_3240_, lean_object* v_x_3241_){
_start:
{
if (lean_obj_tag(v_x_3241_) == 0)
{
lean_object* v_a_3243_; lean_object* v___x_3245_; uint8_t v_isShared_3246_; uint8_t v_isSharedCheck_3251_; 
lean_dec_ref(v___f_3240_);
v_a_3243_ = lean_ctor_get(v_x_3241_, 0);
v_isSharedCheck_3251_ = !lean_is_exclusive(v_x_3241_);
if (v_isSharedCheck_3251_ == 0)
{
v___x_3245_ = v_x_3241_;
v_isShared_3246_ = v_isSharedCheck_3251_;
goto v_resetjp_3244_;
}
else
{
lean_inc(v_a_3243_);
lean_dec(v_x_3241_);
v___x_3245_ = lean_box(0);
v_isShared_3246_ = v_isSharedCheck_3251_;
goto v_resetjp_3244_;
}
v_resetjp_3244_:
{
lean_object* v___x_3248_; 
if (v_isShared_3246_ == 0)
{
v___x_3248_ = v___x_3245_;
goto v_reusejp_3247_;
}
else
{
lean_object* v_reuseFailAlloc_3250_; 
v_reuseFailAlloc_3250_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3250_, 0, v_a_3243_);
v___x_3248_ = v_reuseFailAlloc_3250_;
goto v_reusejp_3247_;
}
v_reusejp_3247_:
{
lean_object* v___x_3249_; 
v___x_3249_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3249_, 0, v___x_3248_);
return v___x_3249_;
}
}
}
else
{
lean_object* v___x_3253_; uint8_t v_isShared_3254_; uint8_t v_isSharedCheck_3263_; 
v_isSharedCheck_3263_ = !lean_is_exclusive(v_x_3241_);
if (v_isSharedCheck_3263_ == 0)
{
lean_object* v_unused_3264_; 
v_unused_3264_ = lean_ctor_get(v_x_3241_, 0);
lean_dec(v_unused_3264_);
v___x_3253_ = v_x_3241_;
v_isShared_3254_ = v_isSharedCheck_3263_;
goto v_resetjp_3252_;
}
else
{
lean_dec(v_x_3241_);
v___x_3253_ = lean_box(0);
v_isShared_3254_ = v_isSharedCheck_3263_;
goto v_resetjp_3252_;
}
v_resetjp_3252_:
{
lean_object* v___x_3255_; uint8_t v___x_3256_; lean_object* v___x_3257_; lean_object* v___x_3259_; 
v___x_3255_ = lean_unsigned_to_nat(0u);
v___x_3256_ = 0;
v___x_3257_ = lean_st_ref_get(v___y_3239_);
if (v_isShared_3254_ == 0)
{
lean_ctor_set(v___x_3253_, 0, v___x_3257_);
v___x_3259_ = v___x_3253_;
goto v_reusejp_3258_;
}
else
{
lean_object* v_reuseFailAlloc_3262_; 
v_reuseFailAlloc_3262_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3262_, 0, v___x_3257_);
v___x_3259_ = v_reuseFailAlloc_3262_;
goto v_reusejp_3258_;
}
v_reusejp_3258_:
{
lean_object* v___x_3260_; lean_object* v___x_3261_; 
v___x_3260_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3260_, 0, v___x_3259_);
v___x_3261_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3255_, v___x_3256_, v___x_3260_, v___f_3240_);
return v___x_3261_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__2___boxed(lean_object* v___y_3265_, lean_object* v___f_3266_, lean_object* v_x_3267_, lean_object* v___y_3268_){
_start:
{
lean_object* v_res_3269_; 
v_res_3269_ = l_Std_Http_Body_Stream_closeIfAbandoned___lam__2(v___y_3265_, v___f_3266_, v_x_3267_);
lean_dec(v___y_3265_);
return v_res_3269_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__3(lean_object* v___y_3270_){
_start:
{
lean_object* v___f_3272_; lean_object* v___f_3273_; lean_object* v___x_3274_; uint8_t v___x_3275_; lean_object* v___x_3276_; lean_object* v___x_3277_; 
lean_inc_n(v___y_3270_, 2);
v___f_3272_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_closeIfAbandoned___lam__1___boxed), 3, 1);
lean_closure_set(v___f_3272_, 0, v___y_3270_);
v___f_3273_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_closeIfAbandoned___lam__2___boxed), 4, 2);
lean_closure_set(v___f_3273_, 0, v___y_3270_);
lean_closure_set(v___f_3273_, 1, v___f_3272_);
v___x_3274_ = lean_unsigned_to_nat(0u);
v___x_3275_ = 0;
v___x_3276_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_3270_);
v___x_3277_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3274_, v___x_3275_, v___x_3276_, v___f_3273_);
return v___x_3277_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__3___boxed(lean_object* v___y_3278_, lean_object* v___y_3279_){
_start:
{
lean_object* v_res_3280_; 
v_res_3280_ = l_Std_Http_Body_Stream_closeIfAbandoned___lam__3(v___y_3278_);
lean_dec(v___y_3278_);
return v_res_3280_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned(lean_object* v_stream_3282_){
_start:
{
lean_object* v___f_3284_; lean_object* v___x_3285_; 
v___f_3284_ = ((lean_object*)(l_Std_Http_Body_Stream_closeIfAbandoned___closed__0));
v___x_3285_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_3282_, v___f_3284_);
return v___x_3285_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___boxed(lean_object* v_stream_3286_, lean_object* v_a_3287_){
_start:
{
lean_object* v_res_3288_; 
v_res_3288_ = l_Std_Http_Body_Stream_closeIfAbandoned(v_stream_3286_);
return v_res_3288_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeWithError___lam__0(lean_object* v_err_3289_, lean_object* v___y_3290_, lean_object* v_x_3291_){
_start:
{
if (lean_obj_tag(v_x_3291_) == 0)
{
lean_object* v_a_3293_; lean_object* v___x_3295_; uint8_t v_isShared_3296_; uint8_t v_isSharedCheck_3301_; 
lean_dec(v_err_3289_);
v_a_3293_ = lean_ctor_get(v_x_3291_, 0);
v_isSharedCheck_3301_ = !lean_is_exclusive(v_x_3291_);
if (v_isSharedCheck_3301_ == 0)
{
v___x_3295_ = v_x_3291_;
v_isShared_3296_ = v_isSharedCheck_3301_;
goto v_resetjp_3294_;
}
else
{
lean_inc(v_a_3293_);
lean_dec(v_x_3291_);
v___x_3295_ = lean_box(0);
v_isShared_3296_ = v_isSharedCheck_3301_;
goto v_resetjp_3294_;
}
v_resetjp_3294_:
{
lean_object* v___x_3298_; 
if (v_isShared_3296_ == 0)
{
v___x_3298_ = v___x_3295_;
goto v_reusejp_3297_;
}
else
{
lean_object* v_reuseFailAlloc_3300_; 
v_reuseFailAlloc_3300_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3300_, 0, v_a_3293_);
v___x_3298_ = v_reuseFailAlloc_3300_;
goto v_reusejp_3297_;
}
v_reusejp_3297_:
{
lean_object* v___x_3299_; 
v___x_3299_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3299_, 0, v___x_3298_);
return v___x_3299_;
}
}
}
else
{
lean_object* v_a_3302_; uint8_t v_closeAfterProducer_3303_; 
v_a_3302_ = lean_ctor_get(v_x_3291_, 0);
lean_inc(v_a_3302_);
lean_dec_ref_known(v_x_3291_, 1);
v_closeAfterProducer_3303_ = lean_ctor_get_uint8(v_a_3302_, sizeof(void*)*7);
lean_dec(v_a_3302_);
if (v_closeAfterProducer_3303_ == 0)
{
lean_object* v___x_3304_; lean_object* v___x_3305_; 
v___x_3304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3304_, 0, v_err_3289_);
v___x_3305_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3(v___x_3304_, v___y_3290_);
return v___x_3305_;
}
else
{
lean_object* v___x_3306_; 
lean_dec(v_err_3289_);
v___x_3306_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_3306_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeWithError___lam__0___boxed(lean_object* v_err_3307_, lean_object* v___y_3308_, lean_object* v_x_3309_, lean_object* v___y_3310_){
_start:
{
lean_object* v_res_3311_; 
v_res_3311_ = l_Std_Http_Body_Stream_closeWithError___lam__0(v_err_3307_, v___y_3308_, v_x_3309_);
lean_dec(v___y_3308_);
return v_res_3311_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeWithError___lam__1(lean_object* v_err_3312_, lean_object* v___y_3313_){
_start:
{
lean_object* v___f_3315_; lean_object* v___x_3316_; uint8_t v___x_3317_; lean_object* v___x_3318_; lean_object* v___x_3319_; lean_object* v___x_3320_; lean_object* v___x_3321_; 
lean_inc(v___y_3313_);
v___f_3315_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_closeWithError___lam__0___boxed), 4, 2);
lean_closure_set(v___f_3315_, 0, v_err_3312_);
lean_closure_set(v___f_3315_, 1, v___y_3313_);
v___x_3316_ = lean_unsigned_to_nat(0u);
v___x_3317_ = 0;
v___x_3318_ = lean_st_ref_get(v___y_3313_);
v___x_3319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3319_, 0, v___x_3318_);
v___x_3320_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3320_, 0, v___x_3319_);
v___x_3321_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3316_, v___x_3317_, v___x_3320_, v___f_3315_);
return v___x_3321_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeWithError___lam__1___boxed(lean_object* v_err_3322_, lean_object* v___y_3323_, lean_object* v___y_3324_){
_start:
{
lean_object* v_res_3325_; 
v_res_3325_ = l_Std_Http_Body_Stream_closeWithError___lam__1(v_err_3322_, v___y_3323_);
lean_dec(v___y_3323_);
return v_res_3325_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeWithError(lean_object* v_stream_3326_, lean_object* v_err_3327_){
_start:
{
lean_object* v___f_3329_; lean_object* v___x_3330_; 
v___f_3329_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_closeWithError___lam__1___boxed), 3, 1);
lean_closure_set(v___f_3329_, 0, v_err_3327_);
v___x_3330_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_3326_, v___f_3329_);
return v___x_3330_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeWithError___boxed(lean_object* v_stream_3331_, lean_object* v_err_3332_, lean_object* v_a_3333_){
_start:
{
lean_object* v_res_3334_; 
v_res_3334_ = l_Std_Http_Body_Stream_closeWithError(v_stream_3331_, v_err_3332_);
return v_res_3334_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_isClosed___lam__0(lean_object* v_____do__lift_3335_, lean_object* v___y_3336_){
_start:
{
uint8_t v___y_3339_; lean_object* v_ended_3343_; 
v_ended_3343_ = lean_ctor_get(v_____do__lift_3335_, 4);
if (lean_obj_tag(v_ended_3343_) == 0)
{
uint8_t v___x_3344_; 
v___x_3344_ = 0;
v___y_3339_ = v___x_3344_;
goto v___jp_3338_;
}
else
{
uint8_t v___x_3345_; 
v___x_3345_ = 1;
v___y_3339_ = v___x_3345_;
goto v___jp_3338_;
}
v___jp_3338_:
{
lean_object* v___x_3340_; lean_object* v___x_3341_; lean_object* v___x_3342_; 
v___x_3340_ = lean_box(v___y_3339_);
v___x_3341_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3341_, 0, v___x_3340_);
v___x_3342_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3342_, 0, v___x_3341_);
return v___x_3342_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_isClosed___lam__0___boxed(lean_object* v_____do__lift_3346_, lean_object* v___y_3347_, lean_object* v___y_3348_){
_start:
{
lean_object* v_res_3349_; 
v_res_3349_ = l_Std_Http_Body_Stream_isClosed___lam__0(v_____do__lift_3346_, v___y_3347_);
lean_dec(v___y_3347_);
lean_dec_ref(v_____do__lift_3346_);
return v_res_3349_;
}
}
static lean_object* _init_l_Std_Http_Body_Stream_isClosed___closed__1(void){
_start:
{
lean_object* v___x_3351_; 
v___x_3351_ = l_Std_Async_EAsync_instMonad___redArg();
return v___x_3351_;
}
}
static lean_object* _init_l_Std_Http_Body_Stream_isClosed___closed__2(void){
_start:
{
lean_object* v___x_3352_; 
v___x_3352_ = l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg();
return v___x_3352_;
}
}
static lean_object* _init_l_Std_Http_Body_Stream_isClosed___closed__6(void){
_start:
{
lean_object* v___x_3358_; lean_object* v___f_3359_; lean_object* v___f_3360_; 
v___x_3358_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__2, &l_Std_Http_Body_Stream_isClosed___closed__2_once, _init_l_Std_Http_Body_Stream_isClosed___closed__2);
v___f_3359_ = ((lean_object*)(l_Std_Http_Body_Stream_isClosed___closed__5));
v___f_3360_ = lean_alloc_closure((void*)(l_instMonadLiftTOfMonadLift___redArg___lam__0), 4, 2);
lean_closure_set(v___f_3360_, 0, v___f_3359_);
lean_closure_set(v___f_3360_, 1, v___x_3358_);
return v___f_3360_;
}
}
static lean_object* _init_l_Std_Http_Body_Stream_isClosed___closed__11(void){
_start:
{
lean_object* v___x_3369_; lean_object* v___f_3370_; lean_object* v___f_3371_; 
v___x_3369_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__2, &l_Std_Http_Body_Stream_isClosed___closed__2_once, _init_l_Std_Http_Body_Stream_isClosed___closed__2);
v___f_3370_ = ((lean_object*)(l_Std_Http_Body_Stream_isClosed___closed__10));
v___f_3371_ = lean_alloc_closure((void*)(l_instMonadLiftTOfMonadLift___redArg___lam__0), 4, 2);
lean_closure_set(v___f_3371_, 0, v___f_3370_);
lean_closure_set(v___f_3371_, 1, v___x_3369_);
return v___f_3371_;
}
}
static lean_object* _init_l_Std_Http_Body_Stream_isClosed___closed__12(void){
_start:
{
lean_object* v___f_3372_; lean_object* v___x_3373_; 
v___f_3372_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__11, &l_Std_Http_Body_Stream_isClosed___closed__11_once, _init_l_Std_Http_Body_Stream_isClosed___closed__11);
v___x_3373_ = lean_alloc_closure((void*)(l_StateRefT_x27_get___boxed), 5, 4);
lean_closure_set(v___x_3373_, 0, lean_box(0));
lean_closure_set(v___x_3373_, 1, lean_box(0));
lean_closure_set(v___x_3373_, 2, lean_box(0));
lean_closure_set(v___x_3373_, 3, v___f_3372_);
return v___x_3373_;
}
}
static lean_object* _init_l_Std_Http_Body_Stream_isClosed___closed__13(void){
_start:
{
lean_object* v___f_3374_; lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; 
v___f_3374_ = ((lean_object*)(l_Std_Http_Body_Stream_isClosed___closed__0));
v___x_3375_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__12, &l_Std_Http_Body_Stream_isClosed___closed__12_once, _init_l_Std_Http_Body_Stream_isClosed___closed__12);
v___x_3376_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__1, &l_Std_Http_Body_Stream_isClosed___closed__1_once, _init_l_Std_Http_Body_Stream_isClosed___closed__1);
v___x_3377_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_3377_, 0, lean_box(0));
lean_closure_set(v___x_3377_, 1, lean_box(0));
lean_closure_set(v___x_3377_, 2, v___x_3376_);
lean_closure_set(v___x_3377_, 3, lean_box(0));
lean_closure_set(v___x_3377_, 4, lean_box(0));
lean_closure_set(v___x_3377_, 5, v___x_3375_);
lean_closure_set(v___x_3377_, 6, v___f_3374_);
return v___x_3377_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_isClosed(lean_object* v_stream_3378_){
_start:
{
lean_object* v___x_3380_; lean_object* v___f_3381_; lean_object* v___f_3382_; lean_object* v___x_3383_; lean_object* v___x_220__overap_3384_; lean_object* v___x_3385_; 
v___x_3380_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__1, &l_Std_Http_Body_Stream_isClosed___closed__1_once, _init_l_Std_Http_Body_Stream_isClosed___closed__1);
v___f_3381_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__6, &l_Std_Http_Body_Stream_isClosed___closed__6_once, _init_l_Std_Http_Body_Stream_isClosed___closed__6);
v___f_3382_ = ((lean_object*)(l_Std_Http_Body_Stream_isClosed___closed__7));
v___x_3383_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__13, &l_Std_Http_Body_Stream_isClosed___closed__13_once, _init_l_Std_Http_Body_Stream_isClosed___closed__13);
v___x_220__overap_3384_ = l_Std_Mutex_atomically___redArg(v___x_3380_, v___f_3381_, v___f_3382_, v_stream_3378_, v___x_3383_);
v___x_3385_ = lean_apply_1(v___x_220__overap_3384_, lean_box(0));
return v___x_3385_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_isClosed___boxed(lean_object* v_stream_3386_, lean_object* v_a_3387_){
_start:
{
lean_object* v_res_3388_; 
v_res_3388_ = l_Std_Http_Body_Stream_isClosed(v_stream_3386_);
return v_res_3388_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_getKnownSize___lam__0(lean_object* v_____do__lift_3389_, lean_object* v___y_3390_){
_start:
{
lean_object* v_knownSize_3392_; lean_object* v___x_3393_; lean_object* v___x_3394_; 
v_knownSize_3392_ = lean_ctor_get(v_____do__lift_3389_, 5);
lean_inc(v_knownSize_3392_);
v___x_3393_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3393_, 0, v_knownSize_3392_);
v___x_3394_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3394_, 0, v___x_3393_);
return v___x_3394_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_getKnownSize___lam__0___boxed(lean_object* v_____do__lift_3395_, lean_object* v___y_3396_, lean_object* v___y_3397_){
_start:
{
lean_object* v_res_3398_; 
v_res_3398_ = l_Std_Http_Body_Stream_getKnownSize___lam__0(v_____do__lift_3395_, v___y_3396_);
lean_dec(v___y_3396_);
lean_dec_ref(v_____do__lift_3395_);
return v_res_3398_;
}
}
static lean_object* _init_l_Std_Http_Body_Stream_getKnownSize___closed__1(void){
_start:
{
lean_object* v___f_3400_; lean_object* v___x_3401_; lean_object* v___x_3402_; lean_object* v___x_3403_; 
v___f_3400_ = ((lean_object*)(l_Std_Http_Body_Stream_getKnownSize___closed__0));
v___x_3401_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__12, &l_Std_Http_Body_Stream_isClosed___closed__12_once, _init_l_Std_Http_Body_Stream_isClosed___closed__12);
v___x_3402_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__1, &l_Std_Http_Body_Stream_isClosed___closed__1_once, _init_l_Std_Http_Body_Stream_isClosed___closed__1);
v___x_3403_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_3403_, 0, lean_box(0));
lean_closure_set(v___x_3403_, 1, lean_box(0));
lean_closure_set(v___x_3403_, 2, v___x_3402_);
lean_closure_set(v___x_3403_, 3, lean_box(0));
lean_closure_set(v___x_3403_, 4, lean_box(0));
lean_closure_set(v___x_3403_, 5, v___x_3401_);
lean_closure_set(v___x_3403_, 6, v___f_3400_);
return v___x_3403_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_getKnownSize(lean_object* v_stream_3404_){
_start:
{
lean_object* v___x_3406_; lean_object* v___f_3407_; lean_object* v___f_3408_; lean_object* v___x_3409_; lean_object* v___x_214__overap_3410_; lean_object* v___x_3411_; 
v___x_3406_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__1, &l_Std_Http_Body_Stream_isClosed___closed__1_once, _init_l_Std_Http_Body_Stream_isClosed___closed__1);
v___f_3407_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__6, &l_Std_Http_Body_Stream_isClosed___closed__6_once, _init_l_Std_Http_Body_Stream_isClosed___closed__6);
v___f_3408_ = ((lean_object*)(l_Std_Http_Body_Stream_isClosed___closed__7));
v___x_3409_ = lean_obj_once(&l_Std_Http_Body_Stream_getKnownSize___closed__1, &l_Std_Http_Body_Stream_getKnownSize___closed__1_once, _init_l_Std_Http_Body_Stream_getKnownSize___closed__1);
v___x_214__overap_3410_ = l_Std_Mutex_atomically___redArg(v___x_3406_, v___f_3407_, v___f_3408_, v_stream_3404_, v___x_3409_);
v___x_3411_ = lean_apply_1(v___x_214__overap_3410_, lean_box(0));
return v___x_3411_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_getKnownSize___boxed(lean_object* v_stream_3412_, lean_object* v_a_3413_){
_start:
{
lean_object* v_res_3414_; 
v_res_3414_ = l_Std_Http_Body_Stream_getKnownSize(v_stream_3412_);
return v_res_3414_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_setKnownSize___lam__0(lean_object* v_size_3415_, lean_object* v___y_3416_){
_start:
{
lean_object* v___x_3418_; lean_object* v_pendingProducer_3419_; lean_object* v_pendingConsumer_3420_; lean_object* v_interestWaiter_3421_; lean_object* v_closedWaiter_3422_; lean_object* v_ended_3423_; lean_object* v_pendingIncomplete_3424_; uint8_t v_closeAfterProducer_3425_; lean_object* v___x_3427_; uint8_t v_isShared_3428_; uint8_t v_isSharedCheck_3434_; 
v___x_3418_ = lean_st_ref_take(v___y_3416_);
v_pendingProducer_3419_ = lean_ctor_get(v___x_3418_, 0);
v_pendingConsumer_3420_ = lean_ctor_get(v___x_3418_, 1);
v_interestWaiter_3421_ = lean_ctor_get(v___x_3418_, 2);
v_closedWaiter_3422_ = lean_ctor_get(v___x_3418_, 3);
v_ended_3423_ = lean_ctor_get(v___x_3418_, 4);
v_pendingIncomplete_3424_ = lean_ctor_get(v___x_3418_, 6);
v_closeAfterProducer_3425_ = lean_ctor_get_uint8(v___x_3418_, sizeof(void*)*7);
v_isSharedCheck_3434_ = !lean_is_exclusive(v___x_3418_);
if (v_isSharedCheck_3434_ == 0)
{
lean_object* v_unused_3435_; 
v_unused_3435_ = lean_ctor_get(v___x_3418_, 5);
lean_dec(v_unused_3435_);
v___x_3427_ = v___x_3418_;
v_isShared_3428_ = v_isSharedCheck_3434_;
goto v_resetjp_3426_;
}
else
{
lean_inc(v_pendingIncomplete_3424_);
lean_inc(v_ended_3423_);
lean_inc(v_closedWaiter_3422_);
lean_inc(v_interestWaiter_3421_);
lean_inc(v_pendingConsumer_3420_);
lean_inc(v_pendingProducer_3419_);
lean_dec(v___x_3418_);
v___x_3427_ = lean_box(0);
v_isShared_3428_ = v_isSharedCheck_3434_;
goto v_resetjp_3426_;
}
v_resetjp_3426_:
{
lean_object* v___x_3430_; 
if (v_isShared_3428_ == 0)
{
lean_ctor_set(v___x_3427_, 5, v_size_3415_);
v___x_3430_ = v___x_3427_;
goto v_reusejp_3429_;
}
else
{
lean_object* v_reuseFailAlloc_3433_; 
v_reuseFailAlloc_3433_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_3433_, 0, v_pendingProducer_3419_);
lean_ctor_set(v_reuseFailAlloc_3433_, 1, v_pendingConsumer_3420_);
lean_ctor_set(v_reuseFailAlloc_3433_, 2, v_interestWaiter_3421_);
lean_ctor_set(v_reuseFailAlloc_3433_, 3, v_closedWaiter_3422_);
lean_ctor_set(v_reuseFailAlloc_3433_, 4, v_ended_3423_);
lean_ctor_set(v_reuseFailAlloc_3433_, 5, v_size_3415_);
lean_ctor_set(v_reuseFailAlloc_3433_, 6, v_pendingIncomplete_3424_);
lean_ctor_set_uint8(v_reuseFailAlloc_3433_, sizeof(void*)*7, v_closeAfterProducer_3425_);
v___x_3430_ = v_reuseFailAlloc_3433_;
goto v_reusejp_3429_;
}
v_reusejp_3429_:
{
lean_object* v___x_3431_; lean_object* v___x_3432_; 
v___x_3431_ = lean_st_ref_put(v___y_3416_, v___x_3430_);
v___x_3432_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_3432_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_setKnownSize___lam__0___boxed(lean_object* v_size_3436_, lean_object* v___y_3437_, lean_object* v___y_3438_){
_start:
{
lean_object* v_res_3439_; 
v_res_3439_ = l_Std_Http_Body_Stream_setKnownSize___lam__0(v_size_3436_, v___y_3437_);
lean_dec(v___y_3437_);
return v_res_3439_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_setKnownSize(lean_object* v_stream_3440_, lean_object* v_size_3441_){
_start:
{
lean_object* v___f_3443_; lean_object* v___x_3444_; lean_object* v___f_3445_; lean_object* v___f_3446_; lean_object* v___x_210__overap_3447_; lean_object* v___x_3448_; 
v___f_3443_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_setKnownSize___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3443_, 0, v_size_3441_);
v___x_3444_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__1, &l_Std_Http_Body_Stream_isClosed___closed__1_once, _init_l_Std_Http_Body_Stream_isClosed___closed__1);
v___f_3445_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__6, &l_Std_Http_Body_Stream_isClosed___closed__6_once, _init_l_Std_Http_Body_Stream_isClosed___closed__6);
v___f_3446_ = ((lean_object*)(l_Std_Http_Body_Stream_isClosed___closed__7));
v___x_210__overap_3447_ = l_Std_Mutex_atomically___redArg(v___x_3444_, v___f_3445_, v___f_3446_, v_stream_3440_, v___f_3443_);
v___x_3448_ = lean_apply_1(v___x_210__overap_3447_, lean_box(0));
return v___x_3448_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_setKnownSize___boxed(lean_object* v_stream_3449_, lean_object* v_size_3450_, lean_object* v_a_3451_){
_start:
{
lean_object* v_res_3452_; 
v_res_3452_ = l_Std_Http_Body_Stream_setKnownSize(v_stream_3449_, v_size_3450_);
return v_res_3452_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___lam__0(lean_object* v_pendingProducer_3453_, lean_object* v_pendingConsumer_3454_, lean_object* v_closedWaiter_3455_, lean_object* v_ended_3456_, lean_object* v_knownSize_3457_, lean_object* v_pendingIncomplete_3458_, uint8_t v_closeAfterProducer_3459_, lean_object* v_a_3460_, lean_object* v___x_3461_, lean_object* v_x_3462_){
_start:
{
if (lean_obj_tag(v_x_3462_) == 0)
{
lean_object* v___x_3464_; 
lean_dec(v_pendingIncomplete_3458_);
lean_dec(v_knownSize_3457_);
lean_dec(v_ended_3456_);
lean_dec(v_closedWaiter_3455_);
lean_dec(v_pendingConsumer_3454_);
lean_dec(v_pendingProducer_3453_);
v___x_3464_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3464_, 0, v_x_3462_);
return v___x_3464_;
}
else
{
lean_object* v___x_3466_; uint8_t v_isShared_3467_; uint8_t v_isSharedCheck_3475_; 
v_isSharedCheck_3475_ = !lean_is_exclusive(v_x_3462_);
if (v_isSharedCheck_3475_ == 0)
{
lean_object* v_unused_3476_; 
v_unused_3476_ = lean_ctor_get(v_x_3462_, 0);
lean_dec(v_unused_3476_);
v___x_3466_ = v_x_3462_;
v_isShared_3467_ = v_isSharedCheck_3475_;
goto v_resetjp_3465_;
}
else
{
lean_dec(v_x_3462_);
v___x_3466_ = lean_box(0);
v_isShared_3467_ = v_isSharedCheck_3475_;
goto v_resetjp_3465_;
}
v_resetjp_3465_:
{
lean_object* v___x_3468_; lean_object* v___x_3469_; lean_object* v___x_3470_; lean_object* v___x_3472_; 
v___x_3468_ = lean_box(0);
v___x_3469_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_3469_, 0, v_pendingProducer_3453_);
lean_ctor_set(v___x_3469_, 1, v_pendingConsumer_3454_);
lean_ctor_set(v___x_3469_, 2, v___x_3468_);
lean_ctor_set(v___x_3469_, 3, v_closedWaiter_3455_);
lean_ctor_set(v___x_3469_, 4, v_ended_3456_);
lean_ctor_set(v___x_3469_, 5, v_knownSize_3457_);
lean_ctor_set(v___x_3469_, 6, v_pendingIncomplete_3458_);
lean_ctor_set_uint8(v___x_3469_, sizeof(void*)*7, v_closeAfterProducer_3459_);
v___x_3470_ = lean_st_ref_swap(v_a_3460_, v___x_3469_);
lean_dec(v___x_3470_);
if (v_isShared_3467_ == 0)
{
lean_ctor_set(v___x_3466_, 0, v___x_3461_);
v___x_3472_ = v___x_3466_;
goto v_reusejp_3471_;
}
else
{
lean_object* v_reuseFailAlloc_3474_; 
v_reuseFailAlloc_3474_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3474_, 0, v___x_3461_);
v___x_3472_ = v_reuseFailAlloc_3474_;
goto v_reusejp_3471_;
}
v_reusejp_3471_:
{
lean_object* v___x_3473_; 
v___x_3473_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3473_, 0, v___x_3472_);
return v___x_3473_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___lam__0___boxed(lean_object* v_pendingProducer_3477_, lean_object* v_pendingConsumer_3478_, lean_object* v_closedWaiter_3479_, lean_object* v_ended_3480_, lean_object* v_knownSize_3481_, lean_object* v_pendingIncomplete_3482_, lean_object* v_closeAfterProducer_3483_, lean_object* v_a_3484_, lean_object* v___x_3485_, lean_object* v_x_3486_, lean_object* v___y_3487_){
_start:
{
uint8_t v_closeAfterProducer_boxed_3488_; lean_object* v_res_3489_; 
v_closeAfterProducer_boxed_3488_ = lean_unbox(v_closeAfterProducer_3483_);
v_res_3489_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___lam__0(v_pendingProducer_3477_, v_pendingConsumer_3478_, v_closedWaiter_3479_, v_ended_3480_, v_knownSize_3481_, v_pendingIncomplete_3482_, v_closeAfterProducer_boxed_3488_, v_a_3484_, v___x_3485_, v_x_3486_);
lean_dec(v_a_3484_);
return v_res_3489_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___lam__1(lean_object* v_a_3490_, lean_object* v_x_3491_){
_start:
{
if (lean_obj_tag(v_x_3491_) == 0)
{
lean_object* v_a_3493_; lean_object* v___x_3495_; uint8_t v_isShared_3496_; uint8_t v_isSharedCheck_3501_; 
v_a_3493_ = lean_ctor_get(v_x_3491_, 0);
v_isSharedCheck_3501_ = !lean_is_exclusive(v_x_3491_);
if (v_isSharedCheck_3501_ == 0)
{
v___x_3495_ = v_x_3491_;
v_isShared_3496_ = v_isSharedCheck_3501_;
goto v_resetjp_3494_;
}
else
{
lean_inc(v_a_3493_);
lean_dec(v_x_3491_);
v___x_3495_ = lean_box(0);
v_isShared_3496_ = v_isSharedCheck_3501_;
goto v_resetjp_3494_;
}
v_resetjp_3494_:
{
lean_object* v___x_3498_; 
if (v_isShared_3496_ == 0)
{
v___x_3498_ = v___x_3495_;
goto v_reusejp_3497_;
}
else
{
lean_object* v_reuseFailAlloc_3500_; 
v_reuseFailAlloc_3500_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3500_, 0, v_a_3493_);
v___x_3498_ = v_reuseFailAlloc_3500_;
goto v_reusejp_3497_;
}
v_reusejp_3497_:
{
lean_object* v___x_3499_; 
v___x_3499_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3499_, 0, v___x_3498_);
return v___x_3499_;
}
}
}
else
{
lean_object* v_a_3502_; lean_object* v_interestWaiter_3503_; 
v_a_3502_ = lean_ctor_get(v_x_3491_, 0);
lean_inc(v_a_3502_);
lean_dec_ref_known(v_x_3491_, 1);
v_interestWaiter_3503_ = lean_ctor_get(v_a_3502_, 2);
lean_inc(v_interestWaiter_3503_);
if (lean_obj_tag(v_interestWaiter_3503_) == 0)
{
lean_object* v___x_3504_; 
lean_dec(v_a_3502_);
v___x_3504_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_3504_;
}
else
{
lean_object* v_pendingProducer_3505_; lean_object* v_pendingConsumer_3506_; lean_object* v_closedWaiter_3507_; lean_object* v_ended_3508_; lean_object* v_knownSize_3509_; lean_object* v_pendingIncomplete_3510_; uint8_t v_closeAfterProducer_3511_; lean_object* v_val_3512_; uint8_t v___x_3513_; lean_object* v___x_3514_; lean_object* v___x_3515_; lean_object* v___f_3516_; lean_object* v___x_3517_; uint8_t v___x_3518_; uint8_t v___x_3519_; lean_object* v___x_3520_; lean_object* v___x_3521_; 
v_pendingProducer_3505_ = lean_ctor_get(v_a_3502_, 0);
lean_inc(v_pendingProducer_3505_);
v_pendingConsumer_3506_ = lean_ctor_get(v_a_3502_, 1);
lean_inc(v_pendingConsumer_3506_);
v_closedWaiter_3507_ = lean_ctor_get(v_a_3502_, 3);
lean_inc(v_closedWaiter_3507_);
v_ended_3508_ = lean_ctor_get(v_a_3502_, 4);
lean_inc(v_ended_3508_);
v_knownSize_3509_ = lean_ctor_get(v_a_3502_, 5);
lean_inc(v_knownSize_3509_);
v_pendingIncomplete_3510_ = lean_ctor_get(v_a_3502_, 6);
lean_inc(v_pendingIncomplete_3510_);
v_closeAfterProducer_3511_ = lean_ctor_get_uint8(v_a_3502_, sizeof(void*)*7);
lean_dec(v_a_3502_);
v_val_3512_ = lean_ctor_get(v_interestWaiter_3503_, 0);
lean_inc(v_val_3512_);
lean_dec_ref_known(v_interestWaiter_3503_, 1);
v___x_3513_ = 1;
v___x_3514_ = lean_box(0);
v___x_3515_ = lean_box(v_closeAfterProducer_3511_);
lean_inc(v_a_3490_);
v___f_3516_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___lam__0___boxed), 11, 9);
lean_closure_set(v___f_3516_, 0, v_pendingProducer_3505_);
lean_closure_set(v___f_3516_, 1, v_pendingConsumer_3506_);
lean_closure_set(v___f_3516_, 2, v_closedWaiter_3507_);
lean_closure_set(v___f_3516_, 3, v_ended_3508_);
lean_closure_set(v___f_3516_, 4, v_knownSize_3509_);
lean_closure_set(v___f_3516_, 5, v_pendingIncomplete_3510_);
lean_closure_set(v___f_3516_, 6, v___x_3515_);
lean_closure_set(v___f_3516_, 7, v_a_3490_);
lean_closure_set(v___f_3516_, 8, v___x_3514_);
v___x_3517_ = lean_unsigned_to_nat(0u);
v___x_3518_ = 0;
v___x_3519_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_resolveInterestWaiter(v_val_3512_, v___x_3513_);
lean_dec(v_val_3512_);
v___x_3520_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_3521_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3517_, v___x_3518_, v___x_3520_, v___f_3516_);
return v___x_3521_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___lam__1___boxed(lean_object* v_a_3522_, lean_object* v_x_3523_, lean_object* v___y_3524_){
_start:
{
lean_object* v_res_3525_; 
v_res_3525_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___lam__1(v_a_3522_, v_x_3523_);
lean_dec(v_a_3522_);
return v_res_3525_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0(lean_object* v_a_3526_){
_start:
{
lean_object* v___f_3528_; lean_object* v___x_3529_; uint8_t v___x_3530_; lean_object* v___x_3531_; lean_object* v___x_3532_; lean_object* v___x_3533_; lean_object* v___x_3534_; 
lean_inc(v_a_3526_);
v___f_3528_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___lam__1___boxed), 3, 1);
lean_closure_set(v___f_3528_, 0, v_a_3526_);
v___x_3529_ = lean_unsigned_to_nat(0u);
v___x_3530_ = 0;
v___x_3531_ = lean_st_ref_get(v_a_3526_);
v___x_3532_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3532_, 0, v___x_3531_);
v___x_3533_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3533_, 0, v___x_3532_);
v___x_3534_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3529_, v___x_3530_, v___x_3533_, v___f_3528_);
return v___x_3534_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___boxed(lean_object* v_a_3535_, lean_object* v___y_3536_){
_start:
{
lean_object* v_res_3537_; 
v_res_3537_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0(v_a_3535_);
lean_dec(v_a_3535_);
return v_res_3537_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___lam__0(lean_object* v_promise_3538_, lean_object* v_x_3539_){
_start:
{
if (lean_obj_tag(v_x_3539_) == 0)
{
lean_object* v_a_3541_; lean_object* v___x_3543_; uint8_t v_isShared_3544_; uint8_t v_isSharedCheck_3549_; 
v_a_3541_ = lean_ctor_get(v_x_3539_, 0);
v_isSharedCheck_3549_ = !lean_is_exclusive(v_x_3539_);
if (v_isSharedCheck_3549_ == 0)
{
v___x_3543_ = v_x_3539_;
v_isShared_3544_ = v_isSharedCheck_3549_;
goto v_resetjp_3542_;
}
else
{
lean_inc(v_a_3541_);
lean_dec(v_x_3539_);
v___x_3543_ = lean_box(0);
v_isShared_3544_ = v_isSharedCheck_3549_;
goto v_resetjp_3542_;
}
v_resetjp_3542_:
{
lean_object* v___x_3546_; 
if (v_isShared_3544_ == 0)
{
v___x_3546_ = v___x_3543_;
goto v_reusejp_3545_;
}
else
{
lean_object* v_reuseFailAlloc_3548_; 
v_reuseFailAlloc_3548_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3548_, 0, v_a_3541_);
v___x_3546_ = v_reuseFailAlloc_3548_;
goto v_reusejp_3545_;
}
v_reusejp_3545_:
{
lean_object* v___x_3547_; 
v___x_3547_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3547_, 0, v___x_3546_);
return v___x_3547_;
}
}
}
else
{
lean_object* v_a_3550_; lean_object* v___x_3552_; uint8_t v_isShared_3553_; uint8_t v_isSharedCheck_3559_; 
v_a_3550_ = lean_ctor_get(v_x_3539_, 0);
v_isSharedCheck_3559_ = !lean_is_exclusive(v_x_3539_);
if (v_isSharedCheck_3559_ == 0)
{
v___x_3552_ = v_x_3539_;
v_isShared_3553_ = v_isSharedCheck_3559_;
goto v_resetjp_3551_;
}
else
{
lean_inc(v_a_3550_);
lean_dec(v_x_3539_);
v___x_3552_ = lean_box(0);
v_isShared_3553_ = v_isSharedCheck_3559_;
goto v_resetjp_3551_;
}
v_resetjp_3551_:
{
lean_object* v___x_3554_; lean_object* v___x_3556_; 
v___x_3554_ = lean_io_promise_resolve(v_a_3550_, v_promise_3538_);
if (v_isShared_3553_ == 0)
{
lean_ctor_set(v___x_3552_, 0, v___x_3554_);
v___x_3556_ = v___x_3552_;
goto v_reusejp_3555_;
}
else
{
lean_object* v_reuseFailAlloc_3558_; 
v_reuseFailAlloc_3558_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3558_, 0, v___x_3554_);
v___x_3556_ = v_reuseFailAlloc_3558_;
goto v_reusejp_3555_;
}
v_reusejp_3555_:
{
lean_object* v___x_3557_; 
v___x_3557_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3557_, 0, v___x_3556_);
return v___x_3557_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___lam__0___boxed(lean_object* v_promise_3560_, lean_object* v_x_3561_, lean_object* v___y_3562_){
_start:
{
lean_object* v_res_3563_; 
v_res_3563_ = l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___lam__0(v_promise_3560_, v_x_3561_);
lean_dec(v_promise_3560_);
return v_res_3563_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___lam__1(lean_object* v_lose_3564_, lean_object* v___y_3565_, lean_object* v___f_3566_, lean_object* v_x_3567_){
_start:
{
if (lean_obj_tag(v_x_3567_) == 0)
{
lean_object* v_a_3569_; lean_object* v___x_3571_; uint8_t v_isShared_3572_; uint8_t v_isSharedCheck_3577_; 
lean_dec_ref(v___f_3566_);
lean_dec_ref(v_lose_3564_);
v_a_3569_ = lean_ctor_get(v_x_3567_, 0);
v_isSharedCheck_3577_ = !lean_is_exclusive(v_x_3567_);
if (v_isSharedCheck_3577_ == 0)
{
v___x_3571_ = v_x_3567_;
v_isShared_3572_ = v_isSharedCheck_3577_;
goto v_resetjp_3570_;
}
else
{
lean_inc(v_a_3569_);
lean_dec(v_x_3567_);
v___x_3571_ = lean_box(0);
v_isShared_3572_ = v_isSharedCheck_3577_;
goto v_resetjp_3570_;
}
v_resetjp_3570_:
{
lean_object* v___x_3574_; 
if (v_isShared_3572_ == 0)
{
v___x_3574_ = v___x_3571_;
goto v_reusejp_3573_;
}
else
{
lean_object* v_reuseFailAlloc_3576_; 
v_reuseFailAlloc_3576_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3576_, 0, v_a_3569_);
v___x_3574_ = v_reuseFailAlloc_3576_;
goto v_reusejp_3573_;
}
v_reusejp_3573_:
{
lean_object* v___x_3575_; 
v___x_3575_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3575_, 0, v___x_3574_);
return v___x_3575_;
}
}
}
else
{
lean_object* v_a_3578_; uint8_t v___x_3579_; 
v_a_3578_ = lean_ctor_get(v_x_3567_, 0);
lean_inc(v_a_3578_);
lean_dec_ref_known(v_x_3567_, 1);
v___x_3579_ = lean_unbox(v_a_3578_);
lean_dec(v_a_3578_);
if (v___x_3579_ == 0)
{
lean_object* v___x_3580_; 
lean_dec_ref(v___f_3566_);
lean_inc(v___y_3565_);
v___x_3580_ = lean_apply_2(v_lose_3564_, v___y_3565_, lean_box(0));
return v___x_3580_;
}
else
{
lean_object* v___x_3581_; uint8_t v___x_3582_; lean_object* v___x_3583_; lean_object* v___x_3584_; 
lean_dec_ref(v_lose_3564_);
v___x_3581_ = lean_unsigned_to_nat(0u);
v___x_3582_ = 0;
v___x_3583_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0(v___y_3565_);
v___x_3584_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3581_, v___x_3582_, v___x_3583_, v___f_3566_);
return v___x_3584_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___lam__1___boxed(lean_object* v_lose_3585_, lean_object* v___y_3586_, lean_object* v___f_3587_, lean_object* v_x_3588_, lean_object* v___y_3589_){
_start:
{
lean_object* v_res_3590_; 
v_res_3590_ = l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___lam__1(v_lose_3585_, v___y_3586_, v___f_3587_, v_x_3588_);
lean_dec(v___y_3586_);
return v_res_3590_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1(lean_object* v_w_3591_, lean_object* v_lose_3592_, lean_object* v___y_3593_){
_start:
{
lean_object* v_finished_3595_; lean_object* v_promise_3596_; lean_object* v___f_3597_; lean_object* v___f_3598_; lean_object* v___x_3599_; uint8_t v___x_3600_; lean_object* v___x_3601_; uint8_t v___y_3603_; uint8_t v___x_3611_; 
v_finished_3595_ = lean_ctor_get(v_w_3591_, 0);
lean_inc(v_finished_3595_);
v_promise_3596_ = lean_ctor_get(v_w_3591_, 1);
lean_inc(v_promise_3596_);
lean_dec_ref(v_w_3591_);
v___f_3597_ = lean_alloc_closure((void*)(l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3597_, 0, v_promise_3596_);
lean_inc(v___y_3593_);
v___f_3598_ = lean_alloc_closure((void*)(l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___lam__1___boxed), 5, 3);
lean_closure_set(v___f_3598_, 0, v_lose_3592_);
lean_closure_set(v___f_3598_, 1, v___y_3593_);
lean_closure_set(v___f_3598_, 2, v___f_3597_);
v___x_3599_ = lean_unsigned_to_nat(0u);
v___x_3600_ = 0;
v___x_3601_ = lean_st_ref_take(v_finished_3595_);
v___x_3611_ = lean_unbox(v___x_3601_);
lean_dec(v___x_3601_);
if (v___x_3611_ == 0)
{
uint8_t v___x_3612_; 
v___x_3612_ = 1;
v___y_3603_ = v___x_3612_;
goto v___jp_3602_;
}
else
{
v___y_3603_ = v___x_3600_;
goto v___jp_3602_;
}
v___jp_3602_:
{
uint8_t v___x_3604_; lean_object* v___x_3605_; lean_object* v___x_3606_; lean_object* v___x_3607_; lean_object* v___x_3608_; lean_object* v___x_3609_; lean_object* v___x_3610_; 
v___x_3604_ = 1;
v___x_3605_ = lean_box(v___x_3604_);
v___x_3606_ = lean_st_ref_put(v_finished_3595_, v___x_3605_);
lean_dec(v_finished_3595_);
v___x_3607_ = lean_box(v___y_3603_);
v___x_3608_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3608_, 0, v___x_3607_);
v___x_3609_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3609_, 0, v___x_3608_);
v___x_3610_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3599_, v___x_3600_, v___x_3609_, v___f_3598_);
return v___x_3610_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___boxed(lean_object* v_w_3613_, lean_object* v_lose_3614_, lean_object* v___y_3615_, lean_object* v___y_3616_){
_start:
{
lean_object* v_res_3617_; 
v_res_3617_ = l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1(v_w_3613_, v_lose_3614_, v___y_3615_);
lean_dec(v___y_3615_);
return v_res_3617_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__1(lean_object* v___y_3618_, lean_object* v_x_3619_){
_start:
{
if (lean_obj_tag(v_x_3619_) == 0)
{
lean_object* v___x_3621_; 
v___x_3621_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3621_, 0, v_x_3619_);
return v___x_3621_;
}
else
{
lean_object* v___x_3622_; 
lean_dec_ref_known(v_x_3619_, 1);
v___x_3622_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0(v___y_3618_);
return v___x_3622_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__1___boxed(lean_object* v___y_3623_, lean_object* v_x_3624_, lean_object* v___y_3625_){
_start:
{
lean_object* v_res_3626_; 
v_res_3626_ = l_Std_Http_Body_Stream_recvSelector___lam__1(v___y_3623_, v_x_3624_);
lean_dec(v___y_3623_);
return v_res_3626_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__0(lean_object* v_waiter_3627_, lean_object* v_pendingProducer_3628_, lean_object* v_interestWaiter_3629_, lean_object* v_closedWaiter_3630_, lean_object* v_ended_3631_, lean_object* v_knownSize_3632_, lean_object* v_pendingIncomplete_3633_, uint8_t v_closeAfterProducer_3634_, uint8_t v_a_3635_, lean_object* v_____r_3636_, lean_object* v___y_3637_){
_start:
{
lean_object* v___f_3639_; lean_object* v___x_3640_; lean_object* v___x_3641_; lean_object* v___x_3642_; lean_object* v___x_3643_; lean_object* v___x_3644_; lean_object* v___x_3645_; lean_object* v___x_3646_; 
lean_inc(v___y_3637_);
v___f_3639_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_recvSelector___lam__1___boxed), 3, 1);
lean_closure_set(v___f_3639_, 0, v___y_3637_);
v___x_3640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3640_, 0, v_waiter_3627_);
v___x_3641_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3641_, 0, v___x_3640_);
v___x_3642_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_3642_, 0, v_pendingProducer_3628_);
lean_ctor_set(v___x_3642_, 1, v___x_3641_);
lean_ctor_set(v___x_3642_, 2, v_interestWaiter_3629_);
lean_ctor_set(v___x_3642_, 3, v_closedWaiter_3630_);
lean_ctor_set(v___x_3642_, 4, v_ended_3631_);
lean_ctor_set(v___x_3642_, 5, v_knownSize_3632_);
lean_ctor_set(v___x_3642_, 6, v_pendingIncomplete_3633_);
lean_ctor_set_uint8(v___x_3642_, sizeof(void*)*7, v_closeAfterProducer_3634_);
v___x_3643_ = lean_unsigned_to_nat(0u);
v___x_3644_ = lean_st_ref_swap(v___y_3637_, v___x_3642_);
lean_dec(v___x_3644_);
v___x_3645_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_3646_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3643_, v_a_3635_, v___x_3645_, v___f_3639_);
return v___x_3646_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__0___boxed(lean_object* v_waiter_3647_, lean_object* v_pendingProducer_3648_, lean_object* v_interestWaiter_3649_, lean_object* v_closedWaiter_3650_, lean_object* v_ended_3651_, lean_object* v_knownSize_3652_, lean_object* v_pendingIncomplete_3653_, lean_object* v_closeAfterProducer_3654_, lean_object* v_a_3655_, lean_object* v_____r_3656_, lean_object* v___y_3657_, lean_object* v___y_3658_){
_start:
{
uint8_t v_closeAfterProducer_boxed_3659_; uint8_t v_a_5685__boxed_3660_; lean_object* v_res_3661_; 
v_closeAfterProducer_boxed_3659_ = lean_unbox(v_closeAfterProducer_3654_);
v_a_5685__boxed_3660_ = lean_unbox(v_a_3655_);
v_res_3661_ = l_Std_Http_Body_Stream_recvSelector___lam__0(v_waiter_3647_, v_pendingProducer_3648_, v_interestWaiter_3649_, v_closedWaiter_3650_, v_ended_3651_, v_knownSize_3652_, v_pendingIncomplete_3653_, v_closeAfterProducer_boxed_3659_, v_a_5685__boxed_3660_, v_____r_3656_, v___y_3657_);
lean_dec(v___y_3657_);
return v_res_3661_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__3(lean_object* v_waiter_3666_, uint8_t v_a_3667_, lean_object* v___y_3668_, lean_object* v_x_3669_){
_start:
{
if (lean_obj_tag(v_x_3669_) == 0)
{
lean_object* v_a_3671_; lean_object* v___x_3673_; uint8_t v_isShared_3674_; uint8_t v_isSharedCheck_3679_; 
lean_dec_ref(v_waiter_3666_);
v_a_3671_ = lean_ctor_get(v_x_3669_, 0);
v_isSharedCheck_3679_ = !lean_is_exclusive(v_x_3669_);
if (v_isSharedCheck_3679_ == 0)
{
v___x_3673_ = v_x_3669_;
v_isShared_3674_ = v_isSharedCheck_3679_;
goto v_resetjp_3672_;
}
else
{
lean_inc(v_a_3671_);
lean_dec(v_x_3669_);
v___x_3673_ = lean_box(0);
v_isShared_3674_ = v_isSharedCheck_3679_;
goto v_resetjp_3672_;
}
v_resetjp_3672_:
{
lean_object* v___x_3676_; 
if (v_isShared_3674_ == 0)
{
v___x_3676_ = v___x_3673_;
goto v_reusejp_3675_;
}
else
{
lean_object* v_reuseFailAlloc_3678_; 
v_reuseFailAlloc_3678_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3678_, 0, v_a_3671_);
v___x_3676_ = v_reuseFailAlloc_3678_;
goto v_reusejp_3675_;
}
v_reusejp_3675_:
{
lean_object* v___x_3677_; 
v___x_3677_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3677_, 0, v___x_3676_);
return v___x_3677_;
}
}
}
else
{
lean_object* v_a_3680_; lean_object* v_pendingProducer_3681_; lean_object* v_pendingConsumer_3682_; lean_object* v_interestWaiter_3683_; lean_object* v_closedWaiter_3684_; lean_object* v_ended_3685_; lean_object* v_knownSize_3686_; lean_object* v_pendingIncomplete_3687_; uint8_t v_closeAfterProducer_3688_; lean_object* v___x_3689_; lean_object* v___x_3690_; lean_object* v___f_3691_; 
v_a_3680_ = lean_ctor_get(v_x_3669_, 0);
lean_inc(v_a_3680_);
lean_dec_ref_known(v_x_3669_, 1);
v_pendingProducer_3681_ = lean_ctor_get(v_a_3680_, 0);
lean_inc_n(v_pendingProducer_3681_, 2);
v_pendingConsumer_3682_ = lean_ctor_get(v_a_3680_, 1);
lean_inc(v_pendingConsumer_3682_);
v_interestWaiter_3683_ = lean_ctor_get(v_a_3680_, 2);
lean_inc_n(v_interestWaiter_3683_, 2);
v_closedWaiter_3684_ = lean_ctor_get(v_a_3680_, 3);
lean_inc_n(v_closedWaiter_3684_, 2);
v_ended_3685_ = lean_ctor_get(v_a_3680_, 4);
lean_inc_n(v_ended_3685_, 2);
v_knownSize_3686_ = lean_ctor_get(v_a_3680_, 5);
lean_inc_n(v_knownSize_3686_, 2);
v_pendingIncomplete_3687_ = lean_ctor_get(v_a_3680_, 6);
lean_inc_n(v_pendingIncomplete_3687_, 2);
v_closeAfterProducer_3688_ = lean_ctor_get_uint8(v_a_3680_, sizeof(void*)*7);
lean_dec(v_a_3680_);
v___x_3689_ = lean_box(v_closeAfterProducer_3688_);
v___x_3690_ = lean_box(v_a_3667_);
lean_inc_ref(v_waiter_3666_);
v___f_3691_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_recvSelector___lam__0___boxed), 12, 9);
lean_closure_set(v___f_3691_, 0, v_waiter_3666_);
lean_closure_set(v___f_3691_, 1, v_pendingProducer_3681_);
lean_closure_set(v___f_3691_, 2, v_interestWaiter_3683_);
lean_closure_set(v___f_3691_, 3, v_closedWaiter_3684_);
lean_closure_set(v___f_3691_, 4, v_ended_3685_);
lean_closure_set(v___f_3691_, 5, v_knownSize_3686_);
lean_closure_set(v___f_3691_, 6, v_pendingIncomplete_3687_);
lean_closure_set(v___f_3691_, 7, v___x_3689_);
lean_closure_set(v___f_3691_, 8, v___x_3690_);
if (lean_obj_tag(v_pendingConsumer_3682_) == 0)
{
lean_object* v___x_3692_; lean_object* v___x_3693_; 
lean_dec_ref(v___f_3691_);
v___x_3692_ = lean_box(0);
v___x_3693_ = l_Std_Http_Body_Stream_recvSelector___lam__0(v_waiter_3666_, v_pendingProducer_3681_, v_interestWaiter_3683_, v_closedWaiter_3684_, v_ended_3685_, v_knownSize_3686_, v_pendingIncomplete_3687_, v_closeAfterProducer_3688_, v_a_3667_, v___x_3692_, v___y_3668_);
return v___x_3693_;
}
else
{
lean_object* v___f_3694_; lean_object* v___x_3695_; lean_object* v___x_3696_; lean_object* v___x_3697_; 
lean_dec_ref_known(v_pendingConsumer_3682_, 1);
lean_dec(v_pendingIncomplete_3687_);
lean_dec(v_knownSize_3686_);
lean_dec(v_ended_3685_);
lean_dec(v_closedWaiter_3684_);
lean_dec(v_interestWaiter_3683_);
lean_dec(v_pendingProducer_3681_);
lean_dec_ref(v_waiter_3666_);
lean_inc(v___y_3668_);
v___f_3694_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__4___boxed), 4, 2);
lean_closure_set(v___f_3694_, 0, v___f_3691_);
lean_closure_set(v___f_3694_, 1, v___y_3668_);
v___x_3695_ = lean_unsigned_to_nat(0u);
v___x_3696_ = ((lean_object*)(l_Std_Http_Body_Stream_recvSelector___lam__3___closed__1));
v___x_3697_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3695_, v_a_3667_, v___x_3696_, v___f_3694_);
return v___x_3697_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__3___boxed(lean_object* v_waiter_3698_, lean_object* v_a_3699_, lean_object* v___y_3700_, lean_object* v_x_3701_, lean_object* v___y_3702_){
_start:
{
uint8_t v_a_5726__boxed_3703_; lean_object* v_res_3704_; 
v_a_5726__boxed_3703_ = lean_unbox(v_a_3699_);
v_res_3704_ = l_Std_Http_Body_Stream_recvSelector___lam__3(v_waiter_3698_, v_a_5726__boxed_3703_, v___y_3700_, v_x_3701_);
lean_dec(v___y_3700_);
return v_res_3704_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__4(lean_object* v_waiter_3705_, lean_object* v___y_3706_, lean_object* v_x_3707_){
_start:
{
if (lean_obj_tag(v_x_3707_) == 0)
{
lean_object* v_a_3709_; lean_object* v___x_3711_; uint8_t v_isShared_3712_; uint8_t v_isSharedCheck_3717_; 
lean_dec_ref(v_waiter_3705_);
v_a_3709_ = lean_ctor_get(v_x_3707_, 0);
v_isSharedCheck_3717_ = !lean_is_exclusive(v_x_3707_);
if (v_isSharedCheck_3717_ == 0)
{
v___x_3711_ = v_x_3707_;
v_isShared_3712_ = v_isSharedCheck_3717_;
goto v_resetjp_3710_;
}
else
{
lean_inc(v_a_3709_);
lean_dec(v_x_3707_);
v___x_3711_ = lean_box(0);
v_isShared_3712_ = v_isSharedCheck_3717_;
goto v_resetjp_3710_;
}
v_resetjp_3710_:
{
lean_object* v___x_3714_; 
if (v_isShared_3712_ == 0)
{
v___x_3714_ = v___x_3711_;
goto v_reusejp_3713_;
}
else
{
lean_object* v_reuseFailAlloc_3716_; 
v_reuseFailAlloc_3716_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3716_, 0, v_a_3709_);
v___x_3714_ = v_reuseFailAlloc_3716_;
goto v_reusejp_3713_;
}
v_reusejp_3713_:
{
lean_object* v___x_3715_; 
v___x_3715_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3715_, 0, v___x_3714_);
return v___x_3715_;
}
}
}
else
{
lean_object* v_a_3718_; lean_object* v___x_3720_; uint8_t v_isShared_3721_; uint8_t v_isSharedCheck_3734_; 
v_a_3718_ = lean_ctor_get(v_x_3707_, 0);
v_isSharedCheck_3734_ = !lean_is_exclusive(v_x_3707_);
if (v_isSharedCheck_3734_ == 0)
{
v___x_3720_ = v_x_3707_;
v_isShared_3721_ = v_isSharedCheck_3734_;
goto v_resetjp_3719_;
}
else
{
lean_inc(v_a_3718_);
lean_dec(v_x_3707_);
v___x_3720_ = lean_box(0);
v_isShared_3721_ = v_isSharedCheck_3734_;
goto v_resetjp_3719_;
}
v_resetjp_3719_:
{
uint8_t v___x_3722_; 
v___x_3722_ = lean_unbox(v_a_3718_);
if (v___x_3722_ == 0)
{
lean_object* v___f_3723_; lean_object* v___x_3724_; lean_object* v___x_3725_; lean_object* v___x_3727_; 
lean_inc(v___y_3706_);
lean_inc(v_a_3718_);
v___f_3723_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_recvSelector___lam__3___boxed), 5, 3);
lean_closure_set(v___f_3723_, 0, v_waiter_3705_);
lean_closure_set(v___f_3723_, 1, v_a_3718_);
lean_closure_set(v___f_3723_, 2, v___y_3706_);
v___x_3724_ = lean_unsigned_to_nat(0u);
v___x_3725_ = lean_st_ref_get(v___y_3706_);
if (v_isShared_3721_ == 0)
{
lean_ctor_set(v___x_3720_, 0, v___x_3725_);
v___x_3727_ = v___x_3720_;
goto v_reusejp_3726_;
}
else
{
lean_object* v_reuseFailAlloc_3731_; 
v_reuseFailAlloc_3731_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3731_, 0, v___x_3725_);
v___x_3727_ = v_reuseFailAlloc_3731_;
goto v_reusejp_3726_;
}
v_reusejp_3726_:
{
lean_object* v___x_3728_; uint8_t v___x_3729_; lean_object* v___x_3730_; 
v___x_3728_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3728_, 0, v___x_3727_);
v___x_3729_ = lean_unbox(v_a_3718_);
lean_dec(v_a_3718_);
v___x_3730_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3724_, v___x_3729_, v___x_3728_, v___f_3723_);
return v___x_3730_;
}
}
else
{
lean_object* v___f_3732_; lean_object* v___x_3733_; 
lean_del_object(v___x_3720_);
lean_dec(v_a_3718_);
v___f_3732_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6___closed__0));
v___x_3733_ = l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1(v_waiter_3705_, v___f_3732_, v___y_3706_);
return v___x_3733_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__4___boxed(lean_object* v_waiter_3735_, lean_object* v___y_3736_, lean_object* v_x_3737_, lean_object* v___y_3738_){
_start:
{
lean_object* v_res_3739_; 
v_res_3739_ = l_Std_Http_Body_Stream_recvSelector___lam__4(v_waiter_3735_, v___y_3736_, v_x_3737_);
lean_dec(v___y_3736_);
return v_res_3739_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__2(lean_object* v___y_3740_, lean_object* v___f_3741_, lean_object* v_x_3742_){
_start:
{
if (lean_obj_tag(v_x_3742_) == 0)
{
lean_object* v___x_3744_; 
lean_dec_ref(v___f_3741_);
v___x_3744_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3744_, 0, v_x_3742_);
return v___x_3744_;
}
else
{
lean_object* v___x_3745_; uint8_t v___x_3746_; lean_object* v___x_3747_; lean_object* v___x_3748_; 
lean_dec_ref_known(v_x_3742_, 1);
v___x_3745_ = lean_unsigned_to_nat(0u);
v___x_3746_ = 0;
v___x_3747_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0(v___y_3740_);
v___x_3748_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3745_, v___x_3746_, v___x_3747_, v___f_3741_);
return v___x_3748_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__2___boxed(lean_object* v___y_3749_, lean_object* v___f_3750_, lean_object* v_x_3751_, lean_object* v___y_3752_){
_start:
{
lean_object* v_res_3753_; 
v_res_3753_ = l_Std_Http_Body_Stream_recvSelector___lam__2(v___y_3749_, v___f_3750_, v_x_3751_);
lean_dec(v___y_3749_);
return v_res_3753_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__5(lean_object* v_waiter_3754_, lean_object* v___y_3755_){
_start:
{
lean_object* v___f_3757_; lean_object* v___f_3758_; lean_object* v___x_3759_; uint8_t v___x_3760_; lean_object* v___x_3761_; lean_object* v___x_3762_; 
lean_inc_n(v___y_3755_, 2);
v___f_3757_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_recvSelector___lam__4___boxed), 4, 2);
lean_closure_set(v___f_3757_, 0, v_waiter_3754_);
lean_closure_set(v___f_3757_, 1, v___y_3755_);
v___f_3758_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_recvSelector___lam__2___boxed), 4, 2);
lean_closure_set(v___f_3758_, 0, v___y_3755_);
lean_closure_set(v___f_3758_, 1, v___f_3757_);
v___x_3759_ = lean_unsigned_to_nat(0u);
v___x_3760_ = 0;
v___x_3761_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_3755_);
v___x_3762_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3759_, v___x_3760_, v___x_3761_, v___f_3758_);
return v___x_3762_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__5___boxed(lean_object* v_waiter_3763_, lean_object* v___y_3764_, lean_object* v___y_3765_){
_start:
{
lean_object* v_res_3766_; 
v_res_3766_ = l_Std_Http_Body_Stream_recvSelector___lam__5(v_waiter_3763_, v___y_3764_);
lean_dec(v___y_3764_);
return v_res_3766_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__6(lean_object* v_stream_3767_, lean_object* v_waiter_3768_){
_start:
{
lean_object* v___f_3770_; lean_object* v___x_3771_; 
v___f_3770_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_recvSelector___lam__5___boxed), 3, 1);
lean_closure_set(v___f_3770_, 0, v_waiter_3768_);
v___x_3771_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_3767_, v___f_3770_);
return v___x_3771_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__6___boxed(lean_object* v_stream_3772_, lean_object* v_waiter_3773_, lean_object* v___y_3774_){
_start:
{
lean_object* v_res_3775_; 
v_res_3775_ = l_Std_Http_Body_Stream_recvSelector___lam__6(v_stream_3772_, v_waiter_3773_);
return v_res_3775_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector(lean_object* v_stream_3777_){
_start:
{
lean_object* v___f_3778_; lean_object* v___f_3779_; lean_object* v___f_3780_; lean_object* v___x_3781_; lean_object* v___x_3782_; lean_object* v___x_3783_; 
v___f_3778_ = ((lean_object*)(l_Std_Http_Body_Stream_recvSelector___closed__0));
lean_inc_ref_n(v_stream_3777_, 2);
v___f_3779_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_recvSelector___lam__6___boxed), 3, 1);
lean_closure_set(v___f_3779_, 0, v_stream_3777_);
v___f_3780_ = ((lean_object*)(l_Std_Http_Body_Stream_tryRecvBody___closed__1));
v___x_3781_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___boxed), 5, 4);
lean_closure_set(v___x_3781_, 0, lean_box(0));
lean_closure_set(v___x_3781_, 1, lean_box(0));
lean_closure_set(v___x_3781_, 2, v_stream_3777_);
lean_closure_set(v___x_3781_, 3, v___f_3780_);
v___x_3782_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___boxed), 5, 4);
lean_closure_set(v___x_3782_, 0, lean_box(0));
lean_closure_set(v___x_3782_, 1, lean_box(0));
lean_closure_set(v___x_3782_, 2, v_stream_3777_);
lean_closure_set(v___x_3782_, 3, v___f_3778_);
v___x_3783_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3783_, 0, v___x_3781_);
lean_ctor_set(v___x_3783_, 1, v___f_3779_);
lean_ctor_set(v___x_3783_, 2, v___x_3782_);
return v___x_3783_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___redArg___lam__0(lean_object* v_acc_3784_, lean_object* v_step_3785_, lean_object* v_x_3786_){
_start:
{
if (lean_obj_tag(v_x_3786_) == 0)
{
lean_object* v_a_3788_; lean_object* v___x_3790_; uint8_t v_isShared_3791_; uint8_t v_isSharedCheck_3796_; 
lean_dec_ref(v_step_3785_);
lean_dec(v_acc_3784_);
v_a_3788_ = lean_ctor_get(v_x_3786_, 0);
v_isSharedCheck_3796_ = !lean_is_exclusive(v_x_3786_);
if (v_isSharedCheck_3796_ == 0)
{
v___x_3790_ = v_x_3786_;
v_isShared_3791_ = v_isSharedCheck_3796_;
goto v_resetjp_3789_;
}
else
{
lean_inc(v_a_3788_);
lean_dec(v_x_3786_);
v___x_3790_ = lean_box(0);
v_isShared_3791_ = v_isSharedCheck_3796_;
goto v_resetjp_3789_;
}
v_resetjp_3789_:
{
lean_object* v___x_3793_; 
if (v_isShared_3791_ == 0)
{
v___x_3793_ = v___x_3790_;
goto v_reusejp_3792_;
}
else
{
lean_object* v_reuseFailAlloc_3795_; 
v_reuseFailAlloc_3795_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3795_, 0, v_a_3788_);
v___x_3793_ = v_reuseFailAlloc_3795_;
goto v_reusejp_3792_;
}
v_reusejp_3792_:
{
lean_object* v___x_3794_; 
v___x_3794_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3794_, 0, v___x_3793_);
return v___x_3794_;
}
}
}
else
{
lean_object* v_a_3797_; lean_object* v___x_3799_; uint8_t v_isShared_3800_; uint8_t v_isSharedCheck_3808_; 
v_a_3797_ = lean_ctor_get(v_x_3786_, 0);
v_isSharedCheck_3808_ = !lean_is_exclusive(v_x_3786_);
if (v_isSharedCheck_3808_ == 0)
{
v___x_3799_ = v_x_3786_;
v_isShared_3800_ = v_isSharedCheck_3808_;
goto v_resetjp_3798_;
}
else
{
lean_inc(v_a_3797_);
lean_dec(v_x_3786_);
v___x_3799_ = lean_box(0);
v_isShared_3800_ = v_isSharedCheck_3808_;
goto v_resetjp_3798_;
}
v_resetjp_3798_:
{
if (lean_obj_tag(v_a_3797_) == 0)
{
lean_object* v___x_3801_; lean_object* v___x_3803_; 
lean_dec_ref(v_step_3785_);
v___x_3801_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3801_, 0, v_acc_3784_);
if (v_isShared_3800_ == 0)
{
lean_ctor_set(v___x_3799_, 0, v___x_3801_);
v___x_3803_ = v___x_3799_;
goto v_reusejp_3802_;
}
else
{
lean_object* v_reuseFailAlloc_3805_; 
v_reuseFailAlloc_3805_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3805_, 0, v___x_3801_);
v___x_3803_ = v_reuseFailAlloc_3805_;
goto v_reusejp_3802_;
}
v_reusejp_3802_:
{
lean_object* v___x_3804_; 
v___x_3804_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3804_, 0, v___x_3803_);
return v___x_3804_;
}
}
else
{
lean_object* v_val_3806_; lean_object* v___x_3807_; 
lean_del_object(v___x_3799_);
v_val_3806_ = lean_ctor_get(v_a_3797_, 0);
lean_inc(v_val_3806_);
lean_dec_ref_known(v_a_3797_, 1);
v___x_3807_ = lean_apply_3(v_step_3785_, v_val_3806_, v_acc_3784_, lean_box(0));
return v___x_3807_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___redArg___lam__0___boxed(lean_object* v_acc_3809_, lean_object* v_step_3810_, lean_object* v_x_3811_, lean_object* v___y_3812_){
_start:
{
lean_object* v_res_3813_; 
v_res_3813_ = l_Std_Http_Body_Stream_forIn___redArg___lam__0(v_acc_3809_, v_step_3810_, v_x_3811_);
return v_res_3813_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___redArg___lam__1(lean_object* v_step_3814_, lean_object* v_stream_3815_, lean_object* v_x_3816_, lean_object* v_acc_3817_){
_start:
{
lean_object* v___f_3819_; lean_object* v___x_3820_; uint8_t v___x_3821_; lean_object* v___x_3822_; lean_object* v___x_3823_; 
v___f_3819_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_forIn___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_3819_, 0, v_acc_3817_);
lean_closure_set(v___f_3819_, 1, v_step_3814_);
v___x_3820_ = lean_unsigned_to_nat(0u);
v___x_3821_ = 0;
v___x_3822_ = l_Std_Http_Body_Stream_recv(v_stream_3815_);
v___x_3823_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3820_, v___x_3821_, v___x_3822_, v___f_3819_);
return v___x_3823_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___redArg___lam__1___boxed(lean_object* v_step_3824_, lean_object* v_stream_3825_, lean_object* v_x_3826_, lean_object* v_acc_3827_, lean_object* v___y_3828_){
_start:
{
lean_object* v_res_3829_; 
v_res_3829_ = l_Std_Http_Body_Stream_forIn___redArg___lam__1(v_step_3824_, v_stream_3825_, v_x_3826_, v_acc_3827_);
return v_res_3829_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___redArg___lam__2(lean_object* v___x_3830_, lean_object* v_x_3831_){
_start:
{
lean_object* v___x_3832_; lean_object* v___x_3833_; 
v___x_3832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3832_, 0, v___x_3830_);
lean_ctor_set(v___x_3832_, 1, v___x_3830_);
v___x_3833_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3833_, 0, v___x_3832_);
return v___x_3833_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___redArg(lean_object* v_stream_3836_, lean_object* v_acc_3837_, lean_object* v_step_3838_){
_start:
{
lean_object* v___f_3840_; lean_object* v___x_3841_; lean_object* v___x_3842_; lean_object* v___f_3843_; lean_object* v___x_3844_; 
v___f_3840_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_forIn___redArg___lam__1___boxed), 5, 2);
lean_closure_set(v___f_3840_, 0, v_step_3838_);
lean_closure_set(v___f_3840_, 1, v_stream_3836_);
v___x_3841_ = lean_unsigned_to_nat(0u);
v___x_3842_ = lean_box(0);
v___f_3843_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn___redArg___closed__0));
v___x_3844_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_3843_, v___f_3840_, v___x_3841_, v___x_3842_, v_acc_3837_);
return v___x_3844_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___redArg___boxed(lean_object* v_stream_3845_, lean_object* v_acc_3846_, lean_object* v_step_3847_, lean_object* v_a_3848_){
_start:
{
lean_object* v_res_3849_; 
v_res_3849_ = l_Std_Http_Body_Stream_forIn___redArg(v_stream_3845_, v_acc_3846_, v_step_3847_);
return v_res_3849_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn(lean_object* v_00_u03b2_3850_, lean_object* v_stream_3851_, lean_object* v_acc_3852_, lean_object* v_step_3853_){
_start:
{
lean_object* v___f_3855_; lean_object* v___x_3856_; lean_object* v___x_3857_; lean_object* v___f_3858_; lean_object* v___x_3859_; 
v___f_3855_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_forIn___redArg___lam__1___boxed), 5, 2);
lean_closure_set(v___f_3855_, 0, v_step_3853_);
lean_closure_set(v___f_3855_, 1, v_stream_3851_);
v___x_3856_ = lean_unsigned_to_nat(0u);
v___x_3857_ = lean_box(0);
v___f_3858_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn___redArg___closed__0));
v___x_3859_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_3858_, v___f_3855_, v___x_3856_, v___x_3857_, v_acc_3852_);
return v___x_3859_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___boxed(lean_object* v_00_u03b2_3860_, lean_object* v_stream_3861_, lean_object* v_acc_3862_, lean_object* v_step_3863_, lean_object* v_a_3864_){
_start:
{
lean_object* v_res_3865_; 
v_res_3865_ = l_Std_Http_Body_Stream_forIn(v_00_u03b2_3860_, v_stream_3861_, v_acc_3862_, v_step_3863_);
return v_res_3865_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__0(lean_object* v___y_3866_){
_start:
{
lean_object* v___x_3868_; lean_object* v___x_3869_; 
v___x_3868_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3868_, 0, v___y_3866_);
v___x_3869_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3869_, 0, v___x_3868_);
return v___x_3869_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__0___boxed(lean_object* v___y_3870_, lean_object* v___y_3871_){
_start:
{
lean_object* v_res_3872_; 
v_res_3872_ = l_Std_Http_Body_Stream_forIn_x27___redArg___lam__0(v___y_3870_);
return v_res_3872_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__1(lean_object* v_x_3873_){
_start:
{
lean_object* v___x_3875_; 
v___x_3875_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4___closed__1));
return v___x_3875_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__1___boxed(lean_object* v_x_3876_, lean_object* v___y_3877_){
_start:
{
lean_object* v_res_3878_; 
v_res_3878_ = l_Std_Http_Body_Stream_forIn_x27___redArg___lam__1(v_x_3876_);
return v_res_3878_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__2(lean_object* v_x_3879_){
_start:
{
if (lean_obj_tag(v_x_3879_) == 0)
{
lean_object* v_a_3881_; lean_object* v___x_3883_; uint8_t v_isShared_3884_; uint8_t v_isSharedCheck_3889_; 
v_a_3881_ = lean_ctor_get(v_x_3879_, 0);
v_isSharedCheck_3889_ = !lean_is_exclusive(v_x_3879_);
if (v_isSharedCheck_3889_ == 0)
{
v___x_3883_ = v_x_3879_;
v_isShared_3884_ = v_isSharedCheck_3889_;
goto v_resetjp_3882_;
}
else
{
lean_inc(v_a_3881_);
lean_dec(v_x_3879_);
v___x_3883_ = lean_box(0);
v_isShared_3884_ = v_isSharedCheck_3889_;
goto v_resetjp_3882_;
}
v_resetjp_3882_:
{
lean_object* v___x_3886_; 
if (v_isShared_3884_ == 0)
{
v___x_3886_ = v___x_3883_;
goto v_reusejp_3885_;
}
else
{
lean_object* v_reuseFailAlloc_3888_; 
v_reuseFailAlloc_3888_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3888_, 0, v_a_3881_);
v___x_3886_ = v_reuseFailAlloc_3888_;
goto v_reusejp_3885_;
}
v_reusejp_3885_:
{
lean_object* v___x_3887_; 
v___x_3887_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3887_, 0, v___x_3886_);
return v___x_3887_;
}
}
}
else
{
lean_object* v_a_3890_; lean_object* v___x_3892_; uint8_t v_isShared_3893_; uint8_t v_isSharedCheck_3900_; 
v_a_3890_ = lean_ctor_get(v_x_3879_, 0);
v_isSharedCheck_3900_ = !lean_is_exclusive(v_x_3879_);
if (v_isSharedCheck_3900_ == 0)
{
v___x_3892_ = v_x_3879_;
v_isShared_3893_ = v_isSharedCheck_3900_;
goto v_resetjp_3891_;
}
else
{
lean_inc(v_a_3890_);
lean_dec(v_x_3879_);
v___x_3892_ = lean_box(0);
v_isShared_3893_ = v_isSharedCheck_3900_;
goto v_resetjp_3891_;
}
v_resetjp_3891_:
{
lean_object* v_token_3894_; lean_object* v___x_3895_; lean_object* v___x_3897_; 
v_token_3894_ = lean_ctor_get(v_a_3890_, 1);
lean_inc_ref(v_token_3894_);
lean_dec(v_a_3890_);
v___x_3895_ = l_Std_CancellationToken_selector(v_token_3894_);
if (v_isShared_3893_ == 0)
{
lean_ctor_set(v___x_3892_, 0, v___x_3895_);
v___x_3897_ = v___x_3892_;
goto v_reusejp_3896_;
}
else
{
lean_object* v_reuseFailAlloc_3899_; 
v_reuseFailAlloc_3899_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3899_, 0, v___x_3895_);
v___x_3897_ = v_reuseFailAlloc_3899_;
goto v_reusejp_3896_;
}
v_reusejp_3896_:
{
lean_object* v___x_3898_; 
v___x_3898_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3898_, 0, v___x_3897_);
return v___x_3898_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__2___boxed(lean_object* v_x_3901_, lean_object* v___y_3902_){
_start:
{
lean_object* v_res_3903_; 
v_res_3903_ = l_Std_Http_Body_Stream_forIn_x27___redArg___lam__2(v_x_3901_);
return v_res_3903_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__3(lean_object* v_b_3904_, lean_object* v_step_3905_, lean_object* v_a_3906_, lean_object* v_x_3907_){
_start:
{
if (lean_obj_tag(v_x_3907_) == 0)
{
lean_object* v_a_3909_; lean_object* v___x_3911_; uint8_t v_isShared_3912_; uint8_t v_isSharedCheck_3917_; 
lean_dec_ref(v_step_3905_);
lean_dec(v_b_3904_);
v_a_3909_ = lean_ctor_get(v_x_3907_, 0);
v_isSharedCheck_3917_ = !lean_is_exclusive(v_x_3907_);
if (v_isSharedCheck_3917_ == 0)
{
v___x_3911_ = v_x_3907_;
v_isShared_3912_ = v_isSharedCheck_3917_;
goto v_resetjp_3910_;
}
else
{
lean_inc(v_a_3909_);
lean_dec(v_x_3907_);
v___x_3911_ = lean_box(0);
v_isShared_3912_ = v_isSharedCheck_3917_;
goto v_resetjp_3910_;
}
v_resetjp_3910_:
{
lean_object* v___x_3914_; 
if (v_isShared_3912_ == 0)
{
v___x_3914_ = v___x_3911_;
goto v_reusejp_3913_;
}
else
{
lean_object* v_reuseFailAlloc_3916_; 
v_reuseFailAlloc_3916_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3916_, 0, v_a_3909_);
v___x_3914_ = v_reuseFailAlloc_3916_;
goto v_reusejp_3913_;
}
v_reusejp_3913_:
{
lean_object* v___x_3915_; 
v___x_3915_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3915_, 0, v___x_3914_);
return v___x_3915_;
}
}
}
else
{
lean_object* v_a_3918_; lean_object* v___x_3920_; uint8_t v_isShared_3921_; uint8_t v_isSharedCheck_3929_; 
v_a_3918_ = lean_ctor_get(v_x_3907_, 0);
v_isSharedCheck_3929_ = !lean_is_exclusive(v_x_3907_);
if (v_isSharedCheck_3929_ == 0)
{
v___x_3920_ = v_x_3907_;
v_isShared_3921_ = v_isSharedCheck_3929_;
goto v_resetjp_3919_;
}
else
{
lean_inc(v_a_3918_);
lean_dec(v_x_3907_);
v___x_3920_ = lean_box(0);
v_isShared_3921_ = v_isSharedCheck_3929_;
goto v_resetjp_3919_;
}
v_resetjp_3919_:
{
if (lean_obj_tag(v_a_3918_) == 0)
{
lean_object* v___x_3922_; lean_object* v___x_3924_; 
lean_dec_ref(v_step_3905_);
v___x_3922_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3922_, 0, v_b_3904_);
if (v_isShared_3921_ == 0)
{
lean_ctor_set(v___x_3920_, 0, v___x_3922_);
v___x_3924_ = v___x_3920_;
goto v_reusejp_3923_;
}
else
{
lean_object* v_reuseFailAlloc_3926_; 
v_reuseFailAlloc_3926_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3926_, 0, v___x_3922_);
v___x_3924_ = v_reuseFailAlloc_3926_;
goto v_reusejp_3923_;
}
v_reusejp_3923_:
{
lean_object* v___x_3925_; 
v___x_3925_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3925_, 0, v___x_3924_);
return v___x_3925_;
}
}
else
{
lean_object* v_val_3927_; lean_object* v___x_3928_; 
lean_del_object(v___x_3920_);
v_val_3927_ = lean_ctor_get(v_a_3918_, 0);
lean_inc(v_val_3927_);
lean_dec_ref_known(v_a_3918_, 1);
lean_inc_ref(v_a_3906_);
v___x_3928_ = lean_apply_4(v_step_3905_, v_val_3927_, v_b_3904_, v_a_3906_, lean_box(0));
return v___x_3928_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__3___boxed(lean_object* v_b_3930_, lean_object* v_step_3931_, lean_object* v_a_3932_, lean_object* v_x_3933_, lean_object* v___y_3934_){
_start:
{
lean_object* v_res_3935_; 
v_res_3935_ = l_Std_Http_Body_Stream_forIn_x27___redArg___lam__3(v_b_3930_, v_step_3931_, v_a_3932_, v_x_3933_);
lean_dec_ref(v_a_3932_);
return v_res_3935_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__4(lean_object* v_stream_3936_, lean_object* v___f_3937_, lean_object* v___f_3938_, lean_object* v___f_3939_, lean_object* v_x_3940_){
_start:
{
if (lean_obj_tag(v_x_3940_) == 0)
{
lean_object* v_a_3942_; lean_object* v___x_3944_; uint8_t v_isShared_3945_; uint8_t v_isSharedCheck_3950_; 
lean_dec_ref(v___f_3939_);
lean_dec_ref(v___f_3938_);
lean_dec_ref(v___f_3937_);
lean_dec_ref(v_stream_3936_);
v_a_3942_ = lean_ctor_get(v_x_3940_, 0);
v_isSharedCheck_3950_ = !lean_is_exclusive(v_x_3940_);
if (v_isSharedCheck_3950_ == 0)
{
v___x_3944_ = v_x_3940_;
v_isShared_3945_ = v_isSharedCheck_3950_;
goto v_resetjp_3943_;
}
else
{
lean_inc(v_a_3942_);
lean_dec(v_x_3940_);
v___x_3944_ = lean_box(0);
v_isShared_3945_ = v_isSharedCheck_3950_;
goto v_resetjp_3943_;
}
v_resetjp_3943_:
{
lean_object* v___x_3947_; 
if (v_isShared_3945_ == 0)
{
v___x_3947_ = v___x_3944_;
goto v_reusejp_3946_;
}
else
{
lean_object* v_reuseFailAlloc_3949_; 
v_reuseFailAlloc_3949_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3949_, 0, v_a_3942_);
v___x_3947_ = v_reuseFailAlloc_3949_;
goto v_reusejp_3946_;
}
v_reusejp_3946_:
{
lean_object* v___x_3948_; 
v___x_3948_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3948_, 0, v___x_3947_);
return v___x_3948_;
}
}
}
else
{
lean_object* v_a_3951_; lean_object* v___x_3952_; lean_object* v___x_3953_; lean_object* v___x_3954_; lean_object* v___x_3955_; lean_object* v___x_3956_; lean_object* v___x_3957_; lean_object* v___x_3958_; lean_object* v___x_3959_; uint8_t v___x_3960_; lean_object* v___x_3961_; lean_object* v___x_3962_; 
v_a_3951_ = lean_ctor_get(v_x_3940_, 0);
lean_inc(v_a_3951_);
lean_dec_ref_known(v_x_3940_, 1);
v___x_3952_ = l_Std_Http_Body_Stream_recvSelector(v_stream_3936_);
v___x_3953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3953_, 0, v___x_3952_);
lean_ctor_set(v___x_3953_, 1, v___f_3937_);
v___x_3954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3954_, 0, v_a_3951_);
lean_ctor_set(v___x_3954_, 1, v___f_3938_);
v___x_3955_ = lean_unsigned_to_nat(2u);
v___x_3956_ = lean_mk_empty_array_with_capacity(v___x_3955_);
v___x_3957_ = lean_array_push(v___x_3956_, v___x_3953_);
v___x_3958_ = lean_array_push(v___x_3957_, v___x_3954_);
v___x_3959_ = lean_unsigned_to_nat(0u);
v___x_3960_ = 0;
v___x_3961_ = l_Std_Async_Selectable_one___redArg(v___x_3958_);
v___x_3962_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3959_, v___x_3960_, v___x_3961_, v___f_3939_);
return v___x_3962_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__4___boxed(lean_object* v_stream_3963_, lean_object* v___f_3964_, lean_object* v___f_3965_, lean_object* v___f_3966_, lean_object* v_x_3967_, lean_object* v___y_3968_){
_start:
{
lean_object* v_res_3969_; 
v_res_3969_ = l_Std_Http_Body_Stream_forIn_x27___redArg___lam__4(v_stream_3963_, v___f_3964_, v___f_3965_, v___f_3966_, v_x_3967_);
return v_res_3969_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__5(lean_object* v_step_3970_, lean_object* v_a_3971_, lean_object* v_stream_3972_, lean_object* v___f_3973_, lean_object* v___f_3974_, lean_object* v___f_3975_, lean_object* v_u_3976_, lean_object* v_b_3977_){
_start:
{
lean_object* v___f_3979_; lean_object* v___f_3980_; lean_object* v___x_3981_; uint8_t v___x_3982_; lean_object* v___x_3983_; lean_object* v___x_3984_; lean_object* v___x_3985_; lean_object* v___x_3986_; 
lean_inc_ref_n(v_a_3971_, 2);
v___f_3979_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_forIn_x27___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_3979_, 0, v_b_3977_);
lean_closure_set(v___f_3979_, 1, v_step_3970_);
lean_closure_set(v___f_3979_, 2, v_a_3971_);
v___f_3980_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_forIn_x27___redArg___lam__4___boxed), 6, 4);
lean_closure_set(v___f_3980_, 0, v_stream_3972_);
lean_closure_set(v___f_3980_, 1, v___f_3973_);
lean_closure_set(v___f_3980_, 2, v___f_3974_);
lean_closure_set(v___f_3980_, 3, v___f_3979_);
v___x_3981_ = lean_unsigned_to_nat(0u);
v___x_3982_ = 0;
v___x_3983_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3983_, 0, v_a_3971_);
v___x_3984_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3984_, 0, v___x_3983_);
v___x_3985_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3981_, v___x_3982_, v___x_3984_, v___f_3975_);
v___x_3986_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3981_, v___x_3982_, v___x_3985_, v___f_3980_);
return v___x_3986_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__5___boxed(lean_object* v_step_3987_, lean_object* v_a_3988_, lean_object* v_stream_3989_, lean_object* v___f_3990_, lean_object* v___f_3991_, lean_object* v___f_3992_, lean_object* v_u_3993_, lean_object* v_b_3994_, lean_object* v___y_3995_){
_start:
{
lean_object* v_res_3996_; 
v_res_3996_ = l_Std_Http_Body_Stream_forIn_x27___redArg___lam__5(v_step_3987_, v_a_3988_, v_stream_3989_, v___f_3990_, v___f_3991_, v___f_3992_, v_u_3993_, v_b_3994_);
lean_dec_ref(v_a_3988_);
return v_res_3996_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg(lean_object* v_stream_4000_, lean_object* v_acc_4001_, lean_object* v_step_4002_, lean_object* v_a_4003_){
_start:
{
lean_object* v___f_4005_; lean_object* v___f_4006_; lean_object* v___f_4007_; lean_object* v___f_4008_; lean_object* v___x_4009_; lean_object* v___x_4010_; lean_object* v___f_4011_; lean_object* v___x_4012_; 
v___f_4005_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn_x27___redArg___closed__0));
v___f_4006_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn_x27___redArg___closed__1));
v___f_4007_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn_x27___redArg___closed__2));
lean_inc_ref(v_a_4003_);
v___f_4008_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_forIn_x27___redArg___lam__5___boxed), 9, 6);
lean_closure_set(v___f_4008_, 0, v_step_4002_);
lean_closure_set(v___f_4008_, 1, v_a_4003_);
lean_closure_set(v___f_4008_, 2, v_stream_4000_);
lean_closure_set(v___f_4008_, 3, v___f_4005_);
lean_closure_set(v___f_4008_, 4, v___f_4006_);
lean_closure_set(v___f_4008_, 5, v___f_4007_);
v___x_4009_ = lean_unsigned_to_nat(0u);
v___x_4010_ = lean_box(0);
v___f_4011_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn___redArg___closed__0));
v___x_4012_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_4011_, v___f_4008_, v___x_4009_, v___x_4010_, v_acc_4001_);
return v___x_4012_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___boxed(lean_object* v_stream_4013_, lean_object* v_acc_4014_, lean_object* v_step_4015_, lean_object* v_a_4016_, lean_object* v_a_4017_){
_start:
{
lean_object* v_res_4018_; 
v_res_4018_ = l_Std_Http_Body_Stream_forIn_x27___redArg(v_stream_4013_, v_acc_4014_, v_step_4015_, v_a_4016_);
lean_dec_ref(v_a_4016_);
return v_res_4018_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27(lean_object* v_00_u03b2_4019_, lean_object* v_stream_4020_, lean_object* v_acc_4021_, lean_object* v_step_4022_, lean_object* v_a_4023_){
_start:
{
lean_object* v___f_4025_; lean_object* v___f_4026_; lean_object* v___f_4027_; lean_object* v___f_4028_; lean_object* v___x_4029_; lean_object* v___x_4030_; lean_object* v___f_4031_; lean_object* v___x_4032_; 
v___f_4025_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn_x27___redArg___closed__0));
v___f_4026_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn_x27___redArg___closed__1));
v___f_4027_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn_x27___redArg___closed__2));
lean_inc_ref(v_a_4023_);
v___f_4028_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_forIn_x27___redArg___lam__5___boxed), 9, 6);
lean_closure_set(v___f_4028_, 0, v_step_4022_);
lean_closure_set(v___f_4028_, 1, v_a_4023_);
lean_closure_set(v___f_4028_, 2, v_stream_4020_);
lean_closure_set(v___f_4028_, 3, v___f_4025_);
lean_closure_set(v___f_4028_, 4, v___f_4026_);
lean_closure_set(v___f_4028_, 5, v___f_4027_);
v___x_4029_ = lean_unsigned_to_nat(0u);
v___x_4030_ = lean_box(0);
v___f_4031_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn___redArg___closed__0));
v___x_4032_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_4031_, v___f_4028_, v___x_4029_, v___x_4030_, v_acc_4021_);
return v___x_4032_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___boxed(lean_object* v_00_u03b2_4033_, lean_object* v_stream_4034_, lean_object* v_acc_4035_, lean_object* v_step_4036_, lean_object* v_a_4037_, lean_object* v_a_4038_){
_start:
{
lean_object* v_res_4039_; 
v_res_4039_ = l_Std_Http_Body_Stream_forIn_x27(v_00_u03b2_4033_, v_stream_4034_, v_acc_4035_, v_step_4036_, v_a_4037_);
lean_dec_ref(v_a_4037_);
return v_res_4039_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1(lean_object* v_x_4049_){
_start:
{
if (lean_obj_tag(v_x_4049_) == 0)
{
lean_object* v_a_4051_; lean_object* v___x_4053_; uint8_t v_isShared_4054_; uint8_t v_isSharedCheck_4059_; 
v_a_4051_ = lean_ctor_get(v_x_4049_, 0);
v_isSharedCheck_4059_ = !lean_is_exclusive(v_x_4049_);
if (v_isSharedCheck_4059_ == 0)
{
v___x_4053_ = v_x_4049_;
v_isShared_4054_ = v_isSharedCheck_4059_;
goto v_resetjp_4052_;
}
else
{
lean_inc(v_a_4051_);
lean_dec(v_x_4049_);
v___x_4053_ = lean_box(0);
v_isShared_4054_ = v_isSharedCheck_4059_;
goto v_resetjp_4052_;
}
v_resetjp_4052_:
{
lean_object* v___x_4056_; 
if (v_isShared_4054_ == 0)
{
v___x_4056_ = v___x_4053_;
goto v_reusejp_4055_;
}
else
{
lean_object* v_reuseFailAlloc_4058_; 
v_reuseFailAlloc_4058_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4058_, 0, v_a_4051_);
v___x_4056_ = v_reuseFailAlloc_4058_;
goto v_reusejp_4055_;
}
v_reusejp_4055_:
{
lean_object* v___x_4057_; 
v___x_4057_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4057_, 0, v___x_4056_);
return v___x_4057_;
}
}
}
else
{
lean_object* v_a_4060_; lean_object* v___x_4062_; uint8_t v_isShared_4063_; uint8_t v_isSharedCheck_4076_; 
v_a_4060_ = lean_ctor_get(v_x_4049_, 0);
v_isSharedCheck_4076_ = !lean_is_exclusive(v_x_4049_);
if (v_isSharedCheck_4076_ == 0)
{
v___x_4062_ = v_x_4049_;
v_isShared_4063_ = v_isSharedCheck_4076_;
goto v_resetjp_4061_;
}
else
{
lean_inc(v_a_4060_);
lean_dec(v_x_4049_);
v___x_4062_ = lean_box(0);
v_isShared_4063_ = v_isSharedCheck_4076_;
goto v_resetjp_4061_;
}
v_resetjp_4061_:
{
if (lean_obj_tag(v_a_4060_) == 0)
{
lean_object* v___x_4064_; 
lean_del_object(v___x_4062_);
v___x_4064_ = ((lean_object*)(l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1___closed__3));
return v___x_4064_;
}
else
{
lean_object* v_val_4065_; lean_object* v___x_4067_; uint8_t v_isShared_4068_; uint8_t v_isSharedCheck_4075_; 
v_val_4065_ = lean_ctor_get(v_a_4060_, 0);
v_isSharedCheck_4075_ = !lean_is_exclusive(v_a_4060_);
if (v_isSharedCheck_4075_ == 0)
{
v___x_4067_ = v_a_4060_;
v_isShared_4068_ = v_isSharedCheck_4075_;
goto v_resetjp_4066_;
}
else
{
lean_inc(v_val_4065_);
lean_dec(v_a_4060_);
v___x_4067_ = lean_box(0);
v_isShared_4068_ = v_isSharedCheck_4075_;
goto v_resetjp_4066_;
}
v_resetjp_4066_:
{
lean_object* v___x_4070_; 
if (v_isShared_4063_ == 0)
{
lean_ctor_set(v___x_4062_, 0, v_val_4065_);
v___x_4070_ = v___x_4062_;
goto v_reusejp_4069_;
}
else
{
lean_object* v_reuseFailAlloc_4074_; 
v_reuseFailAlloc_4074_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4074_, 0, v_val_4065_);
v___x_4070_ = v_reuseFailAlloc_4074_;
goto v_reusejp_4069_;
}
v_reusejp_4069_:
{
lean_object* v___x_4072_; 
if (v_isShared_4068_ == 0)
{
lean_ctor_set_tag(v___x_4067_, 0);
lean_ctor_set(v___x_4067_, 0, v___x_4070_);
v___x_4072_ = v___x_4067_;
goto v_reusejp_4071_;
}
else
{
lean_object* v_reuseFailAlloc_4073_; 
v_reuseFailAlloc_4073_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4073_, 0, v___x_4070_);
v___x_4072_ = v_reuseFailAlloc_4073_;
goto v_reusejp_4071_;
}
v_reusejp_4071_:
{
return v___x_4072_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1___boxed(lean_object* v_x_4077_, lean_object* v___y_4078_){
_start:
{
lean_object* v_res_4079_; 
v_res_4079_ = l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1(v_x_4077_);
return v_res_4079_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__2(lean_object* v_stream_4080_, lean_object* v___f_4081_, lean_object* v_x_4082_){
_start:
{
lean_object* v___x_4084_; uint8_t v___x_4085_; lean_object* v___x_4086_; lean_object* v___x_4087_; 
v___x_4084_ = lean_unsigned_to_nat(0u);
v___x_4085_ = 0;
v___x_4086_ = l_Std_Http_Body_Stream_tryRecvBody(v_stream_4080_);
v___x_4087_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4084_, v___x_4085_, v___x_4086_, v___f_4081_);
return v___x_4087_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__2___boxed(lean_object* v_stream_4088_, lean_object* v___f_4089_, lean_object* v_x_4090_, lean_object* v___y_4091_){
_start:
{
lean_object* v_res_4092_; 
v_res_4092_ = l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__2(v_stream_4088_, v___f_4089_, v_x_4090_);
return v_res_4092_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__0(lean_object* v_stream_4093_, lean_object* v___f_4094_, lean_object* v___f_4095_, lean_object* v_x_4096_){
_start:
{
if (lean_obj_tag(v_x_4096_) == 0)
{
lean_object* v_a_4098_; lean_object* v___x_4100_; uint8_t v_isShared_4101_; uint8_t v_isSharedCheck_4106_; 
lean_dec_ref(v___f_4095_);
lean_dec_ref(v___f_4094_);
lean_dec_ref(v_stream_4093_);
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
lean_object* v_a_4107_; lean_object* v___x_4108_; lean_object* v___x_4109_; lean_object* v___x_4110_; lean_object* v___x_4111_; lean_object* v___x_4112_; lean_object* v___x_4113_; lean_object* v___x_4114_; lean_object* v___x_4115_; 
v_a_4107_ = lean_ctor_get(v_x_4096_, 0);
lean_inc(v_a_4107_);
lean_dec_ref_known(v_x_4096_, 1);
v___x_4108_ = l_Std_Http_Body_Stream_recvSelector(v_stream_4093_);
v___x_4109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4109_, 0, v___x_4108_);
lean_ctor_set(v___x_4109_, 1, v___f_4094_);
v___x_4110_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4110_, 0, v_a_4107_);
lean_ctor_set(v___x_4110_, 1, v___f_4095_);
v___x_4111_ = lean_unsigned_to_nat(2u);
v___x_4112_ = lean_mk_empty_array_with_capacity(v___x_4111_);
v___x_4113_ = lean_array_push(v___x_4112_, v___x_4109_);
v___x_4114_ = lean_array_push(v___x_4113_, v___x_4110_);
v___x_4115_ = l_Std_Async_Selectable_one___redArg(v___x_4114_);
return v___x_4115_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__0___boxed(lean_object* v_stream_4116_, lean_object* v___f_4117_, lean_object* v___f_4118_, lean_object* v_x_4119_, lean_object* v___y_4120_){
_start:
{
lean_object* v_res_4121_; 
v_res_4121_ = l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__0(v_stream_4116_, v___f_4117_, v___f_4118_, v_x_4119_);
return v_res_4121_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__3(lean_object* v___f_4122_, lean_object* v___f_4123_, lean_object* v___f_4124_, lean_object* v_stream_4125_, lean_object* v___y_4126_){
_start:
{
lean_object* v___f_4128_; lean_object* v___f_4129_; lean_object* v___x_4130_; uint8_t v___x_4131_; lean_object* v___x_4132_; lean_object* v___x_4133_; lean_object* v___x_4134_; lean_object* v___x_4135_; 
lean_inc_ref(v_stream_4125_);
v___f_4128_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__2___boxed), 4, 2);
lean_closure_set(v___f_4128_, 0, v_stream_4125_);
lean_closure_set(v___f_4128_, 1, v___f_4122_);
v___f_4129_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__0___boxed), 5, 3);
lean_closure_set(v___f_4129_, 0, v_stream_4125_);
lean_closure_set(v___f_4129_, 1, v___f_4123_);
lean_closure_set(v___f_4129_, 2, v___f_4128_);
v___x_4130_ = lean_unsigned_to_nat(0u);
v___x_4131_ = 0;
lean_inc_ref(v___y_4126_);
v___x_4132_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4132_, 0, v___y_4126_);
v___x_4133_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4133_, 0, v___x_4132_);
v___x_4134_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4130_, v___x_4131_, v___x_4133_, v___f_4124_);
v___x_4135_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4130_, v___x_4131_, v___x_4134_, v___f_4129_);
return v___x_4135_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__3___boxed(lean_object* v___f_4136_, lean_object* v___f_4137_, lean_object* v___f_4138_, lean_object* v_stream_4139_, lean_object* v___y_4140_, lean_object* v___y_4141_){
_start:
{
lean_object* v_res_4142_; 
v_res_4142_ = l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__3(v___f_4136_, v___f_4137_, v___f_4138_, v_stream_4139_, v___y_4140_);
lean_dec_ref(v___y_4140_);
return v_res_4142_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__1(lean_object* v___f_4149_, lean_object* v_____r_4150_){
_start:
{
lean_object* v___x_4151_; 
v___x_4151_ = lean_apply_1(v___f_4149_, v_____r_4150_);
return v___x_4151_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__2(lean_object* v_inst_4154_, uint64_t v_val_4155_, lean_object* v_toBind_4156_, lean_object* v___f_4157_, lean_object* v_____r_4158_){
_start:
{
lean_object* v_throw_4159_; lean_object* v___x_4160_; lean_object* v___x_4161_; lean_object* v___x_4162_; lean_object* v___x_4163_; lean_object* v___x_4164_; lean_object* v___x_4165_; lean_object* v___x_4166_; lean_object* v___x_4167_; lean_object* v___x_4168_; 
v_throw_4159_ = lean_ctor_get(v_inst_4154_, 0);
lean_inc(v_throw_4159_);
lean_dec_ref(v_inst_4154_);
v___x_4160_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__2___closed__0));
v___x_4161_ = lean_uint64_to_nat(v_val_4155_);
v___x_4162_ = l_Nat_reprFast(v___x_4161_);
lean_dec(v___x_4161_);
v___x_4163_ = lean_string_append(v___x_4160_, v___x_4162_);
lean_dec_ref(v___x_4162_);
v___x_4164_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__2___closed__1));
v___x_4165_ = lean_string_append(v___x_4163_, v___x_4164_);
v___x_4166_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_4166_, 0, v___x_4165_);
v___x_4167_ = lean_apply_2(v_throw_4159_, lean_box(0), v___x_4166_);
v___x_4168_ = lean_apply_4(v_toBind_4156_, lean_box(0), lean_box(0), v___x_4167_, v___f_4157_);
return v___x_4168_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__2___boxed(lean_object* v_inst_4169_, lean_object* v_val_4170_, lean_object* v_toBind_4171_, lean_object* v___f_4172_, lean_object* v_____r_4173_){
_start:
{
uint64_t v_val_254__boxed_4174_; lean_object* v_res_4175_; 
v_val_254__boxed_4174_ = lean_unbox_uint64(v_val_4170_);
lean_dec_ref(v_val_4170_);
v_res_4175_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__2(v_inst_4169_, v_val_254__boxed_4174_, v_toBind_4171_, v___f_4172_, v_____r_4173_);
return v_res_4175_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__3(lean_object* v_pieces_4176_, lean_object* v_size_4177_, lean_object* v_toPure_4178_, lean_object* v_inst_4179_, lean_object* v_inst_4180_, lean_object* v_inst_4181_, lean_object* v_inst_4182_, lean_object* v_stream_4183_, lean_object* v_maximumSize_4184_, lean_object* v_toBind_4185_, lean_object* v_____do__lift_4186_){
_start:
{
if (lean_obj_tag(v_____do__lift_4186_) == 0)
{
lean_object* v___x_4187_; lean_object* v___x_4188_; 
lean_dec(v_toBind_4185_);
lean_dec(v_maximumSize_4184_);
lean_dec_ref(v_stream_4183_);
lean_dec(v_inst_4182_);
lean_dec(v_inst_4181_);
lean_dec_ref(v_inst_4180_);
lean_dec_ref(v_inst_4179_);
v___x_4187_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_joinPieces(v_pieces_4176_, v_size_4177_);
v___x_4188_ = lean_apply_2(v_toPure_4178_, lean_box(0), v___x_4187_);
return v___x_4188_;
}
else
{
lean_object* v_val_4189_; lean_object* v_data_4190_; lean_object* v___x_4191_; lean_object* v_size_4192_; lean_object* v___f_4193_; 
lean_dec(v_toPure_4178_);
v_val_4189_ = lean_ctor_get(v_____do__lift_4186_, 0);
lean_inc(v_val_4189_);
lean_dec_ref_known(v_____do__lift_4186_, 1);
v_data_4190_ = lean_ctor_get(v_val_4189_, 0);
lean_inc_ref_n(v_data_4190_, 2);
lean_dec(v_val_4189_);
v___x_4191_ = lean_byte_array_size(v_data_4190_);
v_size_4192_ = lean_nat_add(v_size_4177_, v___x_4191_);
lean_inc(v_size_4192_);
lean_inc(v_maximumSize_4184_);
lean_inc_ref(v_stream_4183_);
lean_inc(v_inst_4182_);
lean_inc(v_inst_4181_);
lean_inc_ref(v_inst_4180_);
lean_inc_ref(v_inst_4179_);
lean_inc(v_pieces_4176_);
v___f_4193_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__0), 10, 9);
lean_closure_set(v___f_4193_, 0, v_data_4190_);
lean_closure_set(v___f_4193_, 1, v_pieces_4176_);
lean_closure_set(v___f_4193_, 2, v_inst_4179_);
lean_closure_set(v___f_4193_, 3, v_inst_4180_);
lean_closure_set(v___f_4193_, 4, v_inst_4181_);
lean_closure_set(v___f_4193_, 5, v_inst_4182_);
lean_closure_set(v___f_4193_, 6, v_stream_4183_);
lean_closure_set(v___f_4193_, 7, v_maximumSize_4184_);
lean_closure_set(v___f_4193_, 8, v_size_4192_);
if (lean_obj_tag(v_maximumSize_4184_) == 0)
{
lean_object* v___x_4194_; lean_object* v___x_4195_; 
lean_dec_ref(v___f_4193_);
lean_dec(v_toBind_4185_);
v___x_4194_ = lean_box(0);
v___x_4195_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__0(v_data_4190_, v_pieces_4176_, v_inst_4179_, v_inst_4180_, v_inst_4181_, v_inst_4182_, v_stream_4183_, v_maximumSize_4184_, v_size_4192_, v___x_4194_);
return v___x_4195_;
}
else
{
lean_object* v_val_4196_; uint64_t v___x_4197_; uint64_t v___x_4198_; uint8_t v___x_4199_; 
v_val_4196_ = lean_ctor_get(v_maximumSize_4184_, 0);
v___x_4197_ = lean_uint64_of_nat(v_size_4192_);
v___x_4198_ = lean_unbox_uint64(v_val_4196_);
v___x_4199_ = lean_uint64_dec_lt(v___x_4198_, v___x_4197_);
if (v___x_4199_ == 0)
{
lean_object* v___x_4200_; lean_object* v___x_4201_; 
lean_dec_ref(v___f_4193_);
lean_dec(v_toBind_4185_);
v___x_4200_ = lean_box(0);
v___x_4201_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__0(v_data_4190_, v_pieces_4176_, v_inst_4179_, v_inst_4180_, v_inst_4181_, v_inst_4182_, v_stream_4183_, v_maximumSize_4184_, v_size_4192_, v___x_4200_);
return v___x_4201_;
}
else
{
lean_object* v___f_4202_; lean_object* v___f_4203_; lean_object* v___x_4204_; lean_object* v___x_4205_; lean_object* v___x_4206_; 
lean_inc(v_val_4196_);
lean_dec_ref_known(v_maximumSize_4184_, 1);
lean_dec(v_size_4192_);
lean_dec_ref(v_data_4190_);
lean_dec(v_inst_4182_);
lean_dec_ref(v_inst_4179_);
lean_dec(v_pieces_4176_);
v___f_4202_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__1), 2, 1);
lean_closure_set(v___f_4202_, 0, v___f_4193_);
lean_inc(v_toBind_4185_);
v___f_4203_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__2___boxed), 5, 4);
lean_closure_set(v___f_4203_, 0, v_inst_4180_);
lean_closure_set(v___f_4203_, 1, v_val_4196_);
lean_closure_set(v___f_4203_, 2, v_toBind_4185_);
lean_closure_set(v___f_4203_, 3, v___f_4202_);
v___x_4204_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_close___boxed), 2, 1);
lean_closure_set(v___x_4204_, 0, v_stream_4183_);
v___x_4205_ = lean_apply_2(v_inst_4181_, lean_box(0), v___x_4204_);
v___x_4206_ = lean_apply_4(v_toBind_4185_, lean_box(0), lean_box(0), v___x_4205_, v___f_4203_);
return v___x_4206_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__3___boxed(lean_object* v_pieces_4207_, lean_object* v_size_4208_, lean_object* v_toPure_4209_, lean_object* v_inst_4210_, lean_object* v_inst_4211_, lean_object* v_inst_4212_, lean_object* v_inst_4213_, lean_object* v_stream_4214_, lean_object* v_maximumSize_4215_, lean_object* v_toBind_4216_, lean_object* v_____do__lift_4217_){
_start:
{
lean_object* v_res_4218_; 
v_res_4218_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__3(v_pieces_4207_, v_size_4208_, v_toPure_4209_, v_inst_4210_, v_inst_4211_, v_inst_4212_, v_inst_4213_, v_stream_4214_, v_maximumSize_4215_, v_toBind_4216_, v_____do__lift_4217_);
lean_dec(v_size_4208_);
return v_res_4218_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg(lean_object* v_inst_4219_, lean_object* v_inst_4220_, lean_object* v_inst_4221_, lean_object* v_inst_4222_, lean_object* v_stream_4223_, lean_object* v_maximumSize_4224_, lean_object* v_pieces_4225_, lean_object* v_size_4226_){
_start:
{
lean_object* v_toApplicative_4227_; lean_object* v_toBind_4228_; lean_object* v_toPure_4229_; lean_object* v___x_4230_; lean_object* v___f_4231_; lean_object* v___x_4232_; 
v_toApplicative_4227_ = lean_ctor_get(v_inst_4219_, 0);
v_toBind_4228_ = lean_ctor_get(v_inst_4219_, 1);
lean_inc_n(v_toBind_4228_, 2);
v_toPure_4229_ = lean_ctor_get(v_toApplicative_4227_, 1);
lean_inc(v_toPure_4229_);
lean_inc(v_inst_4222_);
lean_inc_ref(v_stream_4223_);
v___x_4230_ = lean_apply_1(v_inst_4222_, v_stream_4223_);
v___f_4231_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__3___boxed), 11, 10);
lean_closure_set(v___f_4231_, 0, v_pieces_4225_);
lean_closure_set(v___f_4231_, 1, v_size_4226_);
lean_closure_set(v___f_4231_, 2, v_toPure_4229_);
lean_closure_set(v___f_4231_, 3, v_inst_4219_);
lean_closure_set(v___f_4231_, 4, v_inst_4220_);
lean_closure_set(v___f_4231_, 5, v_inst_4221_);
lean_closure_set(v___f_4231_, 6, v_inst_4222_);
lean_closure_set(v___f_4231_, 7, v_stream_4223_);
lean_closure_set(v___f_4231_, 8, v_maximumSize_4224_);
lean_closure_set(v___f_4231_, 9, v_toBind_4228_);
v___x_4232_ = lean_apply_4(v_toBind_4228_, lean_box(0), lean_box(0), v___x_4230_, v___f_4231_);
return v___x_4232_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__0(lean_object* v_data_4233_, lean_object* v_pieces_4234_, lean_object* v_inst_4235_, lean_object* v_inst_4236_, lean_object* v_inst_4237_, lean_object* v_inst_4238_, lean_object* v_stream_4239_, lean_object* v_maximumSize_4240_, lean_object* v_size_4241_, lean_object* v_____r_4242_){
_start:
{
lean_object* v___x_4243_; lean_object* v___x_4244_; 
v___x_4243_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4243_, 0, v_data_4233_);
lean_ctor_set(v___x_4243_, 1, v_pieces_4234_);
v___x_4244_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg(v_inst_4235_, v_inst_4236_, v_inst_4237_, v_inst_4238_, v_stream_4239_, v_maximumSize_4240_, v___x_4243_, v_size_4241_);
return v___x_4244_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop(lean_object* v_m_4245_, lean_object* v_inst_4246_, lean_object* v_inst_4247_, lean_object* v_inst_4248_, lean_object* v_inst_4249_, lean_object* v_stream_4250_, lean_object* v_maximumSize_4251_, lean_object* v_pieces_4252_, lean_object* v_size_4253_){
_start:
{
lean_object* v___x_4254_; 
v___x_4254_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg(v_inst_4246_, v_inst_4247_, v_inst_4248_, v_inst_4249_, v_stream_4250_, v_maximumSize_4251_, v_pieces_4252_, v_size_4253_);
return v___x_4254_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_readAll___redArg___lam__0(lean_object* v_inst_4255_, lean_object* v_inst_4256_, lean_object* v_toPure_4257_, lean_object* v_result_4258_){
_start:
{
lean_object* v___x_4259_; 
v___x_4259_ = lean_apply_1(v_inst_4255_, v_result_4258_);
if (lean_obj_tag(v___x_4259_) == 0)
{
lean_object* v_a_4260_; lean_object* v___x_4262_; uint8_t v_isShared_4263_; uint8_t v_isSharedCheck_4269_; 
lean_dec(v_toPure_4257_);
v_a_4260_ = lean_ctor_get(v___x_4259_, 0);
v_isSharedCheck_4269_ = !lean_is_exclusive(v___x_4259_);
if (v_isSharedCheck_4269_ == 0)
{
v___x_4262_ = v___x_4259_;
v_isShared_4263_ = v_isSharedCheck_4269_;
goto v_resetjp_4261_;
}
else
{
lean_inc(v_a_4260_);
lean_dec(v___x_4259_);
v___x_4262_ = lean_box(0);
v_isShared_4263_ = v_isSharedCheck_4269_;
goto v_resetjp_4261_;
}
v_resetjp_4261_:
{
lean_object* v_throw_4264_; lean_object* v___x_4266_; 
v_throw_4264_ = lean_ctor_get(v_inst_4256_, 0);
lean_inc(v_throw_4264_);
lean_dec_ref(v_inst_4256_);
if (v_isShared_4263_ == 0)
{
lean_ctor_set_tag(v___x_4262_, 18);
v___x_4266_ = v___x_4262_;
goto v_reusejp_4265_;
}
else
{
lean_object* v_reuseFailAlloc_4268_; 
v_reuseFailAlloc_4268_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4268_, 0, v_a_4260_);
v___x_4266_ = v_reuseFailAlloc_4268_;
goto v_reusejp_4265_;
}
v_reusejp_4265_:
{
lean_object* v___x_4267_; 
v___x_4267_ = lean_apply_2(v_throw_4264_, lean_box(0), v___x_4266_);
return v___x_4267_;
}
}
}
else
{
lean_object* v_a_4270_; lean_object* v___x_4271_; 
lean_dec_ref(v_inst_4256_);
v_a_4270_ = lean_ctor_get(v___x_4259_, 0);
lean_inc(v_a_4270_);
lean_dec_ref_known(v___x_4259_, 1);
v___x_4271_ = lean_apply_2(v_toPure_4257_, lean_box(0), v_a_4270_);
return v___x_4271_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_readAll___redArg(lean_object* v_inst_4272_, lean_object* v_inst_4273_, lean_object* v_inst_4274_, lean_object* v_inst_4275_, lean_object* v_inst_4276_, lean_object* v_stream_4277_, lean_object* v_maximumSize_4278_){
_start:
{
lean_object* v_toApplicative_4279_; lean_object* v_toBind_4280_; lean_object* v_toPure_4281_; lean_object* v___x_4282_; lean_object* v___x_4283_; lean_object* v___x_4284_; lean_object* v___f_4285_; lean_object* v___x_4286_; 
v_toApplicative_4279_ = lean_ctor_get(v_inst_4273_, 0);
v_toBind_4280_ = lean_ctor_get(v_inst_4273_, 1);
lean_inc(v_toBind_4280_);
v_toPure_4281_ = lean_ctor_get(v_toApplicative_4279_, 1);
lean_inc(v_toPure_4281_);
v___x_4282_ = lean_box(0);
v___x_4283_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_inst_4274_);
v___x_4284_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg(v_inst_4273_, v_inst_4274_, v_inst_4275_, v_inst_4276_, v_stream_4277_, v_maximumSize_4278_, v___x_4282_, v___x_4283_);
v___f_4285_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_readAll___redArg___lam__0), 4, 3);
lean_closure_set(v___f_4285_, 0, v_inst_4272_);
lean_closure_set(v___f_4285_, 1, v_inst_4274_);
lean_closure_set(v___f_4285_, 2, v_toPure_4281_);
v___x_4286_ = lean_apply_4(v_toBind_4280_, lean_box(0), lean_box(0), v___x_4284_, v___f_4285_);
return v___x_4286_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_readAll(lean_object* v_00_u03b1_4287_, lean_object* v_m_4288_, lean_object* v_inst_4289_, lean_object* v_inst_4290_, lean_object* v_inst_4291_, lean_object* v_inst_4292_, lean_object* v_inst_4293_, lean_object* v_stream_4294_, lean_object* v_maximumSize_4295_){
_start:
{
lean_object* v___x_4296_; 
v___x_4296_ = l_Std_Http_Body_Stream_readAll___redArg(v_inst_4289_, v_inst_4290_, v_inst_4291_, v_inst_4292_, v_inst_4293_, v_stream_4294_, v_maximumSize_4295_);
return v___x_4296_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg___lam__0(lean_object* v_toPure_4297_, lean_object* v_____r_4298_){
_start:
{
lean_object* v___x_4299_; lean_object* v___x_4300_; 
v___x_4299_ = lean_box(0);
v___x_4300_ = lean_apply_2(v_toPure_4297_, lean_box(0), v___x_4299_);
return v___x_4300_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg___lam__1(lean_object* v_toPure_4301_, uint64_t v_consumed_4302_, lean_object* v_drainLimit_4303_, lean_object* v_inst_4304_, lean_object* v_inst_4305_, lean_object* v_stream_4306_, lean_object* v_closeStream_4307_, lean_object* v_toBind_4308_, lean_object* v___f_4309_, lean_object* v_____do__lift_4310_){
_start:
{
if (lean_obj_tag(v_____do__lift_4310_) == 0)
{
lean_object* v___x_4311_; lean_object* v___x_4312_; 
lean_dec(v___f_4309_);
lean_dec(v_toBind_4308_);
lean_dec(v_closeStream_4307_);
lean_dec_ref(v_stream_4306_);
lean_dec(v_inst_4305_);
lean_dec_ref(v_inst_4304_);
lean_dec(v_drainLimit_4303_);
v___x_4311_ = lean_box(0);
v___x_4312_ = lean_apply_2(v_toPure_4301_, lean_box(0), v___x_4311_);
return v___x_4312_;
}
else
{
lean_object* v_val_4313_; lean_object* v_data_4314_; lean_object* v___x_4315_; uint64_t v___x_4316_; uint64_t v_consumed_4317_; 
lean_dec(v_toPure_4301_);
v_val_4313_ = lean_ctor_get(v_____do__lift_4310_, 0);
v_data_4314_ = lean_ctor_get(v_val_4313_, 0);
v___x_4315_ = lean_byte_array_size(v_data_4314_);
v___x_4316_ = lean_uint64_of_nat(v___x_4315_);
v_consumed_4317_ = lean_uint64_add(v_consumed_4302_, v___x_4316_);
if (lean_obj_tag(v_drainLimit_4303_) == 0)
{
lean_object* v___x_4318_; 
lean_dec(v___f_4309_);
lean_dec(v_toBind_4308_);
v___x_4318_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg(v_inst_4304_, v_inst_4305_, v_stream_4306_, v_drainLimit_4303_, v_closeStream_4307_, v_consumed_4317_);
return v___x_4318_;
}
else
{
lean_object* v_val_4319_; uint64_t v___x_4320_; uint8_t v___x_4321_; 
v_val_4319_ = lean_ctor_get(v_drainLimit_4303_, 0);
v___x_4320_ = lean_unbox_uint64(v_val_4319_);
v___x_4321_ = lean_uint64_dec_lt(v___x_4320_, v_consumed_4317_);
if (v___x_4321_ == 0)
{
lean_object* v___x_4322_; 
lean_dec(v___f_4309_);
lean_dec(v_toBind_4308_);
v___x_4322_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg(v_inst_4304_, v_inst_4305_, v_stream_4306_, v_drainLimit_4303_, v_closeStream_4307_, v_consumed_4317_);
return v___x_4322_;
}
else
{
lean_object* v___x_4323_; 
lean_dec_ref_known(v_drainLimit_4303_, 1);
lean_dec_ref(v_stream_4306_);
lean_dec(v_inst_4305_);
lean_dec_ref(v_inst_4304_);
v___x_4323_ = lean_apply_4(v_toBind_4308_, lean_box(0), lean_box(0), v_closeStream_4307_, v___f_4309_);
return v___x_4323_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg___lam__1___boxed(lean_object* v_toPure_4324_, lean_object* v_consumed_4325_, lean_object* v_drainLimit_4326_, lean_object* v_inst_4327_, lean_object* v_inst_4328_, lean_object* v_stream_4329_, lean_object* v_closeStream_4330_, lean_object* v_toBind_4331_, lean_object* v___f_4332_, lean_object* v_____do__lift_4333_){
_start:
{
uint64_t v_consumed_boxed_4334_; lean_object* v_res_4335_; 
v_consumed_boxed_4334_ = lean_unbox_uint64(v_consumed_4325_);
lean_dec_ref(v_consumed_4325_);
v_res_4335_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg___lam__1(v_toPure_4324_, v_consumed_boxed_4334_, v_drainLimit_4326_, v_inst_4327_, v_inst_4328_, v_stream_4329_, v_closeStream_4330_, v_toBind_4331_, v___f_4332_, v_____do__lift_4333_);
lean_dec(v_____do__lift_4333_);
return v_res_4335_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg(lean_object* v_inst_4336_, lean_object* v_inst_4337_, lean_object* v_stream_4338_, lean_object* v_drainLimit_4339_, lean_object* v_closeStream_4340_, uint64_t v_consumed_4341_){
_start:
{
lean_object* v_toApplicative_4342_; lean_object* v_toBind_4343_; lean_object* v_toPure_4344_; lean_object* v___x_4345_; lean_object* v___f_4346_; lean_object* v___x_4347_; lean_object* v___f_4348_; lean_object* v___x_4349_; 
v_toApplicative_4342_ = lean_ctor_get(v_inst_4336_, 0);
v_toBind_4343_ = lean_ctor_get(v_inst_4336_, 1);
lean_inc_n(v_toBind_4343_, 2);
v_toPure_4344_ = lean_ctor_get(v_toApplicative_4342_, 1);
lean_inc_n(v_toPure_4344_, 2);
lean_inc(v_inst_4337_);
lean_inc_ref(v_stream_4338_);
v___x_4345_ = lean_apply_1(v_inst_4337_, v_stream_4338_);
v___f_4346_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4346_, 0, v_toPure_4344_);
v___x_4347_ = lean_box_uint64(v_consumed_4341_);
v___f_4348_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg___lam__1___boxed), 10, 9);
lean_closure_set(v___f_4348_, 0, v_toPure_4344_);
lean_closure_set(v___f_4348_, 1, v___x_4347_);
lean_closure_set(v___f_4348_, 2, v_drainLimit_4339_);
lean_closure_set(v___f_4348_, 3, v_inst_4336_);
lean_closure_set(v___f_4348_, 4, v_inst_4337_);
lean_closure_set(v___f_4348_, 5, v_stream_4338_);
lean_closure_set(v___f_4348_, 6, v_closeStream_4340_);
lean_closure_set(v___f_4348_, 7, v_toBind_4343_);
lean_closure_set(v___f_4348_, 8, v___f_4346_);
v___x_4349_ = lean_apply_4(v_toBind_4343_, lean_box(0), lean_box(0), v___x_4345_, v___f_4348_);
return v___x_4349_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg___boxed(lean_object* v_inst_4350_, lean_object* v_inst_4351_, lean_object* v_stream_4352_, lean_object* v_drainLimit_4353_, lean_object* v_closeStream_4354_, lean_object* v_consumed_4355_){
_start:
{
uint64_t v_consumed_boxed_4356_; lean_object* v_res_4357_; 
v_consumed_boxed_4356_ = lean_unbox_uint64(v_consumed_4355_);
lean_dec_ref(v_consumed_4355_);
v_res_4357_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg(v_inst_4350_, v_inst_4351_, v_stream_4352_, v_drainLimit_4353_, v_closeStream_4354_, v_consumed_boxed_4356_);
return v_res_4357_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop(lean_object* v_m_4358_, lean_object* v_inst_4359_, lean_object* v_inst_4360_, lean_object* v_stream_4361_, lean_object* v_drainLimit_4362_, lean_object* v_closeStream_4363_, uint64_t v_consumed_4364_){
_start:
{
lean_object* v___x_4365_; 
v___x_4365_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg(v_inst_4359_, v_inst_4360_, v_stream_4361_, v_drainLimit_4362_, v_closeStream_4363_, v_consumed_4364_);
return v___x_4365_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___boxed(lean_object* v_m_4366_, lean_object* v_inst_4367_, lean_object* v_inst_4368_, lean_object* v_stream_4369_, lean_object* v_drainLimit_4370_, lean_object* v_closeStream_4371_, lean_object* v_consumed_4372_){
_start:
{
uint64_t v_consumed_boxed_4373_; lean_object* v_res_4374_; 
v_consumed_boxed_4373_ = lean_unbox_uint64(v_consumed_4372_);
lean_dec_ref(v_consumed_4372_);
v_res_4374_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop(v_m_4366_, v_inst_4367_, v_inst_4368_, v_stream_4369_, v_drainLimit_4370_, v_closeStream_4371_, v_consumed_boxed_4373_);
return v_res_4374_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_drain___redArg(lean_object* v_inst_4375_, lean_object* v_inst_4376_, lean_object* v_stream_4377_, lean_object* v_drainLimit_4378_, lean_object* v_closeStream_4379_){
_start:
{
uint64_t v___x_4380_; lean_object* v___x_4381_; 
v___x_4380_ = 0ULL;
v___x_4381_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg(v_inst_4375_, v_inst_4376_, v_stream_4377_, v_drainLimit_4378_, v_closeStream_4379_, v___x_4380_);
return v___x_4381_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_drain(lean_object* v_m_4382_, lean_object* v_inst_4383_, lean_object* v_inst_4384_, lean_object* v_stream_4385_, lean_object* v_drainLimit_4386_, lean_object* v_closeStream_4387_){
_start:
{
lean_object* v___x_4388_; 
v___x_4388_ = l_Std_Http_Body_Stream_drain___redArg(v_inst_4383_, v_inst_4384_, v_stream_4385_, v_drainLimit_4386_, v_closeStream_4387_);
return v___x_4388_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0(lean_object* v_chunk_4394_, uint8_t v_incomplete_4395_, lean_object* v___y_4396_){
_start:
{
lean_object* v___x_4398_; lean_object* v___x_4399_; lean_object* v_ended_4400_; 
v___x_4398_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__0(v___y_4396_);
v___x_4399_ = lean_st_ref_get(v___y_4396_);
v_ended_4400_ = lean_ctor_get(v___x_4399_, 4);
lean_inc(v_ended_4400_);
if (lean_obj_tag(v_ended_4400_) == 0)
{
lean_object* v_pendingProducer_4401_; lean_object* v_pendingConsumer_4402_; lean_object* v_interestWaiter_4403_; lean_object* v_closedWaiter_4404_; lean_object* v_knownSize_4405_; lean_object* v_pendingIncomplete_4406_; uint8_t v_closeAfterProducer_4407_; lean_object* v___x_4409_; uint8_t v_isShared_4410_; uint8_t v_isSharedCheck_4426_; 
v_pendingProducer_4401_ = lean_ctor_get(v___x_4399_, 0);
v_pendingConsumer_4402_ = lean_ctor_get(v___x_4399_, 1);
v_interestWaiter_4403_ = lean_ctor_get(v___x_4399_, 2);
v_closedWaiter_4404_ = lean_ctor_get(v___x_4399_, 3);
v_knownSize_4405_ = lean_ctor_get(v___x_4399_, 5);
v_pendingIncomplete_4406_ = lean_ctor_get(v___x_4399_, 6);
v_closeAfterProducer_4407_ = lean_ctor_get_uint8(v___x_4399_, sizeof(void*)*7);
v_isSharedCheck_4426_ = !lean_is_exclusive(v___x_4399_);
if (v_isSharedCheck_4426_ == 0)
{
lean_object* v_unused_4427_; 
v_unused_4427_ = lean_ctor_get(v___x_4399_, 4);
lean_dec(v_unused_4427_);
v___x_4409_ = v___x_4399_;
v_isShared_4410_ = v_isSharedCheck_4426_;
goto v_resetjp_4408_;
}
else
{
lean_inc(v_pendingIncomplete_4406_);
lean_inc(v_knownSize_4405_);
lean_inc(v_closedWaiter_4404_);
lean_inc(v_interestWaiter_4403_);
lean_inc(v_pendingConsumer_4402_);
lean_inc(v_pendingProducer_4401_);
lean_dec(v___x_4399_);
v___x_4409_ = lean_box(0);
v_isShared_4410_ = v_isSharedCheck_4426_;
goto v_resetjp_4408_;
}
v_resetjp_4408_:
{
lean_object* v___x_4411_; 
v___x_4411_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Incomplete_push(v_pendingIncomplete_4406_, v_chunk_4394_);
if (v_incomplete_4395_ == 0)
{
lean_object* v___x_4412_; lean_object* v___x_4414_; 
v___x_4412_ = lean_box(0);
if (v_isShared_4410_ == 0)
{
lean_ctor_set(v___x_4409_, 6, v___x_4412_);
v___x_4414_ = v___x_4409_;
goto v_reusejp_4413_;
}
else
{
lean_object* v_reuseFailAlloc_4419_; 
v_reuseFailAlloc_4419_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_4419_, 0, v_pendingProducer_4401_);
lean_ctor_set(v_reuseFailAlloc_4419_, 1, v_pendingConsumer_4402_);
lean_ctor_set(v_reuseFailAlloc_4419_, 2, v_interestWaiter_4403_);
lean_ctor_set(v_reuseFailAlloc_4419_, 3, v_closedWaiter_4404_);
lean_ctor_set(v_reuseFailAlloc_4419_, 4, v_ended_4400_);
lean_ctor_set(v_reuseFailAlloc_4419_, 5, v_knownSize_4405_);
lean_ctor_set(v_reuseFailAlloc_4419_, 6, v___x_4412_);
lean_ctor_set_uint8(v_reuseFailAlloc_4419_, sizeof(void*)*7, v_closeAfterProducer_4407_);
v___x_4414_ = v_reuseFailAlloc_4419_;
goto v_reusejp_4413_;
}
v_reusejp_4413_:
{
lean_object* v___x_4415_; lean_object* v___x_4416_; lean_object* v___x_4417_; lean_object* v___x_4418_; 
v___x_4415_ = lean_st_ref_swap(v___y_4396_, v___x_4414_);
lean_dec(v___x_4415_);
v___x_4416_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Incomplete_toChunk(v___x_4411_);
v___x_4417_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4417_, 0, v___x_4416_);
v___x_4418_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4418_, 0, v___x_4417_);
return v___x_4418_;
}
}
else
{
lean_object* v___x_4420_; lean_object* v___x_4422_; 
v___x_4420_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4420_, 0, v___x_4411_);
if (v_isShared_4410_ == 0)
{
lean_ctor_set(v___x_4409_, 6, v___x_4420_);
v___x_4422_ = v___x_4409_;
goto v_reusejp_4421_;
}
else
{
lean_object* v_reuseFailAlloc_4425_; 
v_reuseFailAlloc_4425_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_4425_, 0, v_pendingProducer_4401_);
lean_ctor_set(v_reuseFailAlloc_4425_, 1, v_pendingConsumer_4402_);
lean_ctor_set(v_reuseFailAlloc_4425_, 2, v_interestWaiter_4403_);
lean_ctor_set(v_reuseFailAlloc_4425_, 3, v_closedWaiter_4404_);
lean_ctor_set(v_reuseFailAlloc_4425_, 4, v_ended_4400_);
lean_ctor_set(v_reuseFailAlloc_4425_, 5, v_knownSize_4405_);
lean_ctor_set(v_reuseFailAlloc_4425_, 6, v___x_4420_);
lean_ctor_set_uint8(v_reuseFailAlloc_4425_, sizeof(void*)*7, v_closeAfterProducer_4407_);
v___x_4422_ = v_reuseFailAlloc_4425_;
goto v_reusejp_4421_;
}
v_reusejp_4421_:
{
lean_object* v___x_4423_; lean_object* v___x_4424_; 
v___x_4423_ = lean_st_ref_swap(v___y_4396_, v___x_4422_);
lean_dec(v___x_4423_);
v___x_4424_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4___closed__0));
return v___x_4424_;
}
}
}
}
else
{
lean_object* v___x_4428_; 
lean_dec_ref_known(v_ended_4400_, 1);
lean_dec(v___x_4399_);
lean_dec_ref(v_chunk_4394_);
v___x_4428_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0___closed__2));
return v___x_4428_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0___boxed(lean_object* v_chunk_4429_, lean_object* v_incomplete_4430_, lean_object* v___y_4431_, lean_object* v___y_4432_){
_start:
{
uint8_t v_incomplete_boxed_4433_; lean_object* v_res_4434_; 
v_incomplete_boxed_4433_ = lean_unbox(v_incomplete_4430_);
v_res_4434_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0(v_chunk_4429_, v_incomplete_boxed_4433_, v___y_4431_);
lean_dec(v___y_4431_);
return v_res_4434_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend(lean_object* v_stream_4435_, lean_object* v_chunk_4436_, uint8_t v_incomplete_4437_){
_start:
{
lean_object* v___x_4439_; lean_object* v___f_4440_; lean_object* v___x_4441_; 
v___x_4439_ = lean_box(v_incomplete_4437_);
v___f_4440_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0___boxed), 4, 2);
lean_closure_set(v___f_4440_, 0, v_chunk_4436_);
lean_closure_set(v___f_4440_, 1, v___x_4439_);
v___x_4441_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3___redArg(v_stream_4435_, v___f_4440_);
return v___x_4441_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___boxed(lean_object* v_stream_4442_, lean_object* v_chunk_4443_, lean_object* v_incomplete_4444_, lean_object* v_a_4445_){
_start:
{
uint8_t v_incomplete_boxed_4446_; lean_object* v_res_4447_; 
v_incomplete_boxed_4446_ = lean_unbox(v_incomplete_4444_);
v_res_4447_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend(v_stream_4442_, v_chunk_4443_, v_incomplete_boxed_4446_);
return v_res_4447_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__0(lean_object* v_x_4454_){
_start:
{
if (lean_obj_tag(v_x_4454_) == 0)
{
lean_object* v_a_4456_; lean_object* v___x_4458_; uint8_t v_isShared_4459_; uint8_t v_isSharedCheck_4464_; 
v_a_4456_ = lean_ctor_get(v_x_4454_, 0);
v_isSharedCheck_4464_ = !lean_is_exclusive(v_x_4454_);
if (v_isSharedCheck_4464_ == 0)
{
v___x_4458_ = v_x_4454_;
v_isShared_4459_ = v_isSharedCheck_4464_;
goto v_resetjp_4457_;
}
else
{
lean_inc(v_a_4456_);
lean_dec(v_x_4454_);
v___x_4458_ = lean_box(0);
v_isShared_4459_ = v_isSharedCheck_4464_;
goto v_resetjp_4457_;
}
v_resetjp_4457_:
{
lean_object* v___x_4461_; 
if (v_isShared_4459_ == 0)
{
v___x_4461_ = v___x_4458_;
goto v_reusejp_4460_;
}
else
{
lean_object* v_reuseFailAlloc_4463_; 
v_reuseFailAlloc_4463_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4463_, 0, v_a_4456_);
v___x_4461_ = v_reuseFailAlloc_4463_;
goto v_reusejp_4460_;
}
v_reusejp_4460_:
{
lean_object* v___x_4462_; 
v___x_4462_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4462_, 0, v___x_4461_);
return v___x_4462_;
}
}
}
else
{
lean_object* v___x_4465_; 
lean_dec_ref_known(v_x_4454_, 1);
v___x_4465_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__0___closed__2));
return v___x_4465_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__0___boxed(lean_object* v_x_4466_, lean_object* v___y_4467_){
_start:
{
lean_object* v_res_4468_; 
v_res_4468_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__0(v_x_4466_);
return v_res_4468_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__1(lean_object* v_00___4469_){
_start:
{
lean_object* v___x_4471_; 
v___x_4471_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_4471_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__1___boxed(lean_object* v_00___4472_, lean_object* v___y_4473_){
_start:
{
lean_object* v_res_4474_; 
v_res_4474_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__1(v_00___4472_);
return v_res_4474_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__2(lean_object* v___f_4479_, lean_object* v_x_4480_){
_start:
{
if (lean_obj_tag(v_x_4480_) == 0)
{
lean_object* v_a_4484_; lean_object* v___x_4486_; uint8_t v_isShared_4487_; uint8_t v_isSharedCheck_4492_; 
lean_dec_ref(v___f_4479_);
v_a_4484_ = lean_ctor_get(v_x_4480_, 0);
v_isSharedCheck_4492_ = !lean_is_exclusive(v_x_4480_);
if (v_isSharedCheck_4492_ == 0)
{
v___x_4486_ = v_x_4480_;
v_isShared_4487_ = v_isSharedCheck_4492_;
goto v_resetjp_4485_;
}
else
{
lean_inc(v_a_4484_);
lean_dec(v_x_4480_);
v___x_4486_ = lean_box(0);
v_isShared_4487_ = v_isSharedCheck_4492_;
goto v_resetjp_4485_;
}
v_resetjp_4485_:
{
lean_object* v___x_4489_; 
if (v_isShared_4487_ == 0)
{
v___x_4489_ = v___x_4486_;
goto v_reusejp_4488_;
}
else
{
lean_object* v_reuseFailAlloc_4491_; 
v_reuseFailAlloc_4491_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4491_, 0, v_a_4484_);
v___x_4489_ = v_reuseFailAlloc_4491_;
goto v_reusejp_4488_;
}
v_reusejp_4488_:
{
lean_object* v___x_4490_; 
v___x_4490_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4490_, 0, v___x_4489_);
return v___x_4490_;
}
}
}
else
{
lean_object* v_a_4493_; 
v_a_4493_ = lean_ctor_get(v_x_4480_, 0);
lean_inc(v_a_4493_);
lean_dec_ref_known(v_x_4480_, 1);
if (lean_obj_tag(v_a_4493_) == 0)
{
lean_dec_ref(v___f_4479_);
goto v___jp_4482_;
}
else
{
lean_object* v_val_4494_; uint8_t v___x_4495_; 
v_val_4494_ = lean_ctor_get(v_a_4493_, 0);
lean_inc(v_val_4494_);
lean_dec_ref_known(v_a_4493_, 1);
v___x_4495_ = lean_unbox(v_val_4494_);
lean_dec(v_val_4494_);
if (v___x_4495_ == 0)
{
lean_dec_ref(v___f_4479_);
goto v___jp_4482_;
}
else
{
lean_object* v___x_4496_; lean_object* v___x_4497_; 
v___x_4496_ = lean_box(0);
v___x_4497_ = lean_apply_2(v___f_4479_, v___x_4496_, lean_box(0));
return v___x_4497_;
}
}
}
v___jp_4482_:
{
lean_object* v___x_4483_; 
v___x_4483_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__2___closed__1));
return v___x_4483_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__2___boxed(lean_object* v___f_4498_, lean_object* v_x_4499_, lean_object* v___y_4500_){
_start:
{
lean_object* v_res_4501_; 
v_res_4501_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__2(v___f_4498_, v_x_4499_);
return v_res_4501_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__3(lean_object* v_a_4502_){
_start:
{
lean_object* v___x_4503_; 
v___x_4503_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4503_, 0, v_a_4502_);
return v___x_4503_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__4(uint8_t v___x_4504_, lean_object* v_x_4505_){
_start:
{
if (lean_obj_tag(v_x_4505_) == 0)
{
lean_object* v_a_4507_; lean_object* v___x_4509_; uint8_t v_isShared_4510_; uint8_t v_isSharedCheck_4515_; 
v_a_4507_ = lean_ctor_get(v_x_4505_, 0);
v_isSharedCheck_4515_ = !lean_is_exclusive(v_x_4505_);
if (v_isSharedCheck_4515_ == 0)
{
v___x_4509_ = v_x_4505_;
v_isShared_4510_ = v_isSharedCheck_4515_;
goto v_resetjp_4508_;
}
else
{
lean_inc(v_a_4507_);
lean_dec(v_x_4505_);
v___x_4509_ = lean_box(0);
v_isShared_4510_ = v_isSharedCheck_4515_;
goto v_resetjp_4508_;
}
v_resetjp_4508_:
{
lean_object* v___x_4512_; 
if (v_isShared_4510_ == 0)
{
v___x_4512_ = v___x_4509_;
goto v_reusejp_4511_;
}
else
{
lean_object* v_reuseFailAlloc_4514_; 
v_reuseFailAlloc_4514_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4514_, 0, v_a_4507_);
v___x_4512_ = v_reuseFailAlloc_4514_;
goto v_reusejp_4511_;
}
v_reusejp_4511_:
{
lean_object* v___x_4513_; 
v___x_4513_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4513_, 0, v___x_4512_);
return v___x_4513_;
}
}
}
else
{
lean_object* v___x_4517_; uint8_t v_isShared_4518_; uint8_t v_isSharedCheck_4526_; 
v_isSharedCheck_4526_ = !lean_is_exclusive(v_x_4505_);
if (v_isSharedCheck_4526_ == 0)
{
lean_object* v_unused_4527_; 
v_unused_4527_ = lean_ctor_get(v_x_4505_, 0);
lean_dec(v_unused_4527_);
v___x_4517_ = v_x_4505_;
v_isShared_4518_ = v_isSharedCheck_4526_;
goto v_resetjp_4516_;
}
else
{
lean_dec(v_x_4505_);
v___x_4517_ = lean_box(0);
v_isShared_4518_ = v_isSharedCheck_4526_;
goto v_resetjp_4516_;
}
v_resetjp_4516_:
{
lean_object* v___x_4519_; lean_object* v___x_4520_; lean_object* v___x_4522_; 
v___x_4519_ = lean_box(v___x_4504_);
v___x_4520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4520_, 0, v___x_4519_);
if (v_isShared_4518_ == 0)
{
lean_ctor_set(v___x_4517_, 0, v___x_4520_);
v___x_4522_ = v___x_4517_;
goto v_reusejp_4521_;
}
else
{
lean_object* v_reuseFailAlloc_4525_; 
v_reuseFailAlloc_4525_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4525_, 0, v___x_4520_);
v___x_4522_ = v_reuseFailAlloc_4525_;
goto v_reusejp_4521_;
}
v_reusejp_4521_:
{
lean_object* v___x_4523_; lean_object* v___x_4524_; 
v___x_4523_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4523_, 0, v___x_4522_);
v___x_4524_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4524_, 0, v___x_4523_);
return v___x_4524_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__4___boxed(lean_object* v___x_4528_, lean_object* v_x_4529_, lean_object* v___y_4530_){
_start:
{
uint8_t v___x_5436__boxed_4531_; lean_object* v_res_4532_; 
v___x_5436__boxed_4531_ = lean_unbox(v___x_4528_);
v_res_4532_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__4(v___x_5436__boxed_4531_, v_x_4529_);
return v_res_4532_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__5(uint8_t v_a_4533_, lean_object* v_x_4534_){
_start:
{
if (lean_obj_tag(v_x_4534_) == 0)
{
lean_object* v_a_4536_; lean_object* v___x_4538_; uint8_t v_isShared_4539_; uint8_t v_isSharedCheck_4544_; 
v_a_4536_ = lean_ctor_get(v_x_4534_, 0);
v_isSharedCheck_4544_ = !lean_is_exclusive(v_x_4534_);
if (v_isSharedCheck_4544_ == 0)
{
v___x_4538_ = v_x_4534_;
v_isShared_4539_ = v_isSharedCheck_4544_;
goto v_resetjp_4537_;
}
else
{
lean_inc(v_a_4536_);
lean_dec(v_x_4534_);
v___x_4538_ = lean_box(0);
v_isShared_4539_ = v_isSharedCheck_4544_;
goto v_resetjp_4537_;
}
v_resetjp_4537_:
{
lean_object* v___x_4541_; 
if (v_isShared_4539_ == 0)
{
v___x_4541_ = v___x_4538_;
goto v_reusejp_4540_;
}
else
{
lean_object* v_reuseFailAlloc_4543_; 
v_reuseFailAlloc_4543_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4543_, 0, v_a_4536_);
v___x_4541_ = v_reuseFailAlloc_4543_;
goto v_reusejp_4540_;
}
v_reusejp_4540_:
{
lean_object* v___x_4542_; 
v___x_4542_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4542_, 0, v___x_4541_);
return v___x_4542_;
}
}
}
else
{
lean_object* v___x_4546_; uint8_t v_isShared_4547_; uint8_t v_isSharedCheck_4555_; 
v_isSharedCheck_4555_ = !lean_is_exclusive(v_x_4534_);
if (v_isSharedCheck_4555_ == 0)
{
lean_object* v_unused_4556_; 
v_unused_4556_ = lean_ctor_get(v_x_4534_, 0);
lean_dec(v_unused_4556_);
v___x_4546_ = v_x_4534_;
v_isShared_4547_ = v_isSharedCheck_4555_;
goto v_resetjp_4545_;
}
else
{
lean_dec(v_x_4534_);
v___x_4546_ = lean_box(0);
v_isShared_4547_ = v_isSharedCheck_4555_;
goto v_resetjp_4545_;
}
v_resetjp_4545_:
{
lean_object* v___x_4548_; lean_object* v___x_4549_; lean_object* v___x_4551_; 
v___x_4548_ = lean_box(v_a_4533_);
v___x_4549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4549_, 0, v___x_4548_);
if (v_isShared_4547_ == 0)
{
lean_ctor_set(v___x_4546_, 0, v___x_4549_);
v___x_4551_ = v___x_4546_;
goto v_reusejp_4550_;
}
else
{
lean_object* v_reuseFailAlloc_4554_; 
v_reuseFailAlloc_4554_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4554_, 0, v___x_4549_);
v___x_4551_ = v_reuseFailAlloc_4554_;
goto v_reusejp_4550_;
}
v_reusejp_4550_:
{
lean_object* v___x_4552_; lean_object* v___x_4553_; 
v___x_4552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4552_, 0, v___x_4551_);
v___x_4553_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4553_, 0, v___x_4552_);
return v___x_4553_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__5___boxed(lean_object* v_a_4557_, lean_object* v_x_4558_, lean_object* v___y_4559_){
_start:
{
uint8_t v_a_5488__boxed_4560_; lean_object* v_res_4561_; 
v_a_5488__boxed_4560_ = lean_unbox(v_a_4557_);
v_res_4561_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__5(v_a_5488__boxed_4560_, v_x_4558_);
return v_res_4561_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__6(lean_object* v_pendingProducer_4562_, lean_object* v_interestWaiter_4563_, lean_object* v_closedWaiter_4564_, lean_object* v_ended_4565_, lean_object* v_knownSize_4566_, lean_object* v_pendingIncomplete_4567_, uint8_t v_closeAfterProducer_4568_, lean_object* v___y_4569_, lean_object* v_chunk_4570_, uint8_t v___x_4571_, lean_object* v___f_4572_, lean_object* v_x_4573_){
_start:
{
if (lean_obj_tag(v_x_4573_) == 0)
{
lean_object* v_a_4575_; lean_object* v___x_4577_; uint8_t v_isShared_4578_; uint8_t v_isSharedCheck_4583_; 
lean_dec_ref(v___f_4572_);
lean_dec(v_pendingIncomplete_4567_);
lean_dec(v_knownSize_4566_);
lean_dec(v_ended_4565_);
lean_dec(v_closedWaiter_4564_);
lean_dec(v_interestWaiter_4563_);
lean_dec(v_pendingProducer_4562_);
v_a_4575_ = lean_ctor_get(v_x_4573_, 0);
v_isSharedCheck_4583_ = !lean_is_exclusive(v_x_4573_);
if (v_isSharedCheck_4583_ == 0)
{
v___x_4577_ = v_x_4573_;
v_isShared_4578_ = v_isSharedCheck_4583_;
goto v_resetjp_4576_;
}
else
{
lean_inc(v_a_4575_);
lean_dec(v_x_4573_);
v___x_4577_ = lean_box(0);
v_isShared_4578_ = v_isSharedCheck_4583_;
goto v_resetjp_4576_;
}
v_resetjp_4576_:
{
lean_object* v___x_4580_; 
if (v_isShared_4578_ == 0)
{
v___x_4580_ = v___x_4577_;
goto v_reusejp_4579_;
}
else
{
lean_object* v_reuseFailAlloc_4582_; 
v_reuseFailAlloc_4582_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4582_, 0, v_a_4575_);
v___x_4580_ = v_reuseFailAlloc_4582_;
goto v_reusejp_4579_;
}
v_reusejp_4579_:
{
lean_object* v___x_4581_; 
v___x_4581_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4581_, 0, v___x_4580_);
return v___x_4581_;
}
}
}
else
{
lean_object* v_a_4584_; uint8_t v___x_4585_; 
v_a_4584_ = lean_ctor_get(v_x_4573_, 0);
lean_inc(v_a_4584_);
lean_dec_ref_known(v_x_4573_, 1);
v___x_4585_ = lean_unbox(v_a_4584_);
if (v___x_4585_ == 0)
{
lean_object* v___f_4586_; lean_object* v___x_4587_; lean_object* v___x_4588_; lean_object* v___x_4589_; lean_object* v___x_4590_; lean_object* v___x_4591_; uint8_t v___x_4592_; lean_object* v___x_4593_; 
lean_dec_ref(v___f_4572_);
lean_inc(v_a_4584_);
v___f_4586_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__5___boxed), 3, 1);
lean_closure_set(v___f_4586_, 0, v_a_4584_);
v___x_4587_ = lean_box(0);
v___x_4588_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_4588_, 0, v_pendingProducer_4562_);
lean_ctor_set(v___x_4588_, 1, v___x_4587_);
lean_ctor_set(v___x_4588_, 2, v_interestWaiter_4563_);
lean_ctor_set(v___x_4588_, 3, v_closedWaiter_4564_);
lean_ctor_set(v___x_4588_, 4, v_ended_4565_);
lean_ctor_set(v___x_4588_, 5, v_knownSize_4566_);
lean_ctor_set(v___x_4588_, 6, v_pendingIncomplete_4567_);
lean_ctor_set_uint8(v___x_4588_, sizeof(void*)*7, v_closeAfterProducer_4568_);
v___x_4589_ = lean_unsigned_to_nat(0u);
v___x_4590_ = lean_st_ref_swap(v___y_4569_, v___x_4588_);
lean_dec(v___x_4590_);
v___x_4591_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_4592_ = lean_unbox(v_a_4584_);
lean_dec(v_a_4584_);
v___x_4593_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4589_, v___x_4592_, v___x_4591_, v___f_4586_);
return v___x_4593_;
}
else
{
lean_object* v___x_4594_; lean_object* v___x_4595_; lean_object* v___x_4596_; lean_object* v___x_4597_; lean_object* v___x_4598_; lean_object* v___x_4599_; lean_object* v___x_4600_; 
lean_dec(v_a_4584_);
v___x_4594_ = lean_box(0);
v___x_4595_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize(v_knownSize_4566_, v_chunk_4570_);
v___x_4596_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_4596_, 0, v_pendingProducer_4562_);
lean_ctor_set(v___x_4596_, 1, v___x_4594_);
lean_ctor_set(v___x_4596_, 2, v_interestWaiter_4563_);
lean_ctor_set(v___x_4596_, 3, v_closedWaiter_4564_);
lean_ctor_set(v___x_4596_, 4, v_ended_4565_);
lean_ctor_set(v___x_4596_, 5, v___x_4595_);
lean_ctor_set(v___x_4596_, 6, v_pendingIncomplete_4567_);
lean_ctor_set_uint8(v___x_4596_, sizeof(void*)*7, v_closeAfterProducer_4568_);
v___x_4597_ = lean_unsigned_to_nat(0u);
v___x_4598_ = lean_st_ref_swap(v___y_4569_, v___x_4596_);
lean_dec(v___x_4598_);
v___x_4599_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_4600_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4597_, v___x_4571_, v___x_4599_, v___f_4572_);
return v___x_4600_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__6___boxed(lean_object* v_pendingProducer_4601_, lean_object* v_interestWaiter_4602_, lean_object* v_closedWaiter_4603_, lean_object* v_ended_4604_, lean_object* v_knownSize_4605_, lean_object* v_pendingIncomplete_4606_, lean_object* v_closeAfterProducer_4607_, lean_object* v___y_4608_, lean_object* v_chunk_4609_, lean_object* v___x_4610_, lean_object* v___f_4611_, lean_object* v_x_4612_, lean_object* v___y_4613_){
_start:
{
uint8_t v_closeAfterProducer_boxed_4614_; uint8_t v___x_5549__boxed_4615_; lean_object* v_res_4616_; 
v_closeAfterProducer_boxed_4614_ = lean_unbox(v_closeAfterProducer_4607_);
v___x_5549__boxed_4615_ = lean_unbox(v___x_4610_);
v_res_4616_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__6(v_pendingProducer_4601_, v_interestWaiter_4602_, v_closedWaiter_4603_, v_ended_4604_, v_knownSize_4605_, v_pendingIncomplete_4606_, v_closeAfterProducer_boxed_4614_, v___y_4608_, v_chunk_4609_, v___x_5549__boxed_4615_, v___f_4611_, v_x_4612_);
lean_dec_ref(v_chunk_4609_);
lean_dec(v___y_4608_);
return v_res_4616_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7(lean_object* v_chunk_4635_, lean_object* v_a_4636_, lean_object* v___y_4637_, lean_object* v___f_4638_, lean_object* v_x_4639_){
_start:
{
if (lean_obj_tag(v_x_4639_) == 0)
{
lean_object* v_a_4641_; lean_object* v___x_4643_; uint8_t v_isShared_4644_; uint8_t v_isSharedCheck_4649_; 
lean_dec_ref(v___f_4638_);
lean_dec(v_a_4636_);
lean_dec_ref(v_chunk_4635_);
v_a_4641_ = lean_ctor_get(v_x_4639_, 0);
v_isSharedCheck_4649_ = !lean_is_exclusive(v_x_4639_);
if (v_isSharedCheck_4649_ == 0)
{
v___x_4643_ = v_x_4639_;
v_isShared_4644_ = v_isSharedCheck_4649_;
goto v_resetjp_4642_;
}
else
{
lean_inc(v_a_4641_);
lean_dec(v_x_4639_);
v___x_4643_ = lean_box(0);
v_isShared_4644_ = v_isSharedCheck_4649_;
goto v_resetjp_4642_;
}
v_resetjp_4642_:
{
lean_object* v___x_4646_; 
if (v_isShared_4644_ == 0)
{
v___x_4646_ = v___x_4643_;
goto v_reusejp_4645_;
}
else
{
lean_object* v_reuseFailAlloc_4648_; 
v_reuseFailAlloc_4648_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4648_, 0, v_a_4641_);
v___x_4646_ = v_reuseFailAlloc_4648_;
goto v_reusejp_4645_;
}
v_reusejp_4645_:
{
lean_object* v___x_4647_; 
v___x_4647_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4647_, 0, v___x_4646_);
return v___x_4647_;
}
}
}
else
{
lean_object* v_a_4650_; lean_object* v___x_4652_; uint8_t v_isShared_4653_; uint8_t v_isSharedCheck_4700_; 
v_a_4650_ = lean_ctor_get(v_x_4639_, 0);
v_isSharedCheck_4700_ = !lean_is_exclusive(v_x_4639_);
if (v_isSharedCheck_4700_ == 0)
{
v___x_4652_ = v_x_4639_;
v_isShared_4653_ = v_isSharedCheck_4700_;
goto v_resetjp_4651_;
}
else
{
lean_inc(v_a_4650_);
lean_dec(v_x_4639_);
v___x_4652_ = lean_box(0);
v_isShared_4653_ = v_isSharedCheck_4700_;
goto v_resetjp_4651_;
}
v_resetjp_4651_:
{
lean_object* v_ended_4654_; 
v_ended_4654_ = lean_ctor_get(v_a_4650_, 4);
lean_inc(v_ended_4654_);
if (lean_obj_tag(v_ended_4654_) == 0)
{
lean_object* v_pendingProducer_4655_; lean_object* v_pendingConsumer_4656_; lean_object* v_interestWaiter_4657_; lean_object* v_closedWaiter_4658_; lean_object* v_knownSize_4659_; lean_object* v_pendingIncomplete_4660_; uint8_t v_closeAfterProducer_4661_; lean_object* v___x_4663_; uint8_t v_isShared_4664_; uint8_t v_isSharedCheck_4697_; 
v_pendingProducer_4655_ = lean_ctor_get(v_a_4650_, 0);
v_pendingConsumer_4656_ = lean_ctor_get(v_a_4650_, 1);
v_interestWaiter_4657_ = lean_ctor_get(v_a_4650_, 2);
v_closedWaiter_4658_ = lean_ctor_get(v_a_4650_, 3);
v_knownSize_4659_ = lean_ctor_get(v_a_4650_, 5);
v_pendingIncomplete_4660_ = lean_ctor_get(v_a_4650_, 6);
v_closeAfterProducer_4661_ = lean_ctor_get_uint8(v_a_4650_, sizeof(void*)*7);
v_isSharedCheck_4697_ = !lean_is_exclusive(v_a_4650_);
if (v_isSharedCheck_4697_ == 0)
{
lean_object* v_unused_4698_; 
v_unused_4698_ = lean_ctor_get(v_a_4650_, 4);
lean_dec(v_unused_4698_);
v___x_4663_ = v_a_4650_;
v_isShared_4664_ = v_isSharedCheck_4697_;
goto v_resetjp_4662_;
}
else
{
lean_inc(v_pendingIncomplete_4660_);
lean_inc(v_knownSize_4659_);
lean_inc(v_closedWaiter_4658_);
lean_inc(v_interestWaiter_4657_);
lean_inc(v_pendingConsumer_4656_);
lean_inc(v_pendingProducer_4655_);
lean_dec(v_a_4650_);
v___x_4663_ = lean_box(0);
v_isShared_4664_ = v_isSharedCheck_4697_;
goto v_resetjp_4662_;
}
v_resetjp_4662_:
{
uint8_t v___x_4665_; 
v___x_4665_ = 0;
if (lean_obj_tag(v_pendingConsumer_4656_) == 0)
{
lean_del_object(v___x_4652_);
if (lean_obj_tag(v_pendingProducer_4655_) == 0)
{
lean_object* v___x_4666_; lean_object* v___x_4667_; lean_object* v___x_4669_; 
v___x_4666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4666_, 0, v_chunk_4635_);
lean_ctor_set(v___x_4666_, 1, v_a_4636_);
v___x_4667_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4667_, 0, v___x_4666_);
if (v_isShared_4664_ == 0)
{
lean_ctor_set(v___x_4663_, 0, v___x_4667_);
v___x_4669_ = v___x_4663_;
goto v_reusejp_4668_;
}
else
{
lean_object* v_reuseFailAlloc_4674_; 
v_reuseFailAlloc_4674_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_4674_, 0, v___x_4667_);
lean_ctor_set(v_reuseFailAlloc_4674_, 1, v_pendingConsumer_4656_);
lean_ctor_set(v_reuseFailAlloc_4674_, 2, v_interestWaiter_4657_);
lean_ctor_set(v_reuseFailAlloc_4674_, 3, v_closedWaiter_4658_);
lean_ctor_set(v_reuseFailAlloc_4674_, 4, v_ended_4654_);
lean_ctor_set(v_reuseFailAlloc_4674_, 5, v_knownSize_4659_);
lean_ctor_set(v_reuseFailAlloc_4674_, 6, v_pendingIncomplete_4660_);
lean_ctor_set_uint8(v_reuseFailAlloc_4674_, sizeof(void*)*7, v_closeAfterProducer_4661_);
v___x_4669_ = v_reuseFailAlloc_4674_;
goto v_reusejp_4668_;
}
v_reusejp_4668_:
{
lean_object* v___x_4670_; lean_object* v___x_4671_; lean_object* v___x_4672_; lean_object* v___x_4673_; 
v___x_4670_ = lean_unsigned_to_nat(0u);
v___x_4671_ = lean_st_ref_swap(v___y_4637_, v___x_4669_);
lean_dec(v___x_4671_);
v___x_4672_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_4673_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4670_, v___x_4665_, v___x_4672_, v___f_4638_);
return v___x_4673_;
}
}
else
{
lean_object* v___x_4675_; 
lean_dec_ref_known(v_pendingProducer_4655_, 1);
lean_del_object(v___x_4663_);
lean_dec(v_pendingIncomplete_4660_);
lean_dec(v_knownSize_4659_);
lean_dec(v_closedWaiter_4658_);
lean_dec(v_interestWaiter_4657_);
lean_dec_ref(v___f_4638_);
lean_dec(v_a_4636_);
lean_dec_ref(v_chunk_4635_);
v___x_4675_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__4));
return v___x_4675_;
}
}
else
{
lean_object* v_val_4676_; lean_object* v___x_4678_; uint8_t v_isShared_4679_; uint8_t v_isSharedCheck_4696_; 
lean_del_object(v___x_4663_);
lean_dec_ref(v___f_4638_);
lean_dec(v_a_4636_);
v_val_4676_ = lean_ctor_get(v_pendingConsumer_4656_, 0);
v_isSharedCheck_4696_ = !lean_is_exclusive(v_pendingConsumer_4656_);
if (v_isSharedCheck_4696_ == 0)
{
v___x_4678_ = v_pendingConsumer_4656_;
v_isShared_4679_ = v_isSharedCheck_4696_;
goto v_resetjp_4677_;
}
else
{
lean_inc(v_val_4676_);
lean_dec(v_pendingConsumer_4656_);
v___x_4678_ = lean_box(0);
v_isShared_4679_ = v_isSharedCheck_4696_;
goto v_resetjp_4677_;
}
v_resetjp_4677_:
{
lean_object* v___f_4680_; lean_object* v___x_4681_; lean_object* v___x_4682_; lean_object* v___f_4683_; lean_object* v___x_4685_; 
v___f_4680_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__5));
v___x_4681_ = lean_box(v_closeAfterProducer_4661_);
v___x_4682_ = lean_box(v___x_4665_);
lean_inc_ref(v_chunk_4635_);
lean_inc(v___y_4637_);
v___f_4683_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__6___boxed), 13, 11);
lean_closure_set(v___f_4683_, 0, v_pendingProducer_4655_);
lean_closure_set(v___f_4683_, 1, v_interestWaiter_4657_);
lean_closure_set(v___f_4683_, 2, v_closedWaiter_4658_);
lean_closure_set(v___f_4683_, 3, v_ended_4654_);
lean_closure_set(v___f_4683_, 4, v_knownSize_4659_);
lean_closure_set(v___f_4683_, 5, v_pendingIncomplete_4660_);
lean_closure_set(v___f_4683_, 6, v___x_4681_);
lean_closure_set(v___f_4683_, 7, v___y_4637_);
lean_closure_set(v___f_4683_, 8, v_chunk_4635_);
lean_closure_set(v___f_4683_, 9, v___x_4682_);
lean_closure_set(v___f_4683_, 10, v___f_4680_);
if (v_isShared_4679_ == 0)
{
lean_ctor_set(v___x_4678_, 0, v_chunk_4635_);
v___x_4685_ = v___x_4678_;
goto v_reusejp_4684_;
}
else
{
lean_object* v_reuseFailAlloc_4695_; 
v_reuseFailAlloc_4695_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4695_, 0, v_chunk_4635_);
v___x_4685_ = v_reuseFailAlloc_4695_;
goto v_reusejp_4684_;
}
v_reusejp_4684_:
{
lean_object* v___x_4687_; 
if (v_isShared_4653_ == 0)
{
lean_ctor_set(v___x_4652_, 0, v___x_4685_);
v___x_4687_ = v___x_4652_;
goto v_reusejp_4686_;
}
else
{
lean_object* v_reuseFailAlloc_4694_; 
v_reuseFailAlloc_4694_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4694_, 0, v___x_4685_);
v___x_4687_ = v_reuseFailAlloc_4694_;
goto v_reusejp_4686_;
}
v_reusejp_4686_:
{
lean_object* v___x_4688_; uint8_t v___x_4689_; lean_object* v___x_4690_; lean_object* v___x_4691_; lean_object* v___x_4692_; lean_object* v___x_4693_; 
v___x_4688_ = lean_unsigned_to_nat(0u);
v___x_4689_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve(v_val_4676_, v___x_4687_);
lean_dec(v_val_4676_);
v___x_4690_ = lean_box(v___x_4689_);
v___x_4691_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4691_, 0, v___x_4690_);
v___x_4692_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4692_, 0, v___x_4691_);
v___x_4693_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4688_, v___x_4665_, v___x_4692_, v___f_4683_);
return v___x_4693_;
}
}
}
}
}
}
else
{
lean_object* v___x_4699_; 
lean_dec_ref_known(v_ended_4654_, 1);
lean_del_object(v___x_4652_);
lean_dec(v_a_4650_);
lean_dec_ref(v___f_4638_);
lean_dec(v_a_4636_);
lean_dec_ref(v_chunk_4635_);
v___x_4699_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__8));
return v___x_4699_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___boxed(lean_object* v_chunk_4701_, lean_object* v_a_4702_, lean_object* v___y_4703_, lean_object* v___f_4704_, lean_object* v_x_4705_, lean_object* v___y_4706_){
_start:
{
lean_object* v_res_4707_; 
v_res_4707_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7(v_chunk_4701_, v_a_4702_, v___y_4703_, v___f_4704_, v_x_4705_);
lean_dec(v___y_4703_);
return v_res_4707_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__8(lean_object* v___y_4708_, lean_object* v___f_4709_, lean_object* v_x_4710_){
_start:
{
if (lean_obj_tag(v_x_4710_) == 0)
{
lean_object* v_a_4712_; lean_object* v___x_4714_; uint8_t v_isShared_4715_; uint8_t v_isSharedCheck_4720_; 
lean_dec_ref(v___f_4709_);
v_a_4712_ = lean_ctor_get(v_x_4710_, 0);
v_isSharedCheck_4720_ = !lean_is_exclusive(v_x_4710_);
if (v_isSharedCheck_4720_ == 0)
{
v___x_4714_ = v_x_4710_;
v_isShared_4715_ = v_isSharedCheck_4720_;
goto v_resetjp_4713_;
}
else
{
lean_inc(v_a_4712_);
lean_dec(v_x_4710_);
v___x_4714_ = lean_box(0);
v_isShared_4715_ = v_isSharedCheck_4720_;
goto v_resetjp_4713_;
}
v_resetjp_4713_:
{
lean_object* v___x_4717_; 
if (v_isShared_4715_ == 0)
{
v___x_4717_ = v___x_4714_;
goto v_reusejp_4716_;
}
else
{
lean_object* v_reuseFailAlloc_4719_; 
v_reuseFailAlloc_4719_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4719_, 0, v_a_4712_);
v___x_4717_ = v_reuseFailAlloc_4719_;
goto v_reusejp_4716_;
}
v_reusejp_4716_:
{
lean_object* v___x_4718_; 
v___x_4718_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4718_, 0, v___x_4717_);
return v___x_4718_;
}
}
}
else
{
lean_object* v___x_4722_; uint8_t v_isShared_4723_; uint8_t v_isSharedCheck_4732_; 
v_isSharedCheck_4732_ = !lean_is_exclusive(v_x_4710_);
if (v_isSharedCheck_4732_ == 0)
{
lean_object* v_unused_4733_; 
v_unused_4733_ = lean_ctor_get(v_x_4710_, 0);
lean_dec(v_unused_4733_);
v___x_4722_ = v_x_4710_;
v_isShared_4723_ = v_isSharedCheck_4732_;
goto v_resetjp_4721_;
}
else
{
lean_dec(v_x_4710_);
v___x_4722_ = lean_box(0);
v_isShared_4723_ = v_isSharedCheck_4732_;
goto v_resetjp_4721_;
}
v_resetjp_4721_:
{
lean_object* v___x_4724_; uint8_t v___x_4725_; lean_object* v___x_4726_; lean_object* v___x_4728_; 
v___x_4724_ = lean_unsigned_to_nat(0u);
v___x_4725_ = 0;
v___x_4726_ = lean_st_ref_get(v___y_4708_);
if (v_isShared_4723_ == 0)
{
lean_ctor_set(v___x_4722_, 0, v___x_4726_);
v___x_4728_ = v___x_4722_;
goto v_reusejp_4727_;
}
else
{
lean_object* v_reuseFailAlloc_4731_; 
v_reuseFailAlloc_4731_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4731_, 0, v___x_4726_);
v___x_4728_ = v_reuseFailAlloc_4731_;
goto v_reusejp_4727_;
}
v_reusejp_4727_:
{
lean_object* v___x_4729_; lean_object* v___x_4730_; 
v___x_4729_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4729_, 0, v___x_4728_);
v___x_4730_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4724_, v___x_4725_, v___x_4729_, v___f_4709_);
return v___x_4730_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__8___boxed(lean_object* v___y_4734_, lean_object* v___f_4735_, lean_object* v_x_4736_, lean_object* v___y_4737_){
_start:
{
lean_object* v_res_4738_; 
v_res_4738_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__8(v___y_4734_, v___f_4735_, v_x_4736_);
lean_dec(v___y_4734_);
return v_res_4738_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__9(lean_object* v_chunk_4739_, lean_object* v_a_4740_, lean_object* v___f_4741_, lean_object* v___y_4742_){
_start:
{
lean_object* v___f_4744_; lean_object* v___f_4745_; lean_object* v___x_4746_; uint8_t v___x_4747_; lean_object* v___x_4748_; lean_object* v___x_4749_; 
lean_inc_n(v___y_4742_, 2);
v___f_4744_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___boxed), 6, 4);
lean_closure_set(v___f_4744_, 0, v_chunk_4739_);
lean_closure_set(v___f_4744_, 1, v_a_4740_);
lean_closure_set(v___f_4744_, 2, v___y_4742_);
lean_closure_set(v___f_4744_, 3, v___f_4741_);
v___f_4745_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__8___boxed), 4, 2);
lean_closure_set(v___f_4745_, 0, v___y_4742_);
lean_closure_set(v___f_4745_, 1, v___f_4744_);
v___x_4746_ = lean_unsigned_to_nat(0u);
v___x_4747_ = 0;
v___x_4748_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_4742_);
v___x_4749_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4746_, v___x_4747_, v___x_4748_, v___f_4745_);
return v___x_4749_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__9___boxed(lean_object* v_chunk_4750_, lean_object* v_a_4751_, lean_object* v___f_4752_, lean_object* v___y_4753_, lean_object* v___y_4754_){
_start:
{
lean_object* v_res_4755_; 
v_res_4755_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__9(v_chunk_4750_, v_a_4751_, v___f_4752_, v___y_4753_);
lean_dec(v___y_4753_);
return v_res_4755_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__10(lean_object* v_a_4761_, lean_object* v___f_4762_, lean_object* v___f_4763_, lean_object* v_stream_4764_, lean_object* v_chunk_4765_, lean_object* v___f_4766_, lean_object* v_x_4767_){
_start:
{
if (lean_obj_tag(v_x_4767_) == 0)
{
lean_object* v_a_4769_; lean_object* v___x_4771_; uint8_t v_isShared_4772_; uint8_t v_isSharedCheck_4777_; 
lean_dec_ref(v___f_4766_);
lean_dec_ref(v_chunk_4765_);
lean_dec_ref(v_stream_4764_);
lean_dec_ref(v___f_4763_);
lean_dec_ref(v___f_4762_);
v_a_4769_ = lean_ctor_get(v_x_4767_, 0);
v_isSharedCheck_4777_ = !lean_is_exclusive(v_x_4767_);
if (v_isSharedCheck_4777_ == 0)
{
v___x_4771_ = v_x_4767_;
v_isShared_4772_ = v_isSharedCheck_4777_;
goto v_resetjp_4770_;
}
else
{
lean_inc(v_a_4769_);
lean_dec(v_x_4767_);
v___x_4771_ = lean_box(0);
v_isShared_4772_ = v_isSharedCheck_4777_;
goto v_resetjp_4770_;
}
v_resetjp_4770_:
{
lean_object* v___x_4774_; 
if (v_isShared_4772_ == 0)
{
v___x_4774_ = v___x_4771_;
goto v_reusejp_4773_;
}
else
{
lean_object* v_reuseFailAlloc_4776_; 
v_reuseFailAlloc_4776_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4776_, 0, v_a_4769_);
v___x_4774_ = v_reuseFailAlloc_4776_;
goto v_reusejp_4773_;
}
v_reusejp_4773_:
{
lean_object* v___x_4775_; 
v___x_4775_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4775_, 0, v___x_4774_);
return v___x_4775_;
}
}
}
else
{
lean_object* v_a_4778_; 
v_a_4778_ = lean_ctor_get(v_x_4767_, 0);
lean_inc(v_a_4778_);
lean_dec_ref_known(v_x_4767_, 1);
if (lean_obj_tag(v_a_4778_) == 0)
{
lean_object* v_a_4779_; lean_object* v___x_4781_; uint8_t v_isShared_4782_; uint8_t v_isSharedCheck_4787_; 
lean_dec_ref(v___f_4766_);
lean_dec_ref(v_chunk_4765_);
lean_dec_ref(v_stream_4764_);
lean_dec_ref(v___f_4763_);
lean_dec_ref(v___f_4762_);
v_a_4779_ = lean_ctor_get(v_a_4778_, 0);
v_isSharedCheck_4787_ = !lean_is_exclusive(v_a_4778_);
if (v_isSharedCheck_4787_ == 0)
{
v___x_4781_ = v_a_4778_;
v_isShared_4782_ = v_isSharedCheck_4787_;
goto v_resetjp_4780_;
}
else
{
lean_inc(v_a_4779_);
lean_dec(v_a_4778_);
v___x_4781_ = lean_box(0);
v_isShared_4782_ = v_isSharedCheck_4787_;
goto v_resetjp_4780_;
}
v_resetjp_4780_:
{
lean_object* v___x_4784_; 
if (v_isShared_4782_ == 0)
{
v___x_4784_ = v___x_4781_;
goto v_reusejp_4783_;
}
else
{
lean_object* v_reuseFailAlloc_4786_; 
v_reuseFailAlloc_4786_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4786_, 0, v_a_4779_);
v___x_4784_ = v_reuseFailAlloc_4786_;
goto v_reusejp_4783_;
}
v_reusejp_4783_:
{
lean_object* v___x_4785_; 
v___x_4785_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4785_, 0, v___x_4784_);
return v___x_4785_;
}
}
}
else
{
lean_object* v_a_4788_; 
v_a_4788_ = lean_ctor_get(v_a_4778_, 0);
lean_inc(v_a_4788_);
lean_dec_ref_known(v_a_4778_, 1);
if (lean_obj_tag(v_a_4788_) == 0)
{
lean_object* v___x_4789_; lean_object* v___x_4790_; uint8_t v___x_4791_; uint8_t v___x_4792_; lean_object* v___x_4793_; lean_object* v___x_4794_; lean_object* v___x_4795_; 
lean_dec_ref(v___f_4766_);
lean_dec_ref(v_chunk_4765_);
lean_dec_ref(v_stream_4764_);
v___x_4789_ = lean_io_promise_result_opt(v_a_4761_);
v___x_4790_ = lean_unsigned_to_nat(0u);
v___x_4791_ = 0;
v___x_4792_ = 1;
v___x_4793_ = lean_task_map(v___f_4762_, v___x_4789_, v___x_4790_, v___x_4792_);
v___x_4794_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4794_, 0, v___x_4793_);
v___x_4795_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4790_, v___x_4791_, v___x_4794_, v___f_4763_);
return v___x_4795_;
}
else
{
lean_object* v_val_4796_; uint8_t v___x_4797_; 
lean_dec_ref(v___f_4763_);
lean_dec_ref(v___f_4762_);
v_val_4796_ = lean_ctor_get(v_a_4788_, 0);
lean_inc(v_val_4796_);
lean_dec_ref_known(v_a_4788_, 1);
v___x_4797_ = lean_unbox(v_val_4796_);
lean_dec(v_val_4796_);
if (v___x_4797_ == 0)
{
lean_object* v___x_4798_; 
lean_dec_ref(v___f_4766_);
v___x_4798_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27(v_stream_4764_, v_chunk_4765_);
return v___x_4798_;
}
else
{
lean_object* v___x_4799_; lean_object* v___x_4800_; 
lean_dec_ref(v_chunk_4765_);
lean_dec_ref(v_stream_4764_);
v___x_4799_ = lean_box(0);
v___x_4800_ = lean_apply_2(v___f_4766_, v___x_4799_, lean_box(0));
return v___x_4800_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__10___boxed(lean_object* v_a_4801_, lean_object* v___f_4802_, lean_object* v___f_4803_, lean_object* v_stream_4804_, lean_object* v_chunk_4805_, lean_object* v___f_4806_, lean_object* v_x_4807_, lean_object* v___y_4808_){
_start:
{
lean_object* v_res_4809_; 
v_res_4809_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__10(v_a_4801_, v___f_4802_, v___f_4803_, v_stream_4804_, v_chunk_4805_, v___f_4806_, v_x_4807_);
lean_dec(v_a_4801_);
return v_res_4809_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__11(lean_object* v_chunk_4810_, lean_object* v___f_4811_, lean_object* v___f_4812_, lean_object* v___f_4813_, lean_object* v_stream_4814_, lean_object* v___f_4815_, lean_object* v_x_4816_){
_start:
{
if (lean_obj_tag(v_x_4816_) == 0)
{
lean_object* v_a_4818_; lean_object* v___x_4820_; uint8_t v_isShared_4821_; uint8_t v_isSharedCheck_4826_; 
lean_dec_ref(v___f_4815_);
lean_dec_ref(v_stream_4814_);
lean_dec_ref(v___f_4813_);
lean_dec_ref(v___f_4812_);
lean_dec_ref(v___f_4811_);
lean_dec_ref(v_chunk_4810_);
v_a_4818_ = lean_ctor_get(v_x_4816_, 0);
v_isSharedCheck_4826_ = !lean_is_exclusive(v_x_4816_);
if (v_isSharedCheck_4826_ == 0)
{
v___x_4820_ = v_x_4816_;
v_isShared_4821_ = v_isSharedCheck_4826_;
goto v_resetjp_4819_;
}
else
{
lean_inc(v_a_4818_);
lean_dec(v_x_4816_);
v___x_4820_ = lean_box(0);
v_isShared_4821_ = v_isSharedCheck_4826_;
goto v_resetjp_4819_;
}
v_resetjp_4819_:
{
lean_object* v___x_4823_; 
if (v_isShared_4821_ == 0)
{
v___x_4823_ = v___x_4820_;
goto v_reusejp_4822_;
}
else
{
lean_object* v_reuseFailAlloc_4825_; 
v_reuseFailAlloc_4825_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4825_, 0, v_a_4818_);
v___x_4823_ = v_reuseFailAlloc_4825_;
goto v_reusejp_4822_;
}
v_reusejp_4822_:
{
lean_object* v___x_4824_; 
v___x_4824_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4824_, 0, v___x_4823_);
return v___x_4824_;
}
}
}
else
{
lean_object* v_a_4827_; lean_object* v___f_4828_; lean_object* v___f_4829_; lean_object* v___x_4830_; uint8_t v___x_4831_; lean_object* v___x_4832_; lean_object* v___x_4833_; 
v_a_4827_ = lean_ctor_get(v_x_4816_, 0);
lean_inc_n(v_a_4827_, 2);
lean_dec_ref_known(v_x_4816_, 1);
lean_inc_ref(v_chunk_4810_);
v___f_4828_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__9___boxed), 5, 3);
lean_closure_set(v___f_4828_, 0, v_chunk_4810_);
lean_closure_set(v___f_4828_, 1, v_a_4827_);
lean_closure_set(v___f_4828_, 2, v___f_4811_);
lean_inc_ref(v_stream_4814_);
v___f_4829_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__10___boxed), 8, 6);
lean_closure_set(v___f_4829_, 0, v_a_4827_);
lean_closure_set(v___f_4829_, 1, v___f_4812_);
lean_closure_set(v___f_4829_, 2, v___f_4813_);
lean_closure_set(v___f_4829_, 3, v_stream_4814_);
lean_closure_set(v___f_4829_, 4, v_chunk_4810_);
lean_closure_set(v___f_4829_, 5, v___f_4815_);
v___x_4830_ = lean_unsigned_to_nat(0u);
v___x_4831_ = 0;
v___x_4832_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_4814_, v___f_4828_);
v___x_4833_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4830_, v___x_4831_, v___x_4832_, v___f_4829_);
return v___x_4833_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__11___boxed(lean_object* v_chunk_4834_, lean_object* v___f_4835_, lean_object* v___f_4836_, lean_object* v___f_4837_, lean_object* v_stream_4838_, lean_object* v___f_4839_, lean_object* v_x_4840_, lean_object* v___y_4841_){
_start:
{
lean_object* v_res_4842_; 
v_res_4842_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__11(v_chunk_4834_, v___f_4835_, v___f_4836_, v___f_4837_, v_stream_4838_, v___f_4839_, v_x_4840_);
return v_res_4842_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27(lean_object* v_stream_4843_, lean_object* v_chunk_4844_){
_start:
{
lean_object* v___f_4846_; lean_object* v___f_4847_; lean_object* v___f_4848_; lean_object* v___f_4849_; lean_object* v___f_4850_; lean_object* v___x_4851_; uint8_t v___x_4852_; lean_object* v___x_4853_; lean_object* v___x_4854_; lean_object* v___x_4855_; lean_object* v___x_4856_; 
v___f_4846_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___closed__0));
v___f_4847_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___closed__1));
v___f_4848_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___closed__2));
v___f_4849_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___closed__3));
v___f_4850_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__11___boxed), 8, 6);
lean_closure_set(v___f_4850_, 0, v_chunk_4844_);
lean_closure_set(v___f_4850_, 1, v___f_4846_);
lean_closure_set(v___f_4850_, 2, v___f_4849_);
lean_closure_set(v___f_4850_, 3, v___f_4848_);
lean_closure_set(v___f_4850_, 4, v_stream_4843_);
lean_closure_set(v___f_4850_, 5, v___f_4847_);
v___x_4851_ = lean_unsigned_to_nat(0u);
v___x_4852_ = 0;
v___x_4853_ = lean_io_promise_new();
v___x_4854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4854_, 0, v___x_4853_);
v___x_4855_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4855_, 0, v___x_4854_);
v___x_4856_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4851_, v___x_4852_, v___x_4855_, v___f_4850_);
return v___x_4856_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___boxed(lean_object* v_stream_4857_, lean_object* v_chunk_4858_, lean_object* v_a_4859_){
_start:
{
lean_object* v_res_4860_; 
v_res_4860_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27(v_stream_4857_, v_chunk_4858_);
return v_res_4860_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_send___lam__0(lean_object* v_stream_4861_, lean_object* v_x_4862_){
_start:
{
if (lean_obj_tag(v_x_4862_) == 0)
{
lean_object* v_a_4864_; lean_object* v___x_4866_; uint8_t v_isShared_4867_; uint8_t v_isSharedCheck_4872_; 
lean_dec_ref(v_stream_4861_);
v_a_4864_ = lean_ctor_get(v_x_4862_, 0);
v_isSharedCheck_4872_ = !lean_is_exclusive(v_x_4862_);
if (v_isSharedCheck_4872_ == 0)
{
v___x_4866_ = v_x_4862_;
v_isShared_4867_ = v_isSharedCheck_4872_;
goto v_resetjp_4865_;
}
else
{
lean_inc(v_a_4864_);
lean_dec(v_x_4862_);
v___x_4866_ = lean_box(0);
v_isShared_4867_ = v_isSharedCheck_4872_;
goto v_resetjp_4865_;
}
v_resetjp_4865_:
{
lean_object* v___x_4869_; 
if (v_isShared_4867_ == 0)
{
v___x_4869_ = v___x_4866_;
goto v_reusejp_4868_;
}
else
{
lean_object* v_reuseFailAlloc_4871_; 
v_reuseFailAlloc_4871_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4871_, 0, v_a_4864_);
v___x_4869_ = v_reuseFailAlloc_4871_;
goto v_reusejp_4868_;
}
v_reusejp_4868_:
{
lean_object* v___x_4870_; 
v___x_4870_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4870_, 0, v___x_4869_);
return v___x_4870_;
}
}
}
else
{
lean_object* v_a_4873_; 
v_a_4873_ = lean_ctor_get(v_x_4862_, 0);
lean_inc(v_a_4873_);
lean_dec_ref_known(v_x_4862_, 1);
if (lean_obj_tag(v_a_4873_) == 0)
{
lean_object* v_a_4874_; lean_object* v___x_4876_; uint8_t v_isShared_4877_; uint8_t v_isSharedCheck_4882_; 
lean_dec_ref(v_stream_4861_);
v_a_4874_ = lean_ctor_get(v_a_4873_, 0);
v_isSharedCheck_4882_ = !lean_is_exclusive(v_a_4873_);
if (v_isSharedCheck_4882_ == 0)
{
v___x_4876_ = v_a_4873_;
v_isShared_4877_ = v_isSharedCheck_4882_;
goto v_resetjp_4875_;
}
else
{
lean_inc(v_a_4874_);
lean_dec(v_a_4873_);
v___x_4876_ = lean_box(0);
v_isShared_4877_ = v_isSharedCheck_4882_;
goto v_resetjp_4875_;
}
v_resetjp_4875_:
{
lean_object* v___x_4879_; 
if (v_isShared_4877_ == 0)
{
v___x_4879_ = v___x_4876_;
goto v_reusejp_4878_;
}
else
{
lean_object* v_reuseFailAlloc_4881_; 
v_reuseFailAlloc_4881_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4881_, 0, v_a_4874_);
v___x_4879_ = v_reuseFailAlloc_4881_;
goto v_reusejp_4878_;
}
v_reusejp_4878_:
{
lean_object* v___x_4880_; 
v___x_4880_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4880_, 0, v___x_4879_);
return v___x_4880_;
}
}
}
else
{
lean_object* v_a_4883_; 
v_a_4883_ = lean_ctor_get(v_a_4873_, 0);
lean_inc(v_a_4883_);
lean_dec_ref_known(v_a_4873_, 1);
if (lean_obj_tag(v_a_4883_) == 0)
{
lean_object* v___x_4884_; 
lean_dec_ref(v_stream_4861_);
v___x_4884_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_4884_;
}
else
{
lean_object* v_val_4885_; lean_object* v_data_4886_; lean_object* v_extensions_4887_; uint8_t v___x_4888_; 
v_val_4885_ = lean_ctor_get(v_a_4883_, 0);
lean_inc(v_val_4885_);
lean_dec_ref_known(v_a_4883_, 1);
v_data_4886_ = lean_ctor_get(v_val_4885_, 0);
v_extensions_4887_ = lean_ctor_get(v_val_4885_, 1);
v___x_4888_ = l_ByteArray_isEmpty(v_data_4886_);
if (v___x_4888_ == 0)
{
lean_object* v___x_4889_; 
v___x_4889_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27(v_stream_4861_, v_val_4885_);
return v___x_4889_;
}
else
{
lean_object* v___x_4890_; lean_object* v___x_4891_; uint8_t v___x_4892_; 
v___x_4890_ = lean_array_get_size(v_extensions_4887_);
v___x_4891_ = lean_unsigned_to_nat(0u);
v___x_4892_ = lean_nat_dec_eq(v___x_4890_, v___x_4891_);
if (v___x_4892_ == 0)
{
lean_object* v___x_4893_; 
v___x_4893_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27(v_stream_4861_, v_val_4885_);
return v___x_4893_;
}
else
{
lean_object* v___x_4894_; 
lean_dec(v_val_4885_);
lean_dec_ref(v_stream_4861_);
v___x_4894_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_4894_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_send___lam__0___boxed(lean_object* v_stream_4895_, lean_object* v_x_4896_, lean_object* v___y_4897_){
_start:
{
lean_object* v_res_4898_; 
v_res_4898_ = l_Std_Http_Body_Stream_send___lam__0(v_stream_4895_, v_x_4896_);
return v_res_4898_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_send(lean_object* v_stream_4899_, lean_object* v_chunk_4900_, uint8_t v_incomplete_4901_){
_start:
{
lean_object* v___f_4903_; lean_object* v___x_4904_; uint8_t v___x_4905_; lean_object* v___x_4906_; lean_object* v___x_4907_; lean_object* v___x_4908_; lean_object* v___x_4909_; 
lean_inc_ref(v_stream_4899_);
v___f_4903_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_send___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4903_, 0, v_stream_4899_);
v___x_4904_ = lean_unsigned_to_nat(0u);
v___x_4905_ = 0;
v___x_4906_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend(v_stream_4899_, v_chunk_4900_, v_incomplete_4901_);
v___x_4907_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4907_, 0, v___x_4906_);
v___x_4908_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4908_, 0, v___x_4907_);
v___x_4909_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4904_, v___x_4905_, v___x_4908_, v___f_4903_);
return v___x_4909_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_send___boxed(lean_object* v_stream_4910_, lean_object* v_chunk_4911_, lean_object* v_incomplete_4912_, lean_object* v_a_4913_){
_start:
{
uint8_t v_incomplete_boxed_4914_; lean_object* v_res_4915_; 
v_incomplete_boxed_4914_ = lean_unbox(v_incomplete_4912_);
v_res_4915_ = l_Std_Http_Body_Stream_send(v_stream_4910_, v_chunk_4911_, v_incomplete_boxed_4914_);
return v_res_4915_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__0(lean_object* v_x_4920_){
_start:
{
if (lean_obj_tag(v_x_4920_) == 0)
{
lean_object* v_a_4922_; lean_object* v___x_4924_; uint8_t v_isShared_4925_; uint8_t v_isSharedCheck_4930_; 
v_a_4922_ = lean_ctor_get(v_x_4920_, 0);
v_isSharedCheck_4930_ = !lean_is_exclusive(v_x_4920_);
if (v_isSharedCheck_4930_ == 0)
{
v___x_4924_ = v_x_4920_;
v_isShared_4925_ = v_isSharedCheck_4930_;
goto v_resetjp_4923_;
}
else
{
lean_inc(v_a_4922_);
lean_dec(v_x_4920_);
v___x_4924_ = lean_box(0);
v_isShared_4925_ = v_isSharedCheck_4930_;
goto v_resetjp_4923_;
}
v_resetjp_4923_:
{
lean_object* v___x_4927_; 
if (v_isShared_4925_ == 0)
{
v___x_4927_ = v___x_4924_;
goto v_reusejp_4926_;
}
else
{
lean_object* v_reuseFailAlloc_4929_; 
v_reuseFailAlloc_4929_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4929_, 0, v_a_4922_);
v___x_4927_ = v_reuseFailAlloc_4929_;
goto v_reusejp_4926_;
}
v_reusejp_4926_:
{
lean_object* v___x_4928_; 
v___x_4928_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4928_, 0, v___x_4927_);
return v___x_4928_;
}
}
}
else
{
lean_object* v___x_4931_; 
lean_dec_ref_known(v_x_4920_, 1);
v___x_4931_ = ((lean_object*)(l_Std_Http_Body_Stream_offer___lam__0___closed__1));
return v___x_4931_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__0___boxed(lean_object* v_x_4932_, lean_object* v___y_4933_){
_start:
{
lean_object* v_res_4934_; 
v_res_4934_ = l_Std_Http_Body_Stream_offer___lam__0(v_x_4932_);
return v_res_4934_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__1(lean_object* v_____r_4935_, lean_object* v___y_4936_){
_start:
{
lean_object* v___x_4938_; 
v___x_4938_ = ((lean_object*)(l_Std_Http_Body_Stream_offer___lam__0___closed__1));
return v___x_4938_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__1___boxed(lean_object* v_____r_4939_, lean_object* v___y_4940_, lean_object* v___y_4941_){
_start:
{
lean_object* v_res_4942_; 
v_res_4942_ = l_Std_Http_Body_Stream_offer___lam__1(v_____r_4939_, v___y_4940_);
lean_dec(v___y_4940_);
return v_res_4942_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__3(lean_object* v_x_4943_){
_start:
{
if (lean_obj_tag(v_x_4943_) == 0)
{
lean_object* v_a_4945_; lean_object* v___x_4947_; uint8_t v_isShared_4948_; uint8_t v_isSharedCheck_4953_; 
v_a_4945_ = lean_ctor_get(v_x_4943_, 0);
v_isSharedCheck_4953_ = !lean_is_exclusive(v_x_4943_);
if (v_isSharedCheck_4953_ == 0)
{
v___x_4947_ = v_x_4943_;
v_isShared_4948_ = v_isSharedCheck_4953_;
goto v_resetjp_4946_;
}
else
{
lean_inc(v_a_4945_);
lean_dec(v_x_4943_);
v___x_4947_ = lean_box(0);
v_isShared_4948_ = v_isSharedCheck_4953_;
goto v_resetjp_4946_;
}
v_resetjp_4946_:
{
lean_object* v___x_4950_; 
if (v_isShared_4948_ == 0)
{
v___x_4950_ = v___x_4947_;
goto v_reusejp_4949_;
}
else
{
lean_object* v_reuseFailAlloc_4952_; 
v_reuseFailAlloc_4952_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4952_, 0, v_a_4945_);
v___x_4950_ = v_reuseFailAlloc_4952_;
goto v_reusejp_4949_;
}
v_reusejp_4949_:
{
lean_object* v___x_4951_; 
v___x_4951_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4951_, 0, v___x_4950_);
return v___x_4951_;
}
}
}
else
{
lean_object* v_a_4954_; lean_object* v___x_4956_; uint8_t v_isShared_4957_; uint8_t v_isSharedCheck_4970_; 
v_a_4954_ = lean_ctor_get(v_x_4943_, 0);
v_isSharedCheck_4970_ = !lean_is_exclusive(v_x_4943_);
if (v_isSharedCheck_4970_ == 0)
{
v___x_4956_ = v_x_4943_;
v_isShared_4957_ = v_isSharedCheck_4970_;
goto v_resetjp_4955_;
}
else
{
lean_inc(v_a_4954_);
lean_dec(v_x_4943_);
v___x_4956_ = lean_box(0);
v_isShared_4957_ = v_isSharedCheck_4970_;
goto v_resetjp_4955_;
}
v_resetjp_4955_:
{
if (lean_obj_tag(v_a_4954_) == 0)
{
lean_object* v___x_4958_; 
lean_del_object(v___x_4956_);
v___x_4958_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_4958_;
}
else
{
lean_object* v_val_4959_; lean_object* v___x_4961_; uint8_t v_isShared_4962_; uint8_t v_isSharedCheck_4969_; 
v_val_4959_ = lean_ctor_get(v_a_4954_, 0);
v_isSharedCheck_4969_ = !lean_is_exclusive(v_a_4954_);
if (v_isSharedCheck_4969_ == 0)
{
v___x_4961_ = v_a_4954_;
v_isShared_4962_ = v_isSharedCheck_4969_;
goto v_resetjp_4960_;
}
else
{
lean_inc(v_val_4959_);
lean_dec(v_a_4954_);
v___x_4961_ = lean_box(0);
v_isShared_4962_ = v_isSharedCheck_4969_;
goto v_resetjp_4960_;
}
v_resetjp_4960_:
{
lean_object* v___x_4964_; 
if (v_isShared_4957_ == 0)
{
lean_ctor_set_tag(v___x_4956_, 0);
lean_ctor_set(v___x_4956_, 0, v_val_4959_);
v___x_4964_ = v___x_4956_;
goto v_reusejp_4963_;
}
else
{
lean_object* v_reuseFailAlloc_4968_; 
v_reuseFailAlloc_4968_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4968_, 0, v_val_4959_);
v___x_4964_ = v_reuseFailAlloc_4968_;
goto v_reusejp_4963_;
}
v_reusejp_4963_:
{
lean_object* v___x_4966_; 
if (v_isShared_4962_ == 0)
{
lean_ctor_set_tag(v___x_4961_, 0);
lean_ctor_set(v___x_4961_, 0, v___x_4964_);
v___x_4966_ = v___x_4961_;
goto v_reusejp_4965_;
}
else
{
lean_object* v_reuseFailAlloc_4967_; 
v_reuseFailAlloc_4967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4967_, 0, v___x_4964_);
v___x_4966_ = v_reuseFailAlloc_4967_;
goto v_reusejp_4965_;
}
v_reusejp_4965_:
{
return v___x_4966_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__3___boxed(lean_object* v_x_4971_, lean_object* v___y_4972_){
_start:
{
lean_object* v_res_4973_; 
v_res_4973_ = l_Std_Http_Body_Stream_offer___lam__3(v_x_4971_);
return v_res_4973_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__2(lean_object* v___f_4974_, lean_object* v___y_4975_, lean_object* v_x_4976_){
_start:
{
if (lean_obj_tag(v_x_4976_) == 0)
{
lean_object* v_a_4978_; lean_object* v___x_4980_; uint8_t v_isShared_4981_; uint8_t v_isSharedCheck_4986_; 
lean_dec_ref(v___f_4974_);
v_a_4978_ = lean_ctor_get(v_x_4976_, 0);
v_isSharedCheck_4986_ = !lean_is_exclusive(v_x_4976_);
if (v_isSharedCheck_4986_ == 0)
{
v___x_4980_ = v_x_4976_;
v_isShared_4981_ = v_isSharedCheck_4986_;
goto v_resetjp_4979_;
}
else
{
lean_inc(v_a_4978_);
lean_dec(v_x_4976_);
v___x_4980_ = lean_box(0);
v_isShared_4981_ = v_isSharedCheck_4986_;
goto v_resetjp_4979_;
}
v_resetjp_4979_:
{
lean_object* v___x_4983_; 
if (v_isShared_4981_ == 0)
{
v___x_4983_ = v___x_4980_;
goto v_reusejp_4982_;
}
else
{
lean_object* v_reuseFailAlloc_4985_; 
v_reuseFailAlloc_4985_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4985_, 0, v_a_4978_);
v___x_4983_ = v_reuseFailAlloc_4985_;
goto v_reusejp_4982_;
}
v_reusejp_4982_:
{
lean_object* v___x_4984_; 
v___x_4984_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4984_, 0, v___x_4983_);
return v___x_4984_;
}
}
}
else
{
lean_object* v_a_4987_; lean_object* v___x_4988_; 
v_a_4987_ = lean_ctor_get(v_x_4976_, 0);
lean_inc(v_a_4987_);
lean_dec_ref_known(v_x_4976_, 1);
lean_inc(v___y_4975_);
v___x_4988_ = lean_apply_3(v___f_4974_, v_a_4987_, v___y_4975_, lean_box(0));
return v___x_4988_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__2___boxed(lean_object* v___f_4989_, lean_object* v___y_4990_, lean_object* v_x_4991_, lean_object* v___y_4992_){
_start:
{
lean_object* v_res_4993_; 
v_res_4993_ = l_Std_Http_Body_Stream_offer___lam__2(v___f_4989_, v___y_4990_, v_x_4991_);
lean_dec(v___y_4990_);
return v_res_4993_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__5(lean_object* v_toSend_5000_, lean_object* v_a_5001_, uint8_t v_closeAfter_5002_, lean_object* v___y_5003_, uint8_t v___y_5004_, lean_object* v___f_5005_, lean_object* v_x_5006_){
_start:
{
if (lean_obj_tag(v_x_5006_) == 0)
{
lean_object* v_a_5008_; lean_object* v___x_5010_; uint8_t v_isShared_5011_; uint8_t v_isSharedCheck_5016_; 
lean_dec_ref(v___f_5005_);
lean_dec(v_a_5001_);
lean_dec_ref(v_toSend_5000_);
v_a_5008_ = lean_ctor_get(v_x_5006_, 0);
v_isSharedCheck_5016_ = !lean_is_exclusive(v_x_5006_);
if (v_isSharedCheck_5016_ == 0)
{
v___x_5010_ = v_x_5006_;
v_isShared_5011_ = v_isSharedCheck_5016_;
goto v_resetjp_5009_;
}
else
{
lean_inc(v_a_5008_);
lean_dec(v_x_5006_);
v___x_5010_ = lean_box(0);
v_isShared_5011_ = v_isSharedCheck_5016_;
goto v_resetjp_5009_;
}
v_resetjp_5009_:
{
lean_object* v___x_5013_; 
if (v_isShared_5011_ == 0)
{
v___x_5013_ = v___x_5010_;
goto v_reusejp_5012_;
}
else
{
lean_object* v_reuseFailAlloc_5015_; 
v_reuseFailAlloc_5015_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5015_, 0, v_a_5008_);
v___x_5013_ = v_reuseFailAlloc_5015_;
goto v_reusejp_5012_;
}
v_reusejp_5012_:
{
lean_object* v___x_5014_; 
v___x_5014_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5014_, 0, v___x_5013_);
return v___x_5014_;
}
}
}
else
{
lean_object* v_a_5017_; lean_object* v_pendingProducer_5018_; 
v_a_5017_ = lean_ctor_get(v_x_5006_, 0);
lean_inc(v_a_5017_);
lean_dec_ref_known(v_x_5006_, 1);
v_pendingProducer_5018_ = lean_ctor_get(v_a_5017_, 0);
if (lean_obj_tag(v_pendingProducer_5018_) == 0)
{
lean_object* v_pendingConsumer_5019_; lean_object* v_interestWaiter_5020_; lean_object* v_closedWaiter_5021_; lean_object* v_ended_5022_; lean_object* v_knownSize_5023_; lean_object* v_pendingIncomplete_5024_; lean_object* v___x_5026_; uint8_t v_isShared_5027_; uint8_t v_isSharedCheck_5037_; 
v_pendingConsumer_5019_ = lean_ctor_get(v_a_5017_, 1);
v_interestWaiter_5020_ = lean_ctor_get(v_a_5017_, 2);
v_closedWaiter_5021_ = lean_ctor_get(v_a_5017_, 3);
v_ended_5022_ = lean_ctor_get(v_a_5017_, 4);
v_knownSize_5023_ = lean_ctor_get(v_a_5017_, 5);
v_pendingIncomplete_5024_ = lean_ctor_get(v_a_5017_, 6);
v_isSharedCheck_5037_ = !lean_is_exclusive(v_a_5017_);
if (v_isSharedCheck_5037_ == 0)
{
lean_object* v_unused_5038_; 
v_unused_5038_ = lean_ctor_get(v_a_5017_, 0);
lean_dec(v_unused_5038_);
v___x_5026_ = v_a_5017_;
v_isShared_5027_ = v_isSharedCheck_5037_;
goto v_resetjp_5025_;
}
else
{
lean_inc(v_pendingIncomplete_5024_);
lean_inc(v_knownSize_5023_);
lean_inc(v_ended_5022_);
lean_inc(v_closedWaiter_5021_);
lean_inc(v_interestWaiter_5020_);
lean_inc(v_pendingConsumer_5019_);
lean_dec(v_a_5017_);
v___x_5026_ = lean_box(0);
v_isShared_5027_ = v_isSharedCheck_5037_;
goto v_resetjp_5025_;
}
v_resetjp_5025_:
{
lean_object* v___x_5028_; lean_object* v___x_5029_; lean_object* v___x_5031_; 
v___x_5028_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5028_, 0, v_toSend_5000_);
lean_ctor_set(v___x_5028_, 1, v_a_5001_);
v___x_5029_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5029_, 0, v___x_5028_);
if (v_isShared_5027_ == 0)
{
lean_ctor_set(v___x_5026_, 0, v___x_5029_);
v___x_5031_ = v___x_5026_;
goto v_reusejp_5030_;
}
else
{
lean_object* v_reuseFailAlloc_5036_; 
v_reuseFailAlloc_5036_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_5036_, 0, v___x_5029_);
lean_ctor_set(v_reuseFailAlloc_5036_, 1, v_pendingConsumer_5019_);
lean_ctor_set(v_reuseFailAlloc_5036_, 2, v_interestWaiter_5020_);
lean_ctor_set(v_reuseFailAlloc_5036_, 3, v_closedWaiter_5021_);
lean_ctor_set(v_reuseFailAlloc_5036_, 4, v_ended_5022_);
lean_ctor_set(v_reuseFailAlloc_5036_, 5, v_knownSize_5023_);
lean_ctor_set(v_reuseFailAlloc_5036_, 6, v_pendingIncomplete_5024_);
v___x_5031_ = v_reuseFailAlloc_5036_;
goto v_reusejp_5030_;
}
v_reusejp_5030_:
{
lean_object* v___x_5032_; lean_object* v___x_5033_; lean_object* v___x_5034_; lean_object* v___x_5035_; 
lean_ctor_set_uint8(v___x_5031_, sizeof(void*)*7, v_closeAfter_5002_);
v___x_5032_ = lean_unsigned_to_nat(0u);
v___x_5033_ = lean_st_ref_swap(v___y_5003_, v___x_5031_);
lean_dec(v___x_5033_);
v___x_5034_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_5035_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5032_, v___y_5004_, v___x_5034_, v___f_5005_);
return v___x_5035_;
}
}
}
else
{
lean_object* v___x_5039_; 
lean_dec(v_a_5017_);
lean_dec_ref(v___f_5005_);
lean_dec(v_a_5001_);
lean_dec_ref(v_toSend_5000_);
v___x_5039_ = ((lean_object*)(l_Std_Http_Body_Stream_offer___lam__5___closed__2));
return v___x_5039_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__5___boxed(lean_object* v_toSend_5040_, lean_object* v_a_5041_, lean_object* v_closeAfter_5042_, lean_object* v___y_5043_, lean_object* v___y_5044_, lean_object* v___f_5045_, lean_object* v_x_5046_, lean_object* v___y_5047_){
_start:
{
uint8_t v_closeAfter_boxed_5048_; uint8_t v___y_8602__boxed_5049_; lean_object* v_res_5050_; 
v_closeAfter_boxed_5048_ = lean_unbox(v_closeAfter_5042_);
v___y_8602__boxed_5049_ = lean_unbox(v___y_5044_);
v_res_5050_ = l_Std_Http_Body_Stream_offer___lam__5(v_toSend_5040_, v_a_5041_, v_closeAfter_boxed_5048_, v___y_5043_, v___y_8602__boxed_5049_, v___f_5045_, v_x_5046_);
lean_dec(v___y_5043_);
return v_res_5050_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__4(lean_object* v_toSend_5051_, lean_object* v_a_5052_, uint8_t v_closeAfter_5053_, uint8_t v___y_5054_, lean_object* v___f_5055_, lean_object* v_____r_5056_, lean_object* v___y_5057_){
_start:
{
lean_object* v___x_5059_; lean_object* v___x_5060_; lean_object* v___f_5061_; lean_object* v___x_5062_; lean_object* v___x_5063_; lean_object* v___x_5064_; lean_object* v___x_5065_; lean_object* v___x_5066_; 
v___x_5059_ = lean_box(v_closeAfter_5053_);
v___x_5060_ = lean_box(v___y_5054_);
lean_inc(v___y_5057_);
v___f_5061_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__5___boxed), 8, 6);
lean_closure_set(v___f_5061_, 0, v_toSend_5051_);
lean_closure_set(v___f_5061_, 1, v_a_5052_);
lean_closure_set(v___f_5061_, 2, v___x_5059_);
lean_closure_set(v___f_5061_, 3, v___y_5057_);
lean_closure_set(v___f_5061_, 4, v___x_5060_);
lean_closure_set(v___f_5061_, 5, v___f_5055_);
v___x_5062_ = lean_unsigned_to_nat(0u);
v___x_5063_ = lean_st_ref_get(v___y_5057_);
v___x_5064_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5064_, 0, v___x_5063_);
v___x_5065_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5065_, 0, v___x_5064_);
v___x_5066_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5062_, v___y_5054_, v___x_5065_, v___f_5061_);
return v___x_5066_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__4___boxed(lean_object* v_toSend_5067_, lean_object* v_a_5068_, lean_object* v_closeAfter_5069_, lean_object* v___y_5070_, lean_object* v___f_5071_, lean_object* v_____r_5072_, lean_object* v___y_5073_, lean_object* v___y_5074_){
_start:
{
uint8_t v_closeAfter_boxed_5075_; uint8_t v___y_8676__boxed_5076_; lean_object* v_res_5077_; 
v_closeAfter_boxed_5075_ = lean_unbox(v_closeAfter_5069_);
v___y_8676__boxed_5076_ = lean_unbox(v___y_5070_);
v_res_5077_ = l_Std_Http_Body_Stream_offer___lam__4(v_toSend_5067_, v_a_5068_, v_closeAfter_boxed_5075_, v___y_8676__boxed_5076_, v___f_5071_, v_____r_5072_, v___y_5073_);
lean_dec(v___y_5073_);
return v_res_5077_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__6(uint8_t v_closeAfter_5078_, lean_object* v___f_5079_, lean_object* v___y_5080_, uint8_t v___y_5081_, lean_object* v___f_5082_, lean_object* v_x_5083_){
_start:
{
if (lean_obj_tag(v_x_5083_) == 0)
{
lean_object* v_a_5085_; lean_object* v___x_5087_; uint8_t v_isShared_5088_; uint8_t v_isSharedCheck_5093_; 
lean_dec_ref(v___f_5082_);
lean_dec_ref(v___f_5079_);
v_a_5085_ = lean_ctor_get(v_x_5083_, 0);
v_isSharedCheck_5093_ = !lean_is_exclusive(v_x_5083_);
if (v_isSharedCheck_5093_ == 0)
{
v___x_5087_ = v_x_5083_;
v_isShared_5088_ = v_isSharedCheck_5093_;
goto v_resetjp_5086_;
}
else
{
lean_inc(v_a_5085_);
lean_dec(v_x_5083_);
v___x_5087_ = lean_box(0);
v_isShared_5088_ = v_isSharedCheck_5093_;
goto v_resetjp_5086_;
}
v_resetjp_5086_:
{
lean_object* v___x_5090_; 
if (v_isShared_5088_ == 0)
{
v___x_5090_ = v___x_5087_;
goto v_reusejp_5089_;
}
else
{
lean_object* v_reuseFailAlloc_5092_; 
v_reuseFailAlloc_5092_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5092_, 0, v_a_5085_);
v___x_5090_ = v_reuseFailAlloc_5092_;
goto v_reusejp_5089_;
}
v_reusejp_5089_:
{
lean_object* v___x_5091_; 
v___x_5091_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5091_, 0, v___x_5090_);
return v___x_5091_;
}
}
}
else
{
lean_dec_ref_known(v_x_5083_, 1);
if (v_closeAfter_5078_ == 0)
{
lean_object* v___x_5094_; lean_object* v___x_5095_; 
lean_dec_ref(v___f_5082_);
v___x_5094_ = lean_box(0);
lean_inc(v___y_5080_);
v___x_5095_ = lean_apply_3(v___f_5079_, v___x_5094_, v___y_5080_, lean_box(0));
return v___x_5095_;
}
else
{
lean_object* v___x_5096_; lean_object* v___x_5097_; lean_object* v___x_5098_; lean_object* v___x_5099_; 
lean_dec_ref(v___f_5079_);
v___x_5096_ = lean_box(0);
v___x_5097_ = lean_unsigned_to_nat(0u);
v___x_5098_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3(v___x_5096_, v___y_5080_);
v___x_5099_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5097_, v___y_5081_, v___x_5098_, v___f_5082_);
return v___x_5099_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__6___boxed(lean_object* v_closeAfter_5100_, lean_object* v___f_5101_, lean_object* v___y_5102_, lean_object* v___y_5103_, lean_object* v___f_5104_, lean_object* v_x_5105_, lean_object* v___y_5106_){
_start:
{
uint8_t v_closeAfter_boxed_5107_; uint8_t v___y_8711__boxed_5108_; lean_object* v_res_5109_; 
v_closeAfter_boxed_5107_ = lean_unbox(v_closeAfter_5100_);
v___y_8711__boxed_5108_ = lean_unbox(v___y_5103_);
v_res_5109_ = l_Std_Http_Body_Stream_offer___lam__6(v_closeAfter_boxed_5107_, v___f_5101_, v___y_5102_, v___y_8711__boxed_5108_, v___f_5104_, v_x_5105_);
lean_dec(v___y_5102_);
return v_res_5109_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__7(lean_object* v___f_5110_, lean_object* v___y_5111_, lean_object* v_toSend_5112_, uint8_t v___y_5113_, lean_object* v___f_5114_, lean_object* v_x_5115_){
_start:
{
if (lean_obj_tag(v_x_5115_) == 0)
{
lean_object* v_a_5117_; lean_object* v___x_5119_; uint8_t v_isShared_5120_; uint8_t v_isSharedCheck_5125_; 
lean_dec_ref(v___f_5114_);
lean_dec_ref(v___f_5110_);
v_a_5117_ = lean_ctor_get(v_x_5115_, 0);
v_isSharedCheck_5125_ = !lean_is_exclusive(v_x_5115_);
if (v_isSharedCheck_5125_ == 0)
{
v___x_5119_ = v_x_5115_;
v_isShared_5120_ = v_isSharedCheck_5125_;
goto v_resetjp_5118_;
}
else
{
lean_inc(v_a_5117_);
lean_dec(v_x_5115_);
v___x_5119_ = lean_box(0);
v_isShared_5120_ = v_isSharedCheck_5125_;
goto v_resetjp_5118_;
}
v_resetjp_5118_:
{
lean_object* v___x_5122_; 
if (v_isShared_5120_ == 0)
{
v___x_5122_ = v___x_5119_;
goto v_reusejp_5121_;
}
else
{
lean_object* v_reuseFailAlloc_5124_; 
v_reuseFailAlloc_5124_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5124_, 0, v_a_5117_);
v___x_5122_ = v_reuseFailAlloc_5124_;
goto v_reusejp_5121_;
}
v_reusejp_5121_:
{
lean_object* v___x_5123_; 
v___x_5123_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5123_, 0, v___x_5122_);
return v___x_5123_;
}
}
}
else
{
lean_object* v_a_5126_; uint8_t v___x_5127_; 
v_a_5126_ = lean_ctor_get(v_x_5115_, 0);
lean_inc(v_a_5126_);
lean_dec_ref_known(v_x_5115_, 1);
v___x_5127_ = lean_unbox(v_a_5126_);
lean_dec(v_a_5126_);
if (v___x_5127_ == 0)
{
lean_object* v___x_5128_; lean_object* v___x_5129_; 
lean_dec_ref(v___f_5114_);
v___x_5128_ = lean_box(0);
lean_inc(v___y_5111_);
v___x_5129_ = lean_apply_3(v___f_5110_, v___x_5128_, v___y_5111_, lean_box(0));
return v___x_5129_;
}
else
{
lean_object* v___x_5130_; lean_object* v___x_5131_; lean_object* v_pendingProducer_5132_; lean_object* v_pendingConsumer_5133_; lean_object* v_interestWaiter_5134_; lean_object* v_closedWaiter_5135_; lean_object* v_ended_5136_; lean_object* v_knownSize_5137_; lean_object* v_pendingIncomplete_5138_; uint8_t v_closeAfterProducer_5139_; lean_object* v___x_5141_; uint8_t v_isShared_5142_; uint8_t v_isSharedCheck_5150_; 
lean_dec_ref(v___f_5110_);
v___x_5130_ = lean_unsigned_to_nat(0u);
v___x_5131_ = lean_st_ref_take(v___y_5111_);
v_pendingProducer_5132_ = lean_ctor_get(v___x_5131_, 0);
v_pendingConsumer_5133_ = lean_ctor_get(v___x_5131_, 1);
v_interestWaiter_5134_ = lean_ctor_get(v___x_5131_, 2);
v_closedWaiter_5135_ = lean_ctor_get(v___x_5131_, 3);
v_ended_5136_ = lean_ctor_get(v___x_5131_, 4);
v_knownSize_5137_ = lean_ctor_get(v___x_5131_, 5);
v_pendingIncomplete_5138_ = lean_ctor_get(v___x_5131_, 6);
v_closeAfterProducer_5139_ = lean_ctor_get_uint8(v___x_5131_, sizeof(void*)*7);
v_isSharedCheck_5150_ = !lean_is_exclusive(v___x_5131_);
if (v_isSharedCheck_5150_ == 0)
{
v___x_5141_ = v___x_5131_;
v_isShared_5142_ = v_isSharedCheck_5150_;
goto v_resetjp_5140_;
}
else
{
lean_inc(v_pendingIncomplete_5138_);
lean_inc(v_knownSize_5137_);
lean_inc(v_ended_5136_);
lean_inc(v_closedWaiter_5135_);
lean_inc(v_interestWaiter_5134_);
lean_inc(v_pendingConsumer_5133_);
lean_inc(v_pendingProducer_5132_);
lean_dec(v___x_5131_);
v___x_5141_ = lean_box(0);
v_isShared_5142_ = v_isSharedCheck_5150_;
goto v_resetjp_5140_;
}
v_resetjp_5140_:
{
lean_object* v___x_5143_; lean_object* v___x_5145_; 
v___x_5143_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize(v_knownSize_5137_, v_toSend_5112_);
if (v_isShared_5142_ == 0)
{
lean_ctor_set(v___x_5141_, 5, v___x_5143_);
v___x_5145_ = v___x_5141_;
goto v_reusejp_5144_;
}
else
{
lean_object* v_reuseFailAlloc_5149_; 
v_reuseFailAlloc_5149_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_5149_, 0, v_pendingProducer_5132_);
lean_ctor_set(v_reuseFailAlloc_5149_, 1, v_pendingConsumer_5133_);
lean_ctor_set(v_reuseFailAlloc_5149_, 2, v_interestWaiter_5134_);
lean_ctor_set(v_reuseFailAlloc_5149_, 3, v_closedWaiter_5135_);
lean_ctor_set(v_reuseFailAlloc_5149_, 4, v_ended_5136_);
lean_ctor_set(v_reuseFailAlloc_5149_, 5, v___x_5143_);
lean_ctor_set(v_reuseFailAlloc_5149_, 6, v_pendingIncomplete_5138_);
lean_ctor_set_uint8(v_reuseFailAlloc_5149_, sizeof(void*)*7, v_closeAfterProducer_5139_);
v___x_5145_ = v_reuseFailAlloc_5149_;
goto v_reusejp_5144_;
}
v_reusejp_5144_:
{
lean_object* v___x_5146_; lean_object* v___x_5147_; lean_object* v___x_5148_; 
v___x_5146_ = lean_st_ref_put(v___y_5111_, v___x_5145_);
v___x_5147_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_5148_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5130_, v___y_5113_, v___x_5147_, v___f_5114_);
return v___x_5148_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__7___boxed(lean_object* v___f_5151_, lean_object* v___y_5152_, lean_object* v_toSend_5153_, lean_object* v___y_5154_, lean_object* v___f_5155_, lean_object* v_x_5156_, lean_object* v___y_5157_){
_start:
{
uint8_t v___y_8763__boxed_5158_; lean_object* v_res_5159_; 
v___y_8763__boxed_5158_ = lean_unbox(v___y_5154_);
v_res_5159_ = l_Std_Http_Body_Stream_offer___lam__7(v___f_5151_, v___y_5152_, v_toSend_5153_, v___y_8763__boxed_5158_, v___f_5155_, v_x_5156_);
lean_dec_ref(v_toSend_5153_);
lean_dec(v___y_5152_);
return v_res_5159_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__8(lean_object* v_toSend_5160_, lean_object* v_val_5161_, uint8_t v___y_5162_, lean_object* v___f_5163_, lean_object* v_x_5164_){
_start:
{
if (lean_obj_tag(v_x_5164_) == 0)
{
lean_object* v_a_5166_; lean_object* v___x_5168_; uint8_t v_isShared_5169_; uint8_t v_isSharedCheck_5174_; 
lean_dec_ref(v___f_5163_);
lean_dec_ref(v_toSend_5160_);
v_a_5166_ = lean_ctor_get(v_x_5164_, 0);
v_isSharedCheck_5174_ = !lean_is_exclusive(v_x_5164_);
if (v_isSharedCheck_5174_ == 0)
{
v___x_5168_ = v_x_5164_;
v_isShared_5169_ = v_isSharedCheck_5174_;
goto v_resetjp_5167_;
}
else
{
lean_inc(v_a_5166_);
lean_dec(v_x_5164_);
v___x_5168_ = lean_box(0);
v_isShared_5169_ = v_isSharedCheck_5174_;
goto v_resetjp_5167_;
}
v_resetjp_5167_:
{
lean_object* v___x_5171_; 
if (v_isShared_5169_ == 0)
{
v___x_5171_ = v___x_5168_;
goto v_reusejp_5170_;
}
else
{
lean_object* v_reuseFailAlloc_5173_; 
v_reuseFailAlloc_5173_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5173_, 0, v_a_5166_);
v___x_5171_ = v_reuseFailAlloc_5173_;
goto v_reusejp_5170_;
}
v_reusejp_5170_:
{
lean_object* v___x_5172_; 
v___x_5172_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5172_, 0, v___x_5171_);
return v___x_5172_;
}
}
}
else
{
lean_object* v___x_5176_; uint8_t v_isShared_5177_; uint8_t v_isSharedCheck_5188_; 
v_isSharedCheck_5188_ = !lean_is_exclusive(v_x_5164_);
if (v_isSharedCheck_5188_ == 0)
{
lean_object* v_unused_5189_; 
v_unused_5189_ = lean_ctor_get(v_x_5164_, 0);
lean_dec(v_unused_5189_);
v___x_5176_ = v_x_5164_;
v_isShared_5177_ = v_isSharedCheck_5188_;
goto v_resetjp_5175_;
}
else
{
lean_dec(v_x_5164_);
v___x_5176_ = lean_box(0);
v_isShared_5177_ = v_isSharedCheck_5188_;
goto v_resetjp_5175_;
}
v_resetjp_5175_:
{
lean_object* v___x_5178_; lean_object* v___x_5180_; 
v___x_5178_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5178_, 0, v_toSend_5160_);
if (v_isShared_5177_ == 0)
{
lean_ctor_set(v___x_5176_, 0, v___x_5178_);
v___x_5180_ = v___x_5176_;
goto v_reusejp_5179_;
}
else
{
lean_object* v_reuseFailAlloc_5187_; 
v_reuseFailAlloc_5187_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5187_, 0, v___x_5178_);
v___x_5180_ = v_reuseFailAlloc_5187_;
goto v_reusejp_5179_;
}
v_reusejp_5179_:
{
lean_object* v___x_5181_; uint8_t v___x_5182_; lean_object* v___x_5183_; lean_object* v___x_5184_; lean_object* v___x_5185_; lean_object* v___x_5186_; 
v___x_5181_ = lean_unsigned_to_nat(0u);
v___x_5182_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve(v_val_5161_, v___x_5180_);
v___x_5183_ = lean_box(v___x_5182_);
v___x_5184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5184_, 0, v___x_5183_);
v___x_5185_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5185_, 0, v___x_5184_);
v___x_5186_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5181_, v___y_5162_, v___x_5185_, v___f_5163_);
return v___x_5186_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__8___boxed(lean_object* v_toSend_5190_, lean_object* v_val_5191_, lean_object* v___y_5192_, lean_object* v___f_5193_, lean_object* v_x_5194_, lean_object* v___y_5195_){
_start:
{
uint8_t v___y_8834__boxed_5196_; lean_object* v_res_5197_; 
v___y_8834__boxed_5196_ = lean_unbox(v___y_5192_);
v_res_5197_ = l_Std_Http_Body_Stream_offer___lam__8(v_toSend_5190_, v_val_5191_, v___y_8834__boxed_5196_, v___f_5193_, v_x_5194_);
lean_dec_ref(v_val_5191_);
return v_res_5197_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__9(lean_object* v_toSend_5204_, lean_object* v_a_5205_, uint8_t v_closeAfter_5206_, lean_object* v___f_5207_, lean_object* v___y_5208_, lean_object* v___f_5209_, lean_object* v___f_5210_, lean_object* v___f_5211_, lean_object* v___f_5212_, lean_object* v_x_5213_){
_start:
{
if (lean_obj_tag(v_x_5213_) == 0)
{
lean_object* v_a_5215_; lean_object* v___x_5217_; uint8_t v_isShared_5218_; uint8_t v_isSharedCheck_5223_; 
lean_dec_ref(v___f_5212_);
lean_dec_ref(v___f_5211_);
lean_dec_ref(v___f_5210_);
lean_dec_ref(v___f_5209_);
lean_dec_ref(v___f_5207_);
lean_dec(v_a_5205_);
lean_dec_ref(v_toSend_5204_);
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
lean_object* v_a_5224_; lean_object* v_pendingProducer_5225_; lean_object* v_pendingConsumer_5226_; lean_object* v_interestWaiter_5227_; lean_object* v_closedWaiter_5228_; lean_object* v_ended_5229_; lean_object* v_knownSize_5230_; lean_object* v_pendingIncomplete_5231_; uint8_t v_closeAfterProducer_5232_; lean_object* v___x_5234_; uint8_t v_isShared_5235_; uint8_t v_isSharedCheck_5272_; 
v_a_5224_ = lean_ctor_get(v_x_5213_, 0);
lean_inc(v_a_5224_);
lean_dec_ref_known(v_x_5213_, 1);
v_pendingProducer_5225_ = lean_ctor_get(v_a_5224_, 0);
v_pendingConsumer_5226_ = lean_ctor_get(v_a_5224_, 1);
v_interestWaiter_5227_ = lean_ctor_get(v_a_5224_, 2);
v_closedWaiter_5228_ = lean_ctor_get(v_a_5224_, 3);
v_ended_5229_ = lean_ctor_get(v_a_5224_, 4);
v_knownSize_5230_ = lean_ctor_get(v_a_5224_, 5);
v_pendingIncomplete_5231_ = lean_ctor_get(v_a_5224_, 6);
v_closeAfterProducer_5232_ = lean_ctor_get_uint8(v_a_5224_, sizeof(void*)*7);
v_isSharedCheck_5272_ = !lean_is_exclusive(v_a_5224_);
if (v_isSharedCheck_5272_ == 0)
{
v___x_5234_ = v_a_5224_;
v_isShared_5235_ = v_isSharedCheck_5272_;
goto v_resetjp_5233_;
}
else
{
lean_inc(v_pendingIncomplete_5231_);
lean_inc(v_knownSize_5230_);
lean_inc(v_ended_5229_);
lean_inc(v_closedWaiter_5228_);
lean_inc(v_interestWaiter_5227_);
lean_inc(v_pendingConsumer_5226_);
lean_inc(v_pendingProducer_5225_);
lean_dec(v_a_5224_);
v___x_5234_ = lean_box(0);
v_isShared_5235_ = v_isSharedCheck_5272_;
goto v_resetjp_5233_;
}
v_resetjp_5233_:
{
uint8_t v___y_5237_; 
if (lean_obj_tag(v_ended_5229_) == 0)
{
lean_object* v_data_5259_; lean_object* v_extensions_5260_; uint8_t v___x_5261_; 
v_data_5259_ = lean_ctor_get(v_toSend_5204_, 0);
v_extensions_5260_ = lean_ctor_get(v_toSend_5204_, 1);
v___x_5261_ = l_ByteArray_isEmpty(v_data_5259_);
if (v___x_5261_ == 0)
{
lean_dec_ref(v___f_5212_);
lean_dec_ref(v___f_5211_);
v___y_5237_ = v___x_5261_;
goto v___jp_5236_;
}
else
{
lean_object* v___x_5262_; lean_object* v___x_5263_; uint8_t v___x_5264_; 
v___x_5262_ = lean_array_get_size(v_extensions_5260_);
v___x_5263_ = lean_unsigned_to_nat(0u);
v___x_5264_ = lean_nat_dec_eq(v___x_5262_, v___x_5263_);
if (v___x_5264_ == 0)
{
lean_dec_ref(v___f_5212_);
lean_dec_ref(v___f_5211_);
v___y_5237_ = v___x_5264_;
goto v___jp_5236_;
}
else
{
lean_del_object(v___x_5234_);
lean_dec(v_pendingIncomplete_5231_);
lean_dec(v_knownSize_5230_);
lean_dec(v_closedWaiter_5228_);
lean_dec(v_interestWaiter_5227_);
lean_dec(v_pendingConsumer_5226_);
lean_dec(v_pendingProducer_5225_);
lean_dec_ref(v___f_5210_);
lean_dec_ref(v___f_5209_);
lean_dec_ref(v___f_5207_);
lean_dec(v_a_5205_);
lean_dec_ref(v_toSend_5204_);
if (v_closeAfter_5206_ == 0)
{
lean_object* v___x_5265_; lean_object* v___x_5266_; 
lean_dec_ref(v___f_5212_);
v___x_5265_ = lean_box(0);
lean_inc(v___y_5208_);
v___x_5266_ = lean_apply_3(v___f_5211_, v___x_5265_, v___y_5208_, lean_box(0));
return v___x_5266_;
}
else
{
uint8_t v___x_5267_; lean_object* v___x_5268_; lean_object* v___x_5269_; lean_object* v___x_5270_; 
lean_dec_ref(v___f_5211_);
v___x_5267_ = 0;
v___x_5268_ = lean_box(0);
v___x_5269_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3(v___x_5268_, v___y_5208_);
v___x_5270_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5263_, v___x_5267_, v___x_5269_, v___f_5212_);
return v___x_5270_;
}
}
}
}
else
{
lean_object* v___x_5271_; 
lean_dec_ref_known(v_ended_5229_, 1);
lean_del_object(v___x_5234_);
lean_dec(v_pendingIncomplete_5231_);
lean_dec(v_knownSize_5230_);
lean_dec(v_closedWaiter_5228_);
lean_dec(v_interestWaiter_5227_);
lean_dec(v_pendingConsumer_5226_);
lean_dec(v_pendingProducer_5225_);
lean_dec_ref(v___f_5212_);
lean_dec_ref(v___f_5211_);
lean_dec_ref(v___f_5210_);
lean_dec_ref(v___f_5209_);
lean_dec_ref(v___f_5207_);
lean_dec(v_a_5205_);
lean_dec_ref(v_toSend_5204_);
v___x_5271_ = ((lean_object*)(l_Std_Http_Body_Stream_offer___lam__9___closed__2));
return v___x_5271_;
}
v___jp_5236_:
{
lean_object* v___x_5238_; lean_object* v___x_5239_; lean_object* v___f_5240_; 
v___x_5238_ = lean_box(v_closeAfter_5206_);
v___x_5239_ = lean_box(v___y_5237_);
lean_inc_ref(v___f_5207_);
lean_inc(v_a_5205_);
lean_inc_ref(v_toSend_5204_);
v___f_5240_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__4___boxed), 8, 5);
lean_closure_set(v___f_5240_, 0, v_toSend_5204_);
lean_closure_set(v___f_5240_, 1, v_a_5205_);
lean_closure_set(v___f_5240_, 2, v___x_5238_);
lean_closure_set(v___f_5240_, 3, v___x_5239_);
lean_closure_set(v___f_5240_, 4, v___f_5207_);
if (lean_obj_tag(v_pendingConsumer_5226_) == 0)
{
lean_object* v___x_5241_; lean_object* v___x_5242_; 
lean_dec_ref(v___f_5240_);
lean_del_object(v___x_5234_);
lean_dec(v_pendingIncomplete_5231_);
lean_dec(v_knownSize_5230_);
lean_dec(v_ended_5229_);
lean_dec(v_closedWaiter_5228_);
lean_dec(v_interestWaiter_5227_);
lean_dec(v_pendingProducer_5225_);
lean_dec_ref(v___f_5210_);
lean_dec_ref(v___f_5209_);
v___x_5241_ = lean_box(0);
v___x_5242_ = l_Std_Http_Body_Stream_offer___lam__4(v_toSend_5204_, v_a_5205_, v_closeAfter_5206_, v___y_5237_, v___f_5207_, v___x_5241_, v___y_5208_);
return v___x_5242_;
}
else
{
lean_object* v_val_5243_; lean_object* v___x_5244_; lean_object* v___x_5245_; lean_object* v___f_5246_; lean_object* v___x_5247_; lean_object* v___f_5248_; lean_object* v___x_5249_; lean_object* v___f_5250_; lean_object* v___x_5251_; lean_object* v___x_5253_; 
lean_dec_ref(v___f_5207_);
lean_dec(v_a_5205_);
v_val_5243_ = lean_ctor_get(v_pendingConsumer_5226_, 0);
lean_inc(v_val_5243_);
lean_dec_ref_known(v_pendingConsumer_5226_, 1);
v___x_5244_ = lean_box(v_closeAfter_5206_);
v___x_5245_ = lean_box(v___y_5237_);
lean_inc_n(v___y_5208_, 2);
v___f_5246_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__6___boxed), 7, 5);
lean_closure_set(v___f_5246_, 0, v___x_5244_);
lean_closure_set(v___f_5246_, 1, v___f_5209_);
lean_closure_set(v___f_5246_, 2, v___y_5208_);
lean_closure_set(v___f_5246_, 3, v___x_5245_);
lean_closure_set(v___f_5246_, 4, v___f_5210_);
v___x_5247_ = lean_box(v___y_5237_);
lean_inc_ref(v_toSend_5204_);
v___f_5248_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__7___boxed), 7, 5);
lean_closure_set(v___f_5248_, 0, v___f_5240_);
lean_closure_set(v___f_5248_, 1, v___y_5208_);
lean_closure_set(v___f_5248_, 2, v_toSend_5204_);
lean_closure_set(v___f_5248_, 3, v___x_5247_);
lean_closure_set(v___f_5248_, 4, v___f_5246_);
v___x_5249_ = lean_box(v___y_5237_);
v___f_5250_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__8___boxed), 6, 4);
lean_closure_set(v___f_5250_, 0, v_toSend_5204_);
lean_closure_set(v___f_5250_, 1, v_val_5243_);
lean_closure_set(v___f_5250_, 2, v___x_5249_);
lean_closure_set(v___f_5250_, 3, v___f_5248_);
v___x_5251_ = lean_box(0);
if (v_isShared_5235_ == 0)
{
lean_ctor_set(v___x_5234_, 1, v___x_5251_);
v___x_5253_ = v___x_5234_;
goto v_reusejp_5252_;
}
else
{
lean_object* v_reuseFailAlloc_5258_; 
v_reuseFailAlloc_5258_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_5258_, 0, v_pendingProducer_5225_);
lean_ctor_set(v_reuseFailAlloc_5258_, 1, v___x_5251_);
lean_ctor_set(v_reuseFailAlloc_5258_, 2, v_interestWaiter_5227_);
lean_ctor_set(v_reuseFailAlloc_5258_, 3, v_closedWaiter_5228_);
lean_ctor_set(v_reuseFailAlloc_5258_, 4, v_ended_5229_);
lean_ctor_set(v_reuseFailAlloc_5258_, 5, v_knownSize_5230_);
lean_ctor_set(v_reuseFailAlloc_5258_, 6, v_pendingIncomplete_5231_);
lean_ctor_set_uint8(v_reuseFailAlloc_5258_, sizeof(void*)*7, v_closeAfterProducer_5232_);
v___x_5253_ = v_reuseFailAlloc_5258_;
goto v_reusejp_5252_;
}
v_reusejp_5252_:
{
lean_object* v___x_5254_; lean_object* v___x_5255_; lean_object* v___x_5256_; lean_object* v___x_5257_; 
v___x_5254_ = lean_unsigned_to_nat(0u);
v___x_5255_ = lean_st_ref_swap(v___y_5208_, v___x_5253_);
lean_dec(v___x_5255_);
v___x_5256_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_5257_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5254_, v___y_5237_, v___x_5256_, v___f_5250_);
return v___x_5257_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__9___boxed(lean_object* v_toSend_5273_, lean_object* v_a_5274_, lean_object* v_closeAfter_5275_, lean_object* v___f_5276_, lean_object* v___y_5277_, lean_object* v___f_5278_, lean_object* v___f_5279_, lean_object* v___f_5280_, lean_object* v___f_5281_, lean_object* v_x_5282_, lean_object* v___y_5283_){
_start:
{
uint8_t v_closeAfter_boxed_5284_; lean_object* v_res_5285_; 
v_closeAfter_boxed_5284_ = lean_unbox(v_closeAfter_5275_);
v_res_5285_ = l_Std_Http_Body_Stream_offer___lam__9(v_toSend_5273_, v_a_5274_, v_closeAfter_boxed_5284_, v___f_5276_, v___y_5277_, v___f_5278_, v___f_5279_, v___f_5280_, v___f_5281_, v_x_5282_);
lean_dec(v___y_5277_);
return v_res_5285_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__10(lean_object* v___y_5286_, lean_object* v___f_5287_, lean_object* v_x_5288_){
_start:
{
if (lean_obj_tag(v_x_5288_) == 0)
{
lean_object* v_a_5290_; lean_object* v___x_5292_; uint8_t v_isShared_5293_; uint8_t v_isSharedCheck_5298_; 
lean_dec_ref(v___f_5287_);
v_a_5290_ = lean_ctor_get(v_x_5288_, 0);
v_isSharedCheck_5298_ = !lean_is_exclusive(v_x_5288_);
if (v_isSharedCheck_5298_ == 0)
{
v___x_5292_ = v_x_5288_;
v_isShared_5293_ = v_isSharedCheck_5298_;
goto v_resetjp_5291_;
}
else
{
lean_inc(v_a_5290_);
lean_dec(v_x_5288_);
v___x_5292_ = lean_box(0);
v_isShared_5293_ = v_isSharedCheck_5298_;
goto v_resetjp_5291_;
}
v_resetjp_5291_:
{
lean_object* v___x_5295_; 
if (v_isShared_5293_ == 0)
{
v___x_5295_ = v___x_5292_;
goto v_reusejp_5294_;
}
else
{
lean_object* v_reuseFailAlloc_5297_; 
v_reuseFailAlloc_5297_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5297_, 0, v_a_5290_);
v___x_5295_ = v_reuseFailAlloc_5297_;
goto v_reusejp_5294_;
}
v_reusejp_5294_:
{
lean_object* v___x_5296_; 
v___x_5296_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5296_, 0, v___x_5295_);
return v___x_5296_;
}
}
}
else
{
lean_object* v___x_5300_; uint8_t v_isShared_5301_; uint8_t v_isSharedCheck_5310_; 
v_isSharedCheck_5310_ = !lean_is_exclusive(v_x_5288_);
if (v_isSharedCheck_5310_ == 0)
{
lean_object* v_unused_5311_; 
v_unused_5311_ = lean_ctor_get(v_x_5288_, 0);
lean_dec(v_unused_5311_);
v___x_5300_ = v_x_5288_;
v_isShared_5301_ = v_isSharedCheck_5310_;
goto v_resetjp_5299_;
}
else
{
lean_dec(v_x_5288_);
v___x_5300_ = lean_box(0);
v_isShared_5301_ = v_isSharedCheck_5310_;
goto v_resetjp_5299_;
}
v_resetjp_5299_:
{
lean_object* v___x_5302_; uint8_t v___x_5303_; lean_object* v___x_5304_; lean_object* v___x_5306_; 
v___x_5302_ = lean_unsigned_to_nat(0u);
v___x_5303_ = 0;
v___x_5304_ = lean_st_ref_get(v___y_5286_);
if (v_isShared_5301_ == 0)
{
lean_ctor_set(v___x_5300_, 0, v___x_5304_);
v___x_5306_ = v___x_5300_;
goto v_reusejp_5305_;
}
else
{
lean_object* v_reuseFailAlloc_5309_; 
v_reuseFailAlloc_5309_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5309_, 0, v___x_5304_);
v___x_5306_ = v_reuseFailAlloc_5309_;
goto v_reusejp_5305_;
}
v_reusejp_5305_:
{
lean_object* v___x_5307_; lean_object* v___x_5308_; 
v___x_5307_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5307_, 0, v___x_5306_);
v___x_5308_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5302_, v___x_5303_, v___x_5307_, v___f_5287_);
return v___x_5308_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__10___boxed(lean_object* v___y_5312_, lean_object* v___f_5313_, lean_object* v_x_5314_, lean_object* v___y_5315_){
_start:
{
lean_object* v_res_5316_; 
v_res_5316_ = l_Std_Http_Body_Stream_offer___lam__10(v___y_5312_, v___f_5313_, v_x_5314_);
lean_dec(v___y_5312_);
return v_res_5316_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__11(lean_object* v___f_5317_, lean_object* v___f_5318_, lean_object* v_toSend_5319_, lean_object* v_a_5320_, uint8_t v_closeAfter_5321_, lean_object* v___f_5322_, lean_object* v___y_5323_){
_start:
{
lean_object* v___f_5325_; lean_object* v___f_5326_; lean_object* v___x_5327_; lean_object* v___f_5328_; lean_object* v___f_5329_; lean_object* v___x_5330_; uint8_t v___x_5331_; lean_object* v___x_5332_; lean_object* v___x_5333_; 
lean_inc_n(v___y_5323_, 4);
lean_inc_ref(v___f_5317_);
v___f_5325_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__2___boxed), 4, 2);
lean_closure_set(v___f_5325_, 0, v___f_5317_);
lean_closure_set(v___f_5325_, 1, v___y_5323_);
lean_inc_ref(v___f_5318_);
v___f_5326_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__2___boxed), 4, 2);
lean_closure_set(v___f_5326_, 0, v___f_5318_);
lean_closure_set(v___f_5326_, 1, v___y_5323_);
v___x_5327_ = lean_box(v_closeAfter_5321_);
v___f_5328_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__9___boxed), 11, 9);
lean_closure_set(v___f_5328_, 0, v_toSend_5319_);
lean_closure_set(v___f_5328_, 1, v_a_5320_);
lean_closure_set(v___f_5328_, 2, v___x_5327_);
lean_closure_set(v___f_5328_, 3, v___f_5322_);
lean_closure_set(v___f_5328_, 4, v___y_5323_);
lean_closure_set(v___f_5328_, 5, v___f_5318_);
lean_closure_set(v___f_5328_, 6, v___f_5326_);
lean_closure_set(v___f_5328_, 7, v___f_5317_);
lean_closure_set(v___f_5328_, 8, v___f_5325_);
v___f_5329_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__10___boxed), 4, 2);
lean_closure_set(v___f_5329_, 0, v___y_5323_);
lean_closure_set(v___f_5329_, 1, v___f_5328_);
v___x_5330_ = lean_unsigned_to_nat(0u);
v___x_5331_ = 0;
v___x_5332_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_5323_);
v___x_5333_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5330_, v___x_5331_, v___x_5332_, v___f_5329_);
return v___x_5333_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__11___boxed(lean_object* v___f_5334_, lean_object* v___f_5335_, lean_object* v_toSend_5336_, lean_object* v_a_5337_, lean_object* v_closeAfter_5338_, lean_object* v___f_5339_, lean_object* v___y_5340_, lean_object* v___y_5341_){
_start:
{
uint8_t v_closeAfter_boxed_5342_; lean_object* v_res_5343_; 
v_closeAfter_boxed_5342_ = lean_unbox(v_closeAfter_5338_);
v_res_5343_ = l_Std_Http_Body_Stream_offer___lam__11(v___f_5334_, v___f_5335_, v_toSend_5336_, v_a_5337_, v_closeAfter_boxed_5342_, v___f_5339_, v___y_5340_);
lean_dec(v___y_5340_);
return v_res_5343_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__12(lean_object* v___f_5344_, lean_object* v___f_5345_, lean_object* v_toSend_5346_, uint8_t v_closeAfter_5347_, lean_object* v___f_5348_, lean_object* v_stream_5349_, lean_object* v___f_5350_, lean_object* v_x_5351_){
_start:
{
if (lean_obj_tag(v_x_5351_) == 0)
{
lean_object* v_a_5353_; lean_object* v___x_5355_; uint8_t v_isShared_5356_; uint8_t v_isSharedCheck_5361_; 
lean_dec_ref(v___f_5350_);
lean_dec_ref(v_stream_5349_);
lean_dec_ref(v___f_5348_);
lean_dec_ref(v_toSend_5346_);
lean_dec_ref(v___f_5345_);
lean_dec_ref(v___f_5344_);
v_a_5353_ = lean_ctor_get(v_x_5351_, 0);
v_isSharedCheck_5361_ = !lean_is_exclusive(v_x_5351_);
if (v_isSharedCheck_5361_ == 0)
{
v___x_5355_ = v_x_5351_;
v_isShared_5356_ = v_isSharedCheck_5361_;
goto v_resetjp_5354_;
}
else
{
lean_inc(v_a_5353_);
lean_dec(v_x_5351_);
v___x_5355_ = lean_box(0);
v_isShared_5356_ = v_isSharedCheck_5361_;
goto v_resetjp_5354_;
}
v_resetjp_5354_:
{
lean_object* v___x_5358_; 
if (v_isShared_5356_ == 0)
{
v___x_5358_ = v___x_5355_;
goto v_reusejp_5357_;
}
else
{
lean_object* v_reuseFailAlloc_5360_; 
v_reuseFailAlloc_5360_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5360_, 0, v_a_5353_);
v___x_5358_ = v_reuseFailAlloc_5360_;
goto v_reusejp_5357_;
}
v_reusejp_5357_:
{
lean_object* v___x_5359_; 
v___x_5359_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5359_, 0, v___x_5358_);
return v___x_5359_;
}
}
}
else
{
lean_object* v_a_5362_; lean_object* v___x_5363_; lean_object* v___f_5364_; lean_object* v___x_5365_; uint8_t v___x_5366_; lean_object* v___x_5367_; lean_object* v___x_5368_; 
v_a_5362_ = lean_ctor_get(v_x_5351_, 0);
lean_inc(v_a_5362_);
lean_dec_ref_known(v_x_5351_, 1);
v___x_5363_ = lean_box(v_closeAfter_5347_);
v___f_5364_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__11___boxed), 8, 6);
lean_closure_set(v___f_5364_, 0, v___f_5344_);
lean_closure_set(v___f_5364_, 1, v___f_5345_);
lean_closure_set(v___f_5364_, 2, v_toSend_5346_);
lean_closure_set(v___f_5364_, 3, v_a_5362_);
lean_closure_set(v___f_5364_, 4, v___x_5363_);
lean_closure_set(v___f_5364_, 5, v___f_5348_);
v___x_5365_ = lean_unsigned_to_nat(0u);
v___x_5366_ = 0;
v___x_5367_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_5349_, v___f_5364_);
v___x_5368_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5365_, v___x_5366_, v___x_5367_, v___f_5350_);
return v___x_5368_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__12___boxed(lean_object* v___f_5369_, lean_object* v___f_5370_, lean_object* v_toSend_5371_, lean_object* v_closeAfter_5372_, lean_object* v___f_5373_, lean_object* v_stream_5374_, lean_object* v___f_5375_, lean_object* v_x_5376_, lean_object* v___y_5377_){
_start:
{
uint8_t v_closeAfter_boxed_5378_; lean_object* v_res_5379_; 
v_closeAfter_boxed_5378_ = lean_unbox(v_closeAfter_5372_);
v_res_5379_ = l_Std_Http_Body_Stream_offer___lam__12(v___f_5369_, v___f_5370_, v_toSend_5371_, v_closeAfter_boxed_5378_, v___f_5373_, v_stream_5374_, v___f_5375_, v_x_5376_);
return v_res_5379_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__13(lean_object* v___f_5380_, lean_object* v___f_5381_, uint8_t v_closeAfter_5382_, lean_object* v___f_5383_, lean_object* v_stream_5384_, lean_object* v___f_5385_, lean_object* v_toSend_5386_){
_start:
{
lean_object* v___x_5388_; lean_object* v___f_5389_; lean_object* v___x_5390_; uint8_t v___x_5391_; lean_object* v___x_5392_; lean_object* v___x_5393_; lean_object* v___x_5394_; lean_object* v___x_5395_; 
v___x_5388_ = lean_box(v_closeAfter_5382_);
v___f_5389_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__12___boxed), 9, 7);
lean_closure_set(v___f_5389_, 0, v___f_5380_);
lean_closure_set(v___f_5389_, 1, v___f_5381_);
lean_closure_set(v___f_5389_, 2, v_toSend_5386_);
lean_closure_set(v___f_5389_, 3, v___x_5388_);
lean_closure_set(v___f_5389_, 4, v___f_5383_);
lean_closure_set(v___f_5389_, 5, v_stream_5384_);
lean_closure_set(v___f_5389_, 6, v___f_5385_);
v___x_5390_ = lean_unsigned_to_nat(0u);
v___x_5391_ = 0;
v___x_5392_ = lean_io_promise_new();
v___x_5393_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5393_, 0, v___x_5392_);
v___x_5394_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5394_, 0, v___x_5393_);
v___x_5395_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5390_, v___x_5391_, v___x_5394_, v___f_5389_);
return v___x_5395_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__13___boxed(lean_object* v___f_5396_, lean_object* v___f_5397_, lean_object* v_closeAfter_5398_, lean_object* v___f_5399_, lean_object* v_stream_5400_, lean_object* v___f_5401_, lean_object* v_toSend_5402_, lean_object* v___y_5403_){
_start:
{
uint8_t v_closeAfter_boxed_5404_; lean_object* v_res_5405_; 
v_closeAfter_boxed_5404_ = lean_unbox(v_closeAfter_5398_);
v_res_5405_ = l_Std_Http_Body_Stream_offer___lam__13(v___f_5396_, v___f_5397_, v_closeAfter_boxed_5404_, v___f_5399_, v_stream_5400_, v___f_5401_, v_toSend_5402_);
return v_res_5405_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__14(lean_object* v___f_5406_, lean_object* v_x_5407_){
_start:
{
if (lean_obj_tag(v_x_5407_) == 0)
{
lean_object* v_a_5409_; lean_object* v___x_5411_; uint8_t v_isShared_5412_; uint8_t v_isSharedCheck_5417_; 
lean_dec_ref(v___f_5406_);
v_a_5409_ = lean_ctor_get(v_x_5407_, 0);
v_isSharedCheck_5417_ = !lean_is_exclusive(v_x_5407_);
if (v_isSharedCheck_5417_ == 0)
{
v___x_5411_ = v_x_5407_;
v_isShared_5412_ = v_isSharedCheck_5417_;
goto v_resetjp_5410_;
}
else
{
lean_inc(v_a_5409_);
lean_dec(v_x_5407_);
v___x_5411_ = lean_box(0);
v_isShared_5412_ = v_isSharedCheck_5417_;
goto v_resetjp_5410_;
}
v_resetjp_5410_:
{
lean_object* v___x_5414_; 
if (v_isShared_5412_ == 0)
{
v___x_5414_ = v___x_5411_;
goto v_reusejp_5413_;
}
else
{
lean_object* v_reuseFailAlloc_5416_; 
v_reuseFailAlloc_5416_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5416_, 0, v_a_5409_);
v___x_5414_ = v_reuseFailAlloc_5416_;
goto v_reusejp_5413_;
}
v_reusejp_5413_:
{
lean_object* v___x_5415_; 
v___x_5415_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5415_, 0, v___x_5414_);
return v___x_5415_;
}
}
}
else
{
lean_object* v_a_5418_; lean_object* v___x_5419_; 
v_a_5418_ = lean_ctor_get(v_x_5407_, 0);
lean_inc(v_a_5418_);
lean_dec_ref_known(v_x_5407_, 1);
v___x_5419_ = lean_apply_2(v___f_5406_, v_a_5418_, lean_box(0));
return v___x_5419_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__14___boxed(lean_object* v___f_5420_, lean_object* v_x_5421_, lean_object* v___y_5422_){
_start:
{
lean_object* v_res_5423_; 
v_res_5423_ = l_Std_Http_Body_Stream_offer___lam__14(v___f_5420_, v_x_5421_);
return v_res_5423_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__16(lean_object* v___f_5424_, lean_object* v___f_5425_, lean_object* v_x_5426_){
_start:
{
if (lean_obj_tag(v_x_5426_) == 0)
{
lean_object* v_a_5428_; lean_object* v___x_5430_; uint8_t v_isShared_5431_; uint8_t v_isSharedCheck_5436_; 
lean_dec_ref(v___f_5425_);
lean_dec_ref(v___f_5424_);
v_a_5428_ = lean_ctor_get(v_x_5426_, 0);
v_isSharedCheck_5436_ = !lean_is_exclusive(v_x_5426_);
if (v_isSharedCheck_5436_ == 0)
{
v___x_5430_ = v_x_5426_;
v_isShared_5431_ = v_isSharedCheck_5436_;
goto v_resetjp_5429_;
}
else
{
lean_inc(v_a_5428_);
lean_dec(v_x_5426_);
v___x_5430_ = lean_box(0);
v_isShared_5431_ = v_isSharedCheck_5436_;
goto v_resetjp_5429_;
}
v_resetjp_5429_:
{
lean_object* v___x_5433_; 
if (v_isShared_5431_ == 0)
{
v___x_5433_ = v___x_5430_;
goto v_reusejp_5432_;
}
else
{
lean_object* v_reuseFailAlloc_5435_; 
v_reuseFailAlloc_5435_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5435_, 0, v_a_5428_);
v___x_5433_ = v_reuseFailAlloc_5435_;
goto v_reusejp_5432_;
}
v_reusejp_5432_:
{
lean_object* v___x_5434_; 
v___x_5434_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5434_, 0, v___x_5433_);
return v___x_5434_;
}
}
}
else
{
lean_object* v_a_5437_; 
v_a_5437_ = lean_ctor_get(v_x_5426_, 0);
lean_inc(v_a_5437_);
lean_dec_ref_known(v_x_5426_, 1);
if (lean_obj_tag(v_a_5437_) == 0)
{
lean_object* v_a_5438_; lean_object* v___x_5440_; uint8_t v_isShared_5441_; uint8_t v_isSharedCheck_5449_; 
lean_dec_ref(v___f_5425_);
v_a_5438_ = lean_ctor_get(v_a_5437_, 0);
v_isSharedCheck_5449_ = !lean_is_exclusive(v_a_5437_);
if (v_isSharedCheck_5449_ == 0)
{
v___x_5440_ = v_a_5437_;
v_isShared_5441_ = v_isSharedCheck_5449_;
goto v_resetjp_5439_;
}
else
{
lean_inc(v_a_5438_);
lean_dec(v_a_5437_);
v___x_5440_ = lean_box(0);
v_isShared_5441_ = v_isSharedCheck_5449_;
goto v_resetjp_5439_;
}
v_resetjp_5439_:
{
lean_object* v___x_5442_; uint8_t v___x_5443_; lean_object* v___x_5445_; 
v___x_5442_ = lean_unsigned_to_nat(0u);
v___x_5443_ = 0;
if (v_isShared_5441_ == 0)
{
v___x_5445_ = v___x_5440_;
goto v_reusejp_5444_;
}
else
{
lean_object* v_reuseFailAlloc_5448_; 
v_reuseFailAlloc_5448_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5448_, 0, v_a_5438_);
v___x_5445_ = v_reuseFailAlloc_5448_;
goto v_reusejp_5444_;
}
v_reusejp_5444_:
{
lean_object* v___x_5446_; lean_object* v___x_5447_; 
v___x_5446_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5446_, 0, v___x_5445_);
v___x_5447_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5442_, v___x_5443_, v___x_5446_, v___f_5424_);
return v___x_5447_;
}
}
}
else
{
lean_object* v_a_5450_; lean_object* v___x_5452_; uint8_t v_isShared_5453_; uint8_t v_isSharedCheck_5469_; 
lean_dec_ref(v___f_5424_);
v_a_5450_ = lean_ctor_get(v_a_5437_, 0);
v_isSharedCheck_5469_ = !lean_is_exclusive(v_a_5437_);
if (v_isSharedCheck_5469_ == 0)
{
v___x_5452_ = v_a_5437_;
v_isShared_5453_ = v_isSharedCheck_5469_;
goto v_resetjp_5451_;
}
else
{
lean_inc(v_a_5450_);
lean_dec(v_a_5437_);
v___x_5452_ = lean_box(0);
v_isShared_5453_ = v_isSharedCheck_5469_;
goto v_resetjp_5451_;
}
v_resetjp_5451_:
{
if (lean_obj_tag(v_a_5450_) == 0)
{
lean_object* v___x_5454_; 
lean_del_object(v___x_5452_);
lean_dec_ref(v___f_5425_);
v___x_5454_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_5454_;
}
else
{
lean_object* v_val_5455_; lean_object* v___x_5457_; uint8_t v_isShared_5458_; uint8_t v_isSharedCheck_5468_; 
v_val_5455_ = lean_ctor_get(v_a_5450_, 0);
v_isSharedCheck_5468_ = !lean_is_exclusive(v_a_5450_);
if (v_isSharedCheck_5468_ == 0)
{
v___x_5457_ = v_a_5450_;
v_isShared_5458_ = v_isSharedCheck_5468_;
goto v_resetjp_5456_;
}
else
{
lean_inc(v_val_5455_);
lean_dec(v_a_5450_);
v___x_5457_ = lean_box(0);
v_isShared_5458_ = v_isSharedCheck_5468_;
goto v_resetjp_5456_;
}
v_resetjp_5456_:
{
lean_object* v___x_5459_; uint8_t v___x_5460_; lean_object* v___x_5462_; 
v___x_5459_ = lean_unsigned_to_nat(0u);
v___x_5460_ = 0;
if (v_isShared_5453_ == 0)
{
lean_ctor_set(v___x_5452_, 0, v_val_5455_);
v___x_5462_ = v___x_5452_;
goto v_reusejp_5461_;
}
else
{
lean_object* v_reuseFailAlloc_5467_; 
v_reuseFailAlloc_5467_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5467_, 0, v_val_5455_);
v___x_5462_ = v_reuseFailAlloc_5467_;
goto v_reusejp_5461_;
}
v_reusejp_5461_:
{
lean_object* v___x_5464_; 
if (v_isShared_5458_ == 0)
{
lean_ctor_set_tag(v___x_5457_, 0);
lean_ctor_set(v___x_5457_, 0, v___x_5462_);
v___x_5464_ = v___x_5457_;
goto v_reusejp_5463_;
}
else
{
lean_object* v_reuseFailAlloc_5466_; 
v_reuseFailAlloc_5466_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5466_, 0, v___x_5462_);
v___x_5464_ = v_reuseFailAlloc_5466_;
goto v_reusejp_5463_;
}
v_reusejp_5463_:
{
lean_object* v___x_5465_; 
v___x_5465_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5459_, v___x_5460_, v___x_5464_, v___f_5425_);
return v___x_5465_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__16___boxed(lean_object* v___f_5470_, lean_object* v___f_5471_, lean_object* v_x_5472_, lean_object* v___y_5473_){
_start:
{
lean_object* v_res_5474_; 
v_res_5474_ = l_Std_Http_Body_Stream_offer___lam__16(v___f_5470_, v___f_5471_, v_x_5472_);
return v_res_5474_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer(lean_object* v_stream_5478_, lean_object* v_chunk_5479_, uint8_t v_incomplete_5480_, uint8_t v_closeAfter_5481_){
_start:
{
lean_object* v___f_5483_; lean_object* v___f_5484_; lean_object* v___f_5485_; lean_object* v___x_5486_; lean_object* v___f_5487_; lean_object* v___f_5488_; lean_object* v___f_5489_; uint8_t v___y_5491_; 
v___f_5483_ = ((lean_object*)(l_Std_Http_Body_Stream_offer___closed__0));
v___f_5484_ = ((lean_object*)(l_Std_Http_Body_Stream_offer___closed__1));
v___f_5485_ = ((lean_object*)(l_Std_Http_Body_Stream_offer___closed__2));
v___x_5486_ = lean_box(v_closeAfter_5481_);
lean_inc_ref(v_stream_5478_);
v___f_5487_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__13___boxed), 8, 6);
lean_closure_set(v___f_5487_, 0, v___f_5484_);
lean_closure_set(v___f_5487_, 1, v___f_5484_);
lean_closure_set(v___f_5487_, 2, v___x_5486_);
lean_closure_set(v___f_5487_, 3, v___f_5483_);
lean_closure_set(v___f_5487_, 4, v_stream_5478_);
lean_closure_set(v___f_5487_, 5, v___f_5485_);
v___f_5488_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__14___boxed), 3, 1);
lean_closure_set(v___f_5488_, 0, v___f_5487_);
lean_inc_ref(v___f_5488_);
v___f_5489_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__16___boxed), 4, 2);
lean_closure_set(v___f_5489_, 0, v___f_5488_);
lean_closure_set(v___f_5489_, 1, v___f_5488_);
if (v_incomplete_5480_ == 0)
{
v___y_5491_ = v_incomplete_5480_;
goto v___jp_5490_;
}
else
{
if (v_closeAfter_5481_ == 0)
{
v___y_5491_ = v_incomplete_5480_;
goto v___jp_5490_;
}
else
{
uint8_t v___x_5498_; 
v___x_5498_ = 0;
v___y_5491_ = v___x_5498_;
goto v___jp_5490_;
}
}
v___jp_5490_:
{
lean_object* v___x_5492_; uint8_t v___x_5493_; lean_object* v___x_5494_; lean_object* v___x_5495_; lean_object* v___x_5496_; lean_object* v___x_5497_; 
v___x_5492_ = lean_unsigned_to_nat(0u);
v___x_5493_ = 0;
v___x_5494_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend(v_stream_5478_, v_chunk_5479_, v___y_5491_);
v___x_5495_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5495_, 0, v___x_5494_);
v___x_5496_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5496_, 0, v___x_5495_);
v___x_5497_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5492_, v___x_5493_, v___x_5496_, v___f_5489_);
return v___x_5497_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___boxed(lean_object* v_stream_5499_, lean_object* v_chunk_5500_, lean_object* v_incomplete_5501_, lean_object* v_closeAfter_5502_, lean_object* v_a_5503_){
_start:
{
uint8_t v_incomplete_boxed_5504_; uint8_t v_closeAfter_boxed_5505_; lean_object* v_res_5506_; 
v_incomplete_boxed_5504_ = lean_unbox(v_incomplete_5501_);
v_closeAfter_boxed_5505_ = lean_unbox(v_closeAfter_5502_);
v_res_5506_ = l_Std_Http_Body_Stream_offer(v_stream_5499_, v_chunk_5500_, v_incomplete_boxed_5504_, v_closeAfter_boxed_5505_);
return v_res_5506_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__0(lean_object* v_x_5507_){
_start:
{
if (lean_obj_tag(v_x_5507_) == 0)
{
lean_object* v_a_5509_; lean_object* v___x_5511_; uint8_t v_isShared_5512_; uint8_t v_isSharedCheck_5517_; 
v_a_5509_ = lean_ctor_get(v_x_5507_, 0);
v_isSharedCheck_5517_ = !lean_is_exclusive(v_x_5507_);
if (v_isSharedCheck_5517_ == 0)
{
v___x_5511_ = v_x_5507_;
v_isShared_5512_ = v_isSharedCheck_5517_;
goto v_resetjp_5510_;
}
else
{
lean_inc(v_a_5509_);
lean_dec(v_x_5507_);
v___x_5511_ = lean_box(0);
v_isShared_5512_ = v_isSharedCheck_5517_;
goto v_resetjp_5510_;
}
v_resetjp_5510_:
{
lean_object* v___x_5514_; 
if (v_isShared_5512_ == 0)
{
v___x_5514_ = v___x_5511_;
goto v_reusejp_5513_;
}
else
{
lean_object* v_reuseFailAlloc_5516_; 
v_reuseFailAlloc_5516_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5516_, 0, v_a_5509_);
v___x_5514_ = v_reuseFailAlloc_5516_;
goto v_reusejp_5513_;
}
v_reusejp_5513_:
{
lean_object* v___x_5515_; 
v___x_5515_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5515_, 0, v___x_5514_);
return v___x_5515_;
}
}
}
else
{
lean_object* v_a_5518_; lean_object* v___x_5519_; 
v_a_5518_ = lean_ctor_get(v_x_5507_, 0);
lean_inc(v_a_5518_);
lean_dec_ref_known(v_x_5507_, 1);
v___x_5519_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5519_, 0, v_a_5518_);
return v___x_5519_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__0___boxed(lean_object* v_x_5520_, lean_object* v___y_5521_){
_start:
{
lean_object* v_res_5522_; 
v_res_5522_ = l_Std_Http_Body_Stream_trySend___lam__0(v_x_5520_);
return v_res_5522_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__1(uint8_t v___x_5523_, lean_object* v_x_5524_){
_start:
{
if (lean_obj_tag(v_x_5524_) == 0)
{
lean_object* v_a_5526_; lean_object* v___x_5528_; uint8_t v_isShared_5529_; uint8_t v_isSharedCheck_5534_; 
v_a_5526_ = lean_ctor_get(v_x_5524_, 0);
v_isSharedCheck_5534_ = !lean_is_exclusive(v_x_5524_);
if (v_isSharedCheck_5534_ == 0)
{
v___x_5528_ = v_x_5524_;
v_isShared_5529_ = v_isSharedCheck_5534_;
goto v_resetjp_5527_;
}
else
{
lean_inc(v_a_5526_);
lean_dec(v_x_5524_);
v___x_5528_ = lean_box(0);
v_isShared_5529_ = v_isSharedCheck_5534_;
goto v_resetjp_5527_;
}
v_resetjp_5527_:
{
lean_object* v___x_5531_; 
if (v_isShared_5529_ == 0)
{
v___x_5531_ = v___x_5528_;
goto v_reusejp_5530_;
}
else
{
lean_object* v_reuseFailAlloc_5533_; 
v_reuseFailAlloc_5533_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5533_, 0, v_a_5526_);
v___x_5531_ = v_reuseFailAlloc_5533_;
goto v_reusejp_5530_;
}
v_reusejp_5530_:
{
lean_object* v___x_5532_; 
v___x_5532_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5532_, 0, v___x_5531_);
return v___x_5532_;
}
}
}
else
{
lean_object* v___x_5536_; uint8_t v_isShared_5537_; uint8_t v_isSharedCheck_5544_; 
v_isSharedCheck_5544_ = !lean_is_exclusive(v_x_5524_);
if (v_isSharedCheck_5544_ == 0)
{
lean_object* v_unused_5545_; 
v_unused_5545_ = lean_ctor_get(v_x_5524_, 0);
lean_dec(v_unused_5545_);
v___x_5536_ = v_x_5524_;
v_isShared_5537_ = v_isSharedCheck_5544_;
goto v_resetjp_5535_;
}
else
{
lean_dec(v_x_5524_);
v___x_5536_ = lean_box(0);
v_isShared_5537_ = v_isSharedCheck_5544_;
goto v_resetjp_5535_;
}
v_resetjp_5535_:
{
lean_object* v___x_5538_; lean_object* v___x_5540_; 
v___x_5538_ = lean_box(v___x_5523_);
if (v_isShared_5537_ == 0)
{
lean_ctor_set(v___x_5536_, 0, v___x_5538_);
v___x_5540_ = v___x_5536_;
goto v_reusejp_5539_;
}
else
{
lean_object* v_reuseFailAlloc_5543_; 
v_reuseFailAlloc_5543_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5543_, 0, v___x_5538_);
v___x_5540_ = v_reuseFailAlloc_5543_;
goto v_reusejp_5539_;
}
v_reusejp_5539_:
{
lean_object* v___x_5541_; lean_object* v___x_5542_; 
v___x_5541_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5541_, 0, v___x_5540_);
v___x_5542_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5542_, 0, v___x_5541_);
return v___x_5542_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__1___boxed(lean_object* v___x_5546_, lean_object* v_x_5547_, lean_object* v___y_5548_){
_start:
{
uint8_t v___x_5200__boxed_5549_; lean_object* v_res_5550_; 
v___x_5200__boxed_5549_ = lean_unbox(v___x_5546_);
v_res_5550_ = l_Std_Http_Body_Stream_trySend___lam__1(v___x_5200__boxed_5549_, v_x_5547_);
return v_res_5550_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__2(lean_object* v___y_5551_, lean_object* v_toSend_5552_, uint8_t v___y_5553_, lean_object* v___f_5554_, lean_object* v_x_5555_){
_start:
{
if (lean_obj_tag(v_x_5555_) == 0)
{
lean_object* v_a_5557_; lean_object* v___x_5559_; uint8_t v_isShared_5560_; uint8_t v_isSharedCheck_5565_; 
lean_dec_ref(v___f_5554_);
v_a_5557_ = lean_ctor_get(v_x_5555_, 0);
v_isSharedCheck_5565_ = !lean_is_exclusive(v_x_5555_);
if (v_isSharedCheck_5565_ == 0)
{
v___x_5559_ = v_x_5555_;
v_isShared_5560_ = v_isSharedCheck_5565_;
goto v_resetjp_5558_;
}
else
{
lean_inc(v_a_5557_);
lean_dec(v_x_5555_);
v___x_5559_ = lean_box(0);
v_isShared_5560_ = v_isSharedCheck_5565_;
goto v_resetjp_5558_;
}
v_resetjp_5558_:
{
lean_object* v___x_5562_; 
if (v_isShared_5560_ == 0)
{
v___x_5562_ = v___x_5559_;
goto v_reusejp_5561_;
}
else
{
lean_object* v_reuseFailAlloc_5564_; 
v_reuseFailAlloc_5564_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5564_, 0, v_a_5557_);
v___x_5562_ = v_reuseFailAlloc_5564_;
goto v_reusejp_5561_;
}
v_reusejp_5561_:
{
lean_object* v___x_5563_; 
v___x_5563_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5563_, 0, v___x_5562_);
return v___x_5563_;
}
}
}
else
{
lean_object* v_a_5566_; uint8_t v___x_5567_; 
v_a_5566_ = lean_ctor_get(v_x_5555_, 0);
v___x_5567_ = lean_unbox(v_a_5566_);
if (v___x_5567_ == 0)
{
lean_object* v___x_5568_; lean_object* v___x_5569_; 
lean_dec_ref(v___f_5554_);
v___x_5568_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5568_, 0, v_x_5555_);
v___x_5569_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5569_, 0, v___x_5568_);
return v___x_5569_;
}
else
{
lean_object* v___x_5570_; lean_object* v___x_5571_; lean_object* v_pendingProducer_5572_; lean_object* v_pendingConsumer_5573_; lean_object* v_interestWaiter_5574_; lean_object* v_closedWaiter_5575_; lean_object* v_ended_5576_; lean_object* v_knownSize_5577_; lean_object* v_pendingIncomplete_5578_; uint8_t v_closeAfterProducer_5579_; lean_object* v___x_5581_; uint8_t v_isShared_5582_; uint8_t v_isSharedCheck_5590_; 
lean_dec_ref_known(v_x_5555_, 1);
v___x_5570_ = lean_unsigned_to_nat(0u);
v___x_5571_ = lean_st_ref_take(v___y_5551_);
v_pendingProducer_5572_ = lean_ctor_get(v___x_5571_, 0);
v_pendingConsumer_5573_ = lean_ctor_get(v___x_5571_, 1);
v_interestWaiter_5574_ = lean_ctor_get(v___x_5571_, 2);
v_closedWaiter_5575_ = lean_ctor_get(v___x_5571_, 3);
v_ended_5576_ = lean_ctor_get(v___x_5571_, 4);
v_knownSize_5577_ = lean_ctor_get(v___x_5571_, 5);
v_pendingIncomplete_5578_ = lean_ctor_get(v___x_5571_, 6);
v_closeAfterProducer_5579_ = lean_ctor_get_uint8(v___x_5571_, sizeof(void*)*7);
v_isSharedCheck_5590_ = !lean_is_exclusive(v___x_5571_);
if (v_isSharedCheck_5590_ == 0)
{
v___x_5581_ = v___x_5571_;
v_isShared_5582_ = v_isSharedCheck_5590_;
goto v_resetjp_5580_;
}
else
{
lean_inc(v_pendingIncomplete_5578_);
lean_inc(v_knownSize_5577_);
lean_inc(v_ended_5576_);
lean_inc(v_closedWaiter_5575_);
lean_inc(v_interestWaiter_5574_);
lean_inc(v_pendingConsumer_5573_);
lean_inc(v_pendingProducer_5572_);
lean_dec(v___x_5571_);
v___x_5581_ = lean_box(0);
v_isShared_5582_ = v_isSharedCheck_5590_;
goto v_resetjp_5580_;
}
v_resetjp_5580_:
{
lean_object* v___x_5583_; lean_object* v___x_5585_; 
v___x_5583_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize(v_knownSize_5577_, v_toSend_5552_);
if (v_isShared_5582_ == 0)
{
lean_ctor_set(v___x_5581_, 5, v___x_5583_);
v___x_5585_ = v___x_5581_;
goto v_reusejp_5584_;
}
else
{
lean_object* v_reuseFailAlloc_5589_; 
v_reuseFailAlloc_5589_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_5589_, 0, v_pendingProducer_5572_);
lean_ctor_set(v_reuseFailAlloc_5589_, 1, v_pendingConsumer_5573_);
lean_ctor_set(v_reuseFailAlloc_5589_, 2, v_interestWaiter_5574_);
lean_ctor_set(v_reuseFailAlloc_5589_, 3, v_closedWaiter_5575_);
lean_ctor_set(v_reuseFailAlloc_5589_, 4, v_ended_5576_);
lean_ctor_set(v_reuseFailAlloc_5589_, 5, v___x_5583_);
lean_ctor_set(v_reuseFailAlloc_5589_, 6, v_pendingIncomplete_5578_);
lean_ctor_set_uint8(v_reuseFailAlloc_5589_, sizeof(void*)*7, v_closeAfterProducer_5579_);
v___x_5585_ = v_reuseFailAlloc_5589_;
goto v_reusejp_5584_;
}
v_reusejp_5584_:
{
lean_object* v___x_5586_; lean_object* v___x_5587_; lean_object* v___x_5588_; 
v___x_5586_ = lean_st_ref_put(v___y_5551_, v___x_5585_);
v___x_5587_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_5588_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5570_, v___y_5553_, v___x_5587_, v___f_5554_);
return v___x_5588_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__2___boxed(lean_object* v___y_5591_, lean_object* v_toSend_5592_, lean_object* v___y_5593_, lean_object* v___f_5594_, lean_object* v_x_5595_, lean_object* v___y_5596_){
_start:
{
uint8_t v___y_5255__boxed_5597_; lean_object* v_res_5598_; 
v___y_5255__boxed_5597_ = lean_unbox(v___y_5593_);
v_res_5598_ = l_Std_Http_Body_Stream_trySend___lam__2(v___y_5591_, v_toSend_5592_, v___y_5255__boxed_5597_, v___f_5594_, v_x_5595_);
lean_dec_ref(v_toSend_5592_);
lean_dec(v___y_5591_);
return v_res_5598_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__3(lean_object* v_toSend_5599_, lean_object* v_val_5600_, uint8_t v___y_5601_, lean_object* v___f_5602_, lean_object* v_x_5603_){
_start:
{
if (lean_obj_tag(v_x_5603_) == 0)
{
lean_object* v_a_5605_; lean_object* v___x_5607_; uint8_t v_isShared_5608_; uint8_t v_isSharedCheck_5613_; 
lean_dec_ref(v___f_5602_);
lean_dec_ref(v_toSend_5599_);
v_a_5605_ = lean_ctor_get(v_x_5603_, 0);
v_isSharedCheck_5613_ = !lean_is_exclusive(v_x_5603_);
if (v_isSharedCheck_5613_ == 0)
{
v___x_5607_ = v_x_5603_;
v_isShared_5608_ = v_isSharedCheck_5613_;
goto v_resetjp_5606_;
}
else
{
lean_inc(v_a_5605_);
lean_dec(v_x_5603_);
v___x_5607_ = lean_box(0);
v_isShared_5608_ = v_isSharedCheck_5613_;
goto v_resetjp_5606_;
}
v_resetjp_5606_:
{
lean_object* v___x_5610_; 
if (v_isShared_5608_ == 0)
{
v___x_5610_ = v___x_5607_;
goto v_reusejp_5609_;
}
else
{
lean_object* v_reuseFailAlloc_5612_; 
v_reuseFailAlloc_5612_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5612_, 0, v_a_5605_);
v___x_5610_ = v_reuseFailAlloc_5612_;
goto v_reusejp_5609_;
}
v_reusejp_5609_:
{
lean_object* v___x_5611_; 
v___x_5611_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5611_, 0, v___x_5610_);
return v___x_5611_;
}
}
}
else
{
lean_object* v___x_5615_; uint8_t v_isShared_5616_; uint8_t v_isSharedCheck_5627_; 
v_isSharedCheck_5627_ = !lean_is_exclusive(v_x_5603_);
if (v_isSharedCheck_5627_ == 0)
{
lean_object* v_unused_5628_; 
v_unused_5628_ = lean_ctor_get(v_x_5603_, 0);
lean_dec(v_unused_5628_);
v___x_5615_ = v_x_5603_;
v_isShared_5616_ = v_isSharedCheck_5627_;
goto v_resetjp_5614_;
}
else
{
lean_dec(v_x_5603_);
v___x_5615_ = lean_box(0);
v_isShared_5616_ = v_isSharedCheck_5627_;
goto v_resetjp_5614_;
}
v_resetjp_5614_:
{
lean_object* v___x_5617_; lean_object* v___x_5619_; 
v___x_5617_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5617_, 0, v_toSend_5599_);
if (v_isShared_5616_ == 0)
{
lean_ctor_set(v___x_5615_, 0, v___x_5617_);
v___x_5619_ = v___x_5615_;
goto v_reusejp_5618_;
}
else
{
lean_object* v_reuseFailAlloc_5626_; 
v_reuseFailAlloc_5626_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5626_, 0, v___x_5617_);
v___x_5619_ = v_reuseFailAlloc_5626_;
goto v_reusejp_5618_;
}
v_reusejp_5618_:
{
lean_object* v___x_5620_; uint8_t v___x_5621_; lean_object* v___x_5622_; lean_object* v___x_5623_; lean_object* v___x_5624_; lean_object* v___x_5625_; 
v___x_5620_ = lean_unsigned_to_nat(0u);
v___x_5621_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve(v_val_5600_, v___x_5619_);
v___x_5622_ = lean_box(v___x_5621_);
v___x_5623_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5623_, 0, v___x_5622_);
v___x_5624_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5624_, 0, v___x_5623_);
v___x_5625_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5620_, v___y_5601_, v___x_5624_, v___f_5602_);
return v___x_5625_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__3___boxed(lean_object* v_toSend_5629_, lean_object* v_val_5630_, lean_object* v___y_5631_, lean_object* v___f_5632_, lean_object* v_x_5633_, lean_object* v___y_5634_){
_start:
{
uint8_t v___y_5324__boxed_5635_; lean_object* v_res_5636_; 
v___y_5324__boxed_5635_ = lean_unbox(v___y_5631_);
v_res_5636_ = l_Std_Http_Body_Stream_trySend___lam__3(v_toSend_5629_, v_val_5630_, v___y_5324__boxed_5635_, v___f_5632_, v_x_5633_);
lean_dec_ref(v_val_5630_);
return v_res_5636_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__4(uint8_t v___y_5643_, lean_object* v_toSend_5644_, lean_object* v___f_5645_, lean_object* v___y_5646_, lean_object* v_x_5647_){
_start:
{
if (lean_obj_tag(v_x_5647_) == 0)
{
lean_object* v_a_5649_; lean_object* v___x_5651_; uint8_t v_isShared_5652_; uint8_t v_isSharedCheck_5657_; 
lean_dec_ref(v___f_5645_);
lean_dec_ref(v_toSend_5644_);
v_a_5649_ = lean_ctor_get(v_x_5647_, 0);
v_isSharedCheck_5657_ = !lean_is_exclusive(v_x_5647_);
if (v_isSharedCheck_5657_ == 0)
{
v___x_5651_ = v_x_5647_;
v_isShared_5652_ = v_isSharedCheck_5657_;
goto v_resetjp_5650_;
}
else
{
lean_inc(v_a_5649_);
lean_dec(v_x_5647_);
v___x_5651_ = lean_box(0);
v_isShared_5652_ = v_isSharedCheck_5657_;
goto v_resetjp_5650_;
}
v_resetjp_5650_:
{
lean_object* v___x_5654_; 
if (v_isShared_5652_ == 0)
{
v___x_5654_ = v___x_5651_;
goto v_reusejp_5653_;
}
else
{
lean_object* v_reuseFailAlloc_5656_; 
v_reuseFailAlloc_5656_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5656_, 0, v_a_5649_);
v___x_5654_ = v_reuseFailAlloc_5656_;
goto v_reusejp_5653_;
}
v_reusejp_5653_:
{
lean_object* v___x_5655_; 
v___x_5655_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5655_, 0, v___x_5654_);
return v___x_5655_;
}
}
}
else
{
lean_object* v_a_5658_; lean_object* v___x_5660_; uint8_t v_isShared_5661_; uint8_t v_isSharedCheck_5694_; 
v_a_5658_ = lean_ctor_get(v_x_5647_, 0);
v_isSharedCheck_5694_ = !lean_is_exclusive(v_x_5647_);
if (v_isSharedCheck_5694_ == 0)
{
v___x_5660_ = v_x_5647_;
v_isShared_5661_ = v_isSharedCheck_5694_;
goto v_resetjp_5659_;
}
else
{
lean_inc(v_a_5658_);
lean_dec(v_x_5647_);
v___x_5660_ = lean_box(0);
v_isShared_5661_ = v_isSharedCheck_5694_;
goto v_resetjp_5659_;
}
v_resetjp_5659_:
{
lean_object* v_ended_5662_; 
v_ended_5662_ = lean_ctor_get(v_a_5658_, 4);
lean_inc(v_ended_5662_);
if (lean_obj_tag(v_ended_5662_) == 0)
{
lean_object* v_pendingConsumer_5663_; 
v_pendingConsumer_5663_ = lean_ctor_get(v_a_5658_, 1);
lean_inc(v_pendingConsumer_5663_);
if (lean_obj_tag(v_pendingConsumer_5663_) == 0)
{
lean_object* v___x_5664_; lean_object* v___x_5666_; 
lean_dec(v_a_5658_);
lean_dec_ref(v___f_5645_);
lean_dec_ref(v_toSend_5644_);
v___x_5664_ = lean_box(v___y_5643_);
if (v_isShared_5661_ == 0)
{
lean_ctor_set(v___x_5660_, 0, v___x_5664_);
v___x_5666_ = v___x_5660_;
goto v_reusejp_5665_;
}
else
{
lean_object* v_reuseFailAlloc_5669_; 
v_reuseFailAlloc_5669_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5669_, 0, v___x_5664_);
v___x_5666_ = v_reuseFailAlloc_5669_;
goto v_reusejp_5665_;
}
v_reusejp_5665_:
{
lean_object* v___x_5667_; lean_object* v___x_5668_; 
v___x_5667_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5667_, 0, v___x_5666_);
v___x_5668_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5668_, 0, v___x_5667_);
return v___x_5668_;
}
}
else
{
lean_object* v_pendingProducer_5670_; lean_object* v_interestWaiter_5671_; lean_object* v_closedWaiter_5672_; lean_object* v_knownSize_5673_; lean_object* v_pendingIncomplete_5674_; uint8_t v_closeAfterProducer_5675_; lean_object* v___x_5677_; uint8_t v_isShared_5678_; uint8_t v_isSharedCheck_5690_; 
lean_del_object(v___x_5660_);
v_pendingProducer_5670_ = lean_ctor_get(v_a_5658_, 0);
v_interestWaiter_5671_ = lean_ctor_get(v_a_5658_, 2);
v_closedWaiter_5672_ = lean_ctor_get(v_a_5658_, 3);
v_knownSize_5673_ = lean_ctor_get(v_a_5658_, 5);
v_pendingIncomplete_5674_ = lean_ctor_get(v_a_5658_, 6);
v_closeAfterProducer_5675_ = lean_ctor_get_uint8(v_a_5658_, sizeof(void*)*7);
v_isSharedCheck_5690_ = !lean_is_exclusive(v_a_5658_);
if (v_isSharedCheck_5690_ == 0)
{
lean_object* v_unused_5691_; lean_object* v_unused_5692_; 
v_unused_5691_ = lean_ctor_get(v_a_5658_, 4);
lean_dec(v_unused_5691_);
v_unused_5692_ = lean_ctor_get(v_a_5658_, 1);
lean_dec(v_unused_5692_);
v___x_5677_ = v_a_5658_;
v_isShared_5678_ = v_isSharedCheck_5690_;
goto v_resetjp_5676_;
}
else
{
lean_inc(v_pendingIncomplete_5674_);
lean_inc(v_knownSize_5673_);
lean_inc(v_closedWaiter_5672_);
lean_inc(v_interestWaiter_5671_);
lean_inc(v_pendingProducer_5670_);
lean_dec(v_a_5658_);
v___x_5677_ = lean_box(0);
v_isShared_5678_ = v_isSharedCheck_5690_;
goto v_resetjp_5676_;
}
v_resetjp_5676_:
{
lean_object* v_val_5679_; lean_object* v___x_5680_; lean_object* v___f_5681_; lean_object* v___x_5682_; lean_object* v___x_5684_; 
v_val_5679_ = lean_ctor_get(v_pendingConsumer_5663_, 0);
lean_inc(v_val_5679_);
lean_dec_ref_known(v_pendingConsumer_5663_, 1);
v___x_5680_ = lean_box(v___y_5643_);
v___f_5681_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_trySend___lam__3___boxed), 6, 4);
lean_closure_set(v___f_5681_, 0, v_toSend_5644_);
lean_closure_set(v___f_5681_, 1, v_val_5679_);
lean_closure_set(v___f_5681_, 2, v___x_5680_);
lean_closure_set(v___f_5681_, 3, v___f_5645_);
v___x_5682_ = lean_box(0);
if (v_isShared_5678_ == 0)
{
lean_ctor_set(v___x_5677_, 1, v___x_5682_);
v___x_5684_ = v___x_5677_;
goto v_reusejp_5683_;
}
else
{
lean_object* v_reuseFailAlloc_5689_; 
v_reuseFailAlloc_5689_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_5689_, 0, v_pendingProducer_5670_);
lean_ctor_set(v_reuseFailAlloc_5689_, 1, v___x_5682_);
lean_ctor_set(v_reuseFailAlloc_5689_, 2, v_interestWaiter_5671_);
lean_ctor_set(v_reuseFailAlloc_5689_, 3, v_closedWaiter_5672_);
lean_ctor_set(v_reuseFailAlloc_5689_, 4, v_ended_5662_);
lean_ctor_set(v_reuseFailAlloc_5689_, 5, v_knownSize_5673_);
lean_ctor_set(v_reuseFailAlloc_5689_, 6, v_pendingIncomplete_5674_);
lean_ctor_set_uint8(v_reuseFailAlloc_5689_, sizeof(void*)*7, v_closeAfterProducer_5675_);
v___x_5684_ = v_reuseFailAlloc_5689_;
goto v_reusejp_5683_;
}
v_reusejp_5683_:
{
lean_object* v___x_5685_; lean_object* v___x_5686_; lean_object* v___x_5687_; lean_object* v___x_5688_; 
v___x_5685_ = lean_unsigned_to_nat(0u);
v___x_5686_ = lean_st_ref_swap(v___y_5646_, v___x_5684_);
lean_dec(v___x_5686_);
v___x_5687_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_5688_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5685_, v___y_5643_, v___x_5687_, v___f_5681_);
return v___x_5688_;
}
}
}
}
else
{
lean_object* v___x_5693_; 
lean_dec_ref_known(v_ended_5662_, 1);
lean_del_object(v___x_5660_);
lean_dec(v_a_5658_);
lean_dec_ref(v___f_5645_);
lean_dec_ref(v_toSend_5644_);
v___x_5693_ = ((lean_object*)(l_Std_Http_Body_Stream_trySend___lam__4___closed__2));
return v___x_5693_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__4___boxed(lean_object* v___y_5695_, lean_object* v_toSend_5696_, lean_object* v___f_5697_, lean_object* v___y_5698_, lean_object* v_x_5699_, lean_object* v___y_5700_){
_start:
{
uint8_t v___y_5406__boxed_5701_; lean_object* v_res_5702_; 
v___y_5406__boxed_5701_ = lean_unbox(v___y_5695_);
v_res_5702_ = l_Std_Http_Body_Stream_trySend___lam__4(v___y_5406__boxed_5701_, v_toSend_5696_, v___f_5697_, v___y_5698_, v_x_5699_);
lean_dec(v___y_5698_);
return v_res_5702_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__5(lean_object* v___y_5703_, uint8_t v___y_5704_, lean_object* v___f_5705_, lean_object* v_x_5706_){
_start:
{
if (lean_obj_tag(v_x_5706_) == 0)
{
lean_object* v_a_5708_; lean_object* v___x_5710_; uint8_t v_isShared_5711_; uint8_t v_isSharedCheck_5716_; 
lean_dec_ref(v___f_5705_);
v_a_5708_ = lean_ctor_get(v_x_5706_, 0);
v_isSharedCheck_5716_ = !lean_is_exclusive(v_x_5706_);
if (v_isSharedCheck_5716_ == 0)
{
v___x_5710_ = v_x_5706_;
v_isShared_5711_ = v_isSharedCheck_5716_;
goto v_resetjp_5709_;
}
else
{
lean_inc(v_a_5708_);
lean_dec(v_x_5706_);
v___x_5710_ = lean_box(0);
v_isShared_5711_ = v_isSharedCheck_5716_;
goto v_resetjp_5709_;
}
v_resetjp_5709_:
{
lean_object* v___x_5713_; 
if (v_isShared_5711_ == 0)
{
v___x_5713_ = v___x_5710_;
goto v_reusejp_5712_;
}
else
{
lean_object* v_reuseFailAlloc_5715_; 
v_reuseFailAlloc_5715_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5715_, 0, v_a_5708_);
v___x_5713_ = v_reuseFailAlloc_5715_;
goto v_reusejp_5712_;
}
v_reusejp_5712_:
{
lean_object* v___x_5714_; 
v___x_5714_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5714_, 0, v___x_5713_);
return v___x_5714_;
}
}
}
else
{
lean_object* v___x_5718_; uint8_t v_isShared_5719_; uint8_t v_isSharedCheck_5727_; 
v_isSharedCheck_5727_ = !lean_is_exclusive(v_x_5706_);
if (v_isSharedCheck_5727_ == 0)
{
lean_object* v_unused_5728_; 
v_unused_5728_ = lean_ctor_get(v_x_5706_, 0);
lean_dec(v_unused_5728_);
v___x_5718_ = v_x_5706_;
v_isShared_5719_ = v_isSharedCheck_5727_;
goto v_resetjp_5717_;
}
else
{
lean_dec(v_x_5706_);
v___x_5718_ = lean_box(0);
v_isShared_5719_ = v_isSharedCheck_5727_;
goto v_resetjp_5717_;
}
v_resetjp_5717_:
{
lean_object* v___x_5720_; lean_object* v___x_5721_; lean_object* v___x_5723_; 
v___x_5720_ = lean_unsigned_to_nat(0u);
v___x_5721_ = lean_st_ref_get(v___y_5703_);
if (v_isShared_5719_ == 0)
{
lean_ctor_set(v___x_5718_, 0, v___x_5721_);
v___x_5723_ = v___x_5718_;
goto v_reusejp_5722_;
}
else
{
lean_object* v_reuseFailAlloc_5726_; 
v_reuseFailAlloc_5726_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5726_, 0, v___x_5721_);
v___x_5723_ = v_reuseFailAlloc_5726_;
goto v_reusejp_5722_;
}
v_reusejp_5722_:
{
lean_object* v___x_5724_; lean_object* v___x_5725_; 
v___x_5724_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5724_, 0, v___x_5723_);
v___x_5725_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5720_, v___y_5704_, v___x_5724_, v___f_5705_);
return v___x_5725_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__5___boxed(lean_object* v___y_5729_, lean_object* v___y_5730_, lean_object* v___f_5731_, lean_object* v_x_5732_, lean_object* v___y_5733_){
_start:
{
uint8_t v___y_5505__boxed_5734_; lean_object* v_res_5735_; 
v___y_5505__boxed_5734_ = lean_unbox(v___y_5730_);
v_res_5735_ = l_Std_Http_Body_Stream_trySend___lam__5(v___y_5729_, v___y_5505__boxed_5734_, v___f_5731_, v_x_5732_);
lean_dec(v___y_5729_);
return v_res_5735_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__6(lean_object* v_toSend_5736_, uint8_t v___y_5737_, lean_object* v___f_5738_, lean_object* v___y_5739_){
_start:
{
lean_object* v___x_5741_; lean_object* v___f_5742_; lean_object* v___x_5743_; lean_object* v___f_5744_; lean_object* v___x_5745_; lean_object* v___f_5746_; lean_object* v___x_5747_; uint8_t v___x_5748_; lean_object* v___x_5749_; lean_object* v___x_5750_; 
v___x_5741_ = lean_box(v___y_5737_);
lean_inc_ref(v_toSend_5736_);
lean_inc_n(v___y_5739_, 3);
v___f_5742_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_trySend___lam__2___boxed), 6, 4);
lean_closure_set(v___f_5742_, 0, v___y_5739_);
lean_closure_set(v___f_5742_, 1, v_toSend_5736_);
lean_closure_set(v___f_5742_, 2, v___x_5741_);
lean_closure_set(v___f_5742_, 3, v___f_5738_);
v___x_5743_ = lean_box(v___y_5737_);
v___f_5744_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_trySend___lam__4___boxed), 6, 4);
lean_closure_set(v___f_5744_, 0, v___x_5743_);
lean_closure_set(v___f_5744_, 1, v_toSend_5736_);
lean_closure_set(v___f_5744_, 2, v___f_5742_);
lean_closure_set(v___f_5744_, 3, v___y_5739_);
v___x_5745_ = lean_box(v___y_5737_);
v___f_5746_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_trySend___lam__5___boxed), 5, 3);
lean_closure_set(v___f_5746_, 0, v___y_5739_);
lean_closure_set(v___f_5746_, 1, v___x_5745_);
lean_closure_set(v___f_5746_, 2, v___f_5744_);
v___x_5747_ = lean_unsigned_to_nat(0u);
v___x_5748_ = 0;
v___x_5749_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_5739_);
v___x_5750_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5747_, v___x_5748_, v___x_5749_, v___f_5746_);
return v___x_5750_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__6___boxed(lean_object* v_toSend_5751_, lean_object* v___y_5752_, lean_object* v___f_5753_, lean_object* v___y_5754_, lean_object* v___y_5755_){
_start:
{
uint8_t v___y_5562__boxed_5756_; lean_object* v_res_5757_; 
v___y_5562__boxed_5756_ = lean_unbox(v___y_5752_);
v_res_5757_ = l_Std_Http_Body_Stream_trySend___lam__6(v_toSend_5751_, v___y_5562__boxed_5756_, v___f_5753_, v___y_5754_);
lean_dec(v___y_5754_);
return v_res_5757_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__7(lean_object* v_stream_5766_, lean_object* v___f_5767_, lean_object* v_toSend_5768_){
_start:
{
lean_object* v_data_5770_; lean_object* v_extensions_5771_; uint8_t v___x_5772_; lean_object* v___f_5773_; uint8_t v___y_5775_; 
v_data_5770_ = lean_ctor_get(v_toSend_5768_, 0);
v_extensions_5771_ = lean_ctor_get(v_toSend_5768_, 1);
v___x_5772_ = l_ByteArray_isEmpty(v_data_5770_);
v___f_5773_ = ((lean_object*)(l_Std_Http_Body_Stream_trySend___lam__7___closed__0));
if (v___x_5772_ == 0)
{
v___y_5775_ = v___x_5772_;
goto v___jp_5774_;
}
else
{
lean_object* v___x_5781_; lean_object* v___x_5782_; uint8_t v___x_5783_; 
v___x_5781_ = lean_array_get_size(v_extensions_5771_);
v___x_5782_ = lean_unsigned_to_nat(0u);
v___x_5783_ = lean_nat_dec_eq(v___x_5781_, v___x_5782_);
if (v___x_5783_ == 0)
{
v___y_5775_ = v___x_5783_;
goto v___jp_5774_;
}
else
{
lean_object* v___x_5784_; 
lean_dec_ref(v_toSend_5768_);
lean_dec_ref(v___f_5767_);
lean_dec_ref(v_stream_5766_);
v___x_5784_ = ((lean_object*)(l_Std_Http_Body_Stream_trySend___lam__7___closed__2));
return v___x_5784_;
}
}
v___jp_5774_:
{
lean_object* v___x_5776_; lean_object* v___f_5777_; lean_object* v___x_5778_; lean_object* v___x_5779_; lean_object* v___x_5780_; 
v___x_5776_ = lean_box(v___y_5775_);
v___f_5777_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_trySend___lam__6___boxed), 5, 3);
lean_closure_set(v___f_5777_, 0, v_toSend_5768_);
lean_closure_set(v___f_5777_, 1, v___x_5776_);
lean_closure_set(v___f_5777_, 2, v___f_5773_);
v___x_5778_ = lean_unsigned_to_nat(0u);
v___x_5779_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_5766_, v___f_5777_);
v___x_5780_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5778_, v___y_5775_, v___x_5779_, v___f_5767_);
return v___x_5780_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__7___boxed(lean_object* v_stream_5785_, lean_object* v___f_5786_, lean_object* v_toSend_5787_, lean_object* v___y_5788_){
_start:
{
lean_object* v_res_5789_; 
v_res_5789_ = l_Std_Http_Body_Stream_trySend___lam__7(v_stream_5785_, v___f_5786_, v_toSend_5787_);
return v_res_5789_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__8(lean_object* v___f_5790_, lean_object* v_x_5791_){
_start:
{
if (lean_obj_tag(v_x_5791_) == 0)
{
lean_object* v_a_5793_; lean_object* v___x_5795_; uint8_t v_isShared_5796_; uint8_t v_isSharedCheck_5801_; 
lean_dec_ref(v___f_5790_);
v_a_5793_ = lean_ctor_get(v_x_5791_, 0);
v_isSharedCheck_5801_ = !lean_is_exclusive(v_x_5791_);
if (v_isSharedCheck_5801_ == 0)
{
v___x_5795_ = v_x_5791_;
v_isShared_5796_ = v_isSharedCheck_5801_;
goto v_resetjp_5794_;
}
else
{
lean_inc(v_a_5793_);
lean_dec(v_x_5791_);
v___x_5795_ = lean_box(0);
v_isShared_5796_ = v_isSharedCheck_5801_;
goto v_resetjp_5794_;
}
v_resetjp_5794_:
{
lean_object* v___x_5798_; 
if (v_isShared_5796_ == 0)
{
v___x_5798_ = v___x_5795_;
goto v_reusejp_5797_;
}
else
{
lean_object* v_reuseFailAlloc_5800_; 
v_reuseFailAlloc_5800_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5800_, 0, v_a_5793_);
v___x_5798_ = v_reuseFailAlloc_5800_;
goto v_reusejp_5797_;
}
v_reusejp_5797_:
{
lean_object* v___x_5799_; 
v___x_5799_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5799_, 0, v___x_5798_);
return v___x_5799_;
}
}
}
else
{
lean_object* v_a_5802_; lean_object* v___x_5803_; 
v_a_5802_ = lean_ctor_get(v_x_5791_, 0);
lean_inc(v_a_5802_);
lean_dec_ref_known(v_x_5791_, 1);
v___x_5803_ = lean_apply_2(v___f_5790_, v_a_5802_, lean_box(0));
return v___x_5803_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__8___boxed(lean_object* v___f_5804_, lean_object* v_x_5805_, lean_object* v___y_5806_){
_start:
{
lean_object* v_res_5807_; 
v_res_5807_ = l_Std_Http_Body_Stream_trySend___lam__8(v___f_5804_, v_x_5805_);
return v_res_5807_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__10(lean_object* v___f_5808_, lean_object* v___f_5809_, lean_object* v_x_5810_){
_start:
{
if (lean_obj_tag(v_x_5810_) == 0)
{
lean_object* v_a_5812_; lean_object* v___x_5814_; uint8_t v_isShared_5815_; uint8_t v_isSharedCheck_5820_; 
lean_dec_ref(v___f_5809_);
lean_dec_ref(v___f_5808_);
v_a_5812_ = lean_ctor_get(v_x_5810_, 0);
v_isSharedCheck_5820_ = !lean_is_exclusive(v_x_5810_);
if (v_isSharedCheck_5820_ == 0)
{
v___x_5814_ = v_x_5810_;
v_isShared_5815_ = v_isSharedCheck_5820_;
goto v_resetjp_5813_;
}
else
{
lean_inc(v_a_5812_);
lean_dec(v_x_5810_);
v___x_5814_ = lean_box(0);
v_isShared_5815_ = v_isSharedCheck_5820_;
goto v_resetjp_5813_;
}
v_resetjp_5813_:
{
lean_object* v___x_5817_; 
if (v_isShared_5815_ == 0)
{
v___x_5817_ = v___x_5814_;
goto v_reusejp_5816_;
}
else
{
lean_object* v_reuseFailAlloc_5819_; 
v_reuseFailAlloc_5819_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5819_, 0, v_a_5812_);
v___x_5817_ = v_reuseFailAlloc_5819_;
goto v_reusejp_5816_;
}
v_reusejp_5816_:
{
lean_object* v___x_5818_; 
v___x_5818_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5818_, 0, v___x_5817_);
return v___x_5818_;
}
}
}
else
{
lean_object* v_a_5821_; 
v_a_5821_ = lean_ctor_get(v_x_5810_, 0);
lean_inc(v_a_5821_);
lean_dec_ref_known(v_x_5810_, 1);
if (lean_obj_tag(v_a_5821_) == 0)
{
lean_object* v_a_5822_; lean_object* v___x_5824_; uint8_t v_isShared_5825_; uint8_t v_isSharedCheck_5833_; 
lean_dec_ref(v___f_5809_);
v_a_5822_ = lean_ctor_get(v_a_5821_, 0);
v_isSharedCheck_5833_ = !lean_is_exclusive(v_a_5821_);
if (v_isSharedCheck_5833_ == 0)
{
v___x_5824_ = v_a_5821_;
v_isShared_5825_ = v_isSharedCheck_5833_;
goto v_resetjp_5823_;
}
else
{
lean_inc(v_a_5822_);
lean_dec(v_a_5821_);
v___x_5824_ = lean_box(0);
v_isShared_5825_ = v_isSharedCheck_5833_;
goto v_resetjp_5823_;
}
v_resetjp_5823_:
{
lean_object* v___x_5826_; uint8_t v___x_5827_; lean_object* v___x_5829_; 
v___x_5826_ = lean_unsigned_to_nat(0u);
v___x_5827_ = 0;
if (v_isShared_5825_ == 0)
{
v___x_5829_ = v___x_5824_;
goto v_reusejp_5828_;
}
else
{
lean_object* v_reuseFailAlloc_5832_; 
v_reuseFailAlloc_5832_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5832_, 0, v_a_5822_);
v___x_5829_ = v_reuseFailAlloc_5832_;
goto v_reusejp_5828_;
}
v_reusejp_5828_:
{
lean_object* v___x_5830_; lean_object* v___x_5831_; 
v___x_5830_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5830_, 0, v___x_5829_);
v___x_5831_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5826_, v___x_5827_, v___x_5830_, v___f_5808_);
return v___x_5831_;
}
}
}
else
{
lean_object* v_a_5834_; lean_object* v___x_5836_; uint8_t v_isShared_5837_; uint8_t v_isSharedCheck_5853_; 
lean_dec_ref(v___f_5808_);
v_a_5834_ = lean_ctor_get(v_a_5821_, 0);
v_isSharedCheck_5853_ = !lean_is_exclusive(v_a_5821_);
if (v_isSharedCheck_5853_ == 0)
{
v___x_5836_ = v_a_5821_;
v_isShared_5837_ = v_isSharedCheck_5853_;
goto v_resetjp_5835_;
}
else
{
lean_inc(v_a_5834_);
lean_dec(v_a_5821_);
v___x_5836_ = lean_box(0);
v_isShared_5837_ = v_isSharedCheck_5853_;
goto v_resetjp_5835_;
}
v_resetjp_5835_:
{
if (lean_obj_tag(v_a_5834_) == 0)
{
lean_object* v___x_5838_; 
lean_del_object(v___x_5836_);
lean_dec_ref(v___f_5809_);
v___x_5838_ = ((lean_object*)(l_Std_Http_Body_Stream_trySend___lam__7___closed__2));
return v___x_5838_;
}
else
{
lean_object* v_val_5839_; lean_object* v___x_5841_; uint8_t v_isShared_5842_; uint8_t v_isSharedCheck_5852_; 
v_val_5839_ = lean_ctor_get(v_a_5834_, 0);
v_isSharedCheck_5852_ = !lean_is_exclusive(v_a_5834_);
if (v_isSharedCheck_5852_ == 0)
{
v___x_5841_ = v_a_5834_;
v_isShared_5842_ = v_isSharedCheck_5852_;
goto v_resetjp_5840_;
}
else
{
lean_inc(v_val_5839_);
lean_dec(v_a_5834_);
v___x_5841_ = lean_box(0);
v_isShared_5842_ = v_isSharedCheck_5852_;
goto v_resetjp_5840_;
}
v_resetjp_5840_:
{
lean_object* v___x_5843_; uint8_t v___x_5844_; lean_object* v___x_5846_; 
v___x_5843_ = lean_unsigned_to_nat(0u);
v___x_5844_ = 0;
if (v_isShared_5837_ == 0)
{
lean_ctor_set(v___x_5836_, 0, v_val_5839_);
v___x_5846_ = v___x_5836_;
goto v_reusejp_5845_;
}
else
{
lean_object* v_reuseFailAlloc_5851_; 
v_reuseFailAlloc_5851_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5851_, 0, v_val_5839_);
v___x_5846_ = v_reuseFailAlloc_5851_;
goto v_reusejp_5845_;
}
v_reusejp_5845_:
{
lean_object* v___x_5848_; 
if (v_isShared_5842_ == 0)
{
lean_ctor_set_tag(v___x_5841_, 0);
lean_ctor_set(v___x_5841_, 0, v___x_5846_);
v___x_5848_ = v___x_5841_;
goto v_reusejp_5847_;
}
else
{
lean_object* v_reuseFailAlloc_5850_; 
v_reuseFailAlloc_5850_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5850_, 0, v___x_5846_);
v___x_5848_ = v_reuseFailAlloc_5850_;
goto v_reusejp_5847_;
}
v_reusejp_5847_:
{
lean_object* v___x_5849_; 
v___x_5849_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5843_, v___x_5844_, v___x_5848_, v___f_5809_);
return v___x_5849_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__10___boxed(lean_object* v___f_5854_, lean_object* v___f_5855_, lean_object* v_x_5856_, lean_object* v___y_5857_){
_start:
{
lean_object* v_res_5858_; 
v_res_5858_ = l_Std_Http_Body_Stream_trySend___lam__10(v___f_5854_, v___f_5855_, v_x_5856_);
return v_res_5858_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend(lean_object* v_stream_5860_, lean_object* v_chunk_5861_, uint8_t v_incomplete_5862_){
_start:
{
lean_object* v___f_5864_; lean_object* v___f_5865_; lean_object* v___f_5866_; lean_object* v___f_5867_; lean_object* v___x_5868_; uint8_t v___x_5869_; lean_object* v___x_5870_; lean_object* v___x_5871_; lean_object* v___x_5872_; lean_object* v___x_5873_; 
v___f_5864_ = ((lean_object*)(l_Std_Http_Body_Stream_trySend___closed__0));
lean_inc_ref(v_stream_5860_);
v___f_5865_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_trySend___lam__7___boxed), 4, 2);
lean_closure_set(v___f_5865_, 0, v_stream_5860_);
lean_closure_set(v___f_5865_, 1, v___f_5864_);
v___f_5866_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_trySend___lam__8___boxed), 3, 1);
lean_closure_set(v___f_5866_, 0, v___f_5865_);
lean_inc_ref(v___f_5866_);
v___f_5867_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_trySend___lam__10___boxed), 4, 2);
lean_closure_set(v___f_5867_, 0, v___f_5866_);
lean_closure_set(v___f_5867_, 1, v___f_5866_);
v___x_5868_ = lean_unsigned_to_nat(0u);
v___x_5869_ = 0;
v___x_5870_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend(v_stream_5860_, v_chunk_5861_, v_incomplete_5862_);
v___x_5871_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5871_, 0, v___x_5870_);
v___x_5872_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5872_, 0, v___x_5871_);
v___x_5873_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5868_, v___x_5869_, v___x_5872_, v___f_5867_);
return v___x_5873_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___boxed(lean_object* v_stream_5874_, lean_object* v_chunk_5875_, lean_object* v_incomplete_5876_, lean_object* v_a_5877_){
_start:
{
uint8_t v_incomplete_boxed_5878_; lean_object* v_res_5879_; 
v_incomplete_boxed_5878_ = lean_unbox(v_incomplete_5876_);
v_res_5879_ = l_Std_Http_Body_Stream_trySend(v_stream_5874_, v_chunk_5875_, v_incomplete_boxed_5878_);
return v_res_5879_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0___lam__0(lean_object* v_x_5880_){
_start:
{
uint8_t v___y_5883_; 
if (lean_obj_tag(v_x_5880_) == 0)
{
lean_object* v_a_5887_; lean_object* v___x_5889_; uint8_t v_isShared_5890_; uint8_t v_isSharedCheck_5895_; 
v_a_5887_ = lean_ctor_get(v_x_5880_, 0);
v_isSharedCheck_5895_ = !lean_is_exclusive(v_x_5880_);
if (v_isSharedCheck_5895_ == 0)
{
v___x_5889_ = v_x_5880_;
v_isShared_5890_ = v_isSharedCheck_5895_;
goto v_resetjp_5888_;
}
else
{
lean_inc(v_a_5887_);
lean_dec(v_x_5880_);
v___x_5889_ = lean_box(0);
v_isShared_5890_ = v_isSharedCheck_5895_;
goto v_resetjp_5888_;
}
v_resetjp_5888_:
{
lean_object* v___x_5892_; 
if (v_isShared_5890_ == 0)
{
v___x_5892_ = v___x_5889_;
goto v_reusejp_5891_;
}
else
{
lean_object* v_reuseFailAlloc_5894_; 
v_reuseFailAlloc_5894_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5894_, 0, v_a_5887_);
v___x_5892_ = v_reuseFailAlloc_5894_;
goto v_reusejp_5891_;
}
v_reusejp_5891_:
{
lean_object* v___x_5893_; 
v___x_5893_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5893_, 0, v___x_5892_);
return v___x_5893_;
}
}
}
else
{
lean_object* v_a_5896_; lean_object* v_pendingConsumer_5897_; 
v_a_5896_ = lean_ctor_get(v_x_5880_, 0);
lean_inc(v_a_5896_);
lean_dec_ref_known(v_x_5880_, 1);
v_pendingConsumer_5897_ = lean_ctor_get(v_a_5896_, 1);
lean_inc(v_pendingConsumer_5897_);
lean_dec(v_a_5896_);
if (lean_obj_tag(v_pendingConsumer_5897_) == 0)
{
uint8_t v___x_5898_; 
v___x_5898_ = 0;
v___y_5883_ = v___x_5898_;
goto v___jp_5882_;
}
else
{
uint8_t v___x_5899_; 
lean_dec_ref_known(v_pendingConsumer_5897_, 1);
v___x_5899_ = 1;
v___y_5883_ = v___x_5899_;
goto v___jp_5882_;
}
}
v___jp_5882_:
{
lean_object* v___x_5884_; lean_object* v___x_5885_; lean_object* v___x_5886_; 
v___x_5884_ = lean_box(v___y_5883_);
v___x_5885_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5885_, 0, v___x_5884_);
v___x_5886_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5886_, 0, v___x_5885_);
return v___x_5886_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0___lam__0___boxed(lean_object* v_x_5900_, lean_object* v___y_5901_){
_start:
{
lean_object* v_res_5902_; 
v_res_5902_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0___lam__0(v_x_5900_);
return v_res_5902_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0(lean_object* v_a_5904_){
_start:
{
lean_object* v___f_5906_; lean_object* v___x_5907_; uint8_t v___x_5908_; lean_object* v___x_5909_; lean_object* v___x_5910_; lean_object* v___x_5911_; lean_object* v___x_5912_; 
v___f_5906_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0___closed__0));
v___x_5907_ = lean_unsigned_to_nat(0u);
v___x_5908_ = 0;
v___x_5909_ = lean_st_ref_get(v_a_5904_);
v___x_5910_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5910_, 0, v___x_5909_);
v___x_5911_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5911_, 0, v___x_5910_);
v___x_5912_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5907_, v___x_5908_, v___x_5911_, v___f_5906_);
return v___x_5912_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0___boxed(lean_object* v_a_5913_, lean_object* v___y_5914_){
_start:
{
lean_object* v_res_5915_; 
v_res_5915_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0(v_a_5913_);
lean_dec(v_a_5913_);
return v_res_5915_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_hasInterest___lam__0(lean_object* v___y_5916_, lean_object* v_x_5917_){
_start:
{
if (lean_obj_tag(v_x_5917_) == 0)
{
lean_object* v_a_5919_; lean_object* v___x_5921_; uint8_t v_isShared_5922_; uint8_t v_isSharedCheck_5927_; 
v_a_5919_ = lean_ctor_get(v_x_5917_, 0);
v_isSharedCheck_5927_ = !lean_is_exclusive(v_x_5917_);
if (v_isSharedCheck_5927_ == 0)
{
v___x_5921_ = v_x_5917_;
v_isShared_5922_ = v_isSharedCheck_5927_;
goto v_resetjp_5920_;
}
else
{
lean_inc(v_a_5919_);
lean_dec(v_x_5917_);
v___x_5921_ = lean_box(0);
v_isShared_5922_ = v_isSharedCheck_5927_;
goto v_resetjp_5920_;
}
v_resetjp_5920_:
{
lean_object* v___x_5924_; 
if (v_isShared_5922_ == 0)
{
v___x_5924_ = v___x_5921_;
goto v_reusejp_5923_;
}
else
{
lean_object* v_reuseFailAlloc_5926_; 
v_reuseFailAlloc_5926_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5926_, 0, v_a_5919_);
v___x_5924_ = v_reuseFailAlloc_5926_;
goto v_reusejp_5923_;
}
v_reusejp_5923_:
{
lean_object* v___x_5925_; 
v___x_5925_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5925_, 0, v___x_5924_);
return v___x_5925_;
}
}
}
else
{
lean_object* v___x_5928_; 
lean_dec_ref_known(v_x_5917_, 1);
v___x_5928_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0(v___y_5916_);
return v___x_5928_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_hasInterest___lam__0___boxed(lean_object* v___y_5929_, lean_object* v_x_5930_, lean_object* v___y_5931_){
_start:
{
lean_object* v_res_5932_; 
v_res_5932_ = l_Std_Http_Body_Stream_hasInterest___lam__0(v___y_5929_, v_x_5930_);
lean_dec(v___y_5929_);
return v_res_5932_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_hasInterest___lam__1(lean_object* v___y_5933_){
_start:
{
lean_object* v___f_5935_; lean_object* v___x_5936_; uint8_t v___x_5937_; lean_object* v___x_5938_; lean_object* v___x_5939_; 
lean_inc(v___y_5933_);
v___f_5935_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_hasInterest___lam__0___boxed), 3, 1);
lean_closure_set(v___f_5935_, 0, v___y_5933_);
v___x_5936_ = lean_unsigned_to_nat(0u);
v___x_5937_ = 0;
v___x_5938_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_5933_);
v___x_5939_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5936_, v___x_5937_, v___x_5938_, v___f_5935_);
return v___x_5939_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_hasInterest___lam__1___boxed(lean_object* v___y_5940_, lean_object* v___y_5941_){
_start:
{
lean_object* v_res_5942_; 
v_res_5942_ = l_Std_Http_Body_Stream_hasInterest___lam__1(v___y_5940_);
lean_dec(v___y_5940_);
return v_res_5942_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_hasInterest(lean_object* v_stream_5944_){
_start:
{
lean_object* v___f_5946_; lean_object* v___x_5947_; 
v___f_5946_ = ((lean_object*)(l_Std_Http_Body_Stream_hasInterest___closed__0));
v___x_5947_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_5944_, v___f_5946_);
return v___x_5947_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_hasInterest___boxed(lean_object* v_stream_5948_, lean_object* v_a_5949_){
_start:
{
lean_object* v_res_5950_; 
v_res_5950_ = l_Std_Http_Body_Stream_hasInterest(v_stream_5948_);
return v_res_5950_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0___lam__0(lean_object* v_lose_5951_, lean_object* v___y_5952_, uint8_t v___x_5953_, lean_object* v_promise_5954_, lean_object* v_x_5955_){
_start:
{
if (lean_obj_tag(v_x_5955_) == 0)
{
lean_object* v_a_5957_; lean_object* v___x_5959_; uint8_t v_isShared_5960_; uint8_t v_isSharedCheck_5965_; 
lean_dec_ref(v_lose_5951_);
v_a_5957_ = lean_ctor_get(v_x_5955_, 0);
v_isSharedCheck_5965_ = !lean_is_exclusive(v_x_5955_);
if (v_isSharedCheck_5965_ == 0)
{
v___x_5959_ = v_x_5955_;
v_isShared_5960_ = v_isSharedCheck_5965_;
goto v_resetjp_5958_;
}
else
{
lean_inc(v_a_5957_);
lean_dec(v_x_5955_);
v___x_5959_ = lean_box(0);
v_isShared_5960_ = v_isSharedCheck_5965_;
goto v_resetjp_5958_;
}
v_resetjp_5958_:
{
lean_object* v___x_5962_; 
if (v_isShared_5960_ == 0)
{
v___x_5962_ = v___x_5959_;
goto v_reusejp_5961_;
}
else
{
lean_object* v_reuseFailAlloc_5964_; 
v_reuseFailAlloc_5964_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5964_, 0, v_a_5957_);
v___x_5962_ = v_reuseFailAlloc_5964_;
goto v_reusejp_5961_;
}
v_reusejp_5961_:
{
lean_object* v___x_5963_; 
v___x_5963_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5963_, 0, v___x_5962_);
return v___x_5963_;
}
}
}
else
{
lean_object* v_a_5966_; lean_object* v___x_5968_; uint8_t v_isShared_5969_; uint8_t v_isSharedCheck_5979_; 
v_a_5966_ = lean_ctor_get(v_x_5955_, 0);
v_isSharedCheck_5979_ = !lean_is_exclusive(v_x_5955_);
if (v_isSharedCheck_5979_ == 0)
{
v___x_5968_ = v_x_5955_;
v_isShared_5969_ = v_isSharedCheck_5979_;
goto v_resetjp_5967_;
}
else
{
lean_inc(v_a_5966_);
lean_dec(v_x_5955_);
v___x_5968_ = lean_box(0);
v_isShared_5969_ = v_isSharedCheck_5979_;
goto v_resetjp_5967_;
}
v_resetjp_5967_:
{
uint8_t v___x_5970_; 
v___x_5970_ = lean_unbox(v_a_5966_);
lean_dec(v_a_5966_);
if (v___x_5970_ == 0)
{
lean_object* v___x_5971_; 
lean_del_object(v___x_5968_);
lean_inc(v___y_5952_);
v___x_5971_ = lean_apply_2(v_lose_5951_, v___y_5952_, lean_box(0));
return v___x_5971_;
}
else
{
lean_object* v___x_5972_; lean_object* v___x_5974_; 
lean_dec_ref(v_lose_5951_);
v___x_5972_ = lean_box(v___x_5953_);
if (v_isShared_5969_ == 0)
{
lean_ctor_set(v___x_5968_, 0, v___x_5972_);
v___x_5974_ = v___x_5968_;
goto v_reusejp_5973_;
}
else
{
lean_object* v_reuseFailAlloc_5978_; 
v_reuseFailAlloc_5978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5978_, 0, v___x_5972_);
v___x_5974_ = v_reuseFailAlloc_5978_;
goto v_reusejp_5973_;
}
v_reusejp_5973_:
{
lean_object* v___x_5975_; lean_object* v___x_5976_; lean_object* v___x_5977_; 
v___x_5975_ = lean_io_promise_resolve(v___x_5974_, v_promise_5954_);
v___x_5976_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5976_, 0, v___x_5975_);
v___x_5977_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5977_, 0, v___x_5976_);
return v___x_5977_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0___lam__0___boxed(lean_object* v_lose_5980_, lean_object* v___y_5981_, lean_object* v___x_5982_, lean_object* v_promise_5983_, lean_object* v_x_5984_, lean_object* v___y_5985_){
_start:
{
uint8_t v___x_4309__boxed_5986_; lean_object* v_res_5987_; 
v___x_4309__boxed_5986_ = lean_unbox(v___x_5982_);
v_res_5987_ = l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0___lam__0(v_lose_5980_, v___y_5981_, v___x_4309__boxed_5986_, v_promise_5983_, v_x_5984_);
lean_dec(v_promise_5983_);
lean_dec(v___y_5981_);
return v_res_5987_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0(lean_object* v_w_5988_, lean_object* v_lose_5989_, lean_object* v___y_5990_){
_start:
{
lean_object* v_finished_5992_; lean_object* v_promise_5993_; uint8_t v___x_5994_; lean_object* v___x_5995_; lean_object* v___f_5996_; lean_object* v___x_5997_; lean_object* v___x_5998_; uint8_t v___y_6000_; uint8_t v___x_6008_; 
v_finished_5992_ = lean_ctor_get(v_w_5988_, 0);
lean_inc(v_finished_5992_);
v_promise_5993_ = lean_ctor_get(v_w_5988_, 1);
lean_inc(v_promise_5993_);
lean_dec_ref(v_w_5988_);
v___x_5994_ = 0;
v___x_5995_ = lean_box(v___x_5994_);
lean_inc(v___y_5990_);
v___f_5996_ = lean_alloc_closure((void*)(l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0___lam__0___boxed), 6, 4);
lean_closure_set(v___f_5996_, 0, v_lose_5989_);
lean_closure_set(v___f_5996_, 1, v___y_5990_);
lean_closure_set(v___f_5996_, 2, v___x_5995_);
lean_closure_set(v___f_5996_, 3, v_promise_5993_);
v___x_5997_ = lean_unsigned_to_nat(0u);
v___x_5998_ = lean_st_ref_take(v_finished_5992_);
v___x_6008_ = lean_unbox(v___x_5998_);
lean_dec(v___x_5998_);
if (v___x_6008_ == 0)
{
uint8_t v___x_6009_; 
v___x_6009_ = 1;
v___y_6000_ = v___x_6009_;
goto v___jp_5999_;
}
else
{
v___y_6000_ = v___x_5994_;
goto v___jp_5999_;
}
v___jp_5999_:
{
uint8_t v___x_6001_; lean_object* v___x_6002_; lean_object* v___x_6003_; lean_object* v___x_6004_; lean_object* v___x_6005_; lean_object* v___x_6006_; lean_object* v___x_6007_; 
v___x_6001_ = 1;
v___x_6002_ = lean_box(v___x_6001_);
v___x_6003_ = lean_st_ref_put(v_finished_5992_, v___x_6002_);
lean_dec(v_finished_5992_);
v___x_6004_ = lean_box(v___y_6000_);
v___x_6005_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6005_, 0, v___x_6004_);
v___x_6006_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6006_, 0, v___x_6005_);
v___x_6007_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5997_, v___x_5994_, v___x_6006_, v___f_5996_);
return v___x_6007_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0___boxed(lean_object* v_w_6010_, lean_object* v_lose_6011_, lean_object* v___y_6012_, lean_object* v___y_6013_){
_start:
{
lean_object* v_res_6014_; 
v_res_6014_ = l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0(v_w_6010_, v_lose_6011_, v___y_6012_);
lean_dec(v___y_6012_);
return v_res_6014_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__1(lean_object* v_w_6015_, lean_object* v_lose_6016_, lean_object* v___y_6017_){
_start:
{
lean_object* v_finished_6019_; lean_object* v_promise_6020_; uint8_t v___x_6021_; lean_object* v___x_6022_; lean_object* v___f_6023_; lean_object* v___x_6024_; uint8_t v___x_6025_; lean_object* v___x_6026_; uint8_t v___y_6028_; uint8_t v___x_6035_; 
v_finished_6019_ = lean_ctor_get(v_w_6015_, 0);
lean_inc(v_finished_6019_);
v_promise_6020_ = lean_ctor_get(v_w_6015_, 1);
lean_inc(v_promise_6020_);
lean_dec_ref(v_w_6015_);
v___x_6021_ = 1;
v___x_6022_ = lean_box(v___x_6021_);
lean_inc(v___y_6017_);
v___f_6023_ = lean_alloc_closure((void*)(l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0___lam__0___boxed), 6, 4);
lean_closure_set(v___f_6023_, 0, v_lose_6016_);
lean_closure_set(v___f_6023_, 1, v___y_6017_);
lean_closure_set(v___f_6023_, 2, v___x_6022_);
lean_closure_set(v___f_6023_, 3, v_promise_6020_);
v___x_6024_ = lean_unsigned_to_nat(0u);
v___x_6025_ = 0;
v___x_6026_ = lean_st_ref_take(v_finished_6019_);
v___x_6035_ = lean_unbox(v___x_6026_);
lean_dec(v___x_6026_);
if (v___x_6035_ == 0)
{
v___y_6028_ = v___x_6021_;
goto v___jp_6027_;
}
else
{
v___y_6028_ = v___x_6025_;
goto v___jp_6027_;
}
v___jp_6027_:
{
lean_object* v___x_6029_; lean_object* v___x_6030_; lean_object* v___x_6031_; lean_object* v___x_6032_; lean_object* v___x_6033_; lean_object* v___x_6034_; 
v___x_6029_ = lean_box(v___x_6021_);
v___x_6030_ = lean_st_ref_put(v_finished_6019_, v___x_6029_);
lean_dec(v_finished_6019_);
v___x_6031_ = lean_box(v___y_6028_);
v___x_6032_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6032_, 0, v___x_6031_);
v___x_6033_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6033_, 0, v___x_6032_);
v___x_6034_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6024_, v___x_6025_, v___x_6033_, v___f_6023_);
return v___x_6034_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__1___boxed(lean_object* v_w_6036_, lean_object* v_lose_6037_, lean_object* v___y_6038_, lean_object* v___y_6039_){
_start:
{
lean_object* v_res_6040_; 
v_res_6040_ = l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__1(v_w_6036_, v_lose_6037_, v___y_6038_);
lean_dec(v___y_6038_);
return v_res_6040_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__0(lean_object* v_x_6057_){
_start:
{
if (lean_obj_tag(v_x_6057_) == 0)
{
lean_object* v_a_6059_; lean_object* v___x_6061_; uint8_t v_isShared_6062_; uint8_t v_isSharedCheck_6067_; 
v_a_6059_ = lean_ctor_get(v_x_6057_, 0);
v_isSharedCheck_6067_ = !lean_is_exclusive(v_x_6057_);
if (v_isSharedCheck_6067_ == 0)
{
v___x_6061_ = v_x_6057_;
v_isShared_6062_ = v_isSharedCheck_6067_;
goto v_resetjp_6060_;
}
else
{
lean_inc(v_a_6059_);
lean_dec(v_x_6057_);
v___x_6061_ = lean_box(0);
v_isShared_6062_ = v_isSharedCheck_6067_;
goto v_resetjp_6060_;
}
v_resetjp_6060_:
{
lean_object* v___x_6064_; 
if (v_isShared_6062_ == 0)
{
v___x_6064_ = v___x_6061_;
goto v_reusejp_6063_;
}
else
{
lean_object* v_reuseFailAlloc_6066_; 
v_reuseFailAlloc_6066_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6066_, 0, v_a_6059_);
v___x_6064_ = v_reuseFailAlloc_6066_;
goto v_reusejp_6063_;
}
v_reusejp_6063_:
{
lean_object* v___x_6065_; 
v___x_6065_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6065_, 0, v___x_6064_);
return v___x_6065_;
}
}
}
else
{
lean_object* v_a_6068_; lean_object* v_pendingConsumer_6069_; 
v_a_6068_ = lean_ctor_get(v_x_6057_, 0);
lean_inc(v_a_6068_);
lean_dec_ref_known(v_x_6057_, 1);
v_pendingConsumer_6069_ = lean_ctor_get(v_a_6068_, 1);
if (lean_obj_tag(v_pendingConsumer_6069_) == 0)
{
lean_object* v_ended_6070_; 
v_ended_6070_ = lean_ctor_get(v_a_6068_, 4);
lean_inc(v_ended_6070_);
lean_dec(v_a_6068_);
if (lean_obj_tag(v_ended_6070_) == 0)
{
lean_object* v___x_6071_; 
v___x_6071_ = ((lean_object*)(l_Std_Http_Body_Stream_interestSelector___lam__0___closed__0));
return v___x_6071_;
}
else
{
lean_object* v___x_6072_; 
lean_dec_ref_known(v_ended_6070_, 1);
v___x_6072_ = ((lean_object*)(l_Std_Http_Body_Stream_interestSelector___lam__0___closed__3));
return v___x_6072_;
}
}
else
{
lean_object* v___x_6073_; 
lean_dec(v_a_6068_);
v___x_6073_ = ((lean_object*)(l_Std_Http_Body_Stream_interestSelector___lam__0___closed__6));
return v___x_6073_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__0___boxed(lean_object* v_x_6074_, lean_object* v___y_6075_){
_start:
{
lean_object* v_res_6076_; 
v_res_6076_ = l_Std_Http_Body_Stream_interestSelector___lam__0(v_x_6074_);
return v_res_6076_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__3(lean_object* v_waiter_6084_, lean_object* v___y_6085_, lean_object* v_x_6086_){
_start:
{
if (lean_obj_tag(v_x_6086_) == 0)
{
lean_object* v_a_6088_; lean_object* v___x_6090_; uint8_t v_isShared_6091_; uint8_t v_isSharedCheck_6096_; 
lean_dec_ref(v_waiter_6084_);
v_a_6088_ = lean_ctor_get(v_x_6086_, 0);
v_isSharedCheck_6096_ = !lean_is_exclusive(v_x_6086_);
if (v_isSharedCheck_6096_ == 0)
{
v___x_6090_ = v_x_6086_;
v_isShared_6091_ = v_isSharedCheck_6096_;
goto v_resetjp_6089_;
}
else
{
lean_inc(v_a_6088_);
lean_dec(v_x_6086_);
v___x_6090_ = lean_box(0);
v_isShared_6091_ = v_isSharedCheck_6096_;
goto v_resetjp_6089_;
}
v_resetjp_6089_:
{
lean_object* v___x_6093_; 
if (v_isShared_6091_ == 0)
{
v___x_6093_ = v___x_6090_;
goto v_reusejp_6092_;
}
else
{
lean_object* v_reuseFailAlloc_6095_; 
v_reuseFailAlloc_6095_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6095_, 0, v_a_6088_);
v___x_6093_ = v_reuseFailAlloc_6095_;
goto v_reusejp_6092_;
}
v_reusejp_6092_:
{
lean_object* v___x_6094_; 
v___x_6094_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6094_, 0, v___x_6093_);
return v___x_6094_;
}
}
}
else
{
lean_object* v_a_6097_; lean_object* v_pendingConsumer_6098_; 
v_a_6097_ = lean_ctor_get(v_x_6086_, 0);
lean_inc(v_a_6097_);
lean_dec_ref_known(v_x_6086_, 1);
v_pendingConsumer_6098_ = lean_ctor_get(v_a_6097_, 1);
lean_inc(v_pendingConsumer_6098_);
if (lean_obj_tag(v_pendingConsumer_6098_) == 0)
{
lean_object* v_ended_6099_; 
v_ended_6099_ = lean_ctor_get(v_a_6097_, 4);
lean_inc(v_ended_6099_);
if (lean_obj_tag(v_ended_6099_) == 0)
{
lean_object* v_interestWaiter_6100_; 
v_interestWaiter_6100_ = lean_ctor_get(v_a_6097_, 2);
if (lean_obj_tag(v_interestWaiter_6100_) == 0)
{
lean_object* v_pendingProducer_6101_; lean_object* v_closedWaiter_6102_; lean_object* v_knownSize_6103_; lean_object* v_pendingIncomplete_6104_; uint8_t v_closeAfterProducer_6105_; lean_object* v___x_6107_; uint8_t v_isShared_6108_; uint8_t v_isSharedCheck_6115_; 
v_pendingProducer_6101_ = lean_ctor_get(v_a_6097_, 0);
v_closedWaiter_6102_ = lean_ctor_get(v_a_6097_, 3);
v_knownSize_6103_ = lean_ctor_get(v_a_6097_, 5);
v_pendingIncomplete_6104_ = lean_ctor_get(v_a_6097_, 6);
v_closeAfterProducer_6105_ = lean_ctor_get_uint8(v_a_6097_, sizeof(void*)*7);
v_isSharedCheck_6115_ = !lean_is_exclusive(v_a_6097_);
if (v_isSharedCheck_6115_ == 0)
{
lean_object* v_unused_6116_; lean_object* v_unused_6117_; lean_object* v_unused_6118_; 
v_unused_6116_ = lean_ctor_get(v_a_6097_, 4);
lean_dec(v_unused_6116_);
v_unused_6117_ = lean_ctor_get(v_a_6097_, 2);
lean_dec(v_unused_6117_);
v_unused_6118_ = lean_ctor_get(v_a_6097_, 1);
lean_dec(v_unused_6118_);
v___x_6107_ = v_a_6097_;
v_isShared_6108_ = v_isSharedCheck_6115_;
goto v_resetjp_6106_;
}
else
{
lean_inc(v_pendingIncomplete_6104_);
lean_inc(v_knownSize_6103_);
lean_inc(v_closedWaiter_6102_);
lean_inc(v_pendingProducer_6101_);
lean_dec(v_a_6097_);
v___x_6107_ = lean_box(0);
v_isShared_6108_ = v_isSharedCheck_6115_;
goto v_resetjp_6106_;
}
v_resetjp_6106_:
{
lean_object* v___x_6109_; lean_object* v___x_6111_; 
v___x_6109_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6109_, 0, v_waiter_6084_);
if (v_isShared_6108_ == 0)
{
lean_ctor_set(v___x_6107_, 2, v___x_6109_);
v___x_6111_ = v___x_6107_;
goto v_reusejp_6110_;
}
else
{
lean_object* v_reuseFailAlloc_6114_; 
v_reuseFailAlloc_6114_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_6114_, 0, v_pendingProducer_6101_);
lean_ctor_set(v_reuseFailAlloc_6114_, 1, v_pendingConsumer_6098_);
lean_ctor_set(v_reuseFailAlloc_6114_, 2, v___x_6109_);
lean_ctor_set(v_reuseFailAlloc_6114_, 3, v_closedWaiter_6102_);
lean_ctor_set(v_reuseFailAlloc_6114_, 4, v_ended_6099_);
lean_ctor_set(v_reuseFailAlloc_6114_, 5, v_knownSize_6103_);
lean_ctor_set(v_reuseFailAlloc_6114_, 6, v_pendingIncomplete_6104_);
lean_ctor_set_uint8(v_reuseFailAlloc_6114_, sizeof(void*)*7, v_closeAfterProducer_6105_);
v___x_6111_ = v_reuseFailAlloc_6114_;
goto v_reusejp_6110_;
}
v_reusejp_6110_:
{
lean_object* v___x_6112_; lean_object* v___x_6113_; 
v___x_6112_ = lean_st_ref_swap(v___y_6085_, v___x_6111_);
lean_dec(v___x_6112_);
v___x_6113_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_6113_;
}
}
}
else
{
lean_object* v___x_6119_; 
lean_dec(v_a_6097_);
lean_dec_ref(v_waiter_6084_);
v___x_6119_ = ((lean_object*)(l_Std_Http_Body_Stream_interestSelector___lam__3___closed__3));
return v___x_6119_;
}
}
else
{
lean_object* v___f_6120_; lean_object* v___x_6121_; 
lean_dec_ref_known(v_ended_6099_, 1);
lean_dec(v_a_6097_);
v___f_6120_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6___closed__0));
v___x_6121_ = l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0(v_waiter_6084_, v___f_6120_, v___y_6085_);
return v___x_6121_;
}
}
else
{
lean_object* v___f_6122_; lean_object* v___x_6123_; 
lean_dec_ref_known(v_pendingConsumer_6098_, 1);
lean_dec(v_a_6097_);
v___f_6122_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6___closed__0));
v___x_6123_ = l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__1(v_waiter_6084_, v___f_6122_, v___y_6085_);
return v___x_6123_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__3___boxed(lean_object* v_waiter_6124_, lean_object* v___y_6125_, lean_object* v_x_6126_, lean_object* v___y_6127_){
_start:
{
lean_object* v_res_6128_; 
v_res_6128_ = l_Std_Http_Body_Stream_interestSelector___lam__3(v_waiter_6124_, v___y_6125_, v_x_6126_);
lean_dec(v___y_6125_);
return v_res_6128_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__1(lean_object* v___y_6129_, lean_object* v___f_6130_, lean_object* v_x_6131_){
_start:
{
if (lean_obj_tag(v_x_6131_) == 0)
{
lean_object* v___x_6133_; 
lean_dec_ref(v___f_6130_);
v___x_6133_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6133_, 0, v_x_6131_);
return v___x_6133_;
}
else
{
lean_object* v___x_6135_; uint8_t v_isShared_6136_; uint8_t v_isSharedCheck_6145_; 
v_isSharedCheck_6145_ = !lean_is_exclusive(v_x_6131_);
if (v_isSharedCheck_6145_ == 0)
{
lean_object* v_unused_6146_; 
v_unused_6146_ = lean_ctor_get(v_x_6131_, 0);
lean_dec(v_unused_6146_);
v___x_6135_ = v_x_6131_;
v_isShared_6136_ = v_isSharedCheck_6145_;
goto v_resetjp_6134_;
}
else
{
lean_dec(v_x_6131_);
v___x_6135_ = lean_box(0);
v_isShared_6136_ = v_isSharedCheck_6145_;
goto v_resetjp_6134_;
}
v_resetjp_6134_:
{
lean_object* v___x_6137_; uint8_t v___x_6138_; lean_object* v___x_6139_; lean_object* v___x_6141_; 
v___x_6137_ = lean_unsigned_to_nat(0u);
v___x_6138_ = 0;
v___x_6139_ = lean_st_ref_get(v___y_6129_);
if (v_isShared_6136_ == 0)
{
lean_ctor_set(v___x_6135_, 0, v___x_6139_);
v___x_6141_ = v___x_6135_;
goto v_reusejp_6140_;
}
else
{
lean_object* v_reuseFailAlloc_6144_; 
v_reuseFailAlloc_6144_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6144_, 0, v___x_6139_);
v___x_6141_ = v_reuseFailAlloc_6144_;
goto v_reusejp_6140_;
}
v_reusejp_6140_:
{
lean_object* v___x_6142_; lean_object* v___x_6143_; 
v___x_6142_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6142_, 0, v___x_6141_);
v___x_6143_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6137_, v___x_6138_, v___x_6142_, v___f_6130_);
return v___x_6143_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__1___boxed(lean_object* v___y_6147_, lean_object* v___f_6148_, lean_object* v_x_6149_, lean_object* v___y_6150_){
_start:
{
lean_object* v_res_6151_; 
v_res_6151_ = l_Std_Http_Body_Stream_interestSelector___lam__1(v___y_6147_, v___f_6148_, v_x_6149_);
lean_dec(v___y_6147_);
return v_res_6151_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__2(lean_object* v_waiter_6152_, lean_object* v___y_6153_){
_start:
{
lean_object* v___f_6155_; lean_object* v___f_6156_; lean_object* v___x_6157_; uint8_t v___x_6158_; lean_object* v___x_6159_; lean_object* v___x_6160_; 
lean_inc_n(v___y_6153_, 2);
v___f_6155_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_interestSelector___lam__3___boxed), 4, 2);
lean_closure_set(v___f_6155_, 0, v_waiter_6152_);
lean_closure_set(v___f_6155_, 1, v___y_6153_);
v___f_6156_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_interestSelector___lam__1___boxed), 4, 2);
lean_closure_set(v___f_6156_, 0, v___y_6153_);
lean_closure_set(v___f_6156_, 1, v___f_6155_);
v___x_6157_ = lean_unsigned_to_nat(0u);
v___x_6158_ = 0;
v___x_6159_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_6153_);
v___x_6160_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6157_, v___x_6158_, v___x_6159_, v___f_6156_);
return v___x_6160_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__2___boxed(lean_object* v_waiter_6161_, lean_object* v___y_6162_, lean_object* v___y_6163_){
_start:
{
lean_object* v_res_6164_; 
v_res_6164_ = l_Std_Http_Body_Stream_interestSelector___lam__2(v_waiter_6161_, v___y_6162_);
lean_dec(v___y_6162_);
return v_res_6164_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__4(lean_object* v_stream_6165_, lean_object* v_waiter_6166_){
_start:
{
lean_object* v___f_6168_; lean_object* v___x_6169_; 
v___f_6168_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_interestSelector___lam__2___boxed), 3, 1);
lean_closure_set(v___f_6168_, 0, v_waiter_6166_);
v___x_6169_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_6165_, v___f_6168_);
return v___x_6169_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__4___boxed(lean_object* v_stream_6170_, lean_object* v_waiter_6171_, lean_object* v___y_6172_){
_start:
{
lean_object* v_res_6173_; 
v_res_6173_ = l_Std_Http_Body_Stream_interestSelector___lam__4(v_stream_6170_, v_waiter_6171_);
return v_res_6173_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__5(lean_object* v___y_6174_, lean_object* v___f_6175_, lean_object* v_x_6176_){
_start:
{
if (lean_obj_tag(v_x_6176_) == 0)
{
lean_object* v_a_6178_; lean_object* v___x_6180_; uint8_t v_isShared_6181_; uint8_t v_isSharedCheck_6186_; 
lean_dec_ref(v___f_6175_);
v_a_6178_ = lean_ctor_get(v_x_6176_, 0);
v_isSharedCheck_6186_ = !lean_is_exclusive(v_x_6176_);
if (v_isSharedCheck_6186_ == 0)
{
v___x_6180_ = v_x_6176_;
v_isShared_6181_ = v_isSharedCheck_6186_;
goto v_resetjp_6179_;
}
else
{
lean_inc(v_a_6178_);
lean_dec(v_x_6176_);
v___x_6180_ = lean_box(0);
v_isShared_6181_ = v_isSharedCheck_6186_;
goto v_resetjp_6179_;
}
v_resetjp_6179_:
{
lean_object* v___x_6183_; 
if (v_isShared_6181_ == 0)
{
v___x_6183_ = v___x_6180_;
goto v_reusejp_6182_;
}
else
{
lean_object* v_reuseFailAlloc_6185_; 
v_reuseFailAlloc_6185_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6185_, 0, v_a_6178_);
v___x_6183_ = v_reuseFailAlloc_6185_;
goto v_reusejp_6182_;
}
v_reusejp_6182_:
{
lean_object* v___x_6184_; 
v___x_6184_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6184_, 0, v___x_6183_);
return v___x_6184_;
}
}
}
else
{
lean_object* v___x_6188_; uint8_t v_isShared_6189_; uint8_t v_isSharedCheck_6198_; 
v_isSharedCheck_6198_ = !lean_is_exclusive(v_x_6176_);
if (v_isSharedCheck_6198_ == 0)
{
lean_object* v_unused_6199_; 
v_unused_6199_ = lean_ctor_get(v_x_6176_, 0);
lean_dec(v_unused_6199_);
v___x_6188_ = v_x_6176_;
v_isShared_6189_ = v_isSharedCheck_6198_;
goto v_resetjp_6187_;
}
else
{
lean_dec(v_x_6176_);
v___x_6188_ = lean_box(0);
v_isShared_6189_ = v_isSharedCheck_6198_;
goto v_resetjp_6187_;
}
v_resetjp_6187_:
{
lean_object* v___x_6190_; uint8_t v___x_6191_; lean_object* v___x_6192_; lean_object* v___x_6194_; 
v___x_6190_ = lean_unsigned_to_nat(0u);
v___x_6191_ = 0;
v___x_6192_ = lean_st_ref_get(v___y_6174_);
if (v_isShared_6189_ == 0)
{
lean_ctor_set(v___x_6188_, 0, v___x_6192_);
v___x_6194_ = v___x_6188_;
goto v_reusejp_6193_;
}
else
{
lean_object* v_reuseFailAlloc_6197_; 
v_reuseFailAlloc_6197_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6197_, 0, v___x_6192_);
v___x_6194_ = v_reuseFailAlloc_6197_;
goto v_reusejp_6193_;
}
v_reusejp_6193_:
{
lean_object* v___x_6195_; lean_object* v___x_6196_; 
v___x_6195_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6195_, 0, v___x_6194_);
v___x_6196_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6190_, v___x_6191_, v___x_6195_, v___f_6175_);
return v___x_6196_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__5___boxed(lean_object* v___y_6200_, lean_object* v___f_6201_, lean_object* v_x_6202_, lean_object* v___y_6203_){
_start:
{
lean_object* v_res_6204_; 
v_res_6204_ = l_Std_Http_Body_Stream_interestSelector___lam__5(v___y_6200_, v___f_6201_, v_x_6202_);
lean_dec(v___y_6200_);
return v_res_6204_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__6(lean_object* v___f_6205_, lean_object* v___y_6206_){
_start:
{
lean_object* v___f_6208_; lean_object* v___x_6209_; uint8_t v___x_6210_; lean_object* v___x_6211_; lean_object* v___x_6212_; 
lean_inc(v___y_6206_);
v___f_6208_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_interestSelector___lam__5___boxed), 4, 2);
lean_closure_set(v___f_6208_, 0, v___y_6206_);
lean_closure_set(v___f_6208_, 1, v___f_6205_);
v___x_6209_ = lean_unsigned_to_nat(0u);
v___x_6210_ = 0;
v___x_6211_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_6206_);
v___x_6212_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6209_, v___x_6210_, v___x_6211_, v___f_6208_);
return v___x_6212_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__6___boxed(lean_object* v___f_6213_, lean_object* v___y_6214_, lean_object* v___y_6215_){
_start:
{
lean_object* v_res_6216_; 
v_res_6216_ = l_Std_Http_Body_Stream_interestSelector___lam__6(v___f_6213_, v___y_6214_);
lean_dec(v___y_6214_);
return v_res_6216_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector(lean_object* v_stream_6220_){
_start:
{
lean_object* v___f_6221_; lean_object* v___f_6222_; lean_object* v___f_6223_; lean_object* v___x_6224_; lean_object* v___x_6225_; lean_object* v___x_6226_; 
v___f_6221_ = ((lean_object*)(l_Std_Http_Body_Stream_recvSelector___closed__0));
lean_inc_ref_n(v_stream_6220_, 2);
v___f_6222_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_interestSelector___lam__4___boxed), 3, 1);
lean_closure_set(v___f_6222_, 0, v_stream_6220_);
v___f_6223_ = ((lean_object*)(l_Std_Http_Body_Stream_interestSelector___closed__1));
v___x_6224_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___boxed), 5, 4);
lean_closure_set(v___x_6224_, 0, lean_box(0));
lean_closure_set(v___x_6224_, 1, lean_box(0));
lean_closure_set(v___x_6224_, 2, v_stream_6220_);
lean_closure_set(v___x_6224_, 3, v___f_6223_);
v___x_6225_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___boxed), 5, 4);
lean_closure_set(v___x_6225_, 0, lean_box(0));
lean_closure_set(v___x_6225_, 1, lean_box(0));
lean_closure_set(v___x_6225_, 2, v_stream_6220_);
lean_closure_set(v___x_6225_, 3, v___f_6221_);
v___x_6226_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6226_, 0, v___x_6224_);
lean_ctor_set(v___x_6226_, 1, v___f_6222_);
lean_ctor_set(v___x_6226_, 2, v___x_6225_);
return v___x_6226_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__1(lean_object* v_waiter_6234_, lean_object* v___y_6235_, lean_object* v_x_6236_){
_start:
{
if (lean_obj_tag(v_x_6236_) == 0)
{
lean_object* v_a_6238_; lean_object* v___x_6240_; uint8_t v_isShared_6241_; uint8_t v_isSharedCheck_6246_; 
lean_dec_ref(v_waiter_6234_);
v_a_6238_ = lean_ctor_get(v_x_6236_, 0);
v_isSharedCheck_6246_ = !lean_is_exclusive(v_x_6236_);
if (v_isSharedCheck_6246_ == 0)
{
v___x_6240_ = v_x_6236_;
v_isShared_6241_ = v_isSharedCheck_6246_;
goto v_resetjp_6239_;
}
else
{
lean_inc(v_a_6238_);
lean_dec(v_x_6236_);
v___x_6240_ = lean_box(0);
v_isShared_6241_ = v_isSharedCheck_6246_;
goto v_resetjp_6239_;
}
v_resetjp_6239_:
{
lean_object* v___x_6243_; 
if (v_isShared_6241_ == 0)
{
v___x_6243_ = v___x_6240_;
goto v_reusejp_6242_;
}
else
{
lean_object* v_reuseFailAlloc_6245_; 
v_reuseFailAlloc_6245_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6245_, 0, v_a_6238_);
v___x_6243_ = v_reuseFailAlloc_6245_;
goto v_reusejp_6242_;
}
v_reusejp_6242_:
{
lean_object* v___x_6244_; 
v___x_6244_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6244_, 0, v___x_6243_);
return v___x_6244_;
}
}
}
else
{
lean_object* v_a_6247_; lean_object* v_ended_6248_; 
v_a_6247_ = lean_ctor_get(v_x_6236_, 0);
lean_inc(v_a_6247_);
lean_dec_ref_known(v_x_6236_, 1);
v_ended_6248_ = lean_ctor_get(v_a_6247_, 4);
lean_inc(v_ended_6248_);
if (lean_obj_tag(v_ended_6248_) == 0)
{
lean_object* v_closedWaiter_6249_; 
v_closedWaiter_6249_ = lean_ctor_get(v_a_6247_, 3);
if (lean_obj_tag(v_closedWaiter_6249_) == 0)
{
lean_object* v_pendingProducer_6250_; lean_object* v_pendingConsumer_6251_; lean_object* v_interestWaiter_6252_; lean_object* v_knownSize_6253_; lean_object* v_pendingIncomplete_6254_; uint8_t v_closeAfterProducer_6255_; lean_object* v___x_6257_; uint8_t v_isShared_6258_; uint8_t v_isSharedCheck_6265_; 
v_pendingProducer_6250_ = lean_ctor_get(v_a_6247_, 0);
v_pendingConsumer_6251_ = lean_ctor_get(v_a_6247_, 1);
v_interestWaiter_6252_ = lean_ctor_get(v_a_6247_, 2);
v_knownSize_6253_ = lean_ctor_get(v_a_6247_, 5);
v_pendingIncomplete_6254_ = lean_ctor_get(v_a_6247_, 6);
v_closeAfterProducer_6255_ = lean_ctor_get_uint8(v_a_6247_, sizeof(void*)*7);
v_isSharedCheck_6265_ = !lean_is_exclusive(v_a_6247_);
if (v_isSharedCheck_6265_ == 0)
{
lean_object* v_unused_6266_; lean_object* v_unused_6267_; 
v_unused_6266_ = lean_ctor_get(v_a_6247_, 4);
lean_dec(v_unused_6266_);
v_unused_6267_ = lean_ctor_get(v_a_6247_, 3);
lean_dec(v_unused_6267_);
v___x_6257_ = v_a_6247_;
v_isShared_6258_ = v_isSharedCheck_6265_;
goto v_resetjp_6256_;
}
else
{
lean_inc(v_pendingIncomplete_6254_);
lean_inc(v_knownSize_6253_);
lean_inc(v_interestWaiter_6252_);
lean_inc(v_pendingConsumer_6251_);
lean_inc(v_pendingProducer_6250_);
lean_dec(v_a_6247_);
v___x_6257_ = lean_box(0);
v_isShared_6258_ = v_isSharedCheck_6265_;
goto v_resetjp_6256_;
}
v_resetjp_6256_:
{
lean_object* v___x_6259_; lean_object* v___x_6261_; 
v___x_6259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6259_, 0, v_waiter_6234_);
if (v_isShared_6258_ == 0)
{
lean_ctor_set(v___x_6257_, 3, v___x_6259_);
v___x_6261_ = v___x_6257_;
goto v_reusejp_6260_;
}
else
{
lean_object* v_reuseFailAlloc_6264_; 
v_reuseFailAlloc_6264_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_6264_, 0, v_pendingProducer_6250_);
lean_ctor_set(v_reuseFailAlloc_6264_, 1, v_pendingConsumer_6251_);
lean_ctor_set(v_reuseFailAlloc_6264_, 2, v_interestWaiter_6252_);
lean_ctor_set(v_reuseFailAlloc_6264_, 3, v___x_6259_);
lean_ctor_set(v_reuseFailAlloc_6264_, 4, v_ended_6248_);
lean_ctor_set(v_reuseFailAlloc_6264_, 5, v_knownSize_6253_);
lean_ctor_set(v_reuseFailAlloc_6264_, 6, v_pendingIncomplete_6254_);
lean_ctor_set_uint8(v_reuseFailAlloc_6264_, sizeof(void*)*7, v_closeAfterProducer_6255_);
v___x_6261_ = v_reuseFailAlloc_6264_;
goto v_reusejp_6260_;
}
v_reusejp_6260_:
{
lean_object* v___x_6262_; lean_object* v___x_6263_; 
v___x_6262_ = lean_st_ref_swap(v___y_6235_, v___x_6261_);
lean_dec(v___x_6262_);
v___x_6263_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_6263_;
}
}
}
else
{
lean_object* v___x_6268_; 
lean_dec(v_a_6247_);
lean_dec_ref(v_waiter_6234_);
v___x_6268_ = ((lean_object*)(l_Std_Http_Body_Stream_closedSelector___lam__1___closed__3));
return v___x_6268_;
}
}
else
{
lean_object* v___f_6269_; lean_object* v___x_6270_; 
lean_dec_ref_known(v_ended_6248_, 1);
lean_dec(v_a_6247_);
v___f_6269_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6___closed__0));
v___x_6270_ = l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4(v_waiter_6234_, v___f_6269_, v___y_6235_);
return v___x_6270_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__1___boxed(lean_object* v_waiter_6271_, lean_object* v___y_6272_, lean_object* v_x_6273_, lean_object* v___y_6274_){
_start:
{
lean_object* v_res_6275_; 
v_res_6275_ = l_Std_Http_Body_Stream_closedSelector___lam__1(v_waiter_6271_, v___y_6272_, v_x_6273_);
lean_dec(v___y_6272_);
return v_res_6275_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__2(lean_object* v_waiter_6276_, lean_object* v___y_6277_){
_start:
{
lean_object* v___f_6279_; lean_object* v___f_6280_; lean_object* v___x_6281_; uint8_t v___x_6282_; lean_object* v___x_6283_; lean_object* v___x_6284_; 
lean_inc_n(v___y_6277_, 2);
v___f_6279_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_closedSelector___lam__1___boxed), 4, 2);
lean_closure_set(v___f_6279_, 0, v_waiter_6276_);
lean_closure_set(v___f_6279_, 1, v___y_6277_);
v___f_6280_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_interestSelector___lam__1___boxed), 4, 2);
lean_closure_set(v___f_6280_, 0, v___y_6277_);
lean_closure_set(v___f_6280_, 1, v___f_6279_);
v___x_6281_ = lean_unsigned_to_nat(0u);
v___x_6282_ = 0;
v___x_6283_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_6277_);
v___x_6284_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6281_, v___x_6282_, v___x_6283_, v___f_6280_);
return v___x_6284_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__2___boxed(lean_object* v_waiter_6285_, lean_object* v___y_6286_, lean_object* v___y_6287_){
_start:
{
lean_object* v_res_6288_; 
v_res_6288_ = l_Std_Http_Body_Stream_closedSelector___lam__2(v_waiter_6285_, v___y_6286_);
lean_dec(v___y_6286_);
return v_res_6288_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__0(lean_object* v_stream_6289_, lean_object* v_waiter_6290_){
_start:
{
lean_object* v___f_6292_; lean_object* v___x_6293_; 
v___f_6292_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_closedSelector___lam__2___boxed), 3, 1);
lean_closure_set(v___f_6292_, 0, v_waiter_6290_);
v___x_6293_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_6289_, v___f_6292_);
return v___x_6293_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__0___boxed(lean_object* v_stream_6294_, lean_object* v_waiter_6295_, lean_object* v___y_6296_){
_start:
{
lean_object* v_res_6297_; 
v_res_6297_ = l_Std_Http_Body_Stream_closedSelector___lam__0(v_stream_6294_, v_waiter_6295_);
return v_res_6297_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__3(lean_object* v_x_6300_){
_start:
{
lean_object* v___y_6303_; 
if (lean_obj_tag(v_x_6300_) == 0)
{
lean_object* v_a_6306_; lean_object* v___x_6308_; uint8_t v_isShared_6309_; uint8_t v_isSharedCheck_6314_; 
v_a_6306_ = lean_ctor_get(v_x_6300_, 0);
v_isSharedCheck_6314_ = !lean_is_exclusive(v_x_6300_);
if (v_isSharedCheck_6314_ == 0)
{
v___x_6308_ = v_x_6300_;
v_isShared_6309_ = v_isSharedCheck_6314_;
goto v_resetjp_6307_;
}
else
{
lean_inc(v_a_6306_);
lean_dec(v_x_6300_);
v___x_6308_ = lean_box(0);
v_isShared_6309_ = v_isSharedCheck_6314_;
goto v_resetjp_6307_;
}
v_resetjp_6307_:
{
lean_object* v___x_6311_; 
if (v_isShared_6309_ == 0)
{
v___x_6311_ = v___x_6308_;
goto v_reusejp_6310_;
}
else
{
lean_object* v_reuseFailAlloc_6313_; 
v_reuseFailAlloc_6313_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6313_, 0, v_a_6306_);
v___x_6311_ = v_reuseFailAlloc_6313_;
goto v_reusejp_6310_;
}
v_reusejp_6310_:
{
lean_object* v___x_6312_; 
v___x_6312_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6312_, 0, v___x_6311_);
return v___x_6312_;
}
}
}
else
{
lean_object* v_a_6315_; lean_object* v_ended_6316_; 
v_a_6315_ = lean_ctor_get(v_x_6300_, 0);
lean_inc(v_a_6315_);
lean_dec_ref_known(v_x_6300_, 1);
v_ended_6316_ = lean_ctor_get(v_a_6315_, 4);
lean_inc(v_ended_6316_);
lean_dec(v_a_6315_);
if (lean_obj_tag(v_ended_6316_) == 0)
{
lean_object* v___x_6317_; 
v___x_6317_ = lean_box(0);
v___y_6303_ = v___x_6317_;
goto v___jp_6302_;
}
else
{
lean_object* v___x_6318_; 
lean_dec_ref_known(v_ended_6316_, 1);
v___x_6318_ = ((lean_object*)(l_Std_Http_Body_Stream_closedSelector___lam__3___closed__0));
v___y_6303_ = v___x_6318_;
goto v___jp_6302_;
}
}
v___jp_6302_:
{
lean_object* v___x_6304_; lean_object* v___x_6305_; 
lean_inc(v___y_6303_);
v___x_6304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6304_, 0, v___y_6303_);
v___x_6305_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6305_, 0, v___x_6304_);
return v___x_6305_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__3___boxed(lean_object* v_x_6319_, lean_object* v___y_6320_){
_start:
{
lean_object* v_res_6321_; 
v_res_6321_ = l_Std_Http_Body_Stream_closedSelector___lam__3(v_x_6319_);
return v_res_6321_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__4(lean_object* v___f_6322_, lean_object* v___y_6323_){
_start:
{
lean_object* v___x_6325_; uint8_t v___x_6326_; lean_object* v___x_6327_; lean_object* v___x_6328_; lean_object* v___x_6329_; lean_object* v___x_6330_; 
v___x_6325_ = lean_unsigned_to_nat(0u);
v___x_6326_ = 0;
v___x_6327_ = lean_st_ref_get(v___y_6323_);
v___x_6328_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6328_, 0, v___x_6327_);
v___x_6329_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6329_, 0, v___x_6328_);
v___x_6330_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6325_, v___x_6326_, v___x_6329_, v___f_6322_);
return v___x_6330_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__4___boxed(lean_object* v___f_6331_, lean_object* v___y_6332_, lean_object* v___y_6333_){
_start:
{
lean_object* v_res_6334_; 
v_res_6334_ = l_Std_Http_Body_Stream_closedSelector___lam__4(v___f_6331_, v___y_6332_);
lean_dec(v___y_6332_);
return v_res_6334_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector(lean_object* v_stream_6338_){
_start:
{
lean_object* v___f_6339_; lean_object* v___f_6340_; lean_object* v___f_6341_; lean_object* v___x_6342_; lean_object* v___x_6343_; lean_object* v___x_6344_; 
lean_inc_ref_n(v_stream_6338_, 2);
v___f_6339_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_closedSelector___lam__0___boxed), 3, 1);
lean_closure_set(v___f_6339_, 0, v_stream_6338_);
v___f_6340_ = ((lean_object*)(l_Std_Http_Body_Stream_closedSelector___closed__1));
v___f_6341_ = ((lean_object*)(l_Std_Http_Body_Stream_recvSelector___closed__0));
v___x_6342_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___boxed), 5, 4);
lean_closure_set(v___x_6342_, 0, lean_box(0));
lean_closure_set(v___x_6342_, 1, lean_box(0));
lean_closure_set(v___x_6342_, 2, v_stream_6338_);
lean_closure_set(v___x_6342_, 3, v___f_6340_);
v___x_6343_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___boxed), 5, 4);
lean_closure_set(v___x_6343_, 0, lean_box(0));
lean_closure_set(v___x_6343_, 1, lean_box(0));
lean_closure_set(v___x_6343_, 2, v_stream_6338_);
lean_closure_set(v___x_6343_, 3, v___f_6341_);
v___x_6344_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6344_, 0, v___x_6342_);
lean_ctor_set(v___x_6344_, 1, v___f_6339_);
lean_ctor_set(v___x_6344_, 2, v___x_6343_);
return v___x_6344_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__0(lean_object* v_x_6345_, lean_object* v_x_6346_){
_start:
{
if (lean_obj_tag(v_x_6346_) == 0)
{
lean_object* v_a_6348_; lean_object* v___x_6350_; uint8_t v_isShared_6351_; uint8_t v_isSharedCheck_6356_; 
lean_dec_ref(v_x_6345_);
v_a_6348_ = lean_ctor_get(v_x_6346_, 0);
v_isSharedCheck_6356_ = !lean_is_exclusive(v_x_6346_);
if (v_isSharedCheck_6356_ == 0)
{
v___x_6350_ = v_x_6346_;
v_isShared_6351_ = v_isSharedCheck_6356_;
goto v_resetjp_6349_;
}
else
{
lean_inc(v_a_6348_);
lean_dec(v_x_6346_);
v___x_6350_ = lean_box(0);
v_isShared_6351_ = v_isSharedCheck_6356_;
goto v_resetjp_6349_;
}
v_resetjp_6349_:
{
lean_object* v___x_6353_; 
if (v_isShared_6351_ == 0)
{
v___x_6353_ = v___x_6350_;
goto v_reusejp_6352_;
}
else
{
lean_object* v_reuseFailAlloc_6355_; 
v_reuseFailAlloc_6355_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6355_, 0, v_a_6348_);
v___x_6353_ = v_reuseFailAlloc_6355_;
goto v_reusejp_6352_;
}
v_reusejp_6352_:
{
lean_object* v___x_6354_; 
v___x_6354_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6354_, 0, v___x_6353_);
return v___x_6354_;
}
}
}
else
{
lean_object* v___x_6357_; 
lean_dec_ref_known(v_x_6346_, 1);
v___x_6357_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6357_, 0, v_x_6345_);
return v___x_6357_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__0___boxed(lean_object* v_x_6358_, lean_object* v_x_6359_, lean_object* v___y_6360_){
_start:
{
lean_object* v_res_6361_; 
v_res_6361_ = l_Std_Http_Body_stream___lam__0(v_x_6358_, v_x_6359_);
return v_res_6361_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__1(lean_object* v_a_6362_, lean_object* v_x_6363_){
_start:
{
if (lean_obj_tag(v_x_6363_) == 0)
{
lean_object* v_a_6365_; lean_object* v___x_6366_; 
v_a_6365_ = lean_ctor_get(v_x_6363_, 0);
lean_inc(v_a_6365_);
lean_dec_ref_known(v_x_6363_, 1);
v___x_6366_ = l_Std_Http_Body_Stream_closeWithError(v_a_6362_, v_a_6365_);
return v___x_6366_;
}
else
{
lean_object* v___x_6367_; 
lean_dec_ref(v_a_6362_);
v___x_6367_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6367_, 0, v_x_6363_);
return v___x_6367_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__1___boxed(lean_object* v_a_6368_, lean_object* v_x_6369_, lean_object* v___y_6370_){
_start:
{
lean_object* v_res_6371_; 
v_res_6371_ = l_Std_Http_Body_stream___lam__1(v_a_6368_, v_x_6369_);
return v_res_6371_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__2(lean_object* v_a_6372_, lean_object* v_x_6373_){
_start:
{
if (lean_obj_tag(v_x_6373_) == 0)
{
lean_object* v___x_6375_; 
lean_dec_ref(v_a_6372_);
v___x_6375_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6375_, 0, v_x_6373_);
return v___x_6375_;
}
else
{
lean_object* v___x_6376_; 
lean_dec_ref_known(v_x_6373_, 1);
v___x_6376_ = l_Std_Http_Body_Stream_close(v_a_6372_);
return v___x_6376_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__2___boxed(lean_object* v_a_6377_, lean_object* v_x_6378_, lean_object* v___y_6379_){
_start:
{
lean_object* v_res_6380_; 
v_res_6380_ = l_Std_Http_Body_stream___lam__2(v_a_6377_, v_x_6378_);
return v_res_6380_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__3(lean_object* v_gen_6381_, lean_object* v_a_6382_, lean_object* v___x_6383_, uint8_t v___x_6384_, lean_object* v___f_6385_, lean_object* v___f_6386_){
_start:
{
lean_object* v___x_6388_; lean_object* v___x_6389_; lean_object* v___x_6390_; 
v___x_6388_ = lean_apply_2(v_gen_6381_, v_a_6382_, lean_box(0));
lean_inc(v___x_6383_);
v___x_6389_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6383_, v___x_6384_, v___x_6388_, v___f_6385_);
v___x_6390_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6383_, v___x_6384_, v___x_6389_, v___f_6386_);
return v___x_6390_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__3___boxed(lean_object* v_gen_6391_, lean_object* v_a_6392_, lean_object* v___x_6393_, lean_object* v___x_6394_, lean_object* v___f_6395_, lean_object* v___f_6396_, lean_object* v___y_6397_){
_start:
{
uint8_t v___x_1068__boxed_6398_; lean_object* v_res_6399_; 
v___x_1068__boxed_6398_ = lean_unbox(v___x_6394_);
v_res_6399_ = l_Std_Http_Body_stream___lam__3(v_gen_6391_, v_a_6392_, v___x_6393_, v___x_1068__boxed_6398_, v___f_6395_, v___f_6396_);
return v_res_6399_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__4(lean_object* v_gen_6400_, lean_object* v_a_6401_, lean_object* v___f_6402_, lean_object* v___f_6403_, lean_object* v___f_6404_, lean_object* v_x_6405_){
_start:
{
if (lean_obj_tag(v_x_6405_) == 0)
{
lean_object* v_a_6407_; lean_object* v___x_6409_; uint8_t v_isShared_6410_; uint8_t v_isSharedCheck_6415_; 
lean_dec_ref(v___f_6404_);
lean_dec_ref(v___f_6403_);
lean_dec_ref(v___f_6402_);
lean_dec_ref(v_a_6401_);
lean_dec_ref(v_gen_6400_);
v_a_6407_ = lean_ctor_get(v_x_6405_, 0);
v_isSharedCheck_6415_ = !lean_is_exclusive(v_x_6405_);
if (v_isSharedCheck_6415_ == 0)
{
v___x_6409_ = v_x_6405_;
v_isShared_6410_ = v_isSharedCheck_6415_;
goto v_resetjp_6408_;
}
else
{
lean_inc(v_a_6407_);
lean_dec(v_x_6405_);
v___x_6409_ = lean_box(0);
v_isShared_6410_ = v_isSharedCheck_6415_;
goto v_resetjp_6408_;
}
v_resetjp_6408_:
{
lean_object* v___x_6412_; 
if (v_isShared_6410_ == 0)
{
v___x_6412_ = v___x_6409_;
goto v_reusejp_6411_;
}
else
{
lean_object* v_reuseFailAlloc_6414_; 
v_reuseFailAlloc_6414_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6414_, 0, v_a_6407_);
v___x_6412_ = v_reuseFailAlloc_6414_;
goto v_reusejp_6411_;
}
v_reusejp_6411_:
{
lean_object* v___x_6413_; 
v___x_6413_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6413_, 0, v___x_6412_);
return v___x_6413_;
}
}
}
else
{
lean_object* v___x_6416_; uint8_t v___x_6417_; lean_object* v___x_6418_; lean_object* v___f_6419_; lean_object* v___x_6420_; lean_object* v___x_6421_; lean_object* v___x_6422_; 
lean_dec_ref_known(v_x_6405_, 1);
v___x_6416_ = lean_unsigned_to_nat(0u);
v___x_6417_ = 0;
v___x_6418_ = lean_box(v___x_6417_);
v___f_6419_ = lean_alloc_closure((void*)(l_Std_Http_Body_stream___lam__3___boxed), 7, 6);
lean_closure_set(v___f_6419_, 0, v_gen_6400_);
lean_closure_set(v___f_6419_, 1, v_a_6401_);
lean_closure_set(v___f_6419_, 2, v___x_6416_);
lean_closure_set(v___f_6419_, 3, v___x_6418_);
lean_closure_set(v___f_6419_, 4, v___f_6402_);
lean_closure_set(v___f_6419_, 5, v___f_6403_);
v___x_6420_ = lean_io_as_task(v___f_6419_, v___x_6416_);
lean_dec_ref(v___x_6420_);
v___x_6421_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_6422_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6416_, v___x_6417_, v___x_6421_, v___f_6404_);
return v___x_6422_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__4___boxed(lean_object* v_gen_6423_, lean_object* v_a_6424_, lean_object* v___f_6425_, lean_object* v___f_6426_, lean_object* v___f_6427_, lean_object* v_x_6428_, lean_object* v___y_6429_){
_start:
{
lean_object* v_res_6430_; 
v_res_6430_ = l_Std_Http_Body_stream___lam__4(v_gen_6423_, v_a_6424_, v___f_6425_, v___f_6426_, v___f_6427_, v_x_6428_);
return v_res_6430_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__5(lean_object* v___x_6431_, lean_object* v___y_6432_){
_start:
{
lean_object* v___x_6434_; lean_object* v_pendingProducer_6435_; lean_object* v_pendingConsumer_6436_; lean_object* v_interestWaiter_6437_; lean_object* v_closedWaiter_6438_; lean_object* v_ended_6439_; lean_object* v_pendingIncomplete_6440_; uint8_t v_closeAfterProducer_6441_; lean_object* v___x_6443_; uint8_t v_isShared_6444_; uint8_t v_isSharedCheck_6450_; 
v___x_6434_ = lean_st_ref_take(v___y_6432_);
v_pendingProducer_6435_ = lean_ctor_get(v___x_6434_, 0);
v_pendingConsumer_6436_ = lean_ctor_get(v___x_6434_, 1);
v_interestWaiter_6437_ = lean_ctor_get(v___x_6434_, 2);
v_closedWaiter_6438_ = lean_ctor_get(v___x_6434_, 3);
v_ended_6439_ = lean_ctor_get(v___x_6434_, 4);
v_pendingIncomplete_6440_ = lean_ctor_get(v___x_6434_, 6);
v_closeAfterProducer_6441_ = lean_ctor_get_uint8(v___x_6434_, sizeof(void*)*7);
v_isSharedCheck_6450_ = !lean_is_exclusive(v___x_6434_);
if (v_isSharedCheck_6450_ == 0)
{
lean_object* v_unused_6451_; 
v_unused_6451_ = lean_ctor_get(v___x_6434_, 5);
lean_dec(v_unused_6451_);
v___x_6443_ = v___x_6434_;
v_isShared_6444_ = v_isSharedCheck_6450_;
goto v_resetjp_6442_;
}
else
{
lean_inc(v_pendingIncomplete_6440_);
lean_inc(v_ended_6439_);
lean_inc(v_closedWaiter_6438_);
lean_inc(v_interestWaiter_6437_);
lean_inc(v_pendingConsumer_6436_);
lean_inc(v_pendingProducer_6435_);
lean_dec(v___x_6434_);
v___x_6443_ = lean_box(0);
v_isShared_6444_ = v_isSharedCheck_6450_;
goto v_resetjp_6442_;
}
v_resetjp_6442_:
{
lean_object* v___x_6446_; 
if (v_isShared_6444_ == 0)
{
lean_ctor_set(v___x_6443_, 5, v___x_6431_);
v___x_6446_ = v___x_6443_;
goto v_reusejp_6445_;
}
else
{
lean_object* v_reuseFailAlloc_6449_; 
v_reuseFailAlloc_6449_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_6449_, 0, v_pendingProducer_6435_);
lean_ctor_set(v_reuseFailAlloc_6449_, 1, v_pendingConsumer_6436_);
lean_ctor_set(v_reuseFailAlloc_6449_, 2, v_interestWaiter_6437_);
lean_ctor_set(v_reuseFailAlloc_6449_, 3, v_closedWaiter_6438_);
lean_ctor_set(v_reuseFailAlloc_6449_, 4, v_ended_6439_);
lean_ctor_set(v_reuseFailAlloc_6449_, 5, v___x_6431_);
lean_ctor_set(v_reuseFailAlloc_6449_, 6, v_pendingIncomplete_6440_);
lean_ctor_set_uint8(v_reuseFailAlloc_6449_, sizeof(void*)*7, v_closeAfterProducer_6441_);
v___x_6446_ = v_reuseFailAlloc_6449_;
goto v_reusejp_6445_;
}
v_reusejp_6445_:
{
lean_object* v___x_6447_; lean_object* v___x_6448_; 
v___x_6447_ = lean_st_ref_put(v___y_6432_, v___x_6446_);
v___x_6448_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_6448_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__5___boxed(lean_object* v___x_6452_, lean_object* v___y_6453_, lean_object* v___y_6454_){
_start:
{
lean_object* v_res_6455_; 
v_res_6455_ = l_Std_Http_Body_stream___lam__5(v___x_6452_, v___y_6453_);
lean_dec(v___y_6453_);
return v_res_6455_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__6(lean_object* v_gen_6460_, lean_object* v_x_6461_){
_start:
{
if (lean_obj_tag(v_x_6461_) == 0)
{
lean_object* v___x_6463_; 
lean_dec_ref(v_gen_6460_);
v___x_6463_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6463_, 0, v_x_6461_);
return v___x_6463_;
}
else
{
lean_object* v_a_6464_; lean_object* v___f_6465_; lean_object* v___f_6466_; lean_object* v___f_6467_; lean_object* v___f_6468_; lean_object* v___f_6469_; lean_object* v___x_6470_; uint8_t v___x_6471_; lean_object* v___x_6472_; lean_object* v___x_6473_; 
v_a_6464_ = lean_ctor_get(v_x_6461_, 0);
lean_inc_n(v_a_6464_, 4);
v___f_6465_ = lean_alloc_closure((void*)(l_Std_Http_Body_stream___lam__0___boxed), 3, 1);
lean_closure_set(v___f_6465_, 0, v_x_6461_);
v___f_6466_ = lean_alloc_closure((void*)(l_Std_Http_Body_stream___lam__1___boxed), 3, 1);
lean_closure_set(v___f_6466_, 0, v_a_6464_);
v___f_6467_ = lean_alloc_closure((void*)(l_Std_Http_Body_stream___lam__2___boxed), 3, 1);
lean_closure_set(v___f_6467_, 0, v_a_6464_);
v___f_6468_ = lean_alloc_closure((void*)(l_Std_Http_Body_stream___lam__4___boxed), 7, 5);
lean_closure_set(v___f_6468_, 0, v_gen_6460_);
lean_closure_set(v___f_6468_, 1, v_a_6464_);
lean_closure_set(v___f_6468_, 2, v___f_6467_);
lean_closure_set(v___f_6468_, 3, v___f_6466_);
lean_closure_set(v___f_6468_, 4, v___f_6465_);
v___f_6469_ = ((lean_object*)(l_Std_Http_Body_stream___lam__6___closed__1));
v___x_6470_ = lean_unsigned_to_nat(0u);
v___x_6471_ = 0;
v___x_6472_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_a_6464_, v___f_6469_);
v___x_6473_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6470_, v___x_6471_, v___x_6472_, v___f_6468_);
return v___x_6473_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__6___boxed(lean_object* v_gen_6474_, lean_object* v_x_6475_, lean_object* v___y_6476_){
_start:
{
lean_object* v_res_6477_; 
v_res_6477_ = l_Std_Http_Body_stream___lam__6(v_gen_6474_, v_x_6475_);
return v_res_6477_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream(lean_object* v_gen_6478_){
_start:
{
lean_object* v___f_6480_; lean_object* v___x_6481_; uint8_t v___x_6482_; lean_object* v___x_6483_; lean_object* v___x_6484_; 
v___f_6480_ = lean_alloc_closure((void*)(l_Std_Http_Body_stream___lam__6___boxed), 3, 1);
lean_closure_set(v___f_6480_, 0, v_gen_6478_);
v___x_6481_ = lean_unsigned_to_nat(0u);
v___x_6482_ = 0;
v___x_6483_ = l_Std_Http_Body_mkStream();
v___x_6484_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6481_, v___x_6482_, v___x_6483_, v___f_6480_);
return v___x_6484_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___boxed(lean_object* v_gen_6485_, lean_object* v_a_6486_){
_start:
{
lean_object* v_res_6487_; 
v_res_6487_ = l_Std_Http_Body_stream(v_gen_6485_);
return v_res_6487_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_fromBytes___lam__0(lean_object* v___x_6488_, lean_object* v_content_6489_, lean_object* v_s_6490_, lean_object* v_x_6491_){
_start:
{
if (lean_obj_tag(v_x_6491_) == 0)
{
lean_object* v___x_6493_; 
lean_dec_ref(v_s_6490_);
lean_dec_ref(v_content_6489_);
v___x_6493_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6493_, 0, v_x_6491_);
return v___x_6493_;
}
else
{
lean_object* v___x_6494_; uint8_t v___x_6495_; 
lean_dec_ref_known(v_x_6491_, 1);
v___x_6494_ = lean_unsigned_to_nat(0u);
v___x_6495_ = lean_nat_dec_lt(v___x_6494_, v___x_6488_);
if (v___x_6495_ == 0)
{
lean_object* v___x_6496_; 
lean_dec_ref(v_s_6490_);
lean_dec_ref(v_content_6489_);
v___x_6496_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_6496_;
}
else
{
lean_object* v___x_6497_; uint8_t v___x_6498_; lean_object* v___x_6499_; 
v___x_6497_ = l_Std_Http_Chunk_ofByteArray(v_content_6489_);
v___x_6498_ = 0;
v___x_6499_ = l_Std_Http_Body_Stream_send(v_s_6490_, v___x_6497_, v___x_6498_);
return v___x_6499_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_fromBytes___lam__0___boxed(lean_object* v___x_6500_, lean_object* v_content_6501_, lean_object* v_s_6502_, lean_object* v_x_6503_, lean_object* v___y_6504_){
_start:
{
lean_object* v_res_6505_; 
v_res_6505_ = l_Std_Http_Body_fromBytes___lam__0(v___x_6500_, v_content_6501_, v_s_6502_, v_x_6503_);
lean_dec(v___x_6500_);
return v_res_6505_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_fromBytes___lam__2(lean_object* v_content_6506_, lean_object* v_s_6507_){
_start:
{
lean_object* v___x_6509_; lean_object* v___f_6510_; lean_object* v___x_6511_; lean_object* v___x_6512_; lean_object* v___f_6513_; lean_object* v___x_6514_; uint8_t v___x_6515_; lean_object* v___x_6516_; lean_object* v___x_6517_; 
v___x_6509_ = lean_byte_array_size(v_content_6506_);
lean_inc_ref(v_s_6507_);
v___f_6510_ = lean_alloc_closure((void*)(l_Std_Http_Body_fromBytes___lam__0___boxed), 5, 3);
lean_closure_set(v___f_6510_, 0, v___x_6509_);
lean_closure_set(v___f_6510_, 1, v_content_6506_);
lean_closure_set(v___f_6510_, 2, v_s_6507_);
v___x_6511_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6511_, 0, v___x_6509_);
v___x_6512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6512_, 0, v___x_6511_);
v___f_6513_ = lean_alloc_closure((void*)(l_Std_Http_Body_stream___lam__5___boxed), 3, 1);
lean_closure_set(v___f_6513_, 0, v___x_6512_);
v___x_6514_ = lean_unsigned_to_nat(0u);
v___x_6515_ = 0;
v___x_6516_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_s_6507_, v___f_6513_);
v___x_6517_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6514_, v___x_6515_, v___x_6516_, v___f_6510_);
return v___x_6517_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_fromBytes___lam__2___boxed(lean_object* v_content_6518_, lean_object* v_s_6519_, lean_object* v___y_6520_){
_start:
{
lean_object* v_res_6521_; 
v_res_6521_ = l_Std_Http_Body_fromBytes___lam__2(v_content_6518_, v_s_6519_);
return v_res_6521_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_fromBytes(lean_object* v_content_6522_){
_start:
{
lean_object* v___f_6524_; lean_object* v___x_6525_; 
v___f_6524_ = lean_alloc_closure((void*)(l_Std_Http_Body_fromBytes___lam__2___boxed), 3, 1);
lean_closure_set(v___f_6524_, 0, v_content_6522_);
v___x_6525_ = l_Std_Http_Body_stream(v___f_6524_);
return v___x_6525_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_fromBytes___boxed(lean_object* v_content_6526_, lean_object* v_a_6527_){
_start:
{
lean_object* v_res_6528_; 
v_res_6528_ = l_Std_Http_Body_fromBytes(v_content_6526_);
return v_res_6528_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_empty___lam__1(lean_object* v_a_6529_, lean_object* v___f_6530_, lean_object* v_x_6531_){
_start:
{
if (lean_obj_tag(v_x_6531_) == 0)
{
lean_object* v_a_6533_; lean_object* v___x_6535_; uint8_t v_isShared_6536_; uint8_t v_isSharedCheck_6541_; 
lean_dec_ref(v___f_6530_);
lean_dec_ref(v_a_6529_);
v_a_6533_ = lean_ctor_get(v_x_6531_, 0);
v_isSharedCheck_6541_ = !lean_is_exclusive(v_x_6531_);
if (v_isSharedCheck_6541_ == 0)
{
v___x_6535_ = v_x_6531_;
v_isShared_6536_ = v_isSharedCheck_6541_;
goto v_resetjp_6534_;
}
else
{
lean_inc(v_a_6533_);
lean_dec(v_x_6531_);
v___x_6535_ = lean_box(0);
v_isShared_6536_ = v_isSharedCheck_6541_;
goto v_resetjp_6534_;
}
v_resetjp_6534_:
{
lean_object* v___x_6538_; 
if (v_isShared_6536_ == 0)
{
v___x_6538_ = v___x_6535_;
goto v_reusejp_6537_;
}
else
{
lean_object* v_reuseFailAlloc_6540_; 
v_reuseFailAlloc_6540_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6540_, 0, v_a_6533_);
v___x_6538_ = v_reuseFailAlloc_6540_;
goto v_reusejp_6537_;
}
v_reusejp_6537_:
{
lean_object* v___x_6539_; 
v___x_6539_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6539_, 0, v___x_6538_);
return v___x_6539_;
}
}
}
else
{
lean_object* v___x_6542_; uint8_t v___x_6543_; lean_object* v___x_6544_; lean_object* v___x_6545_; 
lean_dec_ref_known(v_x_6531_, 1);
v___x_6542_ = lean_unsigned_to_nat(0u);
v___x_6543_ = 0;
v___x_6544_ = l_Std_Http_Body_Stream_close(v_a_6529_);
v___x_6545_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6542_, v___x_6543_, v___x_6544_, v___f_6530_);
return v___x_6545_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_empty___lam__1___boxed(lean_object* v_a_6546_, lean_object* v___f_6547_, lean_object* v_x_6548_, lean_object* v___y_6549_){
_start:
{
lean_object* v_res_6550_; 
v_res_6550_ = l_Std_Http_Body_empty___lam__1(v_a_6546_, v___f_6547_, v_x_6548_);
return v_res_6550_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_empty___lam__2(lean_object* v_x_6557_){
_start:
{
if (lean_obj_tag(v_x_6557_) == 0)
{
lean_object* v___x_6559_; 
v___x_6559_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6559_, 0, v_x_6557_);
return v___x_6559_;
}
else
{
lean_object* v_a_6560_; lean_object* v___f_6561_; lean_object* v___f_6562_; lean_object* v___x_6563_; lean_object* v___f_6564_; uint8_t v___x_6565_; lean_object* v___x_6566_; lean_object* v___x_6567_; 
v_a_6560_ = lean_ctor_get(v_x_6557_, 0);
lean_inc_n(v_a_6560_, 2);
v___f_6561_ = lean_alloc_closure((void*)(l_Std_Http_Body_stream___lam__0___boxed), 3, 1);
lean_closure_set(v___f_6561_, 0, v_x_6557_);
v___f_6562_ = lean_alloc_closure((void*)(l_Std_Http_Body_empty___lam__1___boxed), 4, 2);
lean_closure_set(v___f_6562_, 0, v_a_6560_);
lean_closure_set(v___f_6562_, 1, v___f_6561_);
v___x_6563_ = lean_unsigned_to_nat(0u);
v___f_6564_ = ((lean_object*)(l_Std_Http_Body_empty___lam__2___closed__2));
v___x_6565_ = 0;
v___x_6566_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_a_6560_, v___f_6564_);
v___x_6567_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6563_, v___x_6565_, v___x_6566_, v___f_6562_);
return v___x_6567_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_empty___lam__2___boxed(lean_object* v_x_6568_, lean_object* v___y_6569_){
_start:
{
lean_object* v_res_6570_; 
v_res_6570_ = l_Std_Http_Body_empty___lam__2(v_x_6568_);
return v_res_6570_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_empty(){
_start:
{
lean_object* v___f_6573_; lean_object* v___x_6574_; uint8_t v___x_6575_; lean_object* v___x_6576_; lean_object* v___x_6577_; 
v___f_6573_ = ((lean_object*)(l_Std_Http_Body_empty___closed__0));
v___x_6574_ = lean_unsigned_to_nat(0u);
v___x_6575_ = 0;
v___x_6576_ = l_Std_Http_Body_mkStream();
v___x_6577_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6574_, v___x_6575_, v___x_6576_, v___f_6573_);
return v___x_6577_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_empty___boxed(lean_object* v_a_6578_){
_start:
{
lean_object* v_res_6579_; 
v_res_6579_ = l_Std_Http_Body_empty();
return v_res_6579_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_instCoeResponseStreamAny___lam__0(lean_object* v___x_6602_, lean_object* v_f_6603_){
_start:
{
lean_object* v_line_6604_; lean_object* v_body_6605_; lean_object* v_extensions_6606_; lean_object* v___x_6608_; uint8_t v_isShared_6609_; uint8_t v_isSharedCheck_6614_; 
v_line_6604_ = lean_ctor_get(v_f_6603_, 0);
v_body_6605_ = lean_ctor_get(v_f_6603_, 1);
v_extensions_6606_ = lean_ctor_get(v_f_6603_, 2);
v_isSharedCheck_6614_ = !lean_is_exclusive(v_f_6603_);
if (v_isSharedCheck_6614_ == 0)
{
v___x_6608_ = v_f_6603_;
v_isShared_6609_ = v_isSharedCheck_6614_;
goto v_resetjp_6607_;
}
else
{
lean_inc(v_extensions_6606_);
lean_inc(v_body_6605_);
lean_inc(v_line_6604_);
lean_dec(v_f_6603_);
v___x_6608_ = lean_box(0);
v_isShared_6609_ = v_isSharedCheck_6614_;
goto v_resetjp_6607_;
}
v_resetjp_6607_:
{
lean_object* v___x_6610_; lean_object* v___x_6612_; 
v___x_6610_ = l_Std_Http_Body_Any_ofBody___redArg(v___x_6602_, v_body_6605_);
if (v_isShared_6609_ == 0)
{
lean_ctor_set(v___x_6608_, 1, v___x_6610_);
v___x_6612_ = v___x_6608_;
goto v_reusejp_6611_;
}
else
{
lean_object* v_reuseFailAlloc_6613_; 
v_reuseFailAlloc_6613_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6613_, 0, v_line_6604_);
lean_ctor_set(v_reuseFailAlloc_6613_, 1, v___x_6610_);
lean_ctor_set(v_reuseFailAlloc_6613_, 2, v_extensions_6606_);
v___x_6612_ = v_reuseFailAlloc_6613_;
goto v_reusejp_6611_;
}
v_reusejp_6611_:
{
return v___x_6612_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___lam__0(lean_object* v___x_6618_, lean_object* v_x_6619_){
_start:
{
if (lean_obj_tag(v_x_6619_) == 0)
{
lean_object* v_a_6621_; lean_object* v___x_6623_; uint8_t v_isShared_6624_; uint8_t v_isSharedCheck_6629_; 
lean_dec_ref(v___x_6618_);
v_a_6621_ = lean_ctor_get(v_x_6619_, 0);
v_isSharedCheck_6629_ = !lean_is_exclusive(v_x_6619_);
if (v_isSharedCheck_6629_ == 0)
{
v___x_6623_ = v_x_6619_;
v_isShared_6624_ = v_isSharedCheck_6629_;
goto v_resetjp_6622_;
}
else
{
lean_inc(v_a_6621_);
lean_dec(v_x_6619_);
v___x_6623_ = lean_box(0);
v_isShared_6624_ = v_isSharedCheck_6629_;
goto v_resetjp_6622_;
}
v_resetjp_6622_:
{
lean_object* v___x_6626_; 
if (v_isShared_6624_ == 0)
{
v___x_6626_ = v___x_6623_;
goto v_reusejp_6625_;
}
else
{
lean_object* v_reuseFailAlloc_6628_; 
v_reuseFailAlloc_6628_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6628_, 0, v_a_6621_);
v___x_6626_ = v_reuseFailAlloc_6628_;
goto v_reusejp_6625_;
}
v_reusejp_6625_:
{
lean_object* v___x_6627_; 
v___x_6627_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6627_, 0, v___x_6626_);
return v___x_6627_;
}
}
}
else
{
lean_object* v_a_6630_; lean_object* v___x_6632_; uint8_t v_isShared_6633_; uint8_t v_isSharedCheck_6649_; 
v_a_6630_ = lean_ctor_get(v_x_6619_, 0);
v_isSharedCheck_6649_ = !lean_is_exclusive(v_x_6619_);
if (v_isSharedCheck_6649_ == 0)
{
v___x_6632_ = v_x_6619_;
v_isShared_6633_ = v_isSharedCheck_6649_;
goto v_resetjp_6631_;
}
else
{
lean_inc(v_a_6630_);
lean_dec(v_x_6619_);
v___x_6632_ = lean_box(0);
v_isShared_6633_ = v_isSharedCheck_6649_;
goto v_resetjp_6631_;
}
v_resetjp_6631_:
{
lean_object* v_line_6634_; lean_object* v_body_6635_; lean_object* v_extensions_6636_; lean_object* v___x_6638_; uint8_t v_isShared_6639_; uint8_t v_isSharedCheck_6648_; 
v_line_6634_ = lean_ctor_get(v_a_6630_, 0);
v_body_6635_ = lean_ctor_get(v_a_6630_, 1);
v_extensions_6636_ = lean_ctor_get(v_a_6630_, 2);
v_isSharedCheck_6648_ = !lean_is_exclusive(v_a_6630_);
if (v_isSharedCheck_6648_ == 0)
{
v___x_6638_ = v_a_6630_;
v_isShared_6639_ = v_isSharedCheck_6648_;
goto v_resetjp_6637_;
}
else
{
lean_inc(v_extensions_6636_);
lean_inc(v_body_6635_);
lean_inc(v_line_6634_);
lean_dec(v_a_6630_);
v___x_6638_ = lean_box(0);
v_isShared_6639_ = v_isSharedCheck_6648_;
goto v_resetjp_6637_;
}
v_resetjp_6637_:
{
lean_object* v___x_6640_; lean_object* v___x_6642_; 
v___x_6640_ = l_Std_Http_Body_Any_ofBody___redArg(v___x_6618_, v_body_6635_);
if (v_isShared_6639_ == 0)
{
lean_ctor_set(v___x_6638_, 1, v___x_6640_);
v___x_6642_ = v___x_6638_;
goto v_reusejp_6641_;
}
else
{
lean_object* v_reuseFailAlloc_6647_; 
v_reuseFailAlloc_6647_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6647_, 0, v_line_6634_);
lean_ctor_set(v_reuseFailAlloc_6647_, 1, v___x_6640_);
lean_ctor_set(v_reuseFailAlloc_6647_, 2, v_extensions_6636_);
v___x_6642_ = v_reuseFailAlloc_6647_;
goto v_reusejp_6641_;
}
v_reusejp_6641_:
{
lean_object* v___x_6644_; 
if (v_isShared_6633_ == 0)
{
lean_ctor_set(v___x_6632_, 0, v___x_6642_);
v___x_6644_ = v___x_6632_;
goto v_reusejp_6643_;
}
else
{
lean_object* v_reuseFailAlloc_6646_; 
v_reuseFailAlloc_6646_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6646_, 0, v___x_6642_);
v___x_6644_ = v_reuseFailAlloc_6646_;
goto v_reusejp_6643_;
}
v_reusejp_6643_:
{
lean_object* v___x_6645_; 
v___x_6645_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6645_, 0, v___x_6644_);
return v___x_6645_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___lam__0___boxed(lean_object* v___x_6650_, lean_object* v_x_6651_, lean_object* v___y_6652_){
_start:
{
lean_object* v_res_6653_; 
v_res_6653_ = l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___lam__0(v___x_6650_, v_x_6651_);
return v_res_6653_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___lam__1(lean_object* v___f_6654_, lean_object* v_action_6655_, lean_object* v___y_6656_){
_start:
{
lean_object* v___x_6658_; uint8_t v___x_6659_; lean_object* v___x_6660_; lean_object* v___x_6661_; 
v___x_6658_ = lean_unsigned_to_nat(0u);
v___x_6659_ = 0;
lean_inc_ref(v___y_6656_);
v___x_6660_ = lean_apply_2(v_action_6655_, v___y_6656_, lean_box(0));
v___x_6661_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6658_, v___x_6659_, v___x_6660_, v___f_6654_);
return v___x_6661_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___lam__1___boxed(lean_object* v___f_6662_, lean_object* v_action_6663_, lean_object* v___y_6664_, lean_object* v___y_6665_){
_start:
{
lean_object* v_res_6666_; 
v_res_6666_ = l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___lam__1(v___f_6662_, v_action_6663_, v___y_6664_);
lean_dec_ref(v___y_6664_);
return v_res_6666_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_instCoeAsyncResponseStreamContextAsyncAny___lam__1(lean_object* v___f_6672_, lean_object* v_action_6673_, lean_object* v___y_6674_){
_start:
{
lean_object* v___x_6676_; uint8_t v___x_6677_; lean_object* v___x_6678_; lean_object* v___x_6679_; 
v___x_6676_ = lean_unsigned_to_nat(0u);
v___x_6677_ = 0;
v___x_6678_ = lean_apply_1(v_action_6673_, lean_box(0));
v___x_6679_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6676_, v___x_6677_, v___x_6678_, v___f_6672_);
return v___x_6679_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_instCoeAsyncResponseStreamContextAsyncAny___lam__1___boxed(lean_object* v___f_6680_, lean_object* v_action_6681_, lean_object* v___y_6682_, lean_object* v___y_6683_){
_start:
{
lean_object* v_res_6684_; 
v_res_6684_ = l_Std_Http_Body_instCoeAsyncResponseStreamContextAsyncAny___lam__1(v___f_6680_, v_action_6681_, v___y_6682_);
lean_dec_ref(v___y_6682_);
return v_res_6684_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Request_Builder_stream___lam__0(lean_object* v_builder_6688_, lean_object* v_x_6689_){
_start:
{
if (lean_obj_tag(v_x_6689_) == 0)
{
lean_object* v_a_6691_; lean_object* v___x_6693_; uint8_t v_isShared_6694_; uint8_t v_isSharedCheck_6699_; 
v_a_6691_ = lean_ctor_get(v_x_6689_, 0);
v_isSharedCheck_6699_ = !lean_is_exclusive(v_x_6689_);
if (v_isSharedCheck_6699_ == 0)
{
v___x_6693_ = v_x_6689_;
v_isShared_6694_ = v_isSharedCheck_6699_;
goto v_resetjp_6692_;
}
else
{
lean_inc(v_a_6691_);
lean_dec(v_x_6689_);
v___x_6693_ = lean_box(0);
v_isShared_6694_ = v_isSharedCheck_6699_;
goto v_resetjp_6692_;
}
v_resetjp_6692_:
{
lean_object* v___x_6696_; 
if (v_isShared_6694_ == 0)
{
v___x_6696_ = v___x_6693_;
goto v_reusejp_6695_;
}
else
{
lean_object* v_reuseFailAlloc_6698_; 
v_reuseFailAlloc_6698_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6698_, 0, v_a_6691_);
v___x_6696_ = v_reuseFailAlloc_6698_;
goto v_reusejp_6695_;
}
v_reusejp_6695_:
{
lean_object* v___x_6697_; 
v___x_6697_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6697_, 0, v___x_6696_);
return v___x_6697_;
}
}
}
else
{
lean_object* v_a_6700_; lean_object* v___x_6702_; uint8_t v_isShared_6703_; uint8_t v_isSharedCheck_6709_; 
v_a_6700_ = lean_ctor_get(v_x_6689_, 0);
v_isSharedCheck_6709_ = !lean_is_exclusive(v_x_6689_);
if (v_isSharedCheck_6709_ == 0)
{
v___x_6702_ = v_x_6689_;
v_isShared_6703_ = v_isSharedCheck_6709_;
goto v_resetjp_6701_;
}
else
{
lean_inc(v_a_6700_);
lean_dec(v_x_6689_);
v___x_6702_ = lean_box(0);
v_isShared_6703_ = v_isSharedCheck_6709_;
goto v_resetjp_6701_;
}
v_resetjp_6701_:
{
lean_object* v___x_6704_; lean_object* v___x_6706_; 
v___x_6704_ = l_Std_Http_Request_Builder_body___redArg(v_builder_6688_, v_a_6700_);
if (v_isShared_6703_ == 0)
{
lean_ctor_set(v___x_6702_, 0, v___x_6704_);
v___x_6706_ = v___x_6702_;
goto v_reusejp_6705_;
}
else
{
lean_object* v_reuseFailAlloc_6708_; 
v_reuseFailAlloc_6708_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6708_, 0, v___x_6704_);
v___x_6706_ = v_reuseFailAlloc_6708_;
goto v_reusejp_6705_;
}
v_reusejp_6705_:
{
lean_object* v___x_6707_; 
v___x_6707_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6707_, 0, v___x_6706_);
return v___x_6707_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Request_Builder_stream___lam__0___boxed(lean_object* v_builder_6710_, lean_object* v_x_6711_, lean_object* v___y_6712_){
_start:
{
lean_object* v_res_6713_; 
v_res_6713_ = l_Std_Http_Request_Builder_stream___lam__0(v_builder_6710_, v_x_6711_);
lean_dec_ref(v_builder_6710_);
return v_res_6713_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Request_Builder_stream(lean_object* v_builder_6714_, lean_object* v_gen_6715_){
_start:
{
lean_object* v___f_6717_; lean_object* v___x_6718_; uint8_t v___x_6719_; lean_object* v___x_6720_; lean_object* v___x_6721_; 
v___f_6717_ = lean_alloc_closure((void*)(l_Std_Http_Request_Builder_stream___lam__0___boxed), 3, 1);
lean_closure_set(v___f_6717_, 0, v_builder_6714_);
v___x_6718_ = lean_unsigned_to_nat(0u);
v___x_6719_ = 0;
v___x_6720_ = l_Std_Http_Body_stream(v_gen_6715_);
v___x_6721_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6718_, v___x_6719_, v___x_6720_, v___f_6717_);
return v___x_6721_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Request_Builder_stream___boxed(lean_object* v_builder_6722_, lean_object* v_gen_6723_, lean_object* v_a_6724_){
_start:
{
lean_object* v_res_6725_; 
v_res_6725_ = l_Std_Http_Request_Builder_stream(v_builder_6722_, v_gen_6723_);
return v_res_6725_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Response_Builder_stream___lam__0(lean_object* v_builder_6726_, lean_object* v_x_6727_){
_start:
{
if (lean_obj_tag(v_x_6727_) == 0)
{
lean_object* v_a_6729_; lean_object* v___x_6731_; uint8_t v_isShared_6732_; uint8_t v_isSharedCheck_6737_; 
v_a_6729_ = lean_ctor_get(v_x_6727_, 0);
v_isSharedCheck_6737_ = !lean_is_exclusive(v_x_6727_);
if (v_isSharedCheck_6737_ == 0)
{
v___x_6731_ = v_x_6727_;
v_isShared_6732_ = v_isSharedCheck_6737_;
goto v_resetjp_6730_;
}
else
{
lean_inc(v_a_6729_);
lean_dec(v_x_6727_);
v___x_6731_ = lean_box(0);
v_isShared_6732_ = v_isSharedCheck_6737_;
goto v_resetjp_6730_;
}
v_resetjp_6730_:
{
lean_object* v___x_6734_; 
if (v_isShared_6732_ == 0)
{
v___x_6734_ = v___x_6731_;
goto v_reusejp_6733_;
}
else
{
lean_object* v_reuseFailAlloc_6736_; 
v_reuseFailAlloc_6736_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6736_, 0, v_a_6729_);
v___x_6734_ = v_reuseFailAlloc_6736_;
goto v_reusejp_6733_;
}
v_reusejp_6733_:
{
lean_object* v___x_6735_; 
v___x_6735_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6735_, 0, v___x_6734_);
return v___x_6735_;
}
}
}
else
{
lean_object* v_a_6738_; lean_object* v___x_6740_; uint8_t v_isShared_6741_; uint8_t v_isSharedCheck_6747_; 
v_a_6738_ = lean_ctor_get(v_x_6727_, 0);
v_isSharedCheck_6747_ = !lean_is_exclusive(v_x_6727_);
if (v_isSharedCheck_6747_ == 0)
{
v___x_6740_ = v_x_6727_;
v_isShared_6741_ = v_isSharedCheck_6747_;
goto v_resetjp_6739_;
}
else
{
lean_inc(v_a_6738_);
lean_dec(v_x_6727_);
v___x_6740_ = lean_box(0);
v_isShared_6741_ = v_isSharedCheck_6747_;
goto v_resetjp_6739_;
}
v_resetjp_6739_:
{
lean_object* v___x_6742_; lean_object* v___x_6744_; 
v___x_6742_ = l_Std_Http_Response_Builder_body___redArg(v_builder_6726_, v_a_6738_);
if (v_isShared_6741_ == 0)
{
lean_ctor_set(v___x_6740_, 0, v___x_6742_);
v___x_6744_ = v___x_6740_;
goto v_reusejp_6743_;
}
else
{
lean_object* v_reuseFailAlloc_6746_; 
v_reuseFailAlloc_6746_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6746_, 0, v___x_6742_);
v___x_6744_ = v_reuseFailAlloc_6746_;
goto v_reusejp_6743_;
}
v_reusejp_6743_:
{
lean_object* v___x_6745_; 
v___x_6745_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6745_, 0, v___x_6744_);
return v___x_6745_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Response_Builder_stream___lam__0___boxed(lean_object* v_builder_6748_, lean_object* v_x_6749_, lean_object* v___y_6750_){
_start:
{
lean_object* v_res_6751_; 
v_res_6751_ = l_Std_Http_Response_Builder_stream___lam__0(v_builder_6748_, v_x_6749_);
lean_dec_ref(v_builder_6748_);
return v_res_6751_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Response_Builder_stream(lean_object* v_builder_6752_, lean_object* v_gen_6753_){
_start:
{
lean_object* v___f_6755_; lean_object* v___x_6756_; uint8_t v___x_6757_; lean_object* v___x_6758_; lean_object* v___x_6759_; 
v___f_6755_ = lean_alloc_closure((void*)(l_Std_Http_Response_Builder_stream___lam__0___boxed), 3, 1);
lean_closure_set(v___f_6755_, 0, v_builder_6752_);
v___x_6756_ = lean_unsigned_to_nat(0u);
v___x_6757_ = 0;
v___x_6758_ = l_Std_Http_Body_stream(v_gen_6753_);
v___x_6759_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6756_, v___x_6757_, v___x_6758_, v___f_6755_);
return v___x_6759_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Response_Builder_stream___boxed(lean_object* v_builder_6760_, lean_object* v_gen_6761_, lean_object* v_a_6762_){
_start:
{
lean_object* v_res_6763_; 
v_res_6763_ = l_Std_Http_Response_Builder_stream(v_builder_6760_, v_gen_6761_);
return v_res_6763_;
}
}
lean_object* runtime_initialize_Std_Sync(uint8_t builtin);
lean_object* runtime_initialize_Std_Async(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Data_Request(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Data_Response(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Data_Chunk(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Data_Body_Basic(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Data_Body_Any(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ByteArray_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Http_Data_Body_Stream(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Sync(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Async(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Data_Request(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Data_Response(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Data_Chunk(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Data_Body_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Data_Body_Any(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ByteArray_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Http_Data_Body_Stream(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Sync(uint8_t builtin);
lean_object* initialize_Std_Async(uint8_t builtin);
lean_object* initialize_Std_Http_Data_Request(uint8_t builtin);
lean_object* initialize_Std_Http_Data_Response(uint8_t builtin);
lean_object* initialize_Std_Http_Data_Chunk(uint8_t builtin);
lean_object* initialize_Std_Http_Data_Body_Basic(uint8_t builtin);
lean_object* initialize_Std_Http_Data_Body_Any(uint8_t builtin);
lean_object* initialize_Init_Data_ByteArray_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Http_Data_Body_Stream(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Sync(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Async(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Data_Request(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Data_Response(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Data_Chunk(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Data_Body_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Data_Body_Any(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ByteArray_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Data_Body_Stream(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Http_Data_Body_Stream(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Http_Data_Body_Stream(builtin);
}
#ifdef __cplusplus
}
#endif
