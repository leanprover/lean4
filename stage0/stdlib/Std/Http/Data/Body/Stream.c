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
lean_object* lean_task_pure(lean_object*);
lean_object* lean_io_promise_result_opt(lean_object*);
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
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___closed__0 = (const lean_object*)&l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___lam__0___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__0___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__0___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__0___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__0___closed__1 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__0___boxed(lean_object*);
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
static const lean_closure_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__2(uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__3(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___lam__0___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___closed__0_value;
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
LEAN_EXPORT struct lean_results_1 l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__0(lean_object*);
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
static lean_once_cell_t l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__4;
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
LEAN_EXPORT struct lean_results_1 l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__3(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__3___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__4(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__5(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__4___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__0_value;
static const lean_string_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "only one blocked producer is allowed"};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__1 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__1_value;
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__1_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__2 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__2_value;
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__2_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__3 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__3_value;
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__3_value)}};
static const lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__4 = (const lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__4_value;
static const lean_ctor_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__4_value)}};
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
static const lean_closure_object l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__3___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
static const lean_ctor_object l_Std_Http_Body_Stream_offer___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__2_value)}};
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
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__4(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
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
if (lean_ptr_tag(v_t_5_) == 0)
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
uint8_t v___x_266__boxed_67_; uint8_t v_res_68_; lean_object* v_r_69_; 
v___x_266__boxed_67_ = lean_unbox(v___x_65_);
v_res_68_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve___lam__0(v___x_266__boxed_67_);
v_r_69_ = lean_box(v_res_68_);
return v_r_69_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve(lean_object* v_c_73_, lean_object* v_x_74_){
_start:
{
if (lean_ptr_tag(v_c_73_) == 0)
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
if (lean_obj_tag(v_pieces_116_) == 1)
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
else
{
goto v___jp_118_;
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
if (!lean_is_scalar(v_pending_126_))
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
else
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
if (!lean_is_scalar(v_t_216_))
{
lean_object* v_err_218_; lean_object* v___x_219_; 
v_err_218_ = lean_ctor_get(v_t_216_, 0);
lean_inc(v_err_218_);
lean_dec_ref_known(v_t_216_, 1);
v___x_219_ = lean_apply_1(v_k_217_, v_err_218_);
return v___x_219_;
}
else
{
return v_k_217_;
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
if (lean_ptr_tag(v_x_259_) == 0)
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
if (lean_obj_tag(v_knownSize_297_) == 1)
{
lean_object* v_val_299_; 
v_val_299_ = lean_ctor_get(v_knownSize_297_, 0);
lean_inc(v_val_299_);
if (lean_obj_tag(v_val_299_) == 1)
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
else
{
lean_dec(v_val_299_);
return v_knownSize_297_;
}
}
else
{
return v_knownSize_297_;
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
if (!lean_is_scalar(v_closedWaiter_383_))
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
else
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
if (!lean_is_scalar(v_interestWaiter_453_))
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
else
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
if (lean_obj_tag(v_pendingConsumer_526_) == 1)
{
lean_object* v_val_541_; 
v_val_541_ = lean_ctor_get(v_pendingConsumer_526_, 0);
if (lean_obj_tag(v_val_541_) == 1)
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
else
{
lean_dec(v_inst_520_);
v___y_536_ = v_a_523_;
goto v___jp_535_;
}
}
else
{
lean_dec(v_inst_520_);
v___y_536_ = v_a_523_;
goto v___jp_535_;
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
if (lean_obj_tag(v_interestWaiter_610_) == 1)
{
lean_object* v_toFunctor_611_; lean_object* v_pendingProducer_612_; lean_object* v_pendingConsumer_613_; lean_object* v_closedWaiter_614_; lean_object* v_ended_615_; lean_object* v_knownSize_616_; lean_object* v_pendingIncomplete_617_; uint8_t v_closeAfterProducer_618_; lean_object* v_val_619_; lean_object* v_mapConst_620_; lean_object* v___x_621_; lean_object* v___f_622_; uint8_t v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; 
v_toFunctor_611_ = lean_ctor_get(v_toApplicative_604_, 0);
lean_inc_ref(v_toFunctor_611_);
lean_dec_ref(v_toApplicative_604_);
v_pendingProducer_612_ = lean_ctor_get(v_a_609_, 0);
lean_inc(v_pendingProducer_612_);
v_pendingConsumer_613_ = lean_ctor_get(v_a_609_, 1);
lean_inc(v_pendingConsumer_613_);
v_closedWaiter_614_ = lean_ctor_get(v_a_609_, 3);
lean_inc(v_closedWaiter_614_);
v_ended_615_ = lean_ctor_get(v_a_609_, 4);
lean_inc(v_ended_615_);
v_knownSize_616_ = lean_ctor_get(v_a_609_, 5);
lean_inc(v_knownSize_616_);
v_pendingIncomplete_617_ = lean_ctor_get(v_a_609_, 6);
lean_inc(v_pendingIncomplete_617_);
v_closeAfterProducer_618_ = lean_ctor_get_uint8(v_a_609_, sizeof(void*)*7);
lean_dec_ref(v_a_609_);
v_val_619_ = lean_ctor_get(v_interestWaiter_610_, 0);
lean_inc(v_val_619_);
lean_dec_ref_known(v_interestWaiter_610_, 1);
v_mapConst_620_ = lean_ctor_get(v_toFunctor_611_, 1);
lean_inc(v_mapConst_620_);
lean_dec_ref(v_toFunctor_611_);
v___x_621_ = lean_box(v_closeAfterProducer_618_);
lean_inc(v_a_605_);
v___f_622_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___redArg___lam__0___boxed), 10, 9);
lean_closure_set(v___f_622_, 0, v_pendingProducer_612_);
lean_closure_set(v___f_622_, 1, v_pendingConsumer_613_);
lean_closure_set(v___f_622_, 2, v_closedWaiter_614_);
lean_closure_set(v___f_622_, 3, v_ended_615_);
lean_closure_set(v___f_622_, 4, v_knownSize_616_);
lean_closure_set(v___f_622_, 5, v_pendingIncomplete_617_);
lean_closure_set(v___f_622_, 6, v___x_621_);
lean_closure_set(v___f_622_, 7, v_a_605_);
lean_closure_set(v___f_622_, 8, v_inst_606_);
v___x_623_ = 1;
v___x_624_ = lean_box(v___x_623_);
v___x_625_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_resolveInterestWaiter___boxed), 3, 2);
lean_closure_set(v___x_625_, 0, v_val_619_);
lean_closure_set(v___x_625_, 1, v___x_624_);
v___x_626_ = lean_apply_2(v_inst_607_, lean_box(0), v___x_625_);
v___x_627_ = lean_box(0);
v___x_628_ = lean_apply_4(v_mapConst_620_, lean_box(0), lean_box(0), v___x_627_, v___x_626_);
v___x_629_ = lean_apply_4(v_toBind_608_, lean_box(0), lean_box(0), v___x_628_, v___f_622_);
return v___x_629_;
}
else
{
lean_object* v_toPure_630_; lean_object* v___x_631_; lean_object* v___x_632_; 
lean_dec(v_interestWaiter_610_);
lean_dec_ref(v_a_609_);
lean_dec(v_toBind_608_);
lean_dec(v_inst_607_);
lean_dec(v_inst_606_);
v_toPure_630_ = lean_ctor_get(v_toApplicative_604_, 1);
lean_inc(v_toPure_630_);
lean_dec_ref(v_toApplicative_604_);
v___x_631_ = lean_box(0);
v___x_632_ = lean_apply_2(v_toPure_630_, lean_box(0), v___x_631_);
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
if (!lean_is_scalar(v_pendingProducer_674_))
{
uint8_t v___x_678_; 
v___x_678_ = 1;
v___y_670_ = v___x_678_;
goto v___jp_669_;
}
else
{
lean_object* v_ended_675_; 
v_ended_675_ = lean_ctor_get(v_a_668_, 4);
if (!lean_is_scalar(v_ended_675_))
{
uint8_t v___x_677_; 
v___x_677_ = 1;
v___y_670_ = v___x_677_;
goto v___jp_669_;
}
else
{
uint8_t v___x_676_; 
v___x_676_ = 0;
v___y_670_ = v___x_676_;
goto v___jp_669_;
}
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
if (!lean_is_scalar(v_pendingConsumer_712_))
{
uint8_t v___x_714_; 
v___x_714_ = 1;
v___y_708_ = v___x_714_;
goto v___jp_707_;
}
else
{
uint8_t v___x_713_; 
v___x_713_ = 0;
v___y_708_ = v___x_713_;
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
uint8_t v___x_1560__boxed_760_; lean_object* v_res_761_; 
v___x_1560__boxed_760_ = lean_unbox(v___x_756_);
v_res_761_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__1(v_ending_754_, v_knownSize_755_, v___x_1560__boxed_760_, v___y_757_, v_inst_758_, v_a_759_);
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
if (!lean_is_scalar(v_leftover_772_))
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
else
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
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__3___boxed(lean_object* v_ending_795_, lean_object* v_knownSize_796_, lean_object* v___x_797_, lean_object* v_inst_798_, lean_object* v_leftover_799_, lean_object* v_toApplicative_800_, lean_object* v_toBind_801_, lean_object* v_inst_802_, lean_object* v___f_803_, lean_object* v_____r_804_, lean_object* v___y_805_){
_start:
{
uint8_t v___x_1587__boxed_806_; lean_object* v_res_807_; 
v___x_1587__boxed_806_ = lean_unbox(v___x_797_);
v_res_807_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__3(v_ending_795_, v_knownSize_796_, v___x_1587__boxed_806_, v_inst_798_, v_leftover_799_, v_toApplicative_800_, v_toBind_801_, v_inst_802_, v___f_803_, v_____r_804_, v___y_805_);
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
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__5(lean_object* v_pendingProducer_816_, lean_object* v_toApplicative_817_, lean_object* v___f_818_, uint8_t v___x_819_, lean_object* v_inst_820_, lean_object* v_toBind_821_, lean_object* v_____r_822_, lean_object* v___y_823_){
_start:
{
if (lean_obj_tag(v_pendingProducer_816_) == 1)
{
lean_object* v_val_824_; lean_object* v_toFunctor_825_; lean_object* v_done_826_; lean_object* v_mapConst_827_; lean_object* v___f_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; 
v_val_824_ = lean_ctor_get(v_pendingProducer_816_, 0);
lean_inc(v_val_824_);
lean_dec_ref_known(v_pendingProducer_816_, 1);
v_toFunctor_825_ = lean_ctor_get(v_toApplicative_817_, 0);
lean_inc_ref(v_toFunctor_825_);
lean_dec_ref(v_toApplicative_817_);
v_done_826_ = lean_ctor_get(v_val_824_, 1);
lean_inc(v_done_826_);
lean_dec(v_val_824_);
v_mapConst_827_ = lean_ctor_get(v_toFunctor_825_, 1);
lean_inc(v_mapConst_827_);
lean_dec_ref(v_toFunctor_825_);
lean_inc(v___y_823_);
v___f_828_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__4___boxed), 3, 2);
lean_closure_set(v___f_828_, 0, v___f_818_);
lean_closure_set(v___f_828_, 1, v___y_823_);
v___x_829_ = lean_box(v___x_819_);
v___x_830_ = lean_alloc_closure((void*)(l_IO_Promise_resolve___boxed), 4, 3);
lean_closure_set(v___x_830_, 0, lean_box(0));
lean_closure_set(v___x_830_, 1, v___x_829_);
lean_closure_set(v___x_830_, 2, v_done_826_);
v___x_831_ = lean_apply_2(v_inst_820_, lean_box(0), v___x_830_);
v___x_832_ = lean_box(0);
v___x_833_ = lean_apply_4(v_mapConst_827_, lean_box(0), lean_box(0), v___x_832_, v___x_831_);
v___x_834_ = lean_apply_4(v_toBind_821_, lean_box(0), lean_box(0), v___x_833_, v___f_828_);
return v___x_834_;
}
else
{
lean_object* v___x_835_; lean_object* v___x_836_; 
lean_dec(v_toBind_821_);
lean_dec(v_inst_820_);
lean_dec_ref(v_toApplicative_817_);
lean_dec(v_pendingProducer_816_);
v___x_835_ = lean_box(0);
lean_inc(v___y_823_);
v___x_836_ = lean_apply_2(v___f_818_, v___x_835_, v___y_823_);
return v___x_836_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__5___boxed(lean_object* v_pendingProducer_837_, lean_object* v_toApplicative_838_, lean_object* v___f_839_, lean_object* v___x_840_, lean_object* v_inst_841_, lean_object* v_toBind_842_, lean_object* v_____r_843_, lean_object* v___y_844_){
_start:
{
uint8_t v___x_1639__boxed_845_; lean_object* v_res_846_; 
v___x_1639__boxed_845_ = lean_unbox(v___x_840_);
v_res_846_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__5(v_pendingProducer_837_, v_toApplicative_838_, v___f_839_, v___x_1639__boxed_845_, v_inst_841_, v_toBind_842_, v_____r_843_, v___y_844_);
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
if (lean_obj_tag(v_closedWaiter_859_) == 1)
{
lean_object* v_val_868_; lean_object* v___f_869_; lean_object* v___x_870_; lean_object* v___f_871_; lean_object* v___x_872_; lean_object* v___x_1473__overap_873_; lean_object* v___x_874_; lean_object* v___x_875_; 
v_val_868_ = lean_ctor_get(v_closedWaiter_859_, 0);
lean_inc(v_val_868_);
lean_dec_ref_known(v_closedWaiter_859_, 1);
lean_inc_n(v___y_867_, 2);
v___f_869_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__4___boxed), 3, 2);
lean_closure_set(v___f_869_, 0, v___f_860_);
lean_closure_set(v___f_869_, 1, v___y_867_);
v___x_870_ = lean_box(0);
v___f_871_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__7___boxed), 4, 2);
lean_closure_set(v___f_871_, 0, v___x_870_);
lean_closure_set(v___f_871_, 1, v_inst_861_);
v___x_872_ = lean_alloc_closure((void*)(l_ReaderT_pure___boxed), 6, 5);
lean_closure_set(v___x_872_, 0, lean_box(0));
lean_closure_set(v___x_872_, 1, lean_box(0));
lean_closure_set(v___x_872_, 2, v_inst_862_);
lean_closure_set(v___x_872_, 3, lean_box(0));
lean_closure_set(v___x_872_, 4, v___x_870_);
v___x_1473__overap_873_ = l_Std_Async_Waiter_race___redArg(v___x_863_, v___f_864_, v_val_868_, v___x_872_, v___f_871_);
v___x_874_ = lean_apply_1(v___x_1473__overap_873_, v___y_867_);
v___x_875_ = lean_apply_4(v_toBind_865_, lean_box(0), lean_box(0), v___x_874_, v___f_869_);
return v___x_875_;
}
else
{
lean_object* v___x_876_; lean_object* v___x_877_; 
lean_dec(v_toBind_865_);
lean_dec(v___f_864_);
lean_dec_ref(v___x_863_);
lean_dec_ref(v_inst_862_);
lean_dec(v_inst_861_);
lean_dec(v_closedWaiter_859_);
v___x_876_ = lean_box(0);
lean_inc(v___y_867_);
v___x_877_ = lean_apply_2(v___f_860_, v___x_876_, v___y_867_);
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
lean_closure_set(v___f_908_, 1, v_toApplicative_891_);
lean_closure_set(v___f_908_, 2, v___f_906_);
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
if (lean_obj_tag(v_interestWaiter_900_) == 1)
{
lean_object* v_toFunctor_910_; lean_object* v_val_911_; lean_object* v_mapConst_912_; lean_object* v___f_913_; lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; 
lean_dec_ref(v___f_908_);
lean_dec(v___f_899_);
lean_dec_ref(v___x_898_);
lean_dec_ref(v_inst_897_);
lean_dec(v_closedWaiter_896_);
v_toFunctor_910_ = lean_ctor_get(v_toApplicative_891_, 0);
lean_inc_ref(v_toFunctor_910_);
lean_dec_ref(v_toApplicative_891_);
v_val_911_ = lean_ctor_get(v_interestWaiter_900_, 0);
lean_inc(v_val_911_);
lean_dec_ref_known(v_interestWaiter_900_, 1);
v_mapConst_912_ = lean_ctor_get(v_toFunctor_910_, 1);
lean_inc(v_mapConst_912_);
lean_dec_ref(v_toFunctor_910_);
lean_inc(v___y_904_);
v___f_913_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__4___boxed), 3, 2);
lean_closure_set(v___f_913_, 0, v___f_909_);
lean_closure_set(v___f_913_, 1, v___y_904_);
v___x_914_ = lean_box(v___x_889_);
v___x_915_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_resolveInterestWaiter___boxed), 3, 2);
lean_closure_set(v___x_915_, 0, v_val_911_);
lean_closure_set(v___x_915_, 1, v___x_914_);
v___x_916_ = lean_apply_2(v_inst_893_, lean_box(0), v___x_915_);
v___x_917_ = lean_box(0);
v___x_918_ = lean_apply_4(v_mapConst_912_, lean_box(0), lean_box(0), v___x_917_, v___x_916_);
v___x_919_ = lean_apply_4(v_toBind_892_, lean_box(0), lean_box(0), v___x_918_, v___f_913_);
return v___x_919_;
}
else
{
lean_object* v___x_920_; lean_object* v___x_921_; 
lean_dec_ref(v___f_909_);
lean_dec(v_interestWaiter_900_);
lean_dec_ref(v_toApplicative_891_);
v___x_920_ = lean_box(0);
v___x_921_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__6(v_closedWaiter_896_, v___f_908_, v_inst_893_, v_inst_897_, v___x_898_, v___f_899_, v_toBind_892_, v___x_920_, v___y_904_);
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
uint8_t v___x_1727__boxed_939_; lean_object* v_res_940_; 
v___x_1727__boxed_939_ = lean_unbox(v___x_923_);
v_res_940_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__9(v_ending_922_, v___x_1727__boxed_939_, v_inst_924_, v_toApplicative_925_, v_toBind_926_, v_inst_927_, v___f_928_, v_pendingProducer_929_, v_closedWaiter_930_, v_inst_931_, v___x_932_, v___f_933_, v_interestWaiter_934_, v_____r_935_, v_leftover_936_, v_knownSize_937_, v___y_938_);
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
if (!lean_is_scalar(v_ended_995_))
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
else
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
if (!lean_is_scalar(v_pendingProducer_996_))
{
lean_object* v___x_1054_; 
lean_dec(v_pendingIncomplete_1001_);
v___x_1054_ = lean_box(0);
v___y_1006_ = v___x_1054_;
goto v___jp_1005_;
}
else
{
if (!lean_is_scalar(v_pendingIncomplete_1001_))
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
else
{
lean_object* v___x_1039_; 
v___x_1039_ = lean_box(0);
v___y_1006_ = v___x_1039_;
goto v___jp_1005_;
}
}
v___jp_1005_:
{
if (lean_obj_tag(v_pendingConsumer_997_) == 1)
{
lean_dec(v_closedWaiter_999_);
lean_dec(v_interestWaiter_998_);
lean_dec(v_pendingProducer_996_);
lean_dec(v___f_981_);
lean_dec_ref(v___x_980_);
lean_dec_ref(v_inst_979_);
lean_dec_ref(v___f_978_);
lean_dec(v_inst_977_);
if (!lean_is_scalar(v___y_1006_))
{
lean_object* v_val_1024_; lean_object* v___x_1026_; uint8_t v_isShared_1027_; uint8_t v_isSharedCheck_1036_; 
lean_dec(v_ending_976_);
lean_dec_ref(v_toApplicative_973_);
v_val_1024_ = lean_ctor_get(v_pendingConsumer_997_, 0);
v_isSharedCheck_1036_ = !lean_is_exclusive(v_pendingConsumer_997_);
if (v_isSharedCheck_1036_ == 0)
{
v___x_1026_ = v_pendingConsumer_997_;
v_isShared_1027_ = v_isSharedCheck_1036_;
goto v_resetjp_1025_;
}
else
{
lean_inc(v_val_1024_);
lean_dec(v_pendingConsumer_997_);
v___x_1026_ = lean_box(0);
v_isShared_1027_ = v_isSharedCheck_1036_;
goto v_resetjp_1025_;
}
v_resetjp_1025_:
{
lean_object* v_val_1028_; lean_object* v___f_1029_; lean_object* v___x_1031_; 
v_val_1028_ = lean_ctor_get(v___y_1006_, 0);
lean_inc(v_val_1028_);
lean_inc(v_a_982_);
lean_inc_ref(v___y_1006_);
v___f_1029_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__10___boxed), 6, 5);
lean_closure_set(v___f_1029_, 0, v___f_1004_);
lean_closure_set(v___f_1029_, 1, v___y_1006_);
lean_closure_set(v___f_1029_, 2, v_knownSize_1000_);
lean_closure_set(v___f_1029_, 3, v_a_982_);
lean_closure_set(v___f_1029_, 4, v_val_1028_);
if (v_isShared_1027_ == 0)
{
lean_ctor_set(v___x_1026_, 0, v___y_1006_);
v___x_1031_ = v___x_1026_;
goto v_reusejp_1030_;
}
else
{
lean_object* v_reuseFailAlloc_1035_; 
v_reuseFailAlloc_1035_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1035_, 0, v___y_1006_);
v___x_1031_ = v_reuseFailAlloc_1035_;
goto v_reusejp_1030_;
}
v_reusejp_1030_:
{
lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; 
v___x_1032_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve___boxed), 3, 2);
lean_closure_set(v___x_1032_, 0, v_val_1024_);
lean_closure_set(v___x_1032_, 1, v___x_1031_);
v___x_1033_ = lean_apply_2(v_inst_974_, lean_box(0), v___x_1032_);
v___x_1034_ = lean_apply_4(v_toBind_975_, lean_box(0), lean_box(0), v___x_1033_, v___f_1029_);
return v___x_1034_;
}
}
}
else
{
lean_object* v_val_1007_; lean_object* v___x_1009_; uint8_t v_isShared_1010_; uint8_t v_isSharedCheck_1023_; 
v_val_1007_ = lean_ctor_get(v_pendingConsumer_997_, 0);
v_isSharedCheck_1023_ = !lean_is_exclusive(v_pendingConsumer_997_);
if (v_isSharedCheck_1023_ == 0)
{
v___x_1009_ = v_pendingConsumer_997_;
v_isShared_1010_ = v_isSharedCheck_1023_;
goto v_resetjp_1008_;
}
else
{
lean_inc(v_val_1007_);
lean_dec(v_pendingConsumer_997_);
v___x_1009_ = lean_box(0);
v_isShared_1010_ = v_isSharedCheck_1023_;
goto v_resetjp_1008_;
}
v_resetjp_1008_:
{
lean_object* v___f_1011_; 
lean_inc(v_a_982_);
v___f_1011_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__8___boxed), 5, 4);
lean_closure_set(v___f_1011_, 0, v___f_1004_);
lean_closure_set(v___f_1011_, 1, v___y_1006_);
lean_closure_set(v___f_1011_, 2, v_knownSize_1000_);
lean_closure_set(v___f_1011_, 3, v_a_982_);
if (!lean_is_scalar(v_ending_976_))
{
lean_object* v_err_1015_; lean_object* v___x_1017_; uint8_t v_isShared_1018_; uint8_t v_isSharedCheck_1022_; 
lean_del_object(v___x_1009_);
v_err_1015_ = lean_ctor_get(v_ending_976_, 0);
v_isSharedCheck_1022_ = !lean_is_exclusive(v_ending_976_);
if (v_isSharedCheck_1022_ == 0)
{
v___x_1017_ = v_ending_976_;
v_isShared_1018_ = v_isSharedCheck_1022_;
goto v_resetjp_1016_;
}
else
{
lean_inc(v_err_1015_);
lean_dec(v_ending_976_);
v___x_1017_ = lean_box(0);
v_isShared_1018_ = v_isSharedCheck_1022_;
goto v_resetjp_1016_;
}
v_resetjp_1016_:
{
lean_object* v___x_1020_; 
if (v_isShared_1018_ == 0)
{
lean_ctor_set_tag(v___x_1017_, 0);
v___x_1020_ = v___x_1017_;
goto v_reusejp_1019_;
}
else
{
lean_object* v_reuseFailAlloc_1021_; 
v_reuseFailAlloc_1021_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1021_, 0, v_err_1015_);
v___x_1020_ = v_reuseFailAlloc_1021_;
goto v_reusejp_1019_;
}
v_reusejp_1019_:
{
v___y_985_ = v_val_1007_;
v___y_986_ = v___f_1011_;
v___y_987_ = v___x_1020_;
goto v___jp_984_;
}
}
}
else
{
lean_object* v___x_1013_; 
if (v_isShared_1010_ == 0)
{
lean_ctor_set(v___x_1009_, 0, v___y_1006_);
v___x_1013_ = v___x_1009_;
goto v_reusejp_1012_;
}
else
{
lean_object* v_reuseFailAlloc_1014_; 
v_reuseFailAlloc_1014_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1014_, 0, v___y_1006_);
v___x_1013_ = v_reuseFailAlloc_1014_;
goto v_reusejp_1012_;
}
v_reusejp_1012_:
{
v___y_985_ = v_val_1007_;
v___y_986_ = v___f_1011_;
v___y_987_ = v___x_1013_;
goto v___jp_984_;
}
}
}
}
}
else
{
lean_object* v___x_1037_; lean_object* v___x_1038_; 
lean_dec_ref(v___f_1004_);
lean_dec(v_pendingConsumer_997_);
v___x_1037_ = lean_box(0);
v___x_1038_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__9(v_ending_976_, v___x_1002_, v_inst_977_, v_toApplicative_973_, v_toBind_975_, v_inst_974_, v___f_978_, v_pendingProducer_996_, v_closedWaiter_999_, v_inst_979_, v___x_980_, v___f_981_, v_interestWaiter_998_, v___x_1037_, v___y_1006_, v_knownSize_1000_, v_a_982_);
return v___x_1038_;
}
}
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
lean_closure_set(v___x_990_, 0, v___y_985_);
lean_closure_set(v___x_990_, 1, v___y_987_);
v___x_991_ = lean_apply_2(v_inst_974_, lean_box(0), v___x_990_);
v___x_992_ = lean_box(0);
v___x_993_ = lean_apply_4(v_mapConst_989_, lean_box(0), lean_box(0), v___x_992_, v___x_991_);
v___x_994_ = lean_apply_4(v_toBind_975_, lean_box(0), lean_box(0), v___x_993_, v___y_986_);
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
if (lean_obj_tag(v_pendingProducer_1174_) == 1)
{
lean_object* v_val_1175_; lean_object* v_pendingConsumer_1176_; lean_object* v_interestWaiter_1177_; lean_object* v_closedWaiter_1178_; lean_object* v_ended_1179_; lean_object* v_knownSize_1180_; lean_object* v_pendingIncomplete_1181_; uint8_t v_closeAfterProducer_1182_; lean_object* v___x_1184_; uint8_t v_isShared_1185_; uint8_t v_isSharedCheck_1202_; 
v_val_1175_ = lean_ctor_get(v_pendingProducer_1174_, 0);
lean_inc(v_val_1175_);
v_pendingConsumer_1176_ = lean_ctor_get(v_a_1173_, 1);
v_interestWaiter_1177_ = lean_ctor_get(v_a_1173_, 2);
v_closedWaiter_1178_ = lean_ctor_get(v_a_1173_, 3);
v_ended_1179_ = lean_ctor_get(v_a_1173_, 4);
v_knownSize_1180_ = lean_ctor_get(v_a_1173_, 5);
v_pendingIncomplete_1181_ = lean_ctor_get(v_a_1173_, 6);
v_closeAfterProducer_1182_ = lean_ctor_get_uint8(v_a_1173_, sizeof(void*)*7);
v_isSharedCheck_1202_ = !lean_is_exclusive(v_a_1173_);
if (v_isSharedCheck_1202_ == 0)
{
lean_object* v_unused_1203_; 
v_unused_1203_ = lean_ctor_get(v_a_1173_, 0);
lean_dec(v_unused_1203_);
v___x_1184_ = v_a_1173_;
v_isShared_1185_ = v_isSharedCheck_1202_;
goto v_resetjp_1183_;
}
else
{
lean_inc(v_pendingIncomplete_1181_);
lean_inc(v_knownSize_1180_);
lean_inc(v_ended_1179_);
lean_inc(v_closedWaiter_1178_);
lean_inc(v_interestWaiter_1177_);
lean_inc(v_pendingConsumer_1176_);
lean_dec(v_a_1173_);
v___x_1184_ = lean_box(0);
v_isShared_1185_ = v_isSharedCheck_1202_;
goto v_resetjp_1183_;
}
v_resetjp_1183_:
{
lean_object* v_chunk_1186_; lean_object* v_done_1187_; lean_object* v___x_1188_; lean_object* v___f_1189_; lean_object* v___f_1190_; lean_object* v___x_1191_; lean_object* v___f_1192_; lean_object* v___f_1193_; lean_object* v___x_1194_; uint8_t v___x_1195_; lean_object* v___x_1197_; 
v_chunk_1186_ = lean_ctor_get(v_val_1175_, 0);
lean_inc_ref_n(v_chunk_1186_, 2);
v_done_1187_ = lean_ctor_get(v_val_1175_, 1);
lean_inc(v_done_1187_);
lean_dec(v_val_1175_);
v___x_1188_ = lean_box(0);
lean_inc_ref(v_toApplicative_1167_);
v___f_1189_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_1189_, 0, v_toApplicative_1167_);
lean_closure_set(v___f_1189_, 1, v_chunk_1186_);
lean_inc_n(v_a_1168_, 2);
lean_inc_ref(v___f_1189_);
v___f_1190_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_1190_, 0, v___f_1189_);
lean_closure_set(v___f_1190_, 1, v_a_1168_);
v___x_1191_ = lean_box(v_closeAfterProducer_1182_);
lean_inc_n(v_toBind_1172_, 2);
lean_inc(v_inst_1171_);
lean_inc(v_inst_1170_);
v___f_1192_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__2___boxed), 9, 8);
lean_closure_set(v___f_1192_, 0, v___x_1191_);
lean_closure_set(v___f_1192_, 1, v___f_1189_);
lean_closure_set(v___f_1192_, 2, v_a_1168_);
lean_closure_set(v___f_1192_, 3, v_inst_1169_);
lean_closure_set(v___f_1192_, 4, v_inst_1170_);
lean_closure_set(v___f_1192_, 5, v_inst_1171_);
lean_closure_set(v___f_1192_, 6, v_toBind_1172_);
lean_closure_set(v___f_1192_, 7, v___f_1190_);
v___f_1193_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg___lam__3), 6, 5);
lean_closure_set(v___f_1193_, 0, v_toApplicative_1167_);
lean_closure_set(v___f_1193_, 1, v_done_1187_);
lean_closure_set(v___f_1193_, 2, v_inst_1171_);
lean_closure_set(v___f_1193_, 3, v_toBind_1172_);
lean_closure_set(v___f_1193_, 4, v___f_1192_);
v___x_1194_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize(v_knownSize_1180_, v_chunk_1186_);
lean_dec_ref(v_chunk_1186_);
v___x_1195_ = 0;
if (v_isShared_1185_ == 0)
{
lean_ctor_set(v___x_1184_, 5, v___x_1194_);
lean_ctor_set(v___x_1184_, 0, v___x_1188_);
v___x_1197_ = v___x_1184_;
goto v_reusejp_1196_;
}
else
{
lean_object* v_reuseFailAlloc_1201_; 
v_reuseFailAlloc_1201_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_1201_, 0, v___x_1188_);
lean_ctor_set(v_reuseFailAlloc_1201_, 1, v_pendingConsumer_1176_);
lean_ctor_set(v_reuseFailAlloc_1201_, 2, v_interestWaiter_1177_);
lean_ctor_set(v_reuseFailAlloc_1201_, 3, v_closedWaiter_1178_);
lean_ctor_set(v_reuseFailAlloc_1201_, 4, v_ended_1179_);
lean_ctor_set(v_reuseFailAlloc_1201_, 5, v___x_1194_);
lean_ctor_set(v_reuseFailAlloc_1201_, 6, v_pendingIncomplete_1181_);
v___x_1197_ = v_reuseFailAlloc_1201_;
goto v_reusejp_1196_;
}
v_reusejp_1196_:
{
lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; 
lean_ctor_set_uint8(v___x_1197_, sizeof(void*)*7, v___x_1195_);
lean_inc(v_a_1168_);
v___x_1198_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_set___boxed), 5, 4);
lean_closure_set(v___x_1198_, 0, lean_box(0));
lean_closure_set(v___x_1198_, 1, lean_box(0));
lean_closure_set(v___x_1198_, 2, v_a_1168_);
lean_closure_set(v___x_1198_, 3, v___x_1197_);
v___x_1199_ = lean_apply_2(v_inst_1170_, lean_box(0), v___x_1198_);
v___x_1200_ = lean_apply_4(v_toBind_1172_, lean_box(0), lean_box(0), v___x_1199_, v___f_1193_);
return v___x_1200_;
}
}
}
else
{
lean_object* v_toPure_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; 
lean_dec_ref(v_a_1173_);
lean_dec(v_toBind_1172_);
lean_dec(v_inst_1171_);
lean_dec(v_inst_1170_);
lean_dec_ref(v_inst_1169_);
v_toPure_1204_ = lean_ctor_get(v_toApplicative_1167_, 1);
lean_inc(v_toPure_1204_);
lean_dec_ref(v_toApplicative_1167_);
v___x_1205_ = lean_box(0);
v___x_1206_ = lean_apply_2(v_toPure_1204_, lean_box(0), v___x_1205_);
return v___x_1206_;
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
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___lam__0(lean_object* v_toApplicative_1244_, lean_object* v_a_1245_){
_start:
{
lean_object* v_ended_1250_; 
v_ended_1250_ = lean_ctor_get(v_a_1245_, 4);
lean_inc(v_ended_1250_);
lean_dec_ref(v_a_1245_);
if (lean_obj_tag(v_ended_1250_) == 1)
{
lean_object* v_val_1251_; 
v_val_1251_ = lean_ctor_get(v_ended_1250_, 0);
lean_inc(v_val_1251_);
lean_dec_ref_known(v_ended_1250_, 1);
if (lean_obj_tag(v_val_1251_) == 1)
{
lean_object* v_err_1252_; lean_object* v___x_1254_; uint8_t v_isShared_1255_; uint8_t v_isSharedCheck_1261_; 
v_err_1252_ = lean_ctor_get(v_val_1251_, 0);
v_isSharedCheck_1261_ = !lean_is_exclusive(v_val_1251_);
if (v_isSharedCheck_1261_ == 0)
{
v___x_1254_ = v_val_1251_;
v_isShared_1255_ = v_isSharedCheck_1261_;
goto v_resetjp_1253_;
}
else
{
lean_inc(v_err_1252_);
lean_dec(v_val_1251_);
v___x_1254_ = lean_box(0);
v_isShared_1255_ = v_isSharedCheck_1261_;
goto v_resetjp_1253_;
}
v_resetjp_1253_:
{
lean_object* v_toPure_1256_; lean_object* v___x_1258_; 
v_toPure_1256_ = lean_ctor_get(v_toApplicative_1244_, 1);
lean_inc(v_toPure_1256_);
lean_dec_ref(v_toApplicative_1244_);
if (v_isShared_1255_ == 0)
{
lean_ctor_set_tag(v___x_1254_, 0);
v___x_1258_ = v___x_1254_;
goto v_reusejp_1257_;
}
else
{
lean_object* v_reuseFailAlloc_1260_; 
v_reuseFailAlloc_1260_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1260_, 0, v_err_1252_);
v___x_1258_ = v_reuseFailAlloc_1260_;
goto v_reusejp_1257_;
}
v_reusejp_1257_:
{
lean_object* v___x_1259_; 
v___x_1259_ = lean_apply_2(v_toPure_1256_, lean_box(0), v___x_1258_);
return v___x_1259_;
}
}
}
else
{
lean_dec(v_val_1251_);
goto v___jp_1246_;
}
}
else
{
lean_dec(v_ended_1250_);
goto v___jp_1246_;
}
v___jp_1246_:
{
lean_object* v_toPure_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; 
v_toPure_1247_ = lean_ctor_get(v_toApplicative_1244_, 1);
lean_inc(v_toPure_1247_);
lean_dec_ref(v_toApplicative_1244_);
v___x_1248_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___lam__0___closed__0));
v___x_1249_ = lean_apply_2(v_toPure_1247_, lean_box(0), v___x_1248_);
return v___x_1249_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___lam__1(lean_object* v_toApplicative_1262_, lean_object* v_a_1263_, lean_object* v_inst_1264_, lean_object* v_toBind_1265_, lean_object* v___f_1266_, lean_object* v_a_1267_){
_start:
{
if (lean_obj_tag(v_a_1267_) == 1)
{
lean_object* v_toPure_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; 
lean_dec(v___f_1266_);
lean_dec(v_toBind_1265_);
lean_dec(v_inst_1264_);
v_toPure_1268_ = lean_ctor_get(v_toApplicative_1262_, 1);
lean_inc(v_toPure_1268_);
lean_dec_ref(v_toApplicative_1262_);
v___x_1269_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1269_, 0, v_a_1267_);
v___x_1270_ = lean_apply_2(v_toPure_1268_, lean_box(0), v___x_1269_);
return v___x_1270_;
}
else
{
lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; 
lean_dec(v_a_1267_);
lean_dec_ref(v_toApplicative_1262_);
lean_inc(v_a_1263_);
v___x_1271_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1271_, 0, lean_box(0));
lean_closure_set(v___x_1271_, 1, lean_box(0));
lean_closure_set(v___x_1271_, 2, v_a_1263_);
v___x_1272_ = lean_apply_2(v_inst_1264_, lean_box(0), v___x_1271_);
v___x_1273_ = lean_apply_4(v_toBind_1265_, lean_box(0), lean_box(0), v___x_1272_, v___f_1266_);
return v___x_1273_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___lam__1___boxed(lean_object* v_toApplicative_1274_, lean_object* v_a_1275_, lean_object* v_inst_1276_, lean_object* v_toBind_1277_, lean_object* v___f_1278_, lean_object* v_a_1279_){
_start:
{
lean_object* v_res_1280_; 
v_res_1280_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___lam__1(v_toApplicative_1274_, v_a_1275_, v_inst_1276_, v_toBind_1277_, v___f_1278_, v_a_1279_);
lean_dec(v_a_1275_);
return v_res_1280_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg(lean_object* v_inst_1281_, lean_object* v_inst_1282_, lean_object* v_inst_1283_, lean_object* v_a_1284_){
_start:
{
lean_object* v_toApplicative_1285_; lean_object* v_toBind_1286_; lean_object* v___f_1287_; lean_object* v___f_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; 
v_toApplicative_1285_ = lean_ctor_get(v_inst_1281_, 0);
v_toBind_1286_ = lean_ctor_get(v_inst_1281_, 1);
lean_inc_n(v_toBind_1286_, 2);
lean_inc_ref_n(v_toApplicative_1285_, 2);
v___f_1287_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1287_, 0, v_toApplicative_1285_);
lean_inc(v_inst_1282_);
lean_inc(v_a_1284_);
v___f_1288_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___lam__1___boxed), 6, 5);
lean_closure_set(v___f_1288_, 0, v_toApplicative_1285_);
lean_closure_set(v___f_1288_, 1, v_a_1284_);
lean_closure_set(v___f_1288_, 2, v_inst_1282_);
lean_closure_set(v___f_1288_, 3, v_toBind_1286_);
lean_closure_set(v___f_1288_, 4, v___f_1287_);
v___x_1289_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___redArg(v_inst_1281_, v_inst_1282_, v_inst_1283_, v_a_1284_);
v___x_1290_ = lean_apply_4(v_toBind_1286_, lean_box(0), lean_box(0), v___x_1289_, v___f_1288_);
return v___x_1290_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___boxed(lean_object* v_inst_1291_, lean_object* v_inst_1292_, lean_object* v_inst_1293_, lean_object* v_a_1294_){
_start:
{
lean_object* v_res_1295_; 
v_res_1295_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg(v_inst_1291_, v_inst_1292_, v_inst_1293_, v_a_1294_);
lean_dec(v_a_1294_);
return v_res_1295_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27(lean_object* v_m_1296_, lean_object* v_inst_1297_, lean_object* v_inst_1298_, lean_object* v_inst_1299_, lean_object* v_a_1300_){
_start:
{
lean_object* v___x_1301_; 
v___x_1301_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg(v_inst_1297_, v_inst_1298_, v_inst_1299_, v_a_1300_);
return v___x_1301_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___boxed(lean_object* v_m_1302_, lean_object* v_inst_1303_, lean_object* v_inst_1304_, lean_object* v_inst_1305_, lean_object* v_a_1306_){
_start:
{
lean_object* v_res_1307_; 
v_res_1307_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27(v_m_1302_, v_inst_1303_, v_inst_1304_, v_inst_1305_, v_a_1306_);
lean_dec(v_a_1306_);
return v_res_1307_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0(lean_object* v_pendingProducer_1312_, lean_object* v_pendingConsumer_1313_, lean_object* v_interestWaiter_1314_, lean_object* v_ended_1315_, lean_object* v_knownSize_1316_, lean_object* v_pendingIncomplete_1317_, uint8_t v_closeAfterProducer_1318_, lean_object* v_closedWaiter_1319_, lean_object* v___y_1320_){
_start:
{
lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; 
v___x_1322_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_1322_, 0, v_pendingProducer_1312_);
lean_ctor_set(v___x_1322_, 1, v_pendingConsumer_1313_);
lean_ctor_set(v___x_1322_, 2, v_interestWaiter_1314_);
lean_ctor_set(v___x_1322_, 3, v_closedWaiter_1319_);
lean_ctor_set(v___x_1322_, 4, v_ended_1315_);
lean_ctor_set(v___x_1322_, 5, v_knownSize_1316_);
lean_ctor_set(v___x_1322_, 6, v_pendingIncomplete_1317_);
lean_ctor_set_uint8(v___x_1322_, sizeof(void*)*7, v_closeAfterProducer_1318_);
v___x_1323_ = lean_st_ref_swap(v___y_1320_, v___x_1322_);
lean_dec(v___x_1323_);
v___x_1324_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_1324_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___boxed(lean_object* v_pendingProducer_1325_, lean_object* v_pendingConsumer_1326_, lean_object* v_interestWaiter_1327_, lean_object* v_ended_1328_, lean_object* v_knownSize_1329_, lean_object* v_pendingIncomplete_1330_, lean_object* v_closeAfterProducer_1331_, lean_object* v_closedWaiter_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_){
_start:
{
uint8_t v_closeAfterProducer_boxed_1335_; lean_object* v_res_1336_; 
v_closeAfterProducer_boxed_1335_ = lean_unbox(v_closeAfterProducer_1331_);
v_res_1336_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0(v_pendingProducer_1325_, v_pendingConsumer_1326_, v_interestWaiter_1327_, v_ended_1328_, v_knownSize_1329_, v_pendingIncomplete_1330_, v_closeAfterProducer_boxed_1335_, v_closedWaiter_1332_, v___y_1333_);
lean_dec(v___y_1333_);
return v_res_1336_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__1(lean_object* v___f_1337_, lean_object* v___y_1338_, lean_object* v_x_1339_){
_start:
{
if (lean_ptr_tag(v_x_1339_) == 0)
{
lean_object* v_a_1341_; lean_object* v___x_1343_; uint8_t v_isShared_1344_; uint8_t v_isSharedCheck_1349_; 
lean_dec_ref(v___f_1337_);
v_a_1341_ = lean_ctor_get(v_x_1339_, 0);
v_isSharedCheck_1349_ = !lean_is_exclusive(v_x_1339_);
if (v_isSharedCheck_1349_ == 0)
{
v___x_1343_ = v_x_1339_;
v_isShared_1344_ = v_isSharedCheck_1349_;
goto v_resetjp_1342_;
}
else
{
lean_inc(v_a_1341_);
lean_dec(v_x_1339_);
v___x_1343_ = lean_box(0);
v_isShared_1344_ = v_isSharedCheck_1349_;
goto v_resetjp_1342_;
}
v_resetjp_1342_:
{
lean_object* v___x_1346_; 
if (v_isShared_1344_ == 0)
{
v___x_1346_ = v___x_1343_;
goto v_reusejp_1345_;
}
else
{
lean_object* v_reuseFailAlloc_1348_; 
v_reuseFailAlloc_1348_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1348_, 0, v_a_1341_);
v___x_1346_ = v_reuseFailAlloc_1348_;
goto v_reusejp_1345_;
}
v_reusejp_1345_:
{
lean_object* v___x_1347_; 
v___x_1347_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1347_, 0, v___x_1346_);
return v___x_1347_;
}
}
}
else
{
lean_object* v_a_1350_; lean_object* v___x_1351_; 
v_a_1350_ = lean_ctor_get(v_x_1339_, 0);
lean_inc(v_a_1350_);
lean_dec_ref_known(v_x_1339_, 1);
lean_inc(v___y_1338_);
v___x_1351_ = lean_apply_3(v___f_1337_, v_a_1350_, v___y_1338_, lean_box(0));
return v___x_1351_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__1___boxed(lean_object* v___f_1352_, lean_object* v___y_1353_, lean_object* v_x_1354_, lean_object* v___y_1355_){
_start:
{
lean_object* v_res_1356_; 
v_res_1356_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__1(v___f_1352_, v___y_1353_, v_x_1354_);
lean_dec(v___y_1353_);
return v_res_1356_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__4(lean_object* v_closedWaiter_1361_, lean_object* v___f_1362_, lean_object* v___f_1363_, lean_object* v_x_1364_){
_start:
{
if (lean_ptr_tag(v_x_1364_) == 0)
{
lean_object* v_a_1366_; lean_object* v___x_1368_; uint8_t v_isShared_1369_; uint8_t v_isSharedCheck_1374_; 
lean_dec_ref(v___f_1363_);
lean_dec_ref(v___f_1362_);
lean_dec(v_closedWaiter_1361_);
v_a_1366_ = lean_ctor_get(v_x_1364_, 0);
v_isSharedCheck_1374_ = !lean_is_exclusive(v_x_1364_);
if (v_isSharedCheck_1374_ == 0)
{
v___x_1368_ = v_x_1364_;
v_isShared_1369_ = v_isSharedCheck_1374_;
goto v_resetjp_1367_;
}
else
{
lean_inc(v_a_1366_);
lean_dec(v_x_1364_);
v___x_1368_ = lean_box(0);
v_isShared_1369_ = v_isSharedCheck_1374_;
goto v_resetjp_1367_;
}
v_resetjp_1367_:
{
lean_object* v___x_1371_; 
if (v_isShared_1369_ == 0)
{
v___x_1371_ = v___x_1368_;
goto v_reusejp_1370_;
}
else
{
lean_object* v_reuseFailAlloc_1373_; 
v_reuseFailAlloc_1373_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1373_, 0, v_a_1366_);
v___x_1371_ = v_reuseFailAlloc_1373_;
goto v_reusejp_1370_;
}
v_reusejp_1370_:
{
lean_object* v___x_1372_; 
v___x_1372_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1372_, 0, v___x_1371_);
return v___x_1372_;
}
}
}
else
{
lean_object* v_a_1375_; lean_object* v___x_1377_; uint8_t v_isShared_1378_; uint8_t v_isSharedCheck_1391_; 
v_a_1375_ = lean_ctor_get(v_x_1364_, 0);
v_isSharedCheck_1391_ = !lean_is_exclusive(v_x_1364_);
if (v_isSharedCheck_1391_ == 0)
{
v___x_1377_ = v_x_1364_;
v_isShared_1378_ = v_isSharedCheck_1391_;
goto v_resetjp_1376_;
}
else
{
lean_inc(v_a_1375_);
lean_dec(v_x_1364_);
v___x_1377_ = lean_box(0);
v_isShared_1378_ = v_isSharedCheck_1391_;
goto v_resetjp_1376_;
}
v_resetjp_1376_:
{
uint8_t v___x_1379_; 
v___x_1379_ = lean_unbox(v_a_1375_);
if (v___x_1379_ == 0)
{
lean_object* v___x_1380_; lean_object* v___x_1382_; 
lean_dec_ref(v___f_1363_);
v___x_1380_ = lean_unsigned_to_nat(0u);
if (v_isShared_1378_ == 0)
{
lean_ctor_set(v___x_1377_, 0, v_closedWaiter_1361_);
v___x_1382_ = v___x_1377_;
goto v_reusejp_1381_;
}
else
{
lean_object* v_reuseFailAlloc_1386_; 
v_reuseFailAlloc_1386_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1386_, 0, v_closedWaiter_1361_);
v___x_1382_ = v_reuseFailAlloc_1386_;
goto v_reusejp_1381_;
}
v_reusejp_1381_:
{
lean_object* v___x_1383_; uint8_t v___x_1384_; lean_object* v___x_1385_; 
v___x_1383_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1383_, 0, v___x_1382_);
v___x_1384_ = lean_unbox(v_a_1375_);
lean_dec(v_a_1375_);
v___x_1385_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1380_, v___x_1384_, v___x_1383_, v___f_1362_);
return v___x_1385_;
}
}
else
{
lean_object* v___x_1387_; uint8_t v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; 
lean_del_object(v___x_1377_);
lean_dec(v_a_1375_);
lean_dec_ref(v___f_1362_);
lean_dec(v_closedWaiter_1361_);
v___x_1387_ = lean_unsigned_to_nat(0u);
v___x_1388_ = 0;
v___x_1389_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__4___closed__1));
v___x_1390_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1387_, v___x_1388_, v___x_1389_, v___f_1363_);
return v___x_1390_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__4___boxed(lean_object* v_closedWaiter_1392_, lean_object* v___f_1393_, lean_object* v___f_1394_, lean_object* v_x_1395_, lean_object* v___y_1396_){
_start:
{
lean_object* v_res_1397_; 
v_res_1397_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__4(v_closedWaiter_1392_, v___f_1393_, v___f_1394_, v_x_1395_);
return v_res_1397_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__2(lean_object* v_pendingProducer_1398_, lean_object* v_pendingConsumer_1399_, lean_object* v_ended_1400_, lean_object* v_knownSize_1401_, lean_object* v_pendingIncomplete_1402_, uint8_t v_closeAfterProducer_1403_, lean_object* v_closedWaiter_1404_, lean_object* v_interestWaiter_1405_, lean_object* v___y_1406_){
_start:
{
lean_object* v___x_1408_; lean_object* v___f_1409_; 
v___x_1408_ = lean_box(v_closeAfterProducer_1403_);
v___f_1409_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___boxed), 10, 7);
lean_closure_set(v___f_1409_, 0, v_pendingProducer_1398_);
lean_closure_set(v___f_1409_, 1, v_pendingConsumer_1399_);
lean_closure_set(v___f_1409_, 2, v_interestWaiter_1405_);
lean_closure_set(v___f_1409_, 3, v_ended_1400_);
lean_closure_set(v___f_1409_, 4, v_knownSize_1401_);
lean_closure_set(v___f_1409_, 5, v_pendingIncomplete_1402_);
lean_closure_set(v___f_1409_, 6, v___x_1408_);
if (!lean_is_scalar(v_closedWaiter_1404_))
{
lean_object* v_val_1416_; lean_object* v_finished_1417_; lean_object* v___f_1418_; lean_object* v___f_1419_; lean_object* v___x_1420_; uint8_t v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; 
v_val_1416_ = lean_ctor_get(v_closedWaiter_1404_, 0);
v_finished_1417_ = lean_ctor_get(v_val_1416_, 0);
lean_inc(v_finished_1417_);
lean_inc(v___y_1406_);
v___f_1418_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1418_, 0, v___f_1409_);
lean_closure_set(v___f_1418_, 1, v___y_1406_);
lean_inc_ref(v___f_1418_);
v___f_1419_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__4___boxed), 5, 3);
lean_closure_set(v___f_1419_, 0, v_closedWaiter_1404_);
lean_closure_set(v___f_1419_, 1, v___f_1418_);
lean_closure_set(v___f_1419_, 2, v___f_1418_);
v___x_1420_ = lean_unsigned_to_nat(0u);
v___x_1421_ = 0;
v___x_1422_ = lean_st_ref_get(v_finished_1417_);
lean_dec(v_finished_1417_);
v___x_1423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1423_, 0, v___x_1422_);
v___x_1424_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1424_, 0, v___x_1423_);
v___x_1425_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1420_, v___x_1421_, v___x_1424_, v___f_1419_);
return v___x_1425_;
}
else
{
lean_object* v___f_1410_; lean_object* v___x_1411_; uint8_t v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; 
lean_inc(v___y_1406_);
v___f_1410_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1410_, 0, v___f_1409_);
lean_closure_set(v___f_1410_, 1, v___y_1406_);
v___x_1411_ = lean_unsigned_to_nat(0u);
v___x_1412_ = 0;
v___x_1413_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1413_, 0, v_closedWaiter_1404_);
v___x_1414_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1414_, 0, v___x_1413_);
v___x_1415_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1411_, v___x_1412_, v___x_1414_, v___f_1410_);
return v___x_1415_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__2___boxed(lean_object* v_pendingProducer_1426_, lean_object* v_pendingConsumer_1427_, lean_object* v_ended_1428_, lean_object* v_knownSize_1429_, lean_object* v_pendingIncomplete_1430_, lean_object* v_closeAfterProducer_1431_, lean_object* v_closedWaiter_1432_, lean_object* v_interestWaiter_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_){
_start:
{
uint8_t v_closeAfterProducer_boxed_1436_; lean_object* v_res_1437_; 
v_closeAfterProducer_boxed_1436_ = lean_unbox(v_closeAfterProducer_1431_);
v_res_1437_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__2(v_pendingProducer_1426_, v_pendingConsumer_1427_, v_ended_1428_, v_knownSize_1429_, v_pendingIncomplete_1430_, v_closeAfterProducer_boxed_1436_, v_closedWaiter_1432_, v_interestWaiter_1433_, v___y_1434_);
lean_dec(v___y_1434_);
return v_res_1437_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__3(lean_object* v___f_1438_, lean_object* v___y_1439_, lean_object* v_x_1440_){
_start:
{
if (lean_ptr_tag(v_x_1440_) == 0)
{
lean_object* v_a_1442_; lean_object* v___x_1444_; uint8_t v_isShared_1445_; uint8_t v_isSharedCheck_1450_; 
lean_dec_ref(v___f_1438_);
v_a_1442_ = lean_ctor_get(v_x_1440_, 0);
v_isSharedCheck_1450_ = !lean_is_exclusive(v_x_1440_);
if (v_isSharedCheck_1450_ == 0)
{
v___x_1444_ = v_x_1440_;
v_isShared_1445_ = v_isSharedCheck_1450_;
goto v_resetjp_1443_;
}
else
{
lean_inc(v_a_1442_);
lean_dec(v_x_1440_);
v___x_1444_ = lean_box(0);
v_isShared_1445_ = v_isSharedCheck_1450_;
goto v_resetjp_1443_;
}
v_resetjp_1443_:
{
lean_object* v___x_1447_; 
if (v_isShared_1445_ == 0)
{
v___x_1447_ = v___x_1444_;
goto v_reusejp_1446_;
}
else
{
lean_object* v_reuseFailAlloc_1449_; 
v_reuseFailAlloc_1449_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1449_, 0, v_a_1442_);
v___x_1447_ = v_reuseFailAlloc_1449_;
goto v_reusejp_1446_;
}
v_reusejp_1446_:
{
lean_object* v___x_1448_; 
v___x_1448_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1448_, 0, v___x_1447_);
return v___x_1448_;
}
}
}
else
{
lean_object* v_a_1451_; lean_object* v___x_1452_; 
v_a_1451_ = lean_ctor_get(v_x_1440_, 0);
lean_inc(v_a_1451_);
lean_dec_ref_known(v_x_1440_, 1);
lean_inc(v___y_1439_);
v___x_1452_ = lean_apply_3(v___f_1438_, v_a_1451_, v___y_1439_, lean_box(0));
return v___x_1452_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__3___boxed(lean_object* v___f_1453_, lean_object* v___y_1454_, lean_object* v_x_1455_, lean_object* v___y_1456_){
_start:
{
lean_object* v_res_1457_; 
v_res_1457_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__3(v___f_1453_, v___y_1454_, v_x_1455_);
lean_dec(v___y_1454_);
return v_res_1457_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__7(lean_object* v_interestWaiter_1462_, lean_object* v___f_1463_, lean_object* v___f_1464_, lean_object* v_x_1465_){
_start:
{
if (lean_ptr_tag(v_x_1465_) == 0)
{
lean_object* v_a_1467_; lean_object* v___x_1469_; uint8_t v_isShared_1470_; uint8_t v_isSharedCheck_1475_; 
lean_dec_ref(v___f_1464_);
lean_dec_ref(v___f_1463_);
lean_dec(v_interestWaiter_1462_);
v_a_1467_ = lean_ctor_get(v_x_1465_, 0);
v_isSharedCheck_1475_ = !lean_is_exclusive(v_x_1465_);
if (v_isSharedCheck_1475_ == 0)
{
v___x_1469_ = v_x_1465_;
v_isShared_1470_ = v_isSharedCheck_1475_;
goto v_resetjp_1468_;
}
else
{
lean_inc(v_a_1467_);
lean_dec(v_x_1465_);
v___x_1469_ = lean_box(0);
v_isShared_1470_ = v_isSharedCheck_1475_;
goto v_resetjp_1468_;
}
v_resetjp_1468_:
{
lean_object* v___x_1472_; 
if (v_isShared_1470_ == 0)
{
v___x_1472_ = v___x_1469_;
goto v_reusejp_1471_;
}
else
{
lean_object* v_reuseFailAlloc_1474_; 
v_reuseFailAlloc_1474_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1474_, 0, v_a_1467_);
v___x_1472_ = v_reuseFailAlloc_1474_;
goto v_reusejp_1471_;
}
v_reusejp_1471_:
{
lean_object* v___x_1473_; 
v___x_1473_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1473_, 0, v___x_1472_);
return v___x_1473_;
}
}
}
else
{
lean_object* v_a_1476_; lean_object* v___x_1478_; uint8_t v_isShared_1479_; uint8_t v_isSharedCheck_1492_; 
v_a_1476_ = lean_ctor_get(v_x_1465_, 0);
v_isSharedCheck_1492_ = !lean_is_exclusive(v_x_1465_);
if (v_isSharedCheck_1492_ == 0)
{
v___x_1478_ = v_x_1465_;
v_isShared_1479_ = v_isSharedCheck_1492_;
goto v_resetjp_1477_;
}
else
{
lean_inc(v_a_1476_);
lean_dec(v_x_1465_);
v___x_1478_ = lean_box(0);
v_isShared_1479_ = v_isSharedCheck_1492_;
goto v_resetjp_1477_;
}
v_resetjp_1477_:
{
uint8_t v___x_1480_; 
v___x_1480_ = lean_unbox(v_a_1476_);
if (v___x_1480_ == 0)
{
lean_object* v___x_1481_; lean_object* v___x_1483_; 
lean_dec_ref(v___f_1464_);
v___x_1481_ = lean_unsigned_to_nat(0u);
if (v_isShared_1479_ == 0)
{
lean_ctor_set(v___x_1478_, 0, v_interestWaiter_1462_);
v___x_1483_ = v___x_1478_;
goto v_reusejp_1482_;
}
else
{
lean_object* v_reuseFailAlloc_1487_; 
v_reuseFailAlloc_1487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1487_, 0, v_interestWaiter_1462_);
v___x_1483_ = v_reuseFailAlloc_1487_;
goto v_reusejp_1482_;
}
v_reusejp_1482_:
{
lean_object* v___x_1484_; uint8_t v___x_1485_; lean_object* v___x_1486_; 
v___x_1484_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1484_, 0, v___x_1483_);
v___x_1485_ = lean_unbox(v_a_1476_);
lean_dec(v_a_1476_);
v___x_1486_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1481_, v___x_1485_, v___x_1484_, v___f_1463_);
return v___x_1486_;
}
}
else
{
lean_object* v___x_1488_; uint8_t v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; 
lean_del_object(v___x_1478_);
lean_dec(v_a_1476_);
lean_dec_ref(v___f_1463_);
lean_dec(v_interestWaiter_1462_);
v___x_1488_ = lean_unsigned_to_nat(0u);
v___x_1489_ = 0;
v___x_1490_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__7___closed__1));
v___x_1491_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1488_, v___x_1489_, v___x_1490_, v___f_1464_);
return v___x_1491_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__7___boxed(lean_object* v_interestWaiter_1493_, lean_object* v___f_1494_, lean_object* v___f_1495_, lean_object* v_x_1496_, lean_object* v___y_1497_){
_start:
{
lean_object* v_res_1498_; 
v_res_1498_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__7(v_interestWaiter_1493_, v___f_1494_, v___f_1495_, v_x_1496_);
return v_res_1498_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__5(lean_object* v_pendingProducer_1499_, lean_object* v_ended_1500_, lean_object* v_knownSize_1501_, lean_object* v_pendingIncomplete_1502_, uint8_t v_closeAfterProducer_1503_, lean_object* v_closedWaiter_1504_, lean_object* v_interestWaiter_1505_, lean_object* v_pendingConsumer_1506_, lean_object* v___y_1507_){
_start:
{
lean_object* v___x_1509_; lean_object* v___f_1510_; 
v___x_1509_ = lean_box(v_closeAfterProducer_1503_);
v___f_1510_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__2___boxed), 10, 7);
lean_closure_set(v___f_1510_, 0, v_pendingProducer_1499_);
lean_closure_set(v___f_1510_, 1, v_pendingConsumer_1506_);
lean_closure_set(v___f_1510_, 2, v_ended_1500_);
lean_closure_set(v___f_1510_, 3, v_knownSize_1501_);
lean_closure_set(v___f_1510_, 4, v_pendingIncomplete_1502_);
lean_closure_set(v___f_1510_, 5, v___x_1509_);
lean_closure_set(v___f_1510_, 6, v_closedWaiter_1504_);
if (!lean_is_scalar(v_interestWaiter_1505_))
{
lean_object* v_val_1517_; lean_object* v_finished_1518_; lean_object* v___f_1519_; lean_object* v___f_1520_; lean_object* v___x_1521_; uint8_t v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; 
v_val_1517_ = lean_ctor_get(v_interestWaiter_1505_, 0);
v_finished_1518_ = lean_ctor_get(v_val_1517_, 0);
lean_inc(v_finished_1518_);
lean_inc(v___y_1507_);
v___f_1519_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__3___boxed), 4, 2);
lean_closure_set(v___f_1519_, 0, v___f_1510_);
lean_closure_set(v___f_1519_, 1, v___y_1507_);
lean_inc_ref(v___f_1519_);
v___f_1520_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__7___boxed), 5, 3);
lean_closure_set(v___f_1520_, 0, v_interestWaiter_1505_);
lean_closure_set(v___f_1520_, 1, v___f_1519_);
lean_closure_set(v___f_1520_, 2, v___f_1519_);
v___x_1521_ = lean_unsigned_to_nat(0u);
v___x_1522_ = 0;
v___x_1523_ = lean_st_ref_get(v_finished_1518_);
lean_dec(v_finished_1518_);
v___x_1524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1524_, 0, v___x_1523_);
v___x_1525_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1525_, 0, v___x_1524_);
v___x_1526_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1521_, v___x_1522_, v___x_1525_, v___f_1520_);
return v___x_1526_;
}
else
{
lean_object* v___f_1511_; lean_object* v___x_1512_; uint8_t v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; 
lean_inc(v___y_1507_);
v___f_1511_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__3___boxed), 4, 2);
lean_closure_set(v___f_1511_, 0, v___f_1510_);
lean_closure_set(v___f_1511_, 1, v___y_1507_);
v___x_1512_ = lean_unsigned_to_nat(0u);
v___x_1513_ = 0;
v___x_1514_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1514_, 0, v_interestWaiter_1505_);
v___x_1515_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1515_, 0, v___x_1514_);
v___x_1516_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1512_, v___x_1513_, v___x_1515_, v___f_1511_);
return v___x_1516_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__5___boxed(lean_object* v_pendingProducer_1527_, lean_object* v_ended_1528_, lean_object* v_knownSize_1529_, lean_object* v_pendingIncomplete_1530_, lean_object* v_closeAfterProducer_1531_, lean_object* v_closedWaiter_1532_, lean_object* v_interestWaiter_1533_, lean_object* v_pendingConsumer_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_){
_start:
{
uint8_t v_closeAfterProducer_boxed_1537_; lean_object* v_res_1538_; 
v_closeAfterProducer_boxed_1537_ = lean_unbox(v_closeAfterProducer_1531_);
v_res_1538_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__5(v_pendingProducer_1527_, v_ended_1528_, v_knownSize_1529_, v_pendingIncomplete_1530_, v_closeAfterProducer_boxed_1537_, v_closedWaiter_1532_, v_interestWaiter_1533_, v_pendingConsumer_1534_, v___y_1535_);
lean_dec(v___y_1535_);
return v_res_1538_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__6(lean_object* v___f_1539_, lean_object* v___y_1540_, lean_object* v_x_1541_){
_start:
{
if (lean_ptr_tag(v_x_1541_) == 0)
{
lean_object* v_a_1543_; lean_object* v___x_1545_; uint8_t v_isShared_1546_; uint8_t v_isSharedCheck_1551_; 
lean_dec_ref(v___f_1539_);
v_a_1543_ = lean_ctor_get(v_x_1541_, 0);
v_isSharedCheck_1551_ = !lean_is_exclusive(v_x_1541_);
if (v_isSharedCheck_1551_ == 0)
{
v___x_1545_ = v_x_1541_;
v_isShared_1546_ = v_isSharedCheck_1551_;
goto v_resetjp_1544_;
}
else
{
lean_inc(v_a_1543_);
lean_dec(v_x_1541_);
v___x_1545_ = lean_box(0);
v_isShared_1546_ = v_isSharedCheck_1551_;
goto v_resetjp_1544_;
}
v_resetjp_1544_:
{
lean_object* v___x_1548_; 
if (v_isShared_1546_ == 0)
{
v___x_1548_ = v___x_1545_;
goto v_reusejp_1547_;
}
else
{
lean_object* v_reuseFailAlloc_1550_; 
v_reuseFailAlloc_1550_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1550_, 0, v_a_1543_);
v___x_1548_ = v_reuseFailAlloc_1550_;
goto v_reusejp_1547_;
}
v_reusejp_1547_:
{
lean_object* v___x_1549_; 
v___x_1549_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1549_, 0, v___x_1548_);
return v___x_1549_;
}
}
}
else
{
lean_object* v_a_1552_; lean_object* v___x_1553_; 
v_a_1552_ = lean_ctor_get(v_x_1541_, 0);
lean_inc(v_a_1552_);
lean_dec_ref_known(v_x_1541_, 1);
lean_inc(v___y_1540_);
v___x_1553_ = lean_apply_3(v___f_1539_, v_a_1552_, v___y_1540_, lean_box(0));
return v___x_1553_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__6___boxed(lean_object* v___f_1554_, lean_object* v___y_1555_, lean_object* v_x_1556_, lean_object* v___y_1557_){
_start:
{
lean_object* v_res_1558_; 
v_res_1558_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__6(v___f_1554_, v___y_1555_, v_x_1556_);
lean_dec(v___y_1555_);
return v_res_1558_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__8(lean_object* v___f_1559_, lean_object* v_a_1560_, lean_object* v_x_1561_){
_start:
{
if (lean_ptr_tag(v_x_1561_) == 0)
{
lean_object* v_a_1563_; lean_object* v___x_1565_; uint8_t v_isShared_1566_; uint8_t v_isSharedCheck_1571_; 
lean_dec_ref(v___f_1559_);
v_a_1563_ = lean_ctor_get(v_x_1561_, 0);
v_isSharedCheck_1571_ = !lean_is_exclusive(v_x_1561_);
if (v_isSharedCheck_1571_ == 0)
{
v___x_1565_ = v_x_1561_;
v_isShared_1566_ = v_isSharedCheck_1571_;
goto v_resetjp_1564_;
}
else
{
lean_inc(v_a_1563_);
lean_dec(v_x_1561_);
v___x_1565_ = lean_box(0);
v_isShared_1566_ = v_isSharedCheck_1571_;
goto v_resetjp_1564_;
}
v_resetjp_1564_:
{
lean_object* v___x_1568_; 
if (v_isShared_1566_ == 0)
{
v___x_1568_ = v___x_1565_;
goto v_reusejp_1567_;
}
else
{
lean_object* v_reuseFailAlloc_1570_; 
v_reuseFailAlloc_1570_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1570_, 0, v_a_1563_);
v___x_1568_ = v_reuseFailAlloc_1570_;
goto v_reusejp_1567_;
}
v_reusejp_1567_:
{
lean_object* v___x_1569_; 
v___x_1569_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1569_, 0, v___x_1568_);
return v___x_1569_;
}
}
}
else
{
lean_object* v_a_1572_; lean_object* v___x_1573_; 
v_a_1572_ = lean_ctor_get(v_x_1561_, 0);
lean_inc(v_a_1572_);
lean_dec_ref_known(v_x_1561_, 1);
lean_inc(v_a_1560_);
v___x_1573_ = lean_apply_3(v___f_1559_, v_a_1572_, v_a_1560_, lean_box(0));
return v___x_1573_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__8___boxed(lean_object* v___f_1574_, lean_object* v_a_1575_, lean_object* v_x_1576_, lean_object* v___y_1577_){
_start:
{
lean_object* v_res_1578_; 
v_res_1578_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__8(v___f_1574_, v_a_1575_, v_x_1576_);
lean_dec(v_a_1575_);
return v_res_1578_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__10(lean_object* v_pendingConsumer_1583_, lean_object* v___f_1584_, lean_object* v___f_1585_, lean_object* v_x_1586_){
_start:
{
if (lean_ptr_tag(v_x_1586_) == 0)
{
lean_object* v_a_1588_; lean_object* v___x_1590_; uint8_t v_isShared_1591_; uint8_t v_isSharedCheck_1596_; 
lean_dec_ref(v___f_1585_);
lean_dec_ref(v___f_1584_);
lean_dec(v_pendingConsumer_1583_);
v_a_1588_ = lean_ctor_get(v_x_1586_, 0);
v_isSharedCheck_1596_ = !lean_is_exclusive(v_x_1586_);
if (v_isSharedCheck_1596_ == 0)
{
v___x_1590_ = v_x_1586_;
v_isShared_1591_ = v_isSharedCheck_1596_;
goto v_resetjp_1589_;
}
else
{
lean_inc(v_a_1588_);
lean_dec(v_x_1586_);
v___x_1590_ = lean_box(0);
v_isShared_1591_ = v_isSharedCheck_1596_;
goto v_resetjp_1589_;
}
v_resetjp_1589_:
{
lean_object* v___x_1593_; 
if (v_isShared_1591_ == 0)
{
v___x_1593_ = v___x_1590_;
goto v_reusejp_1592_;
}
else
{
lean_object* v_reuseFailAlloc_1595_; 
v_reuseFailAlloc_1595_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1595_, 0, v_a_1588_);
v___x_1593_ = v_reuseFailAlloc_1595_;
goto v_reusejp_1592_;
}
v_reusejp_1592_:
{
lean_object* v___x_1594_; 
v___x_1594_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1594_, 0, v___x_1593_);
return v___x_1594_;
}
}
}
else
{
lean_object* v_a_1597_; lean_object* v___x_1599_; uint8_t v_isShared_1600_; uint8_t v_isSharedCheck_1613_; 
v_a_1597_ = lean_ctor_get(v_x_1586_, 0);
v_isSharedCheck_1613_ = !lean_is_exclusive(v_x_1586_);
if (v_isSharedCheck_1613_ == 0)
{
v___x_1599_ = v_x_1586_;
v_isShared_1600_ = v_isSharedCheck_1613_;
goto v_resetjp_1598_;
}
else
{
lean_inc(v_a_1597_);
lean_dec(v_x_1586_);
v___x_1599_ = lean_box(0);
v_isShared_1600_ = v_isSharedCheck_1613_;
goto v_resetjp_1598_;
}
v_resetjp_1598_:
{
uint8_t v___x_1601_; 
v___x_1601_ = lean_unbox(v_a_1597_);
if (v___x_1601_ == 0)
{
lean_object* v___x_1602_; lean_object* v___x_1604_; 
lean_dec_ref(v___f_1585_);
v___x_1602_ = lean_unsigned_to_nat(0u);
if (v_isShared_1600_ == 0)
{
lean_ctor_set(v___x_1599_, 0, v_pendingConsumer_1583_);
v___x_1604_ = v___x_1599_;
goto v_reusejp_1603_;
}
else
{
lean_object* v_reuseFailAlloc_1608_; 
v_reuseFailAlloc_1608_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1608_, 0, v_pendingConsumer_1583_);
v___x_1604_ = v_reuseFailAlloc_1608_;
goto v_reusejp_1603_;
}
v_reusejp_1603_:
{
lean_object* v___x_1605_; uint8_t v___x_1606_; lean_object* v___x_1607_; 
v___x_1605_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1605_, 0, v___x_1604_);
v___x_1606_ = lean_unbox(v_a_1597_);
lean_dec(v_a_1597_);
v___x_1607_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1602_, v___x_1606_, v___x_1605_, v___f_1584_);
return v___x_1607_;
}
}
else
{
lean_object* v___x_1609_; uint8_t v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; 
lean_del_object(v___x_1599_);
lean_dec(v_a_1597_);
lean_dec_ref(v___f_1584_);
lean_dec(v_pendingConsumer_1583_);
v___x_1609_ = lean_unsigned_to_nat(0u);
v___x_1610_ = 0;
v___x_1611_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__10___closed__1));
v___x_1612_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1609_, v___x_1610_, v___x_1611_, v___f_1585_);
return v___x_1612_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__10___boxed(lean_object* v_pendingConsumer_1614_, lean_object* v___f_1615_, lean_object* v___f_1616_, lean_object* v_x_1617_, lean_object* v___y_1618_){
_start:
{
lean_object* v_res_1619_; 
v_res_1619_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__10(v_pendingConsumer_1614_, v___f_1615_, v___f_1616_, v_x_1617_);
return v_res_1619_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__9(lean_object* v_a_1620_, lean_object* v_x_1621_){
_start:
{
if (lean_ptr_tag(v_x_1621_) == 0)
{
lean_object* v_a_1623_; lean_object* v___x_1625_; uint8_t v_isShared_1626_; uint8_t v_isSharedCheck_1631_; 
v_a_1623_ = lean_ctor_get(v_x_1621_, 0);
v_isSharedCheck_1631_ = !lean_is_exclusive(v_x_1621_);
if (v_isSharedCheck_1631_ == 0)
{
v___x_1625_ = v_x_1621_;
v_isShared_1626_ = v_isSharedCheck_1631_;
goto v_resetjp_1624_;
}
else
{
lean_inc(v_a_1623_);
lean_dec(v_x_1621_);
v___x_1625_ = lean_box(0);
v_isShared_1626_ = v_isSharedCheck_1631_;
goto v_resetjp_1624_;
}
v_resetjp_1624_:
{
lean_object* v___x_1628_; 
if (v_isShared_1626_ == 0)
{
v___x_1628_ = v___x_1625_;
goto v_reusejp_1627_;
}
else
{
lean_object* v_reuseFailAlloc_1630_; 
v_reuseFailAlloc_1630_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1630_, 0, v_a_1623_);
v___x_1628_ = v_reuseFailAlloc_1630_;
goto v_reusejp_1627_;
}
v_reusejp_1627_:
{
lean_object* v___x_1629_; 
v___x_1629_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1629_, 0, v___x_1628_);
return v___x_1629_;
}
}
}
else
{
lean_object* v_a_1632_; lean_object* v___x_1634_; uint8_t v_isShared_1635_; uint8_t v_isSharedCheck_1673_; 
v_a_1632_ = lean_ctor_get(v_x_1621_, 0);
v_isSharedCheck_1673_ = !lean_is_exclusive(v_x_1621_);
if (v_isSharedCheck_1673_ == 0)
{
v___x_1634_ = v_x_1621_;
v_isShared_1635_ = v_isSharedCheck_1673_;
goto v_resetjp_1633_;
}
else
{
lean_inc(v_a_1632_);
lean_dec(v_x_1621_);
v___x_1634_ = lean_box(0);
v_isShared_1635_ = v_isSharedCheck_1673_;
goto v_resetjp_1633_;
}
v_resetjp_1633_:
{
lean_object* v_pendingProducer_1636_; lean_object* v_pendingConsumer_1637_; lean_object* v_interestWaiter_1638_; lean_object* v_closedWaiter_1639_; lean_object* v_ended_1640_; lean_object* v_knownSize_1641_; lean_object* v_pendingIncomplete_1642_; uint8_t v_closeAfterProducer_1643_; lean_object* v___x_1644_; lean_object* v___f_1645_; lean_object* v___y_1647_; 
v_pendingProducer_1636_ = lean_ctor_get(v_a_1632_, 0);
lean_inc(v_pendingProducer_1636_);
v_pendingConsumer_1637_ = lean_ctor_get(v_a_1632_, 1);
lean_inc(v_pendingConsumer_1637_);
v_interestWaiter_1638_ = lean_ctor_get(v_a_1632_, 2);
lean_inc(v_interestWaiter_1638_);
v_closedWaiter_1639_ = lean_ctor_get(v_a_1632_, 3);
lean_inc(v_closedWaiter_1639_);
v_ended_1640_ = lean_ctor_get(v_a_1632_, 4);
lean_inc(v_ended_1640_);
v_knownSize_1641_ = lean_ctor_get(v_a_1632_, 5);
lean_inc(v_knownSize_1641_);
v_pendingIncomplete_1642_ = lean_ctor_get(v_a_1632_, 6);
lean_inc(v_pendingIncomplete_1642_);
v_closeAfterProducer_1643_ = lean_ctor_get_uint8(v_a_1632_, sizeof(void*)*7);
lean_dec(v_a_1632_);
v___x_1644_ = lean_box(v_closeAfterProducer_1643_);
v___f_1645_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__5___boxed), 10, 7);
lean_closure_set(v___f_1645_, 0, v_pendingProducer_1636_);
lean_closure_set(v___f_1645_, 1, v_ended_1640_);
lean_closure_set(v___f_1645_, 2, v_knownSize_1641_);
lean_closure_set(v___f_1645_, 3, v_pendingIncomplete_1642_);
lean_closure_set(v___f_1645_, 4, v___x_1644_);
lean_closure_set(v___f_1645_, 5, v_closedWaiter_1639_);
lean_closure_set(v___f_1645_, 6, v_interestWaiter_1638_);
if (lean_obj_tag(v_pendingConsumer_1637_) == 1)
{
lean_object* v_val_1656_; 
v_val_1656_ = lean_ctor_get(v_pendingConsumer_1637_, 0);
lean_inc(v_val_1656_);
if (lean_obj_tag(v_val_1656_) == 1)
{
lean_object* v_finished_1657_; lean_object* v___x_1659_; uint8_t v_isShared_1660_; uint8_t v_isSharedCheck_1672_; 
lean_del_object(v___x_1634_);
v_finished_1657_ = lean_ctor_get(v_val_1656_, 0);
v_isSharedCheck_1672_ = !lean_is_exclusive(v_val_1656_);
if (v_isSharedCheck_1672_ == 0)
{
v___x_1659_ = v_val_1656_;
v_isShared_1660_ = v_isSharedCheck_1672_;
goto v_resetjp_1658_;
}
else
{
lean_inc(v_finished_1657_);
lean_dec(v_val_1656_);
v___x_1659_ = lean_box(0);
v_isShared_1660_ = v_isSharedCheck_1672_;
goto v_resetjp_1658_;
}
v_resetjp_1658_:
{
lean_object* v_finished_1661_; lean_object* v___f_1662_; lean_object* v___f_1663_; lean_object* v___x_1664_; uint8_t v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1668_; 
v_finished_1661_ = lean_ctor_get(v_finished_1657_, 0);
lean_inc(v_finished_1661_);
lean_dec_ref(v_finished_1657_);
lean_inc(v_a_1620_);
v___f_1662_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__8___boxed), 4, 2);
lean_closure_set(v___f_1662_, 0, v___f_1645_);
lean_closure_set(v___f_1662_, 1, v_a_1620_);
lean_inc_ref(v___f_1662_);
v___f_1663_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__10___boxed), 5, 3);
lean_closure_set(v___f_1663_, 0, v_pendingConsumer_1637_);
lean_closure_set(v___f_1663_, 1, v___f_1662_);
lean_closure_set(v___f_1663_, 2, v___f_1662_);
v___x_1664_ = lean_unsigned_to_nat(0u);
v___x_1665_ = 0;
v___x_1666_ = lean_st_ref_get(v_finished_1661_);
lean_dec(v_finished_1661_);
if (v_isShared_1660_ == 0)
{
lean_ctor_set(v___x_1659_, 0, v___x_1666_);
v___x_1668_ = v___x_1659_;
goto v_reusejp_1667_;
}
else
{
lean_object* v_reuseFailAlloc_1671_; 
v_reuseFailAlloc_1671_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1671_, 0, v___x_1666_);
v___x_1668_ = v_reuseFailAlloc_1671_;
goto v_reusejp_1667_;
}
v_reusejp_1667_:
{
lean_object* v___x_1669_; lean_object* v___x_1670_; 
v___x_1669_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1669_, 0, v___x_1668_);
v___x_1670_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1664_, v___x_1665_, v___x_1669_, v___f_1663_);
return v___x_1670_;
}
}
}
else
{
lean_dec(v_val_1656_);
v___y_1647_ = v_a_1620_;
goto v___jp_1646_;
}
}
else
{
v___y_1647_ = v_a_1620_;
goto v___jp_1646_;
}
v___jp_1646_:
{
lean_object* v___f_1648_; lean_object* v___x_1649_; uint8_t v___x_1650_; lean_object* v___x_1652_; 
lean_inc(v___y_1647_);
v___f_1648_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__6___boxed), 4, 2);
lean_closure_set(v___f_1648_, 0, v___f_1645_);
lean_closure_set(v___f_1648_, 1, v___y_1647_);
v___x_1649_ = lean_unsigned_to_nat(0u);
v___x_1650_ = 0;
if (v_isShared_1635_ == 0)
{
lean_ctor_set(v___x_1634_, 0, v_pendingConsumer_1637_);
v___x_1652_ = v___x_1634_;
goto v_reusejp_1651_;
}
else
{
lean_object* v_reuseFailAlloc_1655_; 
v_reuseFailAlloc_1655_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1655_, 0, v_pendingConsumer_1637_);
v___x_1652_ = v_reuseFailAlloc_1655_;
goto v_reusejp_1651_;
}
v_reusejp_1651_:
{
lean_object* v___x_1653_; lean_object* v___x_1654_; 
v___x_1653_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1653_, 0, v___x_1652_);
v___x_1654_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1649_, v___x_1650_, v___x_1653_, v___f_1648_);
return v___x_1654_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__9___boxed(lean_object* v_a_1674_, lean_object* v_x_1675_, lean_object* v___y_1676_){
_start:
{
lean_object* v_res_1677_; 
v_res_1677_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__9(v_a_1674_, v_x_1675_);
lean_dec(v_a_1674_);
return v_res_1677_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(lean_object* v_a_1678_){
_start:
{
lean_object* v___f_1680_; lean_object* v___x_1681_; uint8_t v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; 
lean_inc(v_a_1678_);
v___f_1680_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__9___boxed), 3, 1);
lean_closure_set(v___f_1680_, 0, v_a_1678_);
v___x_1681_ = lean_unsigned_to_nat(0u);
v___x_1682_ = 0;
v___x_1683_ = lean_st_ref_get(v_a_1678_);
v___x_1684_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1684_, 0, v___x_1683_);
v___x_1685_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1685_, 0, v___x_1684_);
v___x_1686_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1681_, v___x_1682_, v___x_1685_, v___f_1680_);
return v___x_1686_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___boxed(lean_object* v_a_1687_, lean_object* v___y_1688_){
_start:
{
lean_object* v_res_1689_; 
v_res_1689_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v_a_1687_);
lean_dec(v_a_1687_);
return v_res_1689_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__0(lean_object* v___y_1690_){
_start:
{
if (lean_ptr_tag(v___y_1690_) == 0)
{
lean_object* v_a_1691_; uint8_t v_tag_1692_; 
v_a_1691_ = lean_ctor_get(v___y_1690_, 0);
v_tag_1692_ = 0;
lean_inc(v_a_1691_);
struct lean_results_1 _res = {v_a_1691_, v_tag_1692_};
return _res;
}
else
{
lean_object* v_a_1693_; lean_object* v_fst_1694_; uint8_t v_tag_1695_; 
v_a_1693_ = lean_ctor_get(v___y_1690_, 0);
v_fst_1694_ = lean_ctor_get(v_a_1693_, 0);
v_tag_1695_ = 1;
lean_inc(v_fst_1694_);
struct lean_results_1 _res = {v_fst_1694_, v_tag_1695_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__0___boxed(lean_object* v___y_1696_){
_start:
{
lean_object* v_res_1697_; 
{
struct lean_results_1 _res = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__0(v___y_1696_);
v_res_1697_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1697_, 0, _res.v0);
}
lean_dec_ref(v___y_1696_);
return v_res_1697_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__1(lean_object* v_mutex_1698_, lean_object* v_x_1699_){
_start:
{
lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; 
v___x_1701_ = lean_io_basemutex_unlock(v_mutex_1698_);
v___x_1702_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1702_, 0, v___x_1701_);
v___x_1703_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1703_, 0, v___x_1702_);
return v___x_1703_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__1___boxed(lean_object* v_mutex_1704_, lean_object* v_x_1705_, lean_object* v___y_1706_){
_start:
{
lean_object* v_res_1707_; 
v_res_1707_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__1(v_mutex_1704_, v_x_1705_);
lean_dec(v_x_1705_);
lean_dec(v_mutex_1704_);
return v_res_1707_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__2(lean_object* v_k_1708_, lean_object* v_ref_1709_, lean_object* v_x_1710_){
_start:
{
if (lean_ptr_tag(v_x_1710_) == 0)
{
lean_object* v_a_1712_; lean_object* v___x_1714_; uint8_t v_isShared_1715_; uint8_t v_isSharedCheck_1720_; 
lean_dec(v_ref_1709_);
lean_dec_ref(v_k_1708_);
v_a_1712_ = lean_ctor_get(v_x_1710_, 0);
v_isSharedCheck_1720_ = !lean_is_exclusive(v_x_1710_);
if (v_isSharedCheck_1720_ == 0)
{
v___x_1714_ = v_x_1710_;
v_isShared_1715_ = v_isSharedCheck_1720_;
goto v_resetjp_1713_;
}
else
{
lean_inc(v_a_1712_);
lean_dec(v_x_1710_);
v___x_1714_ = lean_box(0);
v_isShared_1715_ = v_isSharedCheck_1720_;
goto v_resetjp_1713_;
}
v_resetjp_1713_:
{
lean_object* v___x_1717_; 
if (v_isShared_1715_ == 0)
{
v___x_1717_ = v___x_1714_;
goto v_reusejp_1716_;
}
else
{
lean_object* v_reuseFailAlloc_1719_; 
v_reuseFailAlloc_1719_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1719_, 0, v_a_1712_);
v___x_1717_ = v_reuseFailAlloc_1719_;
goto v_reusejp_1716_;
}
v_reusejp_1716_:
{
lean_object* v___x_1718_; 
v___x_1718_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1718_, 0, v___x_1717_);
return v___x_1718_;
}
}
}
else
{
lean_object* v___x_1721_; 
lean_dec_ref_known(v_x_1710_, 1);
v___x_1721_ = lean_apply_2(v_k_1708_, v_ref_1709_, lean_box(0));
return v___x_1721_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__2___boxed(lean_object* v_k_1722_, lean_object* v_ref_1723_, lean_object* v_x_1724_, lean_object* v___y_1725_){
_start:
{
lean_object* v_res_1726_; 
v_res_1726_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__2(v_k_1722_, v_ref_1723_, v_x_1724_);
return v_res_1726_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__3(lean_object* v_mutex_1727_, lean_object* v___f_1728_){
_start:
{
lean_object* v___x_1730_; uint8_t v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; 
v___x_1730_ = lean_unsigned_to_nat(0u);
v___x_1731_ = 0;
v___x_1732_ = lean_io_basemutex_lock(v_mutex_1727_);
v___x_1733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1733_, 0, v___x_1732_);
v___x_1734_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1734_, 0, v___x_1733_);
v___x_1735_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1730_, v___x_1731_, v___x_1734_, v___f_1728_);
return v___x_1735_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__3___boxed(lean_object* v_mutex_1736_, lean_object* v___f_1737_, lean_object* v___y_1738_){
_start:
{
lean_object* v_res_1739_; 
v_res_1739_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__3(v_mutex_1736_, v___f_1737_);
lean_dec(v_mutex_1736_);
return v_res_1739_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(lean_object* v_mutex_1741_, lean_object* v_k_1742_){
_start:
{
lean_object* v_ref_1744_; lean_object* v_mutex_1745_; lean_object* v___f_1746_; lean_object* v___f_1747_; lean_object* v___f_1748_; lean_object* v___f_1749_; lean_object* v___x_1750_; uint8_t v___x_1751_; lean_object* v___x_1752_; lean_object* v___y_1754_; 
v_ref_1744_ = lean_ctor_get(v_mutex_1741_, 0);
lean_inc(v_ref_1744_);
v_mutex_1745_ = lean_ctor_get(v_mutex_1741_, 1);
lean_inc_n(v_mutex_1745_, 2);
lean_dec_ref(v_mutex_1741_);
v___f_1746_ = ((lean_object*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___closed__0));
v___f_1747_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_1747_, 0, v_mutex_1745_);
v___f_1748_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_1748_, 0, v_k_1742_);
lean_closure_set(v___f_1748_, 1, v_ref_1744_);
v___f_1749_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__3___boxed), 3, 2);
lean_closure_set(v___f_1749_, 0, v_mutex_1745_);
lean_closure_set(v___f_1749_, 1, v___f_1748_);
v___x_1750_ = lean_unsigned_to_nat(0u);
v___x_1751_ = 0;
v___x_1752_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___f_1749_, v___f_1747_, v___x_1750_, v___x_1751_);
if (lean_ptr_tag(v___x_1752_) == 0)
{
lean_object* v_a_1756_; 
v_a_1756_ = lean_ctor_get(v___x_1752_, 0);
lean_inc(v_a_1756_);
lean_dec_ref_known(v___x_1752_, 1);
if (lean_obj_tag(v_a_1756_) == 0)
{
lean_object* v_a_1757_; lean_object* v___x_1759_; uint8_t v_isShared_1760_; uint8_t v_isSharedCheck_1764_; 
v_a_1757_ = lean_ctor_get(v_a_1756_, 0);
v_isSharedCheck_1764_ = !lean_is_exclusive(v_a_1756_);
if (v_isSharedCheck_1764_ == 0)
{
v___x_1759_ = v_a_1756_;
v_isShared_1760_ = v_isSharedCheck_1764_;
goto v_resetjp_1758_;
}
else
{
lean_inc(v_a_1757_);
lean_dec(v_a_1756_);
v___x_1759_ = lean_box(0);
v_isShared_1760_ = v_isSharedCheck_1764_;
goto v_resetjp_1758_;
}
v_resetjp_1758_:
{
lean_object* v___x_1762_; 
if (v_isShared_1760_ == 0)
{
v___x_1762_ = v___x_1759_;
goto v_reusejp_1761_;
}
else
{
lean_object* v_reuseFailAlloc_1763_; 
v_reuseFailAlloc_1763_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1763_, 0, v_a_1757_);
v___x_1762_ = v_reuseFailAlloc_1763_;
goto v_reusejp_1761_;
}
v_reusejp_1761_:
{
v___y_1754_ = v___x_1762_;
goto v___jp_1753_;
}
}
}
else
{
lean_object* v_a_1765_; lean_object* v___x_1767_; uint8_t v_isShared_1768_; uint8_t v_isSharedCheck_1773_; 
v_a_1765_ = lean_ctor_get(v_a_1756_, 0);
v_isSharedCheck_1773_ = !lean_is_exclusive(v_a_1756_);
if (v_isSharedCheck_1773_ == 0)
{
v___x_1767_ = v_a_1756_;
v_isShared_1768_ = v_isSharedCheck_1773_;
goto v_resetjp_1766_;
}
else
{
lean_inc(v_a_1765_);
lean_dec(v_a_1756_);
v___x_1767_ = lean_box(0);
v_isShared_1768_ = v_isSharedCheck_1773_;
goto v_resetjp_1766_;
}
v_resetjp_1766_:
{
lean_object* v_fst_1769_; lean_object* v___x_1771_; 
v_fst_1769_ = lean_ctor_get(v_a_1765_, 0);
lean_inc(v_fst_1769_);
lean_dec(v_a_1765_);
if (v_isShared_1768_ == 0)
{
lean_ctor_set(v___x_1767_, 0, v_fst_1769_);
v___x_1771_ = v___x_1767_;
goto v_reusejp_1770_;
}
else
{
lean_object* v_reuseFailAlloc_1772_; 
v_reuseFailAlloc_1772_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1772_, 0, v_fst_1769_);
v___x_1771_ = v_reuseFailAlloc_1772_;
goto v_reusejp_1770_;
}
v_reusejp_1770_:
{
v___y_1754_ = v___x_1771_;
goto v___jp_1753_;
}
}
}
}
else
{
lean_object* v_a_1774_; lean_object* v___x_1776_; uint8_t v_isShared_1777_; uint8_t v_isSharedCheck_1782_; 
v_a_1774_ = lean_ctor_get(v___x_1752_, 0);
v_isSharedCheck_1782_ = !lean_is_exclusive(v___x_1752_);
if (v_isSharedCheck_1782_ == 0)
{
v___x_1776_ = v___x_1752_;
v_isShared_1777_ = v_isSharedCheck_1782_;
goto v_resetjp_1775_;
}
else
{
lean_inc(v_a_1774_);
lean_dec(v___x_1752_);
v___x_1776_ = lean_box(0);
v_isShared_1777_ = v_isSharedCheck_1782_;
goto v_resetjp_1775_;
}
v_resetjp_1775_:
{
lean_object* v___x_1778_; lean_object* v___x_1780_; 
v___x_1778_ = lean_task_map(v___f_1746_, v_a_1774_, v___x_1750_, v___x_1751_);
if (v_isShared_1777_ == 0)
{
lean_ctor_set(v___x_1776_, 0, v___x_1778_);
v___x_1780_ = v___x_1776_;
goto v_reusejp_1779_;
}
else
{
lean_object* v_reuseFailAlloc_1781_; 
v_reuseFailAlloc_1781_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1781_, 0, v___x_1778_);
v___x_1780_ = v_reuseFailAlloc_1781_;
goto v_reusejp_1779_;
}
v_reusejp_1779_:
{
return v___x_1780_;
}
}
}
v___jp_1753_:
{
lean_object* v___x_1755_; 
v___x_1755_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1755_, 0, v___y_1754_);
return v___x_1755_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___boxed(lean_object* v_mutex_1783_, lean_object* v_k_1784_, lean_object* v___y_1785_){
_start:
{
lean_object* v_res_1786_; 
v_res_1786_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_mutex_1783_, v_k_1784_);
return v_res_1786_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2(lean_object* v_00_u03b1_1787_, lean_object* v_00_u03b2_1788_, lean_object* v_mutex_1789_, lean_object* v_k_1790_){
_start:
{
lean_object* v___x_1792_; 
v___x_1792_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_mutex_1789_, v_k_1790_);
return v___x_1792_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___boxed(lean_object* v_00_u03b1_1793_, lean_object* v_00_u03b2_1794_, lean_object* v_mutex_1795_, lean_object* v_k_1796_, lean_object* v___y_1797_){
_start:
{
lean_object* v_res_1798_; 
v_res_1798_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2(v_00_u03b1_1793_, v_00_u03b2_1794_, v_mutex_1795_, v_k_1796_);
return v_res_1798_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___lam__0(lean_object* v_x_1799_){
_start:
{
if (lean_ptr_tag(v_x_1799_) == 0)
{
lean_object* v_a_1801_; lean_object* v___x_1803_; uint8_t v_isShared_1804_; uint8_t v_isSharedCheck_1809_; 
v_a_1801_ = lean_ctor_get(v_x_1799_, 0);
v_isSharedCheck_1809_ = !lean_is_exclusive(v_x_1799_);
if (v_isSharedCheck_1809_ == 0)
{
v___x_1803_ = v_x_1799_;
v_isShared_1804_ = v_isSharedCheck_1809_;
goto v_resetjp_1802_;
}
else
{
lean_inc(v_a_1801_);
lean_dec(v_x_1799_);
v___x_1803_ = lean_box(0);
v_isShared_1804_ = v_isSharedCheck_1809_;
goto v_resetjp_1802_;
}
v_resetjp_1802_:
{
lean_object* v___x_1806_; 
if (v_isShared_1804_ == 0)
{
v___x_1806_ = v___x_1803_;
goto v_reusejp_1805_;
}
else
{
lean_object* v_reuseFailAlloc_1808_; 
v_reuseFailAlloc_1808_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1808_, 0, v_a_1801_);
v___x_1806_ = v_reuseFailAlloc_1808_;
goto v_reusejp_1805_;
}
v_reusejp_1805_:
{
lean_object* v___x_1807_; 
v___x_1807_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1807_, 0, v___x_1806_);
return v___x_1807_;
}
}
}
else
{
lean_object* v_a_1810_; lean_object* v___x_1811_; 
v_a_1810_ = lean_ctor_get(v_x_1799_, 0);
lean_inc(v_a_1810_);
lean_dec_ref_known(v_x_1799_, 1);
v___x_1811_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1811_, 0, v_a_1810_);
return v___x_1811_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___lam__0___boxed(lean_object* v_x_1812_, lean_object* v___y_1813_){
_start:
{
lean_object* v_res_1814_; 
v_res_1814_ = l_Std_Http_Body_Stream_tryRecv___lam__0(v_x_1812_);
return v_res_1814_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__1(lean_object* v_a_1815_, lean_object* v___f_1816_, lean_object* v_x_1817_){
_start:
{
if (lean_ptr_tag(v_x_1817_) == 0)
{
lean_object* v_a_1819_; lean_object* v___x_1821_; uint8_t v_isShared_1822_; uint8_t v_isSharedCheck_1827_; 
lean_dec_ref(v___f_1816_);
v_a_1819_ = lean_ctor_get(v_x_1817_, 0);
v_isSharedCheck_1827_ = !lean_is_exclusive(v_x_1817_);
if (v_isSharedCheck_1827_ == 0)
{
v___x_1821_ = v_x_1817_;
v_isShared_1822_ = v_isSharedCheck_1827_;
goto v_resetjp_1820_;
}
else
{
lean_inc(v_a_1819_);
lean_dec(v_x_1817_);
v___x_1821_ = lean_box(0);
v_isShared_1822_ = v_isSharedCheck_1827_;
goto v_resetjp_1820_;
}
v_resetjp_1820_:
{
lean_object* v___x_1824_; 
if (v_isShared_1822_ == 0)
{
v___x_1824_ = v___x_1821_;
goto v_reusejp_1823_;
}
else
{
lean_object* v_reuseFailAlloc_1826_; 
v_reuseFailAlloc_1826_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1826_, 0, v_a_1819_);
v___x_1824_ = v_reuseFailAlloc_1826_;
goto v_reusejp_1823_;
}
v_reusejp_1823_:
{
lean_object* v___x_1825_; 
v___x_1825_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1825_, 0, v___x_1824_);
return v___x_1825_;
}
}
}
else
{
lean_object* v_a_1828_; 
v_a_1828_ = lean_ctor_get(v_x_1817_, 0);
lean_inc(v_a_1828_);
if (lean_obj_tag(v_a_1828_) == 1)
{
lean_object* v___x_1830_; uint8_t v_isShared_1831_; uint8_t v_isSharedCheck_1836_; 
lean_dec_ref(v___f_1816_);
v_isSharedCheck_1836_ = !lean_is_exclusive(v_a_1828_);
if (v_isSharedCheck_1836_ == 0)
{
lean_object* v_unused_1837_; 
v_unused_1837_ = lean_ctor_get(v_a_1828_, 0);
lean_dec(v_unused_1837_);
v___x_1830_ = v_a_1828_;
v_isShared_1831_ = v_isSharedCheck_1836_;
goto v_resetjp_1829_;
}
else
{
lean_dec(v_a_1828_);
v___x_1830_ = lean_box(0);
v_isShared_1831_ = v_isSharedCheck_1836_;
goto v_resetjp_1829_;
}
v_resetjp_1829_:
{
lean_object* v___x_1833_; 
if (v_isShared_1831_ == 0)
{
lean_ctor_set(v___x_1830_, 0, v_x_1817_);
v___x_1833_ = v___x_1830_;
goto v_reusejp_1832_;
}
else
{
lean_object* v_reuseFailAlloc_1835_; 
v_reuseFailAlloc_1835_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1835_, 0, v_x_1817_);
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
lean_object* v___x_1839_; uint8_t v_isShared_1840_; uint8_t v_isSharedCheck_1849_; 
lean_dec(v_a_1828_);
v_isSharedCheck_1849_ = !lean_is_exclusive(v_x_1817_);
if (v_isSharedCheck_1849_ == 0)
{
lean_object* v_unused_1850_; 
v_unused_1850_ = lean_ctor_get(v_x_1817_, 0);
lean_dec(v_unused_1850_);
v___x_1839_ = v_x_1817_;
v_isShared_1840_ = v_isSharedCheck_1849_;
goto v_resetjp_1838_;
}
else
{
lean_dec(v_x_1817_);
v___x_1839_ = lean_box(0);
v_isShared_1840_ = v_isSharedCheck_1849_;
goto v_resetjp_1838_;
}
v_resetjp_1838_:
{
lean_object* v___x_1841_; uint8_t v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1845_; 
v___x_1841_ = lean_unsigned_to_nat(0u);
v___x_1842_ = 0;
v___x_1843_ = lean_st_ref_get(v_a_1815_);
if (v_isShared_1840_ == 0)
{
lean_ctor_set(v___x_1839_, 0, v___x_1843_);
v___x_1845_ = v___x_1839_;
goto v_reusejp_1844_;
}
else
{
lean_object* v_reuseFailAlloc_1848_; 
v_reuseFailAlloc_1848_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1848_, 0, v___x_1843_);
v___x_1845_ = v_reuseFailAlloc_1848_;
goto v_reusejp_1844_;
}
v_reusejp_1844_:
{
lean_object* v___x_1846_; lean_object* v___x_1847_; 
v___x_1846_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1846_, 0, v___x_1845_);
v___x_1847_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1841_, v___x_1842_, v___x_1846_, v___f_1816_);
return v___x_1847_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__1___boxed(lean_object* v_a_1851_, lean_object* v___f_1852_, lean_object* v_x_1853_, lean_object* v___y_1854_){
_start:
{
lean_object* v_res_1855_; 
v_res_1855_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__1(v_a_1851_, v___f_1852_, v_x_1853_);
lean_dec(v_a_1851_);
return v_res_1855_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__0(lean_object* v_x_1860_){
_start:
{
if (lean_ptr_tag(v_x_1860_) == 0)
{
lean_object* v_a_1864_; lean_object* v___x_1866_; uint8_t v_isShared_1867_; uint8_t v_isSharedCheck_1872_; 
v_a_1864_ = lean_ctor_get(v_x_1860_, 0);
v_isSharedCheck_1872_ = !lean_is_exclusive(v_x_1860_);
if (v_isSharedCheck_1872_ == 0)
{
v___x_1866_ = v_x_1860_;
v_isShared_1867_ = v_isSharedCheck_1872_;
goto v_resetjp_1865_;
}
else
{
lean_inc(v_a_1864_);
lean_dec(v_x_1860_);
v___x_1866_ = lean_box(0);
v_isShared_1867_ = v_isSharedCheck_1872_;
goto v_resetjp_1865_;
}
v_resetjp_1865_:
{
lean_object* v___x_1869_; 
if (v_isShared_1867_ == 0)
{
v___x_1869_ = v___x_1866_;
goto v_reusejp_1868_;
}
else
{
lean_object* v_reuseFailAlloc_1871_; 
v_reuseFailAlloc_1871_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1871_, 0, v_a_1864_);
v___x_1869_ = v_reuseFailAlloc_1871_;
goto v_reusejp_1868_;
}
v_reusejp_1868_:
{
lean_object* v___x_1870_; 
v___x_1870_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1870_, 0, v___x_1869_);
return v___x_1870_;
}
}
}
else
{
lean_object* v_a_1873_; lean_object* v___x_1875_; uint8_t v_isShared_1876_; uint8_t v_isSharedCheck_1897_; 
v_a_1873_ = lean_ctor_get(v_x_1860_, 0);
v_isSharedCheck_1897_ = !lean_is_exclusive(v_x_1860_);
if (v_isSharedCheck_1897_ == 0)
{
v___x_1875_ = v_x_1860_;
v_isShared_1876_ = v_isSharedCheck_1897_;
goto v_resetjp_1874_;
}
else
{
lean_inc(v_a_1873_);
lean_dec(v_x_1860_);
v___x_1875_ = lean_box(0);
v_isShared_1876_ = v_isSharedCheck_1897_;
goto v_resetjp_1874_;
}
v_resetjp_1874_:
{
lean_object* v_ended_1877_; 
v_ended_1877_ = lean_ctor_get(v_a_1873_, 4);
lean_inc(v_ended_1877_);
lean_dec(v_a_1873_);
if (lean_obj_tag(v_ended_1877_) == 1)
{
lean_object* v_val_1878_; lean_object* v___x_1880_; uint8_t v_isShared_1881_; uint8_t v_isSharedCheck_1896_; 
v_val_1878_ = lean_ctor_get(v_ended_1877_, 0);
v_isSharedCheck_1896_ = !lean_is_exclusive(v_ended_1877_);
if (v_isSharedCheck_1896_ == 0)
{
v___x_1880_ = v_ended_1877_;
v_isShared_1881_ = v_isSharedCheck_1896_;
goto v_resetjp_1879_;
}
else
{
lean_inc(v_val_1878_);
lean_dec(v_ended_1877_);
v___x_1880_ = lean_box(0);
v_isShared_1881_ = v_isSharedCheck_1896_;
goto v_resetjp_1879_;
}
v_resetjp_1879_:
{
if (lean_obj_tag(v_val_1878_) == 1)
{
lean_object* v_err_1882_; lean_object* v___x_1884_; uint8_t v_isShared_1885_; uint8_t v_isSharedCheck_1895_; 
v_err_1882_ = lean_ctor_get(v_val_1878_, 0);
v_isSharedCheck_1895_ = !lean_is_exclusive(v_val_1878_);
if (v_isSharedCheck_1895_ == 0)
{
v___x_1884_ = v_val_1878_;
v_isShared_1885_ = v_isSharedCheck_1895_;
goto v_resetjp_1883_;
}
else
{
lean_inc(v_err_1882_);
lean_dec(v_val_1878_);
v___x_1884_ = lean_box(0);
v_isShared_1885_ = v_isSharedCheck_1895_;
goto v_resetjp_1883_;
}
v_resetjp_1883_:
{
lean_object* v___x_1887_; 
if (v_isShared_1876_ == 0)
{
lean_ctor_set_tag(v___x_1875_, 0);
lean_ctor_set(v___x_1875_, 0, v_err_1882_);
v___x_1887_ = v___x_1875_;
goto v_reusejp_1886_;
}
else
{
lean_object* v_reuseFailAlloc_1894_; 
v_reuseFailAlloc_1894_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1894_, 0, v_err_1882_);
v___x_1887_ = v_reuseFailAlloc_1894_;
goto v_reusejp_1886_;
}
v_reusejp_1886_:
{
lean_object* v___x_1889_; 
if (v_isShared_1885_ == 0)
{
lean_ctor_set(v___x_1884_, 0, v___x_1887_);
v___x_1889_ = v___x_1884_;
goto v_reusejp_1888_;
}
else
{
lean_object* v_reuseFailAlloc_1893_; 
v_reuseFailAlloc_1893_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1893_, 0, v___x_1887_);
v___x_1889_ = v_reuseFailAlloc_1893_;
goto v_reusejp_1888_;
}
v_reusejp_1888_:
{
lean_object* v___x_1891_; 
if (v_isShared_1881_ == 0)
{
lean_ctor_set_tag(v___x_1880_, 0);
lean_ctor_set(v___x_1880_, 0, v___x_1889_);
v___x_1891_ = v___x_1880_;
goto v_reusejp_1890_;
}
else
{
lean_object* v_reuseFailAlloc_1892_; 
v_reuseFailAlloc_1892_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1892_, 0, v___x_1889_);
v___x_1891_ = v_reuseFailAlloc_1892_;
goto v_reusejp_1890_;
}
v_reusejp_1890_:
{
return v___x_1891_;
}
}
}
}
}
else
{
lean_del_object(v___x_1880_);
lean_dec(v_val_1878_);
lean_del_object(v___x_1875_);
goto v___jp_1862_;
}
}
}
else
{
lean_dec(v_ended_1877_);
lean_del_object(v___x_1875_);
goto v___jp_1862_;
}
}
}
v___jp_1862_:
{
lean_object* v___x_1863_; 
v___x_1863_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__0___closed__1));
return v___x_1863_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__0___boxed(lean_object* v_x_1898_, lean_object* v___y_1899_){
_start:
{
lean_object* v_res_1900_; 
v_res_1900_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__0(v_x_1898_);
return v_res_1900_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__1(lean_object* v___f_1901_, lean_object* v_a_1902_, lean_object* v_x_1903_){
_start:
{
if (lean_ptr_tag(v_x_1903_) == 0)
{
lean_object* v_a_1905_; lean_object* v___x_1907_; uint8_t v_isShared_1908_; uint8_t v_isSharedCheck_1913_; 
lean_dec_ref(v___f_1901_);
v_a_1905_ = lean_ctor_get(v_x_1903_, 0);
v_isSharedCheck_1913_ = !lean_is_exclusive(v_x_1903_);
if (v_isSharedCheck_1913_ == 0)
{
v___x_1907_ = v_x_1903_;
v_isShared_1908_ = v_isSharedCheck_1913_;
goto v_resetjp_1906_;
}
else
{
lean_inc(v_a_1905_);
lean_dec(v_x_1903_);
v___x_1907_ = lean_box(0);
v_isShared_1908_ = v_isSharedCheck_1913_;
goto v_resetjp_1906_;
}
v_resetjp_1906_:
{
lean_object* v___x_1910_; 
if (v_isShared_1908_ == 0)
{
v___x_1910_ = v___x_1907_;
goto v_reusejp_1909_;
}
else
{
lean_object* v_reuseFailAlloc_1912_; 
v_reuseFailAlloc_1912_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1912_, 0, v_a_1905_);
v___x_1910_ = v_reuseFailAlloc_1912_;
goto v_reusejp_1909_;
}
v_reusejp_1909_:
{
lean_object* v___x_1911_; 
v___x_1911_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1911_, 0, v___x_1910_);
return v___x_1911_;
}
}
}
else
{
lean_object* v_a_1914_; lean_object* v___x_1915_; 
v_a_1914_ = lean_ctor_get(v_x_1903_, 0);
lean_inc(v_a_1914_);
lean_dec_ref_known(v_x_1903_, 1);
lean_inc(v_a_1902_);
v___x_1915_ = lean_apply_3(v___f_1901_, v_a_1914_, v_a_1902_, lean_box(0));
return v___x_1915_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__1___boxed(lean_object* v___f_1916_, lean_object* v_a_1917_, lean_object* v_x_1918_, lean_object* v___y_1919_){
_start:
{
lean_object* v_res_1920_; 
v_res_1920_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__1(v___f_1916_, v_a_1917_, v_x_1918_);
lean_dec(v_a_1917_);
return v_res_1920_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__0(lean_object* v___y_1921_){
_start:
{
if (lean_ptr_tag(v___y_1921_) == 0)
{
lean_object* v_a_1922_; uint8_t v_tag_1923_; 
v_a_1922_ = lean_ctor_get(v___y_1921_, 0);
lean_inc(v_a_1922_);
lean_dec_ref_known(v___y_1921_, 1);
v_tag_1923_ = 0;
struct lean_results_1 _res = {v_a_1922_, v_tag_1923_};
return _res;
}
else
{
lean_object* v_a_1924_; lean_object* v___x_1926_; uint8_t v_isShared_1927_; uint8_t v_isSharedCheck_1932_; 
v_a_1924_ = lean_ctor_get(v___y_1921_, 0);
v_isSharedCheck_1932_ = !lean_is_exclusive(v___y_1921_);
if (v_isSharedCheck_1932_ == 0)
{
v___x_1926_ = v___y_1921_;
v_isShared_1927_ = v_isSharedCheck_1932_;
goto v_resetjp_1925_;
}
else
{
lean_inc(v_a_1924_);
lean_dec(v___y_1921_);
v___x_1926_ = lean_box(0);
v_isShared_1927_ = v_isSharedCheck_1932_;
goto v_resetjp_1925_;
}
v_resetjp_1925_:
{
lean_object* v___x_1929_; 
if (v_isShared_1927_ == 0)
{
v___x_1929_ = v___x_1926_;
goto v_reusejp_1928_;
}
else
{
lean_object* v_reuseFailAlloc_1931_; 
v_reuseFailAlloc_1931_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1931_, 0, v_a_1924_);
v___x_1929_ = v_reuseFailAlloc_1931_;
goto v_reusejp_1928_;
}
v_reusejp_1928_:
{
uint8_t v_tag_1930_; 
v_tag_1930_ = 1;
struct lean_results_1 _res = {v___x_1929_, v_tag_1930_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__0___boxed(lean_object* v___y_1933_){
_start:
{
lean_object* v_res_1934_; 
{
struct lean_results_1 _res = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__0(v___y_1933_);
v_res_1934_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1934_, 0, _res.v0);
}
return v_res_1934_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__8(lean_object* v___f_1935_, lean_object* v___y_1936_, lean_object* v_knownSize_1937_, lean_object* v_a_1938_, lean_object* v_x_1939_){
_start:
{
if (lean_ptr_tag(v_x_1939_) == 0)
{
lean_object* v___x_1941_; 
lean_dec(v_knownSize_1937_);
lean_dec(v___y_1936_);
lean_dec_ref(v___f_1935_);
v___x_1941_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1941_, 0, v_x_1939_);
return v___x_1941_;
}
else
{
lean_object* v_a_1942_; lean_object* v___x_1943_; 
v_a_1942_ = lean_ctor_get(v_x_1939_, 0);
lean_inc(v_a_1942_);
lean_dec_ref_known(v_x_1939_, 1);
lean_inc(v_a_1938_);
v___x_1943_ = lean_apply_5(v___f_1935_, v_a_1942_, v___y_1936_, v_knownSize_1937_, v_a_1938_, lean_box(0));
return v___x_1943_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__8___boxed(lean_object* v___f_1944_, lean_object* v___y_1945_, lean_object* v_knownSize_1946_, lean_object* v_a_1947_, lean_object* v_x_1948_, lean_object* v___y_1949_){
_start:
{
lean_object* v_res_1950_; 
v_res_1950_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__8(v___f_1944_, v___y_1945_, v_knownSize_1946_, v_a_1947_, v_x_1948_);
lean_dec(v_a_1947_);
return v_res_1950_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__4(lean_object* v___f_1951_, lean_object* v___y_1952_, lean_object* v_x_1953_){
_start:
{
if (lean_ptr_tag(v_x_1953_) == 0)
{
lean_object* v___x_1955_; 
lean_dec_ref(v___f_1951_);
v___x_1955_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1955_, 0, v_x_1953_);
return v___x_1955_;
}
else
{
lean_object* v_a_1956_; lean_object* v___x_1957_; 
v_a_1956_ = lean_ctor_get(v_x_1953_, 0);
lean_inc(v_a_1956_);
lean_dec_ref_known(v_x_1953_, 1);
lean_inc(v___y_1952_);
v___x_1957_ = lean_apply_3(v___f_1951_, v_a_1956_, v___y_1952_, lean_box(0));
return v___x_1957_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__4___boxed(lean_object* v___f_1958_, lean_object* v___y_1959_, lean_object* v_x_1960_, lean_object* v___y_1961_){
_start:
{
lean_object* v_res_1962_; 
v_res_1962_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__4(v___f_1958_, v___y_1959_, v_x_1960_);
lean_dec(v___y_1959_);
return v_res_1962_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__1(lean_object* v_ending_1963_, lean_object* v_knownSize_1964_, uint8_t v___x_1965_, lean_object* v___y_1966_, lean_object* v_x_1967_){
_start:
{
if (lean_ptr_tag(v_x_1967_) == 0)
{
lean_object* v_a_1969_; lean_object* v___x_1971_; uint8_t v_isShared_1972_; uint8_t v_isSharedCheck_1977_; 
lean_dec(v_knownSize_1964_);
lean_dec(v_ending_1963_);
v_a_1969_ = lean_ctor_get(v_x_1967_, 0);
v_isSharedCheck_1977_ = !lean_is_exclusive(v_x_1967_);
if (v_isSharedCheck_1977_ == 0)
{
v___x_1971_ = v_x_1967_;
v_isShared_1972_ = v_isSharedCheck_1977_;
goto v_resetjp_1970_;
}
else
{
lean_inc(v_a_1969_);
lean_dec(v_x_1967_);
v___x_1971_ = lean_box(0);
v_isShared_1972_ = v_isSharedCheck_1977_;
goto v_resetjp_1970_;
}
v_resetjp_1970_:
{
lean_object* v___x_1974_; 
if (v_isShared_1972_ == 0)
{
v___x_1974_ = v___x_1971_;
goto v_reusejp_1973_;
}
else
{
lean_object* v_reuseFailAlloc_1976_; 
v_reuseFailAlloc_1976_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1976_, 0, v_a_1969_);
v___x_1974_ = v_reuseFailAlloc_1976_;
goto v_reusejp_1973_;
}
v_reusejp_1973_:
{
lean_object* v___x_1975_; 
v___x_1975_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1975_, 0, v___x_1974_);
return v___x_1975_;
}
}
}
else
{
lean_object* v_a_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; 
v_a_1978_ = lean_ctor_get(v_x_1967_, 0);
lean_inc(v_a_1978_);
lean_dec_ref_known(v_x_1967_, 1);
v___x_1979_ = lean_box(0);
v___x_1980_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1980_, 0, v_ending_1963_);
v___x_1981_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_1981_, 0, v_a_1978_);
lean_ctor_set(v___x_1981_, 1, v___x_1979_);
lean_ctor_set(v___x_1981_, 2, v___x_1979_);
lean_ctor_set(v___x_1981_, 3, v___x_1979_);
lean_ctor_set(v___x_1981_, 4, v___x_1980_);
lean_ctor_set(v___x_1981_, 5, v_knownSize_1964_);
lean_ctor_set(v___x_1981_, 6, v___x_1979_);
lean_ctor_set_uint8(v___x_1981_, sizeof(void*)*7, v___x_1965_);
v___x_1982_ = lean_st_ref_swap(v___y_1966_, v___x_1981_);
lean_dec(v___x_1982_);
v___x_1983_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_1983_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__1___boxed(lean_object* v_ending_1984_, lean_object* v_knownSize_1985_, lean_object* v___x_1986_, lean_object* v___y_1987_, lean_object* v_x_1988_, lean_object* v___y_1989_){
_start:
{
uint8_t v___x_7592__boxed_1990_; lean_object* v_res_1991_; 
v___x_7592__boxed_1990_ = lean_unbox(v___x_1986_);
v_res_1991_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__1(v_ending_1984_, v_knownSize_1985_, v___x_7592__boxed_1990_, v___y_1987_, v_x_1988_);
lean_dec(v___y_1987_);
return v_res_1991_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__3(lean_object* v_val_1992_, lean_object* v_x_1993_){
_start:
{
if (lean_ptr_tag(v_x_1993_) == 0)
{
lean_object* v_a_1995_; lean_object* v___x_1997_; uint8_t v_isShared_1998_; uint8_t v_isSharedCheck_2003_; 
lean_dec_ref(v_val_1992_);
v_a_1995_ = lean_ctor_get(v_x_1993_, 0);
v_isSharedCheck_2003_ = !lean_is_exclusive(v_x_1993_);
if (v_isSharedCheck_2003_ == 0)
{
v___x_1997_ = v_x_1993_;
v_isShared_1998_ = v_isSharedCheck_2003_;
goto v_resetjp_1996_;
}
else
{
lean_inc(v_a_1995_);
lean_dec(v_x_1993_);
v___x_1997_ = lean_box(0);
v_isShared_1998_ = v_isSharedCheck_2003_;
goto v_resetjp_1996_;
}
v_resetjp_1996_:
{
lean_object* v___x_2000_; 
if (v_isShared_1998_ == 0)
{
v___x_2000_ = v___x_1997_;
goto v_reusejp_1999_;
}
else
{
lean_object* v_reuseFailAlloc_2002_; 
v_reuseFailAlloc_2002_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2002_, 0, v_a_1995_);
v___x_2000_ = v_reuseFailAlloc_2002_;
goto v_reusejp_1999_;
}
v_reusejp_1999_:
{
lean_object* v___x_2001_; 
v___x_2001_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2001_, 0, v___x_2000_);
return v___x_2001_;
}
}
}
else
{
lean_object* v_a_2004_; lean_object* v___x_2006_; uint8_t v_isShared_2007_; uint8_t v_isSharedCheck_2013_; 
v_a_2004_ = lean_ctor_get(v_x_1993_, 0);
v_isSharedCheck_2013_ = !lean_is_exclusive(v_x_1993_);
if (v_isSharedCheck_2013_ == 0)
{
v___x_2006_ = v_x_1993_;
v_isShared_2007_ = v_isSharedCheck_2013_;
goto v_resetjp_2005_;
}
else
{
lean_inc(v_a_2004_);
lean_dec(v_x_1993_);
v___x_2006_ = lean_box(0);
v_isShared_2007_ = v_isSharedCheck_2013_;
goto v_resetjp_2005_;
}
v_resetjp_2005_:
{
lean_object* v___x_2008_; lean_object* v___x_2010_; 
v___x_2008_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2008_, 0, v_val_1992_);
lean_ctor_set(v___x_2008_, 1, v_a_2004_);
if (v_isShared_2007_ == 0)
{
lean_ctor_set(v___x_2006_, 0, v___x_2008_);
v___x_2010_ = v___x_2006_;
goto v_reusejp_2009_;
}
else
{
lean_object* v_reuseFailAlloc_2012_; 
v_reuseFailAlloc_2012_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2012_, 0, v___x_2008_);
v___x_2010_ = v_reuseFailAlloc_2012_;
goto v_reusejp_2009_;
}
v_reusejp_2009_:
{
lean_object* v___x_2011_; 
v___x_2011_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2011_, 0, v___x_2010_);
return v___x_2011_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__3___boxed(lean_object* v_val_2014_, lean_object* v_x_2015_, lean_object* v___y_2016_){
_start:
{
lean_object* v_res_2017_; 
v_res_2017_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__3(v_val_2014_, v_x_2015_);
return v_res_2017_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__2(lean_object* v_leftover_2022_, lean_object* v_ending_2023_, lean_object* v_knownSize_2024_, uint8_t v___x_2025_, lean_object* v___f_2026_, lean_object* v_____r_2027_, lean_object* v___y_2028_){
_start:
{
if (!lean_is_scalar(v_leftover_2022_))
{
lean_object* v_val_2035_; lean_object* v___x_2037_; uint8_t v_isShared_2038_; uint8_t v_isSharedCheck_2081_; 
v_val_2035_ = lean_ctor_get(v_leftover_2022_, 0);
v_isSharedCheck_2081_ = !lean_is_exclusive(v_leftover_2022_);
if (v_isSharedCheck_2081_ == 0)
{
v___x_2037_ = v_leftover_2022_;
v_isShared_2038_ = v_isSharedCheck_2081_;
goto v_resetjp_2036_;
}
else
{
lean_inc(v_val_2035_);
lean_dec(v_leftover_2022_);
v___x_2037_ = lean_box(0);
v_isShared_2038_ = v_isSharedCheck_2081_;
goto v_resetjp_2036_;
}
v_resetjp_2036_:
{
lean_object* v___x_2039_; lean_object* v___f_2040_; lean_object* v___f_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; lean_object* v___x_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; lean_object* v___y_2048_; 
v___x_2039_ = lean_box(v___x_2025_);
lean_inc(v___y_2028_);
v___f_2040_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__1___boxed), 6, 4);
lean_closure_set(v___f_2040_, 0, v_ending_2023_);
lean_closure_set(v___f_2040_, 1, v_knownSize_2024_);
lean_closure_set(v___f_2040_, 2, v___x_2039_);
lean_closure_set(v___f_2040_, 3, v___y_2028_);
v___f_2041_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__3___boxed), 3, 1);
lean_closure_set(v___f_2041_, 0, v_val_2035_);
v___x_2042_ = lean_unsigned_to_nat(0u);
v___x_2043_ = lean_io_promise_new();
v___x_2044_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2044_, 0, v___x_2043_);
v___x_2045_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2045_, 0, v___x_2044_);
v___x_2046_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2042_, v___x_2025_, v___x_2045_, v___f_2041_);
if (lean_ptr_tag(v___x_2046_) == 0)
{
lean_object* v_a_2051_; 
lean_dec_ref(v___f_2026_);
v_a_2051_ = lean_ctor_get(v___x_2046_, 0);
lean_inc(v_a_2051_);
lean_dec_ref_known(v___x_2046_, 1);
if (lean_obj_tag(v_a_2051_) == 0)
{
lean_object* v_a_2052_; lean_object* v___x_2054_; uint8_t v_isShared_2055_; uint8_t v_isSharedCheck_2059_; 
lean_del_object(v___x_2037_);
v_a_2052_ = lean_ctor_get(v_a_2051_, 0);
v_isSharedCheck_2059_ = !lean_is_exclusive(v_a_2051_);
if (v_isSharedCheck_2059_ == 0)
{
v___x_2054_ = v_a_2051_;
v_isShared_2055_ = v_isSharedCheck_2059_;
goto v_resetjp_2053_;
}
else
{
lean_inc(v_a_2052_);
lean_dec(v_a_2051_);
v___x_2054_ = lean_box(0);
v_isShared_2055_ = v_isSharedCheck_2059_;
goto v_resetjp_2053_;
}
v_resetjp_2053_:
{
lean_object* v___x_2057_; 
if (v_isShared_2055_ == 0)
{
v___x_2057_ = v___x_2054_;
goto v_reusejp_2056_;
}
else
{
lean_object* v_reuseFailAlloc_2058_; 
v_reuseFailAlloc_2058_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2058_, 0, v_a_2052_);
v___x_2057_ = v_reuseFailAlloc_2058_;
goto v_reusejp_2056_;
}
v_reusejp_2056_:
{
v___y_2048_ = v___x_2057_;
goto v___jp_2047_;
}
}
}
else
{
lean_object* v_a_2060_; lean_object* v___x_2062_; uint8_t v_isShared_2063_; uint8_t v_isSharedCheck_2070_; 
v_a_2060_ = lean_ctor_get(v_a_2051_, 0);
v_isSharedCheck_2070_ = !lean_is_exclusive(v_a_2051_);
if (v_isSharedCheck_2070_ == 0)
{
v___x_2062_ = v_a_2051_;
v_isShared_2063_ = v_isSharedCheck_2070_;
goto v_resetjp_2061_;
}
else
{
lean_inc(v_a_2060_);
lean_dec(v_a_2051_);
v___x_2062_ = lean_box(0);
v_isShared_2063_ = v_isSharedCheck_2070_;
goto v_resetjp_2061_;
}
v_resetjp_2061_:
{
lean_object* v___x_2065_; 
if (v_isShared_2038_ == 0)
{
lean_ctor_set(v___x_2037_, 0, v_a_2060_);
v___x_2065_ = v___x_2037_;
goto v_reusejp_2064_;
}
else
{
lean_object* v_reuseFailAlloc_2069_; 
v_reuseFailAlloc_2069_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2069_, 0, v_a_2060_);
v___x_2065_ = v_reuseFailAlloc_2069_;
goto v_reusejp_2064_;
}
v_reusejp_2064_:
{
lean_object* v___x_2067_; 
if (v_isShared_2063_ == 0)
{
lean_ctor_set(v___x_2062_, 0, v___x_2065_);
v___x_2067_ = v___x_2062_;
goto v_reusejp_2066_;
}
else
{
lean_object* v_reuseFailAlloc_2068_; 
v_reuseFailAlloc_2068_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2068_, 0, v___x_2065_);
v___x_2067_ = v_reuseFailAlloc_2068_;
goto v_reusejp_2066_;
}
v_reusejp_2066_:
{
v___y_2048_ = v___x_2067_;
goto v___jp_2047_;
}
}
}
}
}
else
{
lean_object* v_a_2071_; lean_object* v___x_2073_; uint8_t v_isShared_2074_; uint8_t v_isSharedCheck_2080_; 
lean_del_object(v___x_2037_);
v_a_2071_ = lean_ctor_get(v___x_2046_, 0);
v_isSharedCheck_2080_ = !lean_is_exclusive(v___x_2046_);
if (v_isSharedCheck_2080_ == 0)
{
v___x_2073_ = v___x_2046_;
v_isShared_2074_ = v_isSharedCheck_2080_;
goto v_resetjp_2072_;
}
else
{
lean_inc(v_a_2071_);
lean_dec(v___x_2046_);
v___x_2073_ = lean_box(0);
v_isShared_2074_ = v_isSharedCheck_2080_;
goto v_resetjp_2072_;
}
v_resetjp_2072_:
{
lean_object* v___x_2075_; lean_object* v___x_2077_; 
v___x_2075_ = lean_task_map(v___f_2026_, v_a_2071_, v___x_2042_, v___x_2025_);
if (v_isShared_2074_ == 0)
{
lean_ctor_set(v___x_2073_, 0, v___x_2075_);
v___x_2077_ = v___x_2073_;
goto v_reusejp_2076_;
}
else
{
lean_object* v_reuseFailAlloc_2079_; 
v_reuseFailAlloc_2079_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2079_, 0, v___x_2075_);
v___x_2077_ = v_reuseFailAlloc_2079_;
goto v_reusejp_2076_;
}
v_reusejp_2076_:
{
lean_object* v___x_2078_; 
v___x_2078_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2042_, v___x_2025_, v___x_2077_, v___f_2040_);
return v___x_2078_;
}
}
}
v___jp_2047_:
{
lean_object* v___x_2049_; lean_object* v___x_2050_; 
v___x_2049_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2049_, 0, v___y_2048_);
v___x_2050_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2042_, v___x_2025_, v___x_2049_, v___f_2040_);
return v___x_2050_;
}
}
}
else
{
lean_object* v___x_2030_; lean_object* v___f_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; 
lean_dec_ref(v___f_2026_);
v___x_2030_ = lean_box(v___x_2025_);
lean_inc(v___y_2028_);
v___f_2031_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__1___boxed), 6, 4);
lean_closure_set(v___f_2031_, 0, v_ending_2023_);
lean_closure_set(v___f_2031_, 1, v_knownSize_2024_);
lean_closure_set(v___f_2031_, 2, v___x_2030_);
lean_closure_set(v___f_2031_, 3, v___y_2028_);
v___x_2032_ = lean_unsigned_to_nat(0u);
v___x_2033_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__2___closed__1));
v___x_2034_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2032_, v___x_2025_, v___x_2033_, v___f_2031_);
return v___x_2034_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__2___boxed(lean_object* v_leftover_2082_, lean_object* v_ending_2083_, lean_object* v_knownSize_2084_, lean_object* v___x_2085_, lean_object* v___f_2086_, lean_object* v_____r_2087_, lean_object* v___y_2088_, lean_object* v___y_2089_){
_start:
{
uint8_t v___x_7691__boxed_2090_; lean_object* v_res_2091_; 
v___x_7691__boxed_2090_ = lean_unbox(v___x_2085_);
v_res_2091_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__2(v_leftover_2082_, v_ending_2083_, v_knownSize_2084_, v___x_7691__boxed_2090_, v___f_2086_, v_____r_2087_, v___y_2088_);
lean_dec(v___y_2088_);
return v_res_2091_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4___lam__0(lean_object* v_lose_2092_, lean_object* v___y_2093_, lean_object* v___x_2094_, lean_object* v_promise_2095_, lean_object* v_x_2096_){
_start:
{
if (lean_ptr_tag(v_x_2096_) == 0)
{
lean_object* v_a_2098_; lean_object* v___x_2100_; uint8_t v_isShared_2101_; uint8_t v_isSharedCheck_2106_; 
lean_dec_ref(v_lose_2092_);
v_a_2098_ = lean_ctor_get(v_x_2096_, 0);
v_isSharedCheck_2106_ = !lean_is_exclusive(v_x_2096_);
if (v_isSharedCheck_2106_ == 0)
{
v___x_2100_ = v_x_2096_;
v_isShared_2101_ = v_isSharedCheck_2106_;
goto v_resetjp_2099_;
}
else
{
lean_inc(v_a_2098_);
lean_dec(v_x_2096_);
v___x_2100_ = lean_box(0);
v_isShared_2101_ = v_isSharedCheck_2106_;
goto v_resetjp_2099_;
}
v_resetjp_2099_:
{
lean_object* v___x_2103_; 
if (v_isShared_2101_ == 0)
{
v___x_2103_ = v___x_2100_;
goto v_reusejp_2102_;
}
else
{
lean_object* v_reuseFailAlloc_2105_; 
v_reuseFailAlloc_2105_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2105_, 0, v_a_2098_);
v___x_2103_ = v_reuseFailAlloc_2105_;
goto v_reusejp_2102_;
}
v_reusejp_2102_:
{
lean_object* v___x_2104_; 
v___x_2104_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2104_, 0, v___x_2103_);
return v___x_2104_;
}
}
}
else
{
lean_object* v_a_2107_; lean_object* v___x_2109_; uint8_t v_isShared_2110_; uint8_t v_isSharedCheck_2119_; 
v_a_2107_ = lean_ctor_get(v_x_2096_, 0);
v_isSharedCheck_2119_ = !lean_is_exclusive(v_x_2096_);
if (v_isSharedCheck_2119_ == 0)
{
v___x_2109_ = v_x_2096_;
v_isShared_2110_ = v_isSharedCheck_2119_;
goto v_resetjp_2108_;
}
else
{
lean_inc(v_a_2107_);
lean_dec(v_x_2096_);
v___x_2109_ = lean_box(0);
v_isShared_2110_ = v_isSharedCheck_2119_;
goto v_resetjp_2108_;
}
v_resetjp_2108_:
{
uint8_t v___x_2111_; 
v___x_2111_ = lean_unbox(v_a_2107_);
lean_dec(v_a_2107_);
if (v___x_2111_ == 0)
{
lean_object* v___x_2112_; 
lean_del_object(v___x_2109_);
lean_inc(v___y_2093_);
v___x_2112_ = lean_apply_2(v_lose_2092_, v___y_2093_, lean_box(0));
return v___x_2112_;
}
else
{
lean_object* v___x_2114_; 
lean_dec_ref(v_lose_2092_);
if (v_isShared_2110_ == 0)
{
lean_ctor_set(v___x_2109_, 0, v___x_2094_);
v___x_2114_ = v___x_2109_;
goto v_reusejp_2113_;
}
else
{
lean_object* v_reuseFailAlloc_2118_; 
v_reuseFailAlloc_2118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2118_, 0, v___x_2094_);
v___x_2114_ = v_reuseFailAlloc_2118_;
goto v_reusejp_2113_;
}
v_reusejp_2113_:
{
lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; 
v___x_2115_ = lean_io_promise_resolve(v___x_2114_, v_promise_2095_);
v___x_2116_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2116_, 0, v___x_2115_);
v___x_2117_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2117_, 0, v___x_2116_);
return v___x_2117_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4___lam__0___boxed(lean_object* v_lose_2120_, lean_object* v___y_2121_, lean_object* v___x_2122_, lean_object* v_promise_2123_, lean_object* v_x_2124_, lean_object* v___y_2125_){
_start:
{
lean_object* v_res_2126_; 
v_res_2126_ = l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4___lam__0(v_lose_2120_, v___y_2121_, v___x_2122_, v_promise_2123_, v_x_2124_);
lean_dec(v_promise_2123_);
lean_dec(v___y_2121_);
return v_res_2126_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4(lean_object* v_w_2127_, lean_object* v_lose_2128_, lean_object* v___y_2129_){
_start:
{
lean_object* v_finished_2131_; lean_object* v_promise_2132_; lean_object* v___x_2133_; lean_object* v___f_2134_; lean_object* v___x_2135_; uint8_t v___x_2136_; lean_object* v___x_2137_; uint8_t v___y_2139_; uint8_t v___x_2147_; 
v_finished_2131_ = lean_ctor_get(v_w_2127_, 0);
lean_inc(v_finished_2131_);
v_promise_2132_ = lean_ctor_get(v_w_2127_, 1);
lean_inc(v_promise_2132_);
lean_dec_ref(v_w_2127_);
v___x_2133_ = lean_box(0);
lean_inc(v___y_2129_);
v___f_2134_ = lean_alloc_closure((void*)(l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4___lam__0___boxed), 6, 4);
lean_closure_set(v___f_2134_, 0, v_lose_2128_);
lean_closure_set(v___f_2134_, 1, v___y_2129_);
lean_closure_set(v___f_2134_, 2, v___x_2133_);
lean_closure_set(v___f_2134_, 3, v_promise_2132_);
v___x_2135_ = lean_unsigned_to_nat(0u);
v___x_2136_ = 0;
v___x_2137_ = lean_st_ref_take(v_finished_2131_);
v___x_2147_ = lean_unbox(v___x_2137_);
lean_dec(v___x_2137_);
if (v___x_2147_ == 0)
{
uint8_t v___x_2148_; 
v___x_2148_ = 1;
v___y_2139_ = v___x_2148_;
goto v___jp_2138_;
}
else
{
v___y_2139_ = v___x_2136_;
goto v___jp_2138_;
}
v___jp_2138_:
{
uint8_t v___x_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; 
v___x_2140_ = 1;
v___x_2141_ = lean_box(v___x_2140_);
v___x_2142_ = lean_st_ref_put(v_finished_2131_, v___x_2141_);
lean_dec(v_finished_2131_);
v___x_2143_ = lean_box(v___y_2139_);
v___x_2144_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2144_, 0, v___x_2143_);
v___x_2145_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2145_, 0, v___x_2144_);
v___x_2146_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2135_, v___x_2136_, v___x_2145_, v___f_2134_);
return v___x_2146_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4___boxed(lean_object* v_w_2149_, lean_object* v_lose_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_){
_start:
{
lean_object* v_res_2153_; 
v_res_2153_ = l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4(v_w_2149_, v_lose_2150_, v___y_2151_);
lean_dec(v___y_2151_);
return v_res_2153_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__7(lean_object* v___x_2154_, lean_object* v___y_2155_){
_start:
{
lean_object* v___x_2157_; lean_object* v___x_2158_; 
v___x_2157_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2157_, 0, v___x_2154_);
v___x_2158_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2158_, 0, v___x_2157_);
return v___x_2158_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__7___boxed(lean_object* v___x_2159_, lean_object* v___y_2160_, lean_object* v___y_2161_){
_start:
{
lean_object* v_res_2162_; 
v_res_2162_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__7(v___x_2159_, v___y_2160_);
lean_dec(v___y_2160_);
return v_res_2162_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6(lean_object* v_closedWaiter_2165_, lean_object* v___f_2166_, uint8_t v___x_2167_, lean_object* v_____r_2168_, lean_object* v___y_2169_){
_start:
{
if (lean_obj_tag(v_closedWaiter_2165_) == 1)
{
lean_object* v_val_2171_; lean_object* v___f_2172_; lean_object* v___f_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; 
v_val_2171_ = lean_ctor_get(v_closedWaiter_2165_, 0);
lean_inc(v_val_2171_);
lean_dec_ref_known(v_closedWaiter_2165_, 1);
lean_inc(v___y_2169_);
v___f_2172_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__4___boxed), 4, 2);
lean_closure_set(v___f_2172_, 0, v___f_2166_);
lean_closure_set(v___f_2172_, 1, v___y_2169_);
v___f_2173_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6___closed__0));
v___x_2174_ = lean_unsigned_to_nat(0u);
v___x_2175_ = l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4(v_val_2171_, v___f_2173_, v___y_2169_);
v___x_2176_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2174_, v___x_2167_, v___x_2175_, v___f_2172_);
return v___x_2176_;
}
else
{
lean_object* v___x_2177_; lean_object* v___x_2178_; 
lean_dec(v_closedWaiter_2165_);
v___x_2177_ = lean_box(0);
lean_inc(v___y_2169_);
v___x_2178_ = lean_apply_3(v___f_2166_, v___x_2177_, v___y_2169_, lean_box(0));
return v___x_2178_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6___boxed(lean_object* v_closedWaiter_2179_, lean_object* v___f_2180_, lean_object* v___x_2181_, lean_object* v_____r_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_){
_start:
{
uint8_t v___x_7926__boxed_2185_; lean_object* v_res_2186_; 
v___x_7926__boxed_2185_ = lean_unbox(v___x_2181_);
v_res_2186_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6(v_closedWaiter_2179_, v___f_2180_, v___x_7926__boxed_2185_, v_____r_2182_, v___y_2183_);
lean_dec(v___y_2183_);
return v_res_2186_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__5(lean_object* v_pendingProducer_2187_, lean_object* v___f_2188_, uint8_t v___x_2189_, lean_object* v_____r_2190_, lean_object* v___y_2191_){
_start:
{
if (lean_obj_tag(v_pendingProducer_2187_) == 1)
{
lean_object* v_val_2193_; lean_object* v_done_2194_; lean_object* v___f_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; 
v_val_2193_ = lean_ctor_get(v_pendingProducer_2187_, 0);
v_done_2194_ = lean_ctor_get(v_val_2193_, 1);
lean_inc(v___y_2191_);
v___f_2195_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__4___boxed), 4, 2);
lean_closure_set(v___f_2195_, 0, v___f_2188_);
lean_closure_set(v___f_2195_, 1, v___y_2191_);
v___x_2196_ = lean_unsigned_to_nat(0u);
v___x_2197_ = lean_box(v___x_2189_);
v___x_2198_ = lean_io_promise_resolve(v___x_2197_, v_done_2194_);
v___x_2199_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_2200_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2196_, v___x_2189_, v___x_2199_, v___f_2195_);
return v___x_2200_;
}
else
{
lean_object* v___x_2201_; lean_object* v___x_2202_; 
v___x_2201_ = lean_box(0);
lean_inc(v___y_2191_);
v___x_2202_ = lean_apply_3(v___f_2188_, v___x_2201_, v___y_2191_, lean_box(0));
return v___x_2202_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__5___boxed(lean_object* v_pendingProducer_2203_, lean_object* v___f_2204_, lean_object* v___x_2205_, lean_object* v_____r_2206_, lean_object* v___y_2207_, lean_object* v___y_2208_){
_start:
{
uint8_t v___x_7963__boxed_2209_; lean_object* v_res_2210_; 
v___x_7963__boxed_2209_ = lean_unbox(v___x_2205_);
v_res_2210_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__5(v_pendingProducer_2203_, v___f_2204_, v___x_7963__boxed_2209_, v_____r_2206_, v___y_2207_);
lean_dec(v___y_2207_);
lean_dec(v_pendingProducer_2203_);
return v_res_2210_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__9(lean_object* v_ending_2211_, uint8_t v___x_2212_, lean_object* v___f_2213_, lean_object* v_pendingProducer_2214_, lean_object* v_closedWaiter_2215_, lean_object* v_interestWaiter_2216_, lean_object* v_____r_2217_, lean_object* v_leftover_2218_, lean_object* v_knownSize_2219_, lean_object* v___y_2220_){
_start:
{
lean_object* v___x_2222_; lean_object* v___f_2223_; lean_object* v___x_2224_; lean_object* v___f_2225_; lean_object* v___x_2226_; lean_object* v___f_2227_; 
v___x_2222_ = lean_box(v___x_2212_);
v___f_2223_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__2___boxed), 8, 5);
lean_closure_set(v___f_2223_, 0, v_leftover_2218_);
lean_closure_set(v___f_2223_, 1, v_ending_2211_);
lean_closure_set(v___f_2223_, 2, v_knownSize_2219_);
lean_closure_set(v___f_2223_, 3, v___x_2222_);
lean_closure_set(v___f_2223_, 4, v___f_2213_);
v___x_2224_ = lean_box(v___x_2212_);
v___f_2225_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__5___boxed), 6, 3);
lean_closure_set(v___f_2225_, 0, v_pendingProducer_2214_);
lean_closure_set(v___f_2225_, 1, v___f_2223_);
lean_closure_set(v___f_2225_, 2, v___x_2224_);
v___x_2226_ = lean_box(v___x_2212_);
lean_inc_ref(v___f_2225_);
lean_inc(v_closedWaiter_2215_);
v___f_2227_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6___boxed), 6, 3);
lean_closure_set(v___f_2227_, 0, v_closedWaiter_2215_);
lean_closure_set(v___f_2227_, 1, v___f_2225_);
lean_closure_set(v___f_2227_, 2, v___x_2226_);
if (lean_obj_tag(v_interestWaiter_2216_) == 1)
{
lean_object* v_val_2228_; lean_object* v___f_2229_; lean_object* v___x_2230_; uint8_t v___x_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; 
lean_dec_ref(v___f_2225_);
lean_dec(v_closedWaiter_2215_);
v_val_2228_ = lean_ctor_get(v_interestWaiter_2216_, 0);
lean_inc(v___y_2220_);
v___f_2229_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__4___boxed), 4, 2);
lean_closure_set(v___f_2229_, 0, v___f_2227_);
lean_closure_set(v___f_2229_, 1, v___y_2220_);
v___x_2230_ = lean_unsigned_to_nat(0u);
v___x_2231_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_resolveInterestWaiter(v_val_2228_, v___x_2212_);
v___x_2232_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_2233_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2230_, v___x_2212_, v___x_2232_, v___f_2229_);
return v___x_2233_;
}
else
{
lean_object* v___x_2234_; lean_object* v___x_2235_; 
lean_dec_ref(v___f_2227_);
v___x_2234_ = lean_box(0);
v___x_2235_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6(v_closedWaiter_2215_, v___f_2225_, v___x_2212_, v___x_2234_, v___y_2220_);
return v___x_2235_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__9___boxed(lean_object* v_ending_2236_, lean_object* v___x_2237_, lean_object* v___f_2238_, lean_object* v_pendingProducer_2239_, lean_object* v_closedWaiter_2240_, lean_object* v_interestWaiter_2241_, lean_object* v_____r_2242_, lean_object* v_leftover_2243_, lean_object* v_knownSize_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_){
_start:
{
uint8_t v___x_8001__boxed_2247_; lean_object* v_res_2248_; 
v___x_8001__boxed_2247_ = lean_unbox(v___x_2237_);
v_res_2248_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__9(v_ending_2236_, v___x_8001__boxed_2247_, v___f_2238_, v_pendingProducer_2239_, v_closedWaiter_2240_, v_interestWaiter_2241_, v_____r_2242_, v_leftover_2243_, v_knownSize_2244_, v___y_2245_);
lean_dec(v___y_2245_);
lean_dec(v_interestWaiter_2241_);
return v_res_2248_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__10(lean_object* v___f_2249_, lean_object* v___y_2250_, lean_object* v_knownSize_2251_, lean_object* v_a_2252_, lean_object* v_val_2253_, lean_object* v_x_2254_){
_start:
{
if (lean_ptr_tag(v_x_2254_) == 0)
{
lean_object* v_a_2256_; lean_object* v___x_2258_; uint8_t v_isShared_2259_; uint8_t v_isSharedCheck_2264_; 
lean_dec(v_knownSize_2251_);
lean_dec(v___y_2250_);
lean_dec_ref(v___f_2249_);
v_a_2256_ = lean_ctor_get(v_x_2254_, 0);
v_isSharedCheck_2264_ = !lean_is_exclusive(v_x_2254_);
if (v_isSharedCheck_2264_ == 0)
{
v___x_2258_ = v_x_2254_;
v_isShared_2259_ = v_isSharedCheck_2264_;
goto v_resetjp_2257_;
}
else
{
lean_inc(v_a_2256_);
lean_dec(v_x_2254_);
v___x_2258_ = lean_box(0);
v_isShared_2259_ = v_isSharedCheck_2264_;
goto v_resetjp_2257_;
}
v_resetjp_2257_:
{
lean_object* v___x_2261_; 
if (v_isShared_2259_ == 0)
{
v___x_2261_ = v___x_2258_;
goto v_reusejp_2260_;
}
else
{
lean_object* v_reuseFailAlloc_2263_; 
v_reuseFailAlloc_2263_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2263_, 0, v_a_2256_);
v___x_2261_ = v_reuseFailAlloc_2263_;
goto v_reusejp_2260_;
}
v_reusejp_2260_:
{
lean_object* v___x_2262_; 
v___x_2262_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2262_, 0, v___x_2261_);
return v___x_2262_;
}
}
}
else
{
lean_object* v_a_2265_; uint8_t v___x_2266_; 
v_a_2265_ = lean_ctor_get(v_x_2254_, 0);
lean_inc(v_a_2265_);
lean_dec_ref_known(v_x_2254_, 1);
v___x_2266_ = lean_unbox(v_a_2265_);
lean_dec(v_a_2265_);
if (v___x_2266_ == 0)
{
lean_object* v___x_2267_; lean_object* v___x_2268_; 
v___x_2267_ = lean_box(0);
lean_inc(v_a_2252_);
v___x_2268_ = lean_apply_5(v___f_2249_, v___x_2267_, v___y_2250_, v_knownSize_2251_, v_a_2252_, lean_box(0));
return v___x_2268_;
}
else
{
lean_object* v___x_2269_; lean_object* v___x_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; 
lean_dec(v___y_2250_);
v___x_2269_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize(v_knownSize_2251_, v_val_2253_);
v___x_2270_ = lean_box(0);
v___x_2271_ = lean_box(0);
lean_inc(v_a_2252_);
v___x_2272_ = lean_apply_5(v___f_2249_, v___x_2271_, v___x_2270_, v___x_2269_, v_a_2252_, lean_box(0));
return v___x_2272_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__10___boxed(lean_object* v___f_2273_, lean_object* v___y_2274_, lean_object* v_knownSize_2275_, lean_object* v_a_2276_, lean_object* v_val_2277_, lean_object* v_x_2278_, lean_object* v___y_2279_){
_start:
{
lean_object* v_res_2280_; 
v_res_2280_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__10(v___f_2273_, v___y_2274_, v_knownSize_2275_, v_a_2276_, v_val_2277_, v_x_2278_);
lean_dec_ref(v_val_2277_);
lean_dec(v_a_2276_);
return v_res_2280_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__11(lean_object* v_ending_2281_, lean_object* v___f_2282_, lean_object* v_a_2283_, lean_object* v_x_2284_){
_start:
{
if (lean_ptr_tag(v_x_2284_) == 0)
{
lean_object* v_a_2286_; lean_object* v___x_2288_; uint8_t v_isShared_2289_; uint8_t v_isSharedCheck_2294_; 
lean_dec_ref(v___f_2282_);
lean_dec(v_ending_2281_);
v_a_2286_ = lean_ctor_get(v_x_2284_, 0);
v_isSharedCheck_2294_ = !lean_is_exclusive(v_x_2284_);
if (v_isSharedCheck_2294_ == 0)
{
v___x_2288_ = v_x_2284_;
v_isShared_2289_ = v_isSharedCheck_2294_;
goto v_resetjp_2287_;
}
else
{
lean_inc(v_a_2286_);
lean_dec(v_x_2284_);
v___x_2288_ = lean_box(0);
v_isShared_2289_ = v_isSharedCheck_2294_;
goto v_resetjp_2287_;
}
v_resetjp_2287_:
{
lean_object* v___x_2291_; 
if (v_isShared_2289_ == 0)
{
v___x_2291_ = v___x_2288_;
goto v_reusejp_2290_;
}
else
{
lean_object* v_reuseFailAlloc_2293_; 
v_reuseFailAlloc_2293_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2293_, 0, v_a_2286_);
v___x_2291_ = v_reuseFailAlloc_2293_;
goto v_reusejp_2290_;
}
v_reusejp_2290_:
{
lean_object* v___x_2292_; 
v___x_2292_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2292_, 0, v___x_2291_);
return v___x_2292_;
}
}
}
else
{
lean_object* v_a_2295_; lean_object* v___x_2297_; uint8_t v_isShared_2298_; uint8_t v_isSharedCheck_2365_; 
v_a_2295_ = lean_ctor_get(v_x_2284_, 0);
v_isSharedCheck_2365_ = !lean_is_exclusive(v_x_2284_);
if (v_isSharedCheck_2365_ == 0)
{
v___x_2297_ = v_x_2284_;
v_isShared_2298_ = v_isSharedCheck_2365_;
goto v_resetjp_2296_;
}
else
{
lean_inc(v_a_2295_);
lean_dec(v_x_2284_);
v___x_2297_ = lean_box(0);
v_isShared_2298_ = v_isSharedCheck_2365_;
goto v_resetjp_2296_;
}
v_resetjp_2296_:
{
lean_object* v_ended_2299_; 
v_ended_2299_ = lean_ctor_get(v_a_2295_, 4);
if (!lean_is_scalar(v_ended_2299_))
{
lean_object* v___x_2364_; 
lean_del_object(v___x_2297_);
lean_dec(v_a_2295_);
lean_dec_ref(v___f_2282_);
lean_dec(v_ending_2281_);
v___x_2364_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_2364_;
}
else
{
lean_object* v_pendingProducer_2300_; lean_object* v_pendingConsumer_2301_; lean_object* v_interestWaiter_2302_; lean_object* v_closedWaiter_2303_; lean_object* v_knownSize_2304_; lean_object* v_pendingIncomplete_2305_; uint8_t v___x_2306_; lean_object* v___y_2308_; lean_object* v___y_2309_; lean_object* v___y_2310_; lean_object* v___x_2315_; lean_object* v___f_2316_; lean_object* v___y_2318_; 
v_pendingProducer_2300_ = lean_ctor_get(v_a_2295_, 0);
lean_inc_n(v_pendingProducer_2300_, 2);
v_pendingConsumer_2301_ = lean_ctor_get(v_a_2295_, 1);
lean_inc(v_pendingConsumer_2301_);
v_interestWaiter_2302_ = lean_ctor_get(v_a_2295_, 2);
lean_inc_n(v_interestWaiter_2302_, 2);
v_closedWaiter_2303_ = lean_ctor_get(v_a_2295_, 3);
lean_inc_n(v_closedWaiter_2303_, 2);
v_knownSize_2304_ = lean_ctor_get(v_a_2295_, 5);
lean_inc(v_knownSize_2304_);
v_pendingIncomplete_2305_ = lean_ctor_get(v_a_2295_, 6);
lean_inc(v_pendingIncomplete_2305_);
lean_dec(v_a_2295_);
v___x_2306_ = 0;
v___x_2315_ = lean_box(v___x_2306_);
lean_inc_ref(v___f_2282_);
lean_inc(v_ending_2281_);
v___f_2316_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__9___boxed), 11, 6);
lean_closure_set(v___f_2316_, 0, v_ending_2281_);
lean_closure_set(v___f_2316_, 1, v___x_2315_);
lean_closure_set(v___f_2316_, 2, v___f_2282_);
lean_closure_set(v___f_2316_, 3, v_pendingProducer_2300_);
lean_closure_set(v___f_2316_, 4, v_closedWaiter_2303_);
lean_closure_set(v___f_2316_, 5, v_interestWaiter_2302_);
if (!lean_is_scalar(v_pendingProducer_2300_))
{
lean_object* v___x_2363_; 
lean_dec(v_pendingIncomplete_2305_);
v___x_2363_ = lean_box(0);
v___y_2318_ = v___x_2363_;
goto v___jp_2317_;
}
else
{
if (!lean_is_scalar(v_pendingIncomplete_2305_))
{
lean_object* v_val_2349_; lean_object* v___x_2351_; uint8_t v_isShared_2352_; uint8_t v_isSharedCheck_2362_; 
v_val_2349_ = lean_ctor_get(v_pendingIncomplete_2305_, 0);
v_isSharedCheck_2362_ = !lean_is_exclusive(v_pendingIncomplete_2305_);
if (v_isSharedCheck_2362_ == 0)
{
v___x_2351_ = v_pendingIncomplete_2305_;
v_isShared_2352_ = v_isSharedCheck_2362_;
goto v_resetjp_2350_;
}
else
{
lean_inc(v_val_2349_);
lean_dec(v_pendingIncomplete_2305_);
v___x_2351_ = lean_box(0);
v_isShared_2352_ = v_isSharedCheck_2362_;
goto v_resetjp_2350_;
}
v_resetjp_2350_:
{
lean_object* v___x_2353_; lean_object* v_data_2354_; lean_object* v___x_2355_; lean_object* v___x_2356_; uint8_t v___x_2357_; 
v___x_2353_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Incomplete_toChunk(v_val_2349_);
v_data_2354_ = lean_ctor_get(v___x_2353_, 0);
v___x_2355_ = lean_unsigned_to_nat(0u);
v___x_2356_ = lean_byte_array_size(v_data_2354_);
v___x_2357_ = lean_nat_dec_lt(v___x_2355_, v___x_2356_);
if (v___x_2357_ == 0)
{
lean_object* v___x_2358_; 
lean_dec_ref(v___x_2353_);
lean_del_object(v___x_2351_);
v___x_2358_ = lean_box(0);
v___y_2318_ = v___x_2358_;
goto v___jp_2317_;
}
else
{
lean_object* v___x_2360_; 
if (v_isShared_2352_ == 0)
{
lean_ctor_set(v___x_2351_, 0, v___x_2353_);
v___x_2360_ = v___x_2351_;
goto v_reusejp_2359_;
}
else
{
lean_object* v_reuseFailAlloc_2361_; 
v_reuseFailAlloc_2361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2361_, 0, v___x_2353_);
v___x_2360_ = v_reuseFailAlloc_2361_;
goto v_reusejp_2359_;
}
v_reusejp_2359_:
{
v___y_2318_ = v___x_2360_;
goto v___jp_2317_;
}
}
}
}
else
{
lean_object* v___x_2348_; 
v___x_2348_ = lean_box(0);
v___y_2318_ = v___x_2348_;
goto v___jp_2317_;
}
}
v___jp_2307_:
{
lean_object* v___x_2311_; uint8_t v___x_2312_; lean_object* v___x_2313_; lean_object* v___x_2314_; 
v___x_2311_ = lean_unsigned_to_nat(0u);
v___x_2312_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve(v___y_2309_, v___y_2310_);
lean_dec_ref(v___y_2309_);
v___x_2313_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_2314_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2311_, v___x_2306_, v___x_2313_, v___y_2308_);
return v___x_2314_;
}
v___jp_2317_:
{
if (lean_obj_tag(v_pendingConsumer_2301_) == 1)
{
lean_dec(v_closedWaiter_2303_);
lean_dec(v_interestWaiter_2302_);
lean_dec(v_pendingProducer_2300_);
lean_dec_ref(v___f_2282_);
if (!lean_is_scalar(v___y_2318_))
{
lean_object* v_val_2328_; lean_object* v___x_2330_; uint8_t v_isShared_2331_; uint8_t v_isSharedCheck_2345_; 
lean_dec(v_ending_2281_);
v_val_2328_ = lean_ctor_get(v_pendingConsumer_2301_, 0);
v_isSharedCheck_2345_ = !lean_is_exclusive(v_pendingConsumer_2301_);
if (v_isSharedCheck_2345_ == 0)
{
v___x_2330_ = v_pendingConsumer_2301_;
v_isShared_2331_ = v_isSharedCheck_2345_;
goto v_resetjp_2329_;
}
else
{
lean_inc(v_val_2328_);
lean_dec(v_pendingConsumer_2301_);
v___x_2330_ = lean_box(0);
v_isShared_2331_ = v_isSharedCheck_2345_;
goto v_resetjp_2329_;
}
v_resetjp_2329_:
{
lean_object* v_val_2332_; lean_object* v___f_2333_; lean_object* v___x_2335_; 
v_val_2332_ = lean_ctor_get(v___y_2318_, 0);
lean_inc(v_val_2332_);
lean_inc(v_a_2283_);
lean_inc_ref(v___y_2318_);
v___f_2333_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__10___boxed), 7, 5);
lean_closure_set(v___f_2333_, 0, v___f_2316_);
lean_closure_set(v___f_2333_, 1, v___y_2318_);
lean_closure_set(v___f_2333_, 2, v_knownSize_2304_);
lean_closure_set(v___f_2333_, 3, v_a_2283_);
lean_closure_set(v___f_2333_, 4, v_val_2332_);
if (v_isShared_2298_ == 0)
{
lean_ctor_set(v___x_2297_, 0, v___y_2318_);
v___x_2335_ = v___x_2297_;
goto v_reusejp_2334_;
}
else
{
lean_object* v_reuseFailAlloc_2344_; 
v_reuseFailAlloc_2344_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2344_, 0, v___y_2318_);
v___x_2335_ = v_reuseFailAlloc_2344_;
goto v_reusejp_2334_;
}
v_reusejp_2334_:
{
lean_object* v___x_2336_; uint8_t v___x_2337_; lean_object* v___x_2338_; lean_object* v___x_2340_; 
v___x_2336_ = lean_unsigned_to_nat(0u);
v___x_2337_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve(v_val_2328_, v___x_2335_);
lean_dec(v_val_2328_);
v___x_2338_ = lean_box(v___x_2337_);
if (v_isShared_2331_ == 0)
{
lean_ctor_set(v___x_2330_, 0, v___x_2338_);
v___x_2340_ = v___x_2330_;
goto v_reusejp_2339_;
}
else
{
lean_object* v_reuseFailAlloc_2343_; 
v_reuseFailAlloc_2343_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2343_, 0, v___x_2338_);
v___x_2340_ = v_reuseFailAlloc_2343_;
goto v_reusejp_2339_;
}
v_reusejp_2339_:
{
lean_object* v___x_2341_; lean_object* v___x_2342_; 
v___x_2341_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2341_, 0, v___x_2340_);
v___x_2342_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2336_, v___x_2306_, v___x_2341_, v___f_2333_);
return v___x_2342_;
}
}
}
}
else
{
lean_object* v_val_2319_; lean_object* v___f_2320_; 
v_val_2319_ = lean_ctor_get(v_pendingConsumer_2301_, 0);
lean_inc(v_val_2319_);
lean_dec_ref_known(v_pendingConsumer_2301_, 1);
lean_inc(v_a_2283_);
v___f_2320_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__8___boxed), 6, 4);
lean_closure_set(v___f_2320_, 0, v___f_2316_);
lean_closure_set(v___f_2320_, 1, v___y_2318_);
lean_closure_set(v___f_2320_, 2, v_knownSize_2304_);
lean_closure_set(v___f_2320_, 3, v_a_2283_);
if (!lean_is_scalar(v_ending_2281_))
{
lean_object* v_err_2324_; lean_object* v___x_2326_; 
v_err_2324_ = lean_ctor_get(v_ending_2281_, 0);
lean_inc(v_err_2324_);
lean_dec_ref_known(v_ending_2281_, 1);
if (v_isShared_2298_ == 0)
{
lean_ctor_set_tag(v___x_2297_, 0);
lean_ctor_set(v___x_2297_, 0, v_err_2324_);
v___x_2326_ = v___x_2297_;
goto v_reusejp_2325_;
}
else
{
lean_object* v_reuseFailAlloc_2327_; 
v_reuseFailAlloc_2327_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2327_, 0, v_err_2324_);
v___x_2326_ = v_reuseFailAlloc_2327_;
goto v_reusejp_2325_;
}
v_reusejp_2325_:
{
v___y_2308_ = v___f_2320_;
v___y_2309_ = v_val_2319_;
v___y_2310_ = v___x_2326_;
goto v___jp_2307_;
}
}
else
{
lean_object* v___x_2322_; 
if (v_isShared_2298_ == 0)
{
lean_ctor_set(v___x_2297_, 0, v___y_2318_);
v___x_2322_ = v___x_2297_;
goto v_reusejp_2321_;
}
else
{
lean_object* v_reuseFailAlloc_2323_; 
v_reuseFailAlloc_2323_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2323_, 0, v___y_2318_);
v___x_2322_ = v_reuseFailAlloc_2323_;
goto v_reusejp_2321_;
}
v_reusejp_2321_:
{
v___y_2308_ = v___f_2320_;
v___y_2309_ = v_val_2319_;
v___y_2310_ = v___x_2322_;
goto v___jp_2307_;
}
}
}
}
else
{
lean_object* v___x_2346_; lean_object* v___x_2347_; 
lean_dec_ref(v___f_2316_);
lean_dec(v_pendingConsumer_2301_);
lean_del_object(v___x_2297_);
v___x_2346_ = lean_box(0);
v___x_2347_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__9(v_ending_2281_, v___x_2306_, v___f_2282_, v_pendingProducer_2300_, v_closedWaiter_2303_, v_interestWaiter_2302_, v___x_2346_, v___y_2318_, v_knownSize_2304_, v_a_2283_);
lean_dec(v_interestWaiter_2302_);
return v___x_2347_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__11___boxed(lean_object* v_ending_2366_, lean_object* v___f_2367_, lean_object* v_a_2368_, lean_object* v_x_2369_, lean_object* v___y_2370_){
_start:
{
lean_object* v_res_2371_; 
v_res_2371_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__11(v_ending_2366_, v___f_2367_, v_a_2368_, v_x_2369_);
lean_dec(v_a_2368_);
return v_res_2371_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3(lean_object* v_ending_2373_, lean_object* v_a_2374_){
_start:
{
lean_object* v___f_2376_; lean_object* v___f_2377_; lean_object* v___x_2378_; uint8_t v___x_2379_; lean_object* v___x_2380_; lean_object* v___x_2381_; lean_object* v___x_2382_; lean_object* v___x_2383_; 
v___f_2376_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___closed__0));
lean_inc(v_a_2374_);
v___f_2377_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__11___boxed), 5, 3);
lean_closure_set(v___f_2377_, 0, v_ending_2373_);
lean_closure_set(v___f_2377_, 1, v___f_2376_);
lean_closure_set(v___f_2377_, 2, v_a_2374_);
v___x_2378_ = lean_unsigned_to_nat(0u);
v___x_2379_ = 0;
v___x_2380_ = lean_st_ref_get(v_a_2374_);
v___x_2381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2381_, 0, v___x_2380_);
v___x_2382_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2382_, 0, v___x_2381_);
v___x_2383_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2378_, v___x_2379_, v___x_2382_, v___f_2377_);
return v___x_2383_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___boxed(lean_object* v_ending_2384_, lean_object* v_a_2385_, lean_object* v___y_2386_){
_start:
{
lean_object* v_res_2387_; 
v_res_2387_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3(v_ending_2384_, v_a_2385_);
lean_dec(v_a_2385_);
return v_res_2387_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__2(uint8_t v_closeAfterProducer_2388_, lean_object* v___f_2389_, lean_object* v___x_2390_, lean_object* v_a_2391_, uint8_t v___x_2392_, lean_object* v___f_2393_, lean_object* v_x_2394_){
_start:
{
if (lean_ptr_tag(v_x_2394_) == 0)
{
lean_object* v_a_2396_; lean_object* v___x_2398_; uint8_t v_isShared_2399_; uint8_t v_isSharedCheck_2404_; 
lean_dec_ref(v___f_2393_);
lean_dec_ref(v___f_2389_);
v_a_2396_ = lean_ctor_get(v_x_2394_, 0);
v_isSharedCheck_2404_ = !lean_is_exclusive(v_x_2394_);
if (v_isSharedCheck_2404_ == 0)
{
v___x_2398_ = v_x_2394_;
v_isShared_2399_ = v_isSharedCheck_2404_;
goto v_resetjp_2397_;
}
else
{
lean_inc(v_a_2396_);
lean_dec(v_x_2394_);
v___x_2398_ = lean_box(0);
v_isShared_2399_ = v_isSharedCheck_2404_;
goto v_resetjp_2397_;
}
v_resetjp_2397_:
{
lean_object* v___x_2401_; 
if (v_isShared_2399_ == 0)
{
v___x_2401_ = v___x_2398_;
goto v_reusejp_2400_;
}
else
{
lean_object* v_reuseFailAlloc_2403_; 
v_reuseFailAlloc_2403_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2403_, 0, v_a_2396_);
v___x_2401_ = v_reuseFailAlloc_2403_;
goto v_reusejp_2400_;
}
v_reusejp_2400_:
{
lean_object* v___x_2402_; 
v___x_2402_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2402_, 0, v___x_2401_);
return v___x_2402_;
}
}
}
else
{
lean_dec_ref_known(v_x_2394_, 1);
if (v_closeAfterProducer_2388_ == 0)
{
lean_object* v___x_2405_; 
lean_dec_ref(v___f_2393_);
lean_inc(v_a_2391_);
v___x_2405_ = lean_apply_3(v___f_2389_, v___x_2390_, v_a_2391_, lean_box(0));
return v___x_2405_;
}
else
{
lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; lean_object* v___x_2409_; 
lean_dec_ref(v___f_2389_);
v___x_2406_ = lean_box(0);
v___x_2407_ = lean_unsigned_to_nat(0u);
v___x_2408_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3(v___x_2406_, v_a_2391_);
v___x_2409_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2407_, v___x_2392_, v___x_2408_, v___f_2393_);
return v___x_2409_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__2___boxed(lean_object* v_closeAfterProducer_2410_, lean_object* v___f_2411_, lean_object* v___x_2412_, lean_object* v_a_2413_, lean_object* v___x_2414_, lean_object* v___f_2415_, lean_object* v_x_2416_, lean_object* v___y_2417_){
_start:
{
uint8_t v_closeAfterProducer_boxed_2418_; uint8_t v___x_8287__boxed_2419_; lean_object* v_res_2420_; 
v_closeAfterProducer_boxed_2418_ = lean_unbox(v_closeAfterProducer_2410_);
v___x_8287__boxed_2419_ = lean_unbox(v___x_2414_);
v_res_2420_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__2(v_closeAfterProducer_boxed_2418_, v___f_2411_, v___x_2412_, v_a_2413_, v___x_8287__boxed_2419_, v___f_2415_, v_x_2416_);
lean_dec(v_a_2413_);
return v_res_2420_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__3(uint8_t v_closeAfterProducer_2421_, lean_object* v___f_2422_, lean_object* v_a_2423_, uint8_t v___x_2424_, lean_object* v___f_2425_, lean_object* v_done_2426_, lean_object* v_x_2427_){
_start:
{
if (lean_ptr_tag(v_x_2427_) == 0)
{
lean_object* v_a_2429_; lean_object* v___x_2431_; uint8_t v_isShared_2432_; uint8_t v_isSharedCheck_2437_; 
lean_dec_ref(v___f_2425_);
lean_dec_ref(v___f_2422_);
v_a_2429_ = lean_ctor_get(v_x_2427_, 0);
v_isSharedCheck_2437_ = !lean_is_exclusive(v_x_2427_);
if (v_isSharedCheck_2437_ == 0)
{
v___x_2431_ = v_x_2427_;
v_isShared_2432_ = v_isSharedCheck_2437_;
goto v_resetjp_2430_;
}
else
{
lean_inc(v_a_2429_);
lean_dec(v_x_2427_);
v___x_2431_ = lean_box(0);
v_isShared_2432_ = v_isSharedCheck_2437_;
goto v_resetjp_2430_;
}
v_resetjp_2430_:
{
lean_object* v___x_2434_; 
if (v_isShared_2432_ == 0)
{
v___x_2434_ = v___x_2431_;
goto v_reusejp_2433_;
}
else
{
lean_object* v_reuseFailAlloc_2436_; 
v_reuseFailAlloc_2436_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2436_, 0, v_a_2429_);
v___x_2434_ = v_reuseFailAlloc_2436_;
goto v_reusejp_2433_;
}
v_reusejp_2433_:
{
lean_object* v___x_2435_; 
v___x_2435_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2435_, 0, v___x_2434_);
return v___x_2435_;
}
}
}
else
{
uint8_t v___x_2438_; lean_object* v___x_2439_; lean_object* v___x_2440_; lean_object* v___x_2441_; lean_object* v___f_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; 
lean_dec_ref_known(v_x_2427_, 1);
v___x_2438_ = 1;
v___x_2439_ = lean_box(0);
v___x_2440_ = lean_box(v_closeAfterProducer_2421_);
v___x_2441_ = lean_box(v___x_2424_);
lean_inc(v_a_2423_);
v___f_2442_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__2___boxed), 8, 6);
lean_closure_set(v___f_2442_, 0, v___x_2440_);
lean_closure_set(v___f_2442_, 1, v___f_2422_);
lean_closure_set(v___f_2442_, 2, v___x_2439_);
lean_closure_set(v___f_2442_, 3, v_a_2423_);
lean_closure_set(v___f_2442_, 4, v___x_2441_);
lean_closure_set(v___f_2442_, 5, v___f_2425_);
v___x_2443_ = lean_unsigned_to_nat(0u);
v___x_2444_ = lean_box(v___x_2438_);
v___x_2445_ = lean_io_promise_resolve(v___x_2444_, v_done_2426_);
v___x_2446_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_2447_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2443_, v___x_2424_, v___x_2446_, v___f_2442_);
return v___x_2447_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__3___boxed(lean_object* v_closeAfterProducer_2448_, lean_object* v___f_2449_, lean_object* v_a_2450_, lean_object* v___x_2451_, lean_object* v___f_2452_, lean_object* v_done_2453_, lean_object* v_x_2454_, lean_object* v___y_2455_){
_start:
{
uint8_t v_closeAfterProducer_boxed_2456_; uint8_t v___x_8336__boxed_2457_; lean_object* v_res_2458_; 
v_closeAfterProducer_boxed_2456_ = lean_unbox(v_closeAfterProducer_2448_);
v___x_8336__boxed_2457_ = lean_unbox(v___x_2451_);
v_res_2458_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__3(v_closeAfterProducer_boxed_2456_, v___f_2449_, v_a_2450_, v___x_8336__boxed_2457_, v___f_2452_, v_done_2453_, v_x_2454_);
lean_dec(v_done_2453_);
lean_dec(v_a_2450_);
return v_res_2458_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__0(lean_object* v_chunk_2459_, lean_object* v_____r_2460_, lean_object* v___y_2461_){
_start:
{
lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; 
v___x_2463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2463_, 0, v_chunk_2459_);
v___x_2464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2464_, 0, v___x_2463_);
v___x_2465_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2465_, 0, v___x_2464_);
return v___x_2465_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__0___boxed(lean_object* v_chunk_2466_, lean_object* v_____r_2467_, lean_object* v___y_2468_, lean_object* v___y_2469_){
_start:
{
lean_object* v_res_2470_; 
v_res_2470_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__0(v_chunk_2466_, v_____r_2467_, v___y_2468_);
lean_dec(v___y_2468_);
return v_res_2470_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4(lean_object* v_a_2473_, lean_object* v_x_2474_){
_start:
{
if (lean_ptr_tag(v_x_2474_) == 0)
{
lean_object* v_a_2476_; lean_object* v___x_2478_; uint8_t v_isShared_2479_; uint8_t v_isSharedCheck_2484_; 
v_a_2476_ = lean_ctor_get(v_x_2474_, 0);
v_isSharedCheck_2484_ = !lean_is_exclusive(v_x_2474_);
if (v_isSharedCheck_2484_ == 0)
{
v___x_2478_ = v_x_2474_;
v_isShared_2479_ = v_isSharedCheck_2484_;
goto v_resetjp_2477_;
}
else
{
lean_inc(v_a_2476_);
lean_dec(v_x_2474_);
v___x_2478_ = lean_box(0);
v_isShared_2479_ = v_isSharedCheck_2484_;
goto v_resetjp_2477_;
}
v_resetjp_2477_:
{
lean_object* v___x_2481_; 
if (v_isShared_2479_ == 0)
{
v___x_2481_ = v___x_2478_;
goto v_reusejp_2480_;
}
else
{
lean_object* v_reuseFailAlloc_2483_; 
v_reuseFailAlloc_2483_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2483_, 0, v_a_2476_);
v___x_2481_ = v_reuseFailAlloc_2483_;
goto v_reusejp_2480_;
}
v_reusejp_2480_:
{
lean_object* v___x_2482_; 
v___x_2482_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2482_, 0, v___x_2481_);
return v___x_2482_;
}
}
}
else
{
lean_object* v_a_2485_; lean_object* v_pendingProducer_2486_; 
v_a_2485_ = lean_ctor_get(v_x_2474_, 0);
lean_inc(v_a_2485_);
lean_dec_ref_known(v_x_2474_, 1);
v_pendingProducer_2486_ = lean_ctor_get(v_a_2485_, 0);
if (lean_obj_tag(v_pendingProducer_2486_) == 1)
{
lean_object* v_val_2487_; lean_object* v_pendingConsumer_2488_; lean_object* v_interestWaiter_2489_; lean_object* v_closedWaiter_2490_; lean_object* v_ended_2491_; lean_object* v_knownSize_2492_; lean_object* v_pendingIncomplete_2493_; uint8_t v_closeAfterProducer_2494_; lean_object* v___x_2496_; uint8_t v_isShared_2497_; uint8_t v_isSharedCheck_2515_; 
v_val_2487_ = lean_ctor_get(v_pendingProducer_2486_, 0);
lean_inc(v_val_2487_);
v_pendingConsumer_2488_ = lean_ctor_get(v_a_2485_, 1);
v_interestWaiter_2489_ = lean_ctor_get(v_a_2485_, 2);
v_closedWaiter_2490_ = lean_ctor_get(v_a_2485_, 3);
v_ended_2491_ = lean_ctor_get(v_a_2485_, 4);
v_knownSize_2492_ = lean_ctor_get(v_a_2485_, 5);
v_pendingIncomplete_2493_ = lean_ctor_get(v_a_2485_, 6);
v_closeAfterProducer_2494_ = lean_ctor_get_uint8(v_a_2485_, sizeof(void*)*7);
v_isSharedCheck_2515_ = !lean_is_exclusive(v_a_2485_);
if (v_isSharedCheck_2515_ == 0)
{
lean_object* v_unused_2516_; 
v_unused_2516_ = lean_ctor_get(v_a_2485_, 0);
lean_dec(v_unused_2516_);
v___x_2496_ = v_a_2485_;
v_isShared_2497_ = v_isSharedCheck_2515_;
goto v_resetjp_2495_;
}
else
{
lean_inc(v_pendingIncomplete_2493_);
lean_inc(v_knownSize_2492_);
lean_inc(v_ended_2491_);
lean_inc(v_closedWaiter_2490_);
lean_inc(v_interestWaiter_2489_);
lean_inc(v_pendingConsumer_2488_);
lean_dec(v_a_2485_);
v___x_2496_ = lean_box(0);
v_isShared_2497_ = v_isSharedCheck_2515_;
goto v_resetjp_2495_;
}
v_resetjp_2495_:
{
lean_object* v_chunk_2498_; lean_object* v_done_2499_; lean_object* v___x_2500_; lean_object* v___f_2501_; lean_object* v___f_2502_; lean_object* v___x_2503_; uint8_t v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___f_2507_; lean_object* v___x_2509_; 
v_chunk_2498_ = lean_ctor_get(v_val_2487_, 0);
lean_inc_ref_n(v_chunk_2498_, 2);
v_done_2499_ = lean_ctor_get(v_val_2487_, 1);
lean_inc(v_done_2499_);
lean_dec(v_val_2487_);
v___x_2500_ = lean_box(0);
v___f_2501_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2501_, 0, v_chunk_2498_);
lean_inc_n(v_a_2473_, 2);
lean_inc_ref(v___f_2501_);
v___f_2502_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2502_, 0, v___f_2501_);
lean_closure_set(v___f_2502_, 1, v_a_2473_);
v___x_2503_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize(v_knownSize_2492_, v_chunk_2498_);
lean_dec_ref(v_chunk_2498_);
v___x_2504_ = 0;
v___x_2505_ = lean_box(v_closeAfterProducer_2494_);
v___x_2506_ = lean_box(v___x_2504_);
v___f_2507_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__3___boxed), 8, 6);
lean_closure_set(v___f_2507_, 0, v___x_2505_);
lean_closure_set(v___f_2507_, 1, v___f_2501_);
lean_closure_set(v___f_2507_, 2, v_a_2473_);
lean_closure_set(v___f_2507_, 3, v___x_2506_);
lean_closure_set(v___f_2507_, 4, v___f_2502_);
lean_closure_set(v___f_2507_, 5, v_done_2499_);
if (v_isShared_2497_ == 0)
{
lean_ctor_set(v___x_2496_, 5, v___x_2503_);
lean_ctor_set(v___x_2496_, 0, v___x_2500_);
v___x_2509_ = v___x_2496_;
goto v_reusejp_2508_;
}
else
{
lean_object* v_reuseFailAlloc_2514_; 
v_reuseFailAlloc_2514_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2514_, 0, v___x_2500_);
lean_ctor_set(v_reuseFailAlloc_2514_, 1, v_pendingConsumer_2488_);
lean_ctor_set(v_reuseFailAlloc_2514_, 2, v_interestWaiter_2489_);
lean_ctor_set(v_reuseFailAlloc_2514_, 3, v_closedWaiter_2490_);
lean_ctor_set(v_reuseFailAlloc_2514_, 4, v_ended_2491_);
lean_ctor_set(v_reuseFailAlloc_2514_, 5, v___x_2503_);
lean_ctor_set(v_reuseFailAlloc_2514_, 6, v_pendingIncomplete_2493_);
v___x_2509_ = v_reuseFailAlloc_2514_;
goto v_reusejp_2508_;
}
v_reusejp_2508_:
{
lean_object* v___x_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; 
lean_ctor_set_uint8(v___x_2509_, sizeof(void*)*7, v___x_2504_);
v___x_2510_ = lean_unsigned_to_nat(0u);
v___x_2511_ = lean_st_ref_swap(v_a_2473_, v___x_2509_);
lean_dec(v___x_2511_);
v___x_2512_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_2513_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2510_, v___x_2504_, v___x_2512_, v___f_2507_);
return v___x_2513_;
}
}
}
else
{
lean_object* v___x_2517_; 
lean_dec(v_a_2485_);
v___x_2517_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4___closed__0));
return v___x_2517_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4___boxed(lean_object* v_a_2518_, lean_object* v_x_2519_, lean_object* v___y_2520_){
_start:
{
lean_object* v_res_2521_; 
v_res_2521_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4(v_a_2518_, v_x_2519_);
lean_dec(v_a_2518_);
return v_res_2521_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0(lean_object* v_a_2522_){
_start:
{
lean_object* v___f_2524_; lean_object* v___x_2525_; uint8_t v___x_2526_; lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; 
lean_inc(v_a_2522_);
v___f_2524_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4___boxed), 3, 1);
lean_closure_set(v___f_2524_, 0, v_a_2522_);
v___x_2525_ = lean_unsigned_to_nat(0u);
v___x_2526_ = 0;
v___x_2527_ = lean_st_ref_get(v_a_2522_);
v___x_2528_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2528_, 0, v___x_2527_);
v___x_2529_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2529_, 0, v___x_2528_);
v___x_2530_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2525_, v___x_2526_, v___x_2529_, v___f_2524_);
return v___x_2530_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___boxed(lean_object* v_a_2531_, lean_object* v___y_2532_){
_start:
{
lean_object* v_res_2533_; 
v_res_2533_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0(v_a_2531_);
lean_dec(v_a_2531_);
return v_res_2533_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0(lean_object* v_a_2535_){
_start:
{
lean_object* v___f_2537_; lean_object* v___f_2538_; lean_object* v___x_2539_; uint8_t v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; 
v___f_2537_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___closed__0));
lean_inc(v_a_2535_);
v___f_2538_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2538_, 0, v_a_2535_);
lean_closure_set(v___f_2538_, 1, v___f_2537_);
v___x_2539_ = lean_unsigned_to_nat(0u);
v___x_2540_ = 0;
v___x_2541_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0(v_a_2535_);
v___x_2542_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2539_, v___x_2540_, v___x_2541_, v___f_2538_);
return v___x_2542_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___boxed(lean_object* v_a_2543_, lean_object* v___y_2544_){
_start:
{
lean_object* v_res_2545_; 
v_res_2545_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0(v_a_2543_);
lean_dec(v_a_2543_);
return v_res_2545_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___lam__1(lean_object* v___y_2546_, lean_object* v___f_2547_, lean_object* v_x_2548_){
_start:
{
if (lean_ptr_tag(v_x_2548_) == 0)
{
lean_object* v_a_2550_; lean_object* v___x_2552_; uint8_t v_isShared_2553_; uint8_t v_isSharedCheck_2558_; 
lean_dec_ref(v___f_2547_);
v_a_2550_ = lean_ctor_get(v_x_2548_, 0);
v_isSharedCheck_2558_ = !lean_is_exclusive(v_x_2548_);
if (v_isSharedCheck_2558_ == 0)
{
v___x_2552_ = v_x_2548_;
v_isShared_2553_ = v_isSharedCheck_2558_;
goto v_resetjp_2551_;
}
else
{
lean_inc(v_a_2550_);
lean_dec(v_x_2548_);
v___x_2552_ = lean_box(0);
v_isShared_2553_ = v_isSharedCheck_2558_;
goto v_resetjp_2551_;
}
v_resetjp_2551_:
{
lean_object* v___x_2555_; 
if (v_isShared_2553_ == 0)
{
v___x_2555_ = v___x_2552_;
goto v_reusejp_2554_;
}
else
{
lean_object* v_reuseFailAlloc_2557_; 
v_reuseFailAlloc_2557_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2557_, 0, v_a_2550_);
v___x_2555_ = v_reuseFailAlloc_2557_;
goto v_reusejp_2554_;
}
v_reusejp_2554_:
{
lean_object* v___x_2556_; 
v___x_2556_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2556_, 0, v___x_2555_);
return v___x_2556_;
}
}
}
else
{
lean_object* v___x_2559_; uint8_t v___x_2560_; lean_object* v___x_2561_; lean_object* v___x_2562_; 
lean_dec_ref_known(v_x_2548_, 1);
v___x_2559_ = lean_unsigned_to_nat(0u);
v___x_2560_ = 0;
v___x_2561_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0(v___y_2546_);
v___x_2562_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2559_, v___x_2560_, v___x_2561_, v___f_2547_);
return v___x_2562_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___lam__1___boxed(lean_object* v___y_2563_, lean_object* v___f_2564_, lean_object* v_x_2565_, lean_object* v___y_2566_){
_start:
{
lean_object* v_res_2567_; 
v_res_2567_ = l_Std_Http_Body_Stream_tryRecv___lam__1(v___y_2563_, v___f_2564_, v_x_2565_);
lean_dec(v___y_2563_);
return v_res_2567_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___lam__2(lean_object* v___f_2568_, lean_object* v___y_2569_){
_start:
{
lean_object* v___f_2571_; lean_object* v___x_2572_; uint8_t v___x_2573_; lean_object* v___x_2574_; lean_object* v___x_2575_; 
lean_inc(v___y_2569_);
v___f_2571_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_tryRecv___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2571_, 0, v___y_2569_);
lean_closure_set(v___f_2571_, 1, v___f_2568_);
v___x_2572_ = lean_unsigned_to_nat(0u);
v___x_2573_ = 0;
v___x_2574_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_2569_);
v___x_2575_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2572_, v___x_2573_, v___x_2574_, v___f_2571_);
return v___x_2575_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___lam__2___boxed(lean_object* v___f_2576_, lean_object* v___y_2577_, lean_object* v___y_2578_){
_start:
{
lean_object* v_res_2579_; 
v_res_2579_ = l_Std_Http_Body_Stream_tryRecv___lam__2(v___f_2576_, v___y_2577_);
lean_dec(v___y_2577_);
return v_res_2579_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv(lean_object* v_stream_2583_){
_start:
{
lean_object* v___f_2585_; lean_object* v___x_2586_; 
v___f_2585_ = ((lean_object*)(l_Std_Http_Body_Stream_tryRecv___closed__1));
v___x_2586_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_2583_, v___f_2585_);
return v___x_2586_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___boxed(lean_object* v_stream_2587_, lean_object* v_a_2588_){
_start:
{
lean_object* v_res_2589_; 
v_res_2589_ = l_Std_Http_Body_Stream_tryRecv(v_stream_2587_);
return v_res_2589_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0___lam__0(lean_object* v_x_2590_){
_start:
{
uint8_t v___y_2593_; 
if (lean_ptr_tag(v_x_2590_) == 0)
{
lean_object* v_a_2597_; lean_object* v___x_2599_; uint8_t v_isShared_2600_; uint8_t v_isSharedCheck_2605_; 
v_a_2597_ = lean_ctor_get(v_x_2590_, 0);
v_isSharedCheck_2605_ = !lean_is_exclusive(v_x_2590_);
if (v_isSharedCheck_2605_ == 0)
{
v___x_2599_ = v_x_2590_;
v_isShared_2600_ = v_isSharedCheck_2605_;
goto v_resetjp_2598_;
}
else
{
lean_inc(v_a_2597_);
lean_dec(v_x_2590_);
v___x_2599_ = lean_box(0);
v_isShared_2600_ = v_isSharedCheck_2605_;
goto v_resetjp_2598_;
}
v_resetjp_2598_:
{
lean_object* v___x_2602_; 
if (v_isShared_2600_ == 0)
{
v___x_2602_ = v___x_2599_;
goto v_reusejp_2601_;
}
else
{
lean_object* v_reuseFailAlloc_2604_; 
v_reuseFailAlloc_2604_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2604_, 0, v_a_2597_);
v___x_2602_ = v_reuseFailAlloc_2604_;
goto v_reusejp_2601_;
}
v_reusejp_2601_:
{
lean_object* v___x_2603_; 
v___x_2603_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2603_, 0, v___x_2602_);
return v___x_2603_;
}
}
}
else
{
lean_object* v_a_2606_; lean_object* v_pendingProducer_2607_; 
v_a_2606_ = lean_ctor_get(v_x_2590_, 0);
lean_inc(v_a_2606_);
lean_dec_ref_known(v_x_2590_, 1);
v_pendingProducer_2607_ = lean_ctor_get(v_a_2606_, 0);
if (!lean_is_scalar(v_pendingProducer_2607_))
{
uint8_t v___x_2611_; 
lean_dec(v_a_2606_);
v___x_2611_ = 1;
v___y_2593_ = v___x_2611_;
goto v___jp_2592_;
}
else
{
lean_object* v_ended_2608_; 
v_ended_2608_ = lean_ctor_get(v_a_2606_, 4);
lean_inc(v_ended_2608_);
lean_dec(v_a_2606_);
if (!lean_is_scalar(v_ended_2608_))
{
uint8_t v___x_2610_; 
lean_dec_ref_known(v_ended_2608_, 1);
v___x_2610_ = 1;
v___y_2593_ = v___x_2610_;
goto v___jp_2592_;
}
else
{
uint8_t v___x_2609_; 
v___x_2609_ = 0;
v___y_2593_ = v___x_2609_;
goto v___jp_2592_;
}
}
}
v___jp_2592_:
{
lean_object* v___x_2594_; lean_object* v___x_2595_; lean_object* v___x_2596_; 
v___x_2594_ = lean_box(v___y_2593_);
v___x_2595_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2595_, 0, v___x_2594_);
v___x_2596_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2596_, 0, v___x_2595_);
return v___x_2596_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0___lam__0___boxed(lean_object* v_x_2612_, lean_object* v___y_2613_){
_start:
{
lean_object* v_res_2614_; 
v_res_2614_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0___lam__0(v_x_2612_);
return v_res_2614_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0(lean_object* v_a_2616_){
_start:
{
lean_object* v___f_2618_; lean_object* v___x_2619_; uint8_t v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; 
v___f_2618_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0___closed__0));
v___x_2619_ = lean_unsigned_to_nat(0u);
v___x_2620_ = 0;
v___x_2621_ = lean_st_ref_get(v_a_2616_);
v___x_2622_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2622_, 0, v___x_2621_);
v___x_2623_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2623_, 0, v___x_2622_);
v___x_2624_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2619_, v___x_2620_, v___x_2623_, v___f_2618_);
return v___x_2624_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0___boxed(lean_object* v_a_2625_, lean_object* v___y_2626_){
_start:
{
lean_object* v_res_2627_; 
v_res_2627_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0(v_a_2625_);
lean_dec(v_a_2625_);
return v_res_2627_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__0(lean_object* v_x_2628_){
_start:
{
if (lean_ptr_tag(v_x_2628_) == 0)
{
lean_object* v_a_2630_; lean_object* v___x_2632_; uint8_t v_isShared_2633_; uint8_t v_isSharedCheck_2638_; 
v_a_2630_ = lean_ctor_get(v_x_2628_, 0);
v_isSharedCheck_2638_ = !lean_is_exclusive(v_x_2628_);
if (v_isSharedCheck_2638_ == 0)
{
v___x_2632_ = v_x_2628_;
v_isShared_2633_ = v_isSharedCheck_2638_;
goto v_resetjp_2631_;
}
else
{
lean_inc(v_a_2630_);
lean_dec(v_x_2628_);
v___x_2632_ = lean_box(0);
v_isShared_2633_ = v_isSharedCheck_2638_;
goto v_resetjp_2631_;
}
v_resetjp_2631_:
{
lean_object* v___x_2635_; 
if (v_isShared_2633_ == 0)
{
v___x_2635_ = v___x_2632_;
goto v_reusejp_2634_;
}
else
{
lean_object* v_reuseFailAlloc_2637_; 
v_reuseFailAlloc_2637_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2637_, 0, v_a_2630_);
v___x_2635_ = v_reuseFailAlloc_2637_;
goto v_reusejp_2634_;
}
v_reusejp_2634_:
{
lean_object* v___x_2636_; 
v___x_2636_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2636_, 0, v___x_2635_);
return v___x_2636_;
}
}
}
else
{
lean_object* v_a_2639_; 
v_a_2639_ = lean_ctor_get(v_x_2628_, 0);
lean_inc(v_a_2639_);
lean_dec_ref_known(v_x_2628_, 1);
if (lean_obj_tag(v_a_2639_) == 0)
{
lean_object* v_a_2640_; lean_object* v___x_2642_; uint8_t v_isShared_2643_; uint8_t v_isSharedCheck_2648_; 
v_a_2640_ = lean_ctor_get(v_a_2639_, 0);
v_isSharedCheck_2648_ = !lean_is_exclusive(v_a_2639_);
if (v_isSharedCheck_2648_ == 0)
{
v___x_2642_ = v_a_2639_;
v_isShared_2643_ = v_isSharedCheck_2648_;
goto v_resetjp_2641_;
}
else
{
lean_inc(v_a_2640_);
lean_dec(v_a_2639_);
v___x_2642_ = lean_box(0);
v_isShared_2643_ = v_isSharedCheck_2648_;
goto v_resetjp_2641_;
}
v_resetjp_2641_:
{
lean_object* v___x_2645_; 
if (v_isShared_2643_ == 0)
{
v___x_2645_ = v___x_2642_;
goto v_reusejp_2644_;
}
else
{
lean_object* v_reuseFailAlloc_2647_; 
v_reuseFailAlloc_2647_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2647_, 0, v_a_2640_);
v___x_2645_ = v_reuseFailAlloc_2647_;
goto v_reusejp_2644_;
}
v_reusejp_2644_:
{
lean_object* v___x_2646_; 
v___x_2646_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2646_, 0, v___x_2645_);
return v___x_2646_;
}
}
}
else
{
lean_object* v_a_2649_; lean_object* v___x_2651_; uint8_t v_isShared_2652_; uint8_t v_isSharedCheck_2658_; 
v_a_2649_ = lean_ctor_get(v_a_2639_, 0);
v_isSharedCheck_2658_ = !lean_is_exclusive(v_a_2639_);
if (v_isSharedCheck_2658_ == 0)
{
v___x_2651_ = v_a_2639_;
v_isShared_2652_ = v_isSharedCheck_2658_;
goto v_resetjp_2650_;
}
else
{
lean_inc(v_a_2649_);
lean_dec(v_a_2639_);
v___x_2651_ = lean_box(0);
v_isShared_2652_ = v_isSharedCheck_2658_;
goto v_resetjp_2650_;
}
v_resetjp_2650_:
{
lean_object* v___x_2653_; lean_object* v___x_2655_; 
v___x_2653_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2653_, 0, v_a_2649_);
if (v_isShared_2652_ == 0)
{
lean_ctor_set(v___x_2651_, 0, v___x_2653_);
v___x_2655_ = v___x_2651_;
goto v_reusejp_2654_;
}
else
{
lean_object* v_reuseFailAlloc_2657_; 
v_reuseFailAlloc_2657_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2657_, 0, v___x_2653_);
v___x_2655_ = v_reuseFailAlloc_2657_;
goto v_reusejp_2654_;
}
v_reusejp_2654_:
{
lean_object* v___x_2656_; 
v___x_2656_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2656_, 0, v___x_2655_);
return v___x_2656_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__0___boxed(lean_object* v_x_2659_, lean_object* v___y_2660_){
_start:
{
lean_object* v_res_2661_; 
v_res_2661_ = l_Std_Http_Body_Stream_tryRecvBody___lam__0(v_x_2659_);
return v_res_2661_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__1(lean_object* v___y_2666_, lean_object* v___f_2667_, lean_object* v_x_2668_){
_start:
{
if (lean_ptr_tag(v_x_2668_) == 0)
{
lean_object* v_a_2670_; lean_object* v___x_2672_; uint8_t v_isShared_2673_; uint8_t v_isSharedCheck_2678_; 
lean_dec_ref(v___f_2667_);
v_a_2670_ = lean_ctor_get(v_x_2668_, 0);
v_isSharedCheck_2678_ = !lean_is_exclusive(v_x_2668_);
if (v_isSharedCheck_2678_ == 0)
{
v___x_2672_ = v_x_2668_;
v_isShared_2673_ = v_isSharedCheck_2678_;
goto v_resetjp_2671_;
}
else
{
lean_inc(v_a_2670_);
lean_dec(v_x_2668_);
v___x_2672_ = lean_box(0);
v_isShared_2673_ = v_isSharedCheck_2678_;
goto v_resetjp_2671_;
}
v_resetjp_2671_:
{
lean_object* v___x_2675_; 
if (v_isShared_2673_ == 0)
{
v___x_2675_ = v___x_2672_;
goto v_reusejp_2674_;
}
else
{
lean_object* v_reuseFailAlloc_2677_; 
v_reuseFailAlloc_2677_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2677_, 0, v_a_2670_);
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
else
{
lean_object* v_a_2679_; uint8_t v___x_2680_; 
v_a_2679_ = lean_ctor_get(v_x_2668_, 0);
lean_inc(v_a_2679_);
lean_dec_ref_known(v_x_2668_, 1);
v___x_2680_ = lean_unbox(v_a_2679_);
lean_dec(v_a_2679_);
if (v___x_2680_ == 0)
{
lean_object* v___x_2681_; 
lean_dec_ref(v___f_2667_);
v___x_2681_ = ((lean_object*)(l_Std_Http_Body_Stream_tryRecvBody___lam__1___closed__1));
return v___x_2681_;
}
else
{
lean_object* v___x_2682_; uint8_t v___x_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; 
v___x_2682_ = lean_unsigned_to_nat(0u);
v___x_2683_ = 0;
v___x_2684_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0(v___y_2666_);
v___x_2685_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2682_, v___x_2683_, v___x_2684_, v___f_2667_);
return v___x_2685_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__1___boxed(lean_object* v___y_2686_, lean_object* v___f_2687_, lean_object* v_x_2688_, lean_object* v___y_2689_){
_start:
{
lean_object* v_res_2690_; 
v_res_2690_ = l_Std_Http_Body_Stream_tryRecvBody___lam__1(v___y_2686_, v___f_2687_, v_x_2688_);
lean_dec(v___y_2686_);
return v_res_2690_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__2(lean_object* v___y_2691_, lean_object* v___f_2692_, lean_object* v_x_2693_){
_start:
{
if (lean_ptr_tag(v_x_2693_) == 0)
{
lean_object* v_a_2695_; lean_object* v___x_2697_; uint8_t v_isShared_2698_; uint8_t v_isSharedCheck_2703_; 
lean_dec_ref(v___f_2692_);
v_a_2695_ = lean_ctor_get(v_x_2693_, 0);
v_isSharedCheck_2703_ = !lean_is_exclusive(v_x_2693_);
if (v_isSharedCheck_2703_ == 0)
{
v___x_2697_ = v_x_2693_;
v_isShared_2698_ = v_isSharedCheck_2703_;
goto v_resetjp_2696_;
}
else
{
lean_inc(v_a_2695_);
lean_dec(v_x_2693_);
v___x_2697_ = lean_box(0);
v_isShared_2698_ = v_isSharedCheck_2703_;
goto v_resetjp_2696_;
}
v_resetjp_2696_:
{
lean_object* v___x_2700_; 
if (v_isShared_2698_ == 0)
{
v___x_2700_ = v___x_2697_;
goto v_reusejp_2699_;
}
else
{
lean_object* v_reuseFailAlloc_2702_; 
v_reuseFailAlloc_2702_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2702_, 0, v_a_2695_);
v___x_2700_ = v_reuseFailAlloc_2702_;
goto v_reusejp_2699_;
}
v_reusejp_2699_:
{
lean_object* v___x_2701_; 
v___x_2701_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2701_, 0, v___x_2700_);
return v___x_2701_;
}
}
}
else
{
lean_object* v___x_2704_; uint8_t v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2707_; 
lean_dec_ref_known(v_x_2693_, 1);
v___x_2704_ = lean_unsigned_to_nat(0u);
v___x_2705_ = 0;
v___x_2706_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0(v___y_2691_);
v___x_2707_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2704_, v___x_2705_, v___x_2706_, v___f_2692_);
return v___x_2707_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__2___boxed(lean_object* v___y_2708_, lean_object* v___f_2709_, lean_object* v_x_2710_, lean_object* v___y_2711_){
_start:
{
lean_object* v_res_2712_; 
v_res_2712_ = l_Std_Http_Body_Stream_tryRecvBody___lam__2(v___y_2708_, v___f_2709_, v_x_2710_);
lean_dec(v___y_2708_);
return v_res_2712_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__3(lean_object* v___f_2713_, lean_object* v___y_2714_){
_start:
{
lean_object* v___f_2716_; lean_object* v___f_2717_; lean_object* v___x_2718_; uint8_t v___x_2719_; lean_object* v___x_2720_; lean_object* v___x_2721_; 
lean_inc_n(v___y_2714_, 2);
v___f_2716_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_tryRecvBody___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2716_, 0, v___y_2714_);
lean_closure_set(v___f_2716_, 1, v___f_2713_);
v___f_2717_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_tryRecvBody___lam__2___boxed), 4, 2);
lean_closure_set(v___f_2717_, 0, v___y_2714_);
lean_closure_set(v___f_2717_, 1, v___f_2716_);
v___x_2718_ = lean_unsigned_to_nat(0u);
v___x_2719_ = 0;
v___x_2720_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_2714_);
v___x_2721_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2718_, v___x_2719_, v___x_2720_, v___f_2717_);
return v___x_2721_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__3___boxed(lean_object* v___f_2722_, lean_object* v___y_2723_, lean_object* v___y_2724_){
_start:
{
lean_object* v_res_2725_; 
v_res_2725_ = l_Std_Http_Body_Stream_tryRecvBody___lam__3(v___f_2722_, v___y_2723_);
lean_dec(v___y_2723_);
return v_res_2725_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody(lean_object* v_stream_2729_){
_start:
{
lean_object* v___f_2731_; lean_object* v___x_2732_; 
v___f_2731_ = ((lean_object*)(l_Std_Http_Body_Stream_tryRecvBody___closed__1));
v___x_2732_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_2729_, v___f_2731_);
return v___x_2732_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___boxed(lean_object* v_stream_2733_, lean_object* v_a_2734_){
_start:
{
lean_object* v_res_2735_; 
v_res_2735_ = l_Std_Http_Body_Stream_tryRecvBody(v_stream_2733_);
return v_res_2735_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__0(lean_object* v_a_2736_){
_start:
{
lean_object* v___x_2738_; lean_object* v_pendingProducer_2739_; lean_object* v_pendingConsumer_2740_; lean_object* v_interestWaiter_2741_; lean_object* v_closedWaiter_2742_; lean_object* v_ended_2743_; lean_object* v_knownSize_2744_; lean_object* v_pendingIncomplete_2745_; uint8_t v_closeAfterProducer_2746_; lean_object* v___x_2748_; uint8_t v_isShared_2749_; uint8_t v_isSharedCheck_2783_; 
v___x_2738_ = lean_st_ref_get(v_a_2736_);
v_pendingProducer_2739_ = lean_ctor_get(v___x_2738_, 0);
v_pendingConsumer_2740_ = lean_ctor_get(v___x_2738_, 1);
v_interestWaiter_2741_ = lean_ctor_get(v___x_2738_, 2);
v_closedWaiter_2742_ = lean_ctor_get(v___x_2738_, 3);
v_ended_2743_ = lean_ctor_get(v___x_2738_, 4);
v_knownSize_2744_ = lean_ctor_get(v___x_2738_, 5);
v_pendingIncomplete_2745_ = lean_ctor_get(v___x_2738_, 6);
v_closeAfterProducer_2746_ = lean_ctor_get_uint8(v___x_2738_, sizeof(void*)*7);
v_isSharedCheck_2783_ = !lean_is_exclusive(v___x_2738_);
if (v_isSharedCheck_2783_ == 0)
{
v___x_2748_ = v___x_2738_;
v_isShared_2749_ = v_isSharedCheck_2783_;
goto v_resetjp_2747_;
}
else
{
lean_inc(v_pendingIncomplete_2745_);
lean_inc(v_knownSize_2744_);
lean_inc(v_ended_2743_);
lean_inc(v_closedWaiter_2742_);
lean_inc(v_interestWaiter_2741_);
lean_inc(v_pendingConsumer_2740_);
lean_inc(v_pendingProducer_2739_);
lean_dec(v___x_2738_);
v___x_2748_ = lean_box(0);
v_isShared_2749_ = v_isSharedCheck_2783_;
goto v_resetjp_2747_;
}
v_resetjp_2747_:
{
lean_object* v___y_2751_; lean_object* v___y_2752_; lean_object* v_closedWaiter_2753_; lean_object* v___y_2754_; lean_object* v___y_2761_; lean_object* v_interestWaiter_2762_; lean_object* v___y_2763_; lean_object* v_pendingConsumer_2770_; lean_object* v___y_2771_; 
if (lean_obj_tag(v_pendingConsumer_2740_) == 1)
{
lean_object* v_val_2777_; 
v_val_2777_ = lean_ctor_get(v_pendingConsumer_2740_, 0);
if (lean_obj_tag(v_val_2777_) == 1)
{
lean_object* v_finished_2778_; lean_object* v_finished_2779_; lean_object* v___x_2780_; uint8_t v___x_2781_; 
v_finished_2778_ = lean_ctor_get(v_val_2777_, 0);
v_finished_2779_ = lean_ctor_get(v_finished_2778_, 0);
v___x_2780_ = lean_st_ref_get(v_finished_2779_);
v___x_2781_ = lean_unbox(v___x_2780_);
lean_dec(v___x_2780_);
if (v___x_2781_ == 0)
{
v_pendingConsumer_2770_ = v_pendingConsumer_2740_;
v___y_2771_ = v_a_2736_;
goto v___jp_2769_;
}
else
{
lean_object* v___x_2782_; 
lean_dec_ref_known(v_pendingConsumer_2740_, 1);
v___x_2782_ = lean_box(0);
v_pendingConsumer_2770_ = v___x_2782_;
v___y_2771_ = v_a_2736_;
goto v___jp_2769_;
}
}
else
{
v_pendingConsumer_2770_ = v_pendingConsumer_2740_;
v___y_2771_ = v_a_2736_;
goto v___jp_2769_;
}
}
else
{
v_pendingConsumer_2770_ = v_pendingConsumer_2740_;
v___y_2771_ = v_a_2736_;
goto v___jp_2769_;
}
v___jp_2750_:
{
lean_object* v___x_2756_; 
if (v_isShared_2749_ == 0)
{
lean_ctor_set(v___x_2748_, 3, v_closedWaiter_2753_);
lean_ctor_set(v___x_2748_, 2, v___y_2751_);
lean_ctor_set(v___x_2748_, 1, v___y_2752_);
v___x_2756_ = v___x_2748_;
goto v_reusejp_2755_;
}
else
{
lean_object* v_reuseFailAlloc_2759_; 
v_reuseFailAlloc_2759_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2759_, 0, v_pendingProducer_2739_);
lean_ctor_set(v_reuseFailAlloc_2759_, 1, v___y_2752_);
lean_ctor_set(v_reuseFailAlloc_2759_, 2, v___y_2751_);
lean_ctor_set(v_reuseFailAlloc_2759_, 3, v_closedWaiter_2753_);
lean_ctor_set(v_reuseFailAlloc_2759_, 4, v_ended_2743_);
lean_ctor_set(v_reuseFailAlloc_2759_, 5, v_knownSize_2744_);
lean_ctor_set(v_reuseFailAlloc_2759_, 6, v_pendingIncomplete_2745_);
lean_ctor_set_uint8(v_reuseFailAlloc_2759_, sizeof(void*)*7, v_closeAfterProducer_2746_);
v___x_2756_ = v_reuseFailAlloc_2759_;
goto v_reusejp_2755_;
}
v_reusejp_2755_:
{
lean_object* v___x_2757_; lean_object* v___x_2758_; 
v___x_2757_ = lean_box(0);
v___x_2758_ = lean_st_ref_swap(v___y_2754_, v___x_2756_);
lean_dec(v___x_2758_);
return v___x_2757_;
}
}
v___jp_2760_:
{
if (!lean_is_scalar(v_closedWaiter_2742_))
{
lean_object* v_val_2764_; lean_object* v_finished_2765_; lean_object* v___x_2766_; uint8_t v___x_2767_; 
v_val_2764_ = lean_ctor_get(v_closedWaiter_2742_, 0);
v_finished_2765_ = lean_ctor_get(v_val_2764_, 0);
v___x_2766_ = lean_st_ref_get(v_finished_2765_);
v___x_2767_ = lean_unbox(v___x_2766_);
lean_dec(v___x_2766_);
if (v___x_2767_ == 0)
{
v___y_2751_ = v_interestWaiter_2762_;
v___y_2752_ = v___y_2761_;
v_closedWaiter_2753_ = v_closedWaiter_2742_;
v___y_2754_ = v___y_2763_;
goto v___jp_2750_;
}
else
{
lean_object* v___x_2768_; 
lean_dec_ref_known(v_closedWaiter_2742_, 1);
v___x_2768_ = lean_box(0);
v___y_2751_ = v_interestWaiter_2762_;
v___y_2752_ = v___y_2761_;
v_closedWaiter_2753_ = v___x_2768_;
v___y_2754_ = v___y_2763_;
goto v___jp_2750_;
}
}
else
{
v___y_2751_ = v_interestWaiter_2762_;
v___y_2752_ = v___y_2761_;
v_closedWaiter_2753_ = v_closedWaiter_2742_;
v___y_2754_ = v___y_2763_;
goto v___jp_2750_;
}
}
v___jp_2769_:
{
if (!lean_is_scalar(v_interestWaiter_2741_))
{
lean_object* v_val_2772_; lean_object* v_finished_2773_; lean_object* v___x_2774_; uint8_t v___x_2775_; 
v_val_2772_ = lean_ctor_get(v_interestWaiter_2741_, 0);
v_finished_2773_ = lean_ctor_get(v_val_2772_, 0);
v___x_2774_ = lean_st_ref_get(v_finished_2773_);
v___x_2775_ = lean_unbox(v___x_2774_);
lean_dec(v___x_2774_);
if (v___x_2775_ == 0)
{
v___y_2761_ = v_pendingConsumer_2770_;
v_interestWaiter_2762_ = v_interestWaiter_2741_;
v___y_2763_ = v___y_2771_;
goto v___jp_2760_;
}
else
{
lean_object* v___x_2776_; 
lean_dec_ref_known(v_interestWaiter_2741_, 1);
v___x_2776_ = lean_box(0);
v___y_2761_ = v_pendingConsumer_2770_;
v_interestWaiter_2762_ = v___x_2776_;
v___y_2763_ = v___y_2771_;
goto v___jp_2760_;
}
}
else
{
v___y_2761_ = v_pendingConsumer_2770_;
v_interestWaiter_2762_ = v_interestWaiter_2741_;
v___y_2763_ = v___y_2771_;
goto v___jp_2760_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__0___boxed(lean_object* v_a_2784_, lean_object* v___y_2785_){
_start:
{
lean_object* v_res_2786_; 
v_res_2786_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__0(v_a_2784_);
lean_dec(v_a_2784_);
return v_res_2786_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__2(lean_object* v_a_2787_){
_start:
{
lean_object* v___x_2789_; lean_object* v_interestWaiter_2790_; 
v___x_2789_ = lean_st_ref_get(v_a_2787_);
v_interestWaiter_2790_ = lean_ctor_get(v___x_2789_, 2);
lean_inc(v_interestWaiter_2790_);
if (lean_obj_tag(v_interestWaiter_2790_) == 1)
{
lean_object* v_pendingProducer_2791_; lean_object* v_pendingConsumer_2792_; lean_object* v_closedWaiter_2793_; lean_object* v_ended_2794_; lean_object* v_knownSize_2795_; lean_object* v_pendingIncomplete_2796_; uint8_t v_closeAfterProducer_2797_; lean_object* v___x_2799_; uint8_t v_isShared_2800_; uint8_t v_isSharedCheck_2810_; 
v_pendingProducer_2791_ = lean_ctor_get(v___x_2789_, 0);
v_pendingConsumer_2792_ = lean_ctor_get(v___x_2789_, 1);
v_closedWaiter_2793_ = lean_ctor_get(v___x_2789_, 3);
v_ended_2794_ = lean_ctor_get(v___x_2789_, 4);
v_knownSize_2795_ = lean_ctor_get(v___x_2789_, 5);
v_pendingIncomplete_2796_ = lean_ctor_get(v___x_2789_, 6);
v_closeAfterProducer_2797_ = lean_ctor_get_uint8(v___x_2789_, sizeof(void*)*7);
v_isSharedCheck_2810_ = !lean_is_exclusive(v___x_2789_);
if (v_isSharedCheck_2810_ == 0)
{
lean_object* v_unused_2811_; 
v_unused_2811_ = lean_ctor_get(v___x_2789_, 2);
lean_dec(v_unused_2811_);
v___x_2799_ = v___x_2789_;
v_isShared_2800_ = v_isSharedCheck_2810_;
goto v_resetjp_2798_;
}
else
{
lean_inc(v_pendingIncomplete_2796_);
lean_inc(v_knownSize_2795_);
lean_inc(v_ended_2794_);
lean_inc(v_closedWaiter_2793_);
lean_inc(v_pendingConsumer_2792_);
lean_inc(v_pendingProducer_2791_);
lean_dec(v___x_2789_);
v___x_2799_ = lean_box(0);
v_isShared_2800_ = v_isSharedCheck_2810_;
goto v_resetjp_2798_;
}
v_resetjp_2798_:
{
lean_object* v_val_2801_; uint8_t v___x_2802_; uint8_t v___x_2803_; lean_object* v___x_2804_; lean_object* v___x_2806_; 
v_val_2801_ = lean_ctor_get(v_interestWaiter_2790_, 0);
lean_inc(v_val_2801_);
lean_dec_ref_known(v_interestWaiter_2790_, 1);
v___x_2802_ = 1;
v___x_2803_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_resolveInterestWaiter(v_val_2801_, v___x_2802_);
lean_dec(v_val_2801_);
v___x_2804_ = lean_box(0);
if (v_isShared_2800_ == 0)
{
lean_ctor_set(v___x_2799_, 2, v___x_2804_);
v___x_2806_ = v___x_2799_;
goto v_reusejp_2805_;
}
else
{
lean_object* v_reuseFailAlloc_2809_; 
v_reuseFailAlloc_2809_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2809_, 0, v_pendingProducer_2791_);
lean_ctor_set(v_reuseFailAlloc_2809_, 1, v_pendingConsumer_2792_);
lean_ctor_set(v_reuseFailAlloc_2809_, 2, v___x_2804_);
lean_ctor_set(v_reuseFailAlloc_2809_, 3, v_closedWaiter_2793_);
lean_ctor_set(v_reuseFailAlloc_2809_, 4, v_ended_2794_);
lean_ctor_set(v_reuseFailAlloc_2809_, 5, v_knownSize_2795_);
lean_ctor_set(v_reuseFailAlloc_2809_, 6, v_pendingIncomplete_2796_);
lean_ctor_set_uint8(v_reuseFailAlloc_2809_, sizeof(void*)*7, v_closeAfterProducer_2797_);
v___x_2806_ = v_reuseFailAlloc_2809_;
goto v_reusejp_2805_;
}
v_reusejp_2805_:
{
lean_object* v___x_2807_; lean_object* v___x_2808_; 
v___x_2807_ = lean_box(0);
v___x_2808_ = lean_st_ref_swap(v_a_2787_, v___x_2806_);
lean_dec(v___x_2808_);
return v___x_2807_;
}
}
}
else
{
lean_object* v___x_2812_; 
lean_dec(v_interestWaiter_2790_);
lean_dec(v___x_2789_);
v___x_2812_ = lean_box(0);
return v___x_2812_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__2___boxed(lean_object* v_a_2813_, lean_object* v___y_2814_){
_start:
{
lean_object* v_res_2815_; 
v_res_2815_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__2(v_a_2813_);
lean_dec(v_a_2813_);
return v_res_2815_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3___redArg(lean_object* v_mutex_2816_, lean_object* v_k_2817_){
_start:
{
lean_object* v_ref_2819_; lean_object* v_mutex_2820_; lean_object* v___x_2821_; lean_object* v___x_2822_; lean_object* v___x_2823_; 
v_ref_2819_ = lean_ctor_get(v_mutex_2816_, 0);
lean_inc(v_ref_2819_);
v_mutex_2820_ = lean_ctor_get(v_mutex_2816_, 1);
lean_inc(v_mutex_2820_);
lean_dec_ref(v_mutex_2816_);
v___x_2821_ = lean_io_basemutex_lock(v_mutex_2820_);
v___x_2822_ = lean_apply_2(v_k_2817_, v_ref_2819_, lean_box(0));
v___x_2823_ = lean_io_basemutex_unlock(v_mutex_2820_);
lean_dec(v_mutex_2820_);
return v___x_2822_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3___redArg___boxed(lean_object* v_mutex_2824_, lean_object* v_k_2825_, lean_object* v___y_2826_){
_start:
{
lean_object* v_res_2827_; 
v_res_2827_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3___redArg(v_mutex_2824_, v_k_2825_);
return v_res_2827_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3(lean_object* v_00_u03b1_2828_, lean_object* v_00_u03b2_2829_, lean_object* v_mutex_2830_, lean_object* v_k_2831_){
_start:
{
lean_object* v___x_2833_; 
v___x_2833_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3___redArg(v_mutex_2830_, v_k_2831_);
return v___x_2833_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3___boxed(lean_object* v_00_u03b1_2834_, lean_object* v_00_u03b2_2835_, lean_object* v_mutex_2836_, lean_object* v_k_2837_, lean_object* v___y_2838_){
_start:
{
lean_object* v_res_2839_; 
v_res_2839_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3(v_00_u03b1_2834_, v_00_u03b2_2835_, v_mutex_2836_, v_k_2837_);
return v_res_2839_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__0(lean_object* v_x_2845_){
_start:
{
if (!lean_is_scalar(v_x_2845_))
{
lean_object* v_val_2847_; 
v_val_2847_ = lean_ctor_get(v_x_2845_, 0);
lean_inc(v_val_2847_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v_val_2847_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v_val_2847_);
lean_dec_ref(v_val_2847_);
return _res;
}
else
{
lean_object* v___x_2846_; 
v___x_2846_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__0___closed__2));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2846_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2846_);
lean_dec_ref(v___x_2846_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__0___boxed(lean_object* v_x_2848_){
_start:
{
lean_object* v_res_2849_; 
{
struct lean_results_1 _res = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__0(v_x_2848_);
v_res_2849_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2849_, 0, _res.v0);
}
lean_dec(v_x_2848_);
return v_res_2849_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1___lam__0(lean_object* v___x_2850_, lean_object* v___y_2851_){
_start:
{
return v___x_2850_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1___lam__0___boxed(lean_object* v___x_2853_, lean_object* v___y_2854_, lean_object* v___y_2855_){
_start:
{
lean_object* v_res_2856_; 
v_res_2856_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1___lam__0(v___x_2853_, v___y_2854_);
lean_dec(v___y_2854_);
return v_res_2856_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1_spec__4(lean_object* v_w_2857_, lean_object* v_lose_2858_, lean_object* v___y_2859_){
_start:
{
lean_object* v_finished_2861_; lean_object* v_promise_2862_; lean_object* v___x_2863_; uint8_t v___y_2865_; uint8_t v___x_2872_; 
v_finished_2861_ = lean_ctor_get(v_w_2857_, 0);
v_promise_2862_ = lean_ctor_get(v_w_2857_, 1);
v___x_2863_ = lean_st_ref_take(v_finished_2861_);
v___x_2872_ = lean_unbox(v___x_2863_);
lean_dec(v___x_2863_);
if (v___x_2872_ == 0)
{
uint8_t v___x_2873_; 
v___x_2873_ = 1;
v___y_2865_ = v___x_2873_;
goto v___jp_2864_;
}
else
{
uint8_t v___x_2874_; 
v___x_2874_ = 0;
v___y_2865_ = v___x_2874_;
goto v___jp_2864_;
}
v___jp_2864_:
{
uint8_t v___x_2866_; lean_object* v___x_2867_; lean_object* v___x_2868_; 
v___x_2866_ = 1;
v___x_2867_ = lean_box(v___x_2866_);
v___x_2868_ = lean_st_ref_put(v_finished_2861_, v___x_2867_);
if (v___y_2865_ == 0)
{
lean_object* v___x_2869_; 
lean_inc(v___y_2859_);
v___x_2869_ = lean_apply_2(v_lose_2858_, v___y_2859_, lean_box(0));
return v___x_2869_;
}
else
{
lean_object* v___x_2870_; lean_object* v___x_2871_; 
lean_dec_ref(v_lose_2858_);
v___x_2870_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__0));
v___x_2871_ = lean_io_promise_resolve(v___x_2870_, v_promise_2862_);
return v___x_2871_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1_spec__4___boxed(lean_object* v_w_2875_, lean_object* v_lose_2876_, lean_object* v___y_2877_, lean_object* v___y_2878_){
_start:
{
lean_object* v_res_2879_; 
v_res_2879_ = l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1_spec__4(v_w_2875_, v_lose_2876_, v___y_2877_);
lean_dec(v___y_2877_);
lean_dec_ref(v_w_2875_);
return v_res_2879_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1(lean_object* v_ending_2882_, lean_object* v_a_2883_){
_start:
{
lean_object* v___x_2885_; lean_object* v_ended_2886_; 
v___x_2885_ = lean_st_ref_get(v_a_2883_);
v_ended_2886_ = lean_ctor_get(v___x_2885_, 4);
if (!lean_is_scalar(v_ended_2886_))
{
lean_object* v___x_3000_; 
lean_dec(v___x_2885_);
lean_dec(v_ending_2882_);
v___x_3000_ = lean_box(0);
return v___x_3000_;
}
else
{
lean_object* v_pendingProducer_2887_; lean_object* v_pendingConsumer_2888_; lean_object* v_interestWaiter_2889_; lean_object* v_closedWaiter_2890_; lean_object* v_knownSize_2891_; lean_object* v_pendingIncomplete_2892_; lean_object* v___x_2894_; uint8_t v_isShared_2895_; uint8_t v_isSharedCheck_2998_; 
v_pendingProducer_2887_ = lean_ctor_get(v___x_2885_, 0);
v_pendingConsumer_2888_ = lean_ctor_get(v___x_2885_, 1);
v_interestWaiter_2889_ = lean_ctor_get(v___x_2885_, 2);
v_closedWaiter_2890_ = lean_ctor_get(v___x_2885_, 3);
v_knownSize_2891_ = lean_ctor_get(v___x_2885_, 5);
v_pendingIncomplete_2892_ = lean_ctor_get(v___x_2885_, 6);
v_isSharedCheck_2998_ = !lean_is_exclusive(v___x_2885_);
if (v_isSharedCheck_2998_ == 0)
{
lean_object* v_unused_2999_; 
v_unused_2999_ = lean_ctor_get(v___x_2885_, 4);
lean_dec(v_unused_2999_);
v___x_2894_ = v___x_2885_;
v_isShared_2895_ = v_isSharedCheck_2998_;
goto v_resetjp_2893_;
}
else
{
lean_inc(v_pendingIncomplete_2892_);
lean_inc(v_knownSize_2891_);
lean_inc(v_closedWaiter_2890_);
lean_inc(v_interestWaiter_2889_);
lean_inc(v_pendingConsumer_2888_);
lean_inc(v_pendingProducer_2887_);
lean_dec(v___x_2885_);
v___x_2894_ = lean_box(0);
v_isShared_2895_ = v_isSharedCheck_2998_;
goto v_resetjp_2893_;
}
v_resetjp_2893_:
{
uint8_t v___x_2896_; lean_object* v___y_2898_; lean_object* v___y_2899_; lean_object* v___y_2900_; lean_object* v___y_2926_; lean_object* v___y_2927_; lean_object* v___y_2928_; lean_object* v___y_2934_; lean_object* v___y_2935_; lean_object* v___y_2936_; lean_object* v_leftover_2941_; lean_object* v_knownSize_2942_; lean_object* v___y_2943_; lean_object* v___y_2947_; lean_object* v___y_2948_; lean_object* v___y_2949_; lean_object* v___y_2952_; 
v___x_2896_ = 0;
if (!lean_is_scalar(v_pendingProducer_2887_))
{
lean_object* v___x_2997_; 
lean_dec(v_pendingIncomplete_2892_);
v___x_2997_ = lean_box(0);
v___y_2952_ = v___x_2997_;
goto v___jp_2951_;
}
else
{
if (!lean_is_scalar(v_pendingIncomplete_2892_))
{
lean_object* v_val_2983_; lean_object* v___x_2985_; uint8_t v_isShared_2986_; uint8_t v_isSharedCheck_2996_; 
v_val_2983_ = lean_ctor_get(v_pendingIncomplete_2892_, 0);
v_isSharedCheck_2996_ = !lean_is_exclusive(v_pendingIncomplete_2892_);
if (v_isSharedCheck_2996_ == 0)
{
v___x_2985_ = v_pendingIncomplete_2892_;
v_isShared_2986_ = v_isSharedCheck_2996_;
goto v_resetjp_2984_;
}
else
{
lean_inc(v_val_2983_);
lean_dec(v_pendingIncomplete_2892_);
v___x_2985_ = lean_box(0);
v_isShared_2986_ = v_isSharedCheck_2996_;
goto v_resetjp_2984_;
}
v_resetjp_2984_:
{
lean_object* v___x_2987_; lean_object* v_data_2988_; lean_object* v___x_2989_; lean_object* v___x_2990_; uint8_t v___x_2991_; 
v___x_2987_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Incomplete_toChunk(v_val_2983_);
v_data_2988_ = lean_ctor_get(v___x_2987_, 0);
v___x_2989_ = lean_unsigned_to_nat(0u);
v___x_2990_ = lean_byte_array_size(v_data_2988_);
v___x_2991_ = lean_nat_dec_lt(v___x_2989_, v___x_2990_);
if (v___x_2991_ == 0)
{
lean_object* v___x_2992_; 
lean_dec_ref(v___x_2987_);
lean_del_object(v___x_2985_);
v___x_2992_ = lean_box(0);
v___y_2952_ = v___x_2992_;
goto v___jp_2951_;
}
else
{
lean_object* v___x_2994_; 
if (v_isShared_2986_ == 0)
{
lean_ctor_set(v___x_2985_, 0, v___x_2987_);
v___x_2994_ = v___x_2985_;
goto v_reusejp_2993_;
}
else
{
lean_object* v_reuseFailAlloc_2995_; 
v_reuseFailAlloc_2995_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2995_, 0, v___x_2987_);
v___x_2994_ = v_reuseFailAlloc_2995_;
goto v_reusejp_2993_;
}
v_reusejp_2993_:
{
v___y_2952_ = v___x_2994_;
goto v___jp_2951_;
}
}
}
}
else
{
lean_object* v___x_2982_; 
v___x_2982_ = lean_box(0);
v___y_2952_ = v___x_2982_;
goto v___jp_2951_;
}
}
v___jp_2897_:
{
if (!lean_is_scalar(v___y_2899_))
{
lean_object* v_val_2908_; lean_object* v___x_2910_; uint8_t v_isShared_2911_; uint8_t v_isSharedCheck_2924_; 
v_val_2908_ = lean_ctor_get(v___y_2899_, 0);
v_isSharedCheck_2924_ = !lean_is_exclusive(v___y_2899_);
if (v_isSharedCheck_2924_ == 0)
{
v___x_2910_ = v___y_2899_;
v_isShared_2911_ = v_isSharedCheck_2924_;
goto v_resetjp_2909_;
}
else
{
lean_inc(v_val_2908_);
lean_dec(v___y_2899_);
v___x_2910_ = lean_box(0);
v_isShared_2911_ = v_isSharedCheck_2924_;
goto v_resetjp_2909_;
}
v_resetjp_2909_:
{
lean_object* v___x_2912_; lean_object* v___x_2913_; lean_object* v___x_2915_; 
v___x_2912_ = lean_io_promise_new();
v___x_2913_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2913_, 0, v_val_2908_);
lean_ctor_set(v___x_2913_, 1, v___x_2912_);
if (v_isShared_2911_ == 0)
{
lean_ctor_set(v___x_2910_, 0, v___x_2913_);
v___x_2915_ = v___x_2910_;
goto v_reusejp_2914_;
}
else
{
lean_object* v_reuseFailAlloc_2923_; 
v_reuseFailAlloc_2923_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2923_, 0, v___x_2913_);
v___x_2915_ = v_reuseFailAlloc_2923_;
goto v_reusejp_2914_;
}
v_reusejp_2914_:
{
lean_object* v___x_2916_; lean_object* v___x_2917_; lean_object* v___x_2919_; 
v___x_2916_ = lean_box(0);
v___x_2917_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2917_, 0, v_ending_2882_);
if (v_isShared_2895_ == 0)
{
lean_ctor_set(v___x_2894_, 6, v___x_2916_);
lean_ctor_set(v___x_2894_, 5, v___y_2898_);
lean_ctor_set(v___x_2894_, 4, v___x_2917_);
lean_ctor_set(v___x_2894_, 3, v___x_2916_);
lean_ctor_set(v___x_2894_, 2, v___x_2916_);
lean_ctor_set(v___x_2894_, 1, v___x_2916_);
lean_ctor_set(v___x_2894_, 0, v___x_2915_);
v___x_2919_ = v___x_2894_;
goto v_reusejp_2918_;
}
else
{
lean_object* v_reuseFailAlloc_2922_; 
v_reuseFailAlloc_2922_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2922_, 0, v___x_2915_);
lean_ctor_set(v_reuseFailAlloc_2922_, 1, v___x_2916_);
lean_ctor_set(v_reuseFailAlloc_2922_, 2, v___x_2916_);
lean_ctor_set(v_reuseFailAlloc_2922_, 3, v___x_2916_);
lean_ctor_set(v_reuseFailAlloc_2922_, 4, v___x_2917_);
lean_ctor_set(v_reuseFailAlloc_2922_, 5, v___y_2898_);
lean_ctor_set(v_reuseFailAlloc_2922_, 6, v___x_2916_);
v___x_2919_ = v_reuseFailAlloc_2922_;
goto v_reusejp_2918_;
}
v_reusejp_2918_:
{
lean_object* v___x_2920_; lean_object* v___x_2921_; 
lean_ctor_set_uint8(v___x_2919_, sizeof(void*)*7, v___x_2896_);
v___x_2920_ = lean_box(0);
v___x_2921_ = lean_st_ref_swap(v___y_2900_, v___x_2919_);
lean_dec(v___x_2921_);
return v___x_2920_;
}
}
}
}
else
{
lean_object* v___x_2901_; lean_object* v___x_2902_; lean_object* v___x_2904_; 
v___x_2901_ = lean_box(0);
v___x_2902_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2902_, 0, v_ending_2882_);
if (v_isShared_2895_ == 0)
{
lean_ctor_set(v___x_2894_, 6, v___x_2901_);
lean_ctor_set(v___x_2894_, 5, v___y_2898_);
lean_ctor_set(v___x_2894_, 4, v___x_2902_);
lean_ctor_set(v___x_2894_, 3, v___x_2901_);
lean_ctor_set(v___x_2894_, 2, v___x_2901_);
lean_ctor_set(v___x_2894_, 1, v___x_2901_);
lean_ctor_set(v___x_2894_, 0, v___x_2901_);
v___x_2904_ = v___x_2894_;
goto v_reusejp_2903_;
}
else
{
lean_object* v_reuseFailAlloc_2907_; 
v_reuseFailAlloc_2907_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2907_, 0, v___x_2901_);
lean_ctor_set(v_reuseFailAlloc_2907_, 1, v___x_2901_);
lean_ctor_set(v_reuseFailAlloc_2907_, 2, v___x_2901_);
lean_ctor_set(v_reuseFailAlloc_2907_, 3, v___x_2901_);
lean_ctor_set(v_reuseFailAlloc_2907_, 4, v___x_2902_);
lean_ctor_set(v_reuseFailAlloc_2907_, 5, v___y_2898_);
lean_ctor_set(v_reuseFailAlloc_2907_, 6, v___x_2901_);
v___x_2904_ = v_reuseFailAlloc_2907_;
goto v_reusejp_2903_;
}
v_reusejp_2903_:
{
lean_object* v___x_2905_; lean_object* v___x_2906_; 
lean_ctor_set_uint8(v___x_2904_, sizeof(void*)*7, v___x_2896_);
v___x_2905_ = lean_box(0);
v___x_2906_ = lean_st_ref_swap(v___y_2900_, v___x_2904_);
lean_dec(v___x_2906_);
return v___x_2905_;
}
}
}
v___jp_2925_:
{
if (lean_obj_tag(v_pendingProducer_2887_) == 1)
{
lean_object* v_val_2929_; lean_object* v_done_2930_; lean_object* v___x_2931_; lean_object* v___x_2932_; 
v_val_2929_ = lean_ctor_get(v_pendingProducer_2887_, 0);
lean_inc(v_val_2929_);
lean_dec_ref_known(v_pendingProducer_2887_, 1);
v_done_2930_ = lean_ctor_get(v_val_2929_, 1);
lean_inc(v_done_2930_);
lean_dec(v_val_2929_);
v___x_2931_ = lean_box(v___x_2896_);
v___x_2932_ = lean_io_promise_resolve(v___x_2931_, v_done_2930_);
lean_dec(v_done_2930_);
v___y_2898_ = v___y_2926_;
v___y_2899_ = v___y_2927_;
v___y_2900_ = v___y_2928_;
goto v___jp_2897_;
}
else
{
lean_dec(v_pendingProducer_2887_);
v___y_2898_ = v___y_2926_;
v___y_2899_ = v___y_2927_;
v___y_2900_ = v___y_2928_;
goto v___jp_2897_;
}
}
v___jp_2933_:
{
if (lean_obj_tag(v_closedWaiter_2890_) == 1)
{
lean_object* v_val_2937_; lean_object* v___f_2938_; lean_object* v___x_2939_; 
v_val_2937_ = lean_ctor_get(v_closedWaiter_2890_, 0);
lean_inc(v_val_2937_);
lean_dec_ref_known(v_closedWaiter_2890_, 1);
v___f_2938_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1___closed__0));
v___x_2939_ = l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1_spec__4(v_val_2937_, v___f_2938_, v___y_2936_);
lean_dec(v_val_2937_);
v___y_2926_ = v___y_2934_;
v___y_2927_ = v___y_2935_;
v___y_2928_ = v___y_2936_;
goto v___jp_2925_;
}
else
{
lean_dec(v_closedWaiter_2890_);
v___y_2926_ = v___y_2934_;
v___y_2927_ = v___y_2935_;
v___y_2928_ = v___y_2936_;
goto v___jp_2925_;
}
}
v___jp_2940_:
{
if (lean_obj_tag(v_interestWaiter_2889_) == 1)
{
lean_object* v_val_2944_; uint8_t v___x_2945_; 
v_val_2944_ = lean_ctor_get(v_interestWaiter_2889_, 0);
lean_inc(v_val_2944_);
lean_dec_ref_known(v_interestWaiter_2889_, 1);
v___x_2945_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_resolveInterestWaiter(v_val_2944_, v___x_2896_);
lean_dec(v_val_2944_);
v___y_2934_ = v_knownSize_2942_;
v___y_2935_ = v_leftover_2941_;
v___y_2936_ = v___y_2943_;
goto v___jp_2933_;
}
else
{
lean_dec(v_interestWaiter_2889_);
v___y_2934_ = v_knownSize_2942_;
v___y_2935_ = v_leftover_2941_;
v___y_2936_ = v___y_2943_;
goto v___jp_2933_;
}
}
v___jp_2946_:
{
uint8_t v___x_2950_; 
v___x_2950_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve(v___y_2948_, v___y_2949_);
lean_dec_ref(v___y_2948_);
v_leftover_2941_ = v___y_2947_;
v_knownSize_2942_ = v_knownSize_2891_;
v___y_2943_ = v_a_2883_;
goto v___jp_2940_;
}
v___jp_2951_:
{
if (lean_obj_tag(v_pendingConsumer_2888_) == 1)
{
if (!lean_is_scalar(v___y_2952_))
{
lean_object* v_val_2970_; lean_object* v___x_2972_; uint8_t v_isShared_2973_; uint8_t v_isSharedCheck_2981_; 
v_val_2970_ = lean_ctor_get(v_pendingConsumer_2888_, 0);
v_isSharedCheck_2981_ = !lean_is_exclusive(v_pendingConsumer_2888_);
if (v_isSharedCheck_2981_ == 0)
{
v___x_2972_ = v_pendingConsumer_2888_;
v_isShared_2973_ = v_isSharedCheck_2981_;
goto v_resetjp_2971_;
}
else
{
lean_inc(v_val_2970_);
lean_dec(v_pendingConsumer_2888_);
v___x_2972_ = lean_box(0);
v_isShared_2973_ = v_isSharedCheck_2981_;
goto v_resetjp_2971_;
}
v_resetjp_2971_:
{
lean_object* v_val_2974_; lean_object* v___x_2976_; 
v_val_2974_ = lean_ctor_get(v___y_2952_, 0);
lean_inc_ref(v___y_2952_);
if (v_isShared_2973_ == 0)
{
lean_ctor_set(v___x_2972_, 0, v___y_2952_);
v___x_2976_ = v___x_2972_;
goto v_reusejp_2975_;
}
else
{
lean_object* v_reuseFailAlloc_2980_; 
v_reuseFailAlloc_2980_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2980_, 0, v___y_2952_);
v___x_2976_ = v_reuseFailAlloc_2980_;
goto v_reusejp_2975_;
}
v_reusejp_2975_:
{
uint8_t v___x_2977_; 
v___x_2977_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve(v_val_2970_, v___x_2976_);
lean_dec(v_val_2970_);
if (v___x_2977_ == 0)
{
v_leftover_2941_ = v___y_2952_;
v_knownSize_2942_ = v_knownSize_2891_;
v___y_2943_ = v_a_2883_;
goto v___jp_2940_;
}
else
{
lean_object* v___x_2978_; lean_object* v___x_2979_; 
lean_inc(v_val_2974_);
lean_dec_ref_known(v___y_2952_, 1);
v___x_2978_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize(v_knownSize_2891_, v_val_2974_);
lean_dec(v_val_2974_);
v___x_2979_ = lean_box(0);
v_leftover_2941_ = v___x_2979_;
v_knownSize_2942_ = v___x_2978_;
v___y_2943_ = v_a_2883_;
goto v___jp_2940_;
}
}
}
}
else
{
if (!lean_is_scalar(v_ending_2882_))
{
lean_object* v_val_2961_; lean_object* v___x_2963_; uint8_t v_isShared_2964_; uint8_t v_isSharedCheck_2969_; 
v_val_2961_ = lean_ctor_get(v_pendingConsumer_2888_, 0);
v_isSharedCheck_2969_ = !lean_is_exclusive(v_pendingConsumer_2888_);
if (v_isSharedCheck_2969_ == 0)
{
v___x_2963_ = v_pendingConsumer_2888_;
v_isShared_2964_ = v_isSharedCheck_2969_;
goto v_resetjp_2962_;
}
else
{
lean_inc(v_val_2961_);
lean_dec(v_pendingConsumer_2888_);
v___x_2963_ = lean_box(0);
v_isShared_2964_ = v_isSharedCheck_2969_;
goto v_resetjp_2962_;
}
v_resetjp_2962_:
{
lean_object* v_err_2965_; lean_object* v___x_2967_; 
v_err_2965_ = lean_ctor_get(v_ending_2882_, 0);
lean_inc(v_err_2965_);
if (v_isShared_2964_ == 0)
{
lean_ctor_set_tag(v___x_2963_, 0);
lean_ctor_set(v___x_2963_, 0, v_err_2965_);
v___x_2967_ = v___x_2963_;
goto v_reusejp_2966_;
}
else
{
lean_object* v_reuseFailAlloc_2968_; 
v_reuseFailAlloc_2968_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2968_, 0, v_err_2965_);
v___x_2967_ = v_reuseFailAlloc_2968_;
goto v_reusejp_2966_;
}
v_reusejp_2966_:
{
v___y_2947_ = v___y_2952_;
v___y_2948_ = v_val_2961_;
v___y_2949_ = v___x_2967_;
goto v___jp_2946_;
}
}
}
else
{
lean_object* v_val_2953_; lean_object* v___x_2955_; uint8_t v_isShared_2956_; uint8_t v_isSharedCheck_2960_; 
v_val_2953_ = lean_ctor_get(v_pendingConsumer_2888_, 0);
v_isSharedCheck_2960_ = !lean_is_exclusive(v_pendingConsumer_2888_);
if (v_isSharedCheck_2960_ == 0)
{
v___x_2955_ = v_pendingConsumer_2888_;
v_isShared_2956_ = v_isSharedCheck_2960_;
goto v_resetjp_2954_;
}
else
{
lean_inc(v_val_2953_);
lean_dec(v_pendingConsumer_2888_);
v___x_2955_ = lean_box(0);
v_isShared_2956_ = v_isSharedCheck_2960_;
goto v_resetjp_2954_;
}
v_resetjp_2954_:
{
lean_object* v___x_2958_; 
if (v_isShared_2956_ == 0)
{
lean_ctor_set(v___x_2955_, 0, v___y_2952_);
v___x_2958_ = v___x_2955_;
goto v_reusejp_2957_;
}
else
{
lean_object* v_reuseFailAlloc_2959_; 
v_reuseFailAlloc_2959_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2959_, 0, v___y_2952_);
v___x_2958_ = v_reuseFailAlloc_2959_;
goto v_reusejp_2957_;
}
v_reusejp_2957_:
{
v___y_2947_ = v___y_2952_;
v___y_2948_ = v_val_2953_;
v___y_2949_ = v___x_2958_;
goto v___jp_2946_;
}
}
}
}
}
else
{
lean_dec(v_pendingConsumer_2888_);
v_leftover_2941_ = v___y_2952_;
v_knownSize_2942_ = v_knownSize_2891_;
v___y_2943_ = v_a_2883_;
goto v___jp_2940_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1___boxed(lean_object* v_ending_3001_, lean_object* v_a_3002_, lean_object* v___y_3003_){
_start:
{
lean_object* v_res_3004_; 
v_res_3004_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1(v_ending_3001_, v_a_3002_);
lean_dec(v_a_3002_);
return v_res_3004_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1(lean_object* v_a_3005_){
_start:
{
lean_object* v___x_3007_; lean_object* v_pendingProducer_3008_; 
v___x_3007_ = lean_st_ref_get(v_a_3005_);
v_pendingProducer_3008_ = lean_ctor_get(v___x_3007_, 0);
lean_inc(v_pendingProducer_3008_);
if (lean_obj_tag(v_pendingProducer_3008_) == 1)
{
lean_object* v_val_3009_; lean_object* v___x_3011_; uint8_t v_isShared_3012_; uint8_t v_isSharedCheck_3043_; 
v_val_3009_ = lean_ctor_get(v_pendingProducer_3008_, 0);
v_isSharedCheck_3043_ = !lean_is_exclusive(v_pendingProducer_3008_);
if (v_isSharedCheck_3043_ == 0)
{
v___x_3011_ = v_pendingProducer_3008_;
v_isShared_3012_ = v_isSharedCheck_3043_;
goto v_resetjp_3010_;
}
else
{
lean_inc(v_val_3009_);
lean_dec(v_pendingProducer_3008_);
v___x_3011_ = lean_box(0);
v_isShared_3012_ = v_isSharedCheck_3043_;
goto v_resetjp_3010_;
}
v_resetjp_3010_:
{
lean_object* v_pendingConsumer_3013_; lean_object* v_interestWaiter_3014_; lean_object* v_closedWaiter_3015_; lean_object* v_ended_3016_; lean_object* v_knownSize_3017_; lean_object* v_pendingIncomplete_3018_; uint8_t v_closeAfterProducer_3019_; lean_object* v___x_3021_; uint8_t v_isShared_3022_; uint8_t v_isSharedCheck_3041_; 
v_pendingConsumer_3013_ = lean_ctor_get(v___x_3007_, 1);
v_interestWaiter_3014_ = lean_ctor_get(v___x_3007_, 2);
v_closedWaiter_3015_ = lean_ctor_get(v___x_3007_, 3);
v_ended_3016_ = lean_ctor_get(v___x_3007_, 4);
v_knownSize_3017_ = lean_ctor_get(v___x_3007_, 5);
v_pendingIncomplete_3018_ = lean_ctor_get(v___x_3007_, 6);
v_closeAfterProducer_3019_ = lean_ctor_get_uint8(v___x_3007_, sizeof(void*)*7);
v_isSharedCheck_3041_ = !lean_is_exclusive(v___x_3007_);
if (v_isSharedCheck_3041_ == 0)
{
lean_object* v_unused_3042_; 
v_unused_3042_ = lean_ctor_get(v___x_3007_, 0);
lean_dec(v_unused_3042_);
v___x_3021_ = v___x_3007_;
v_isShared_3022_ = v_isSharedCheck_3041_;
goto v_resetjp_3020_;
}
else
{
lean_inc(v_pendingIncomplete_3018_);
lean_inc(v_knownSize_3017_);
lean_inc(v_ended_3016_);
lean_inc(v_closedWaiter_3015_);
lean_inc(v_interestWaiter_3014_);
lean_inc(v_pendingConsumer_3013_);
lean_dec(v___x_3007_);
v___x_3021_ = lean_box(0);
v_isShared_3022_ = v_isSharedCheck_3041_;
goto v_resetjp_3020_;
}
v_resetjp_3020_:
{
lean_object* v_chunk_3023_; lean_object* v_done_3024_; lean_object* v___x_3029_; lean_object* v___x_3030_; uint8_t v___x_3031_; lean_object* v___x_3033_; 
v_chunk_3023_ = lean_ctor_get(v_val_3009_, 0);
lean_inc_ref(v_chunk_3023_);
v_done_3024_ = lean_ctor_get(v_val_3009_, 1);
lean_inc(v_done_3024_);
lean_dec(v_val_3009_);
v___x_3029_ = lean_box(0);
v___x_3030_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize(v_knownSize_3017_, v_chunk_3023_);
v___x_3031_ = 0;
if (v_isShared_3022_ == 0)
{
lean_ctor_set(v___x_3021_, 5, v___x_3030_);
lean_ctor_set(v___x_3021_, 0, v___x_3029_);
v___x_3033_ = v___x_3021_;
goto v_reusejp_3032_;
}
else
{
lean_object* v_reuseFailAlloc_3040_; 
v_reuseFailAlloc_3040_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_3040_, 0, v___x_3029_);
lean_ctor_set(v_reuseFailAlloc_3040_, 1, v_pendingConsumer_3013_);
lean_ctor_set(v_reuseFailAlloc_3040_, 2, v_interestWaiter_3014_);
lean_ctor_set(v_reuseFailAlloc_3040_, 3, v_closedWaiter_3015_);
lean_ctor_set(v_reuseFailAlloc_3040_, 4, v_ended_3016_);
lean_ctor_set(v_reuseFailAlloc_3040_, 5, v___x_3030_);
lean_ctor_set(v_reuseFailAlloc_3040_, 6, v_pendingIncomplete_3018_);
v___x_3033_ = v_reuseFailAlloc_3040_;
goto v_reusejp_3032_;
}
v___jp_3025_:
{
lean_object* v___x_3027_; 
if (v_isShared_3012_ == 0)
{
lean_ctor_set(v___x_3011_, 0, v_chunk_3023_);
v___x_3027_ = v___x_3011_;
goto v_reusejp_3026_;
}
else
{
lean_object* v_reuseFailAlloc_3028_; 
v_reuseFailAlloc_3028_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3028_, 0, v_chunk_3023_);
v___x_3027_ = v_reuseFailAlloc_3028_;
goto v_reusejp_3026_;
}
v_reusejp_3026_:
{
return v___x_3027_;
}
}
v_reusejp_3032_:
{
lean_object* v___x_3034_; uint8_t v___x_3035_; lean_object* v___x_3036_; lean_object* v___x_3037_; 
lean_ctor_set_uint8(v___x_3033_, sizeof(void*)*7, v___x_3031_);
v___x_3034_ = lean_st_ref_swap(v_a_3005_, v___x_3033_);
lean_dec(v___x_3034_);
v___x_3035_ = 1;
v___x_3036_ = lean_box(v___x_3035_);
v___x_3037_ = lean_io_promise_resolve(v___x_3036_, v_done_3024_);
lean_dec(v_done_3024_);
if (v_closeAfterProducer_3019_ == 0)
{
goto v___jp_3025_;
}
else
{
lean_object* v___x_3038_; lean_object* v___x_3039_; 
v___x_3038_ = lean_box(0);
v___x_3039_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1(v___x_3038_, v_a_3005_);
goto v___jp_3025_;
}
}
}
}
}
else
{
lean_object* v___x_3044_; 
lean_dec(v_pendingProducer_3008_);
lean_dec(v___x_3007_);
v___x_3044_ = lean_box(0);
return v___x_3044_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1___boxed(lean_object* v_a_3045_, lean_object* v___y_3046_){
_start:
{
lean_object* v_res_3047_; 
v_res_3047_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1(v_a_3045_);
lean_dec(v_a_3045_);
return v_res_3047_;
}
}
static lean_object* _init_l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__3(void){
_start:
{
lean_object* v___x_3053_; lean_object* v___x_3054_; 
v___x_3053_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__2));
v___x_3054_ = lean_task_pure(v___x_3053_);
return v___x_3054_;
}
}
static lean_object* _init_l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__4(void){
_start:
{
lean_object* v___x_3055_; lean_object* v___x_3056_; 
v___x_3055_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___lam__0___closed__0));
v___x_3056_ = lean_task_pure(v___x_3055_);
return v___x_3056_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1(lean_object* v___f_3057_, lean_object* v___y_3058_){
_start:
{
lean_object* v___x_3060_; lean_object* v___x_3061_; 
v___x_3060_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__0(v___y_3058_);
v___x_3061_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1(v___y_3058_);
if (lean_obj_tag(v___x_3061_) == 1)
{
lean_object* v___x_3062_; lean_object* v___x_3063_; 
lean_dec_ref(v___f_3057_);
v___x_3062_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3062_, 0, v___x_3061_);
v___x_3063_ = lean_task_pure(v___x_3062_);
return v___x_3063_;
}
else
{
lean_object* v___x_3064_; lean_object* v_ended_3065_; 
lean_dec(v___x_3061_);
v___x_3064_ = lean_st_ref_get(v___y_3058_);
v_ended_3065_ = lean_ctor_get(v___x_3064_, 4);
lean_inc(v_ended_3065_);
if (!lean_is_scalar(v_ended_3065_))
{
lean_object* v_val_3092_; 
lean_dec(v___x_3064_);
lean_dec_ref(v___f_3057_);
v_val_3092_ = lean_ctor_get(v_ended_3065_, 0);
lean_inc(v_val_3092_);
lean_dec_ref_known(v_ended_3065_, 1);
if (!lean_is_scalar(v_val_3092_))
{
lean_object* v_err_3094_; lean_object* v___x_3096_; uint8_t v_isShared_3097_; uint8_t v_isSharedCheck_3102_; 
v_err_3094_ = lean_ctor_get(v_val_3092_, 0);
v_isSharedCheck_3102_ = !lean_is_exclusive(v_val_3092_);
if (v_isSharedCheck_3102_ == 0)
{
v___x_3096_ = v_val_3092_;
v_isShared_3097_ = v_isSharedCheck_3102_;
goto v_resetjp_3095_;
}
else
{
lean_inc(v_err_3094_);
lean_dec(v_val_3092_);
v___x_3096_ = lean_box(0);
v_isShared_3097_ = v_isSharedCheck_3102_;
goto v_resetjp_3095_;
}
v_resetjp_3095_:
{
lean_object* v___x_3099_; 
if (v_isShared_3097_ == 0)
{
lean_ctor_set_tag(v___x_3096_, 0);
v___x_3099_ = v___x_3096_;
goto v_reusejp_3098_;
}
else
{
lean_object* v_reuseFailAlloc_3101_; 
v_reuseFailAlloc_3101_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3101_, 0, v_err_3094_);
v___x_3099_ = v_reuseFailAlloc_3101_;
goto v_reusejp_3098_;
}
v_reusejp_3098_:
{
lean_object* v___x_3100_; 
v___x_3100_ = lean_task_pure(v___x_3099_);
return v___x_3100_;
}
}
}
else
{
lean_object* v___x_3093_; 
v___x_3093_ = lean_obj_once(&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__4, &l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__4_once, _init_l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__4);
return v___x_3093_;
}
}
else
{
lean_object* v_pendingConsumer_3066_; 
v_pendingConsumer_3066_ = lean_ctor_get(v___x_3064_, 1);
if (!lean_is_scalar(v_pendingConsumer_3066_))
{
lean_object* v___x_3091_; 
lean_dec(v___x_3064_);
lean_dec_ref(v___f_3057_);
v___x_3091_ = lean_obj_once(&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__3, &l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__3_once, _init_l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__3);
return v___x_3091_;
}
else
{
lean_object* v_pendingProducer_3067_; lean_object* v_interestWaiter_3068_; lean_object* v_closedWaiter_3069_; lean_object* v_knownSize_3070_; lean_object* v_pendingIncomplete_3071_; uint8_t v_closeAfterProducer_3072_; lean_object* v___x_3074_; uint8_t v_isShared_3075_; uint8_t v_isSharedCheck_3088_; 
v_pendingProducer_3067_ = lean_ctor_get(v___x_3064_, 0);
v_interestWaiter_3068_ = lean_ctor_get(v___x_3064_, 2);
v_closedWaiter_3069_ = lean_ctor_get(v___x_3064_, 3);
v_knownSize_3070_ = lean_ctor_get(v___x_3064_, 5);
v_pendingIncomplete_3071_ = lean_ctor_get(v___x_3064_, 6);
v_closeAfterProducer_3072_ = lean_ctor_get_uint8(v___x_3064_, sizeof(void*)*7);
v_isSharedCheck_3088_ = !lean_is_exclusive(v___x_3064_);
if (v_isSharedCheck_3088_ == 0)
{
lean_object* v_unused_3089_; lean_object* v_unused_3090_; 
v_unused_3089_ = lean_ctor_get(v___x_3064_, 4);
lean_dec(v_unused_3089_);
v_unused_3090_ = lean_ctor_get(v___x_3064_, 1);
lean_dec(v_unused_3090_);
v___x_3074_ = v___x_3064_;
v_isShared_3075_ = v_isSharedCheck_3088_;
goto v_resetjp_3073_;
}
else
{
lean_inc(v_pendingIncomplete_3071_);
lean_inc(v_knownSize_3070_);
lean_inc(v_closedWaiter_3069_);
lean_inc(v_interestWaiter_3068_);
lean_inc(v_pendingProducer_3067_);
lean_dec(v___x_3064_);
v___x_3074_ = lean_box(0);
v_isShared_3075_ = v_isSharedCheck_3088_;
goto v_resetjp_3073_;
}
v_resetjp_3073_:
{
uint8_t v___x_3076_; lean_object* v___x_3077_; lean_object* v___x_3078_; lean_object* v___x_3079_; lean_object* v___x_3081_; 
v___x_3076_ = 1;
v___x_3077_ = lean_io_promise_new();
lean_inc(v___x_3077_);
v___x_3078_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3078_, 0, v___x_3077_);
v___x_3079_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3079_, 0, v___x_3078_);
if (v_isShared_3075_ == 0)
{
lean_ctor_set(v___x_3074_, 1, v___x_3079_);
v___x_3081_ = v___x_3074_;
goto v_reusejp_3080_;
}
else
{
lean_object* v_reuseFailAlloc_3087_; 
v_reuseFailAlloc_3087_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_3087_, 0, v_pendingProducer_3067_);
lean_ctor_set(v_reuseFailAlloc_3087_, 1, v___x_3079_);
lean_ctor_set(v_reuseFailAlloc_3087_, 2, v_interestWaiter_3068_);
lean_ctor_set(v_reuseFailAlloc_3087_, 3, v_closedWaiter_3069_);
lean_ctor_set(v_reuseFailAlloc_3087_, 4, v_ended_3065_);
lean_ctor_set(v_reuseFailAlloc_3087_, 5, v_knownSize_3070_);
lean_ctor_set(v_reuseFailAlloc_3087_, 6, v_pendingIncomplete_3071_);
lean_ctor_set_uint8(v_reuseFailAlloc_3087_, sizeof(void*)*7, v_closeAfterProducer_3072_);
v___x_3081_ = v_reuseFailAlloc_3087_;
goto v_reusejp_3080_;
}
v_reusejp_3080_:
{
lean_object* v___x_3082_; lean_object* v___x_3083_; lean_object* v___x_3084_; lean_object* v___x_3085_; lean_object* v___x_3086_; 
v___x_3082_ = lean_st_ref_swap(v___y_3058_, v___x_3081_);
lean_dec(v___x_3082_);
v___x_3083_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__2(v___y_3058_);
v___x_3084_ = lean_io_promise_result_opt(v___x_3077_);
lean_dec(v___x_3077_);
v___x_3085_ = lean_unsigned_to_nat(0u);
v___x_3086_ = lean_task_map(v___f_3057_, v___x_3084_, v___x_3085_, v___x_3076_);
return v___x_3086_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___boxed(lean_object* v___f_3103_, lean_object* v___y_3104_, lean_object* v___y_3105_){
_start:
{
lean_object* v_res_3106_; 
v_res_3106_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1(v___f_3103_, v___y_3104_);
lean_dec(v___y_3104_);
return v_res_3106_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27(lean_object* v_stream_3110_){
_start:
{
lean_object* v___f_3112_; lean_object* v___x_3113_; 
v___f_3112_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___closed__1));
v___x_3113_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3___redArg(v_stream_3110_, v___f_3112_);
return v___x_3113_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___boxed(lean_object* v_stream_3114_, lean_object* v_a_3115_){
_start:
{
lean_object* v_res_3116_; 
v_res_3116_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27(v_stream_3114_);
return v_res_3116_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recv___lam__0(lean_object* v_x_3117_){
_start:
{
if (lean_ptr_tag(v_x_3117_) == 0)
{
lean_object* v_a_3119_; lean_object* v___x_3121_; uint8_t v_isShared_3122_; uint8_t v_isSharedCheck_3127_; 
v_a_3119_ = lean_ctor_get(v_x_3117_, 0);
v_isSharedCheck_3127_ = !lean_is_exclusive(v_x_3117_);
if (v_isSharedCheck_3127_ == 0)
{
v___x_3121_ = v_x_3117_;
v_isShared_3122_ = v_isSharedCheck_3127_;
goto v_resetjp_3120_;
}
else
{
lean_inc(v_a_3119_);
lean_dec(v_x_3117_);
v___x_3121_ = lean_box(0);
v_isShared_3122_ = v_isSharedCheck_3127_;
goto v_resetjp_3120_;
}
v_resetjp_3120_:
{
lean_object* v___x_3124_; 
if (v_isShared_3122_ == 0)
{
v___x_3124_ = v___x_3121_;
goto v_reusejp_3123_;
}
else
{
lean_object* v_reuseFailAlloc_3126_; 
v_reuseFailAlloc_3126_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3126_, 0, v_a_3119_);
v___x_3124_ = v_reuseFailAlloc_3126_;
goto v_reusejp_3123_;
}
v_reusejp_3123_:
{
lean_object* v___x_3125_; 
v___x_3125_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3125_, 0, v___x_3124_);
return v___x_3125_;
}
}
}
else
{
lean_object* v_a_3128_; lean_object* v___x_3129_; 
v_a_3128_ = lean_ctor_get(v_x_3117_, 0);
lean_inc(v_a_3128_);
lean_dec_ref_known(v_x_3117_, 1);
v___x_3129_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3129_, 0, v_a_3128_);
return v___x_3129_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recv___lam__0___boxed(lean_object* v_x_3130_, lean_object* v___y_3131_){
_start:
{
lean_object* v_res_3132_; 
v_res_3132_ = l_Std_Http_Body_Stream_recv___lam__0(v_x_3130_);
return v_res_3132_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recv(lean_object* v_stream_3134_){
_start:
{
lean_object* v___f_3136_; lean_object* v___x_3137_; uint8_t v___x_3138_; lean_object* v___x_3139_; lean_object* v___x_3140_; lean_object* v___x_3141_; lean_object* v___x_3142_; 
v___f_3136_ = ((lean_object*)(l_Std_Http_Body_Stream_recv___closed__0));
v___x_3137_ = lean_unsigned_to_nat(0u);
v___x_3138_ = 0;
v___x_3139_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27(v_stream_3134_);
v___x_3140_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3140_, 0, v___x_3139_);
v___x_3141_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3141_, 0, v___x_3140_);
v___x_3142_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3137_, v___x_3138_, v___x_3141_, v___f_3136_);
return v___x_3142_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recv___boxed(lean_object* v_stream_3143_, lean_object* v_a_3144_){
_start:
{
lean_object* v_res_3145_; 
v_res_3145_ = l_Std_Http_Body_Stream_recv(v_stream_3143_);
return v_res_3145_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_close___lam__0(lean_object* v___x_3146_, lean_object* v___y_3147_){
_start:
{
lean_object* v___x_3149_; 
v___x_3149_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3(v___x_3146_, v___y_3147_);
return v___x_3149_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_close___lam__0___boxed(lean_object* v___x_3150_, lean_object* v___y_3151_, lean_object* v___y_3152_){
_start:
{
lean_object* v_res_3153_; 
v_res_3153_ = l_Std_Http_Body_Stream_close___lam__0(v___x_3150_, v___y_3151_);
lean_dec(v___y_3151_);
return v_res_3153_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_close(lean_object* v_stream_3156_){
_start:
{
lean_object* v___f_3158_; lean_object* v___x_3159_; 
v___f_3158_ = ((lean_object*)(l_Std_Http_Body_Stream_close___closed__0));
v___x_3159_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_3156_, v___f_3158_);
return v___x_3159_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_close___boxed(lean_object* v_stream_3160_, lean_object* v_a_3161_){
_start:
{
lean_object* v_res_3162_; 
v_res_3162_ = l_Std_Http_Body_Stream_close(v_stream_3160_);
return v_res_3162_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__0(uint8_t v___x_3163_, lean_object* v_x_3164_){
_start:
{
if (lean_ptr_tag(v_x_3164_) == 0)
{
lean_object* v_a_3166_; lean_object* v___x_3168_; uint8_t v_isShared_3169_; uint8_t v_isSharedCheck_3174_; 
v_a_3166_ = lean_ctor_get(v_x_3164_, 0);
v_isSharedCheck_3174_ = !lean_is_exclusive(v_x_3164_);
if (v_isSharedCheck_3174_ == 0)
{
v___x_3168_ = v_x_3164_;
v_isShared_3169_ = v_isSharedCheck_3174_;
goto v_resetjp_3167_;
}
else
{
lean_inc(v_a_3166_);
lean_dec(v_x_3164_);
v___x_3168_ = lean_box(0);
v_isShared_3169_ = v_isSharedCheck_3174_;
goto v_resetjp_3167_;
}
v_resetjp_3167_:
{
lean_object* v___x_3171_; 
if (v_isShared_3169_ == 0)
{
v___x_3171_ = v___x_3168_;
goto v_reusejp_3170_;
}
else
{
lean_object* v_reuseFailAlloc_3173_; 
v_reuseFailAlloc_3173_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3173_, 0, v_a_3166_);
v___x_3171_ = v_reuseFailAlloc_3173_;
goto v_reusejp_3170_;
}
v_reusejp_3170_:
{
lean_object* v___x_3172_; 
v___x_3172_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3172_, 0, v___x_3171_);
return v___x_3172_;
}
}
}
else
{
lean_object* v___x_3176_; uint8_t v_isShared_3177_; uint8_t v_isSharedCheck_3183_; 
v_isSharedCheck_3183_ = !lean_is_exclusive(v_x_3164_);
if (v_isSharedCheck_3183_ == 0)
{
lean_object* v_unused_3184_; 
v_unused_3184_ = lean_ctor_get(v_x_3164_, 0);
lean_dec(v_unused_3184_);
v___x_3176_ = v_x_3164_;
v_isShared_3177_ = v_isSharedCheck_3183_;
goto v_resetjp_3175_;
}
else
{
lean_dec(v_x_3164_);
v___x_3176_ = lean_box(0);
v_isShared_3177_ = v_isSharedCheck_3183_;
goto v_resetjp_3175_;
}
v_resetjp_3175_:
{
lean_object* v___x_3178_; lean_object* v___x_3180_; 
v___x_3178_ = lean_box(v___x_3163_);
if (v_isShared_3177_ == 0)
{
lean_ctor_set(v___x_3176_, 0, v___x_3178_);
v___x_3180_ = v___x_3176_;
goto v_reusejp_3179_;
}
else
{
lean_object* v_reuseFailAlloc_3182_; 
v_reuseFailAlloc_3182_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3182_, 0, v___x_3178_);
v___x_3180_ = v_reuseFailAlloc_3182_;
goto v_reusejp_3179_;
}
v_reusejp_3179_:
{
lean_object* v___x_3181_; 
v___x_3181_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3181_, 0, v___x_3180_);
return v___x_3181_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__0___boxed(lean_object* v___x_3185_, lean_object* v_x_3186_, lean_object* v___y_3187_){
_start:
{
uint8_t v___x_878__boxed_3188_; lean_object* v_res_3189_; 
v___x_878__boxed_3188_ = lean_unbox(v___x_3185_);
v_res_3189_ = l_Std_Http_Body_Stream_closeIfAbandoned___lam__0(v___x_878__boxed_3188_, v_x_3186_);
return v_res_3189_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__1(lean_object* v___y_3193_, lean_object* v_x_3194_){
_start:
{
uint8_t v___y_3197_; 
if (lean_ptr_tag(v_x_3194_) == 0)
{
lean_object* v_a_3201_; lean_object* v___x_3203_; uint8_t v_isShared_3204_; uint8_t v_isSharedCheck_3209_; 
v_a_3201_ = lean_ctor_get(v_x_3194_, 0);
v_isSharedCheck_3209_ = !lean_is_exclusive(v_x_3194_);
if (v_isSharedCheck_3209_ == 0)
{
v___x_3203_ = v_x_3194_;
v_isShared_3204_ = v_isSharedCheck_3209_;
goto v_resetjp_3202_;
}
else
{
lean_inc(v_a_3201_);
lean_dec(v_x_3194_);
v___x_3203_ = lean_box(0);
v_isShared_3204_ = v_isSharedCheck_3209_;
goto v_resetjp_3202_;
}
v_resetjp_3202_:
{
lean_object* v___x_3206_; 
if (v_isShared_3204_ == 0)
{
v___x_3206_ = v___x_3203_;
goto v_reusejp_3205_;
}
else
{
lean_object* v_reuseFailAlloc_3208_; 
v_reuseFailAlloc_3208_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3208_, 0, v_a_3201_);
v___x_3206_ = v_reuseFailAlloc_3208_;
goto v_reusejp_3205_;
}
v_reusejp_3205_:
{
lean_object* v___x_3207_; 
v___x_3207_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3207_, 0, v___x_3206_);
return v___x_3207_;
}
}
}
else
{
lean_object* v_a_3210_; lean_object* v_ended_3211_; 
v_a_3210_ = lean_ctor_get(v_x_3194_, 0);
lean_inc(v_a_3210_);
lean_dec_ref_known(v_x_3194_, 1);
v_ended_3211_ = lean_ctor_get(v_a_3210_, 4);
if (!lean_is_scalar(v_ended_3211_))
{
uint8_t v___x_3220_; 
lean_dec(v_a_3210_);
v___x_3220_ = 0;
v___y_3197_ = v___x_3220_;
goto v___jp_3196_;
}
else
{
lean_object* v_pendingConsumer_3212_; 
v_pendingConsumer_3212_ = lean_ctor_get(v_a_3210_, 1);
lean_inc(v_pendingConsumer_3212_);
lean_dec(v_a_3210_);
if (!lean_is_scalar(v_pendingConsumer_3212_))
{
uint8_t v___x_3219_; 
lean_dec_ref_known(v_pendingConsumer_3212_, 1);
v___x_3219_ = 0;
v___y_3197_ = v___x_3219_;
goto v___jp_3196_;
}
else
{
lean_object* v___f_3213_; lean_object* v___x_3214_; lean_object* v___x_3215_; uint8_t v___x_3216_; lean_object* v___x_3217_; lean_object* v___x_3218_; 
v___f_3213_ = ((lean_object*)(l_Std_Http_Body_Stream_closeIfAbandoned___lam__1___closed__0));
v___x_3214_ = lean_box(0);
v___x_3215_ = lean_unsigned_to_nat(0u);
v___x_3216_ = 0;
v___x_3217_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3(v___x_3214_, v___y_3193_);
v___x_3218_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3215_, v___x_3216_, v___x_3217_, v___f_3213_);
return v___x_3218_;
}
}
}
v___jp_3196_:
{
lean_object* v___x_3198_; lean_object* v___x_3199_; lean_object* v___x_3200_; 
v___x_3198_ = lean_box(v___y_3197_);
v___x_3199_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3199_, 0, v___x_3198_);
v___x_3200_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3200_, 0, v___x_3199_);
return v___x_3200_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__1___boxed(lean_object* v___y_3221_, lean_object* v_x_3222_, lean_object* v___y_3223_){
_start:
{
lean_object* v_res_3224_; 
v_res_3224_ = l_Std_Http_Body_Stream_closeIfAbandoned___lam__1(v___y_3221_, v_x_3222_);
lean_dec(v___y_3221_);
return v_res_3224_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__2(lean_object* v___y_3225_, lean_object* v___f_3226_, lean_object* v_x_3227_){
_start:
{
if (lean_ptr_tag(v_x_3227_) == 0)
{
lean_object* v_a_3229_; lean_object* v___x_3231_; uint8_t v_isShared_3232_; uint8_t v_isSharedCheck_3237_; 
lean_dec_ref(v___f_3226_);
v_a_3229_ = lean_ctor_get(v_x_3227_, 0);
v_isSharedCheck_3237_ = !lean_is_exclusive(v_x_3227_);
if (v_isSharedCheck_3237_ == 0)
{
v___x_3231_ = v_x_3227_;
v_isShared_3232_ = v_isSharedCheck_3237_;
goto v_resetjp_3230_;
}
else
{
lean_inc(v_a_3229_);
lean_dec(v_x_3227_);
v___x_3231_ = lean_box(0);
v_isShared_3232_ = v_isSharedCheck_3237_;
goto v_resetjp_3230_;
}
v_resetjp_3230_:
{
lean_object* v___x_3234_; 
if (v_isShared_3232_ == 0)
{
v___x_3234_ = v___x_3231_;
goto v_reusejp_3233_;
}
else
{
lean_object* v_reuseFailAlloc_3236_; 
v_reuseFailAlloc_3236_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3236_, 0, v_a_3229_);
v___x_3234_ = v_reuseFailAlloc_3236_;
goto v_reusejp_3233_;
}
v_reusejp_3233_:
{
lean_object* v___x_3235_; 
v___x_3235_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3235_, 0, v___x_3234_);
return v___x_3235_;
}
}
}
else
{
lean_object* v___x_3239_; uint8_t v_isShared_3240_; uint8_t v_isSharedCheck_3249_; 
v_isSharedCheck_3249_ = !lean_is_exclusive(v_x_3227_);
if (v_isSharedCheck_3249_ == 0)
{
lean_object* v_unused_3250_; 
v_unused_3250_ = lean_ctor_get(v_x_3227_, 0);
lean_dec(v_unused_3250_);
v___x_3239_ = v_x_3227_;
v_isShared_3240_ = v_isSharedCheck_3249_;
goto v_resetjp_3238_;
}
else
{
lean_dec(v_x_3227_);
v___x_3239_ = lean_box(0);
v_isShared_3240_ = v_isSharedCheck_3249_;
goto v_resetjp_3238_;
}
v_resetjp_3238_:
{
lean_object* v___x_3241_; uint8_t v___x_3242_; lean_object* v___x_3243_; lean_object* v___x_3245_; 
v___x_3241_ = lean_unsigned_to_nat(0u);
v___x_3242_ = 0;
v___x_3243_ = lean_st_ref_get(v___y_3225_);
if (v_isShared_3240_ == 0)
{
lean_ctor_set(v___x_3239_, 0, v___x_3243_);
v___x_3245_ = v___x_3239_;
goto v_reusejp_3244_;
}
else
{
lean_object* v_reuseFailAlloc_3248_; 
v_reuseFailAlloc_3248_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3248_, 0, v___x_3243_);
v___x_3245_ = v_reuseFailAlloc_3248_;
goto v_reusejp_3244_;
}
v_reusejp_3244_:
{
lean_object* v___x_3246_; lean_object* v___x_3247_; 
v___x_3246_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3246_, 0, v___x_3245_);
v___x_3247_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3241_, v___x_3242_, v___x_3246_, v___f_3226_);
return v___x_3247_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__2___boxed(lean_object* v___y_3251_, lean_object* v___f_3252_, lean_object* v_x_3253_, lean_object* v___y_3254_){
_start:
{
lean_object* v_res_3255_; 
v_res_3255_ = l_Std_Http_Body_Stream_closeIfAbandoned___lam__2(v___y_3251_, v___f_3252_, v_x_3253_);
lean_dec(v___y_3251_);
return v_res_3255_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__3(lean_object* v___y_3256_){
_start:
{
lean_object* v___f_3258_; lean_object* v___f_3259_; lean_object* v___x_3260_; uint8_t v___x_3261_; lean_object* v___x_3262_; lean_object* v___x_3263_; 
lean_inc_n(v___y_3256_, 2);
v___f_3258_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_closeIfAbandoned___lam__1___boxed), 3, 1);
lean_closure_set(v___f_3258_, 0, v___y_3256_);
v___f_3259_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_closeIfAbandoned___lam__2___boxed), 4, 2);
lean_closure_set(v___f_3259_, 0, v___y_3256_);
lean_closure_set(v___f_3259_, 1, v___f_3258_);
v___x_3260_ = lean_unsigned_to_nat(0u);
v___x_3261_ = 0;
v___x_3262_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_3256_);
v___x_3263_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3260_, v___x_3261_, v___x_3262_, v___f_3259_);
return v___x_3263_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__3___boxed(lean_object* v___y_3264_, lean_object* v___y_3265_){
_start:
{
lean_object* v_res_3266_; 
v_res_3266_ = l_Std_Http_Body_Stream_closeIfAbandoned___lam__3(v___y_3264_);
lean_dec(v___y_3264_);
return v_res_3266_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned(lean_object* v_stream_3268_){
_start:
{
lean_object* v___f_3270_; lean_object* v___x_3271_; 
v___f_3270_ = ((lean_object*)(l_Std_Http_Body_Stream_closeIfAbandoned___closed__0));
v___x_3271_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_3268_, v___f_3270_);
return v___x_3271_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___boxed(lean_object* v_stream_3272_, lean_object* v_a_3273_){
_start:
{
lean_object* v_res_3274_; 
v_res_3274_ = l_Std_Http_Body_Stream_closeIfAbandoned(v_stream_3272_);
return v_res_3274_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeWithError___lam__0(lean_object* v_err_3275_, lean_object* v___y_3276_, lean_object* v_x_3277_){
_start:
{
if (lean_ptr_tag(v_x_3277_) == 0)
{
lean_object* v_a_3279_; lean_object* v___x_3281_; uint8_t v_isShared_3282_; uint8_t v_isSharedCheck_3287_; 
lean_dec(v_err_3275_);
v_a_3279_ = lean_ctor_get(v_x_3277_, 0);
v_isSharedCheck_3287_ = !lean_is_exclusive(v_x_3277_);
if (v_isSharedCheck_3287_ == 0)
{
v___x_3281_ = v_x_3277_;
v_isShared_3282_ = v_isSharedCheck_3287_;
goto v_resetjp_3280_;
}
else
{
lean_inc(v_a_3279_);
lean_dec(v_x_3277_);
v___x_3281_ = lean_box(0);
v_isShared_3282_ = v_isSharedCheck_3287_;
goto v_resetjp_3280_;
}
v_resetjp_3280_:
{
lean_object* v___x_3284_; 
if (v_isShared_3282_ == 0)
{
v___x_3284_ = v___x_3281_;
goto v_reusejp_3283_;
}
else
{
lean_object* v_reuseFailAlloc_3286_; 
v_reuseFailAlloc_3286_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3286_, 0, v_a_3279_);
v___x_3284_ = v_reuseFailAlloc_3286_;
goto v_reusejp_3283_;
}
v_reusejp_3283_:
{
lean_object* v___x_3285_; 
v___x_3285_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3285_, 0, v___x_3284_);
return v___x_3285_;
}
}
}
else
{
lean_object* v_a_3288_; uint8_t v_closeAfterProducer_3289_; 
v_a_3288_ = lean_ctor_get(v_x_3277_, 0);
lean_inc(v_a_3288_);
lean_dec_ref_known(v_x_3277_, 1);
v_closeAfterProducer_3289_ = lean_ctor_get_uint8(v_a_3288_, sizeof(void*)*7);
lean_dec(v_a_3288_);
if (v_closeAfterProducer_3289_ == 0)
{
lean_object* v___x_3290_; lean_object* v___x_3291_; 
v___x_3290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3290_, 0, v_err_3275_);
v___x_3291_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3(v___x_3290_, v___y_3276_);
return v___x_3291_;
}
else
{
lean_object* v___x_3292_; 
lean_dec(v_err_3275_);
v___x_3292_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_3292_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeWithError___lam__0___boxed(lean_object* v_err_3293_, lean_object* v___y_3294_, lean_object* v_x_3295_, lean_object* v___y_3296_){
_start:
{
lean_object* v_res_3297_; 
v_res_3297_ = l_Std_Http_Body_Stream_closeWithError___lam__0(v_err_3293_, v___y_3294_, v_x_3295_);
lean_dec(v___y_3294_);
return v_res_3297_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeWithError___lam__1(lean_object* v_err_3298_, lean_object* v___y_3299_){
_start:
{
lean_object* v___f_3301_; lean_object* v___x_3302_; uint8_t v___x_3303_; lean_object* v___x_3304_; lean_object* v___x_3305_; lean_object* v___x_3306_; lean_object* v___x_3307_; 
lean_inc(v___y_3299_);
v___f_3301_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_closeWithError___lam__0___boxed), 4, 2);
lean_closure_set(v___f_3301_, 0, v_err_3298_);
lean_closure_set(v___f_3301_, 1, v___y_3299_);
v___x_3302_ = lean_unsigned_to_nat(0u);
v___x_3303_ = 0;
v___x_3304_ = lean_st_ref_get(v___y_3299_);
v___x_3305_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3305_, 0, v___x_3304_);
v___x_3306_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3306_, 0, v___x_3305_);
v___x_3307_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3302_, v___x_3303_, v___x_3306_, v___f_3301_);
return v___x_3307_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeWithError___lam__1___boxed(lean_object* v_err_3308_, lean_object* v___y_3309_, lean_object* v___y_3310_){
_start:
{
lean_object* v_res_3311_; 
v_res_3311_ = l_Std_Http_Body_Stream_closeWithError___lam__1(v_err_3308_, v___y_3309_);
lean_dec(v___y_3309_);
return v_res_3311_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeWithError(lean_object* v_stream_3312_, lean_object* v_err_3313_){
_start:
{
lean_object* v___f_3315_; lean_object* v___x_3316_; 
v___f_3315_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_closeWithError___lam__1___boxed), 3, 1);
lean_closure_set(v___f_3315_, 0, v_err_3313_);
v___x_3316_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_3312_, v___f_3315_);
return v___x_3316_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeWithError___boxed(lean_object* v_stream_3317_, lean_object* v_err_3318_, lean_object* v_a_3319_){
_start:
{
lean_object* v_res_3320_; 
v_res_3320_ = l_Std_Http_Body_Stream_closeWithError(v_stream_3317_, v_err_3318_);
return v_res_3320_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_isClosed___lam__0(lean_object* v_____do__lift_3321_, lean_object* v___y_3322_){
_start:
{
uint8_t v___y_3325_; lean_object* v_ended_3329_; 
v_ended_3329_ = lean_ctor_get(v_____do__lift_3321_, 4);
if (!lean_is_scalar(v_ended_3329_))
{
uint8_t v___x_3331_; 
v___x_3331_ = 1;
v___y_3325_ = v___x_3331_;
goto v___jp_3324_;
}
else
{
uint8_t v___x_3330_; 
v___x_3330_ = 0;
v___y_3325_ = v___x_3330_;
goto v___jp_3324_;
}
v___jp_3324_:
{
lean_object* v___x_3326_; lean_object* v___x_3327_; lean_object* v___x_3328_; 
v___x_3326_ = lean_box(v___y_3325_);
v___x_3327_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3327_, 0, v___x_3326_);
v___x_3328_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3328_, 0, v___x_3327_);
return v___x_3328_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_isClosed___lam__0___boxed(lean_object* v_____do__lift_3332_, lean_object* v___y_3333_, lean_object* v___y_3334_){
_start:
{
lean_object* v_res_3335_; 
v_res_3335_ = l_Std_Http_Body_Stream_isClosed___lam__0(v_____do__lift_3332_, v___y_3333_);
lean_dec(v___y_3333_);
lean_dec_ref(v_____do__lift_3332_);
return v_res_3335_;
}
}
static lean_object* _init_l_Std_Http_Body_Stream_isClosed___closed__1(void){
_start:
{
lean_object* v___x_3337_; 
v___x_3337_ = l_Std_Async_EAsync_instMonad___redArg();
return v___x_3337_;
}
}
static lean_object* _init_l_Std_Http_Body_Stream_isClosed___closed__2(void){
_start:
{
lean_object* v___x_3338_; 
v___x_3338_ = l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg();
return v___x_3338_;
}
}
static lean_object* _init_l_Std_Http_Body_Stream_isClosed___closed__6(void){
_start:
{
lean_object* v___x_3344_; lean_object* v___f_3345_; lean_object* v___f_3346_; 
v___x_3344_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__2, &l_Std_Http_Body_Stream_isClosed___closed__2_once, _init_l_Std_Http_Body_Stream_isClosed___closed__2);
v___f_3345_ = ((lean_object*)(l_Std_Http_Body_Stream_isClosed___closed__5));
v___f_3346_ = lean_alloc_closure((void*)(l_instMonadLiftTOfMonadLift___redArg___lam__0), 4, 2);
lean_closure_set(v___f_3346_, 0, v___f_3345_);
lean_closure_set(v___f_3346_, 1, v___x_3344_);
return v___f_3346_;
}
}
static lean_object* _init_l_Std_Http_Body_Stream_isClosed___closed__11(void){
_start:
{
lean_object* v___x_3355_; lean_object* v___f_3356_; lean_object* v___f_3357_; 
v___x_3355_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__2, &l_Std_Http_Body_Stream_isClosed___closed__2_once, _init_l_Std_Http_Body_Stream_isClosed___closed__2);
v___f_3356_ = ((lean_object*)(l_Std_Http_Body_Stream_isClosed___closed__10));
v___f_3357_ = lean_alloc_closure((void*)(l_instMonadLiftTOfMonadLift___redArg___lam__0), 4, 2);
lean_closure_set(v___f_3357_, 0, v___f_3356_);
lean_closure_set(v___f_3357_, 1, v___x_3355_);
return v___f_3357_;
}
}
static lean_object* _init_l_Std_Http_Body_Stream_isClosed___closed__12(void){
_start:
{
lean_object* v___f_3358_; lean_object* v___x_3359_; 
v___f_3358_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__11, &l_Std_Http_Body_Stream_isClosed___closed__11_once, _init_l_Std_Http_Body_Stream_isClosed___closed__11);
v___x_3359_ = lean_alloc_closure((void*)(l_StateRefT_x27_get___boxed), 5, 4);
lean_closure_set(v___x_3359_, 0, lean_box(0));
lean_closure_set(v___x_3359_, 1, lean_box(0));
lean_closure_set(v___x_3359_, 2, lean_box(0));
lean_closure_set(v___x_3359_, 3, v___f_3358_);
return v___x_3359_;
}
}
static lean_object* _init_l_Std_Http_Body_Stream_isClosed___closed__13(void){
_start:
{
lean_object* v___f_3360_; lean_object* v___x_3361_; lean_object* v___x_3362_; lean_object* v___x_3363_; 
v___f_3360_ = ((lean_object*)(l_Std_Http_Body_Stream_isClosed___closed__0));
v___x_3361_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__12, &l_Std_Http_Body_Stream_isClosed___closed__12_once, _init_l_Std_Http_Body_Stream_isClosed___closed__12);
v___x_3362_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__1, &l_Std_Http_Body_Stream_isClosed___closed__1_once, _init_l_Std_Http_Body_Stream_isClosed___closed__1);
v___x_3363_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_3363_, 0, lean_box(0));
lean_closure_set(v___x_3363_, 1, lean_box(0));
lean_closure_set(v___x_3363_, 2, v___x_3362_);
lean_closure_set(v___x_3363_, 3, lean_box(0));
lean_closure_set(v___x_3363_, 4, lean_box(0));
lean_closure_set(v___x_3363_, 5, v___x_3361_);
lean_closure_set(v___x_3363_, 6, v___f_3360_);
return v___x_3363_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_isClosed(lean_object* v_stream_3364_){
_start:
{
lean_object* v___x_3366_; lean_object* v___f_3367_; lean_object* v___f_3368_; lean_object* v___x_3369_; lean_object* v___x_86__overap_3370_; lean_object* v___x_3371_; 
v___x_3366_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__1, &l_Std_Http_Body_Stream_isClosed___closed__1_once, _init_l_Std_Http_Body_Stream_isClosed___closed__1);
v___f_3367_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__6, &l_Std_Http_Body_Stream_isClosed___closed__6_once, _init_l_Std_Http_Body_Stream_isClosed___closed__6);
v___f_3368_ = ((lean_object*)(l_Std_Http_Body_Stream_isClosed___closed__7));
v___x_3369_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__13, &l_Std_Http_Body_Stream_isClosed___closed__13_once, _init_l_Std_Http_Body_Stream_isClosed___closed__13);
v___x_86__overap_3370_ = l_Std_Mutex_atomically___redArg(v___x_3366_, v___f_3367_, v___f_3368_, v_stream_3364_, v___x_3369_);
v___x_3371_ = lean_apply_1(v___x_86__overap_3370_, lean_box(0));
return v___x_3371_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_isClosed___boxed(lean_object* v_stream_3372_, lean_object* v_a_3373_){
_start:
{
lean_object* v_res_3374_; 
v_res_3374_ = l_Std_Http_Body_Stream_isClosed(v_stream_3372_);
return v_res_3374_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_getKnownSize___lam__0(lean_object* v_____do__lift_3375_, lean_object* v___y_3376_){
_start:
{
lean_object* v_knownSize_3378_; lean_object* v___x_3379_; lean_object* v___x_3380_; 
v_knownSize_3378_ = lean_ctor_get(v_____do__lift_3375_, 5);
lean_inc(v_knownSize_3378_);
v___x_3379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3379_, 0, v_knownSize_3378_);
v___x_3380_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3380_, 0, v___x_3379_);
return v___x_3380_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_getKnownSize___lam__0___boxed(lean_object* v_____do__lift_3381_, lean_object* v___y_3382_, lean_object* v___y_3383_){
_start:
{
lean_object* v_res_3384_; 
v_res_3384_ = l_Std_Http_Body_Stream_getKnownSize___lam__0(v_____do__lift_3381_, v___y_3382_);
lean_dec(v___y_3382_);
lean_dec_ref(v_____do__lift_3381_);
return v_res_3384_;
}
}
static lean_object* _init_l_Std_Http_Body_Stream_getKnownSize___closed__1(void){
_start:
{
lean_object* v___f_3386_; lean_object* v___x_3387_; lean_object* v___x_3388_; lean_object* v___x_3389_; 
v___f_3386_ = ((lean_object*)(l_Std_Http_Body_Stream_getKnownSize___closed__0));
v___x_3387_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__12, &l_Std_Http_Body_Stream_isClosed___closed__12_once, _init_l_Std_Http_Body_Stream_isClosed___closed__12);
v___x_3388_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__1, &l_Std_Http_Body_Stream_isClosed___closed__1_once, _init_l_Std_Http_Body_Stream_isClosed___closed__1);
v___x_3389_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_3389_, 0, lean_box(0));
lean_closure_set(v___x_3389_, 1, lean_box(0));
lean_closure_set(v___x_3389_, 2, v___x_3388_);
lean_closure_set(v___x_3389_, 3, lean_box(0));
lean_closure_set(v___x_3389_, 4, lean_box(0));
lean_closure_set(v___x_3389_, 5, v___x_3387_);
lean_closure_set(v___x_3389_, 6, v___f_3386_);
return v___x_3389_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_getKnownSize(lean_object* v_stream_3390_){
_start:
{
lean_object* v___x_3392_; lean_object* v___f_3393_; lean_object* v___f_3394_; lean_object* v___x_3395_; lean_object* v___x_80__overap_3396_; lean_object* v___x_3397_; 
v___x_3392_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__1, &l_Std_Http_Body_Stream_isClosed___closed__1_once, _init_l_Std_Http_Body_Stream_isClosed___closed__1);
v___f_3393_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__6, &l_Std_Http_Body_Stream_isClosed___closed__6_once, _init_l_Std_Http_Body_Stream_isClosed___closed__6);
v___f_3394_ = ((lean_object*)(l_Std_Http_Body_Stream_isClosed___closed__7));
v___x_3395_ = lean_obj_once(&l_Std_Http_Body_Stream_getKnownSize___closed__1, &l_Std_Http_Body_Stream_getKnownSize___closed__1_once, _init_l_Std_Http_Body_Stream_getKnownSize___closed__1);
v___x_80__overap_3396_ = l_Std_Mutex_atomically___redArg(v___x_3392_, v___f_3393_, v___f_3394_, v_stream_3390_, v___x_3395_);
v___x_3397_ = lean_apply_1(v___x_80__overap_3396_, lean_box(0));
return v___x_3397_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_getKnownSize___boxed(lean_object* v_stream_3398_, lean_object* v_a_3399_){
_start:
{
lean_object* v_res_3400_; 
v_res_3400_ = l_Std_Http_Body_Stream_getKnownSize(v_stream_3398_);
return v_res_3400_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_setKnownSize___lam__0(lean_object* v_size_3401_, lean_object* v___y_3402_){
_start:
{
lean_object* v___x_3404_; lean_object* v_pendingProducer_3405_; lean_object* v_pendingConsumer_3406_; lean_object* v_interestWaiter_3407_; lean_object* v_closedWaiter_3408_; lean_object* v_ended_3409_; lean_object* v_pendingIncomplete_3410_; uint8_t v_closeAfterProducer_3411_; lean_object* v___x_3413_; uint8_t v_isShared_3414_; uint8_t v_isSharedCheck_3420_; 
v___x_3404_ = lean_st_ref_take(v___y_3402_);
v_pendingProducer_3405_ = lean_ctor_get(v___x_3404_, 0);
v_pendingConsumer_3406_ = lean_ctor_get(v___x_3404_, 1);
v_interestWaiter_3407_ = lean_ctor_get(v___x_3404_, 2);
v_closedWaiter_3408_ = lean_ctor_get(v___x_3404_, 3);
v_ended_3409_ = lean_ctor_get(v___x_3404_, 4);
v_pendingIncomplete_3410_ = lean_ctor_get(v___x_3404_, 6);
v_closeAfterProducer_3411_ = lean_ctor_get_uint8(v___x_3404_, sizeof(void*)*7);
v_isSharedCheck_3420_ = !lean_is_exclusive(v___x_3404_);
if (v_isSharedCheck_3420_ == 0)
{
lean_object* v_unused_3421_; 
v_unused_3421_ = lean_ctor_get(v___x_3404_, 5);
lean_dec(v_unused_3421_);
v___x_3413_ = v___x_3404_;
v_isShared_3414_ = v_isSharedCheck_3420_;
goto v_resetjp_3412_;
}
else
{
lean_inc(v_pendingIncomplete_3410_);
lean_inc(v_ended_3409_);
lean_inc(v_closedWaiter_3408_);
lean_inc(v_interestWaiter_3407_);
lean_inc(v_pendingConsumer_3406_);
lean_inc(v_pendingProducer_3405_);
lean_dec(v___x_3404_);
v___x_3413_ = lean_box(0);
v_isShared_3414_ = v_isSharedCheck_3420_;
goto v_resetjp_3412_;
}
v_resetjp_3412_:
{
lean_object* v___x_3416_; 
if (v_isShared_3414_ == 0)
{
lean_ctor_set(v___x_3413_, 5, v_size_3401_);
v___x_3416_ = v___x_3413_;
goto v_reusejp_3415_;
}
else
{
lean_object* v_reuseFailAlloc_3419_; 
v_reuseFailAlloc_3419_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_3419_, 0, v_pendingProducer_3405_);
lean_ctor_set(v_reuseFailAlloc_3419_, 1, v_pendingConsumer_3406_);
lean_ctor_set(v_reuseFailAlloc_3419_, 2, v_interestWaiter_3407_);
lean_ctor_set(v_reuseFailAlloc_3419_, 3, v_closedWaiter_3408_);
lean_ctor_set(v_reuseFailAlloc_3419_, 4, v_ended_3409_);
lean_ctor_set(v_reuseFailAlloc_3419_, 5, v_size_3401_);
lean_ctor_set(v_reuseFailAlloc_3419_, 6, v_pendingIncomplete_3410_);
lean_ctor_set_uint8(v_reuseFailAlloc_3419_, sizeof(void*)*7, v_closeAfterProducer_3411_);
v___x_3416_ = v_reuseFailAlloc_3419_;
goto v_reusejp_3415_;
}
v_reusejp_3415_:
{
lean_object* v___x_3417_; lean_object* v___x_3418_; 
v___x_3417_ = lean_st_ref_put(v___y_3402_, v___x_3416_);
v___x_3418_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_3418_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_setKnownSize___lam__0___boxed(lean_object* v_size_3422_, lean_object* v___y_3423_, lean_object* v___y_3424_){
_start:
{
lean_object* v_res_3425_; 
v_res_3425_ = l_Std_Http_Body_Stream_setKnownSize___lam__0(v_size_3422_, v___y_3423_);
lean_dec(v___y_3423_);
return v_res_3425_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_setKnownSize(lean_object* v_stream_3426_, lean_object* v_size_3427_){
_start:
{
lean_object* v___f_3429_; lean_object* v___x_3430_; lean_object* v___f_3431_; lean_object* v___f_3432_; lean_object* v___x_206__overap_3433_; lean_object* v___x_3434_; 
v___f_3429_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_setKnownSize___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3429_, 0, v_size_3427_);
v___x_3430_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__1, &l_Std_Http_Body_Stream_isClosed___closed__1_once, _init_l_Std_Http_Body_Stream_isClosed___closed__1);
v___f_3431_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__6, &l_Std_Http_Body_Stream_isClosed___closed__6_once, _init_l_Std_Http_Body_Stream_isClosed___closed__6);
v___f_3432_ = ((lean_object*)(l_Std_Http_Body_Stream_isClosed___closed__7));
v___x_206__overap_3433_ = l_Std_Mutex_atomically___redArg(v___x_3430_, v___f_3431_, v___f_3432_, v_stream_3426_, v___f_3429_);
v___x_3434_ = lean_apply_1(v___x_206__overap_3433_, lean_box(0));
return v___x_3434_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_setKnownSize___boxed(lean_object* v_stream_3435_, lean_object* v_size_3436_, lean_object* v_a_3437_){
_start:
{
lean_object* v_res_3438_; 
v_res_3438_ = l_Std_Http_Body_Stream_setKnownSize(v_stream_3435_, v_size_3436_);
return v_res_3438_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___lam__0(lean_object* v_pendingProducer_3439_, lean_object* v_pendingConsumer_3440_, lean_object* v_closedWaiter_3441_, lean_object* v_ended_3442_, lean_object* v_knownSize_3443_, lean_object* v_pendingIncomplete_3444_, uint8_t v_closeAfterProducer_3445_, lean_object* v_a_3446_, lean_object* v___x_3447_, lean_object* v_x_3448_){
_start:
{
if (lean_ptr_tag(v_x_3448_) == 0)
{
lean_object* v___x_3450_; 
lean_dec(v_pendingIncomplete_3444_);
lean_dec(v_knownSize_3443_);
lean_dec(v_ended_3442_);
lean_dec(v_closedWaiter_3441_);
lean_dec(v_pendingConsumer_3440_);
lean_dec(v_pendingProducer_3439_);
v___x_3450_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3450_, 0, v_x_3448_);
return v___x_3450_;
}
else
{
lean_object* v___x_3452_; uint8_t v_isShared_3453_; uint8_t v_isSharedCheck_3461_; 
v_isSharedCheck_3461_ = !lean_is_exclusive(v_x_3448_);
if (v_isSharedCheck_3461_ == 0)
{
lean_object* v_unused_3462_; 
v_unused_3462_ = lean_ctor_get(v_x_3448_, 0);
lean_dec(v_unused_3462_);
v___x_3452_ = v_x_3448_;
v_isShared_3453_ = v_isSharedCheck_3461_;
goto v_resetjp_3451_;
}
else
{
lean_dec(v_x_3448_);
v___x_3452_ = lean_box(0);
v_isShared_3453_ = v_isSharedCheck_3461_;
goto v_resetjp_3451_;
}
v_resetjp_3451_:
{
lean_object* v___x_3454_; lean_object* v___x_3455_; lean_object* v___x_3456_; lean_object* v___x_3458_; 
v___x_3454_ = lean_box(0);
v___x_3455_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_3455_, 0, v_pendingProducer_3439_);
lean_ctor_set(v___x_3455_, 1, v_pendingConsumer_3440_);
lean_ctor_set(v___x_3455_, 2, v___x_3454_);
lean_ctor_set(v___x_3455_, 3, v_closedWaiter_3441_);
lean_ctor_set(v___x_3455_, 4, v_ended_3442_);
lean_ctor_set(v___x_3455_, 5, v_knownSize_3443_);
lean_ctor_set(v___x_3455_, 6, v_pendingIncomplete_3444_);
lean_ctor_set_uint8(v___x_3455_, sizeof(void*)*7, v_closeAfterProducer_3445_);
v___x_3456_ = lean_st_ref_swap(v_a_3446_, v___x_3455_);
lean_dec(v___x_3456_);
if (v_isShared_3453_ == 0)
{
lean_ctor_set(v___x_3452_, 0, v___x_3447_);
v___x_3458_ = v___x_3452_;
goto v_reusejp_3457_;
}
else
{
lean_object* v_reuseFailAlloc_3460_; 
v_reuseFailAlloc_3460_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3460_, 0, v___x_3447_);
v___x_3458_ = v_reuseFailAlloc_3460_;
goto v_reusejp_3457_;
}
v_reusejp_3457_:
{
lean_object* v___x_3459_; 
v___x_3459_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3459_, 0, v___x_3458_);
return v___x_3459_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___lam__0___boxed(lean_object* v_pendingProducer_3463_, lean_object* v_pendingConsumer_3464_, lean_object* v_closedWaiter_3465_, lean_object* v_ended_3466_, lean_object* v_knownSize_3467_, lean_object* v_pendingIncomplete_3468_, lean_object* v_closeAfterProducer_3469_, lean_object* v_a_3470_, lean_object* v___x_3471_, lean_object* v_x_3472_, lean_object* v___y_3473_){
_start:
{
uint8_t v_closeAfterProducer_boxed_3474_; lean_object* v_res_3475_; 
v_closeAfterProducer_boxed_3474_ = lean_unbox(v_closeAfterProducer_3469_);
v_res_3475_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___lam__0(v_pendingProducer_3463_, v_pendingConsumer_3464_, v_closedWaiter_3465_, v_ended_3466_, v_knownSize_3467_, v_pendingIncomplete_3468_, v_closeAfterProducer_boxed_3474_, v_a_3470_, v___x_3471_, v_x_3472_);
lean_dec(v_a_3470_);
return v_res_3475_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___lam__1(lean_object* v_a_3476_, lean_object* v_x_3477_){
_start:
{
if (lean_ptr_tag(v_x_3477_) == 0)
{
lean_object* v_a_3479_; lean_object* v___x_3481_; uint8_t v_isShared_3482_; uint8_t v_isSharedCheck_3487_; 
v_a_3479_ = lean_ctor_get(v_x_3477_, 0);
v_isSharedCheck_3487_ = !lean_is_exclusive(v_x_3477_);
if (v_isSharedCheck_3487_ == 0)
{
v___x_3481_ = v_x_3477_;
v_isShared_3482_ = v_isSharedCheck_3487_;
goto v_resetjp_3480_;
}
else
{
lean_inc(v_a_3479_);
lean_dec(v_x_3477_);
v___x_3481_ = lean_box(0);
v_isShared_3482_ = v_isSharedCheck_3487_;
goto v_resetjp_3480_;
}
v_resetjp_3480_:
{
lean_object* v___x_3484_; 
if (v_isShared_3482_ == 0)
{
v___x_3484_ = v___x_3481_;
goto v_reusejp_3483_;
}
else
{
lean_object* v_reuseFailAlloc_3486_; 
v_reuseFailAlloc_3486_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3486_, 0, v_a_3479_);
v___x_3484_ = v_reuseFailAlloc_3486_;
goto v_reusejp_3483_;
}
v_reusejp_3483_:
{
lean_object* v___x_3485_; 
v___x_3485_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3485_, 0, v___x_3484_);
return v___x_3485_;
}
}
}
else
{
lean_object* v_a_3488_; lean_object* v_interestWaiter_3489_; 
v_a_3488_ = lean_ctor_get(v_x_3477_, 0);
lean_inc(v_a_3488_);
lean_dec_ref_known(v_x_3477_, 1);
v_interestWaiter_3489_ = lean_ctor_get(v_a_3488_, 2);
lean_inc(v_interestWaiter_3489_);
if (lean_obj_tag(v_interestWaiter_3489_) == 1)
{
lean_object* v_pendingProducer_3490_; lean_object* v_pendingConsumer_3491_; lean_object* v_closedWaiter_3492_; lean_object* v_ended_3493_; lean_object* v_knownSize_3494_; lean_object* v_pendingIncomplete_3495_; uint8_t v_closeAfterProducer_3496_; lean_object* v_val_3497_; uint8_t v___x_3498_; lean_object* v___x_3499_; lean_object* v___x_3500_; lean_object* v___f_3501_; lean_object* v___x_3502_; uint8_t v___x_3503_; uint8_t v___x_3504_; lean_object* v___x_3505_; lean_object* v___x_3506_; 
v_pendingProducer_3490_ = lean_ctor_get(v_a_3488_, 0);
lean_inc(v_pendingProducer_3490_);
v_pendingConsumer_3491_ = lean_ctor_get(v_a_3488_, 1);
lean_inc(v_pendingConsumer_3491_);
v_closedWaiter_3492_ = lean_ctor_get(v_a_3488_, 3);
lean_inc(v_closedWaiter_3492_);
v_ended_3493_ = lean_ctor_get(v_a_3488_, 4);
lean_inc(v_ended_3493_);
v_knownSize_3494_ = lean_ctor_get(v_a_3488_, 5);
lean_inc(v_knownSize_3494_);
v_pendingIncomplete_3495_ = lean_ctor_get(v_a_3488_, 6);
lean_inc(v_pendingIncomplete_3495_);
v_closeAfterProducer_3496_ = lean_ctor_get_uint8(v_a_3488_, sizeof(void*)*7);
lean_dec(v_a_3488_);
v_val_3497_ = lean_ctor_get(v_interestWaiter_3489_, 0);
lean_inc(v_val_3497_);
lean_dec_ref_known(v_interestWaiter_3489_, 1);
v___x_3498_ = 1;
v___x_3499_ = lean_box(0);
v___x_3500_ = lean_box(v_closeAfterProducer_3496_);
lean_inc(v_a_3476_);
v___f_3501_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___lam__0___boxed), 11, 9);
lean_closure_set(v___f_3501_, 0, v_pendingProducer_3490_);
lean_closure_set(v___f_3501_, 1, v_pendingConsumer_3491_);
lean_closure_set(v___f_3501_, 2, v_closedWaiter_3492_);
lean_closure_set(v___f_3501_, 3, v_ended_3493_);
lean_closure_set(v___f_3501_, 4, v_knownSize_3494_);
lean_closure_set(v___f_3501_, 5, v_pendingIncomplete_3495_);
lean_closure_set(v___f_3501_, 6, v___x_3500_);
lean_closure_set(v___f_3501_, 7, v_a_3476_);
lean_closure_set(v___f_3501_, 8, v___x_3499_);
v___x_3502_ = lean_unsigned_to_nat(0u);
v___x_3503_ = 0;
v___x_3504_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_resolveInterestWaiter(v_val_3497_, v___x_3498_);
lean_dec(v_val_3497_);
v___x_3505_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_3506_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3502_, v___x_3503_, v___x_3505_, v___f_3501_);
return v___x_3506_;
}
else
{
lean_object* v___x_3507_; 
lean_dec(v_interestWaiter_3489_);
lean_dec(v_a_3488_);
v___x_3507_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_3507_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___lam__1___boxed(lean_object* v_a_3508_, lean_object* v_x_3509_, lean_object* v___y_3510_){
_start:
{
lean_object* v_res_3511_; 
v_res_3511_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___lam__1(v_a_3508_, v_x_3509_);
lean_dec(v_a_3508_);
return v_res_3511_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0(lean_object* v_a_3512_){
_start:
{
lean_object* v___f_3514_; lean_object* v___x_3515_; uint8_t v___x_3516_; lean_object* v___x_3517_; lean_object* v___x_3518_; lean_object* v___x_3519_; lean_object* v___x_3520_; 
lean_inc(v_a_3512_);
v___f_3514_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___lam__1___boxed), 3, 1);
lean_closure_set(v___f_3514_, 0, v_a_3512_);
v___x_3515_ = lean_unsigned_to_nat(0u);
v___x_3516_ = 0;
v___x_3517_ = lean_st_ref_get(v_a_3512_);
v___x_3518_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3518_, 0, v___x_3517_);
v___x_3519_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3519_, 0, v___x_3518_);
v___x_3520_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3515_, v___x_3516_, v___x_3519_, v___f_3514_);
return v___x_3520_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___boxed(lean_object* v_a_3521_, lean_object* v___y_3522_){
_start:
{
lean_object* v_res_3523_; 
v_res_3523_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0(v_a_3521_);
lean_dec(v_a_3521_);
return v_res_3523_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___lam__0(lean_object* v_promise_3524_, lean_object* v_x_3525_){
_start:
{
if (lean_ptr_tag(v_x_3525_) == 0)
{
lean_object* v_a_3527_; lean_object* v___x_3529_; uint8_t v_isShared_3530_; uint8_t v_isSharedCheck_3535_; 
v_a_3527_ = lean_ctor_get(v_x_3525_, 0);
v_isSharedCheck_3535_ = !lean_is_exclusive(v_x_3525_);
if (v_isSharedCheck_3535_ == 0)
{
v___x_3529_ = v_x_3525_;
v_isShared_3530_ = v_isSharedCheck_3535_;
goto v_resetjp_3528_;
}
else
{
lean_inc(v_a_3527_);
lean_dec(v_x_3525_);
v___x_3529_ = lean_box(0);
v_isShared_3530_ = v_isSharedCheck_3535_;
goto v_resetjp_3528_;
}
v_resetjp_3528_:
{
lean_object* v___x_3532_; 
if (v_isShared_3530_ == 0)
{
v___x_3532_ = v___x_3529_;
goto v_reusejp_3531_;
}
else
{
lean_object* v_reuseFailAlloc_3534_; 
v_reuseFailAlloc_3534_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3534_, 0, v_a_3527_);
v___x_3532_ = v_reuseFailAlloc_3534_;
goto v_reusejp_3531_;
}
v_reusejp_3531_:
{
lean_object* v___x_3533_; 
v___x_3533_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3533_, 0, v___x_3532_);
return v___x_3533_;
}
}
}
else
{
lean_object* v_a_3536_; lean_object* v___x_3538_; uint8_t v_isShared_3539_; uint8_t v_isSharedCheck_3545_; 
v_a_3536_ = lean_ctor_get(v_x_3525_, 0);
v_isSharedCheck_3545_ = !lean_is_exclusive(v_x_3525_);
if (v_isSharedCheck_3545_ == 0)
{
v___x_3538_ = v_x_3525_;
v_isShared_3539_ = v_isSharedCheck_3545_;
goto v_resetjp_3537_;
}
else
{
lean_inc(v_a_3536_);
lean_dec(v_x_3525_);
v___x_3538_ = lean_box(0);
v_isShared_3539_ = v_isSharedCheck_3545_;
goto v_resetjp_3537_;
}
v_resetjp_3537_:
{
lean_object* v___x_3540_; lean_object* v___x_3542_; 
v___x_3540_ = lean_io_promise_resolve(v_a_3536_, v_promise_3524_);
if (v_isShared_3539_ == 0)
{
lean_ctor_set(v___x_3538_, 0, v___x_3540_);
v___x_3542_ = v___x_3538_;
goto v_reusejp_3541_;
}
else
{
lean_object* v_reuseFailAlloc_3544_; 
v_reuseFailAlloc_3544_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3544_, 0, v___x_3540_);
v___x_3542_ = v_reuseFailAlloc_3544_;
goto v_reusejp_3541_;
}
v_reusejp_3541_:
{
lean_object* v___x_3543_; 
v___x_3543_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3543_, 0, v___x_3542_);
return v___x_3543_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___lam__0___boxed(lean_object* v_promise_3546_, lean_object* v_x_3547_, lean_object* v___y_3548_){
_start:
{
lean_object* v_res_3549_; 
v_res_3549_ = l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___lam__0(v_promise_3546_, v_x_3547_);
lean_dec(v_promise_3546_);
return v_res_3549_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___lam__1(lean_object* v_lose_3550_, lean_object* v___y_3551_, lean_object* v___f_3552_, lean_object* v_x_3553_){
_start:
{
if (lean_ptr_tag(v_x_3553_) == 0)
{
lean_object* v_a_3555_; lean_object* v___x_3557_; uint8_t v_isShared_3558_; uint8_t v_isSharedCheck_3563_; 
lean_dec_ref(v___f_3552_);
lean_dec_ref(v_lose_3550_);
v_a_3555_ = lean_ctor_get(v_x_3553_, 0);
v_isSharedCheck_3563_ = !lean_is_exclusive(v_x_3553_);
if (v_isSharedCheck_3563_ == 0)
{
v___x_3557_ = v_x_3553_;
v_isShared_3558_ = v_isSharedCheck_3563_;
goto v_resetjp_3556_;
}
else
{
lean_inc(v_a_3555_);
lean_dec(v_x_3553_);
v___x_3557_ = lean_box(0);
v_isShared_3558_ = v_isSharedCheck_3563_;
goto v_resetjp_3556_;
}
v_resetjp_3556_:
{
lean_object* v___x_3560_; 
if (v_isShared_3558_ == 0)
{
v___x_3560_ = v___x_3557_;
goto v_reusejp_3559_;
}
else
{
lean_object* v_reuseFailAlloc_3562_; 
v_reuseFailAlloc_3562_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3562_, 0, v_a_3555_);
v___x_3560_ = v_reuseFailAlloc_3562_;
goto v_reusejp_3559_;
}
v_reusejp_3559_:
{
lean_object* v___x_3561_; 
v___x_3561_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3561_, 0, v___x_3560_);
return v___x_3561_;
}
}
}
else
{
lean_object* v_a_3564_; uint8_t v___x_3565_; 
v_a_3564_ = lean_ctor_get(v_x_3553_, 0);
lean_inc(v_a_3564_);
lean_dec_ref_known(v_x_3553_, 1);
v___x_3565_ = lean_unbox(v_a_3564_);
lean_dec(v_a_3564_);
if (v___x_3565_ == 0)
{
lean_object* v___x_3566_; 
lean_dec_ref(v___f_3552_);
lean_inc(v___y_3551_);
v___x_3566_ = lean_apply_2(v_lose_3550_, v___y_3551_, lean_box(0));
return v___x_3566_;
}
else
{
lean_object* v___x_3567_; uint8_t v___x_3568_; lean_object* v___x_3569_; lean_object* v___x_3570_; 
lean_dec_ref(v_lose_3550_);
v___x_3567_ = lean_unsigned_to_nat(0u);
v___x_3568_ = 0;
v___x_3569_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0(v___y_3551_);
v___x_3570_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3567_, v___x_3568_, v___x_3569_, v___f_3552_);
return v___x_3570_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___lam__1___boxed(lean_object* v_lose_3571_, lean_object* v___y_3572_, lean_object* v___f_3573_, lean_object* v_x_3574_, lean_object* v___y_3575_){
_start:
{
lean_object* v_res_3576_; 
v_res_3576_ = l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___lam__1(v_lose_3571_, v___y_3572_, v___f_3573_, v_x_3574_);
lean_dec(v___y_3572_);
return v_res_3576_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1(lean_object* v_w_3577_, lean_object* v_lose_3578_, lean_object* v___y_3579_){
_start:
{
lean_object* v_finished_3581_; lean_object* v_promise_3582_; lean_object* v___f_3583_; lean_object* v___f_3584_; lean_object* v___x_3585_; uint8_t v___x_3586_; lean_object* v___x_3587_; uint8_t v___y_3589_; uint8_t v___x_3597_; 
v_finished_3581_ = lean_ctor_get(v_w_3577_, 0);
lean_inc(v_finished_3581_);
v_promise_3582_ = lean_ctor_get(v_w_3577_, 1);
lean_inc(v_promise_3582_);
lean_dec_ref(v_w_3577_);
v___f_3583_ = lean_alloc_closure((void*)(l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3583_, 0, v_promise_3582_);
lean_inc(v___y_3579_);
v___f_3584_ = lean_alloc_closure((void*)(l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___lam__1___boxed), 5, 3);
lean_closure_set(v___f_3584_, 0, v_lose_3578_);
lean_closure_set(v___f_3584_, 1, v___y_3579_);
lean_closure_set(v___f_3584_, 2, v___f_3583_);
v___x_3585_ = lean_unsigned_to_nat(0u);
v___x_3586_ = 0;
v___x_3587_ = lean_st_ref_take(v_finished_3581_);
v___x_3597_ = lean_unbox(v___x_3587_);
lean_dec(v___x_3587_);
if (v___x_3597_ == 0)
{
uint8_t v___x_3598_; 
v___x_3598_ = 1;
v___y_3589_ = v___x_3598_;
goto v___jp_3588_;
}
else
{
v___y_3589_ = v___x_3586_;
goto v___jp_3588_;
}
v___jp_3588_:
{
uint8_t v___x_3590_; lean_object* v___x_3591_; lean_object* v___x_3592_; lean_object* v___x_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; lean_object* v___x_3596_; 
v___x_3590_ = 1;
v___x_3591_ = lean_box(v___x_3590_);
v___x_3592_ = lean_st_ref_put(v_finished_3581_, v___x_3591_);
lean_dec(v_finished_3581_);
v___x_3593_ = lean_box(v___y_3589_);
v___x_3594_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3594_, 0, v___x_3593_);
v___x_3595_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3595_, 0, v___x_3594_);
v___x_3596_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3585_, v___x_3586_, v___x_3595_, v___f_3584_);
return v___x_3596_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___boxed(lean_object* v_w_3599_, lean_object* v_lose_3600_, lean_object* v___y_3601_, lean_object* v___y_3602_){
_start:
{
lean_object* v_res_3603_; 
v_res_3603_ = l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1(v_w_3599_, v_lose_3600_, v___y_3601_);
lean_dec(v___y_3601_);
return v_res_3603_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__1(lean_object* v___y_3604_, lean_object* v_x_3605_){
_start:
{
if (lean_ptr_tag(v_x_3605_) == 0)
{
lean_object* v___x_3607_; 
v___x_3607_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3607_, 0, v_x_3605_);
return v___x_3607_;
}
else
{
lean_object* v___x_3608_; 
lean_dec_ref_known(v_x_3605_, 1);
v___x_3608_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0(v___y_3604_);
return v___x_3608_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__1___boxed(lean_object* v___y_3609_, lean_object* v_x_3610_, lean_object* v___y_3611_){
_start:
{
lean_object* v_res_3612_; 
v_res_3612_ = l_Std_Http_Body_Stream_recvSelector___lam__1(v___y_3609_, v_x_3610_);
lean_dec(v___y_3609_);
return v_res_3612_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__0(lean_object* v_waiter_3613_, lean_object* v_pendingProducer_3614_, lean_object* v_interestWaiter_3615_, lean_object* v_closedWaiter_3616_, lean_object* v_ended_3617_, lean_object* v_knownSize_3618_, lean_object* v_pendingIncomplete_3619_, uint8_t v_closeAfterProducer_3620_, uint8_t v_a_3621_, lean_object* v_____r_3622_, lean_object* v___y_3623_){
_start:
{
lean_object* v___f_3625_; lean_object* v___x_3626_; lean_object* v___x_3627_; lean_object* v___x_3628_; lean_object* v___x_3629_; lean_object* v___x_3630_; lean_object* v___x_3631_; lean_object* v___x_3632_; 
lean_inc(v___y_3623_);
v___f_3625_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_recvSelector___lam__1___boxed), 3, 1);
lean_closure_set(v___f_3625_, 0, v___y_3623_);
v___x_3626_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3626_, 0, v_waiter_3613_);
v___x_3627_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3627_, 0, v___x_3626_);
v___x_3628_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_3628_, 0, v_pendingProducer_3614_);
lean_ctor_set(v___x_3628_, 1, v___x_3627_);
lean_ctor_set(v___x_3628_, 2, v_interestWaiter_3615_);
lean_ctor_set(v___x_3628_, 3, v_closedWaiter_3616_);
lean_ctor_set(v___x_3628_, 4, v_ended_3617_);
lean_ctor_set(v___x_3628_, 5, v_knownSize_3618_);
lean_ctor_set(v___x_3628_, 6, v_pendingIncomplete_3619_);
lean_ctor_set_uint8(v___x_3628_, sizeof(void*)*7, v_closeAfterProducer_3620_);
v___x_3629_ = lean_unsigned_to_nat(0u);
v___x_3630_ = lean_st_ref_swap(v___y_3623_, v___x_3628_);
lean_dec(v___x_3630_);
v___x_3631_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_3632_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3629_, v_a_3621_, v___x_3631_, v___f_3625_);
return v___x_3632_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__0___boxed(lean_object* v_waiter_3633_, lean_object* v_pendingProducer_3634_, lean_object* v_interestWaiter_3635_, lean_object* v_closedWaiter_3636_, lean_object* v_ended_3637_, lean_object* v_knownSize_3638_, lean_object* v_pendingIncomplete_3639_, lean_object* v_closeAfterProducer_3640_, lean_object* v_a_3641_, lean_object* v_____r_3642_, lean_object* v___y_3643_, lean_object* v___y_3644_){
_start:
{
uint8_t v_closeAfterProducer_boxed_3645_; uint8_t v_a_3800__boxed_3646_; lean_object* v_res_3647_; 
v_closeAfterProducer_boxed_3645_ = lean_unbox(v_closeAfterProducer_3640_);
v_a_3800__boxed_3646_ = lean_unbox(v_a_3641_);
v_res_3647_ = l_Std_Http_Body_Stream_recvSelector___lam__0(v_waiter_3633_, v_pendingProducer_3634_, v_interestWaiter_3635_, v_closedWaiter_3636_, v_ended_3637_, v_knownSize_3638_, v_pendingIncomplete_3639_, v_closeAfterProducer_boxed_3645_, v_a_3800__boxed_3646_, v_____r_3642_, v___y_3643_);
lean_dec(v___y_3643_);
return v_res_3647_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__3(lean_object* v_waiter_3652_, uint8_t v_a_3653_, lean_object* v___y_3654_, lean_object* v_x_3655_){
_start:
{
if (lean_ptr_tag(v_x_3655_) == 0)
{
lean_object* v_a_3657_; lean_object* v___x_3659_; uint8_t v_isShared_3660_; uint8_t v_isSharedCheck_3665_; 
lean_dec_ref(v_waiter_3652_);
v_a_3657_ = lean_ctor_get(v_x_3655_, 0);
v_isSharedCheck_3665_ = !lean_is_exclusive(v_x_3655_);
if (v_isSharedCheck_3665_ == 0)
{
v___x_3659_ = v_x_3655_;
v_isShared_3660_ = v_isSharedCheck_3665_;
goto v_resetjp_3658_;
}
else
{
lean_inc(v_a_3657_);
lean_dec(v_x_3655_);
v___x_3659_ = lean_box(0);
v_isShared_3660_ = v_isSharedCheck_3665_;
goto v_resetjp_3658_;
}
v_resetjp_3658_:
{
lean_object* v___x_3662_; 
if (v_isShared_3660_ == 0)
{
v___x_3662_ = v___x_3659_;
goto v_reusejp_3661_;
}
else
{
lean_object* v_reuseFailAlloc_3664_; 
v_reuseFailAlloc_3664_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3664_, 0, v_a_3657_);
v___x_3662_ = v_reuseFailAlloc_3664_;
goto v_reusejp_3661_;
}
v_reusejp_3661_:
{
lean_object* v___x_3663_; 
v___x_3663_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3663_, 0, v___x_3662_);
return v___x_3663_;
}
}
}
else
{
lean_object* v_a_3666_; lean_object* v_pendingProducer_3667_; lean_object* v_pendingConsumer_3668_; lean_object* v_interestWaiter_3669_; lean_object* v_closedWaiter_3670_; lean_object* v_ended_3671_; lean_object* v_knownSize_3672_; lean_object* v_pendingIncomplete_3673_; uint8_t v_closeAfterProducer_3674_; lean_object* v___x_3675_; lean_object* v___x_3676_; lean_object* v___f_3677_; 
v_a_3666_ = lean_ctor_get(v_x_3655_, 0);
lean_inc(v_a_3666_);
lean_dec_ref_known(v_x_3655_, 1);
v_pendingProducer_3667_ = lean_ctor_get(v_a_3666_, 0);
lean_inc_n(v_pendingProducer_3667_, 2);
v_pendingConsumer_3668_ = lean_ctor_get(v_a_3666_, 1);
lean_inc(v_pendingConsumer_3668_);
v_interestWaiter_3669_ = lean_ctor_get(v_a_3666_, 2);
lean_inc_n(v_interestWaiter_3669_, 2);
v_closedWaiter_3670_ = lean_ctor_get(v_a_3666_, 3);
lean_inc_n(v_closedWaiter_3670_, 2);
v_ended_3671_ = lean_ctor_get(v_a_3666_, 4);
lean_inc_n(v_ended_3671_, 2);
v_knownSize_3672_ = lean_ctor_get(v_a_3666_, 5);
lean_inc_n(v_knownSize_3672_, 2);
v_pendingIncomplete_3673_ = lean_ctor_get(v_a_3666_, 6);
lean_inc_n(v_pendingIncomplete_3673_, 2);
v_closeAfterProducer_3674_ = lean_ctor_get_uint8(v_a_3666_, sizeof(void*)*7);
lean_dec(v_a_3666_);
v___x_3675_ = lean_box(v_closeAfterProducer_3674_);
v___x_3676_ = lean_box(v_a_3653_);
lean_inc_ref(v_waiter_3652_);
v___f_3677_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_recvSelector___lam__0___boxed), 12, 9);
lean_closure_set(v___f_3677_, 0, v_waiter_3652_);
lean_closure_set(v___f_3677_, 1, v_pendingProducer_3667_);
lean_closure_set(v___f_3677_, 2, v_interestWaiter_3669_);
lean_closure_set(v___f_3677_, 3, v_closedWaiter_3670_);
lean_closure_set(v___f_3677_, 4, v_ended_3671_);
lean_closure_set(v___f_3677_, 5, v_knownSize_3672_);
lean_closure_set(v___f_3677_, 6, v_pendingIncomplete_3673_);
lean_closure_set(v___f_3677_, 7, v___x_3675_);
lean_closure_set(v___f_3677_, 8, v___x_3676_);
if (!lean_is_scalar(v_pendingConsumer_3668_))
{
lean_object* v___f_3680_; lean_object* v___x_3681_; lean_object* v___x_3682_; lean_object* v___x_3683_; 
lean_dec_ref_known(v_pendingConsumer_3668_, 1);
lean_dec(v_pendingIncomplete_3673_);
lean_dec(v_knownSize_3672_);
lean_dec(v_ended_3671_);
lean_dec(v_closedWaiter_3670_);
lean_dec(v_interestWaiter_3669_);
lean_dec(v_pendingProducer_3667_);
lean_dec_ref(v_waiter_3652_);
lean_inc(v___y_3654_);
v___f_3680_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__4___boxed), 4, 2);
lean_closure_set(v___f_3680_, 0, v___f_3677_);
lean_closure_set(v___f_3680_, 1, v___y_3654_);
v___x_3681_ = lean_unsigned_to_nat(0u);
v___x_3682_ = ((lean_object*)(l_Std_Http_Body_Stream_recvSelector___lam__3___closed__1));
v___x_3683_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3681_, v_a_3653_, v___x_3682_, v___f_3680_);
return v___x_3683_;
}
else
{
lean_object* v___x_3678_; lean_object* v___x_3679_; 
lean_dec_ref(v___f_3677_);
v___x_3678_ = lean_box(0);
v___x_3679_ = l_Std_Http_Body_Stream_recvSelector___lam__0(v_waiter_3652_, v_pendingProducer_3667_, v_interestWaiter_3669_, v_closedWaiter_3670_, v_ended_3671_, v_knownSize_3672_, v_pendingIncomplete_3673_, v_closeAfterProducer_3674_, v_a_3653_, v___x_3678_, v___y_3654_);
return v___x_3679_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__3___boxed(lean_object* v_waiter_3684_, lean_object* v_a_3685_, lean_object* v___y_3686_, lean_object* v_x_3687_, lean_object* v___y_3688_){
_start:
{
uint8_t v_a_3841__boxed_3689_; lean_object* v_res_3690_; 
v_a_3841__boxed_3689_ = lean_unbox(v_a_3685_);
v_res_3690_ = l_Std_Http_Body_Stream_recvSelector___lam__3(v_waiter_3684_, v_a_3841__boxed_3689_, v___y_3686_, v_x_3687_);
lean_dec(v___y_3686_);
return v_res_3690_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__4(lean_object* v_waiter_3691_, lean_object* v___y_3692_, lean_object* v_x_3693_){
_start:
{
if (lean_ptr_tag(v_x_3693_) == 0)
{
lean_object* v_a_3695_; lean_object* v___x_3697_; uint8_t v_isShared_3698_; uint8_t v_isSharedCheck_3703_; 
lean_dec_ref(v_waiter_3691_);
v_a_3695_ = lean_ctor_get(v_x_3693_, 0);
v_isSharedCheck_3703_ = !lean_is_exclusive(v_x_3693_);
if (v_isSharedCheck_3703_ == 0)
{
v___x_3697_ = v_x_3693_;
v_isShared_3698_ = v_isSharedCheck_3703_;
goto v_resetjp_3696_;
}
else
{
lean_inc(v_a_3695_);
lean_dec(v_x_3693_);
v___x_3697_ = lean_box(0);
v_isShared_3698_ = v_isSharedCheck_3703_;
goto v_resetjp_3696_;
}
v_resetjp_3696_:
{
lean_object* v___x_3700_; 
if (v_isShared_3698_ == 0)
{
v___x_3700_ = v___x_3697_;
goto v_reusejp_3699_;
}
else
{
lean_object* v_reuseFailAlloc_3702_; 
v_reuseFailAlloc_3702_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3702_, 0, v_a_3695_);
v___x_3700_ = v_reuseFailAlloc_3702_;
goto v_reusejp_3699_;
}
v_reusejp_3699_:
{
lean_object* v___x_3701_; 
v___x_3701_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3701_, 0, v___x_3700_);
return v___x_3701_;
}
}
}
else
{
lean_object* v_a_3704_; lean_object* v___x_3706_; uint8_t v_isShared_3707_; uint8_t v_isSharedCheck_3720_; 
v_a_3704_ = lean_ctor_get(v_x_3693_, 0);
v_isSharedCheck_3720_ = !lean_is_exclusive(v_x_3693_);
if (v_isSharedCheck_3720_ == 0)
{
v___x_3706_ = v_x_3693_;
v_isShared_3707_ = v_isSharedCheck_3720_;
goto v_resetjp_3705_;
}
else
{
lean_inc(v_a_3704_);
lean_dec(v_x_3693_);
v___x_3706_ = lean_box(0);
v_isShared_3707_ = v_isSharedCheck_3720_;
goto v_resetjp_3705_;
}
v_resetjp_3705_:
{
uint8_t v___x_3708_; 
v___x_3708_ = lean_unbox(v_a_3704_);
if (v___x_3708_ == 0)
{
lean_object* v___f_3709_; lean_object* v___x_3710_; lean_object* v___x_3711_; lean_object* v___x_3713_; 
lean_inc(v___y_3692_);
lean_inc(v_a_3704_);
v___f_3709_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_recvSelector___lam__3___boxed), 5, 3);
lean_closure_set(v___f_3709_, 0, v_waiter_3691_);
lean_closure_set(v___f_3709_, 1, v_a_3704_);
lean_closure_set(v___f_3709_, 2, v___y_3692_);
v___x_3710_ = lean_unsigned_to_nat(0u);
v___x_3711_ = lean_st_ref_get(v___y_3692_);
if (v_isShared_3707_ == 0)
{
lean_ctor_set(v___x_3706_, 0, v___x_3711_);
v___x_3713_ = v___x_3706_;
goto v_reusejp_3712_;
}
else
{
lean_object* v_reuseFailAlloc_3717_; 
v_reuseFailAlloc_3717_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3717_, 0, v___x_3711_);
v___x_3713_ = v_reuseFailAlloc_3717_;
goto v_reusejp_3712_;
}
v_reusejp_3712_:
{
lean_object* v___x_3714_; uint8_t v___x_3715_; lean_object* v___x_3716_; 
v___x_3714_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3714_, 0, v___x_3713_);
v___x_3715_ = lean_unbox(v_a_3704_);
lean_dec(v_a_3704_);
v___x_3716_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3710_, v___x_3715_, v___x_3714_, v___f_3709_);
return v___x_3716_;
}
}
else
{
lean_object* v___f_3718_; lean_object* v___x_3719_; 
lean_del_object(v___x_3706_);
lean_dec(v_a_3704_);
v___f_3718_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6___closed__0));
v___x_3719_ = l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1(v_waiter_3691_, v___f_3718_, v___y_3692_);
return v___x_3719_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__4___boxed(lean_object* v_waiter_3721_, lean_object* v___y_3722_, lean_object* v_x_3723_, lean_object* v___y_3724_){
_start:
{
lean_object* v_res_3725_; 
v_res_3725_ = l_Std_Http_Body_Stream_recvSelector___lam__4(v_waiter_3721_, v___y_3722_, v_x_3723_);
lean_dec(v___y_3722_);
return v_res_3725_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__2(lean_object* v___y_3726_, lean_object* v___f_3727_, lean_object* v_x_3728_){
_start:
{
if (lean_ptr_tag(v_x_3728_) == 0)
{
lean_object* v___x_3730_; 
lean_dec_ref(v___f_3727_);
v___x_3730_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3730_, 0, v_x_3728_);
return v___x_3730_;
}
else
{
lean_object* v___x_3731_; uint8_t v___x_3732_; lean_object* v___x_3733_; lean_object* v___x_3734_; 
lean_dec_ref_known(v_x_3728_, 1);
v___x_3731_ = lean_unsigned_to_nat(0u);
v___x_3732_ = 0;
v___x_3733_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0(v___y_3726_);
v___x_3734_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3731_, v___x_3732_, v___x_3733_, v___f_3727_);
return v___x_3734_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__2___boxed(lean_object* v___y_3735_, lean_object* v___f_3736_, lean_object* v_x_3737_, lean_object* v___y_3738_){
_start:
{
lean_object* v_res_3739_; 
v_res_3739_ = l_Std_Http_Body_Stream_recvSelector___lam__2(v___y_3735_, v___f_3736_, v_x_3737_);
lean_dec(v___y_3735_);
return v_res_3739_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__5(lean_object* v_waiter_3740_, lean_object* v___y_3741_){
_start:
{
lean_object* v___f_3743_; lean_object* v___f_3744_; lean_object* v___x_3745_; uint8_t v___x_3746_; lean_object* v___x_3747_; lean_object* v___x_3748_; 
lean_inc_n(v___y_3741_, 2);
v___f_3743_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_recvSelector___lam__4___boxed), 4, 2);
lean_closure_set(v___f_3743_, 0, v_waiter_3740_);
lean_closure_set(v___f_3743_, 1, v___y_3741_);
v___f_3744_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_recvSelector___lam__2___boxed), 4, 2);
lean_closure_set(v___f_3744_, 0, v___y_3741_);
lean_closure_set(v___f_3744_, 1, v___f_3743_);
v___x_3745_ = lean_unsigned_to_nat(0u);
v___x_3746_ = 0;
v___x_3747_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_3741_);
v___x_3748_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3745_, v___x_3746_, v___x_3747_, v___f_3744_);
return v___x_3748_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__5___boxed(lean_object* v_waiter_3749_, lean_object* v___y_3750_, lean_object* v___y_3751_){
_start:
{
lean_object* v_res_3752_; 
v_res_3752_ = l_Std_Http_Body_Stream_recvSelector___lam__5(v_waiter_3749_, v___y_3750_);
lean_dec(v___y_3750_);
return v_res_3752_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__6(lean_object* v_stream_3753_, lean_object* v_waiter_3754_){
_start:
{
lean_object* v___f_3756_; lean_object* v___x_3757_; 
v___f_3756_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_recvSelector___lam__5___boxed), 3, 1);
lean_closure_set(v___f_3756_, 0, v_waiter_3754_);
v___x_3757_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_3753_, v___f_3756_);
return v___x_3757_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__6___boxed(lean_object* v_stream_3758_, lean_object* v_waiter_3759_, lean_object* v___y_3760_){
_start:
{
lean_object* v_res_3761_; 
v_res_3761_ = l_Std_Http_Body_Stream_recvSelector___lam__6(v_stream_3758_, v_waiter_3759_);
return v_res_3761_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector(lean_object* v_stream_3763_){
_start:
{
lean_object* v___f_3764_; lean_object* v___f_3765_; lean_object* v___f_3766_; lean_object* v___x_3767_; lean_object* v___x_3768_; lean_object* v___x_3769_; 
v___f_3764_ = ((lean_object*)(l_Std_Http_Body_Stream_recvSelector___closed__0));
lean_inc_ref_n(v_stream_3763_, 2);
v___f_3765_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_recvSelector___lam__6___boxed), 3, 1);
lean_closure_set(v___f_3765_, 0, v_stream_3763_);
v___f_3766_ = ((lean_object*)(l_Std_Http_Body_Stream_tryRecvBody___closed__1));
v___x_3767_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___boxed), 5, 4);
lean_closure_set(v___x_3767_, 0, lean_box(0));
lean_closure_set(v___x_3767_, 1, lean_box(0));
lean_closure_set(v___x_3767_, 2, v_stream_3763_);
lean_closure_set(v___x_3767_, 3, v___f_3766_);
v___x_3768_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___boxed), 5, 4);
lean_closure_set(v___x_3768_, 0, lean_box(0));
lean_closure_set(v___x_3768_, 1, lean_box(0));
lean_closure_set(v___x_3768_, 2, v_stream_3763_);
lean_closure_set(v___x_3768_, 3, v___f_3764_);
v___x_3769_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3769_, 0, v___x_3767_);
lean_ctor_set(v___x_3769_, 1, v___f_3765_);
lean_ctor_set(v___x_3769_, 2, v___x_3768_);
return v___x_3769_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___redArg___lam__0(lean_object* v_step_3770_, lean_object* v_acc_3771_, lean_object* v_x_3772_){
_start:
{
if (lean_ptr_tag(v_x_3772_) == 0)
{
lean_object* v_a_3774_; lean_object* v___x_3776_; uint8_t v_isShared_3777_; uint8_t v_isSharedCheck_3782_; 
lean_dec(v_acc_3771_);
lean_dec_ref(v_step_3770_);
v_a_3774_ = lean_ctor_get(v_x_3772_, 0);
v_isSharedCheck_3782_ = !lean_is_exclusive(v_x_3772_);
if (v_isSharedCheck_3782_ == 0)
{
v___x_3776_ = v_x_3772_;
v_isShared_3777_ = v_isSharedCheck_3782_;
goto v_resetjp_3775_;
}
else
{
lean_inc(v_a_3774_);
lean_dec(v_x_3772_);
v___x_3776_ = lean_box(0);
v_isShared_3777_ = v_isSharedCheck_3782_;
goto v_resetjp_3775_;
}
v_resetjp_3775_:
{
lean_object* v___x_3779_; 
if (v_isShared_3777_ == 0)
{
v___x_3779_ = v___x_3776_;
goto v_reusejp_3778_;
}
else
{
lean_object* v_reuseFailAlloc_3781_; 
v_reuseFailAlloc_3781_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3781_, 0, v_a_3774_);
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
else
{
lean_object* v_a_3783_; lean_object* v___x_3785_; uint8_t v_isShared_3786_; uint8_t v_isSharedCheck_3794_; 
v_a_3783_ = lean_ctor_get(v_x_3772_, 0);
v_isSharedCheck_3794_ = !lean_is_exclusive(v_x_3772_);
if (v_isSharedCheck_3794_ == 0)
{
v___x_3785_ = v_x_3772_;
v_isShared_3786_ = v_isSharedCheck_3794_;
goto v_resetjp_3784_;
}
else
{
lean_inc(v_a_3783_);
lean_dec(v_x_3772_);
v___x_3785_ = lean_box(0);
v_isShared_3786_ = v_isSharedCheck_3794_;
goto v_resetjp_3784_;
}
v_resetjp_3784_:
{
if (lean_obj_tag(v_a_3783_) == 1)
{
lean_object* v_val_3787_; lean_object* v___x_3788_; 
lean_del_object(v___x_3785_);
v_val_3787_ = lean_ctor_get(v_a_3783_, 0);
lean_inc(v_val_3787_);
lean_dec_ref_known(v_a_3783_, 1);
v___x_3788_ = lean_apply_3(v_step_3770_, v_val_3787_, v_acc_3771_, lean_box(0));
return v___x_3788_;
}
else
{
lean_object* v___x_3789_; lean_object* v___x_3791_; 
lean_dec(v_a_3783_);
lean_dec_ref(v_step_3770_);
v___x_3789_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3789_, 0, v_acc_3771_);
if (v_isShared_3786_ == 0)
{
lean_ctor_set(v___x_3785_, 0, v___x_3789_);
v___x_3791_ = v___x_3785_;
goto v_reusejp_3790_;
}
else
{
lean_object* v_reuseFailAlloc_3793_; 
v_reuseFailAlloc_3793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3793_, 0, v___x_3789_);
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
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___redArg___lam__0___boxed(lean_object* v_step_3795_, lean_object* v_acc_3796_, lean_object* v_x_3797_, lean_object* v___y_3798_){
_start:
{
lean_object* v_res_3799_; 
v_res_3799_ = l_Std_Http_Body_Stream_forIn___redArg___lam__0(v_step_3795_, v_acc_3796_, v_x_3797_);
return v_res_3799_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___redArg___lam__1(lean_object* v_step_3800_, lean_object* v_stream_3801_, lean_object* v_x_3802_, lean_object* v_acc_3803_){
_start:
{
lean_object* v___f_3805_; lean_object* v___x_3806_; uint8_t v___x_3807_; lean_object* v___x_3808_; lean_object* v___x_3809_; 
v___f_3805_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_forIn___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_3805_, 0, v_step_3800_);
lean_closure_set(v___f_3805_, 1, v_acc_3803_);
v___x_3806_ = lean_unsigned_to_nat(0u);
v___x_3807_ = 0;
v___x_3808_ = l_Std_Http_Body_Stream_recv(v_stream_3801_);
v___x_3809_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3806_, v___x_3807_, v___x_3808_, v___f_3805_);
return v___x_3809_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___redArg___lam__1___boxed(lean_object* v_step_3810_, lean_object* v_stream_3811_, lean_object* v_x_3812_, lean_object* v_acc_3813_, lean_object* v___y_3814_){
_start:
{
lean_object* v_res_3815_; 
v_res_3815_ = l_Std_Http_Body_Stream_forIn___redArg___lam__1(v_step_3810_, v_stream_3811_, v_x_3812_, v_acc_3813_);
return v_res_3815_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___redArg___lam__2(lean_object* v___x_3816_, lean_object* v_x_3817_){
_start:
{
lean_object* v___x_3818_; lean_object* v___x_3819_; 
v___x_3818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3818_, 0, v___x_3816_);
lean_ctor_set(v___x_3818_, 1, v___x_3816_);
v___x_3819_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3819_, 0, v___x_3818_);
return v___x_3819_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___redArg(lean_object* v_stream_3822_, lean_object* v_acc_3823_, lean_object* v_step_3824_){
_start:
{
lean_object* v___f_3826_; lean_object* v___x_3827_; lean_object* v___x_3828_; lean_object* v___f_3829_; lean_object* v___x_3830_; 
v___f_3826_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_forIn___redArg___lam__1___boxed), 5, 2);
lean_closure_set(v___f_3826_, 0, v_step_3824_);
lean_closure_set(v___f_3826_, 1, v_stream_3822_);
v___x_3827_ = lean_unsigned_to_nat(0u);
v___x_3828_ = lean_box(0);
v___f_3829_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn___redArg___closed__0));
v___x_3830_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_3829_, v___f_3826_, v___x_3827_, v___x_3828_, v_acc_3823_);
return v___x_3830_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___redArg___boxed(lean_object* v_stream_3831_, lean_object* v_acc_3832_, lean_object* v_step_3833_, lean_object* v_a_3834_){
_start:
{
lean_object* v_res_3835_; 
v_res_3835_ = l_Std_Http_Body_Stream_forIn___redArg(v_stream_3831_, v_acc_3832_, v_step_3833_);
return v_res_3835_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn(lean_object* v_00_u03b2_3836_, lean_object* v_stream_3837_, lean_object* v_acc_3838_, lean_object* v_step_3839_){
_start:
{
lean_object* v___f_3841_; lean_object* v___x_3842_; lean_object* v___x_3843_; lean_object* v___f_3844_; lean_object* v___x_3845_; 
v___f_3841_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_forIn___redArg___lam__1___boxed), 5, 2);
lean_closure_set(v___f_3841_, 0, v_step_3839_);
lean_closure_set(v___f_3841_, 1, v_stream_3837_);
v___x_3842_ = lean_unsigned_to_nat(0u);
v___x_3843_ = lean_box(0);
v___f_3844_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn___redArg___closed__0));
v___x_3845_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_3844_, v___f_3841_, v___x_3842_, v___x_3843_, v_acc_3838_);
return v___x_3845_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___boxed(lean_object* v_00_u03b2_3846_, lean_object* v_stream_3847_, lean_object* v_acc_3848_, lean_object* v_step_3849_, lean_object* v_a_3850_){
_start:
{
lean_object* v_res_3851_; 
v_res_3851_ = l_Std_Http_Body_Stream_forIn(v_00_u03b2_3846_, v_stream_3847_, v_acc_3848_, v_step_3849_);
return v_res_3851_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__0(lean_object* v___y_3852_){
_start:
{
lean_object* v___x_3854_; lean_object* v___x_3855_; 
v___x_3854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3854_, 0, v___y_3852_);
v___x_3855_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3855_, 0, v___x_3854_);
return v___x_3855_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__0___boxed(lean_object* v___y_3856_, lean_object* v___y_3857_){
_start:
{
lean_object* v_res_3858_; 
v_res_3858_ = l_Std_Http_Body_Stream_forIn_x27___redArg___lam__0(v___y_3856_);
return v_res_3858_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__1(lean_object* v_x_3859_){
_start:
{
lean_object* v___x_3861_; 
v___x_3861_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4___closed__0));
return v___x_3861_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__1___boxed(lean_object* v_x_3862_, lean_object* v___y_3863_){
_start:
{
lean_object* v_res_3864_; 
v_res_3864_ = l_Std_Http_Body_Stream_forIn_x27___redArg___lam__1(v_x_3862_);
return v_res_3864_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__2(lean_object* v_x_3865_){
_start:
{
if (lean_ptr_tag(v_x_3865_) == 0)
{
lean_object* v_a_3867_; lean_object* v___x_3869_; uint8_t v_isShared_3870_; uint8_t v_isSharedCheck_3875_; 
v_a_3867_ = lean_ctor_get(v_x_3865_, 0);
v_isSharedCheck_3875_ = !lean_is_exclusive(v_x_3865_);
if (v_isSharedCheck_3875_ == 0)
{
v___x_3869_ = v_x_3865_;
v_isShared_3870_ = v_isSharedCheck_3875_;
goto v_resetjp_3868_;
}
else
{
lean_inc(v_a_3867_);
lean_dec(v_x_3865_);
v___x_3869_ = lean_box(0);
v_isShared_3870_ = v_isSharedCheck_3875_;
goto v_resetjp_3868_;
}
v_resetjp_3868_:
{
lean_object* v___x_3872_; 
if (v_isShared_3870_ == 0)
{
v___x_3872_ = v___x_3869_;
goto v_reusejp_3871_;
}
else
{
lean_object* v_reuseFailAlloc_3874_; 
v_reuseFailAlloc_3874_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3874_, 0, v_a_3867_);
v___x_3872_ = v_reuseFailAlloc_3874_;
goto v_reusejp_3871_;
}
v_reusejp_3871_:
{
lean_object* v___x_3873_; 
v___x_3873_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3873_, 0, v___x_3872_);
return v___x_3873_;
}
}
}
else
{
lean_object* v_a_3876_; lean_object* v___x_3878_; uint8_t v_isShared_3879_; uint8_t v_isSharedCheck_3886_; 
v_a_3876_ = lean_ctor_get(v_x_3865_, 0);
v_isSharedCheck_3886_ = !lean_is_exclusive(v_x_3865_);
if (v_isSharedCheck_3886_ == 0)
{
v___x_3878_ = v_x_3865_;
v_isShared_3879_ = v_isSharedCheck_3886_;
goto v_resetjp_3877_;
}
else
{
lean_inc(v_a_3876_);
lean_dec(v_x_3865_);
v___x_3878_ = lean_box(0);
v_isShared_3879_ = v_isSharedCheck_3886_;
goto v_resetjp_3877_;
}
v_resetjp_3877_:
{
lean_object* v_token_3880_; lean_object* v___x_3881_; lean_object* v___x_3883_; 
v_token_3880_ = lean_ctor_get(v_a_3876_, 1);
lean_inc_ref(v_token_3880_);
lean_dec(v_a_3876_);
v___x_3881_ = l_Std_CancellationToken_selector(v_token_3880_);
if (v_isShared_3879_ == 0)
{
lean_ctor_set(v___x_3878_, 0, v___x_3881_);
v___x_3883_ = v___x_3878_;
goto v_reusejp_3882_;
}
else
{
lean_object* v_reuseFailAlloc_3885_; 
v_reuseFailAlloc_3885_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3885_, 0, v___x_3881_);
v___x_3883_ = v_reuseFailAlloc_3885_;
goto v_reusejp_3882_;
}
v_reusejp_3882_:
{
lean_object* v___x_3884_; 
v___x_3884_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3884_, 0, v___x_3883_);
return v___x_3884_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__2___boxed(lean_object* v_x_3887_, lean_object* v___y_3888_){
_start:
{
lean_object* v_res_3889_; 
v_res_3889_ = l_Std_Http_Body_Stream_forIn_x27___redArg___lam__2(v_x_3887_);
return v_res_3889_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__3(lean_object* v_step_3890_, lean_object* v_b_3891_, lean_object* v_a_3892_, lean_object* v_x_3893_){
_start:
{
if (lean_ptr_tag(v_x_3893_) == 0)
{
lean_object* v_a_3895_; lean_object* v___x_3897_; uint8_t v_isShared_3898_; uint8_t v_isSharedCheck_3903_; 
lean_dec(v_b_3891_);
lean_dec_ref(v_step_3890_);
v_a_3895_ = lean_ctor_get(v_x_3893_, 0);
v_isSharedCheck_3903_ = !lean_is_exclusive(v_x_3893_);
if (v_isSharedCheck_3903_ == 0)
{
v___x_3897_ = v_x_3893_;
v_isShared_3898_ = v_isSharedCheck_3903_;
goto v_resetjp_3896_;
}
else
{
lean_inc(v_a_3895_);
lean_dec(v_x_3893_);
v___x_3897_ = lean_box(0);
v_isShared_3898_ = v_isSharedCheck_3903_;
goto v_resetjp_3896_;
}
v_resetjp_3896_:
{
lean_object* v___x_3900_; 
if (v_isShared_3898_ == 0)
{
v___x_3900_ = v___x_3897_;
goto v_reusejp_3899_;
}
else
{
lean_object* v_reuseFailAlloc_3902_; 
v_reuseFailAlloc_3902_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3902_, 0, v_a_3895_);
v___x_3900_ = v_reuseFailAlloc_3902_;
goto v_reusejp_3899_;
}
v_reusejp_3899_:
{
lean_object* v___x_3901_; 
v___x_3901_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3901_, 0, v___x_3900_);
return v___x_3901_;
}
}
}
else
{
lean_object* v_a_3904_; lean_object* v___x_3906_; uint8_t v_isShared_3907_; uint8_t v_isSharedCheck_3915_; 
v_a_3904_ = lean_ctor_get(v_x_3893_, 0);
v_isSharedCheck_3915_ = !lean_is_exclusive(v_x_3893_);
if (v_isSharedCheck_3915_ == 0)
{
v___x_3906_ = v_x_3893_;
v_isShared_3907_ = v_isSharedCheck_3915_;
goto v_resetjp_3905_;
}
else
{
lean_inc(v_a_3904_);
lean_dec(v_x_3893_);
v___x_3906_ = lean_box(0);
v_isShared_3907_ = v_isSharedCheck_3915_;
goto v_resetjp_3905_;
}
v_resetjp_3905_:
{
if (lean_obj_tag(v_a_3904_) == 1)
{
lean_object* v_val_3908_; lean_object* v___x_3909_; 
lean_del_object(v___x_3906_);
v_val_3908_ = lean_ctor_get(v_a_3904_, 0);
lean_inc(v_val_3908_);
lean_dec_ref_known(v_a_3904_, 1);
lean_inc_ref(v_a_3892_);
v___x_3909_ = lean_apply_4(v_step_3890_, v_val_3908_, v_b_3891_, v_a_3892_, lean_box(0));
return v___x_3909_;
}
else
{
lean_object* v___x_3910_; lean_object* v___x_3912_; 
lean_dec(v_a_3904_);
lean_dec_ref(v_step_3890_);
v___x_3910_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3910_, 0, v_b_3891_);
if (v_isShared_3907_ == 0)
{
lean_ctor_set(v___x_3906_, 0, v___x_3910_);
v___x_3912_ = v___x_3906_;
goto v_reusejp_3911_;
}
else
{
lean_object* v_reuseFailAlloc_3914_; 
v_reuseFailAlloc_3914_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3914_, 0, v___x_3910_);
v___x_3912_ = v_reuseFailAlloc_3914_;
goto v_reusejp_3911_;
}
v_reusejp_3911_:
{
lean_object* v___x_3913_; 
v___x_3913_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3913_, 0, v___x_3912_);
return v___x_3913_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__3___boxed(lean_object* v_step_3916_, lean_object* v_b_3917_, lean_object* v_a_3918_, lean_object* v_x_3919_, lean_object* v___y_3920_){
_start:
{
lean_object* v_res_3921_; 
v_res_3921_ = l_Std_Http_Body_Stream_forIn_x27___redArg___lam__3(v_step_3916_, v_b_3917_, v_a_3918_, v_x_3919_);
lean_dec_ref(v_a_3918_);
return v_res_3921_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__4(lean_object* v_stream_3922_, lean_object* v___f_3923_, lean_object* v___f_3924_, lean_object* v___f_3925_, lean_object* v_x_3926_){
_start:
{
if (lean_ptr_tag(v_x_3926_) == 0)
{
lean_object* v_a_3928_; lean_object* v___x_3930_; uint8_t v_isShared_3931_; uint8_t v_isSharedCheck_3936_; 
lean_dec_ref(v___f_3925_);
lean_dec_ref(v___f_3924_);
lean_dec_ref(v___f_3923_);
lean_dec_ref(v_stream_3922_);
v_a_3928_ = lean_ctor_get(v_x_3926_, 0);
v_isSharedCheck_3936_ = !lean_is_exclusive(v_x_3926_);
if (v_isSharedCheck_3936_ == 0)
{
v___x_3930_ = v_x_3926_;
v_isShared_3931_ = v_isSharedCheck_3936_;
goto v_resetjp_3929_;
}
else
{
lean_inc(v_a_3928_);
lean_dec(v_x_3926_);
v___x_3930_ = lean_box(0);
v_isShared_3931_ = v_isSharedCheck_3936_;
goto v_resetjp_3929_;
}
v_resetjp_3929_:
{
lean_object* v___x_3933_; 
if (v_isShared_3931_ == 0)
{
v___x_3933_ = v___x_3930_;
goto v_reusejp_3932_;
}
else
{
lean_object* v_reuseFailAlloc_3935_; 
v_reuseFailAlloc_3935_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3935_, 0, v_a_3928_);
v___x_3933_ = v_reuseFailAlloc_3935_;
goto v_reusejp_3932_;
}
v_reusejp_3932_:
{
lean_object* v___x_3934_; 
v___x_3934_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3934_, 0, v___x_3933_);
return v___x_3934_;
}
}
}
else
{
lean_object* v_a_3937_; lean_object* v___x_3938_; lean_object* v___x_3939_; lean_object* v___x_3940_; lean_object* v___x_3941_; lean_object* v___x_3942_; lean_object* v___x_3943_; lean_object* v___x_3944_; lean_object* v___x_3945_; uint8_t v___x_3946_; lean_object* v___x_3947_; lean_object* v___x_3948_; 
v_a_3937_ = lean_ctor_get(v_x_3926_, 0);
lean_inc(v_a_3937_);
lean_dec_ref_known(v_x_3926_, 1);
v___x_3938_ = l_Std_Http_Body_Stream_recvSelector(v_stream_3922_);
v___x_3939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3939_, 0, v___x_3938_);
lean_ctor_set(v___x_3939_, 1, v___f_3923_);
v___x_3940_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3940_, 0, v_a_3937_);
lean_ctor_set(v___x_3940_, 1, v___f_3924_);
v___x_3941_ = lean_unsigned_to_nat(2u);
v___x_3942_ = lean_mk_empty_array_with_capacity(v___x_3941_);
v___x_3943_ = lean_array_push(v___x_3942_, v___x_3939_);
v___x_3944_ = lean_array_push(v___x_3943_, v___x_3940_);
v___x_3945_ = lean_unsigned_to_nat(0u);
v___x_3946_ = 0;
v___x_3947_ = l_Std_Async_Selectable_one___redArg(v___x_3944_);
v___x_3948_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3945_, v___x_3946_, v___x_3947_, v___f_3925_);
return v___x_3948_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__4___boxed(lean_object* v_stream_3949_, lean_object* v___f_3950_, lean_object* v___f_3951_, lean_object* v___f_3952_, lean_object* v_x_3953_, lean_object* v___y_3954_){
_start:
{
lean_object* v_res_3955_; 
v_res_3955_ = l_Std_Http_Body_Stream_forIn_x27___redArg___lam__4(v_stream_3949_, v___f_3950_, v___f_3951_, v___f_3952_, v_x_3953_);
return v_res_3955_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__5(lean_object* v_step_3956_, lean_object* v_a_3957_, lean_object* v_stream_3958_, lean_object* v___f_3959_, lean_object* v___f_3960_, lean_object* v___f_3961_, lean_object* v_u_3962_, lean_object* v_b_3963_){
_start:
{
lean_object* v___f_3965_; lean_object* v___f_3966_; lean_object* v___x_3967_; uint8_t v___x_3968_; lean_object* v___x_3969_; lean_object* v___x_3970_; lean_object* v___x_3971_; lean_object* v___x_3972_; 
lean_inc_ref_n(v_a_3957_, 2);
v___f_3965_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_forIn_x27___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_3965_, 0, v_step_3956_);
lean_closure_set(v___f_3965_, 1, v_b_3963_);
lean_closure_set(v___f_3965_, 2, v_a_3957_);
v___f_3966_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_forIn_x27___redArg___lam__4___boxed), 6, 4);
lean_closure_set(v___f_3966_, 0, v_stream_3958_);
lean_closure_set(v___f_3966_, 1, v___f_3959_);
lean_closure_set(v___f_3966_, 2, v___f_3960_);
lean_closure_set(v___f_3966_, 3, v___f_3965_);
v___x_3967_ = lean_unsigned_to_nat(0u);
v___x_3968_ = 0;
v___x_3969_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3969_, 0, v_a_3957_);
v___x_3970_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3970_, 0, v___x_3969_);
v___x_3971_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3967_, v___x_3968_, v___x_3970_, v___f_3961_);
v___x_3972_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3967_, v___x_3968_, v___x_3971_, v___f_3966_);
return v___x_3972_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__5___boxed(lean_object* v_step_3973_, lean_object* v_a_3974_, lean_object* v_stream_3975_, lean_object* v___f_3976_, lean_object* v___f_3977_, lean_object* v___f_3978_, lean_object* v_u_3979_, lean_object* v_b_3980_, lean_object* v___y_3981_){
_start:
{
lean_object* v_res_3982_; 
v_res_3982_ = l_Std_Http_Body_Stream_forIn_x27___redArg___lam__5(v_step_3973_, v_a_3974_, v_stream_3975_, v___f_3976_, v___f_3977_, v___f_3978_, v_u_3979_, v_b_3980_);
lean_dec_ref(v_a_3974_);
return v_res_3982_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg(lean_object* v_stream_3986_, lean_object* v_acc_3987_, lean_object* v_step_3988_, lean_object* v_a_3989_){
_start:
{
lean_object* v___f_3991_; lean_object* v___f_3992_; lean_object* v___f_3993_; lean_object* v___f_3994_; lean_object* v___x_3995_; lean_object* v___x_3996_; lean_object* v___f_3997_; lean_object* v___x_3998_; 
v___f_3991_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn_x27___redArg___closed__0));
v___f_3992_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn_x27___redArg___closed__1));
v___f_3993_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn_x27___redArg___closed__2));
lean_inc_ref(v_a_3989_);
v___f_3994_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_forIn_x27___redArg___lam__5___boxed), 9, 6);
lean_closure_set(v___f_3994_, 0, v_step_3988_);
lean_closure_set(v___f_3994_, 1, v_a_3989_);
lean_closure_set(v___f_3994_, 2, v_stream_3986_);
lean_closure_set(v___f_3994_, 3, v___f_3991_);
lean_closure_set(v___f_3994_, 4, v___f_3992_);
lean_closure_set(v___f_3994_, 5, v___f_3993_);
v___x_3995_ = lean_unsigned_to_nat(0u);
v___x_3996_ = lean_box(0);
v___f_3997_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn___redArg___closed__0));
v___x_3998_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_3997_, v___f_3994_, v___x_3995_, v___x_3996_, v_acc_3987_);
return v___x_3998_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___boxed(lean_object* v_stream_3999_, lean_object* v_acc_4000_, lean_object* v_step_4001_, lean_object* v_a_4002_, lean_object* v_a_4003_){
_start:
{
lean_object* v_res_4004_; 
v_res_4004_ = l_Std_Http_Body_Stream_forIn_x27___redArg(v_stream_3999_, v_acc_4000_, v_step_4001_, v_a_4002_);
lean_dec_ref(v_a_4002_);
return v_res_4004_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27(lean_object* v_00_u03b2_4005_, lean_object* v_stream_4006_, lean_object* v_acc_4007_, lean_object* v_step_4008_, lean_object* v_a_4009_){
_start:
{
lean_object* v___f_4011_; lean_object* v___f_4012_; lean_object* v___f_4013_; lean_object* v___f_4014_; lean_object* v___x_4015_; lean_object* v___x_4016_; lean_object* v___f_4017_; lean_object* v___x_4018_; 
v___f_4011_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn_x27___redArg___closed__0));
v___f_4012_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn_x27___redArg___closed__1));
v___f_4013_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn_x27___redArg___closed__2));
lean_inc_ref(v_a_4009_);
v___f_4014_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_forIn_x27___redArg___lam__5___boxed), 9, 6);
lean_closure_set(v___f_4014_, 0, v_step_4008_);
lean_closure_set(v___f_4014_, 1, v_a_4009_);
lean_closure_set(v___f_4014_, 2, v_stream_4006_);
lean_closure_set(v___f_4014_, 3, v___f_4011_);
lean_closure_set(v___f_4014_, 4, v___f_4012_);
lean_closure_set(v___f_4014_, 5, v___f_4013_);
v___x_4015_ = lean_unsigned_to_nat(0u);
v___x_4016_ = lean_box(0);
v___f_4017_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn___redArg___closed__0));
v___x_4018_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_4017_, v___f_4014_, v___x_4015_, v___x_4016_, v_acc_4007_);
return v___x_4018_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___boxed(lean_object* v_00_u03b2_4019_, lean_object* v_stream_4020_, lean_object* v_acc_4021_, lean_object* v_step_4022_, lean_object* v_a_4023_, lean_object* v_a_4024_){
_start:
{
lean_object* v_res_4025_; 
v_res_4025_ = l_Std_Http_Body_Stream_forIn_x27(v_00_u03b2_4019_, v_stream_4020_, v_acc_4021_, v_step_4022_, v_a_4023_);
lean_dec_ref(v_a_4023_);
return v_res_4025_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1(lean_object* v_x_4035_){
_start:
{
if (lean_ptr_tag(v_x_4035_) == 0)
{
lean_object* v_a_4037_; lean_object* v___x_4039_; uint8_t v_isShared_4040_; uint8_t v_isSharedCheck_4045_; 
v_a_4037_ = lean_ctor_get(v_x_4035_, 0);
v_isSharedCheck_4045_ = !lean_is_exclusive(v_x_4035_);
if (v_isSharedCheck_4045_ == 0)
{
v___x_4039_ = v_x_4035_;
v_isShared_4040_ = v_isSharedCheck_4045_;
goto v_resetjp_4038_;
}
else
{
lean_inc(v_a_4037_);
lean_dec(v_x_4035_);
v___x_4039_ = lean_box(0);
v_isShared_4040_ = v_isSharedCheck_4045_;
goto v_resetjp_4038_;
}
v_resetjp_4038_:
{
lean_object* v___x_4042_; 
if (v_isShared_4040_ == 0)
{
v___x_4042_ = v___x_4039_;
goto v_reusejp_4041_;
}
else
{
lean_object* v_reuseFailAlloc_4044_; 
v_reuseFailAlloc_4044_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4044_, 0, v_a_4037_);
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
else
{
lean_object* v_a_4046_; lean_object* v___x_4048_; uint8_t v_isShared_4049_; uint8_t v_isSharedCheck_4062_; 
v_a_4046_ = lean_ctor_get(v_x_4035_, 0);
v_isSharedCheck_4062_ = !lean_is_exclusive(v_x_4035_);
if (v_isSharedCheck_4062_ == 0)
{
v___x_4048_ = v_x_4035_;
v_isShared_4049_ = v_isSharedCheck_4062_;
goto v_resetjp_4047_;
}
else
{
lean_inc(v_a_4046_);
lean_dec(v_x_4035_);
v___x_4048_ = lean_box(0);
v_isShared_4049_ = v_isSharedCheck_4062_;
goto v_resetjp_4047_;
}
v_resetjp_4047_:
{
if (lean_obj_tag(v_a_4046_) == 1)
{
lean_object* v_val_4050_; lean_object* v___x_4052_; uint8_t v_isShared_4053_; uint8_t v_isSharedCheck_4060_; 
v_val_4050_ = lean_ctor_get(v_a_4046_, 0);
v_isSharedCheck_4060_ = !lean_is_exclusive(v_a_4046_);
if (v_isSharedCheck_4060_ == 0)
{
v___x_4052_ = v_a_4046_;
v_isShared_4053_ = v_isSharedCheck_4060_;
goto v_resetjp_4051_;
}
else
{
lean_inc(v_val_4050_);
lean_dec(v_a_4046_);
v___x_4052_ = lean_box(0);
v_isShared_4053_ = v_isSharedCheck_4060_;
goto v_resetjp_4051_;
}
v_resetjp_4051_:
{
lean_object* v___x_4055_; 
if (v_isShared_4049_ == 0)
{
lean_ctor_set(v___x_4048_, 0, v_val_4050_);
v___x_4055_ = v___x_4048_;
goto v_reusejp_4054_;
}
else
{
lean_object* v_reuseFailAlloc_4059_; 
v_reuseFailAlloc_4059_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4059_, 0, v_val_4050_);
v___x_4055_ = v_reuseFailAlloc_4059_;
goto v_reusejp_4054_;
}
v_reusejp_4054_:
{
lean_object* v___x_4057_; 
if (v_isShared_4053_ == 0)
{
lean_ctor_set_tag(v___x_4052_, 0);
lean_ctor_set(v___x_4052_, 0, v___x_4055_);
v___x_4057_ = v___x_4052_;
goto v_reusejp_4056_;
}
else
{
lean_object* v_reuseFailAlloc_4058_; 
v_reuseFailAlloc_4058_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4058_, 0, v___x_4055_);
v___x_4057_ = v_reuseFailAlloc_4058_;
goto v_reusejp_4056_;
}
v_reusejp_4056_:
{
return v___x_4057_;
}
}
}
}
else
{
lean_object* v___x_4061_; 
lean_del_object(v___x_4048_);
lean_dec(v_a_4046_);
v___x_4061_ = ((lean_object*)(l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1___closed__3));
return v___x_4061_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1___boxed(lean_object* v_x_4063_, lean_object* v___y_4064_){
_start:
{
lean_object* v_res_4065_; 
v_res_4065_ = l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1(v_x_4063_);
return v_res_4065_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__2(lean_object* v_stream_4066_, lean_object* v___f_4067_, lean_object* v_x_4068_){
_start:
{
lean_object* v___x_4070_; uint8_t v___x_4071_; lean_object* v___x_4072_; lean_object* v___x_4073_; 
v___x_4070_ = lean_unsigned_to_nat(0u);
v___x_4071_ = 0;
v___x_4072_ = l_Std_Http_Body_Stream_tryRecvBody(v_stream_4066_);
v___x_4073_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4070_, v___x_4071_, v___x_4072_, v___f_4067_);
return v___x_4073_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__2___boxed(lean_object* v_stream_4074_, lean_object* v___f_4075_, lean_object* v_x_4076_, lean_object* v___y_4077_){
_start:
{
lean_object* v_res_4078_; 
v_res_4078_ = l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__2(v_stream_4074_, v___f_4075_, v_x_4076_);
return v_res_4078_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__0(lean_object* v_stream_4079_, lean_object* v___f_4080_, lean_object* v___f_4081_, lean_object* v_x_4082_){
_start:
{
if (lean_ptr_tag(v_x_4082_) == 0)
{
lean_object* v_a_4084_; lean_object* v___x_4086_; uint8_t v_isShared_4087_; uint8_t v_isSharedCheck_4092_; 
lean_dec_ref(v___f_4081_);
lean_dec_ref(v___f_4080_);
lean_dec_ref(v_stream_4079_);
v_a_4084_ = lean_ctor_get(v_x_4082_, 0);
v_isSharedCheck_4092_ = !lean_is_exclusive(v_x_4082_);
if (v_isSharedCheck_4092_ == 0)
{
v___x_4086_ = v_x_4082_;
v_isShared_4087_ = v_isSharedCheck_4092_;
goto v_resetjp_4085_;
}
else
{
lean_inc(v_a_4084_);
lean_dec(v_x_4082_);
v___x_4086_ = lean_box(0);
v_isShared_4087_ = v_isSharedCheck_4092_;
goto v_resetjp_4085_;
}
v_resetjp_4085_:
{
lean_object* v___x_4089_; 
if (v_isShared_4087_ == 0)
{
v___x_4089_ = v___x_4086_;
goto v_reusejp_4088_;
}
else
{
lean_object* v_reuseFailAlloc_4091_; 
v_reuseFailAlloc_4091_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4091_, 0, v_a_4084_);
v___x_4089_ = v_reuseFailAlloc_4091_;
goto v_reusejp_4088_;
}
v_reusejp_4088_:
{
lean_object* v___x_4090_; 
v___x_4090_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4090_, 0, v___x_4089_);
return v___x_4090_;
}
}
}
else
{
lean_object* v_a_4093_; lean_object* v___x_4094_; lean_object* v___x_4095_; lean_object* v___x_4096_; lean_object* v___x_4097_; lean_object* v___x_4098_; lean_object* v___x_4099_; lean_object* v___x_4100_; lean_object* v___x_4101_; 
v_a_4093_ = lean_ctor_get(v_x_4082_, 0);
lean_inc(v_a_4093_);
lean_dec_ref_known(v_x_4082_, 1);
v___x_4094_ = l_Std_Http_Body_Stream_recvSelector(v_stream_4079_);
v___x_4095_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4095_, 0, v___x_4094_);
lean_ctor_set(v___x_4095_, 1, v___f_4080_);
v___x_4096_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4096_, 0, v_a_4093_);
lean_ctor_set(v___x_4096_, 1, v___f_4081_);
v___x_4097_ = lean_unsigned_to_nat(2u);
v___x_4098_ = lean_mk_empty_array_with_capacity(v___x_4097_);
v___x_4099_ = lean_array_push(v___x_4098_, v___x_4095_);
v___x_4100_ = lean_array_push(v___x_4099_, v___x_4096_);
v___x_4101_ = l_Std_Async_Selectable_one___redArg(v___x_4100_);
return v___x_4101_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__0___boxed(lean_object* v_stream_4102_, lean_object* v___f_4103_, lean_object* v___f_4104_, lean_object* v_x_4105_, lean_object* v___y_4106_){
_start:
{
lean_object* v_res_4107_; 
v_res_4107_ = l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__0(v_stream_4102_, v___f_4103_, v___f_4104_, v_x_4105_);
return v_res_4107_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__3(lean_object* v___f_4108_, lean_object* v___f_4109_, lean_object* v___f_4110_, lean_object* v_stream_4111_, lean_object* v___y_4112_){
_start:
{
lean_object* v___f_4114_; lean_object* v___f_4115_; lean_object* v___x_4116_; uint8_t v___x_4117_; lean_object* v___x_4118_; lean_object* v___x_4119_; lean_object* v___x_4120_; lean_object* v___x_4121_; 
lean_inc_ref(v_stream_4111_);
v___f_4114_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__2___boxed), 4, 2);
lean_closure_set(v___f_4114_, 0, v_stream_4111_);
lean_closure_set(v___f_4114_, 1, v___f_4108_);
v___f_4115_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__0___boxed), 5, 3);
lean_closure_set(v___f_4115_, 0, v_stream_4111_);
lean_closure_set(v___f_4115_, 1, v___f_4109_);
lean_closure_set(v___f_4115_, 2, v___f_4114_);
v___x_4116_ = lean_unsigned_to_nat(0u);
v___x_4117_ = 0;
lean_inc_ref(v___y_4112_);
v___x_4118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4118_, 0, v___y_4112_);
v___x_4119_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4119_, 0, v___x_4118_);
v___x_4120_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4116_, v___x_4117_, v___x_4119_, v___f_4110_);
v___x_4121_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4116_, v___x_4117_, v___x_4120_, v___f_4115_);
return v___x_4121_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__3___boxed(lean_object* v___f_4122_, lean_object* v___f_4123_, lean_object* v___f_4124_, lean_object* v_stream_4125_, lean_object* v___y_4126_, lean_object* v___y_4127_){
_start:
{
lean_object* v_res_4128_; 
v_res_4128_ = l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__3(v___f_4122_, v___f_4123_, v___f_4124_, v_stream_4125_, v___y_4126_);
lean_dec_ref(v___y_4126_);
return v_res_4128_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__1(lean_object* v___f_4135_, lean_object* v_____r_4136_){
_start:
{
lean_object* v___x_4137_; 
v___x_4137_ = lean_apply_1(v___f_4135_, v_____r_4136_);
return v___x_4137_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__2(lean_object* v_inst_4140_, uint64_t v_val_4141_, lean_object* v_toBind_4142_, lean_object* v___f_4143_, lean_object* v_____r_4144_){
_start:
{
lean_object* v_throw_4145_; lean_object* v___x_4146_; lean_object* v___x_4147_; lean_object* v___x_4148_; lean_object* v___x_4149_; lean_object* v___x_4150_; lean_object* v___x_4151_; lean_object* v___x_4152_; lean_object* v___x_4153_; lean_object* v___x_4154_; 
v_throw_4145_ = lean_ctor_get(v_inst_4140_, 0);
lean_inc(v_throw_4145_);
lean_dec_ref(v_inst_4140_);
v___x_4146_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__2___closed__0));
v___x_4147_ = lean_uint64_to_nat(v_val_4141_);
v___x_4148_ = l_Nat_reprFast(v___x_4147_);
lean_dec(v___x_4147_);
v___x_4149_ = lean_string_append(v___x_4146_, v___x_4148_);
lean_dec_ref(v___x_4148_);
v___x_4150_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__2___closed__1));
v___x_4151_ = lean_string_append(v___x_4149_, v___x_4150_);
v___x_4152_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_4152_, 0, v___x_4151_);
v___x_4153_ = lean_apply_2(v_throw_4145_, lean_box(0), v___x_4152_);
v___x_4154_ = lean_apply_4(v_toBind_4142_, lean_box(0), lean_box(0), v___x_4153_, v___f_4143_);
return v___x_4154_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__2___boxed(lean_object* v_inst_4155_, lean_object* v_val_4156_, lean_object* v_toBind_4157_, lean_object* v___f_4158_, lean_object* v_____r_4159_){
_start:
{
uint64_t v_val_252__boxed_4160_; lean_object* v_res_4161_; 
v_val_252__boxed_4160_ = lean_unbox_uint64(v_val_4156_);
lean_dec_ref(v_val_4156_);
v_res_4161_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__2(v_inst_4155_, v_val_252__boxed_4160_, v_toBind_4157_, v___f_4158_, v_____r_4159_);
return v_res_4161_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__3(lean_object* v_pieces_4162_, lean_object* v_size_4163_, lean_object* v_toPure_4164_, lean_object* v_inst_4165_, lean_object* v_inst_4166_, lean_object* v_inst_4167_, lean_object* v_inst_4168_, lean_object* v_stream_4169_, lean_object* v_maximumSize_4170_, lean_object* v_toBind_4171_, lean_object* v_____do__lift_4172_){
_start:
{
if (!lean_is_scalar(v_____do__lift_4172_))
{
lean_object* v_val_4175_; lean_object* v_data_4176_; lean_object* v___x_4177_; lean_object* v_size_4178_; lean_object* v___f_4179_; 
lean_dec(v_toPure_4164_);
v_val_4175_ = lean_ctor_get(v_____do__lift_4172_, 0);
lean_inc(v_val_4175_);
lean_dec_ref_known(v_____do__lift_4172_, 1);
v_data_4176_ = lean_ctor_get(v_val_4175_, 0);
lean_inc_ref_n(v_data_4176_, 2);
lean_dec(v_val_4175_);
v___x_4177_ = lean_byte_array_size(v_data_4176_);
v_size_4178_ = lean_nat_add(v_size_4163_, v___x_4177_);
lean_inc(v_size_4178_);
lean_inc(v_maximumSize_4170_);
lean_inc_ref(v_stream_4169_);
lean_inc(v_inst_4168_);
lean_inc(v_inst_4167_);
lean_inc_ref(v_inst_4166_);
lean_inc_ref(v_inst_4165_);
lean_inc(v_pieces_4162_);
v___f_4179_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__0), 10, 9);
lean_closure_set(v___f_4179_, 0, v_data_4176_);
lean_closure_set(v___f_4179_, 1, v_pieces_4162_);
lean_closure_set(v___f_4179_, 2, v_inst_4165_);
lean_closure_set(v___f_4179_, 3, v_inst_4166_);
lean_closure_set(v___f_4179_, 4, v_inst_4167_);
lean_closure_set(v___f_4179_, 5, v_inst_4168_);
lean_closure_set(v___f_4179_, 6, v_stream_4169_);
lean_closure_set(v___f_4179_, 7, v_maximumSize_4170_);
lean_closure_set(v___f_4179_, 8, v_size_4178_);
if (lean_obj_tag(v_maximumSize_4170_) == 1)
{
lean_object* v_val_4180_; uint64_t v___x_4181_; uint64_t v___x_4182_; uint8_t v___x_4183_; 
v_val_4180_ = lean_ctor_get(v_maximumSize_4170_, 0);
v___x_4181_ = lean_uint64_of_nat(v_size_4178_);
v___x_4182_ = lean_unbox_uint64(v_val_4180_);
v___x_4183_ = lean_uint64_dec_lt(v___x_4182_, v___x_4181_);
if (v___x_4183_ == 0)
{
lean_object* v___x_4184_; lean_object* v___x_4185_; 
lean_dec_ref(v___f_4179_);
lean_dec(v_toBind_4171_);
v___x_4184_ = lean_box(0);
v___x_4185_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__0(v_data_4176_, v_pieces_4162_, v_inst_4165_, v_inst_4166_, v_inst_4167_, v_inst_4168_, v_stream_4169_, v_maximumSize_4170_, v_size_4178_, v___x_4184_);
return v___x_4185_;
}
else
{
lean_object* v___f_4186_; lean_object* v___f_4187_; lean_object* v___x_4188_; lean_object* v___x_4189_; lean_object* v___x_4190_; 
lean_inc(v_val_4180_);
lean_dec_ref_known(v_maximumSize_4170_, 1);
lean_dec(v_size_4178_);
lean_dec_ref(v_data_4176_);
lean_dec(v_inst_4168_);
lean_dec_ref(v_inst_4165_);
lean_dec(v_pieces_4162_);
v___f_4186_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__1), 2, 1);
lean_closure_set(v___f_4186_, 0, v___f_4179_);
lean_inc(v_toBind_4171_);
v___f_4187_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__2___boxed), 5, 4);
lean_closure_set(v___f_4187_, 0, v_inst_4166_);
lean_closure_set(v___f_4187_, 1, v_val_4180_);
lean_closure_set(v___f_4187_, 2, v_toBind_4171_);
lean_closure_set(v___f_4187_, 3, v___f_4186_);
v___x_4188_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_close___boxed), 2, 1);
lean_closure_set(v___x_4188_, 0, v_stream_4169_);
v___x_4189_ = lean_apply_2(v_inst_4167_, lean_box(0), v___x_4188_);
v___x_4190_ = lean_apply_4(v_toBind_4171_, lean_box(0), lean_box(0), v___x_4189_, v___f_4187_);
return v___x_4190_;
}
}
else
{
lean_object* v___x_4191_; lean_object* v___x_4192_; 
lean_dec_ref(v___f_4179_);
lean_dec(v_toBind_4171_);
v___x_4191_ = lean_box(0);
v___x_4192_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__0(v_data_4176_, v_pieces_4162_, v_inst_4165_, v_inst_4166_, v_inst_4167_, v_inst_4168_, v_stream_4169_, v_maximumSize_4170_, v_size_4178_, v___x_4191_);
return v___x_4192_;
}
}
else
{
lean_object* v___x_4173_; lean_object* v___x_4174_; 
lean_dec(v_toBind_4171_);
lean_dec(v_maximumSize_4170_);
lean_dec_ref(v_stream_4169_);
lean_dec(v_inst_4168_);
lean_dec(v_inst_4167_);
lean_dec_ref(v_inst_4166_);
lean_dec_ref(v_inst_4165_);
v___x_4173_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_joinPieces(v_pieces_4162_, v_size_4163_);
v___x_4174_ = lean_apply_2(v_toPure_4164_, lean_box(0), v___x_4173_);
return v___x_4174_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__3___boxed(lean_object* v_pieces_4193_, lean_object* v_size_4194_, lean_object* v_toPure_4195_, lean_object* v_inst_4196_, lean_object* v_inst_4197_, lean_object* v_inst_4198_, lean_object* v_inst_4199_, lean_object* v_stream_4200_, lean_object* v_maximumSize_4201_, lean_object* v_toBind_4202_, lean_object* v_____do__lift_4203_){
_start:
{
lean_object* v_res_4204_; 
v_res_4204_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__3(v_pieces_4193_, v_size_4194_, v_toPure_4195_, v_inst_4196_, v_inst_4197_, v_inst_4198_, v_inst_4199_, v_stream_4200_, v_maximumSize_4201_, v_toBind_4202_, v_____do__lift_4203_);
lean_dec(v_size_4194_);
return v_res_4204_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg(lean_object* v_inst_4205_, lean_object* v_inst_4206_, lean_object* v_inst_4207_, lean_object* v_inst_4208_, lean_object* v_stream_4209_, lean_object* v_maximumSize_4210_, lean_object* v_pieces_4211_, lean_object* v_size_4212_){
_start:
{
lean_object* v_toApplicative_4213_; lean_object* v_toBind_4214_; lean_object* v_toPure_4215_; lean_object* v___x_4216_; lean_object* v___f_4217_; lean_object* v___x_4218_; 
v_toApplicative_4213_ = lean_ctor_get(v_inst_4205_, 0);
v_toBind_4214_ = lean_ctor_get(v_inst_4205_, 1);
lean_inc_n(v_toBind_4214_, 2);
v_toPure_4215_ = lean_ctor_get(v_toApplicative_4213_, 1);
lean_inc(v_toPure_4215_);
lean_inc(v_inst_4208_);
lean_inc_ref(v_stream_4209_);
v___x_4216_ = lean_apply_1(v_inst_4208_, v_stream_4209_);
v___f_4217_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__3___boxed), 11, 10);
lean_closure_set(v___f_4217_, 0, v_pieces_4211_);
lean_closure_set(v___f_4217_, 1, v_size_4212_);
lean_closure_set(v___f_4217_, 2, v_toPure_4215_);
lean_closure_set(v___f_4217_, 3, v_inst_4205_);
lean_closure_set(v___f_4217_, 4, v_inst_4206_);
lean_closure_set(v___f_4217_, 5, v_inst_4207_);
lean_closure_set(v___f_4217_, 6, v_inst_4208_);
lean_closure_set(v___f_4217_, 7, v_stream_4209_);
lean_closure_set(v___f_4217_, 8, v_maximumSize_4210_);
lean_closure_set(v___f_4217_, 9, v_toBind_4214_);
v___x_4218_ = lean_apply_4(v_toBind_4214_, lean_box(0), lean_box(0), v___x_4216_, v___f_4217_);
return v___x_4218_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__0(lean_object* v_data_4219_, lean_object* v_pieces_4220_, lean_object* v_inst_4221_, lean_object* v_inst_4222_, lean_object* v_inst_4223_, lean_object* v_inst_4224_, lean_object* v_stream_4225_, lean_object* v_maximumSize_4226_, lean_object* v_size_4227_, lean_object* v_____r_4228_){
_start:
{
lean_object* v___x_4229_; lean_object* v___x_4230_; 
v___x_4229_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4229_, 0, v_data_4219_);
lean_ctor_set(v___x_4229_, 1, v_pieces_4220_);
v___x_4230_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg(v_inst_4221_, v_inst_4222_, v_inst_4223_, v_inst_4224_, v_stream_4225_, v_maximumSize_4226_, v___x_4229_, v_size_4227_);
return v___x_4230_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop(lean_object* v_m_4231_, lean_object* v_inst_4232_, lean_object* v_inst_4233_, lean_object* v_inst_4234_, lean_object* v_inst_4235_, lean_object* v_stream_4236_, lean_object* v_maximumSize_4237_, lean_object* v_pieces_4238_, lean_object* v_size_4239_){
_start:
{
lean_object* v___x_4240_; 
v___x_4240_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg(v_inst_4232_, v_inst_4233_, v_inst_4234_, v_inst_4235_, v_stream_4236_, v_maximumSize_4237_, v_pieces_4238_, v_size_4239_);
return v___x_4240_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_readAll___redArg___lam__0(lean_object* v_inst_4241_, lean_object* v_inst_4242_, lean_object* v_toPure_4243_, lean_object* v_result_4244_){
_start:
{
lean_object* v___x_4245_; 
v___x_4245_ = lean_apply_1(v_inst_4241_, v_result_4244_);
if (lean_ptr_tag(v___x_4245_) == 0)
{
lean_object* v_a_4246_; lean_object* v___x_4248_; uint8_t v_isShared_4249_; uint8_t v_isSharedCheck_4255_; 
lean_dec(v_toPure_4243_);
v_a_4246_ = lean_ctor_get(v___x_4245_, 0);
v_isSharedCheck_4255_ = !lean_is_exclusive(v___x_4245_);
if (v_isSharedCheck_4255_ == 0)
{
v___x_4248_ = v___x_4245_;
v_isShared_4249_ = v_isSharedCheck_4255_;
goto v_resetjp_4247_;
}
else
{
lean_inc(v_a_4246_);
lean_dec(v___x_4245_);
v___x_4248_ = lean_box(0);
v_isShared_4249_ = v_isSharedCheck_4255_;
goto v_resetjp_4247_;
}
v_resetjp_4247_:
{
lean_object* v_throw_4250_; lean_object* v___x_4252_; 
v_throw_4250_ = lean_ctor_get(v_inst_4242_, 0);
lean_inc(v_throw_4250_);
lean_dec_ref(v_inst_4242_);
if (v_isShared_4249_ == 0)
{
lean_ctor_set_tag(v___x_4248_, 18);
v___x_4252_ = v___x_4248_;
goto v_reusejp_4251_;
}
else
{
lean_object* v_reuseFailAlloc_4254_; 
v_reuseFailAlloc_4254_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4254_, 0, v_a_4246_);
v___x_4252_ = v_reuseFailAlloc_4254_;
goto v_reusejp_4251_;
}
v_reusejp_4251_:
{
lean_object* v___x_4253_; 
v___x_4253_ = lean_apply_2(v_throw_4250_, lean_box(0), v___x_4252_);
return v___x_4253_;
}
}
}
else
{
lean_object* v_a_4256_; lean_object* v___x_4257_; 
lean_dec_ref(v_inst_4242_);
v_a_4256_ = lean_ctor_get(v___x_4245_, 0);
lean_inc(v_a_4256_);
lean_dec_ref_known(v___x_4245_, 1);
v___x_4257_ = lean_apply_2(v_toPure_4243_, lean_box(0), v_a_4256_);
return v___x_4257_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_readAll___redArg(lean_object* v_inst_4258_, lean_object* v_inst_4259_, lean_object* v_inst_4260_, lean_object* v_inst_4261_, lean_object* v_inst_4262_, lean_object* v_stream_4263_, lean_object* v_maximumSize_4264_){
_start:
{
lean_object* v_toApplicative_4265_; lean_object* v_toBind_4266_; lean_object* v_toPure_4267_; lean_object* v___x_4268_; lean_object* v___x_4269_; lean_object* v___x_4270_; lean_object* v___f_4271_; lean_object* v___x_4272_; 
v_toApplicative_4265_ = lean_ctor_get(v_inst_4259_, 0);
v_toBind_4266_ = lean_ctor_get(v_inst_4259_, 1);
lean_inc(v_toBind_4266_);
v_toPure_4267_ = lean_ctor_get(v_toApplicative_4265_, 1);
lean_inc(v_toPure_4267_);
v___x_4268_ = lean_box(0);
v___x_4269_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_inst_4260_);
v___x_4270_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg(v_inst_4259_, v_inst_4260_, v_inst_4261_, v_inst_4262_, v_stream_4263_, v_maximumSize_4264_, v___x_4268_, v___x_4269_);
v___f_4271_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_readAll___redArg___lam__0), 4, 3);
lean_closure_set(v___f_4271_, 0, v_inst_4258_);
lean_closure_set(v___f_4271_, 1, v_inst_4260_);
lean_closure_set(v___f_4271_, 2, v_toPure_4267_);
v___x_4272_ = lean_apply_4(v_toBind_4266_, lean_box(0), lean_box(0), v___x_4270_, v___f_4271_);
return v___x_4272_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_readAll(lean_object* v_00_u03b1_4273_, lean_object* v_m_4274_, lean_object* v_inst_4275_, lean_object* v_inst_4276_, lean_object* v_inst_4277_, lean_object* v_inst_4278_, lean_object* v_inst_4279_, lean_object* v_stream_4280_, lean_object* v_maximumSize_4281_){
_start:
{
lean_object* v___x_4282_; 
v___x_4282_ = l_Std_Http_Body_Stream_readAll___redArg(v_inst_4275_, v_inst_4276_, v_inst_4277_, v_inst_4278_, v_inst_4279_, v_stream_4280_, v_maximumSize_4281_);
return v___x_4282_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg___lam__0(lean_object* v_toPure_4283_, lean_object* v_____r_4284_){
_start:
{
lean_object* v___x_4285_; lean_object* v___x_4286_; 
v___x_4285_ = lean_box(0);
v___x_4286_ = lean_apply_2(v_toPure_4283_, lean_box(0), v___x_4285_);
return v___x_4286_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg___lam__1(lean_object* v_toPure_4287_, uint64_t v_consumed_4288_, lean_object* v_drainLimit_4289_, lean_object* v_inst_4290_, lean_object* v_inst_4291_, lean_object* v_stream_4292_, lean_object* v_closeStream_4293_, lean_object* v_toBind_4294_, lean_object* v___f_4295_, lean_object* v_____do__lift_4296_){
_start:
{
if (!lean_is_scalar(v_____do__lift_4296_))
{
lean_object* v_val_4299_; lean_object* v_data_4300_; lean_object* v___x_4301_; uint64_t v___x_4302_; uint64_t v_consumed_4303_; 
lean_dec(v_toPure_4287_);
v_val_4299_ = lean_ctor_get(v_____do__lift_4296_, 0);
v_data_4300_ = lean_ctor_get(v_val_4299_, 0);
v___x_4301_ = lean_byte_array_size(v_data_4300_);
v___x_4302_ = lean_uint64_of_nat(v___x_4301_);
v_consumed_4303_ = lean_uint64_add(v_consumed_4288_, v___x_4302_);
if (lean_obj_tag(v_drainLimit_4289_) == 1)
{
lean_object* v_val_4304_; uint64_t v___x_4305_; uint8_t v___x_4306_; 
v_val_4304_ = lean_ctor_get(v_drainLimit_4289_, 0);
v___x_4305_ = lean_unbox_uint64(v_val_4304_);
v___x_4306_ = lean_uint64_dec_lt(v___x_4305_, v_consumed_4303_);
if (v___x_4306_ == 0)
{
lean_object* v___x_4307_; 
lean_dec(v___f_4295_);
lean_dec(v_toBind_4294_);
v___x_4307_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg(v_inst_4290_, v_inst_4291_, v_stream_4292_, v_drainLimit_4289_, v_closeStream_4293_, v_consumed_4303_);
return v___x_4307_;
}
else
{
lean_object* v___x_4308_; 
lean_dec_ref_known(v_drainLimit_4289_, 1);
lean_dec_ref(v_stream_4292_);
lean_dec(v_inst_4291_);
lean_dec_ref(v_inst_4290_);
v___x_4308_ = lean_apply_4(v_toBind_4294_, lean_box(0), lean_box(0), v_closeStream_4293_, v___f_4295_);
return v___x_4308_;
}
}
else
{
lean_object* v___x_4309_; 
lean_dec(v___f_4295_);
lean_dec(v_toBind_4294_);
v___x_4309_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg(v_inst_4290_, v_inst_4291_, v_stream_4292_, v_drainLimit_4289_, v_closeStream_4293_, v_consumed_4303_);
return v___x_4309_;
}
}
else
{
lean_object* v___x_4297_; lean_object* v___x_4298_; 
lean_dec(v___f_4295_);
lean_dec(v_toBind_4294_);
lean_dec(v_closeStream_4293_);
lean_dec_ref(v_stream_4292_);
lean_dec(v_inst_4291_);
lean_dec_ref(v_inst_4290_);
lean_dec(v_drainLimit_4289_);
v___x_4297_ = lean_box(0);
v___x_4298_ = lean_apply_2(v_toPure_4287_, lean_box(0), v___x_4297_);
return v___x_4298_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg___lam__1___boxed(lean_object* v_toPure_4310_, lean_object* v_consumed_4311_, lean_object* v_drainLimit_4312_, lean_object* v_inst_4313_, lean_object* v_inst_4314_, lean_object* v_stream_4315_, lean_object* v_closeStream_4316_, lean_object* v_toBind_4317_, lean_object* v___f_4318_, lean_object* v_____do__lift_4319_){
_start:
{
uint64_t v_consumed_boxed_4320_; lean_object* v_res_4321_; 
v_consumed_boxed_4320_ = lean_unbox_uint64(v_consumed_4311_);
lean_dec_ref(v_consumed_4311_);
v_res_4321_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg___lam__1(v_toPure_4310_, v_consumed_boxed_4320_, v_drainLimit_4312_, v_inst_4313_, v_inst_4314_, v_stream_4315_, v_closeStream_4316_, v_toBind_4317_, v___f_4318_, v_____do__lift_4319_);
lean_dec(v_____do__lift_4319_);
return v_res_4321_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg(lean_object* v_inst_4322_, lean_object* v_inst_4323_, lean_object* v_stream_4324_, lean_object* v_drainLimit_4325_, lean_object* v_closeStream_4326_, uint64_t v_consumed_4327_){
_start:
{
lean_object* v_toApplicative_4328_; lean_object* v_toBind_4329_; lean_object* v_toPure_4330_; lean_object* v___x_4331_; lean_object* v___f_4332_; lean_object* v___x_4333_; lean_object* v___f_4334_; lean_object* v___x_4335_; 
v_toApplicative_4328_ = lean_ctor_get(v_inst_4322_, 0);
v_toBind_4329_ = lean_ctor_get(v_inst_4322_, 1);
lean_inc_n(v_toBind_4329_, 2);
v_toPure_4330_ = lean_ctor_get(v_toApplicative_4328_, 1);
lean_inc_n(v_toPure_4330_, 2);
lean_inc(v_inst_4323_);
lean_inc_ref(v_stream_4324_);
v___x_4331_ = lean_apply_1(v_inst_4323_, v_stream_4324_);
v___f_4332_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4332_, 0, v_toPure_4330_);
v___x_4333_ = lean_box_uint64(v_consumed_4327_);
v___f_4334_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg___lam__1___boxed), 10, 9);
lean_closure_set(v___f_4334_, 0, v_toPure_4330_);
lean_closure_set(v___f_4334_, 1, v___x_4333_);
lean_closure_set(v___f_4334_, 2, v_drainLimit_4325_);
lean_closure_set(v___f_4334_, 3, v_inst_4322_);
lean_closure_set(v___f_4334_, 4, v_inst_4323_);
lean_closure_set(v___f_4334_, 5, v_stream_4324_);
lean_closure_set(v___f_4334_, 6, v_closeStream_4326_);
lean_closure_set(v___f_4334_, 7, v_toBind_4329_);
lean_closure_set(v___f_4334_, 8, v___f_4332_);
v___x_4335_ = lean_apply_4(v_toBind_4329_, lean_box(0), lean_box(0), v___x_4331_, v___f_4334_);
return v___x_4335_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg___boxed(lean_object* v_inst_4336_, lean_object* v_inst_4337_, lean_object* v_stream_4338_, lean_object* v_drainLimit_4339_, lean_object* v_closeStream_4340_, lean_object* v_consumed_4341_){
_start:
{
uint64_t v_consumed_boxed_4342_; lean_object* v_res_4343_; 
v_consumed_boxed_4342_ = lean_unbox_uint64(v_consumed_4341_);
lean_dec_ref(v_consumed_4341_);
v_res_4343_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg(v_inst_4336_, v_inst_4337_, v_stream_4338_, v_drainLimit_4339_, v_closeStream_4340_, v_consumed_boxed_4342_);
return v_res_4343_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop(lean_object* v_m_4344_, lean_object* v_inst_4345_, lean_object* v_inst_4346_, lean_object* v_stream_4347_, lean_object* v_drainLimit_4348_, lean_object* v_closeStream_4349_, uint64_t v_consumed_4350_){
_start:
{
lean_object* v___x_4351_; 
v___x_4351_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg(v_inst_4345_, v_inst_4346_, v_stream_4347_, v_drainLimit_4348_, v_closeStream_4349_, v_consumed_4350_);
return v___x_4351_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___boxed(lean_object* v_m_4352_, lean_object* v_inst_4353_, lean_object* v_inst_4354_, lean_object* v_stream_4355_, lean_object* v_drainLimit_4356_, lean_object* v_closeStream_4357_, lean_object* v_consumed_4358_){
_start:
{
uint64_t v_consumed_boxed_4359_; lean_object* v_res_4360_; 
v_consumed_boxed_4359_ = lean_unbox_uint64(v_consumed_4358_);
lean_dec_ref(v_consumed_4358_);
v_res_4360_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop(v_m_4352_, v_inst_4353_, v_inst_4354_, v_stream_4355_, v_drainLimit_4356_, v_closeStream_4357_, v_consumed_boxed_4359_);
return v_res_4360_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_drain___redArg(lean_object* v_inst_4361_, lean_object* v_inst_4362_, lean_object* v_stream_4363_, lean_object* v_drainLimit_4364_, lean_object* v_closeStream_4365_){
_start:
{
uint64_t v___x_4366_; lean_object* v___x_4367_; 
v___x_4366_ = 0ULL;
v___x_4367_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg(v_inst_4361_, v_inst_4362_, v_stream_4363_, v_drainLimit_4364_, v_closeStream_4365_, v___x_4366_);
return v___x_4367_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_drain(lean_object* v_m_4368_, lean_object* v_inst_4369_, lean_object* v_inst_4370_, lean_object* v_stream_4371_, lean_object* v_drainLimit_4372_, lean_object* v_closeStream_4373_){
_start:
{
lean_object* v___x_4374_; 
v___x_4374_ = l_Std_Http_Body_Stream_drain___redArg(v_inst_4369_, v_inst_4370_, v_stream_4371_, v_drainLimit_4372_, v_closeStream_4373_);
return v___x_4374_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0(lean_object* v_chunk_4380_, uint8_t v_incomplete_4381_, lean_object* v___y_4382_){
_start:
{
lean_object* v___x_4384_; lean_object* v___x_4385_; lean_object* v_ended_4386_; 
v___x_4384_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__0(v___y_4382_);
v___x_4385_ = lean_st_ref_get(v___y_4382_);
v_ended_4386_ = lean_ctor_get(v___x_4385_, 4);
lean_inc(v_ended_4386_);
if (!lean_is_scalar(v_ended_4386_))
{
lean_object* v___x_4414_; 
lean_dec_ref_known(v_ended_4386_, 1);
lean_dec(v___x_4385_);
lean_dec_ref(v_chunk_4380_);
v___x_4414_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0___closed__2));
return v___x_4414_;
}
else
{
lean_object* v_pendingProducer_4387_; lean_object* v_pendingConsumer_4388_; lean_object* v_interestWaiter_4389_; lean_object* v_closedWaiter_4390_; lean_object* v_knownSize_4391_; lean_object* v_pendingIncomplete_4392_; uint8_t v_closeAfterProducer_4393_; lean_object* v___x_4395_; uint8_t v_isShared_4396_; uint8_t v_isSharedCheck_4412_; 
v_pendingProducer_4387_ = lean_ctor_get(v___x_4385_, 0);
v_pendingConsumer_4388_ = lean_ctor_get(v___x_4385_, 1);
v_interestWaiter_4389_ = lean_ctor_get(v___x_4385_, 2);
v_closedWaiter_4390_ = lean_ctor_get(v___x_4385_, 3);
v_knownSize_4391_ = lean_ctor_get(v___x_4385_, 5);
v_pendingIncomplete_4392_ = lean_ctor_get(v___x_4385_, 6);
v_closeAfterProducer_4393_ = lean_ctor_get_uint8(v___x_4385_, sizeof(void*)*7);
v_isSharedCheck_4412_ = !lean_is_exclusive(v___x_4385_);
if (v_isSharedCheck_4412_ == 0)
{
lean_object* v_unused_4413_; 
v_unused_4413_ = lean_ctor_get(v___x_4385_, 4);
lean_dec(v_unused_4413_);
v___x_4395_ = v___x_4385_;
v_isShared_4396_ = v_isSharedCheck_4412_;
goto v_resetjp_4394_;
}
else
{
lean_inc(v_pendingIncomplete_4392_);
lean_inc(v_knownSize_4391_);
lean_inc(v_closedWaiter_4390_);
lean_inc(v_interestWaiter_4389_);
lean_inc(v_pendingConsumer_4388_);
lean_inc(v_pendingProducer_4387_);
lean_dec(v___x_4385_);
v___x_4395_ = lean_box(0);
v_isShared_4396_ = v_isSharedCheck_4412_;
goto v_resetjp_4394_;
}
v_resetjp_4394_:
{
lean_object* v___x_4397_; 
v___x_4397_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Incomplete_push(v_pendingIncomplete_4392_, v_chunk_4380_);
if (v_incomplete_4381_ == 0)
{
lean_object* v___x_4398_; lean_object* v___x_4400_; 
v___x_4398_ = lean_box(0);
if (v_isShared_4396_ == 0)
{
lean_ctor_set(v___x_4395_, 6, v___x_4398_);
v___x_4400_ = v___x_4395_;
goto v_reusejp_4399_;
}
else
{
lean_object* v_reuseFailAlloc_4405_; 
v_reuseFailAlloc_4405_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_4405_, 0, v_pendingProducer_4387_);
lean_ctor_set(v_reuseFailAlloc_4405_, 1, v_pendingConsumer_4388_);
lean_ctor_set(v_reuseFailAlloc_4405_, 2, v_interestWaiter_4389_);
lean_ctor_set(v_reuseFailAlloc_4405_, 3, v_closedWaiter_4390_);
lean_ctor_set(v_reuseFailAlloc_4405_, 4, v_ended_4386_);
lean_ctor_set(v_reuseFailAlloc_4405_, 5, v_knownSize_4391_);
lean_ctor_set(v_reuseFailAlloc_4405_, 6, v___x_4398_);
lean_ctor_set_uint8(v_reuseFailAlloc_4405_, sizeof(void*)*7, v_closeAfterProducer_4393_);
v___x_4400_ = v_reuseFailAlloc_4405_;
goto v_reusejp_4399_;
}
v_reusejp_4399_:
{
lean_object* v___x_4401_; lean_object* v___x_4402_; lean_object* v___x_4403_; lean_object* v___x_4404_; 
v___x_4401_ = lean_st_ref_swap(v___y_4382_, v___x_4400_);
lean_dec(v___x_4401_);
v___x_4402_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Incomplete_toChunk(v___x_4397_);
v___x_4403_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4403_, 0, v___x_4402_);
v___x_4404_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4404_, 0, v___x_4403_);
return v___x_4404_;
}
}
else
{
lean_object* v___x_4406_; lean_object* v___x_4408_; 
v___x_4406_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4406_, 0, v___x_4397_);
if (v_isShared_4396_ == 0)
{
lean_ctor_set(v___x_4395_, 6, v___x_4406_);
v___x_4408_ = v___x_4395_;
goto v_reusejp_4407_;
}
else
{
lean_object* v_reuseFailAlloc_4411_; 
v_reuseFailAlloc_4411_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_4411_, 0, v_pendingProducer_4387_);
lean_ctor_set(v_reuseFailAlloc_4411_, 1, v_pendingConsumer_4388_);
lean_ctor_set(v_reuseFailAlloc_4411_, 2, v_interestWaiter_4389_);
lean_ctor_set(v_reuseFailAlloc_4411_, 3, v_closedWaiter_4390_);
lean_ctor_set(v_reuseFailAlloc_4411_, 4, v_ended_4386_);
lean_ctor_set(v_reuseFailAlloc_4411_, 5, v_knownSize_4391_);
lean_ctor_set(v_reuseFailAlloc_4411_, 6, v___x_4406_);
lean_ctor_set_uint8(v_reuseFailAlloc_4411_, sizeof(void*)*7, v_closeAfterProducer_4393_);
v___x_4408_ = v_reuseFailAlloc_4411_;
goto v_reusejp_4407_;
}
v_reusejp_4407_:
{
lean_object* v___x_4409_; lean_object* v___x_4410_; 
v___x_4409_ = lean_st_ref_swap(v___y_4382_, v___x_4408_);
lean_dec(v___x_4409_);
v___x_4410_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___lam__0___closed__0));
return v___x_4410_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0___boxed(lean_object* v_chunk_4415_, lean_object* v_incomplete_4416_, lean_object* v___y_4417_, lean_object* v___y_4418_){
_start:
{
uint8_t v_incomplete_boxed_4419_; lean_object* v_res_4420_; 
v_incomplete_boxed_4419_ = lean_unbox(v_incomplete_4416_);
v_res_4420_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0(v_chunk_4415_, v_incomplete_boxed_4419_, v___y_4417_);
lean_dec(v___y_4417_);
return v_res_4420_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend(lean_object* v_stream_4421_, lean_object* v_chunk_4422_, uint8_t v_incomplete_4423_){
_start:
{
lean_object* v___x_4425_; lean_object* v___f_4426_; lean_object* v___x_4427_; 
v___x_4425_ = lean_box(v_incomplete_4423_);
v___f_4426_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0___boxed), 4, 2);
lean_closure_set(v___f_4426_, 0, v_chunk_4422_);
lean_closure_set(v___f_4426_, 1, v___x_4425_);
v___x_4427_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3___redArg(v_stream_4421_, v___f_4426_);
return v___x_4427_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___boxed(lean_object* v_stream_4428_, lean_object* v_chunk_4429_, lean_object* v_incomplete_4430_, lean_object* v_a_4431_){
_start:
{
uint8_t v_incomplete_boxed_4432_; lean_object* v_res_4433_; 
v_incomplete_boxed_4432_ = lean_unbox(v_incomplete_4430_);
v_res_4433_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend(v_stream_4428_, v_chunk_4429_, v_incomplete_boxed_4432_);
return v_res_4433_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__0(lean_object* v_x_4440_){
_start:
{
if (lean_ptr_tag(v_x_4440_) == 0)
{
lean_object* v_a_4442_; lean_object* v___x_4444_; uint8_t v_isShared_4445_; uint8_t v_isSharedCheck_4450_; 
v_a_4442_ = lean_ctor_get(v_x_4440_, 0);
v_isSharedCheck_4450_ = !lean_is_exclusive(v_x_4440_);
if (v_isSharedCheck_4450_ == 0)
{
v___x_4444_ = v_x_4440_;
v_isShared_4445_ = v_isSharedCheck_4450_;
goto v_resetjp_4443_;
}
else
{
lean_inc(v_a_4442_);
lean_dec(v_x_4440_);
v___x_4444_ = lean_box(0);
v_isShared_4445_ = v_isSharedCheck_4450_;
goto v_resetjp_4443_;
}
v_resetjp_4443_:
{
lean_object* v___x_4447_; 
if (v_isShared_4445_ == 0)
{
v___x_4447_ = v___x_4444_;
goto v_reusejp_4446_;
}
else
{
lean_object* v_reuseFailAlloc_4449_; 
v_reuseFailAlloc_4449_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4449_, 0, v_a_4442_);
v___x_4447_ = v_reuseFailAlloc_4449_;
goto v_reusejp_4446_;
}
v_reusejp_4446_:
{
lean_object* v___x_4448_; 
v___x_4448_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4448_, 0, v___x_4447_);
return v___x_4448_;
}
}
}
else
{
lean_object* v___x_4451_; 
lean_dec_ref_known(v_x_4440_, 1);
v___x_4451_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__0___closed__2));
return v___x_4451_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__0___boxed(lean_object* v_x_4452_, lean_object* v___y_4453_){
_start:
{
lean_object* v_res_4454_; 
v_res_4454_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__0(v_x_4452_);
return v_res_4454_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__1(lean_object* v_00___4455_){
_start:
{
lean_object* v___x_4457_; 
v___x_4457_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_4457_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__1___boxed(lean_object* v_00___4458_, lean_object* v___y_4459_){
_start:
{
lean_object* v_res_4460_; 
v_res_4460_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__1(v_00___4458_);
return v_res_4460_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__2(lean_object* v___f_4465_, lean_object* v_x_4466_){
_start:
{
if (lean_ptr_tag(v_x_4466_) == 0)
{
lean_object* v_a_4470_; lean_object* v___x_4472_; uint8_t v_isShared_4473_; uint8_t v_isSharedCheck_4478_; 
lean_dec_ref(v___f_4465_);
v_a_4470_ = lean_ctor_get(v_x_4466_, 0);
v_isSharedCheck_4478_ = !lean_is_exclusive(v_x_4466_);
if (v_isSharedCheck_4478_ == 0)
{
v___x_4472_ = v_x_4466_;
v_isShared_4473_ = v_isSharedCheck_4478_;
goto v_resetjp_4471_;
}
else
{
lean_inc(v_a_4470_);
lean_dec(v_x_4466_);
v___x_4472_ = lean_box(0);
v_isShared_4473_ = v_isSharedCheck_4478_;
goto v_resetjp_4471_;
}
v_resetjp_4471_:
{
lean_object* v___x_4475_; 
if (v_isShared_4473_ == 0)
{
v___x_4475_ = v___x_4472_;
goto v_reusejp_4474_;
}
else
{
lean_object* v_reuseFailAlloc_4477_; 
v_reuseFailAlloc_4477_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4477_, 0, v_a_4470_);
v___x_4475_ = v_reuseFailAlloc_4477_;
goto v_reusejp_4474_;
}
v_reusejp_4474_:
{
lean_object* v___x_4476_; 
v___x_4476_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4476_, 0, v___x_4475_);
return v___x_4476_;
}
}
}
else
{
lean_object* v_a_4479_; 
v_a_4479_ = lean_ctor_get(v_x_4466_, 0);
lean_inc(v_a_4479_);
lean_dec_ref_known(v_x_4466_, 1);
if (lean_obj_tag(v_a_4479_) == 1)
{
lean_object* v_val_4480_; uint8_t v___x_4481_; 
v_val_4480_ = lean_ctor_get(v_a_4479_, 0);
lean_inc(v_val_4480_);
lean_dec_ref_known(v_a_4479_, 1);
v___x_4481_ = lean_unbox(v_val_4480_);
lean_dec(v_val_4480_);
if (v___x_4481_ == 1)
{
lean_object* v___x_4482_; lean_object* v___x_4483_; 
v___x_4482_ = lean_box(0);
v___x_4483_ = lean_apply_2(v___f_4465_, v___x_4482_, lean_box(0));
return v___x_4483_;
}
else
{
lean_dec_ref(v___f_4465_);
goto v___jp_4468_;
}
}
else
{
lean_dec(v_a_4479_);
lean_dec_ref(v___f_4465_);
goto v___jp_4468_;
}
}
v___jp_4468_:
{
lean_object* v___x_4469_; 
v___x_4469_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__2___closed__1));
return v___x_4469_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__2___boxed(lean_object* v___f_4484_, lean_object* v_x_4485_, lean_object* v___y_4486_){
_start:
{
lean_object* v_res_4487_; 
v_res_4487_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__2(v___f_4484_, v_x_4485_);
return v_res_4487_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__3(lean_object* v_a_4488_){
_start:
{
uint8_t v_tag_4489_; 
v_tag_4489_ = 1;
struct lean_results_1 _res = {v_a_4488_, v_tag_4489_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__3___boxed(lean_object* v_a_4490_){
_start:
{
lean_object* v_res_4491_; 
{
struct lean_results_1 _res = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__3(v_a_4490_);
v_res_4491_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4491_, 0, _res.v0);
}
return v_res_4491_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__4(uint8_t v___x_4492_, lean_object* v_x_4493_){
_start:
{
if (lean_ptr_tag(v_x_4493_) == 0)
{
lean_object* v_a_4495_; lean_object* v___x_4497_; uint8_t v_isShared_4498_; uint8_t v_isSharedCheck_4503_; 
v_a_4495_ = lean_ctor_get(v_x_4493_, 0);
v_isSharedCheck_4503_ = !lean_is_exclusive(v_x_4493_);
if (v_isSharedCheck_4503_ == 0)
{
v___x_4497_ = v_x_4493_;
v_isShared_4498_ = v_isSharedCheck_4503_;
goto v_resetjp_4496_;
}
else
{
lean_inc(v_a_4495_);
lean_dec(v_x_4493_);
v___x_4497_ = lean_box(0);
v_isShared_4498_ = v_isSharedCheck_4503_;
goto v_resetjp_4496_;
}
v_resetjp_4496_:
{
lean_object* v___x_4500_; 
if (v_isShared_4498_ == 0)
{
v___x_4500_ = v___x_4497_;
goto v_reusejp_4499_;
}
else
{
lean_object* v_reuseFailAlloc_4502_; 
v_reuseFailAlloc_4502_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4502_, 0, v_a_4495_);
v___x_4500_ = v_reuseFailAlloc_4502_;
goto v_reusejp_4499_;
}
v_reusejp_4499_:
{
lean_object* v___x_4501_; 
v___x_4501_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4501_, 0, v___x_4500_);
return v___x_4501_;
}
}
}
else
{
lean_object* v___x_4505_; uint8_t v_isShared_4506_; uint8_t v_isSharedCheck_4514_; 
v_isSharedCheck_4514_ = !lean_is_exclusive(v_x_4493_);
if (v_isSharedCheck_4514_ == 0)
{
lean_object* v_unused_4515_; 
v_unused_4515_ = lean_ctor_get(v_x_4493_, 0);
lean_dec(v_unused_4515_);
v___x_4505_ = v_x_4493_;
v_isShared_4506_ = v_isSharedCheck_4514_;
goto v_resetjp_4504_;
}
else
{
lean_dec(v_x_4493_);
v___x_4505_ = lean_box(0);
v_isShared_4506_ = v_isSharedCheck_4514_;
goto v_resetjp_4504_;
}
v_resetjp_4504_:
{
lean_object* v___x_4507_; lean_object* v___x_4508_; lean_object* v___x_4510_; 
v___x_4507_ = lean_box(v___x_4492_);
v___x_4508_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4508_, 0, v___x_4507_);
if (v_isShared_4506_ == 0)
{
lean_ctor_set(v___x_4505_, 0, v___x_4508_);
v___x_4510_ = v___x_4505_;
goto v_reusejp_4509_;
}
else
{
lean_object* v_reuseFailAlloc_4513_; 
v_reuseFailAlloc_4513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4513_, 0, v___x_4508_);
v___x_4510_ = v_reuseFailAlloc_4513_;
goto v_reusejp_4509_;
}
v_reusejp_4509_:
{
lean_object* v___x_4511_; lean_object* v___x_4512_; 
v___x_4511_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4511_, 0, v___x_4510_);
v___x_4512_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4512_, 0, v___x_4511_);
return v___x_4512_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__4___boxed(lean_object* v___x_4516_, lean_object* v_x_4517_, lean_object* v___y_4518_){
_start:
{
uint8_t v___x_3974__boxed_4519_; lean_object* v_res_4520_; 
v___x_3974__boxed_4519_ = lean_unbox(v___x_4516_);
v_res_4520_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__4(v___x_3974__boxed_4519_, v_x_4517_);
return v_res_4520_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__5(uint8_t v_a_4521_, lean_object* v_x_4522_){
_start:
{
if (lean_ptr_tag(v_x_4522_) == 0)
{
lean_object* v_a_4524_; lean_object* v___x_4526_; uint8_t v_isShared_4527_; uint8_t v_isSharedCheck_4532_; 
v_a_4524_ = lean_ctor_get(v_x_4522_, 0);
v_isSharedCheck_4532_ = !lean_is_exclusive(v_x_4522_);
if (v_isSharedCheck_4532_ == 0)
{
v___x_4526_ = v_x_4522_;
v_isShared_4527_ = v_isSharedCheck_4532_;
goto v_resetjp_4525_;
}
else
{
lean_inc(v_a_4524_);
lean_dec(v_x_4522_);
v___x_4526_ = lean_box(0);
v_isShared_4527_ = v_isSharedCheck_4532_;
goto v_resetjp_4525_;
}
v_resetjp_4525_:
{
lean_object* v___x_4529_; 
if (v_isShared_4527_ == 0)
{
v___x_4529_ = v___x_4526_;
goto v_reusejp_4528_;
}
else
{
lean_object* v_reuseFailAlloc_4531_; 
v_reuseFailAlloc_4531_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4531_, 0, v_a_4524_);
v___x_4529_ = v_reuseFailAlloc_4531_;
goto v_reusejp_4528_;
}
v_reusejp_4528_:
{
lean_object* v___x_4530_; 
v___x_4530_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4530_, 0, v___x_4529_);
return v___x_4530_;
}
}
}
else
{
lean_object* v___x_4534_; uint8_t v_isShared_4535_; uint8_t v_isSharedCheck_4543_; 
v_isSharedCheck_4543_ = !lean_is_exclusive(v_x_4522_);
if (v_isSharedCheck_4543_ == 0)
{
lean_object* v_unused_4544_; 
v_unused_4544_ = lean_ctor_get(v_x_4522_, 0);
lean_dec(v_unused_4544_);
v___x_4534_ = v_x_4522_;
v_isShared_4535_ = v_isSharedCheck_4543_;
goto v_resetjp_4533_;
}
else
{
lean_dec(v_x_4522_);
v___x_4534_ = lean_box(0);
v_isShared_4535_ = v_isSharedCheck_4543_;
goto v_resetjp_4533_;
}
v_resetjp_4533_:
{
lean_object* v___x_4536_; lean_object* v___x_4537_; lean_object* v___x_4539_; 
v___x_4536_ = lean_box(v_a_4521_);
v___x_4537_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4537_, 0, v___x_4536_);
if (v_isShared_4535_ == 0)
{
lean_ctor_set(v___x_4534_, 0, v___x_4537_);
v___x_4539_ = v___x_4534_;
goto v_reusejp_4538_;
}
else
{
lean_object* v_reuseFailAlloc_4542_; 
v_reuseFailAlloc_4542_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4542_, 0, v___x_4537_);
v___x_4539_ = v_reuseFailAlloc_4542_;
goto v_reusejp_4538_;
}
v_reusejp_4538_:
{
lean_object* v___x_4540_; lean_object* v___x_4541_; 
v___x_4540_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4540_, 0, v___x_4539_);
v___x_4541_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4541_, 0, v___x_4540_);
return v___x_4541_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__5___boxed(lean_object* v_a_4545_, lean_object* v_x_4546_, lean_object* v___y_4547_){
_start:
{
uint8_t v_a_4026__boxed_4548_; lean_object* v_res_4549_; 
v_a_4026__boxed_4548_ = lean_unbox(v_a_4545_);
v_res_4549_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__5(v_a_4026__boxed_4548_, v_x_4546_);
return v_res_4549_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__6(lean_object* v_pendingProducer_4550_, lean_object* v_interestWaiter_4551_, lean_object* v_closedWaiter_4552_, lean_object* v_ended_4553_, lean_object* v_knownSize_4554_, lean_object* v_pendingIncomplete_4555_, uint8_t v_closeAfterProducer_4556_, lean_object* v___y_4557_, lean_object* v_chunk_4558_, uint8_t v___x_4559_, lean_object* v___f_4560_, lean_object* v_x_4561_){
_start:
{
if (lean_ptr_tag(v_x_4561_) == 0)
{
lean_object* v_a_4563_; lean_object* v___x_4565_; uint8_t v_isShared_4566_; uint8_t v_isSharedCheck_4571_; 
lean_dec_ref(v___f_4560_);
lean_dec(v_pendingIncomplete_4555_);
lean_dec(v_knownSize_4554_);
lean_dec(v_ended_4553_);
lean_dec(v_closedWaiter_4552_);
lean_dec(v_interestWaiter_4551_);
lean_dec(v_pendingProducer_4550_);
v_a_4563_ = lean_ctor_get(v_x_4561_, 0);
v_isSharedCheck_4571_ = !lean_is_exclusive(v_x_4561_);
if (v_isSharedCheck_4571_ == 0)
{
v___x_4565_ = v_x_4561_;
v_isShared_4566_ = v_isSharedCheck_4571_;
goto v_resetjp_4564_;
}
else
{
lean_inc(v_a_4563_);
lean_dec(v_x_4561_);
v___x_4565_ = lean_box(0);
v_isShared_4566_ = v_isSharedCheck_4571_;
goto v_resetjp_4564_;
}
v_resetjp_4564_:
{
lean_object* v___x_4568_; 
if (v_isShared_4566_ == 0)
{
v___x_4568_ = v___x_4565_;
goto v_reusejp_4567_;
}
else
{
lean_object* v_reuseFailAlloc_4570_; 
v_reuseFailAlloc_4570_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4570_, 0, v_a_4563_);
v___x_4568_ = v_reuseFailAlloc_4570_;
goto v_reusejp_4567_;
}
v_reusejp_4567_:
{
lean_object* v___x_4569_; 
v___x_4569_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4569_, 0, v___x_4568_);
return v___x_4569_;
}
}
}
else
{
lean_object* v_a_4572_; uint8_t v___x_4573_; 
v_a_4572_ = lean_ctor_get(v_x_4561_, 0);
lean_inc(v_a_4572_);
lean_dec_ref_known(v_x_4561_, 1);
v___x_4573_ = lean_unbox(v_a_4572_);
if (v___x_4573_ == 0)
{
lean_object* v___f_4574_; lean_object* v___x_4575_; lean_object* v___x_4576_; lean_object* v___x_4577_; lean_object* v___x_4578_; lean_object* v___x_4579_; uint8_t v___x_4580_; lean_object* v___x_4581_; 
lean_dec_ref(v___f_4560_);
lean_inc(v_a_4572_);
v___f_4574_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__5___boxed), 3, 1);
lean_closure_set(v___f_4574_, 0, v_a_4572_);
v___x_4575_ = lean_box(0);
v___x_4576_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_4576_, 0, v_pendingProducer_4550_);
lean_ctor_set(v___x_4576_, 1, v___x_4575_);
lean_ctor_set(v___x_4576_, 2, v_interestWaiter_4551_);
lean_ctor_set(v___x_4576_, 3, v_closedWaiter_4552_);
lean_ctor_set(v___x_4576_, 4, v_ended_4553_);
lean_ctor_set(v___x_4576_, 5, v_knownSize_4554_);
lean_ctor_set(v___x_4576_, 6, v_pendingIncomplete_4555_);
lean_ctor_set_uint8(v___x_4576_, sizeof(void*)*7, v_closeAfterProducer_4556_);
v___x_4577_ = lean_unsigned_to_nat(0u);
v___x_4578_ = lean_st_ref_swap(v___y_4557_, v___x_4576_);
lean_dec(v___x_4578_);
v___x_4579_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_4580_ = lean_unbox(v_a_4572_);
lean_dec(v_a_4572_);
v___x_4581_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4577_, v___x_4580_, v___x_4579_, v___f_4574_);
return v___x_4581_;
}
else
{
lean_object* v___x_4582_; lean_object* v___x_4583_; lean_object* v___x_4584_; lean_object* v___x_4585_; lean_object* v___x_4586_; lean_object* v___x_4587_; lean_object* v___x_4588_; 
lean_dec(v_a_4572_);
v___x_4582_ = lean_box(0);
v___x_4583_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize(v_knownSize_4554_, v_chunk_4558_);
v___x_4584_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_4584_, 0, v_pendingProducer_4550_);
lean_ctor_set(v___x_4584_, 1, v___x_4582_);
lean_ctor_set(v___x_4584_, 2, v_interestWaiter_4551_);
lean_ctor_set(v___x_4584_, 3, v_closedWaiter_4552_);
lean_ctor_set(v___x_4584_, 4, v_ended_4553_);
lean_ctor_set(v___x_4584_, 5, v___x_4583_);
lean_ctor_set(v___x_4584_, 6, v_pendingIncomplete_4555_);
lean_ctor_set_uint8(v___x_4584_, sizeof(void*)*7, v_closeAfterProducer_4556_);
v___x_4585_ = lean_unsigned_to_nat(0u);
v___x_4586_ = lean_st_ref_swap(v___y_4557_, v___x_4584_);
lean_dec(v___x_4586_);
v___x_4587_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_4588_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4585_, v___x_4559_, v___x_4587_, v___f_4560_);
return v___x_4588_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__6___boxed(lean_object* v_pendingProducer_4589_, lean_object* v_interestWaiter_4590_, lean_object* v_closedWaiter_4591_, lean_object* v_ended_4592_, lean_object* v_knownSize_4593_, lean_object* v_pendingIncomplete_4594_, lean_object* v_closeAfterProducer_4595_, lean_object* v___y_4596_, lean_object* v_chunk_4597_, lean_object* v___x_4598_, lean_object* v___f_4599_, lean_object* v_x_4600_, lean_object* v___y_4601_){
_start:
{
uint8_t v_closeAfterProducer_boxed_4602_; uint8_t v___x_4087__boxed_4603_; lean_object* v_res_4604_; 
v_closeAfterProducer_boxed_4602_ = lean_unbox(v_closeAfterProducer_4595_);
v___x_4087__boxed_4603_ = lean_unbox(v___x_4598_);
v_res_4604_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__6(v_pendingProducer_4589_, v_interestWaiter_4590_, v_closedWaiter_4591_, v_ended_4592_, v_knownSize_4593_, v_pendingIncomplete_4594_, v_closeAfterProducer_boxed_4602_, v___y_4596_, v_chunk_4597_, v___x_4087__boxed_4603_, v___f_4599_, v_x_4600_);
lean_dec_ref(v_chunk_4597_);
lean_dec(v___y_4596_);
return v_res_4604_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7(lean_object* v___y_4623_, lean_object* v_chunk_4624_, lean_object* v_a_4625_, lean_object* v___f_4626_, lean_object* v_x_4627_){
_start:
{
if (lean_ptr_tag(v_x_4627_) == 0)
{
lean_object* v_a_4629_; lean_object* v___x_4631_; uint8_t v_isShared_4632_; uint8_t v_isSharedCheck_4637_; 
lean_dec_ref(v___f_4626_);
lean_dec(v_a_4625_);
lean_dec_ref(v_chunk_4624_);
v_a_4629_ = lean_ctor_get(v_x_4627_, 0);
v_isSharedCheck_4637_ = !lean_is_exclusive(v_x_4627_);
if (v_isSharedCheck_4637_ == 0)
{
v___x_4631_ = v_x_4627_;
v_isShared_4632_ = v_isSharedCheck_4637_;
goto v_resetjp_4630_;
}
else
{
lean_inc(v_a_4629_);
lean_dec(v_x_4627_);
v___x_4631_ = lean_box(0);
v_isShared_4632_ = v_isSharedCheck_4637_;
goto v_resetjp_4630_;
}
v_resetjp_4630_:
{
lean_object* v___x_4634_; 
if (v_isShared_4632_ == 0)
{
v___x_4634_ = v___x_4631_;
goto v_reusejp_4633_;
}
else
{
lean_object* v_reuseFailAlloc_4636_; 
v_reuseFailAlloc_4636_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4636_, 0, v_a_4629_);
v___x_4634_ = v_reuseFailAlloc_4636_;
goto v_reusejp_4633_;
}
v_reusejp_4633_:
{
lean_object* v___x_4635_; 
v___x_4635_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4635_, 0, v___x_4634_);
return v___x_4635_;
}
}
}
else
{
lean_object* v_a_4638_; lean_object* v___x_4640_; uint8_t v_isShared_4641_; uint8_t v_isSharedCheck_4688_; 
v_a_4638_ = lean_ctor_get(v_x_4627_, 0);
v_isSharedCheck_4688_ = !lean_is_exclusive(v_x_4627_);
if (v_isSharedCheck_4688_ == 0)
{
v___x_4640_ = v_x_4627_;
v_isShared_4641_ = v_isSharedCheck_4688_;
goto v_resetjp_4639_;
}
else
{
lean_inc(v_a_4638_);
lean_dec(v_x_4627_);
v___x_4640_ = lean_box(0);
v_isShared_4641_ = v_isSharedCheck_4688_;
goto v_resetjp_4639_;
}
v_resetjp_4639_:
{
lean_object* v_ended_4642_; 
v_ended_4642_ = lean_ctor_get(v_a_4638_, 4);
lean_inc(v_ended_4642_);
if (!lean_is_scalar(v_ended_4642_))
{
lean_object* v___x_4687_; 
lean_dec_ref_known(v_ended_4642_, 1);
lean_del_object(v___x_4640_);
lean_dec(v_a_4638_);
lean_dec_ref(v___f_4626_);
lean_dec(v_a_4625_);
lean_dec_ref(v_chunk_4624_);
v___x_4687_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__8));
return v___x_4687_;
}
else
{
lean_object* v_pendingProducer_4643_; lean_object* v_pendingConsumer_4644_; lean_object* v_interestWaiter_4645_; lean_object* v_closedWaiter_4646_; lean_object* v_knownSize_4647_; lean_object* v_pendingIncomplete_4648_; uint8_t v_closeAfterProducer_4649_; lean_object* v___x_4651_; uint8_t v_isShared_4652_; uint8_t v_isSharedCheck_4685_; 
v_pendingProducer_4643_ = lean_ctor_get(v_a_4638_, 0);
v_pendingConsumer_4644_ = lean_ctor_get(v_a_4638_, 1);
v_interestWaiter_4645_ = lean_ctor_get(v_a_4638_, 2);
v_closedWaiter_4646_ = lean_ctor_get(v_a_4638_, 3);
v_knownSize_4647_ = lean_ctor_get(v_a_4638_, 5);
v_pendingIncomplete_4648_ = lean_ctor_get(v_a_4638_, 6);
v_closeAfterProducer_4649_ = lean_ctor_get_uint8(v_a_4638_, sizeof(void*)*7);
v_isSharedCheck_4685_ = !lean_is_exclusive(v_a_4638_);
if (v_isSharedCheck_4685_ == 0)
{
lean_object* v_unused_4686_; 
v_unused_4686_ = lean_ctor_get(v_a_4638_, 4);
lean_dec(v_unused_4686_);
v___x_4651_ = v_a_4638_;
v_isShared_4652_ = v_isSharedCheck_4685_;
goto v_resetjp_4650_;
}
else
{
lean_inc(v_pendingIncomplete_4648_);
lean_inc(v_knownSize_4647_);
lean_inc(v_closedWaiter_4646_);
lean_inc(v_interestWaiter_4645_);
lean_inc(v_pendingConsumer_4644_);
lean_inc(v_pendingProducer_4643_);
lean_dec(v_a_4638_);
v___x_4651_ = lean_box(0);
v_isShared_4652_ = v_isSharedCheck_4685_;
goto v_resetjp_4650_;
}
v_resetjp_4650_:
{
uint8_t v___x_4653_; 
v___x_4653_ = 0;
if (lean_obj_tag(v_pendingConsumer_4644_) == 1)
{
lean_object* v_val_4654_; lean_object* v___x_4656_; uint8_t v_isShared_4657_; uint8_t v_isSharedCheck_4674_; 
lean_del_object(v___x_4651_);
lean_dec_ref(v___f_4626_);
lean_dec(v_a_4625_);
v_val_4654_ = lean_ctor_get(v_pendingConsumer_4644_, 0);
v_isSharedCheck_4674_ = !lean_is_exclusive(v_pendingConsumer_4644_);
if (v_isSharedCheck_4674_ == 0)
{
v___x_4656_ = v_pendingConsumer_4644_;
v_isShared_4657_ = v_isSharedCheck_4674_;
goto v_resetjp_4655_;
}
else
{
lean_inc(v_val_4654_);
lean_dec(v_pendingConsumer_4644_);
v___x_4656_ = lean_box(0);
v_isShared_4657_ = v_isSharedCheck_4674_;
goto v_resetjp_4655_;
}
v_resetjp_4655_:
{
lean_object* v___f_4658_; lean_object* v___x_4659_; lean_object* v___x_4660_; lean_object* v___f_4661_; lean_object* v___x_4663_; 
v___f_4658_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__0));
v___x_4659_ = lean_box(v_closeAfterProducer_4649_);
v___x_4660_ = lean_box(v___x_4653_);
lean_inc_ref(v_chunk_4624_);
lean_inc(v___y_4623_);
v___f_4661_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__6___boxed), 13, 11);
lean_closure_set(v___f_4661_, 0, v_pendingProducer_4643_);
lean_closure_set(v___f_4661_, 1, v_interestWaiter_4645_);
lean_closure_set(v___f_4661_, 2, v_closedWaiter_4646_);
lean_closure_set(v___f_4661_, 3, v_ended_4642_);
lean_closure_set(v___f_4661_, 4, v_knownSize_4647_);
lean_closure_set(v___f_4661_, 5, v_pendingIncomplete_4648_);
lean_closure_set(v___f_4661_, 6, v___x_4659_);
lean_closure_set(v___f_4661_, 7, v___y_4623_);
lean_closure_set(v___f_4661_, 8, v_chunk_4624_);
lean_closure_set(v___f_4661_, 9, v___x_4660_);
lean_closure_set(v___f_4661_, 10, v___f_4658_);
if (v_isShared_4657_ == 0)
{
lean_ctor_set(v___x_4656_, 0, v_chunk_4624_);
v___x_4663_ = v___x_4656_;
goto v_reusejp_4662_;
}
else
{
lean_object* v_reuseFailAlloc_4673_; 
v_reuseFailAlloc_4673_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4673_, 0, v_chunk_4624_);
v___x_4663_ = v_reuseFailAlloc_4673_;
goto v_reusejp_4662_;
}
v_reusejp_4662_:
{
lean_object* v___x_4665_; 
if (v_isShared_4641_ == 0)
{
lean_ctor_set(v___x_4640_, 0, v___x_4663_);
v___x_4665_ = v___x_4640_;
goto v_reusejp_4664_;
}
else
{
lean_object* v_reuseFailAlloc_4672_; 
v_reuseFailAlloc_4672_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4672_, 0, v___x_4663_);
v___x_4665_ = v_reuseFailAlloc_4672_;
goto v_reusejp_4664_;
}
v_reusejp_4664_:
{
lean_object* v___x_4666_; uint8_t v___x_4667_; lean_object* v___x_4668_; lean_object* v___x_4669_; lean_object* v___x_4670_; lean_object* v___x_4671_; 
v___x_4666_ = lean_unsigned_to_nat(0u);
v___x_4667_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve(v_val_4654_, v___x_4665_);
lean_dec(v_val_4654_);
v___x_4668_ = lean_box(v___x_4667_);
v___x_4669_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4669_, 0, v___x_4668_);
v___x_4670_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4670_, 0, v___x_4669_);
v___x_4671_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4666_, v___x_4653_, v___x_4670_, v___f_4661_);
return v___x_4671_;
}
}
}
}
else
{
lean_del_object(v___x_4640_);
if (!lean_is_scalar(v_pendingProducer_4643_))
{
lean_object* v___x_4684_; 
lean_dec_ref_known(v_pendingProducer_4643_, 1);
lean_del_object(v___x_4651_);
lean_dec(v_pendingIncomplete_4648_);
lean_dec(v_knownSize_4647_);
lean_dec(v_closedWaiter_4646_);
lean_dec(v_interestWaiter_4645_);
lean_dec(v_pendingConsumer_4644_);
lean_dec_ref(v___f_4626_);
lean_dec(v_a_4625_);
lean_dec_ref(v_chunk_4624_);
v___x_4684_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__5));
return v___x_4684_;
}
else
{
lean_object* v___x_4675_; lean_object* v___x_4676_; lean_object* v___x_4678_; 
v___x_4675_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4675_, 0, v_chunk_4624_);
lean_ctor_set(v___x_4675_, 1, v_a_4625_);
v___x_4676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4676_, 0, v___x_4675_);
if (v_isShared_4652_ == 0)
{
lean_ctor_set(v___x_4651_, 0, v___x_4676_);
v___x_4678_ = v___x_4651_;
goto v_reusejp_4677_;
}
else
{
lean_object* v_reuseFailAlloc_4683_; 
v_reuseFailAlloc_4683_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_4683_, 0, v___x_4676_);
lean_ctor_set(v_reuseFailAlloc_4683_, 1, v_pendingConsumer_4644_);
lean_ctor_set(v_reuseFailAlloc_4683_, 2, v_interestWaiter_4645_);
lean_ctor_set(v_reuseFailAlloc_4683_, 3, v_closedWaiter_4646_);
lean_ctor_set(v_reuseFailAlloc_4683_, 4, v_ended_4642_);
lean_ctor_set(v_reuseFailAlloc_4683_, 5, v_knownSize_4647_);
lean_ctor_set(v_reuseFailAlloc_4683_, 6, v_pendingIncomplete_4648_);
lean_ctor_set_uint8(v_reuseFailAlloc_4683_, sizeof(void*)*7, v_closeAfterProducer_4649_);
v___x_4678_ = v_reuseFailAlloc_4683_;
goto v_reusejp_4677_;
}
v_reusejp_4677_:
{
lean_object* v___x_4679_; lean_object* v___x_4680_; lean_object* v___x_4681_; lean_object* v___x_4682_; 
v___x_4679_ = lean_unsigned_to_nat(0u);
v___x_4680_ = lean_st_ref_swap(v___y_4623_, v___x_4678_);
lean_dec(v___x_4680_);
v___x_4681_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_4682_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4679_, v___x_4653_, v___x_4681_, v___f_4626_);
return v___x_4682_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___boxed(lean_object* v___y_4689_, lean_object* v_chunk_4690_, lean_object* v_a_4691_, lean_object* v___f_4692_, lean_object* v_x_4693_, lean_object* v___y_4694_){
_start:
{
lean_object* v_res_4695_; 
v_res_4695_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7(v___y_4689_, v_chunk_4690_, v_a_4691_, v___f_4692_, v_x_4693_);
lean_dec(v___y_4689_);
return v_res_4695_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__8(lean_object* v___y_4696_, lean_object* v___f_4697_, lean_object* v_x_4698_){
_start:
{
if (lean_ptr_tag(v_x_4698_) == 0)
{
lean_object* v_a_4700_; lean_object* v___x_4702_; uint8_t v_isShared_4703_; uint8_t v_isSharedCheck_4708_; 
lean_dec_ref(v___f_4697_);
v_a_4700_ = lean_ctor_get(v_x_4698_, 0);
v_isSharedCheck_4708_ = !lean_is_exclusive(v_x_4698_);
if (v_isSharedCheck_4708_ == 0)
{
v___x_4702_ = v_x_4698_;
v_isShared_4703_ = v_isSharedCheck_4708_;
goto v_resetjp_4701_;
}
else
{
lean_inc(v_a_4700_);
lean_dec(v_x_4698_);
v___x_4702_ = lean_box(0);
v_isShared_4703_ = v_isSharedCheck_4708_;
goto v_resetjp_4701_;
}
v_resetjp_4701_:
{
lean_object* v___x_4705_; 
if (v_isShared_4703_ == 0)
{
v___x_4705_ = v___x_4702_;
goto v_reusejp_4704_;
}
else
{
lean_object* v_reuseFailAlloc_4707_; 
v_reuseFailAlloc_4707_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4707_, 0, v_a_4700_);
v___x_4705_ = v_reuseFailAlloc_4707_;
goto v_reusejp_4704_;
}
v_reusejp_4704_:
{
lean_object* v___x_4706_; 
v___x_4706_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4706_, 0, v___x_4705_);
return v___x_4706_;
}
}
}
else
{
lean_object* v___x_4710_; uint8_t v_isShared_4711_; uint8_t v_isSharedCheck_4720_; 
v_isSharedCheck_4720_ = !lean_is_exclusive(v_x_4698_);
if (v_isSharedCheck_4720_ == 0)
{
lean_object* v_unused_4721_; 
v_unused_4721_ = lean_ctor_get(v_x_4698_, 0);
lean_dec(v_unused_4721_);
v___x_4710_ = v_x_4698_;
v_isShared_4711_ = v_isSharedCheck_4720_;
goto v_resetjp_4709_;
}
else
{
lean_dec(v_x_4698_);
v___x_4710_ = lean_box(0);
v_isShared_4711_ = v_isSharedCheck_4720_;
goto v_resetjp_4709_;
}
v_resetjp_4709_:
{
lean_object* v___x_4712_; uint8_t v___x_4713_; lean_object* v___x_4714_; lean_object* v___x_4716_; 
v___x_4712_ = lean_unsigned_to_nat(0u);
v___x_4713_ = 0;
v___x_4714_ = lean_st_ref_get(v___y_4696_);
if (v_isShared_4711_ == 0)
{
lean_ctor_set(v___x_4710_, 0, v___x_4714_);
v___x_4716_ = v___x_4710_;
goto v_reusejp_4715_;
}
else
{
lean_object* v_reuseFailAlloc_4719_; 
v_reuseFailAlloc_4719_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4719_, 0, v___x_4714_);
v___x_4716_ = v_reuseFailAlloc_4719_;
goto v_reusejp_4715_;
}
v_reusejp_4715_:
{
lean_object* v___x_4717_; lean_object* v___x_4718_; 
v___x_4717_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4717_, 0, v___x_4716_);
v___x_4718_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4712_, v___x_4713_, v___x_4717_, v___f_4697_);
return v___x_4718_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__8___boxed(lean_object* v___y_4722_, lean_object* v___f_4723_, lean_object* v_x_4724_, lean_object* v___y_4725_){
_start:
{
lean_object* v_res_4726_; 
v_res_4726_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__8(v___y_4722_, v___f_4723_, v_x_4724_);
lean_dec(v___y_4722_);
return v_res_4726_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__9(lean_object* v_chunk_4727_, lean_object* v_a_4728_, lean_object* v___f_4729_, lean_object* v___y_4730_){
_start:
{
lean_object* v___f_4732_; lean_object* v___f_4733_; lean_object* v___x_4734_; uint8_t v___x_4735_; lean_object* v___x_4736_; lean_object* v___x_4737_; 
lean_inc_n(v___y_4730_, 2);
v___f_4732_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___boxed), 6, 4);
lean_closure_set(v___f_4732_, 0, v___y_4730_);
lean_closure_set(v___f_4732_, 1, v_chunk_4727_);
lean_closure_set(v___f_4732_, 2, v_a_4728_);
lean_closure_set(v___f_4732_, 3, v___f_4729_);
v___f_4733_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__8___boxed), 4, 2);
lean_closure_set(v___f_4733_, 0, v___y_4730_);
lean_closure_set(v___f_4733_, 1, v___f_4732_);
v___x_4734_ = lean_unsigned_to_nat(0u);
v___x_4735_ = 0;
v___x_4736_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_4730_);
v___x_4737_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4734_, v___x_4735_, v___x_4736_, v___f_4733_);
return v___x_4737_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__9___boxed(lean_object* v_chunk_4738_, lean_object* v_a_4739_, lean_object* v___f_4740_, lean_object* v___y_4741_, lean_object* v___y_4742_){
_start:
{
lean_object* v_res_4743_; 
v_res_4743_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__9(v_chunk_4738_, v_a_4739_, v___f_4740_, v___y_4741_);
lean_dec(v___y_4741_);
return v_res_4743_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__10(lean_object* v_a_4749_, lean_object* v___f_4750_, lean_object* v___f_4751_, lean_object* v_stream_4752_, lean_object* v_chunk_4753_, lean_object* v___f_4754_, lean_object* v_x_4755_){
_start:
{
if (lean_ptr_tag(v_x_4755_) == 0)
{
lean_object* v_a_4757_; lean_object* v___x_4759_; uint8_t v_isShared_4760_; uint8_t v_isSharedCheck_4765_; 
lean_dec_ref(v___f_4754_);
lean_dec_ref(v_chunk_4753_);
lean_dec_ref(v_stream_4752_);
lean_dec_ref(v___f_4751_);
lean_dec_ref(v___f_4750_);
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
lean_object* v_a_4766_; 
v_a_4766_ = lean_ctor_get(v_x_4755_, 0);
lean_inc(v_a_4766_);
lean_dec_ref_known(v_x_4755_, 1);
if (lean_obj_tag(v_a_4766_) == 0)
{
lean_object* v_a_4767_; lean_object* v___x_4769_; uint8_t v_isShared_4770_; uint8_t v_isSharedCheck_4775_; 
lean_dec_ref(v___f_4754_);
lean_dec_ref(v_chunk_4753_);
lean_dec_ref(v_stream_4752_);
lean_dec_ref(v___f_4751_);
lean_dec_ref(v___f_4750_);
v_a_4767_ = lean_ctor_get(v_a_4766_, 0);
v_isSharedCheck_4775_ = !lean_is_exclusive(v_a_4766_);
if (v_isSharedCheck_4775_ == 0)
{
v___x_4769_ = v_a_4766_;
v_isShared_4770_ = v_isSharedCheck_4775_;
goto v_resetjp_4768_;
}
else
{
lean_inc(v_a_4767_);
lean_dec(v_a_4766_);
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
lean_object* v_a_4776_; 
v_a_4776_ = lean_ctor_get(v_a_4766_, 0);
lean_inc(v_a_4776_);
lean_dec_ref_known(v_a_4766_, 1);
if (!lean_is_scalar(v_a_4776_))
{
lean_object* v_val_4784_; uint8_t v___x_4785_; 
lean_dec_ref(v___f_4751_);
lean_dec_ref(v___f_4750_);
v_val_4784_ = lean_ctor_get(v_a_4776_, 0);
lean_inc(v_val_4784_);
lean_dec_ref_known(v_a_4776_, 1);
v___x_4785_ = lean_unbox(v_val_4784_);
lean_dec(v_val_4784_);
if (v___x_4785_ == 0)
{
lean_object* v___x_4786_; 
lean_dec_ref(v___f_4754_);
v___x_4786_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27(v_stream_4752_, v_chunk_4753_);
return v___x_4786_;
}
else
{
lean_object* v___x_4787_; lean_object* v___x_4788_; 
lean_dec_ref(v_chunk_4753_);
lean_dec_ref(v_stream_4752_);
v___x_4787_ = lean_box(0);
v___x_4788_ = lean_apply_2(v___f_4754_, v___x_4787_, lean_box(0));
return v___x_4788_;
}
}
else
{
lean_object* v___x_4777_; lean_object* v___x_4778_; uint8_t v___x_4779_; uint8_t v___x_4780_; lean_object* v___x_4781_; lean_object* v___x_4782_; lean_object* v___x_4783_; 
lean_dec_ref(v___f_4754_);
lean_dec_ref(v_chunk_4753_);
lean_dec_ref(v_stream_4752_);
v___x_4777_ = lean_io_promise_result_opt(v_a_4749_);
v___x_4778_ = lean_unsigned_to_nat(0u);
v___x_4779_ = 0;
v___x_4780_ = 1;
v___x_4781_ = lean_task_map(v___f_4750_, v___x_4777_, v___x_4778_, v___x_4780_);
v___x_4782_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4782_, 0, v___x_4781_);
v___x_4783_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4778_, v___x_4779_, v___x_4782_, v___f_4751_);
return v___x_4783_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__10___boxed(lean_object* v_a_4789_, lean_object* v___f_4790_, lean_object* v___f_4791_, lean_object* v_stream_4792_, lean_object* v_chunk_4793_, lean_object* v___f_4794_, lean_object* v_x_4795_, lean_object* v___y_4796_){
_start:
{
lean_object* v_res_4797_; 
v_res_4797_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__10(v_a_4789_, v___f_4790_, v___f_4791_, v_stream_4792_, v_chunk_4793_, v___f_4794_, v_x_4795_);
lean_dec(v_a_4789_);
return v_res_4797_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__11(lean_object* v_chunk_4798_, lean_object* v___f_4799_, lean_object* v___f_4800_, lean_object* v___f_4801_, lean_object* v_stream_4802_, lean_object* v___f_4803_, lean_object* v_x_4804_){
_start:
{
if (lean_ptr_tag(v_x_4804_) == 0)
{
lean_object* v_a_4806_; lean_object* v___x_4808_; uint8_t v_isShared_4809_; uint8_t v_isSharedCheck_4814_; 
lean_dec_ref(v___f_4803_);
lean_dec_ref(v_stream_4802_);
lean_dec_ref(v___f_4801_);
lean_dec_ref(v___f_4800_);
lean_dec_ref(v___f_4799_);
lean_dec_ref(v_chunk_4798_);
v_a_4806_ = lean_ctor_get(v_x_4804_, 0);
v_isSharedCheck_4814_ = !lean_is_exclusive(v_x_4804_);
if (v_isSharedCheck_4814_ == 0)
{
v___x_4808_ = v_x_4804_;
v_isShared_4809_ = v_isSharedCheck_4814_;
goto v_resetjp_4807_;
}
else
{
lean_inc(v_a_4806_);
lean_dec(v_x_4804_);
v___x_4808_ = lean_box(0);
v_isShared_4809_ = v_isSharedCheck_4814_;
goto v_resetjp_4807_;
}
v_resetjp_4807_:
{
lean_object* v___x_4811_; 
if (v_isShared_4809_ == 0)
{
v___x_4811_ = v___x_4808_;
goto v_reusejp_4810_;
}
else
{
lean_object* v_reuseFailAlloc_4813_; 
v_reuseFailAlloc_4813_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4813_, 0, v_a_4806_);
v___x_4811_ = v_reuseFailAlloc_4813_;
goto v_reusejp_4810_;
}
v_reusejp_4810_:
{
lean_object* v___x_4812_; 
v___x_4812_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4812_, 0, v___x_4811_);
return v___x_4812_;
}
}
}
else
{
lean_object* v_a_4815_; lean_object* v___f_4816_; lean_object* v___f_4817_; lean_object* v___x_4818_; uint8_t v___x_4819_; lean_object* v___x_4820_; lean_object* v___x_4821_; 
v_a_4815_ = lean_ctor_get(v_x_4804_, 0);
lean_inc_n(v_a_4815_, 2);
lean_dec_ref_known(v_x_4804_, 1);
lean_inc_ref(v_chunk_4798_);
v___f_4816_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__9___boxed), 5, 3);
lean_closure_set(v___f_4816_, 0, v_chunk_4798_);
lean_closure_set(v___f_4816_, 1, v_a_4815_);
lean_closure_set(v___f_4816_, 2, v___f_4799_);
lean_inc_ref(v_stream_4802_);
v___f_4817_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__10___boxed), 8, 6);
lean_closure_set(v___f_4817_, 0, v_a_4815_);
lean_closure_set(v___f_4817_, 1, v___f_4800_);
lean_closure_set(v___f_4817_, 2, v___f_4801_);
lean_closure_set(v___f_4817_, 3, v_stream_4802_);
lean_closure_set(v___f_4817_, 4, v_chunk_4798_);
lean_closure_set(v___f_4817_, 5, v___f_4803_);
v___x_4818_ = lean_unsigned_to_nat(0u);
v___x_4819_ = 0;
v___x_4820_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_4802_, v___f_4816_);
v___x_4821_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4818_, v___x_4819_, v___x_4820_, v___f_4817_);
return v___x_4821_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__11___boxed(lean_object* v_chunk_4822_, lean_object* v___f_4823_, lean_object* v___f_4824_, lean_object* v___f_4825_, lean_object* v_stream_4826_, lean_object* v___f_4827_, lean_object* v_x_4828_, lean_object* v___y_4829_){
_start:
{
lean_object* v_res_4830_; 
v_res_4830_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__11(v_chunk_4822_, v___f_4823_, v___f_4824_, v___f_4825_, v_stream_4826_, v___f_4827_, v_x_4828_);
return v_res_4830_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27(lean_object* v_stream_4831_, lean_object* v_chunk_4832_){
_start:
{
lean_object* v___f_4834_; lean_object* v___f_4835_; lean_object* v___f_4836_; lean_object* v___f_4837_; lean_object* v___f_4838_; lean_object* v___x_4839_; uint8_t v___x_4840_; lean_object* v___x_4841_; lean_object* v___x_4842_; lean_object* v___x_4843_; lean_object* v___x_4844_; 
v___f_4834_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___closed__0));
v___f_4835_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___closed__1));
v___f_4836_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___closed__2));
v___f_4837_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___closed__3));
v___f_4838_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__11___boxed), 8, 6);
lean_closure_set(v___f_4838_, 0, v_chunk_4832_);
lean_closure_set(v___f_4838_, 1, v___f_4834_);
lean_closure_set(v___f_4838_, 2, v___f_4837_);
lean_closure_set(v___f_4838_, 3, v___f_4836_);
lean_closure_set(v___f_4838_, 4, v_stream_4831_);
lean_closure_set(v___f_4838_, 5, v___f_4835_);
v___x_4839_ = lean_unsigned_to_nat(0u);
v___x_4840_ = 0;
v___x_4841_ = lean_io_promise_new();
v___x_4842_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4842_, 0, v___x_4841_);
v___x_4843_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4843_, 0, v___x_4842_);
v___x_4844_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4839_, v___x_4840_, v___x_4843_, v___f_4838_);
return v___x_4844_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___boxed(lean_object* v_stream_4845_, lean_object* v_chunk_4846_, lean_object* v_a_4847_){
_start:
{
lean_object* v_res_4848_; 
v_res_4848_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27(v_stream_4845_, v_chunk_4846_);
return v_res_4848_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_send___lam__0(lean_object* v_stream_4849_, lean_object* v_x_4850_){
_start:
{
if (lean_ptr_tag(v_x_4850_) == 0)
{
lean_object* v_a_4852_; lean_object* v___x_4854_; uint8_t v_isShared_4855_; uint8_t v_isSharedCheck_4860_; 
lean_dec_ref(v_stream_4849_);
v_a_4852_ = lean_ctor_get(v_x_4850_, 0);
v_isSharedCheck_4860_ = !lean_is_exclusive(v_x_4850_);
if (v_isSharedCheck_4860_ == 0)
{
v___x_4854_ = v_x_4850_;
v_isShared_4855_ = v_isSharedCheck_4860_;
goto v_resetjp_4853_;
}
else
{
lean_inc(v_a_4852_);
lean_dec(v_x_4850_);
v___x_4854_ = lean_box(0);
v_isShared_4855_ = v_isSharedCheck_4860_;
goto v_resetjp_4853_;
}
v_resetjp_4853_:
{
lean_object* v___x_4857_; 
if (v_isShared_4855_ == 0)
{
v___x_4857_ = v___x_4854_;
goto v_reusejp_4856_;
}
else
{
lean_object* v_reuseFailAlloc_4859_; 
v_reuseFailAlloc_4859_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4859_, 0, v_a_4852_);
v___x_4857_ = v_reuseFailAlloc_4859_;
goto v_reusejp_4856_;
}
v_reusejp_4856_:
{
lean_object* v___x_4858_; 
v___x_4858_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4858_, 0, v___x_4857_);
return v___x_4858_;
}
}
}
else
{
lean_object* v_a_4861_; 
v_a_4861_ = lean_ctor_get(v_x_4850_, 0);
lean_inc(v_a_4861_);
lean_dec_ref_known(v_x_4850_, 1);
if (lean_obj_tag(v_a_4861_) == 0)
{
lean_object* v_a_4862_; lean_object* v___x_4864_; uint8_t v_isShared_4865_; uint8_t v_isSharedCheck_4870_; 
lean_dec_ref(v_stream_4849_);
v_a_4862_ = lean_ctor_get(v_a_4861_, 0);
v_isSharedCheck_4870_ = !lean_is_exclusive(v_a_4861_);
if (v_isSharedCheck_4870_ == 0)
{
v___x_4864_ = v_a_4861_;
v_isShared_4865_ = v_isSharedCheck_4870_;
goto v_resetjp_4863_;
}
else
{
lean_inc(v_a_4862_);
lean_dec(v_a_4861_);
v___x_4864_ = lean_box(0);
v_isShared_4865_ = v_isSharedCheck_4870_;
goto v_resetjp_4863_;
}
v_resetjp_4863_:
{
lean_object* v___x_4867_; 
if (v_isShared_4865_ == 0)
{
v___x_4867_ = v___x_4864_;
goto v_reusejp_4866_;
}
else
{
lean_object* v_reuseFailAlloc_4869_; 
v_reuseFailAlloc_4869_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4869_, 0, v_a_4862_);
v___x_4867_ = v_reuseFailAlloc_4869_;
goto v_reusejp_4866_;
}
v_reusejp_4866_:
{
lean_object* v___x_4868_; 
v___x_4868_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4868_, 0, v___x_4867_);
return v___x_4868_;
}
}
}
else
{
lean_object* v_a_4871_; 
v_a_4871_ = lean_ctor_get(v_a_4861_, 0);
lean_inc(v_a_4871_);
lean_dec_ref_known(v_a_4861_, 1);
if (!lean_is_scalar(v_a_4871_))
{
lean_object* v_val_4873_; lean_object* v_data_4874_; lean_object* v_extensions_4875_; uint8_t v___x_4876_; 
v_val_4873_ = lean_ctor_get(v_a_4871_, 0);
lean_inc(v_val_4873_);
lean_dec_ref_known(v_a_4871_, 1);
v_data_4874_ = lean_ctor_get(v_val_4873_, 0);
v_extensions_4875_ = lean_ctor_get(v_val_4873_, 1);
v___x_4876_ = l_ByteArray_isEmpty(v_data_4874_);
if (v___x_4876_ == 0)
{
lean_object* v___x_4877_; 
v___x_4877_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27(v_stream_4849_, v_val_4873_);
return v___x_4877_;
}
else
{
lean_object* v___x_4878_; lean_object* v___x_4879_; uint8_t v___x_4880_; 
v___x_4878_ = lean_array_get_size(v_extensions_4875_);
v___x_4879_ = lean_unsigned_to_nat(0u);
v___x_4880_ = lean_nat_dec_eq(v___x_4878_, v___x_4879_);
if (v___x_4880_ == 0)
{
lean_object* v___x_4881_; 
v___x_4881_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27(v_stream_4849_, v_val_4873_);
return v___x_4881_;
}
else
{
lean_object* v___x_4882_; 
lean_dec(v_val_4873_);
lean_dec_ref(v_stream_4849_);
v___x_4882_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_4882_;
}
}
}
else
{
lean_object* v___x_4872_; 
lean_dec_ref(v_stream_4849_);
v___x_4872_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_4872_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_send___lam__0___boxed(lean_object* v_stream_4883_, lean_object* v_x_4884_, lean_object* v___y_4885_){
_start:
{
lean_object* v_res_4886_; 
v_res_4886_ = l_Std_Http_Body_Stream_send___lam__0(v_stream_4883_, v_x_4884_);
return v_res_4886_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_send(lean_object* v_stream_4887_, lean_object* v_chunk_4888_, uint8_t v_incomplete_4889_){
_start:
{
lean_object* v___f_4891_; lean_object* v___x_4892_; uint8_t v___x_4893_; lean_object* v___x_4894_; lean_object* v___x_4895_; lean_object* v___x_4896_; lean_object* v___x_4897_; 
lean_inc_ref(v_stream_4887_);
v___f_4891_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_send___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4891_, 0, v_stream_4887_);
v___x_4892_ = lean_unsigned_to_nat(0u);
v___x_4893_ = 0;
v___x_4894_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend(v_stream_4887_, v_chunk_4888_, v_incomplete_4889_);
v___x_4895_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4895_, 0, v___x_4894_);
v___x_4896_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4896_, 0, v___x_4895_);
v___x_4897_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4892_, v___x_4893_, v___x_4896_, v___f_4891_);
return v___x_4897_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_send___boxed(lean_object* v_stream_4898_, lean_object* v_chunk_4899_, lean_object* v_incomplete_4900_, lean_object* v_a_4901_){
_start:
{
uint8_t v_incomplete_boxed_4902_; lean_object* v_res_4903_; 
v_incomplete_boxed_4902_ = lean_unbox(v_incomplete_4900_);
v_res_4903_ = l_Std_Http_Body_Stream_send(v_stream_4898_, v_chunk_4899_, v_incomplete_boxed_4902_);
return v_res_4903_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__0(lean_object* v_x_4908_){
_start:
{
if (lean_ptr_tag(v_x_4908_) == 0)
{
lean_object* v_a_4910_; lean_object* v___x_4912_; uint8_t v_isShared_4913_; uint8_t v_isSharedCheck_4918_; 
v_a_4910_ = lean_ctor_get(v_x_4908_, 0);
v_isSharedCheck_4918_ = !lean_is_exclusive(v_x_4908_);
if (v_isSharedCheck_4918_ == 0)
{
v___x_4912_ = v_x_4908_;
v_isShared_4913_ = v_isSharedCheck_4918_;
goto v_resetjp_4911_;
}
else
{
lean_inc(v_a_4910_);
lean_dec(v_x_4908_);
v___x_4912_ = lean_box(0);
v_isShared_4913_ = v_isSharedCheck_4918_;
goto v_resetjp_4911_;
}
v_resetjp_4911_:
{
lean_object* v___x_4915_; 
if (v_isShared_4913_ == 0)
{
v___x_4915_ = v___x_4912_;
goto v_reusejp_4914_;
}
else
{
lean_object* v_reuseFailAlloc_4917_; 
v_reuseFailAlloc_4917_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4917_, 0, v_a_4910_);
v___x_4915_ = v_reuseFailAlloc_4917_;
goto v_reusejp_4914_;
}
v_reusejp_4914_:
{
lean_object* v___x_4916_; 
v___x_4916_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4916_, 0, v___x_4915_);
return v___x_4916_;
}
}
}
else
{
lean_object* v___x_4919_; 
lean_dec_ref_known(v_x_4908_, 1);
v___x_4919_ = ((lean_object*)(l_Std_Http_Body_Stream_offer___lam__0___closed__1));
return v___x_4919_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__0___boxed(lean_object* v_x_4920_, lean_object* v___y_4921_){
_start:
{
lean_object* v_res_4922_; 
v_res_4922_ = l_Std_Http_Body_Stream_offer___lam__0(v_x_4920_);
return v_res_4922_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__1(lean_object* v_____r_4923_, lean_object* v___y_4924_){
_start:
{
lean_object* v___x_4926_; 
v___x_4926_ = ((lean_object*)(l_Std_Http_Body_Stream_offer___lam__0___closed__1));
return v___x_4926_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__1___boxed(lean_object* v_____r_4927_, lean_object* v___y_4928_, lean_object* v___y_4929_){
_start:
{
lean_object* v_res_4930_; 
v_res_4930_ = l_Std_Http_Body_Stream_offer___lam__1(v_____r_4927_, v___y_4928_);
lean_dec(v___y_4928_);
return v_res_4930_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__3(lean_object* v_x_4931_){
_start:
{
if (lean_ptr_tag(v_x_4931_) == 0)
{
lean_object* v_a_4933_; lean_object* v___x_4935_; uint8_t v_isShared_4936_; uint8_t v_isSharedCheck_4941_; 
v_a_4933_ = lean_ctor_get(v_x_4931_, 0);
v_isSharedCheck_4941_ = !lean_is_exclusive(v_x_4931_);
if (v_isSharedCheck_4941_ == 0)
{
v___x_4935_ = v_x_4931_;
v_isShared_4936_ = v_isSharedCheck_4941_;
goto v_resetjp_4934_;
}
else
{
lean_inc(v_a_4933_);
lean_dec(v_x_4931_);
v___x_4935_ = lean_box(0);
v_isShared_4936_ = v_isSharedCheck_4941_;
goto v_resetjp_4934_;
}
v_resetjp_4934_:
{
lean_object* v___x_4938_; 
if (v_isShared_4936_ == 0)
{
v___x_4938_ = v___x_4935_;
goto v_reusejp_4937_;
}
else
{
lean_object* v_reuseFailAlloc_4940_; 
v_reuseFailAlloc_4940_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4940_, 0, v_a_4933_);
v___x_4938_ = v_reuseFailAlloc_4940_;
goto v_reusejp_4937_;
}
v_reusejp_4937_:
{
lean_object* v___x_4939_; 
v___x_4939_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4939_, 0, v___x_4938_);
return v___x_4939_;
}
}
}
else
{
lean_object* v_a_4942_; lean_object* v___x_4944_; uint8_t v_isShared_4945_; uint8_t v_isSharedCheck_4958_; 
v_a_4942_ = lean_ctor_get(v_x_4931_, 0);
v_isSharedCheck_4958_ = !lean_is_exclusive(v_x_4931_);
if (v_isSharedCheck_4958_ == 0)
{
v___x_4944_ = v_x_4931_;
v_isShared_4945_ = v_isSharedCheck_4958_;
goto v_resetjp_4943_;
}
else
{
lean_inc(v_a_4942_);
lean_dec(v_x_4931_);
v___x_4944_ = lean_box(0);
v_isShared_4945_ = v_isSharedCheck_4958_;
goto v_resetjp_4943_;
}
v_resetjp_4943_:
{
if (lean_obj_tag(v_a_4942_) == 1)
{
lean_object* v_val_4946_; lean_object* v___x_4948_; uint8_t v_isShared_4949_; uint8_t v_isSharedCheck_4956_; 
v_val_4946_ = lean_ctor_get(v_a_4942_, 0);
v_isSharedCheck_4956_ = !lean_is_exclusive(v_a_4942_);
if (v_isSharedCheck_4956_ == 0)
{
v___x_4948_ = v_a_4942_;
v_isShared_4949_ = v_isSharedCheck_4956_;
goto v_resetjp_4947_;
}
else
{
lean_inc(v_val_4946_);
lean_dec(v_a_4942_);
v___x_4948_ = lean_box(0);
v_isShared_4949_ = v_isSharedCheck_4956_;
goto v_resetjp_4947_;
}
v_resetjp_4947_:
{
lean_object* v___x_4951_; 
if (v_isShared_4945_ == 0)
{
lean_ctor_set_tag(v___x_4944_, 0);
lean_ctor_set(v___x_4944_, 0, v_val_4946_);
v___x_4951_ = v___x_4944_;
goto v_reusejp_4950_;
}
else
{
lean_object* v_reuseFailAlloc_4955_; 
v_reuseFailAlloc_4955_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4955_, 0, v_val_4946_);
v___x_4951_ = v_reuseFailAlloc_4955_;
goto v_reusejp_4950_;
}
v_reusejp_4950_:
{
lean_object* v___x_4953_; 
if (v_isShared_4949_ == 0)
{
lean_ctor_set_tag(v___x_4948_, 0);
lean_ctor_set(v___x_4948_, 0, v___x_4951_);
v___x_4953_ = v___x_4948_;
goto v_reusejp_4952_;
}
else
{
lean_object* v_reuseFailAlloc_4954_; 
v_reuseFailAlloc_4954_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4954_, 0, v___x_4951_);
v___x_4953_ = v_reuseFailAlloc_4954_;
goto v_reusejp_4952_;
}
v_reusejp_4952_:
{
return v___x_4953_;
}
}
}
}
else
{
lean_object* v___x_4957_; 
lean_del_object(v___x_4944_);
lean_dec(v_a_4942_);
v___x_4957_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_4957_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__3___boxed(lean_object* v_x_4959_, lean_object* v___y_4960_){
_start:
{
lean_object* v_res_4961_; 
v_res_4961_ = l_Std_Http_Body_Stream_offer___lam__3(v_x_4959_);
return v_res_4961_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__2(lean_object* v___f_4962_, lean_object* v___y_4963_, lean_object* v_x_4964_){
_start:
{
if (lean_ptr_tag(v_x_4964_) == 0)
{
lean_object* v_a_4966_; lean_object* v___x_4968_; uint8_t v_isShared_4969_; uint8_t v_isSharedCheck_4974_; 
lean_dec_ref(v___f_4962_);
v_a_4966_ = lean_ctor_get(v_x_4964_, 0);
v_isSharedCheck_4974_ = !lean_is_exclusive(v_x_4964_);
if (v_isSharedCheck_4974_ == 0)
{
v___x_4968_ = v_x_4964_;
v_isShared_4969_ = v_isSharedCheck_4974_;
goto v_resetjp_4967_;
}
else
{
lean_inc(v_a_4966_);
lean_dec(v_x_4964_);
v___x_4968_ = lean_box(0);
v_isShared_4969_ = v_isSharedCheck_4974_;
goto v_resetjp_4967_;
}
v_resetjp_4967_:
{
lean_object* v___x_4971_; 
if (v_isShared_4969_ == 0)
{
v___x_4971_ = v___x_4968_;
goto v_reusejp_4970_;
}
else
{
lean_object* v_reuseFailAlloc_4973_; 
v_reuseFailAlloc_4973_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4973_, 0, v_a_4966_);
v___x_4971_ = v_reuseFailAlloc_4973_;
goto v_reusejp_4970_;
}
v_reusejp_4970_:
{
lean_object* v___x_4972_; 
v___x_4972_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4972_, 0, v___x_4971_);
return v___x_4972_;
}
}
}
else
{
lean_object* v_a_4975_; lean_object* v___x_4976_; 
v_a_4975_ = lean_ctor_get(v_x_4964_, 0);
lean_inc(v_a_4975_);
lean_dec_ref_known(v_x_4964_, 1);
lean_inc(v___y_4963_);
v___x_4976_ = lean_apply_3(v___f_4962_, v_a_4975_, v___y_4963_, lean_box(0));
return v___x_4976_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__2___boxed(lean_object* v___f_4977_, lean_object* v___y_4978_, lean_object* v_x_4979_, lean_object* v___y_4980_){
_start:
{
lean_object* v_res_4981_; 
v_res_4981_ = l_Std_Http_Body_Stream_offer___lam__2(v___f_4977_, v___y_4978_, v_x_4979_);
lean_dec(v___y_4978_);
return v_res_4981_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__5(lean_object* v_toSend_4988_, lean_object* v_a_4989_, uint8_t v_closeAfter_4990_, lean_object* v___y_4991_, uint8_t v___y_4992_, lean_object* v___f_4993_, lean_object* v_x_4994_){
_start:
{
if (lean_ptr_tag(v_x_4994_) == 0)
{
lean_object* v_a_4996_; lean_object* v___x_4998_; uint8_t v_isShared_4999_; uint8_t v_isSharedCheck_5004_; 
lean_dec_ref(v___f_4993_);
lean_dec(v_a_4989_);
lean_dec_ref(v_toSend_4988_);
v_a_4996_ = lean_ctor_get(v_x_4994_, 0);
v_isSharedCheck_5004_ = !lean_is_exclusive(v_x_4994_);
if (v_isSharedCheck_5004_ == 0)
{
v___x_4998_ = v_x_4994_;
v_isShared_4999_ = v_isSharedCheck_5004_;
goto v_resetjp_4997_;
}
else
{
lean_inc(v_a_4996_);
lean_dec(v_x_4994_);
v___x_4998_ = lean_box(0);
v_isShared_4999_ = v_isSharedCheck_5004_;
goto v_resetjp_4997_;
}
v_resetjp_4997_:
{
lean_object* v___x_5001_; 
if (v_isShared_4999_ == 0)
{
v___x_5001_ = v___x_4998_;
goto v_reusejp_5000_;
}
else
{
lean_object* v_reuseFailAlloc_5003_; 
v_reuseFailAlloc_5003_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5003_, 0, v_a_4996_);
v___x_5001_ = v_reuseFailAlloc_5003_;
goto v_reusejp_5000_;
}
v_reusejp_5000_:
{
lean_object* v___x_5002_; 
v___x_5002_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5002_, 0, v___x_5001_);
return v___x_5002_;
}
}
}
else
{
lean_object* v_a_5005_; lean_object* v_pendingProducer_5006_; 
v_a_5005_ = lean_ctor_get(v_x_4994_, 0);
lean_inc(v_a_5005_);
lean_dec_ref_known(v_x_4994_, 1);
v_pendingProducer_5006_ = lean_ctor_get(v_a_5005_, 0);
if (!lean_is_scalar(v_pendingProducer_5006_))
{
lean_object* v___x_5027_; 
lean_dec(v_a_5005_);
lean_dec_ref(v___f_4993_);
lean_dec(v_a_4989_);
lean_dec_ref(v_toSend_4988_);
v___x_5027_ = ((lean_object*)(l_Std_Http_Body_Stream_offer___lam__5___closed__2));
return v___x_5027_;
}
else
{
lean_object* v_pendingConsumer_5007_; lean_object* v_interestWaiter_5008_; lean_object* v_closedWaiter_5009_; lean_object* v_ended_5010_; lean_object* v_knownSize_5011_; lean_object* v_pendingIncomplete_5012_; lean_object* v___x_5014_; uint8_t v_isShared_5015_; uint8_t v_isSharedCheck_5025_; 
v_pendingConsumer_5007_ = lean_ctor_get(v_a_5005_, 1);
v_interestWaiter_5008_ = lean_ctor_get(v_a_5005_, 2);
v_closedWaiter_5009_ = lean_ctor_get(v_a_5005_, 3);
v_ended_5010_ = lean_ctor_get(v_a_5005_, 4);
v_knownSize_5011_ = lean_ctor_get(v_a_5005_, 5);
v_pendingIncomplete_5012_ = lean_ctor_get(v_a_5005_, 6);
v_isSharedCheck_5025_ = !lean_is_exclusive(v_a_5005_);
if (v_isSharedCheck_5025_ == 0)
{
lean_object* v_unused_5026_; 
v_unused_5026_ = lean_ctor_get(v_a_5005_, 0);
lean_dec(v_unused_5026_);
v___x_5014_ = v_a_5005_;
v_isShared_5015_ = v_isSharedCheck_5025_;
goto v_resetjp_5013_;
}
else
{
lean_inc(v_pendingIncomplete_5012_);
lean_inc(v_knownSize_5011_);
lean_inc(v_ended_5010_);
lean_inc(v_closedWaiter_5009_);
lean_inc(v_interestWaiter_5008_);
lean_inc(v_pendingConsumer_5007_);
lean_dec(v_a_5005_);
v___x_5014_ = lean_box(0);
v_isShared_5015_ = v_isSharedCheck_5025_;
goto v_resetjp_5013_;
}
v_resetjp_5013_:
{
lean_object* v___x_5016_; lean_object* v___x_5017_; lean_object* v___x_5019_; 
v___x_5016_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5016_, 0, v_toSend_4988_);
lean_ctor_set(v___x_5016_, 1, v_a_4989_);
v___x_5017_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5017_, 0, v___x_5016_);
if (v_isShared_5015_ == 0)
{
lean_ctor_set(v___x_5014_, 0, v___x_5017_);
v___x_5019_ = v___x_5014_;
goto v_reusejp_5018_;
}
else
{
lean_object* v_reuseFailAlloc_5024_; 
v_reuseFailAlloc_5024_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_5024_, 0, v___x_5017_);
lean_ctor_set(v_reuseFailAlloc_5024_, 1, v_pendingConsumer_5007_);
lean_ctor_set(v_reuseFailAlloc_5024_, 2, v_interestWaiter_5008_);
lean_ctor_set(v_reuseFailAlloc_5024_, 3, v_closedWaiter_5009_);
lean_ctor_set(v_reuseFailAlloc_5024_, 4, v_ended_5010_);
lean_ctor_set(v_reuseFailAlloc_5024_, 5, v_knownSize_5011_);
lean_ctor_set(v_reuseFailAlloc_5024_, 6, v_pendingIncomplete_5012_);
v___x_5019_ = v_reuseFailAlloc_5024_;
goto v_reusejp_5018_;
}
v_reusejp_5018_:
{
lean_object* v___x_5020_; lean_object* v___x_5021_; lean_object* v___x_5022_; lean_object* v___x_5023_; 
lean_ctor_set_uint8(v___x_5019_, sizeof(void*)*7, v_closeAfter_4990_);
v___x_5020_ = lean_unsigned_to_nat(0u);
v___x_5021_ = lean_st_ref_swap(v___y_4991_, v___x_5019_);
lean_dec(v___x_5021_);
v___x_5022_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_5023_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5020_, v___y_4992_, v___x_5022_, v___f_4993_);
return v___x_5023_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__5___boxed(lean_object* v_toSend_5028_, lean_object* v_a_5029_, lean_object* v_closeAfter_5030_, lean_object* v___y_5031_, lean_object* v___y_5032_, lean_object* v___f_5033_, lean_object* v_x_5034_, lean_object* v___y_5035_){
_start:
{
uint8_t v_closeAfter_boxed_5036_; uint8_t v___y_6632__boxed_5037_; lean_object* v_res_5038_; 
v_closeAfter_boxed_5036_ = lean_unbox(v_closeAfter_5030_);
v___y_6632__boxed_5037_ = lean_unbox(v___y_5032_);
v_res_5038_ = l_Std_Http_Body_Stream_offer___lam__5(v_toSend_5028_, v_a_5029_, v_closeAfter_boxed_5036_, v___y_5031_, v___y_6632__boxed_5037_, v___f_5033_, v_x_5034_);
lean_dec(v___y_5031_);
return v_res_5038_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__4(lean_object* v_toSend_5039_, lean_object* v_a_5040_, uint8_t v_closeAfter_5041_, uint8_t v___y_5042_, lean_object* v___f_5043_, lean_object* v_____r_5044_, lean_object* v___y_5045_){
_start:
{
lean_object* v___x_5047_; lean_object* v___x_5048_; lean_object* v___f_5049_; lean_object* v___x_5050_; lean_object* v___x_5051_; lean_object* v___x_5052_; lean_object* v___x_5053_; lean_object* v___x_5054_; 
v___x_5047_ = lean_box(v_closeAfter_5041_);
v___x_5048_ = lean_box(v___y_5042_);
lean_inc(v___y_5045_);
v___f_5049_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__5___boxed), 8, 6);
lean_closure_set(v___f_5049_, 0, v_toSend_5039_);
lean_closure_set(v___f_5049_, 1, v_a_5040_);
lean_closure_set(v___f_5049_, 2, v___x_5047_);
lean_closure_set(v___f_5049_, 3, v___y_5045_);
lean_closure_set(v___f_5049_, 4, v___x_5048_);
lean_closure_set(v___f_5049_, 5, v___f_5043_);
v___x_5050_ = lean_unsigned_to_nat(0u);
v___x_5051_ = lean_st_ref_get(v___y_5045_);
v___x_5052_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5052_, 0, v___x_5051_);
v___x_5053_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5053_, 0, v___x_5052_);
v___x_5054_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5050_, v___y_5042_, v___x_5053_, v___f_5049_);
return v___x_5054_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__4___boxed(lean_object* v_toSend_5055_, lean_object* v_a_5056_, lean_object* v_closeAfter_5057_, lean_object* v___y_5058_, lean_object* v___f_5059_, lean_object* v_____r_5060_, lean_object* v___y_5061_, lean_object* v___y_5062_){
_start:
{
uint8_t v_closeAfter_boxed_5063_; uint8_t v___y_6706__boxed_5064_; lean_object* v_res_5065_; 
v_closeAfter_boxed_5063_ = lean_unbox(v_closeAfter_5057_);
v___y_6706__boxed_5064_ = lean_unbox(v___y_5058_);
v_res_5065_ = l_Std_Http_Body_Stream_offer___lam__4(v_toSend_5055_, v_a_5056_, v_closeAfter_boxed_5063_, v___y_6706__boxed_5064_, v___f_5059_, v_____r_5060_, v___y_5061_);
lean_dec(v___y_5061_);
return v_res_5065_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__6(uint8_t v_closeAfter_5066_, lean_object* v___f_5067_, lean_object* v___y_5068_, uint8_t v___y_5069_, lean_object* v___f_5070_, lean_object* v_x_5071_){
_start:
{
if (lean_ptr_tag(v_x_5071_) == 0)
{
lean_object* v_a_5073_; lean_object* v___x_5075_; uint8_t v_isShared_5076_; uint8_t v_isSharedCheck_5081_; 
lean_dec_ref(v___f_5070_);
lean_dec_ref(v___f_5067_);
v_a_5073_ = lean_ctor_get(v_x_5071_, 0);
v_isSharedCheck_5081_ = !lean_is_exclusive(v_x_5071_);
if (v_isSharedCheck_5081_ == 0)
{
v___x_5075_ = v_x_5071_;
v_isShared_5076_ = v_isSharedCheck_5081_;
goto v_resetjp_5074_;
}
else
{
lean_inc(v_a_5073_);
lean_dec(v_x_5071_);
v___x_5075_ = lean_box(0);
v_isShared_5076_ = v_isSharedCheck_5081_;
goto v_resetjp_5074_;
}
v_resetjp_5074_:
{
lean_object* v___x_5078_; 
if (v_isShared_5076_ == 0)
{
v___x_5078_ = v___x_5075_;
goto v_reusejp_5077_;
}
else
{
lean_object* v_reuseFailAlloc_5080_; 
v_reuseFailAlloc_5080_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5080_, 0, v_a_5073_);
v___x_5078_ = v_reuseFailAlloc_5080_;
goto v_reusejp_5077_;
}
v_reusejp_5077_:
{
lean_object* v___x_5079_; 
v___x_5079_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5079_, 0, v___x_5078_);
return v___x_5079_;
}
}
}
else
{
lean_dec_ref_known(v_x_5071_, 1);
if (v_closeAfter_5066_ == 0)
{
lean_object* v___x_5082_; lean_object* v___x_5083_; 
lean_dec_ref(v___f_5070_);
v___x_5082_ = lean_box(0);
lean_inc(v___y_5068_);
v___x_5083_ = lean_apply_3(v___f_5067_, v___x_5082_, v___y_5068_, lean_box(0));
return v___x_5083_;
}
else
{
lean_object* v___x_5084_; lean_object* v___x_5085_; lean_object* v___x_5086_; lean_object* v___x_5087_; 
lean_dec_ref(v___f_5067_);
v___x_5084_ = lean_box(0);
v___x_5085_ = lean_unsigned_to_nat(0u);
v___x_5086_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3(v___x_5084_, v___y_5068_);
v___x_5087_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5085_, v___y_5069_, v___x_5086_, v___f_5070_);
return v___x_5087_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__6___boxed(lean_object* v_closeAfter_5088_, lean_object* v___f_5089_, lean_object* v___y_5090_, lean_object* v___y_5091_, lean_object* v___f_5092_, lean_object* v_x_5093_, lean_object* v___y_5094_){
_start:
{
uint8_t v_closeAfter_boxed_5095_; uint8_t v___y_6741__boxed_5096_; lean_object* v_res_5097_; 
v_closeAfter_boxed_5095_ = lean_unbox(v_closeAfter_5088_);
v___y_6741__boxed_5096_ = lean_unbox(v___y_5091_);
v_res_5097_ = l_Std_Http_Body_Stream_offer___lam__6(v_closeAfter_boxed_5095_, v___f_5089_, v___y_5090_, v___y_6741__boxed_5096_, v___f_5092_, v_x_5093_);
lean_dec(v___y_5090_);
return v_res_5097_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__7(lean_object* v___f_5098_, lean_object* v___y_5099_, lean_object* v_toSend_5100_, uint8_t v___y_5101_, lean_object* v___f_5102_, lean_object* v_x_5103_){
_start:
{
if (lean_ptr_tag(v_x_5103_) == 0)
{
lean_object* v_a_5105_; lean_object* v___x_5107_; uint8_t v_isShared_5108_; uint8_t v_isSharedCheck_5113_; 
lean_dec_ref(v___f_5102_);
lean_dec_ref(v___f_5098_);
v_a_5105_ = lean_ctor_get(v_x_5103_, 0);
v_isSharedCheck_5113_ = !lean_is_exclusive(v_x_5103_);
if (v_isSharedCheck_5113_ == 0)
{
v___x_5107_ = v_x_5103_;
v_isShared_5108_ = v_isSharedCheck_5113_;
goto v_resetjp_5106_;
}
else
{
lean_inc(v_a_5105_);
lean_dec(v_x_5103_);
v___x_5107_ = lean_box(0);
v_isShared_5108_ = v_isSharedCheck_5113_;
goto v_resetjp_5106_;
}
v_resetjp_5106_:
{
lean_object* v___x_5110_; 
if (v_isShared_5108_ == 0)
{
v___x_5110_ = v___x_5107_;
goto v_reusejp_5109_;
}
else
{
lean_object* v_reuseFailAlloc_5112_; 
v_reuseFailAlloc_5112_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5112_, 0, v_a_5105_);
v___x_5110_ = v_reuseFailAlloc_5112_;
goto v_reusejp_5109_;
}
v_reusejp_5109_:
{
lean_object* v___x_5111_; 
v___x_5111_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5111_, 0, v___x_5110_);
return v___x_5111_;
}
}
}
else
{
lean_object* v_a_5114_; uint8_t v___x_5115_; 
v_a_5114_ = lean_ctor_get(v_x_5103_, 0);
lean_inc(v_a_5114_);
lean_dec_ref_known(v_x_5103_, 1);
v___x_5115_ = lean_unbox(v_a_5114_);
lean_dec(v_a_5114_);
if (v___x_5115_ == 0)
{
lean_object* v___x_5116_; lean_object* v___x_5117_; 
lean_dec_ref(v___f_5102_);
v___x_5116_ = lean_box(0);
lean_inc(v___y_5099_);
v___x_5117_ = lean_apply_3(v___f_5098_, v___x_5116_, v___y_5099_, lean_box(0));
return v___x_5117_;
}
else
{
lean_object* v___x_5118_; lean_object* v___x_5119_; lean_object* v_pendingProducer_5120_; lean_object* v_pendingConsumer_5121_; lean_object* v_interestWaiter_5122_; lean_object* v_closedWaiter_5123_; lean_object* v_ended_5124_; lean_object* v_knownSize_5125_; lean_object* v_pendingIncomplete_5126_; uint8_t v_closeAfterProducer_5127_; lean_object* v___x_5129_; uint8_t v_isShared_5130_; uint8_t v_isSharedCheck_5138_; 
lean_dec_ref(v___f_5098_);
v___x_5118_ = lean_unsigned_to_nat(0u);
v___x_5119_ = lean_st_ref_take(v___y_5099_);
v_pendingProducer_5120_ = lean_ctor_get(v___x_5119_, 0);
v_pendingConsumer_5121_ = lean_ctor_get(v___x_5119_, 1);
v_interestWaiter_5122_ = lean_ctor_get(v___x_5119_, 2);
v_closedWaiter_5123_ = lean_ctor_get(v___x_5119_, 3);
v_ended_5124_ = lean_ctor_get(v___x_5119_, 4);
v_knownSize_5125_ = lean_ctor_get(v___x_5119_, 5);
v_pendingIncomplete_5126_ = lean_ctor_get(v___x_5119_, 6);
v_closeAfterProducer_5127_ = lean_ctor_get_uint8(v___x_5119_, sizeof(void*)*7);
v_isSharedCheck_5138_ = !lean_is_exclusive(v___x_5119_);
if (v_isSharedCheck_5138_ == 0)
{
v___x_5129_ = v___x_5119_;
v_isShared_5130_ = v_isSharedCheck_5138_;
goto v_resetjp_5128_;
}
else
{
lean_inc(v_pendingIncomplete_5126_);
lean_inc(v_knownSize_5125_);
lean_inc(v_ended_5124_);
lean_inc(v_closedWaiter_5123_);
lean_inc(v_interestWaiter_5122_);
lean_inc(v_pendingConsumer_5121_);
lean_inc(v_pendingProducer_5120_);
lean_dec(v___x_5119_);
v___x_5129_ = lean_box(0);
v_isShared_5130_ = v_isSharedCheck_5138_;
goto v_resetjp_5128_;
}
v_resetjp_5128_:
{
lean_object* v___x_5131_; lean_object* v___x_5133_; 
v___x_5131_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize(v_knownSize_5125_, v_toSend_5100_);
if (v_isShared_5130_ == 0)
{
lean_ctor_set(v___x_5129_, 5, v___x_5131_);
v___x_5133_ = v___x_5129_;
goto v_reusejp_5132_;
}
else
{
lean_object* v_reuseFailAlloc_5137_; 
v_reuseFailAlloc_5137_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_5137_, 0, v_pendingProducer_5120_);
lean_ctor_set(v_reuseFailAlloc_5137_, 1, v_pendingConsumer_5121_);
lean_ctor_set(v_reuseFailAlloc_5137_, 2, v_interestWaiter_5122_);
lean_ctor_set(v_reuseFailAlloc_5137_, 3, v_closedWaiter_5123_);
lean_ctor_set(v_reuseFailAlloc_5137_, 4, v_ended_5124_);
lean_ctor_set(v_reuseFailAlloc_5137_, 5, v___x_5131_);
lean_ctor_set(v_reuseFailAlloc_5137_, 6, v_pendingIncomplete_5126_);
lean_ctor_set_uint8(v_reuseFailAlloc_5137_, sizeof(void*)*7, v_closeAfterProducer_5127_);
v___x_5133_ = v_reuseFailAlloc_5137_;
goto v_reusejp_5132_;
}
v_reusejp_5132_:
{
lean_object* v___x_5134_; lean_object* v___x_5135_; lean_object* v___x_5136_; 
v___x_5134_ = lean_st_ref_put(v___y_5099_, v___x_5133_);
v___x_5135_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_5136_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5118_, v___y_5101_, v___x_5135_, v___f_5102_);
return v___x_5136_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__7___boxed(lean_object* v___f_5139_, lean_object* v___y_5140_, lean_object* v_toSend_5141_, lean_object* v___y_5142_, lean_object* v___f_5143_, lean_object* v_x_5144_, lean_object* v___y_5145_){
_start:
{
uint8_t v___y_6793__boxed_5146_; lean_object* v_res_5147_; 
v___y_6793__boxed_5146_ = lean_unbox(v___y_5142_);
v_res_5147_ = l_Std_Http_Body_Stream_offer___lam__7(v___f_5139_, v___y_5140_, v_toSend_5141_, v___y_6793__boxed_5146_, v___f_5143_, v_x_5144_);
lean_dec_ref(v_toSend_5141_);
lean_dec(v___y_5140_);
return v_res_5147_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__8(lean_object* v_toSend_5148_, lean_object* v_val_5149_, uint8_t v___y_5150_, lean_object* v___f_5151_, lean_object* v_x_5152_){
_start:
{
if (lean_ptr_tag(v_x_5152_) == 0)
{
lean_object* v_a_5154_; lean_object* v___x_5156_; uint8_t v_isShared_5157_; uint8_t v_isSharedCheck_5162_; 
lean_dec_ref(v___f_5151_);
lean_dec_ref(v_toSend_5148_);
v_a_5154_ = lean_ctor_get(v_x_5152_, 0);
v_isSharedCheck_5162_ = !lean_is_exclusive(v_x_5152_);
if (v_isSharedCheck_5162_ == 0)
{
v___x_5156_ = v_x_5152_;
v_isShared_5157_ = v_isSharedCheck_5162_;
goto v_resetjp_5155_;
}
else
{
lean_inc(v_a_5154_);
lean_dec(v_x_5152_);
v___x_5156_ = lean_box(0);
v_isShared_5157_ = v_isSharedCheck_5162_;
goto v_resetjp_5155_;
}
v_resetjp_5155_:
{
lean_object* v___x_5159_; 
if (v_isShared_5157_ == 0)
{
v___x_5159_ = v___x_5156_;
goto v_reusejp_5158_;
}
else
{
lean_object* v_reuseFailAlloc_5161_; 
v_reuseFailAlloc_5161_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5161_, 0, v_a_5154_);
v___x_5159_ = v_reuseFailAlloc_5161_;
goto v_reusejp_5158_;
}
v_reusejp_5158_:
{
lean_object* v___x_5160_; 
v___x_5160_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5160_, 0, v___x_5159_);
return v___x_5160_;
}
}
}
else
{
lean_object* v___x_5164_; uint8_t v_isShared_5165_; uint8_t v_isSharedCheck_5176_; 
v_isSharedCheck_5176_ = !lean_is_exclusive(v_x_5152_);
if (v_isSharedCheck_5176_ == 0)
{
lean_object* v_unused_5177_; 
v_unused_5177_ = lean_ctor_get(v_x_5152_, 0);
lean_dec(v_unused_5177_);
v___x_5164_ = v_x_5152_;
v_isShared_5165_ = v_isSharedCheck_5176_;
goto v_resetjp_5163_;
}
else
{
lean_dec(v_x_5152_);
v___x_5164_ = lean_box(0);
v_isShared_5165_ = v_isSharedCheck_5176_;
goto v_resetjp_5163_;
}
v_resetjp_5163_:
{
lean_object* v___x_5166_; lean_object* v___x_5168_; 
v___x_5166_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5166_, 0, v_toSend_5148_);
if (v_isShared_5165_ == 0)
{
lean_ctor_set(v___x_5164_, 0, v___x_5166_);
v___x_5168_ = v___x_5164_;
goto v_reusejp_5167_;
}
else
{
lean_object* v_reuseFailAlloc_5175_; 
v_reuseFailAlloc_5175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5175_, 0, v___x_5166_);
v___x_5168_ = v_reuseFailAlloc_5175_;
goto v_reusejp_5167_;
}
v_reusejp_5167_:
{
lean_object* v___x_5169_; uint8_t v___x_5170_; lean_object* v___x_5171_; lean_object* v___x_5172_; lean_object* v___x_5173_; lean_object* v___x_5174_; 
v___x_5169_ = lean_unsigned_to_nat(0u);
v___x_5170_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve(v_val_5149_, v___x_5168_);
v___x_5171_ = lean_box(v___x_5170_);
v___x_5172_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5172_, 0, v___x_5171_);
v___x_5173_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5173_, 0, v___x_5172_);
v___x_5174_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5169_, v___y_5150_, v___x_5173_, v___f_5151_);
return v___x_5174_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__8___boxed(lean_object* v_toSend_5178_, lean_object* v_val_5179_, lean_object* v___y_5180_, lean_object* v___f_5181_, lean_object* v_x_5182_, lean_object* v___y_5183_){
_start:
{
uint8_t v___y_6864__boxed_5184_; lean_object* v_res_5185_; 
v___y_6864__boxed_5184_ = lean_unbox(v___y_5180_);
v_res_5185_ = l_Std_Http_Body_Stream_offer___lam__8(v_toSend_5178_, v_val_5179_, v___y_6864__boxed_5184_, v___f_5181_, v_x_5182_);
lean_dec_ref(v_val_5179_);
return v_res_5185_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__9(lean_object* v_toSend_5192_, lean_object* v_a_5193_, uint8_t v_closeAfter_5194_, lean_object* v___f_5195_, lean_object* v___f_5196_, lean_object* v___y_5197_, lean_object* v___f_5198_, lean_object* v___f_5199_, lean_object* v___f_5200_, lean_object* v_x_5201_){
_start:
{
if (lean_ptr_tag(v_x_5201_) == 0)
{
lean_object* v_a_5203_; lean_object* v___x_5205_; uint8_t v_isShared_5206_; uint8_t v_isSharedCheck_5211_; 
lean_dec_ref(v___f_5200_);
lean_dec_ref(v___f_5199_);
lean_dec_ref(v___f_5198_);
lean_dec_ref(v___f_5196_);
lean_dec_ref(v___f_5195_);
lean_dec(v_a_5193_);
lean_dec_ref(v_toSend_5192_);
v_a_5203_ = lean_ctor_get(v_x_5201_, 0);
v_isSharedCheck_5211_ = !lean_is_exclusive(v_x_5201_);
if (v_isSharedCheck_5211_ == 0)
{
v___x_5205_ = v_x_5201_;
v_isShared_5206_ = v_isSharedCheck_5211_;
goto v_resetjp_5204_;
}
else
{
lean_inc(v_a_5203_);
lean_dec(v_x_5201_);
v___x_5205_ = lean_box(0);
v_isShared_5206_ = v_isSharedCheck_5211_;
goto v_resetjp_5204_;
}
v_resetjp_5204_:
{
lean_object* v___x_5208_; 
if (v_isShared_5206_ == 0)
{
v___x_5208_ = v___x_5205_;
goto v_reusejp_5207_;
}
else
{
lean_object* v_reuseFailAlloc_5210_; 
v_reuseFailAlloc_5210_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5210_, 0, v_a_5203_);
v___x_5208_ = v_reuseFailAlloc_5210_;
goto v_reusejp_5207_;
}
v_reusejp_5207_:
{
lean_object* v___x_5209_; 
v___x_5209_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5209_, 0, v___x_5208_);
return v___x_5209_;
}
}
}
else
{
lean_object* v_a_5212_; lean_object* v_pendingProducer_5213_; lean_object* v_pendingConsumer_5214_; lean_object* v_interestWaiter_5215_; lean_object* v_closedWaiter_5216_; lean_object* v_ended_5217_; lean_object* v_knownSize_5218_; lean_object* v_pendingIncomplete_5219_; uint8_t v_closeAfterProducer_5220_; lean_object* v___x_5222_; uint8_t v_isShared_5223_; uint8_t v_isSharedCheck_5260_; 
v_a_5212_ = lean_ctor_get(v_x_5201_, 0);
lean_inc(v_a_5212_);
lean_dec_ref_known(v_x_5201_, 1);
v_pendingProducer_5213_ = lean_ctor_get(v_a_5212_, 0);
v_pendingConsumer_5214_ = lean_ctor_get(v_a_5212_, 1);
v_interestWaiter_5215_ = lean_ctor_get(v_a_5212_, 2);
v_closedWaiter_5216_ = lean_ctor_get(v_a_5212_, 3);
v_ended_5217_ = lean_ctor_get(v_a_5212_, 4);
v_knownSize_5218_ = lean_ctor_get(v_a_5212_, 5);
v_pendingIncomplete_5219_ = lean_ctor_get(v_a_5212_, 6);
v_closeAfterProducer_5220_ = lean_ctor_get_uint8(v_a_5212_, sizeof(void*)*7);
v_isSharedCheck_5260_ = !lean_is_exclusive(v_a_5212_);
if (v_isSharedCheck_5260_ == 0)
{
v___x_5222_ = v_a_5212_;
v_isShared_5223_ = v_isSharedCheck_5260_;
goto v_resetjp_5221_;
}
else
{
lean_inc(v_pendingIncomplete_5219_);
lean_inc(v_knownSize_5218_);
lean_inc(v_ended_5217_);
lean_inc(v_closedWaiter_5216_);
lean_inc(v_interestWaiter_5215_);
lean_inc(v_pendingConsumer_5214_);
lean_inc(v_pendingProducer_5213_);
lean_dec(v_a_5212_);
v___x_5222_ = lean_box(0);
v_isShared_5223_ = v_isSharedCheck_5260_;
goto v_resetjp_5221_;
}
v_resetjp_5221_:
{
uint8_t v___y_5225_; 
if (!lean_is_scalar(v_ended_5217_))
{
lean_object* v___x_5259_; 
lean_dec_ref_known(v_ended_5217_, 1);
lean_del_object(v___x_5222_);
lean_dec(v_pendingIncomplete_5219_);
lean_dec(v_knownSize_5218_);
lean_dec(v_closedWaiter_5216_);
lean_dec(v_interestWaiter_5215_);
lean_dec(v_pendingConsumer_5214_);
lean_dec(v_pendingProducer_5213_);
lean_dec_ref(v___f_5200_);
lean_dec_ref(v___f_5199_);
lean_dec_ref(v___f_5198_);
lean_dec_ref(v___f_5196_);
lean_dec_ref(v___f_5195_);
lean_dec(v_a_5193_);
lean_dec_ref(v_toSend_5192_);
v___x_5259_ = ((lean_object*)(l_Std_Http_Body_Stream_offer___lam__9___closed__2));
return v___x_5259_;
}
else
{
lean_object* v_data_5247_; lean_object* v_extensions_5248_; uint8_t v___x_5249_; 
v_data_5247_ = lean_ctor_get(v_toSend_5192_, 0);
v_extensions_5248_ = lean_ctor_get(v_toSend_5192_, 1);
v___x_5249_ = l_ByteArray_isEmpty(v_data_5247_);
if (v___x_5249_ == 0)
{
lean_dec_ref(v___f_5200_);
lean_dec_ref(v___f_5199_);
v___y_5225_ = v___x_5249_;
goto v___jp_5224_;
}
else
{
lean_object* v___x_5250_; lean_object* v___x_5251_; uint8_t v___x_5252_; 
v___x_5250_ = lean_array_get_size(v_extensions_5248_);
v___x_5251_ = lean_unsigned_to_nat(0u);
v___x_5252_ = lean_nat_dec_eq(v___x_5250_, v___x_5251_);
if (v___x_5252_ == 0)
{
lean_dec_ref(v___f_5200_);
lean_dec_ref(v___f_5199_);
v___y_5225_ = v___x_5252_;
goto v___jp_5224_;
}
else
{
lean_del_object(v___x_5222_);
lean_dec(v_pendingIncomplete_5219_);
lean_dec(v_knownSize_5218_);
lean_dec(v_closedWaiter_5216_);
lean_dec(v_interestWaiter_5215_);
lean_dec(v_pendingConsumer_5214_);
lean_dec(v_pendingProducer_5213_);
lean_dec_ref(v___f_5198_);
lean_dec_ref(v___f_5196_);
lean_dec_ref(v___f_5195_);
lean_dec(v_a_5193_);
lean_dec_ref(v_toSend_5192_);
if (v_closeAfter_5194_ == 0)
{
lean_object* v___x_5253_; lean_object* v___x_5254_; 
lean_dec_ref(v___f_5200_);
v___x_5253_ = lean_box(0);
lean_inc(v___y_5197_);
v___x_5254_ = lean_apply_3(v___f_5199_, v___x_5253_, v___y_5197_, lean_box(0));
return v___x_5254_;
}
else
{
uint8_t v___x_5255_; lean_object* v___x_5256_; lean_object* v___x_5257_; lean_object* v___x_5258_; 
lean_dec_ref(v___f_5199_);
v___x_5255_ = 0;
v___x_5256_ = lean_box(0);
v___x_5257_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3(v___x_5256_, v___y_5197_);
v___x_5258_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5251_, v___x_5255_, v___x_5257_, v___f_5200_);
return v___x_5258_;
}
}
}
}
v___jp_5224_:
{
lean_object* v___x_5226_; lean_object* v___x_5227_; lean_object* v___f_5228_; 
v___x_5226_ = lean_box(v_closeAfter_5194_);
v___x_5227_ = lean_box(v___y_5225_);
lean_inc_ref(v___f_5195_);
lean_inc(v_a_5193_);
lean_inc_ref(v_toSend_5192_);
v___f_5228_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__4___boxed), 8, 5);
lean_closure_set(v___f_5228_, 0, v_toSend_5192_);
lean_closure_set(v___f_5228_, 1, v_a_5193_);
lean_closure_set(v___f_5228_, 2, v___x_5226_);
lean_closure_set(v___f_5228_, 3, v___x_5227_);
lean_closure_set(v___f_5228_, 4, v___f_5195_);
if (lean_obj_tag(v_pendingConsumer_5214_) == 1)
{
lean_object* v_val_5229_; lean_object* v___x_5230_; lean_object* v___x_5231_; lean_object* v___f_5232_; lean_object* v___x_5233_; lean_object* v___f_5234_; lean_object* v___x_5235_; lean_object* v___f_5236_; lean_object* v___x_5237_; lean_object* v___x_5239_; 
lean_dec_ref(v___f_5195_);
lean_dec(v_a_5193_);
v_val_5229_ = lean_ctor_get(v_pendingConsumer_5214_, 0);
lean_inc(v_val_5229_);
lean_dec_ref_known(v_pendingConsumer_5214_, 1);
v___x_5230_ = lean_box(v_closeAfter_5194_);
v___x_5231_ = lean_box(v___y_5225_);
lean_inc_n(v___y_5197_, 2);
v___f_5232_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__6___boxed), 7, 5);
lean_closure_set(v___f_5232_, 0, v___x_5230_);
lean_closure_set(v___f_5232_, 1, v___f_5196_);
lean_closure_set(v___f_5232_, 2, v___y_5197_);
lean_closure_set(v___f_5232_, 3, v___x_5231_);
lean_closure_set(v___f_5232_, 4, v___f_5198_);
v___x_5233_ = lean_box(v___y_5225_);
lean_inc_ref(v_toSend_5192_);
v___f_5234_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__7___boxed), 7, 5);
lean_closure_set(v___f_5234_, 0, v___f_5228_);
lean_closure_set(v___f_5234_, 1, v___y_5197_);
lean_closure_set(v___f_5234_, 2, v_toSend_5192_);
lean_closure_set(v___f_5234_, 3, v___x_5233_);
lean_closure_set(v___f_5234_, 4, v___f_5232_);
v___x_5235_ = lean_box(v___y_5225_);
v___f_5236_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__8___boxed), 6, 4);
lean_closure_set(v___f_5236_, 0, v_toSend_5192_);
lean_closure_set(v___f_5236_, 1, v_val_5229_);
lean_closure_set(v___f_5236_, 2, v___x_5235_);
lean_closure_set(v___f_5236_, 3, v___f_5234_);
v___x_5237_ = lean_box(0);
if (v_isShared_5223_ == 0)
{
lean_ctor_set(v___x_5222_, 1, v___x_5237_);
v___x_5239_ = v___x_5222_;
goto v_reusejp_5238_;
}
else
{
lean_object* v_reuseFailAlloc_5244_; 
v_reuseFailAlloc_5244_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_5244_, 0, v_pendingProducer_5213_);
lean_ctor_set(v_reuseFailAlloc_5244_, 1, v___x_5237_);
lean_ctor_set(v_reuseFailAlloc_5244_, 2, v_interestWaiter_5215_);
lean_ctor_set(v_reuseFailAlloc_5244_, 3, v_closedWaiter_5216_);
lean_ctor_set(v_reuseFailAlloc_5244_, 4, v_ended_5217_);
lean_ctor_set(v_reuseFailAlloc_5244_, 5, v_knownSize_5218_);
lean_ctor_set(v_reuseFailAlloc_5244_, 6, v_pendingIncomplete_5219_);
lean_ctor_set_uint8(v_reuseFailAlloc_5244_, sizeof(void*)*7, v_closeAfterProducer_5220_);
v___x_5239_ = v_reuseFailAlloc_5244_;
goto v_reusejp_5238_;
}
v_reusejp_5238_:
{
lean_object* v___x_5240_; lean_object* v___x_5241_; lean_object* v___x_5242_; lean_object* v___x_5243_; 
v___x_5240_ = lean_unsigned_to_nat(0u);
v___x_5241_ = lean_st_ref_swap(v___y_5197_, v___x_5239_);
lean_dec(v___x_5241_);
v___x_5242_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_5243_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5240_, v___y_5225_, v___x_5242_, v___f_5236_);
return v___x_5243_;
}
}
else
{
lean_object* v___x_5245_; lean_object* v___x_5246_; 
lean_dec_ref(v___f_5228_);
lean_del_object(v___x_5222_);
lean_dec(v_pendingIncomplete_5219_);
lean_dec(v_knownSize_5218_);
lean_dec(v_ended_5217_);
lean_dec(v_closedWaiter_5216_);
lean_dec(v_interestWaiter_5215_);
lean_dec(v_pendingConsumer_5214_);
lean_dec(v_pendingProducer_5213_);
lean_dec_ref(v___f_5198_);
lean_dec_ref(v___f_5196_);
v___x_5245_ = lean_box(0);
v___x_5246_ = l_Std_Http_Body_Stream_offer___lam__4(v_toSend_5192_, v_a_5193_, v_closeAfter_5194_, v___y_5225_, v___f_5195_, v___x_5245_, v___y_5197_);
return v___x_5246_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__9___boxed(lean_object* v_toSend_5261_, lean_object* v_a_5262_, lean_object* v_closeAfter_5263_, lean_object* v___f_5264_, lean_object* v___f_5265_, lean_object* v___y_5266_, lean_object* v___f_5267_, lean_object* v___f_5268_, lean_object* v___f_5269_, lean_object* v_x_5270_, lean_object* v___y_5271_){
_start:
{
uint8_t v_closeAfter_boxed_5272_; lean_object* v_res_5273_; 
v_closeAfter_boxed_5272_ = lean_unbox(v_closeAfter_5263_);
v_res_5273_ = l_Std_Http_Body_Stream_offer___lam__9(v_toSend_5261_, v_a_5262_, v_closeAfter_boxed_5272_, v___f_5264_, v___f_5265_, v___y_5266_, v___f_5267_, v___f_5268_, v___f_5269_, v_x_5270_);
lean_dec(v___y_5266_);
return v_res_5273_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__10(lean_object* v___y_5274_, lean_object* v___f_5275_, lean_object* v_x_5276_){
_start:
{
if (lean_ptr_tag(v_x_5276_) == 0)
{
lean_object* v_a_5278_; lean_object* v___x_5280_; uint8_t v_isShared_5281_; uint8_t v_isSharedCheck_5286_; 
lean_dec_ref(v___f_5275_);
v_a_5278_ = lean_ctor_get(v_x_5276_, 0);
v_isSharedCheck_5286_ = !lean_is_exclusive(v_x_5276_);
if (v_isSharedCheck_5286_ == 0)
{
v___x_5280_ = v_x_5276_;
v_isShared_5281_ = v_isSharedCheck_5286_;
goto v_resetjp_5279_;
}
else
{
lean_inc(v_a_5278_);
lean_dec(v_x_5276_);
v___x_5280_ = lean_box(0);
v_isShared_5281_ = v_isSharedCheck_5286_;
goto v_resetjp_5279_;
}
v_resetjp_5279_:
{
lean_object* v___x_5283_; 
if (v_isShared_5281_ == 0)
{
v___x_5283_ = v___x_5280_;
goto v_reusejp_5282_;
}
else
{
lean_object* v_reuseFailAlloc_5285_; 
v_reuseFailAlloc_5285_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5285_, 0, v_a_5278_);
v___x_5283_ = v_reuseFailAlloc_5285_;
goto v_reusejp_5282_;
}
v_reusejp_5282_:
{
lean_object* v___x_5284_; 
v___x_5284_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5284_, 0, v___x_5283_);
return v___x_5284_;
}
}
}
else
{
lean_object* v___x_5288_; uint8_t v_isShared_5289_; uint8_t v_isSharedCheck_5298_; 
v_isSharedCheck_5298_ = !lean_is_exclusive(v_x_5276_);
if (v_isSharedCheck_5298_ == 0)
{
lean_object* v_unused_5299_; 
v_unused_5299_ = lean_ctor_get(v_x_5276_, 0);
lean_dec(v_unused_5299_);
v___x_5288_ = v_x_5276_;
v_isShared_5289_ = v_isSharedCheck_5298_;
goto v_resetjp_5287_;
}
else
{
lean_dec(v_x_5276_);
v___x_5288_ = lean_box(0);
v_isShared_5289_ = v_isSharedCheck_5298_;
goto v_resetjp_5287_;
}
v_resetjp_5287_:
{
lean_object* v___x_5290_; uint8_t v___x_5291_; lean_object* v___x_5292_; lean_object* v___x_5294_; 
v___x_5290_ = lean_unsigned_to_nat(0u);
v___x_5291_ = 0;
v___x_5292_ = lean_st_ref_get(v___y_5274_);
if (v_isShared_5289_ == 0)
{
lean_ctor_set(v___x_5288_, 0, v___x_5292_);
v___x_5294_ = v___x_5288_;
goto v_reusejp_5293_;
}
else
{
lean_object* v_reuseFailAlloc_5297_; 
v_reuseFailAlloc_5297_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5297_, 0, v___x_5292_);
v___x_5294_ = v_reuseFailAlloc_5297_;
goto v_reusejp_5293_;
}
v_reusejp_5293_:
{
lean_object* v___x_5295_; lean_object* v___x_5296_; 
v___x_5295_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5295_, 0, v___x_5294_);
v___x_5296_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5290_, v___x_5291_, v___x_5295_, v___f_5275_);
return v___x_5296_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__10___boxed(lean_object* v___y_5300_, lean_object* v___f_5301_, lean_object* v_x_5302_, lean_object* v___y_5303_){
_start:
{
lean_object* v_res_5304_; 
v_res_5304_ = l_Std_Http_Body_Stream_offer___lam__10(v___y_5300_, v___f_5301_, v_x_5302_);
lean_dec(v___y_5300_);
return v_res_5304_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__11(lean_object* v___f_5305_, lean_object* v___f_5306_, lean_object* v_toSend_5307_, lean_object* v_a_5308_, uint8_t v_closeAfter_5309_, lean_object* v___f_5310_, lean_object* v___y_5311_){
_start:
{
lean_object* v___f_5313_; lean_object* v___f_5314_; lean_object* v___x_5315_; lean_object* v___f_5316_; lean_object* v___f_5317_; lean_object* v___x_5318_; uint8_t v___x_5319_; lean_object* v___x_5320_; lean_object* v___x_5321_; 
lean_inc_n(v___y_5311_, 4);
lean_inc_ref(v___f_5305_);
v___f_5313_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__2___boxed), 4, 2);
lean_closure_set(v___f_5313_, 0, v___f_5305_);
lean_closure_set(v___f_5313_, 1, v___y_5311_);
lean_inc_ref(v___f_5306_);
v___f_5314_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__2___boxed), 4, 2);
lean_closure_set(v___f_5314_, 0, v___f_5306_);
lean_closure_set(v___f_5314_, 1, v___y_5311_);
v___x_5315_ = lean_box(v_closeAfter_5309_);
v___f_5316_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__9___boxed), 11, 9);
lean_closure_set(v___f_5316_, 0, v_toSend_5307_);
lean_closure_set(v___f_5316_, 1, v_a_5308_);
lean_closure_set(v___f_5316_, 2, v___x_5315_);
lean_closure_set(v___f_5316_, 3, v___f_5310_);
lean_closure_set(v___f_5316_, 4, v___f_5306_);
lean_closure_set(v___f_5316_, 5, v___y_5311_);
lean_closure_set(v___f_5316_, 6, v___f_5314_);
lean_closure_set(v___f_5316_, 7, v___f_5305_);
lean_closure_set(v___f_5316_, 8, v___f_5313_);
v___f_5317_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__10___boxed), 4, 2);
lean_closure_set(v___f_5317_, 0, v___y_5311_);
lean_closure_set(v___f_5317_, 1, v___f_5316_);
v___x_5318_ = lean_unsigned_to_nat(0u);
v___x_5319_ = 0;
v___x_5320_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_5311_);
v___x_5321_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5318_, v___x_5319_, v___x_5320_, v___f_5317_);
return v___x_5321_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__11___boxed(lean_object* v___f_5322_, lean_object* v___f_5323_, lean_object* v_toSend_5324_, lean_object* v_a_5325_, lean_object* v_closeAfter_5326_, lean_object* v___f_5327_, lean_object* v___y_5328_, lean_object* v___y_5329_){
_start:
{
uint8_t v_closeAfter_boxed_5330_; lean_object* v_res_5331_; 
v_closeAfter_boxed_5330_ = lean_unbox(v_closeAfter_5326_);
v_res_5331_ = l_Std_Http_Body_Stream_offer___lam__11(v___f_5322_, v___f_5323_, v_toSend_5324_, v_a_5325_, v_closeAfter_boxed_5330_, v___f_5327_, v___y_5328_);
lean_dec(v___y_5328_);
return v_res_5331_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__12(lean_object* v___f_5332_, lean_object* v___f_5333_, lean_object* v_toSend_5334_, uint8_t v_closeAfter_5335_, lean_object* v___f_5336_, lean_object* v_stream_5337_, lean_object* v___f_5338_, lean_object* v_x_5339_){
_start:
{
if (lean_ptr_tag(v_x_5339_) == 0)
{
lean_object* v_a_5341_; lean_object* v___x_5343_; uint8_t v_isShared_5344_; uint8_t v_isSharedCheck_5349_; 
lean_dec_ref(v___f_5338_);
lean_dec_ref(v_stream_5337_);
lean_dec_ref(v___f_5336_);
lean_dec_ref(v_toSend_5334_);
lean_dec_ref(v___f_5333_);
lean_dec_ref(v___f_5332_);
v_a_5341_ = lean_ctor_get(v_x_5339_, 0);
v_isSharedCheck_5349_ = !lean_is_exclusive(v_x_5339_);
if (v_isSharedCheck_5349_ == 0)
{
v___x_5343_ = v_x_5339_;
v_isShared_5344_ = v_isSharedCheck_5349_;
goto v_resetjp_5342_;
}
else
{
lean_inc(v_a_5341_);
lean_dec(v_x_5339_);
v___x_5343_ = lean_box(0);
v_isShared_5344_ = v_isSharedCheck_5349_;
goto v_resetjp_5342_;
}
v_resetjp_5342_:
{
lean_object* v___x_5346_; 
if (v_isShared_5344_ == 0)
{
v___x_5346_ = v___x_5343_;
goto v_reusejp_5345_;
}
else
{
lean_object* v_reuseFailAlloc_5348_; 
v_reuseFailAlloc_5348_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5348_, 0, v_a_5341_);
v___x_5346_ = v_reuseFailAlloc_5348_;
goto v_reusejp_5345_;
}
v_reusejp_5345_:
{
lean_object* v___x_5347_; 
v___x_5347_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5347_, 0, v___x_5346_);
return v___x_5347_;
}
}
}
else
{
lean_object* v_a_5350_; lean_object* v___x_5351_; lean_object* v___f_5352_; lean_object* v___x_5353_; uint8_t v___x_5354_; lean_object* v___x_5355_; lean_object* v___x_5356_; 
v_a_5350_ = lean_ctor_get(v_x_5339_, 0);
lean_inc(v_a_5350_);
lean_dec_ref_known(v_x_5339_, 1);
v___x_5351_ = lean_box(v_closeAfter_5335_);
v___f_5352_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__11___boxed), 8, 6);
lean_closure_set(v___f_5352_, 0, v___f_5332_);
lean_closure_set(v___f_5352_, 1, v___f_5333_);
lean_closure_set(v___f_5352_, 2, v_toSend_5334_);
lean_closure_set(v___f_5352_, 3, v_a_5350_);
lean_closure_set(v___f_5352_, 4, v___x_5351_);
lean_closure_set(v___f_5352_, 5, v___f_5336_);
v___x_5353_ = lean_unsigned_to_nat(0u);
v___x_5354_ = 0;
v___x_5355_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_5337_, v___f_5352_);
v___x_5356_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5353_, v___x_5354_, v___x_5355_, v___f_5338_);
return v___x_5356_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__12___boxed(lean_object* v___f_5357_, lean_object* v___f_5358_, lean_object* v_toSend_5359_, lean_object* v_closeAfter_5360_, lean_object* v___f_5361_, lean_object* v_stream_5362_, lean_object* v___f_5363_, lean_object* v_x_5364_, lean_object* v___y_5365_){
_start:
{
uint8_t v_closeAfter_boxed_5366_; lean_object* v_res_5367_; 
v_closeAfter_boxed_5366_ = lean_unbox(v_closeAfter_5360_);
v_res_5367_ = l_Std_Http_Body_Stream_offer___lam__12(v___f_5357_, v___f_5358_, v_toSend_5359_, v_closeAfter_boxed_5366_, v___f_5361_, v_stream_5362_, v___f_5363_, v_x_5364_);
return v_res_5367_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__13(lean_object* v___f_5368_, lean_object* v___f_5369_, uint8_t v_closeAfter_5370_, lean_object* v___f_5371_, lean_object* v_stream_5372_, lean_object* v___f_5373_, lean_object* v_toSend_5374_){
_start:
{
lean_object* v___x_5376_; lean_object* v___f_5377_; lean_object* v___x_5378_; uint8_t v___x_5379_; lean_object* v___x_5380_; lean_object* v___x_5381_; lean_object* v___x_5382_; lean_object* v___x_5383_; 
v___x_5376_ = lean_box(v_closeAfter_5370_);
v___f_5377_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__12___boxed), 9, 7);
lean_closure_set(v___f_5377_, 0, v___f_5368_);
lean_closure_set(v___f_5377_, 1, v___f_5369_);
lean_closure_set(v___f_5377_, 2, v_toSend_5374_);
lean_closure_set(v___f_5377_, 3, v___x_5376_);
lean_closure_set(v___f_5377_, 4, v___f_5371_);
lean_closure_set(v___f_5377_, 5, v_stream_5372_);
lean_closure_set(v___f_5377_, 6, v___f_5373_);
v___x_5378_ = lean_unsigned_to_nat(0u);
v___x_5379_ = 0;
v___x_5380_ = lean_io_promise_new();
v___x_5381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5381_, 0, v___x_5380_);
v___x_5382_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5382_, 0, v___x_5381_);
v___x_5383_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5378_, v___x_5379_, v___x_5382_, v___f_5377_);
return v___x_5383_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__13___boxed(lean_object* v___f_5384_, lean_object* v___f_5385_, lean_object* v_closeAfter_5386_, lean_object* v___f_5387_, lean_object* v_stream_5388_, lean_object* v___f_5389_, lean_object* v_toSend_5390_, lean_object* v___y_5391_){
_start:
{
uint8_t v_closeAfter_boxed_5392_; lean_object* v_res_5393_; 
v_closeAfter_boxed_5392_ = lean_unbox(v_closeAfter_5386_);
v_res_5393_ = l_Std_Http_Body_Stream_offer___lam__13(v___f_5384_, v___f_5385_, v_closeAfter_boxed_5392_, v___f_5387_, v_stream_5388_, v___f_5389_, v_toSend_5390_);
return v_res_5393_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__14(lean_object* v___f_5394_, lean_object* v_x_5395_){
_start:
{
if (lean_ptr_tag(v_x_5395_) == 0)
{
lean_object* v_a_5397_; lean_object* v___x_5399_; uint8_t v_isShared_5400_; uint8_t v_isSharedCheck_5405_; 
lean_dec_ref(v___f_5394_);
v_a_5397_ = lean_ctor_get(v_x_5395_, 0);
v_isSharedCheck_5405_ = !lean_is_exclusive(v_x_5395_);
if (v_isSharedCheck_5405_ == 0)
{
v___x_5399_ = v_x_5395_;
v_isShared_5400_ = v_isSharedCheck_5405_;
goto v_resetjp_5398_;
}
else
{
lean_inc(v_a_5397_);
lean_dec(v_x_5395_);
v___x_5399_ = lean_box(0);
v_isShared_5400_ = v_isSharedCheck_5405_;
goto v_resetjp_5398_;
}
v_resetjp_5398_:
{
lean_object* v___x_5402_; 
if (v_isShared_5400_ == 0)
{
v___x_5402_ = v___x_5399_;
goto v_reusejp_5401_;
}
else
{
lean_object* v_reuseFailAlloc_5404_; 
v_reuseFailAlloc_5404_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5404_, 0, v_a_5397_);
v___x_5402_ = v_reuseFailAlloc_5404_;
goto v_reusejp_5401_;
}
v_reusejp_5401_:
{
lean_object* v___x_5403_; 
v___x_5403_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5403_, 0, v___x_5402_);
return v___x_5403_;
}
}
}
else
{
lean_object* v_a_5406_; lean_object* v___x_5407_; 
v_a_5406_ = lean_ctor_get(v_x_5395_, 0);
lean_inc(v_a_5406_);
lean_dec_ref_known(v_x_5395_, 1);
v___x_5407_ = lean_apply_2(v___f_5394_, v_a_5406_, lean_box(0));
return v___x_5407_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__14___boxed(lean_object* v___f_5408_, lean_object* v_x_5409_, lean_object* v___y_5410_){
_start:
{
lean_object* v_res_5411_; 
v_res_5411_ = l_Std_Http_Body_Stream_offer___lam__14(v___f_5408_, v_x_5409_);
return v_res_5411_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__16(lean_object* v___f_5412_, lean_object* v___f_5413_, lean_object* v_x_5414_){
_start:
{
if (lean_ptr_tag(v_x_5414_) == 0)
{
lean_object* v_a_5416_; lean_object* v___x_5418_; uint8_t v_isShared_5419_; uint8_t v_isSharedCheck_5424_; 
lean_dec_ref(v___f_5413_);
lean_dec_ref(v___f_5412_);
v_a_5416_ = lean_ctor_get(v_x_5414_, 0);
v_isSharedCheck_5424_ = !lean_is_exclusive(v_x_5414_);
if (v_isSharedCheck_5424_ == 0)
{
v___x_5418_ = v_x_5414_;
v_isShared_5419_ = v_isSharedCheck_5424_;
goto v_resetjp_5417_;
}
else
{
lean_inc(v_a_5416_);
lean_dec(v_x_5414_);
v___x_5418_ = lean_box(0);
v_isShared_5419_ = v_isSharedCheck_5424_;
goto v_resetjp_5417_;
}
v_resetjp_5417_:
{
lean_object* v___x_5421_; 
if (v_isShared_5419_ == 0)
{
v___x_5421_ = v___x_5418_;
goto v_reusejp_5420_;
}
else
{
lean_object* v_reuseFailAlloc_5423_; 
v_reuseFailAlloc_5423_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5423_, 0, v_a_5416_);
v___x_5421_ = v_reuseFailAlloc_5423_;
goto v_reusejp_5420_;
}
v_reusejp_5420_:
{
lean_object* v___x_5422_; 
v___x_5422_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5422_, 0, v___x_5421_);
return v___x_5422_;
}
}
}
else
{
lean_object* v_a_5425_; 
v_a_5425_ = lean_ctor_get(v_x_5414_, 0);
lean_inc(v_a_5425_);
lean_dec_ref_known(v_x_5414_, 1);
if (lean_obj_tag(v_a_5425_) == 0)
{
lean_object* v_a_5426_; lean_object* v___x_5428_; uint8_t v_isShared_5429_; uint8_t v_isSharedCheck_5437_; 
lean_dec_ref(v___f_5413_);
v_a_5426_ = lean_ctor_get(v_a_5425_, 0);
v_isSharedCheck_5437_ = !lean_is_exclusive(v_a_5425_);
if (v_isSharedCheck_5437_ == 0)
{
v___x_5428_ = v_a_5425_;
v_isShared_5429_ = v_isSharedCheck_5437_;
goto v_resetjp_5427_;
}
else
{
lean_inc(v_a_5426_);
lean_dec(v_a_5425_);
v___x_5428_ = lean_box(0);
v_isShared_5429_ = v_isSharedCheck_5437_;
goto v_resetjp_5427_;
}
v_resetjp_5427_:
{
lean_object* v___x_5430_; uint8_t v___x_5431_; lean_object* v___x_5433_; 
v___x_5430_ = lean_unsigned_to_nat(0u);
v___x_5431_ = 0;
if (v_isShared_5429_ == 0)
{
v___x_5433_ = v___x_5428_;
goto v_reusejp_5432_;
}
else
{
lean_object* v_reuseFailAlloc_5436_; 
v_reuseFailAlloc_5436_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5436_, 0, v_a_5426_);
v___x_5433_ = v_reuseFailAlloc_5436_;
goto v_reusejp_5432_;
}
v_reusejp_5432_:
{
lean_object* v___x_5434_; lean_object* v___x_5435_; 
v___x_5434_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5434_, 0, v___x_5433_);
v___x_5435_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5430_, v___x_5431_, v___x_5434_, v___f_5412_);
return v___x_5435_;
}
}
}
else
{
lean_object* v_a_5438_; lean_object* v___x_5440_; uint8_t v_isShared_5441_; uint8_t v_isSharedCheck_5457_; 
lean_dec_ref(v___f_5412_);
v_a_5438_ = lean_ctor_get(v_a_5425_, 0);
v_isSharedCheck_5457_ = !lean_is_exclusive(v_a_5425_);
if (v_isSharedCheck_5457_ == 0)
{
v___x_5440_ = v_a_5425_;
v_isShared_5441_ = v_isSharedCheck_5457_;
goto v_resetjp_5439_;
}
else
{
lean_inc(v_a_5438_);
lean_dec(v_a_5425_);
v___x_5440_ = lean_box(0);
v_isShared_5441_ = v_isSharedCheck_5457_;
goto v_resetjp_5439_;
}
v_resetjp_5439_:
{
if (!lean_is_scalar(v_a_5438_))
{
lean_object* v_val_5443_; lean_object* v___x_5445_; uint8_t v_isShared_5446_; uint8_t v_isSharedCheck_5456_; 
v_val_5443_ = lean_ctor_get(v_a_5438_, 0);
v_isSharedCheck_5456_ = !lean_is_exclusive(v_a_5438_);
if (v_isSharedCheck_5456_ == 0)
{
v___x_5445_ = v_a_5438_;
v_isShared_5446_ = v_isSharedCheck_5456_;
goto v_resetjp_5444_;
}
else
{
lean_inc(v_val_5443_);
lean_dec(v_a_5438_);
v___x_5445_ = lean_box(0);
v_isShared_5446_ = v_isSharedCheck_5456_;
goto v_resetjp_5444_;
}
v_resetjp_5444_:
{
lean_object* v___x_5447_; uint8_t v___x_5448_; lean_object* v___x_5450_; 
v___x_5447_ = lean_unsigned_to_nat(0u);
v___x_5448_ = 0;
if (v_isShared_5441_ == 0)
{
lean_ctor_set(v___x_5440_, 0, v_val_5443_);
v___x_5450_ = v___x_5440_;
goto v_reusejp_5449_;
}
else
{
lean_object* v_reuseFailAlloc_5455_; 
v_reuseFailAlloc_5455_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5455_, 0, v_val_5443_);
v___x_5450_ = v_reuseFailAlloc_5455_;
goto v_reusejp_5449_;
}
v_reusejp_5449_:
{
lean_object* v___x_5452_; 
if (v_isShared_5446_ == 0)
{
lean_ctor_set_tag(v___x_5445_, 0);
lean_ctor_set(v___x_5445_, 0, v___x_5450_);
v___x_5452_ = v___x_5445_;
goto v_reusejp_5451_;
}
else
{
lean_object* v_reuseFailAlloc_5454_; 
v_reuseFailAlloc_5454_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5454_, 0, v___x_5450_);
v___x_5452_ = v_reuseFailAlloc_5454_;
goto v_reusejp_5451_;
}
v_reusejp_5451_:
{
lean_object* v___x_5453_; 
v___x_5453_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5447_, v___x_5448_, v___x_5452_, v___f_5413_);
return v___x_5453_;
}
}
}
}
else
{
lean_object* v___x_5442_; 
lean_del_object(v___x_5440_);
lean_dec_ref(v___f_5413_);
v___x_5442_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_5442_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__16___boxed(lean_object* v___f_5458_, lean_object* v___f_5459_, lean_object* v_x_5460_, lean_object* v___y_5461_){
_start:
{
lean_object* v_res_5462_; 
v_res_5462_ = l_Std_Http_Body_Stream_offer___lam__16(v___f_5458_, v___f_5459_, v_x_5460_);
return v_res_5462_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer(lean_object* v_stream_5466_, lean_object* v_chunk_5467_, uint8_t v_incomplete_5468_, uint8_t v_closeAfter_5469_){
_start:
{
lean_object* v___f_5471_; lean_object* v___f_5472_; lean_object* v___f_5473_; lean_object* v___x_5474_; lean_object* v___f_5475_; lean_object* v___f_5476_; lean_object* v___f_5477_; uint8_t v___y_5479_; 
v___f_5471_ = ((lean_object*)(l_Std_Http_Body_Stream_offer___closed__0));
v___f_5472_ = ((lean_object*)(l_Std_Http_Body_Stream_offer___closed__1));
v___f_5473_ = ((lean_object*)(l_Std_Http_Body_Stream_offer___closed__2));
v___x_5474_ = lean_box(v_closeAfter_5469_);
lean_inc_ref(v_stream_5466_);
v___f_5475_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__13___boxed), 8, 6);
lean_closure_set(v___f_5475_, 0, v___f_5472_);
lean_closure_set(v___f_5475_, 1, v___f_5472_);
lean_closure_set(v___f_5475_, 2, v___x_5474_);
lean_closure_set(v___f_5475_, 3, v___f_5471_);
lean_closure_set(v___f_5475_, 4, v_stream_5466_);
lean_closure_set(v___f_5475_, 5, v___f_5473_);
v___f_5476_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__14___boxed), 3, 1);
lean_closure_set(v___f_5476_, 0, v___f_5475_);
lean_inc_ref(v___f_5476_);
v___f_5477_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__16___boxed), 4, 2);
lean_closure_set(v___f_5477_, 0, v___f_5476_);
lean_closure_set(v___f_5477_, 1, v___f_5476_);
if (v_incomplete_5468_ == 0)
{
v___y_5479_ = v_incomplete_5468_;
goto v___jp_5478_;
}
else
{
if (v_closeAfter_5469_ == 0)
{
v___y_5479_ = v_incomplete_5468_;
goto v___jp_5478_;
}
else
{
uint8_t v___x_5486_; 
v___x_5486_ = 0;
v___y_5479_ = v___x_5486_;
goto v___jp_5478_;
}
}
v___jp_5478_:
{
lean_object* v___x_5480_; uint8_t v___x_5481_; lean_object* v___x_5482_; lean_object* v___x_5483_; lean_object* v___x_5484_; lean_object* v___x_5485_; 
v___x_5480_ = lean_unsigned_to_nat(0u);
v___x_5481_ = 0;
v___x_5482_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend(v_stream_5466_, v_chunk_5467_, v___y_5479_);
v___x_5483_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5483_, 0, v___x_5482_);
v___x_5484_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5484_, 0, v___x_5483_);
v___x_5485_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5480_, v___x_5481_, v___x_5484_, v___f_5477_);
return v___x_5485_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___boxed(lean_object* v_stream_5487_, lean_object* v_chunk_5488_, lean_object* v_incomplete_5489_, lean_object* v_closeAfter_5490_, lean_object* v_a_5491_){
_start:
{
uint8_t v_incomplete_boxed_5492_; uint8_t v_closeAfter_boxed_5493_; lean_object* v_res_5494_; 
v_incomplete_boxed_5492_ = lean_unbox(v_incomplete_5489_);
v_closeAfter_boxed_5493_ = lean_unbox(v_closeAfter_5490_);
v_res_5494_ = l_Std_Http_Body_Stream_offer(v_stream_5487_, v_chunk_5488_, v_incomplete_boxed_5492_, v_closeAfter_boxed_5493_);
return v_res_5494_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__0(lean_object* v_x_5495_){
_start:
{
if (lean_ptr_tag(v_x_5495_) == 0)
{
lean_object* v_a_5497_; lean_object* v___x_5499_; uint8_t v_isShared_5500_; uint8_t v_isSharedCheck_5505_; 
v_a_5497_ = lean_ctor_get(v_x_5495_, 0);
v_isSharedCheck_5505_ = !lean_is_exclusive(v_x_5495_);
if (v_isSharedCheck_5505_ == 0)
{
v___x_5499_ = v_x_5495_;
v_isShared_5500_ = v_isSharedCheck_5505_;
goto v_resetjp_5498_;
}
else
{
lean_inc(v_a_5497_);
lean_dec(v_x_5495_);
v___x_5499_ = lean_box(0);
v_isShared_5500_ = v_isSharedCheck_5505_;
goto v_resetjp_5498_;
}
v_resetjp_5498_:
{
lean_object* v___x_5502_; 
if (v_isShared_5500_ == 0)
{
v___x_5502_ = v___x_5499_;
goto v_reusejp_5501_;
}
else
{
lean_object* v_reuseFailAlloc_5504_; 
v_reuseFailAlloc_5504_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5504_, 0, v_a_5497_);
v___x_5502_ = v_reuseFailAlloc_5504_;
goto v_reusejp_5501_;
}
v_reusejp_5501_:
{
lean_object* v___x_5503_; 
v___x_5503_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5503_, 0, v___x_5502_);
return v___x_5503_;
}
}
}
else
{
lean_object* v_a_5506_; lean_object* v___x_5507_; 
v_a_5506_ = lean_ctor_get(v_x_5495_, 0);
lean_inc(v_a_5506_);
lean_dec_ref_known(v_x_5495_, 1);
v___x_5507_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5507_, 0, v_a_5506_);
return v___x_5507_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__0___boxed(lean_object* v_x_5508_, lean_object* v___y_5509_){
_start:
{
lean_object* v_res_5510_; 
v_res_5510_ = l_Std_Http_Body_Stream_trySend___lam__0(v_x_5508_);
return v_res_5510_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__1(uint8_t v___x_5511_, lean_object* v_x_5512_){
_start:
{
if (lean_ptr_tag(v_x_5512_) == 0)
{
lean_object* v_a_5514_; lean_object* v___x_5516_; uint8_t v_isShared_5517_; uint8_t v_isSharedCheck_5522_; 
v_a_5514_ = lean_ctor_get(v_x_5512_, 0);
v_isSharedCheck_5522_ = !lean_is_exclusive(v_x_5512_);
if (v_isSharedCheck_5522_ == 0)
{
v___x_5516_ = v_x_5512_;
v_isShared_5517_ = v_isSharedCheck_5522_;
goto v_resetjp_5515_;
}
else
{
lean_inc(v_a_5514_);
lean_dec(v_x_5512_);
v___x_5516_ = lean_box(0);
v_isShared_5517_ = v_isSharedCheck_5522_;
goto v_resetjp_5515_;
}
v_resetjp_5515_:
{
lean_object* v___x_5519_; 
if (v_isShared_5517_ == 0)
{
v___x_5519_ = v___x_5516_;
goto v_reusejp_5518_;
}
else
{
lean_object* v_reuseFailAlloc_5521_; 
v_reuseFailAlloc_5521_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5521_, 0, v_a_5514_);
v___x_5519_ = v_reuseFailAlloc_5521_;
goto v_reusejp_5518_;
}
v_reusejp_5518_:
{
lean_object* v___x_5520_; 
v___x_5520_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5520_, 0, v___x_5519_);
return v___x_5520_;
}
}
}
else
{
lean_object* v___x_5524_; uint8_t v_isShared_5525_; uint8_t v_isSharedCheck_5532_; 
v_isSharedCheck_5532_ = !lean_is_exclusive(v_x_5512_);
if (v_isSharedCheck_5532_ == 0)
{
lean_object* v_unused_5533_; 
v_unused_5533_ = lean_ctor_get(v_x_5512_, 0);
lean_dec(v_unused_5533_);
v___x_5524_ = v_x_5512_;
v_isShared_5525_ = v_isSharedCheck_5532_;
goto v_resetjp_5523_;
}
else
{
lean_dec(v_x_5512_);
v___x_5524_ = lean_box(0);
v_isShared_5525_ = v_isSharedCheck_5532_;
goto v_resetjp_5523_;
}
v_resetjp_5523_:
{
lean_object* v___x_5526_; lean_object* v___x_5528_; 
v___x_5526_ = lean_box(v___x_5511_);
if (v_isShared_5525_ == 0)
{
lean_ctor_set(v___x_5524_, 0, v___x_5526_);
v___x_5528_ = v___x_5524_;
goto v_reusejp_5527_;
}
else
{
lean_object* v_reuseFailAlloc_5531_; 
v_reuseFailAlloc_5531_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5531_, 0, v___x_5526_);
v___x_5528_ = v_reuseFailAlloc_5531_;
goto v_reusejp_5527_;
}
v_reusejp_5527_:
{
lean_object* v___x_5529_; lean_object* v___x_5530_; 
v___x_5529_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5529_, 0, v___x_5528_);
v___x_5530_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5530_, 0, v___x_5529_);
return v___x_5530_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__1___boxed(lean_object* v___x_5534_, lean_object* v_x_5535_, lean_object* v___y_5536_){
_start:
{
uint8_t v___x_3670__boxed_5537_; lean_object* v_res_5538_; 
v___x_3670__boxed_5537_ = lean_unbox(v___x_5534_);
v_res_5538_ = l_Std_Http_Body_Stream_trySend___lam__1(v___x_3670__boxed_5537_, v_x_5535_);
return v_res_5538_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__2(lean_object* v___y_5539_, lean_object* v_toSend_5540_, uint8_t v___y_5541_, lean_object* v___f_5542_, lean_object* v_x_5543_){
_start:
{
if (lean_ptr_tag(v_x_5543_) == 0)
{
lean_object* v_a_5545_; lean_object* v___x_5547_; uint8_t v_isShared_5548_; uint8_t v_isSharedCheck_5553_; 
lean_dec_ref(v___f_5542_);
v_a_5545_ = lean_ctor_get(v_x_5543_, 0);
v_isSharedCheck_5553_ = !lean_is_exclusive(v_x_5543_);
if (v_isSharedCheck_5553_ == 0)
{
v___x_5547_ = v_x_5543_;
v_isShared_5548_ = v_isSharedCheck_5553_;
goto v_resetjp_5546_;
}
else
{
lean_inc(v_a_5545_);
lean_dec(v_x_5543_);
v___x_5547_ = lean_box(0);
v_isShared_5548_ = v_isSharedCheck_5553_;
goto v_resetjp_5546_;
}
v_resetjp_5546_:
{
lean_object* v___x_5550_; 
if (v_isShared_5548_ == 0)
{
v___x_5550_ = v___x_5547_;
goto v_reusejp_5549_;
}
else
{
lean_object* v_reuseFailAlloc_5552_; 
v_reuseFailAlloc_5552_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5552_, 0, v_a_5545_);
v___x_5550_ = v_reuseFailAlloc_5552_;
goto v_reusejp_5549_;
}
v_reusejp_5549_:
{
lean_object* v___x_5551_; 
v___x_5551_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5551_, 0, v___x_5550_);
return v___x_5551_;
}
}
}
else
{
lean_object* v_a_5554_; uint8_t v___x_5555_; 
v_a_5554_ = lean_ctor_get(v_x_5543_, 0);
v___x_5555_ = lean_unbox(v_a_5554_);
if (v___x_5555_ == 0)
{
lean_object* v___x_5556_; lean_object* v___x_5557_; 
lean_dec_ref(v___f_5542_);
v___x_5556_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5556_, 0, v_x_5543_);
v___x_5557_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5557_, 0, v___x_5556_);
return v___x_5557_;
}
else
{
lean_object* v___x_5558_; lean_object* v___x_5559_; lean_object* v_pendingProducer_5560_; lean_object* v_pendingConsumer_5561_; lean_object* v_interestWaiter_5562_; lean_object* v_closedWaiter_5563_; lean_object* v_ended_5564_; lean_object* v_knownSize_5565_; lean_object* v_pendingIncomplete_5566_; uint8_t v_closeAfterProducer_5567_; lean_object* v___x_5569_; uint8_t v_isShared_5570_; uint8_t v_isSharedCheck_5578_; 
lean_dec_ref_known(v_x_5543_, 1);
v___x_5558_ = lean_unsigned_to_nat(0u);
v___x_5559_ = lean_st_ref_take(v___y_5539_);
v_pendingProducer_5560_ = lean_ctor_get(v___x_5559_, 0);
v_pendingConsumer_5561_ = lean_ctor_get(v___x_5559_, 1);
v_interestWaiter_5562_ = lean_ctor_get(v___x_5559_, 2);
v_closedWaiter_5563_ = lean_ctor_get(v___x_5559_, 3);
v_ended_5564_ = lean_ctor_get(v___x_5559_, 4);
v_knownSize_5565_ = lean_ctor_get(v___x_5559_, 5);
v_pendingIncomplete_5566_ = lean_ctor_get(v___x_5559_, 6);
v_closeAfterProducer_5567_ = lean_ctor_get_uint8(v___x_5559_, sizeof(void*)*7);
v_isSharedCheck_5578_ = !lean_is_exclusive(v___x_5559_);
if (v_isSharedCheck_5578_ == 0)
{
v___x_5569_ = v___x_5559_;
v_isShared_5570_ = v_isSharedCheck_5578_;
goto v_resetjp_5568_;
}
else
{
lean_inc(v_pendingIncomplete_5566_);
lean_inc(v_knownSize_5565_);
lean_inc(v_ended_5564_);
lean_inc(v_closedWaiter_5563_);
lean_inc(v_interestWaiter_5562_);
lean_inc(v_pendingConsumer_5561_);
lean_inc(v_pendingProducer_5560_);
lean_dec(v___x_5559_);
v___x_5569_ = lean_box(0);
v_isShared_5570_ = v_isSharedCheck_5578_;
goto v_resetjp_5568_;
}
v_resetjp_5568_:
{
lean_object* v___x_5571_; lean_object* v___x_5573_; 
v___x_5571_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize(v_knownSize_5565_, v_toSend_5540_);
if (v_isShared_5570_ == 0)
{
lean_ctor_set(v___x_5569_, 5, v___x_5571_);
v___x_5573_ = v___x_5569_;
goto v_reusejp_5572_;
}
else
{
lean_object* v_reuseFailAlloc_5577_; 
v_reuseFailAlloc_5577_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_5577_, 0, v_pendingProducer_5560_);
lean_ctor_set(v_reuseFailAlloc_5577_, 1, v_pendingConsumer_5561_);
lean_ctor_set(v_reuseFailAlloc_5577_, 2, v_interestWaiter_5562_);
lean_ctor_set(v_reuseFailAlloc_5577_, 3, v_closedWaiter_5563_);
lean_ctor_set(v_reuseFailAlloc_5577_, 4, v_ended_5564_);
lean_ctor_set(v_reuseFailAlloc_5577_, 5, v___x_5571_);
lean_ctor_set(v_reuseFailAlloc_5577_, 6, v_pendingIncomplete_5566_);
lean_ctor_set_uint8(v_reuseFailAlloc_5577_, sizeof(void*)*7, v_closeAfterProducer_5567_);
v___x_5573_ = v_reuseFailAlloc_5577_;
goto v_reusejp_5572_;
}
v_reusejp_5572_:
{
lean_object* v___x_5574_; lean_object* v___x_5575_; lean_object* v___x_5576_; 
v___x_5574_ = lean_st_ref_put(v___y_5539_, v___x_5573_);
v___x_5575_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_5576_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5558_, v___y_5541_, v___x_5575_, v___f_5542_);
return v___x_5576_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__2___boxed(lean_object* v___y_5579_, lean_object* v_toSend_5580_, lean_object* v___y_5581_, lean_object* v___f_5582_, lean_object* v_x_5583_, lean_object* v___y_5584_){
_start:
{
uint8_t v___y_3725__boxed_5585_; lean_object* v_res_5586_; 
v___y_3725__boxed_5585_ = lean_unbox(v___y_5581_);
v_res_5586_ = l_Std_Http_Body_Stream_trySend___lam__2(v___y_5579_, v_toSend_5580_, v___y_3725__boxed_5585_, v___f_5582_, v_x_5583_);
lean_dec_ref(v_toSend_5580_);
lean_dec(v___y_5579_);
return v_res_5586_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__3(lean_object* v_toSend_5587_, lean_object* v_val_5588_, uint8_t v___y_5589_, lean_object* v___f_5590_, lean_object* v_x_5591_){
_start:
{
if (lean_ptr_tag(v_x_5591_) == 0)
{
lean_object* v_a_5593_; lean_object* v___x_5595_; uint8_t v_isShared_5596_; uint8_t v_isSharedCheck_5601_; 
lean_dec_ref(v___f_5590_);
lean_dec_ref(v_toSend_5587_);
v_a_5593_ = lean_ctor_get(v_x_5591_, 0);
v_isSharedCheck_5601_ = !lean_is_exclusive(v_x_5591_);
if (v_isSharedCheck_5601_ == 0)
{
v___x_5595_ = v_x_5591_;
v_isShared_5596_ = v_isSharedCheck_5601_;
goto v_resetjp_5594_;
}
else
{
lean_inc(v_a_5593_);
lean_dec(v_x_5591_);
v___x_5595_ = lean_box(0);
v_isShared_5596_ = v_isSharedCheck_5601_;
goto v_resetjp_5594_;
}
v_resetjp_5594_:
{
lean_object* v___x_5598_; 
if (v_isShared_5596_ == 0)
{
v___x_5598_ = v___x_5595_;
goto v_reusejp_5597_;
}
else
{
lean_object* v_reuseFailAlloc_5600_; 
v_reuseFailAlloc_5600_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5600_, 0, v_a_5593_);
v___x_5598_ = v_reuseFailAlloc_5600_;
goto v_reusejp_5597_;
}
v_reusejp_5597_:
{
lean_object* v___x_5599_; 
v___x_5599_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5599_, 0, v___x_5598_);
return v___x_5599_;
}
}
}
else
{
lean_object* v___x_5603_; uint8_t v_isShared_5604_; uint8_t v_isSharedCheck_5615_; 
v_isSharedCheck_5615_ = !lean_is_exclusive(v_x_5591_);
if (v_isSharedCheck_5615_ == 0)
{
lean_object* v_unused_5616_; 
v_unused_5616_ = lean_ctor_get(v_x_5591_, 0);
lean_dec(v_unused_5616_);
v___x_5603_ = v_x_5591_;
v_isShared_5604_ = v_isSharedCheck_5615_;
goto v_resetjp_5602_;
}
else
{
lean_dec(v_x_5591_);
v___x_5603_ = lean_box(0);
v_isShared_5604_ = v_isSharedCheck_5615_;
goto v_resetjp_5602_;
}
v_resetjp_5602_:
{
lean_object* v___x_5605_; lean_object* v___x_5607_; 
v___x_5605_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5605_, 0, v_toSend_5587_);
if (v_isShared_5604_ == 0)
{
lean_ctor_set(v___x_5603_, 0, v___x_5605_);
v___x_5607_ = v___x_5603_;
goto v_reusejp_5606_;
}
else
{
lean_object* v_reuseFailAlloc_5614_; 
v_reuseFailAlloc_5614_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5614_, 0, v___x_5605_);
v___x_5607_ = v_reuseFailAlloc_5614_;
goto v_reusejp_5606_;
}
v_reusejp_5606_:
{
lean_object* v___x_5608_; uint8_t v___x_5609_; lean_object* v___x_5610_; lean_object* v___x_5611_; lean_object* v___x_5612_; lean_object* v___x_5613_; 
v___x_5608_ = lean_unsigned_to_nat(0u);
v___x_5609_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve(v_val_5588_, v___x_5607_);
v___x_5610_ = lean_box(v___x_5609_);
v___x_5611_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5611_, 0, v___x_5610_);
v___x_5612_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5612_, 0, v___x_5611_);
v___x_5613_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5608_, v___y_5589_, v___x_5612_, v___f_5590_);
return v___x_5613_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__3___boxed(lean_object* v_toSend_5617_, lean_object* v_val_5618_, lean_object* v___y_5619_, lean_object* v___f_5620_, lean_object* v_x_5621_, lean_object* v___y_5622_){
_start:
{
uint8_t v___y_3794__boxed_5623_; lean_object* v_res_5624_; 
v___y_3794__boxed_5623_ = lean_unbox(v___y_5619_);
v_res_5624_ = l_Std_Http_Body_Stream_trySend___lam__3(v_toSend_5617_, v_val_5618_, v___y_3794__boxed_5623_, v___f_5620_, v_x_5621_);
lean_dec_ref(v_val_5618_);
return v_res_5624_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__4(lean_object* v_toSend_5631_, uint8_t v___y_5632_, lean_object* v___f_5633_, lean_object* v___y_5634_, lean_object* v_x_5635_){
_start:
{
if (lean_ptr_tag(v_x_5635_) == 0)
{
lean_object* v_a_5637_; lean_object* v___x_5639_; uint8_t v_isShared_5640_; uint8_t v_isSharedCheck_5645_; 
lean_dec_ref(v___f_5633_);
lean_dec_ref(v_toSend_5631_);
v_a_5637_ = lean_ctor_get(v_x_5635_, 0);
v_isSharedCheck_5645_ = !lean_is_exclusive(v_x_5635_);
if (v_isSharedCheck_5645_ == 0)
{
v___x_5639_ = v_x_5635_;
v_isShared_5640_ = v_isSharedCheck_5645_;
goto v_resetjp_5638_;
}
else
{
lean_inc(v_a_5637_);
lean_dec(v_x_5635_);
v___x_5639_ = lean_box(0);
v_isShared_5640_ = v_isSharedCheck_5645_;
goto v_resetjp_5638_;
}
v_resetjp_5638_:
{
lean_object* v___x_5642_; 
if (v_isShared_5640_ == 0)
{
v___x_5642_ = v___x_5639_;
goto v_reusejp_5641_;
}
else
{
lean_object* v_reuseFailAlloc_5644_; 
v_reuseFailAlloc_5644_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5644_, 0, v_a_5637_);
v___x_5642_ = v_reuseFailAlloc_5644_;
goto v_reusejp_5641_;
}
v_reusejp_5641_:
{
lean_object* v___x_5643_; 
v___x_5643_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5643_, 0, v___x_5642_);
return v___x_5643_;
}
}
}
else
{
lean_object* v_a_5646_; lean_object* v___x_5648_; uint8_t v_isShared_5649_; uint8_t v_isSharedCheck_5682_; 
v_a_5646_ = lean_ctor_get(v_x_5635_, 0);
v_isSharedCheck_5682_ = !lean_is_exclusive(v_x_5635_);
if (v_isSharedCheck_5682_ == 0)
{
v___x_5648_ = v_x_5635_;
v_isShared_5649_ = v_isSharedCheck_5682_;
goto v_resetjp_5647_;
}
else
{
lean_inc(v_a_5646_);
lean_dec(v_x_5635_);
v___x_5648_ = lean_box(0);
v_isShared_5649_ = v_isSharedCheck_5682_;
goto v_resetjp_5647_;
}
v_resetjp_5647_:
{
lean_object* v_ended_5650_; 
v_ended_5650_ = lean_ctor_get(v_a_5646_, 4);
lean_inc(v_ended_5650_);
if (!lean_is_scalar(v_ended_5650_))
{
lean_object* v___x_5681_; 
lean_dec_ref_known(v_ended_5650_, 1);
lean_del_object(v___x_5648_);
lean_dec(v_a_5646_);
lean_dec_ref(v___f_5633_);
lean_dec_ref(v_toSend_5631_);
v___x_5681_ = ((lean_object*)(l_Std_Http_Body_Stream_trySend___lam__4___closed__2));
return v___x_5681_;
}
else
{
lean_object* v_pendingConsumer_5651_; 
v_pendingConsumer_5651_ = lean_ctor_get(v_a_5646_, 1);
lean_inc(v_pendingConsumer_5651_);
if (lean_obj_tag(v_pendingConsumer_5651_) == 1)
{
lean_object* v_pendingProducer_5652_; lean_object* v_interestWaiter_5653_; lean_object* v_closedWaiter_5654_; lean_object* v_knownSize_5655_; lean_object* v_pendingIncomplete_5656_; uint8_t v_closeAfterProducer_5657_; lean_object* v___x_5659_; uint8_t v_isShared_5660_; uint8_t v_isSharedCheck_5672_; 
lean_del_object(v___x_5648_);
v_pendingProducer_5652_ = lean_ctor_get(v_a_5646_, 0);
v_interestWaiter_5653_ = lean_ctor_get(v_a_5646_, 2);
v_closedWaiter_5654_ = lean_ctor_get(v_a_5646_, 3);
v_knownSize_5655_ = lean_ctor_get(v_a_5646_, 5);
v_pendingIncomplete_5656_ = lean_ctor_get(v_a_5646_, 6);
v_closeAfterProducer_5657_ = lean_ctor_get_uint8(v_a_5646_, sizeof(void*)*7);
v_isSharedCheck_5672_ = !lean_is_exclusive(v_a_5646_);
if (v_isSharedCheck_5672_ == 0)
{
lean_object* v_unused_5673_; lean_object* v_unused_5674_; 
v_unused_5673_ = lean_ctor_get(v_a_5646_, 4);
lean_dec(v_unused_5673_);
v_unused_5674_ = lean_ctor_get(v_a_5646_, 1);
lean_dec(v_unused_5674_);
v___x_5659_ = v_a_5646_;
v_isShared_5660_ = v_isSharedCheck_5672_;
goto v_resetjp_5658_;
}
else
{
lean_inc(v_pendingIncomplete_5656_);
lean_inc(v_knownSize_5655_);
lean_inc(v_closedWaiter_5654_);
lean_inc(v_interestWaiter_5653_);
lean_inc(v_pendingProducer_5652_);
lean_dec(v_a_5646_);
v___x_5659_ = lean_box(0);
v_isShared_5660_ = v_isSharedCheck_5672_;
goto v_resetjp_5658_;
}
v_resetjp_5658_:
{
lean_object* v_val_5661_; lean_object* v___x_5662_; lean_object* v___f_5663_; lean_object* v___x_5664_; lean_object* v___x_5666_; 
v_val_5661_ = lean_ctor_get(v_pendingConsumer_5651_, 0);
lean_inc(v_val_5661_);
lean_dec_ref_known(v_pendingConsumer_5651_, 1);
v___x_5662_ = lean_box(v___y_5632_);
v___f_5663_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_trySend___lam__3___boxed), 6, 4);
lean_closure_set(v___f_5663_, 0, v_toSend_5631_);
lean_closure_set(v___f_5663_, 1, v_val_5661_);
lean_closure_set(v___f_5663_, 2, v___x_5662_);
lean_closure_set(v___f_5663_, 3, v___f_5633_);
v___x_5664_ = lean_box(0);
if (v_isShared_5660_ == 0)
{
lean_ctor_set(v___x_5659_, 1, v___x_5664_);
v___x_5666_ = v___x_5659_;
goto v_reusejp_5665_;
}
else
{
lean_object* v_reuseFailAlloc_5671_; 
v_reuseFailAlloc_5671_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_5671_, 0, v_pendingProducer_5652_);
lean_ctor_set(v_reuseFailAlloc_5671_, 1, v___x_5664_);
lean_ctor_set(v_reuseFailAlloc_5671_, 2, v_interestWaiter_5653_);
lean_ctor_set(v_reuseFailAlloc_5671_, 3, v_closedWaiter_5654_);
lean_ctor_set(v_reuseFailAlloc_5671_, 4, v_ended_5650_);
lean_ctor_set(v_reuseFailAlloc_5671_, 5, v_knownSize_5655_);
lean_ctor_set(v_reuseFailAlloc_5671_, 6, v_pendingIncomplete_5656_);
lean_ctor_set_uint8(v_reuseFailAlloc_5671_, sizeof(void*)*7, v_closeAfterProducer_5657_);
v___x_5666_ = v_reuseFailAlloc_5671_;
goto v_reusejp_5665_;
}
v_reusejp_5665_:
{
lean_object* v___x_5667_; lean_object* v___x_5668_; lean_object* v___x_5669_; lean_object* v___x_5670_; 
v___x_5667_ = lean_unsigned_to_nat(0u);
v___x_5668_ = lean_st_ref_swap(v___y_5634_, v___x_5666_);
lean_dec(v___x_5668_);
v___x_5669_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_5670_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5667_, v___y_5632_, v___x_5669_, v___f_5663_);
return v___x_5670_;
}
}
}
else
{
lean_object* v___x_5675_; lean_object* v___x_5677_; 
lean_dec(v_pendingConsumer_5651_);
lean_dec(v_a_5646_);
lean_dec_ref(v___f_5633_);
lean_dec_ref(v_toSend_5631_);
v___x_5675_ = lean_box(v___y_5632_);
if (v_isShared_5649_ == 0)
{
lean_ctor_set(v___x_5648_, 0, v___x_5675_);
v___x_5677_ = v___x_5648_;
goto v_reusejp_5676_;
}
else
{
lean_object* v_reuseFailAlloc_5680_; 
v_reuseFailAlloc_5680_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5680_, 0, v___x_5675_);
v___x_5677_ = v_reuseFailAlloc_5680_;
goto v_reusejp_5676_;
}
v_reusejp_5676_:
{
lean_object* v___x_5678_; lean_object* v___x_5679_; 
v___x_5678_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5678_, 0, v___x_5677_);
v___x_5679_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5679_, 0, v___x_5678_);
return v___x_5679_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__4___boxed(lean_object* v_toSend_5683_, lean_object* v___y_5684_, lean_object* v___f_5685_, lean_object* v___y_5686_, lean_object* v_x_5687_, lean_object* v___y_5688_){
_start:
{
uint8_t v___y_3876__boxed_5689_; lean_object* v_res_5690_; 
v___y_3876__boxed_5689_ = lean_unbox(v___y_5684_);
v_res_5690_ = l_Std_Http_Body_Stream_trySend___lam__4(v_toSend_5683_, v___y_3876__boxed_5689_, v___f_5685_, v___y_5686_, v_x_5687_);
lean_dec(v___y_5686_);
return v_res_5690_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__5(lean_object* v___y_5691_, uint8_t v___y_5692_, lean_object* v___f_5693_, lean_object* v_x_5694_){
_start:
{
if (lean_ptr_tag(v_x_5694_) == 0)
{
lean_object* v_a_5696_; lean_object* v___x_5698_; uint8_t v_isShared_5699_; uint8_t v_isSharedCheck_5704_; 
lean_dec_ref(v___f_5693_);
v_a_5696_ = lean_ctor_get(v_x_5694_, 0);
v_isSharedCheck_5704_ = !lean_is_exclusive(v_x_5694_);
if (v_isSharedCheck_5704_ == 0)
{
v___x_5698_ = v_x_5694_;
v_isShared_5699_ = v_isSharedCheck_5704_;
goto v_resetjp_5697_;
}
else
{
lean_inc(v_a_5696_);
lean_dec(v_x_5694_);
v___x_5698_ = lean_box(0);
v_isShared_5699_ = v_isSharedCheck_5704_;
goto v_resetjp_5697_;
}
v_resetjp_5697_:
{
lean_object* v___x_5701_; 
if (v_isShared_5699_ == 0)
{
v___x_5701_ = v___x_5698_;
goto v_reusejp_5700_;
}
else
{
lean_object* v_reuseFailAlloc_5703_; 
v_reuseFailAlloc_5703_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5703_, 0, v_a_5696_);
v___x_5701_ = v_reuseFailAlloc_5703_;
goto v_reusejp_5700_;
}
v_reusejp_5700_:
{
lean_object* v___x_5702_; 
v___x_5702_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5702_, 0, v___x_5701_);
return v___x_5702_;
}
}
}
else
{
lean_object* v___x_5706_; uint8_t v_isShared_5707_; uint8_t v_isSharedCheck_5715_; 
v_isSharedCheck_5715_ = !lean_is_exclusive(v_x_5694_);
if (v_isSharedCheck_5715_ == 0)
{
lean_object* v_unused_5716_; 
v_unused_5716_ = lean_ctor_get(v_x_5694_, 0);
lean_dec(v_unused_5716_);
v___x_5706_ = v_x_5694_;
v_isShared_5707_ = v_isSharedCheck_5715_;
goto v_resetjp_5705_;
}
else
{
lean_dec(v_x_5694_);
v___x_5706_ = lean_box(0);
v_isShared_5707_ = v_isSharedCheck_5715_;
goto v_resetjp_5705_;
}
v_resetjp_5705_:
{
lean_object* v___x_5708_; lean_object* v___x_5709_; lean_object* v___x_5711_; 
v___x_5708_ = lean_unsigned_to_nat(0u);
v___x_5709_ = lean_st_ref_get(v___y_5691_);
if (v_isShared_5707_ == 0)
{
lean_ctor_set(v___x_5706_, 0, v___x_5709_);
v___x_5711_ = v___x_5706_;
goto v_reusejp_5710_;
}
else
{
lean_object* v_reuseFailAlloc_5714_; 
v_reuseFailAlloc_5714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5714_, 0, v___x_5709_);
v___x_5711_ = v_reuseFailAlloc_5714_;
goto v_reusejp_5710_;
}
v_reusejp_5710_:
{
lean_object* v___x_5712_; lean_object* v___x_5713_; 
v___x_5712_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5712_, 0, v___x_5711_);
v___x_5713_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5708_, v___y_5692_, v___x_5712_, v___f_5693_);
return v___x_5713_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__5___boxed(lean_object* v___y_5717_, lean_object* v___y_5718_, lean_object* v___f_5719_, lean_object* v_x_5720_, lean_object* v___y_5721_){
_start:
{
uint8_t v___y_3975__boxed_5722_; lean_object* v_res_5723_; 
v___y_3975__boxed_5722_ = lean_unbox(v___y_5718_);
v_res_5723_ = l_Std_Http_Body_Stream_trySend___lam__5(v___y_5717_, v___y_3975__boxed_5722_, v___f_5719_, v_x_5720_);
lean_dec(v___y_5717_);
return v_res_5723_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__6(lean_object* v_toSend_5724_, uint8_t v___y_5725_, lean_object* v___f_5726_, lean_object* v___y_5727_){
_start:
{
lean_object* v___x_5729_; lean_object* v___f_5730_; lean_object* v___x_5731_; lean_object* v___f_5732_; lean_object* v___x_5733_; lean_object* v___f_5734_; lean_object* v___x_5735_; uint8_t v___x_5736_; lean_object* v___x_5737_; lean_object* v___x_5738_; 
v___x_5729_ = lean_box(v___y_5725_);
lean_inc_ref(v_toSend_5724_);
lean_inc_n(v___y_5727_, 3);
v___f_5730_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_trySend___lam__2___boxed), 6, 4);
lean_closure_set(v___f_5730_, 0, v___y_5727_);
lean_closure_set(v___f_5730_, 1, v_toSend_5724_);
lean_closure_set(v___f_5730_, 2, v___x_5729_);
lean_closure_set(v___f_5730_, 3, v___f_5726_);
v___x_5731_ = lean_box(v___y_5725_);
v___f_5732_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_trySend___lam__4___boxed), 6, 4);
lean_closure_set(v___f_5732_, 0, v_toSend_5724_);
lean_closure_set(v___f_5732_, 1, v___x_5731_);
lean_closure_set(v___f_5732_, 2, v___f_5730_);
lean_closure_set(v___f_5732_, 3, v___y_5727_);
v___x_5733_ = lean_box(v___y_5725_);
v___f_5734_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_trySend___lam__5___boxed), 5, 3);
lean_closure_set(v___f_5734_, 0, v___y_5727_);
lean_closure_set(v___f_5734_, 1, v___x_5733_);
lean_closure_set(v___f_5734_, 2, v___f_5732_);
v___x_5735_ = lean_unsigned_to_nat(0u);
v___x_5736_ = 0;
v___x_5737_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_5727_);
v___x_5738_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5735_, v___x_5736_, v___x_5737_, v___f_5734_);
return v___x_5738_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__6___boxed(lean_object* v_toSend_5739_, lean_object* v___y_5740_, lean_object* v___f_5741_, lean_object* v___y_5742_, lean_object* v___y_5743_){
_start:
{
uint8_t v___y_4032__boxed_5744_; lean_object* v_res_5745_; 
v___y_4032__boxed_5744_ = lean_unbox(v___y_5740_);
v_res_5745_ = l_Std_Http_Body_Stream_trySend___lam__6(v_toSend_5739_, v___y_4032__boxed_5744_, v___f_5741_, v___y_5742_);
lean_dec(v___y_5742_);
return v_res_5745_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__7(lean_object* v_stream_5754_, lean_object* v___f_5755_, lean_object* v_toSend_5756_){
_start:
{
lean_object* v_data_5758_; lean_object* v_extensions_5759_; uint8_t v___x_5760_; lean_object* v___f_5761_; uint8_t v___y_5763_; 
v_data_5758_ = lean_ctor_get(v_toSend_5756_, 0);
v_extensions_5759_ = lean_ctor_get(v_toSend_5756_, 1);
v___x_5760_ = l_ByteArray_isEmpty(v_data_5758_);
v___f_5761_ = ((lean_object*)(l_Std_Http_Body_Stream_trySend___lam__7___closed__0));
if (v___x_5760_ == 0)
{
v___y_5763_ = v___x_5760_;
goto v___jp_5762_;
}
else
{
lean_object* v___x_5769_; lean_object* v___x_5770_; uint8_t v___x_5771_; 
v___x_5769_ = lean_array_get_size(v_extensions_5759_);
v___x_5770_ = lean_unsigned_to_nat(0u);
v___x_5771_ = lean_nat_dec_eq(v___x_5769_, v___x_5770_);
if (v___x_5771_ == 0)
{
v___y_5763_ = v___x_5771_;
goto v___jp_5762_;
}
else
{
lean_object* v___x_5772_; 
lean_dec_ref(v_toSend_5756_);
lean_dec_ref(v___f_5755_);
lean_dec_ref(v_stream_5754_);
v___x_5772_ = ((lean_object*)(l_Std_Http_Body_Stream_trySend___lam__7___closed__2));
return v___x_5772_;
}
}
v___jp_5762_:
{
lean_object* v___x_5764_; lean_object* v___f_5765_; lean_object* v___x_5766_; lean_object* v___x_5767_; lean_object* v___x_5768_; 
v___x_5764_ = lean_box(v___y_5763_);
v___f_5765_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_trySend___lam__6___boxed), 5, 3);
lean_closure_set(v___f_5765_, 0, v_toSend_5756_);
lean_closure_set(v___f_5765_, 1, v___x_5764_);
lean_closure_set(v___f_5765_, 2, v___f_5761_);
v___x_5766_ = lean_unsigned_to_nat(0u);
v___x_5767_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_5754_, v___f_5765_);
v___x_5768_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5766_, v___y_5763_, v___x_5767_, v___f_5755_);
return v___x_5768_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__7___boxed(lean_object* v_stream_5773_, lean_object* v___f_5774_, lean_object* v_toSend_5775_, lean_object* v___y_5776_){
_start:
{
lean_object* v_res_5777_; 
v_res_5777_ = l_Std_Http_Body_Stream_trySend___lam__7(v_stream_5773_, v___f_5774_, v_toSend_5775_);
return v_res_5777_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__8(lean_object* v___f_5778_, lean_object* v_x_5779_){
_start:
{
if (lean_ptr_tag(v_x_5779_) == 0)
{
lean_object* v_a_5781_; lean_object* v___x_5783_; uint8_t v_isShared_5784_; uint8_t v_isSharedCheck_5789_; 
lean_dec_ref(v___f_5778_);
v_a_5781_ = lean_ctor_get(v_x_5779_, 0);
v_isSharedCheck_5789_ = !lean_is_exclusive(v_x_5779_);
if (v_isSharedCheck_5789_ == 0)
{
v___x_5783_ = v_x_5779_;
v_isShared_5784_ = v_isSharedCheck_5789_;
goto v_resetjp_5782_;
}
else
{
lean_inc(v_a_5781_);
lean_dec(v_x_5779_);
v___x_5783_ = lean_box(0);
v_isShared_5784_ = v_isSharedCheck_5789_;
goto v_resetjp_5782_;
}
v_resetjp_5782_:
{
lean_object* v___x_5786_; 
if (v_isShared_5784_ == 0)
{
v___x_5786_ = v___x_5783_;
goto v_reusejp_5785_;
}
else
{
lean_object* v_reuseFailAlloc_5788_; 
v_reuseFailAlloc_5788_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5788_, 0, v_a_5781_);
v___x_5786_ = v_reuseFailAlloc_5788_;
goto v_reusejp_5785_;
}
v_reusejp_5785_:
{
lean_object* v___x_5787_; 
v___x_5787_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5787_, 0, v___x_5786_);
return v___x_5787_;
}
}
}
else
{
lean_object* v_a_5790_; lean_object* v___x_5791_; 
v_a_5790_ = lean_ctor_get(v_x_5779_, 0);
lean_inc(v_a_5790_);
lean_dec_ref_known(v_x_5779_, 1);
v___x_5791_ = lean_apply_2(v___f_5778_, v_a_5790_, lean_box(0));
return v___x_5791_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__8___boxed(lean_object* v___f_5792_, lean_object* v_x_5793_, lean_object* v___y_5794_){
_start:
{
lean_object* v_res_5795_; 
v_res_5795_ = l_Std_Http_Body_Stream_trySend___lam__8(v___f_5792_, v_x_5793_);
return v_res_5795_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__10(lean_object* v___f_5796_, lean_object* v___f_5797_, lean_object* v_x_5798_){
_start:
{
if (lean_ptr_tag(v_x_5798_) == 0)
{
lean_object* v_a_5800_; lean_object* v___x_5802_; uint8_t v_isShared_5803_; uint8_t v_isSharedCheck_5808_; 
lean_dec_ref(v___f_5797_);
lean_dec_ref(v___f_5796_);
v_a_5800_ = lean_ctor_get(v_x_5798_, 0);
v_isSharedCheck_5808_ = !lean_is_exclusive(v_x_5798_);
if (v_isSharedCheck_5808_ == 0)
{
v___x_5802_ = v_x_5798_;
v_isShared_5803_ = v_isSharedCheck_5808_;
goto v_resetjp_5801_;
}
else
{
lean_inc(v_a_5800_);
lean_dec(v_x_5798_);
v___x_5802_ = lean_box(0);
v_isShared_5803_ = v_isSharedCheck_5808_;
goto v_resetjp_5801_;
}
v_resetjp_5801_:
{
lean_object* v___x_5805_; 
if (v_isShared_5803_ == 0)
{
v___x_5805_ = v___x_5802_;
goto v_reusejp_5804_;
}
else
{
lean_object* v_reuseFailAlloc_5807_; 
v_reuseFailAlloc_5807_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5807_, 0, v_a_5800_);
v___x_5805_ = v_reuseFailAlloc_5807_;
goto v_reusejp_5804_;
}
v_reusejp_5804_:
{
lean_object* v___x_5806_; 
v___x_5806_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5806_, 0, v___x_5805_);
return v___x_5806_;
}
}
}
else
{
lean_object* v_a_5809_; 
v_a_5809_ = lean_ctor_get(v_x_5798_, 0);
lean_inc(v_a_5809_);
lean_dec_ref_known(v_x_5798_, 1);
if (lean_obj_tag(v_a_5809_) == 0)
{
lean_object* v_a_5810_; lean_object* v___x_5812_; uint8_t v_isShared_5813_; uint8_t v_isSharedCheck_5821_; 
lean_dec_ref(v___f_5797_);
v_a_5810_ = lean_ctor_get(v_a_5809_, 0);
v_isSharedCheck_5821_ = !lean_is_exclusive(v_a_5809_);
if (v_isSharedCheck_5821_ == 0)
{
v___x_5812_ = v_a_5809_;
v_isShared_5813_ = v_isSharedCheck_5821_;
goto v_resetjp_5811_;
}
else
{
lean_inc(v_a_5810_);
lean_dec(v_a_5809_);
v___x_5812_ = lean_box(0);
v_isShared_5813_ = v_isSharedCheck_5821_;
goto v_resetjp_5811_;
}
v_resetjp_5811_:
{
lean_object* v___x_5814_; uint8_t v___x_5815_; lean_object* v___x_5817_; 
v___x_5814_ = lean_unsigned_to_nat(0u);
v___x_5815_ = 0;
if (v_isShared_5813_ == 0)
{
v___x_5817_ = v___x_5812_;
goto v_reusejp_5816_;
}
else
{
lean_object* v_reuseFailAlloc_5820_; 
v_reuseFailAlloc_5820_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5820_, 0, v_a_5810_);
v___x_5817_ = v_reuseFailAlloc_5820_;
goto v_reusejp_5816_;
}
v_reusejp_5816_:
{
lean_object* v___x_5818_; lean_object* v___x_5819_; 
v___x_5818_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5818_, 0, v___x_5817_);
v___x_5819_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5814_, v___x_5815_, v___x_5818_, v___f_5796_);
return v___x_5819_;
}
}
}
else
{
lean_object* v_a_5822_; lean_object* v___x_5824_; uint8_t v_isShared_5825_; uint8_t v_isSharedCheck_5841_; 
lean_dec_ref(v___f_5796_);
v_a_5822_ = lean_ctor_get(v_a_5809_, 0);
v_isSharedCheck_5841_ = !lean_is_exclusive(v_a_5809_);
if (v_isSharedCheck_5841_ == 0)
{
v___x_5824_ = v_a_5809_;
v_isShared_5825_ = v_isSharedCheck_5841_;
goto v_resetjp_5823_;
}
else
{
lean_inc(v_a_5822_);
lean_dec(v_a_5809_);
v___x_5824_ = lean_box(0);
v_isShared_5825_ = v_isSharedCheck_5841_;
goto v_resetjp_5823_;
}
v_resetjp_5823_:
{
if (!lean_is_scalar(v_a_5822_))
{
lean_object* v_val_5827_; lean_object* v___x_5829_; uint8_t v_isShared_5830_; uint8_t v_isSharedCheck_5840_; 
v_val_5827_ = lean_ctor_get(v_a_5822_, 0);
v_isSharedCheck_5840_ = !lean_is_exclusive(v_a_5822_);
if (v_isSharedCheck_5840_ == 0)
{
v___x_5829_ = v_a_5822_;
v_isShared_5830_ = v_isSharedCheck_5840_;
goto v_resetjp_5828_;
}
else
{
lean_inc(v_val_5827_);
lean_dec(v_a_5822_);
v___x_5829_ = lean_box(0);
v_isShared_5830_ = v_isSharedCheck_5840_;
goto v_resetjp_5828_;
}
v_resetjp_5828_:
{
lean_object* v___x_5831_; uint8_t v___x_5832_; lean_object* v___x_5834_; 
v___x_5831_ = lean_unsigned_to_nat(0u);
v___x_5832_ = 0;
if (v_isShared_5825_ == 0)
{
lean_ctor_set(v___x_5824_, 0, v_val_5827_);
v___x_5834_ = v___x_5824_;
goto v_reusejp_5833_;
}
else
{
lean_object* v_reuseFailAlloc_5839_; 
v_reuseFailAlloc_5839_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5839_, 0, v_val_5827_);
v___x_5834_ = v_reuseFailAlloc_5839_;
goto v_reusejp_5833_;
}
v_reusejp_5833_:
{
lean_object* v___x_5836_; 
if (v_isShared_5830_ == 0)
{
lean_ctor_set_tag(v___x_5829_, 0);
lean_ctor_set(v___x_5829_, 0, v___x_5834_);
v___x_5836_ = v___x_5829_;
goto v_reusejp_5835_;
}
else
{
lean_object* v_reuseFailAlloc_5838_; 
v_reuseFailAlloc_5838_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5838_, 0, v___x_5834_);
v___x_5836_ = v_reuseFailAlloc_5838_;
goto v_reusejp_5835_;
}
v_reusejp_5835_:
{
lean_object* v___x_5837_; 
v___x_5837_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5831_, v___x_5832_, v___x_5836_, v___f_5797_);
return v___x_5837_;
}
}
}
}
else
{
lean_object* v___x_5826_; 
lean_del_object(v___x_5824_);
lean_dec_ref(v___f_5797_);
v___x_5826_ = ((lean_object*)(l_Std_Http_Body_Stream_trySend___lam__7___closed__2));
return v___x_5826_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__10___boxed(lean_object* v___f_5842_, lean_object* v___f_5843_, lean_object* v_x_5844_, lean_object* v___y_5845_){
_start:
{
lean_object* v_res_5846_; 
v_res_5846_ = l_Std_Http_Body_Stream_trySend___lam__10(v___f_5842_, v___f_5843_, v_x_5844_);
return v_res_5846_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend(lean_object* v_stream_5848_, lean_object* v_chunk_5849_, uint8_t v_incomplete_5850_){
_start:
{
lean_object* v___f_5852_; lean_object* v___f_5853_; lean_object* v___f_5854_; lean_object* v___f_5855_; lean_object* v___x_5856_; uint8_t v___x_5857_; lean_object* v___x_5858_; lean_object* v___x_5859_; lean_object* v___x_5860_; lean_object* v___x_5861_; 
v___f_5852_ = ((lean_object*)(l_Std_Http_Body_Stream_trySend___closed__0));
lean_inc_ref(v_stream_5848_);
v___f_5853_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_trySend___lam__7___boxed), 4, 2);
lean_closure_set(v___f_5853_, 0, v_stream_5848_);
lean_closure_set(v___f_5853_, 1, v___f_5852_);
v___f_5854_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_trySend___lam__8___boxed), 3, 1);
lean_closure_set(v___f_5854_, 0, v___f_5853_);
lean_inc_ref(v___f_5854_);
v___f_5855_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_trySend___lam__10___boxed), 4, 2);
lean_closure_set(v___f_5855_, 0, v___f_5854_);
lean_closure_set(v___f_5855_, 1, v___f_5854_);
v___x_5856_ = lean_unsigned_to_nat(0u);
v___x_5857_ = 0;
v___x_5858_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend(v_stream_5848_, v_chunk_5849_, v_incomplete_5850_);
v___x_5859_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5859_, 0, v___x_5858_);
v___x_5860_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5860_, 0, v___x_5859_);
v___x_5861_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5856_, v___x_5857_, v___x_5860_, v___f_5855_);
return v___x_5861_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___boxed(lean_object* v_stream_5862_, lean_object* v_chunk_5863_, lean_object* v_incomplete_5864_, lean_object* v_a_5865_){
_start:
{
uint8_t v_incomplete_boxed_5866_; lean_object* v_res_5867_; 
v_incomplete_boxed_5866_ = lean_unbox(v_incomplete_5864_);
v_res_5867_ = l_Std_Http_Body_Stream_trySend(v_stream_5862_, v_chunk_5863_, v_incomplete_boxed_5866_);
return v_res_5867_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0___lam__0(lean_object* v_x_5868_){
_start:
{
uint8_t v___y_5871_; 
if (lean_ptr_tag(v_x_5868_) == 0)
{
lean_object* v_a_5875_; lean_object* v___x_5877_; uint8_t v_isShared_5878_; uint8_t v_isSharedCheck_5883_; 
v_a_5875_ = lean_ctor_get(v_x_5868_, 0);
v_isSharedCheck_5883_ = !lean_is_exclusive(v_x_5868_);
if (v_isSharedCheck_5883_ == 0)
{
v___x_5877_ = v_x_5868_;
v_isShared_5878_ = v_isSharedCheck_5883_;
goto v_resetjp_5876_;
}
else
{
lean_inc(v_a_5875_);
lean_dec(v_x_5868_);
v___x_5877_ = lean_box(0);
v_isShared_5878_ = v_isSharedCheck_5883_;
goto v_resetjp_5876_;
}
v_resetjp_5876_:
{
lean_object* v___x_5880_; 
if (v_isShared_5878_ == 0)
{
v___x_5880_ = v___x_5877_;
goto v_reusejp_5879_;
}
else
{
lean_object* v_reuseFailAlloc_5882_; 
v_reuseFailAlloc_5882_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5882_, 0, v_a_5875_);
v___x_5880_ = v_reuseFailAlloc_5882_;
goto v_reusejp_5879_;
}
v_reusejp_5879_:
{
lean_object* v___x_5881_; 
v___x_5881_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5881_, 0, v___x_5880_);
return v___x_5881_;
}
}
}
else
{
lean_object* v_a_5884_; lean_object* v_pendingConsumer_5885_; 
v_a_5884_ = lean_ctor_get(v_x_5868_, 0);
lean_inc(v_a_5884_);
lean_dec_ref_known(v_x_5868_, 1);
v_pendingConsumer_5885_ = lean_ctor_get(v_a_5884_, 1);
lean_inc(v_pendingConsumer_5885_);
lean_dec(v_a_5884_);
if (!lean_is_scalar(v_pendingConsumer_5885_))
{
uint8_t v___x_5887_; 
lean_dec_ref_known(v_pendingConsumer_5885_, 1);
v___x_5887_ = 1;
v___y_5871_ = v___x_5887_;
goto v___jp_5870_;
}
else
{
uint8_t v___x_5886_; 
v___x_5886_ = 0;
v___y_5871_ = v___x_5886_;
goto v___jp_5870_;
}
}
v___jp_5870_:
{
lean_object* v___x_5872_; lean_object* v___x_5873_; lean_object* v___x_5874_; 
v___x_5872_ = lean_box(v___y_5871_);
v___x_5873_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5873_, 0, v___x_5872_);
v___x_5874_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5874_, 0, v___x_5873_);
return v___x_5874_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0___lam__0___boxed(lean_object* v_x_5888_, lean_object* v___y_5889_){
_start:
{
lean_object* v_res_5890_; 
v_res_5890_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0___lam__0(v_x_5888_);
return v_res_5890_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0(lean_object* v_a_5892_){
_start:
{
lean_object* v___f_5894_; lean_object* v___x_5895_; uint8_t v___x_5896_; lean_object* v___x_5897_; lean_object* v___x_5898_; lean_object* v___x_5899_; lean_object* v___x_5900_; 
v___f_5894_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0___closed__0));
v___x_5895_ = lean_unsigned_to_nat(0u);
v___x_5896_ = 0;
v___x_5897_ = lean_st_ref_get(v_a_5892_);
v___x_5898_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5898_, 0, v___x_5897_);
v___x_5899_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5899_, 0, v___x_5898_);
v___x_5900_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5895_, v___x_5896_, v___x_5899_, v___f_5894_);
return v___x_5900_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0___boxed(lean_object* v_a_5901_, lean_object* v___y_5902_){
_start:
{
lean_object* v_res_5903_; 
v_res_5903_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0(v_a_5901_);
lean_dec(v_a_5901_);
return v_res_5903_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_hasInterest___lam__0(lean_object* v___y_5904_, lean_object* v_x_5905_){
_start:
{
if (lean_ptr_tag(v_x_5905_) == 0)
{
lean_object* v_a_5907_; lean_object* v___x_5909_; uint8_t v_isShared_5910_; uint8_t v_isSharedCheck_5915_; 
v_a_5907_ = lean_ctor_get(v_x_5905_, 0);
v_isSharedCheck_5915_ = !lean_is_exclusive(v_x_5905_);
if (v_isSharedCheck_5915_ == 0)
{
v___x_5909_ = v_x_5905_;
v_isShared_5910_ = v_isSharedCheck_5915_;
goto v_resetjp_5908_;
}
else
{
lean_inc(v_a_5907_);
lean_dec(v_x_5905_);
v___x_5909_ = lean_box(0);
v_isShared_5910_ = v_isSharedCheck_5915_;
goto v_resetjp_5908_;
}
v_resetjp_5908_:
{
lean_object* v___x_5912_; 
if (v_isShared_5910_ == 0)
{
v___x_5912_ = v___x_5909_;
goto v_reusejp_5911_;
}
else
{
lean_object* v_reuseFailAlloc_5914_; 
v_reuseFailAlloc_5914_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5914_, 0, v_a_5907_);
v___x_5912_ = v_reuseFailAlloc_5914_;
goto v_reusejp_5911_;
}
v_reusejp_5911_:
{
lean_object* v___x_5913_; 
v___x_5913_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5913_, 0, v___x_5912_);
return v___x_5913_;
}
}
}
else
{
lean_object* v___x_5916_; 
lean_dec_ref_known(v_x_5905_, 1);
v___x_5916_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0(v___y_5904_);
return v___x_5916_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_hasInterest___lam__0___boxed(lean_object* v___y_5917_, lean_object* v_x_5918_, lean_object* v___y_5919_){
_start:
{
lean_object* v_res_5920_; 
v_res_5920_ = l_Std_Http_Body_Stream_hasInterest___lam__0(v___y_5917_, v_x_5918_);
lean_dec(v___y_5917_);
return v_res_5920_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_hasInterest___lam__1(lean_object* v___y_5921_){
_start:
{
lean_object* v___f_5923_; lean_object* v___x_5924_; uint8_t v___x_5925_; lean_object* v___x_5926_; lean_object* v___x_5927_; 
lean_inc(v___y_5921_);
v___f_5923_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_hasInterest___lam__0___boxed), 3, 1);
lean_closure_set(v___f_5923_, 0, v___y_5921_);
v___x_5924_ = lean_unsigned_to_nat(0u);
v___x_5925_ = 0;
v___x_5926_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_5921_);
v___x_5927_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5924_, v___x_5925_, v___x_5926_, v___f_5923_);
return v___x_5927_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_hasInterest___lam__1___boxed(lean_object* v___y_5928_, lean_object* v___y_5929_){
_start:
{
lean_object* v_res_5930_; 
v_res_5930_ = l_Std_Http_Body_Stream_hasInterest___lam__1(v___y_5928_);
lean_dec(v___y_5928_);
return v_res_5930_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_hasInterest(lean_object* v_stream_5932_){
_start:
{
lean_object* v___f_5934_; lean_object* v___x_5935_; 
v___f_5934_ = ((lean_object*)(l_Std_Http_Body_Stream_hasInterest___closed__0));
v___x_5935_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_5932_, v___f_5934_);
return v___x_5935_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_hasInterest___boxed(lean_object* v_stream_5936_, lean_object* v_a_5937_){
_start:
{
lean_object* v_res_5938_; 
v_res_5938_ = l_Std_Http_Body_Stream_hasInterest(v_stream_5936_);
return v_res_5938_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0___lam__0(lean_object* v_lose_5939_, lean_object* v___y_5940_, uint8_t v___x_5941_, lean_object* v_promise_5942_, lean_object* v_x_5943_){
_start:
{
if (lean_ptr_tag(v_x_5943_) == 0)
{
lean_object* v_a_5945_; lean_object* v___x_5947_; uint8_t v_isShared_5948_; uint8_t v_isSharedCheck_5953_; 
lean_dec_ref(v_lose_5939_);
v_a_5945_ = lean_ctor_get(v_x_5943_, 0);
v_isSharedCheck_5953_ = !lean_is_exclusive(v_x_5943_);
if (v_isSharedCheck_5953_ == 0)
{
v___x_5947_ = v_x_5943_;
v_isShared_5948_ = v_isSharedCheck_5953_;
goto v_resetjp_5946_;
}
else
{
lean_inc(v_a_5945_);
lean_dec(v_x_5943_);
v___x_5947_ = lean_box(0);
v_isShared_5948_ = v_isSharedCheck_5953_;
goto v_resetjp_5946_;
}
v_resetjp_5946_:
{
lean_object* v___x_5950_; 
if (v_isShared_5948_ == 0)
{
v___x_5950_ = v___x_5947_;
goto v_reusejp_5949_;
}
else
{
lean_object* v_reuseFailAlloc_5952_; 
v_reuseFailAlloc_5952_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5952_, 0, v_a_5945_);
v___x_5950_ = v_reuseFailAlloc_5952_;
goto v_reusejp_5949_;
}
v_reusejp_5949_:
{
lean_object* v___x_5951_; 
v___x_5951_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5951_, 0, v___x_5950_);
return v___x_5951_;
}
}
}
else
{
lean_object* v_a_5954_; lean_object* v___x_5956_; uint8_t v_isShared_5957_; uint8_t v_isSharedCheck_5967_; 
v_a_5954_ = lean_ctor_get(v_x_5943_, 0);
v_isSharedCheck_5967_ = !lean_is_exclusive(v_x_5943_);
if (v_isSharedCheck_5967_ == 0)
{
v___x_5956_ = v_x_5943_;
v_isShared_5957_ = v_isSharedCheck_5967_;
goto v_resetjp_5955_;
}
else
{
lean_inc(v_a_5954_);
lean_dec(v_x_5943_);
v___x_5956_ = lean_box(0);
v_isShared_5957_ = v_isSharedCheck_5967_;
goto v_resetjp_5955_;
}
v_resetjp_5955_:
{
uint8_t v___x_5958_; 
v___x_5958_ = lean_unbox(v_a_5954_);
lean_dec(v_a_5954_);
if (v___x_5958_ == 0)
{
lean_object* v___x_5959_; 
lean_del_object(v___x_5956_);
lean_inc(v___y_5940_);
v___x_5959_ = lean_apply_2(v_lose_5939_, v___y_5940_, lean_box(0));
return v___x_5959_;
}
else
{
lean_object* v___x_5960_; lean_object* v___x_5962_; 
lean_dec_ref(v_lose_5939_);
v___x_5960_ = lean_box(v___x_5941_);
if (v_isShared_5957_ == 0)
{
lean_ctor_set(v___x_5956_, 0, v___x_5960_);
v___x_5962_ = v___x_5956_;
goto v_reusejp_5961_;
}
else
{
lean_object* v_reuseFailAlloc_5966_; 
v_reuseFailAlloc_5966_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5966_, 0, v___x_5960_);
v___x_5962_ = v_reuseFailAlloc_5966_;
goto v_reusejp_5961_;
}
v_reusejp_5961_:
{
lean_object* v___x_5963_; lean_object* v___x_5964_; lean_object* v___x_5965_; 
v___x_5963_ = lean_io_promise_resolve(v___x_5962_, v_promise_5942_);
v___x_5964_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5964_, 0, v___x_5963_);
v___x_5965_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5965_, 0, v___x_5964_);
return v___x_5965_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0___lam__0___boxed(lean_object* v_lose_5968_, lean_object* v___y_5969_, lean_object* v___x_5970_, lean_object* v_promise_5971_, lean_object* v_x_5972_, lean_object* v___y_5973_){
_start:
{
uint8_t v___x_3039__boxed_5974_; lean_object* v_res_5975_; 
v___x_3039__boxed_5974_ = lean_unbox(v___x_5970_);
v_res_5975_ = l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0___lam__0(v_lose_5968_, v___y_5969_, v___x_3039__boxed_5974_, v_promise_5971_, v_x_5972_);
lean_dec(v_promise_5971_);
lean_dec(v___y_5969_);
return v_res_5975_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0(lean_object* v_w_5976_, lean_object* v_lose_5977_, lean_object* v___y_5978_){
_start:
{
lean_object* v_finished_5980_; lean_object* v_promise_5981_; uint8_t v___x_5982_; lean_object* v___x_5983_; lean_object* v___f_5984_; lean_object* v___x_5985_; lean_object* v___x_5986_; uint8_t v___y_5988_; uint8_t v___x_5996_; 
v_finished_5980_ = lean_ctor_get(v_w_5976_, 0);
lean_inc(v_finished_5980_);
v_promise_5981_ = lean_ctor_get(v_w_5976_, 1);
lean_inc(v_promise_5981_);
lean_dec_ref(v_w_5976_);
v___x_5982_ = 0;
v___x_5983_ = lean_box(v___x_5982_);
lean_inc(v___y_5978_);
v___f_5984_ = lean_alloc_closure((void*)(l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0___lam__0___boxed), 6, 4);
lean_closure_set(v___f_5984_, 0, v_lose_5977_);
lean_closure_set(v___f_5984_, 1, v___y_5978_);
lean_closure_set(v___f_5984_, 2, v___x_5983_);
lean_closure_set(v___f_5984_, 3, v_promise_5981_);
v___x_5985_ = lean_unsigned_to_nat(0u);
v___x_5986_ = lean_st_ref_take(v_finished_5980_);
v___x_5996_ = lean_unbox(v___x_5986_);
lean_dec(v___x_5986_);
if (v___x_5996_ == 0)
{
uint8_t v___x_5997_; 
v___x_5997_ = 1;
v___y_5988_ = v___x_5997_;
goto v___jp_5987_;
}
else
{
v___y_5988_ = v___x_5982_;
goto v___jp_5987_;
}
v___jp_5987_:
{
uint8_t v___x_5989_; lean_object* v___x_5990_; lean_object* v___x_5991_; lean_object* v___x_5992_; lean_object* v___x_5993_; lean_object* v___x_5994_; lean_object* v___x_5995_; 
v___x_5989_ = 1;
v___x_5990_ = lean_box(v___x_5989_);
v___x_5991_ = lean_st_ref_put(v_finished_5980_, v___x_5990_);
lean_dec(v_finished_5980_);
v___x_5992_ = lean_box(v___y_5988_);
v___x_5993_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5993_, 0, v___x_5992_);
v___x_5994_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5994_, 0, v___x_5993_);
v___x_5995_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5985_, v___x_5982_, v___x_5994_, v___f_5984_);
return v___x_5995_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0___boxed(lean_object* v_w_5998_, lean_object* v_lose_5999_, lean_object* v___y_6000_, lean_object* v___y_6001_){
_start:
{
lean_object* v_res_6002_; 
v_res_6002_ = l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0(v_w_5998_, v_lose_5999_, v___y_6000_);
lean_dec(v___y_6000_);
return v_res_6002_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__1(lean_object* v_w_6003_, lean_object* v_lose_6004_, lean_object* v___y_6005_){
_start:
{
lean_object* v_finished_6007_; lean_object* v_promise_6008_; uint8_t v___x_6009_; lean_object* v___x_6010_; lean_object* v___f_6011_; lean_object* v___x_6012_; uint8_t v___x_6013_; lean_object* v___x_6014_; uint8_t v___y_6016_; uint8_t v___x_6023_; 
v_finished_6007_ = lean_ctor_get(v_w_6003_, 0);
lean_inc(v_finished_6007_);
v_promise_6008_ = lean_ctor_get(v_w_6003_, 1);
lean_inc(v_promise_6008_);
lean_dec_ref(v_w_6003_);
v___x_6009_ = 1;
v___x_6010_ = lean_box(v___x_6009_);
lean_inc(v___y_6005_);
v___f_6011_ = lean_alloc_closure((void*)(l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0___lam__0___boxed), 6, 4);
lean_closure_set(v___f_6011_, 0, v_lose_6004_);
lean_closure_set(v___f_6011_, 1, v___y_6005_);
lean_closure_set(v___f_6011_, 2, v___x_6010_);
lean_closure_set(v___f_6011_, 3, v_promise_6008_);
v___x_6012_ = lean_unsigned_to_nat(0u);
v___x_6013_ = 0;
v___x_6014_ = lean_st_ref_take(v_finished_6007_);
v___x_6023_ = lean_unbox(v___x_6014_);
lean_dec(v___x_6014_);
if (v___x_6023_ == 0)
{
v___y_6016_ = v___x_6009_;
goto v___jp_6015_;
}
else
{
v___y_6016_ = v___x_6013_;
goto v___jp_6015_;
}
v___jp_6015_:
{
lean_object* v___x_6017_; lean_object* v___x_6018_; lean_object* v___x_6019_; lean_object* v___x_6020_; lean_object* v___x_6021_; lean_object* v___x_6022_; 
v___x_6017_ = lean_box(v___x_6009_);
v___x_6018_ = lean_st_ref_put(v_finished_6007_, v___x_6017_);
lean_dec(v_finished_6007_);
v___x_6019_ = lean_box(v___y_6016_);
v___x_6020_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6020_, 0, v___x_6019_);
v___x_6021_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6021_, 0, v___x_6020_);
v___x_6022_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6012_, v___x_6013_, v___x_6021_, v___f_6011_);
return v___x_6022_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__1___boxed(lean_object* v_w_6024_, lean_object* v_lose_6025_, lean_object* v___y_6026_, lean_object* v___y_6027_){
_start:
{
lean_object* v_res_6028_; 
v_res_6028_ = l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__1(v_w_6024_, v_lose_6025_, v___y_6026_);
lean_dec(v___y_6026_);
return v_res_6028_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__0(lean_object* v_x_6045_){
_start:
{
if (lean_ptr_tag(v_x_6045_) == 0)
{
lean_object* v_a_6047_; lean_object* v___x_6049_; uint8_t v_isShared_6050_; uint8_t v_isSharedCheck_6055_; 
v_a_6047_ = lean_ctor_get(v_x_6045_, 0);
v_isSharedCheck_6055_ = !lean_is_exclusive(v_x_6045_);
if (v_isSharedCheck_6055_ == 0)
{
v___x_6049_ = v_x_6045_;
v_isShared_6050_ = v_isSharedCheck_6055_;
goto v_resetjp_6048_;
}
else
{
lean_inc(v_a_6047_);
lean_dec(v_x_6045_);
v___x_6049_ = lean_box(0);
v_isShared_6050_ = v_isSharedCheck_6055_;
goto v_resetjp_6048_;
}
v_resetjp_6048_:
{
lean_object* v___x_6052_; 
if (v_isShared_6050_ == 0)
{
v___x_6052_ = v___x_6049_;
goto v_reusejp_6051_;
}
else
{
lean_object* v_reuseFailAlloc_6054_; 
v_reuseFailAlloc_6054_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6054_, 0, v_a_6047_);
v___x_6052_ = v_reuseFailAlloc_6054_;
goto v_reusejp_6051_;
}
v_reusejp_6051_:
{
lean_object* v___x_6053_; 
v___x_6053_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6053_, 0, v___x_6052_);
return v___x_6053_;
}
}
}
else
{
lean_object* v_a_6056_; lean_object* v_pendingConsumer_6057_; 
v_a_6056_ = lean_ctor_get(v_x_6045_, 0);
lean_inc(v_a_6056_);
lean_dec_ref_known(v_x_6045_, 1);
v_pendingConsumer_6057_ = lean_ctor_get(v_a_6056_, 1);
if (!lean_is_scalar(v_pendingConsumer_6057_))
{
lean_object* v___x_6061_; 
lean_dec(v_a_6056_);
v___x_6061_ = ((lean_object*)(l_Std_Http_Body_Stream_interestSelector___lam__0___closed__6));
return v___x_6061_;
}
else
{
lean_object* v_ended_6058_; 
v_ended_6058_ = lean_ctor_get(v_a_6056_, 4);
lean_inc(v_ended_6058_);
lean_dec(v_a_6056_);
if (!lean_is_scalar(v_ended_6058_))
{
lean_object* v___x_6060_; 
lean_dec_ref_known(v_ended_6058_, 1);
v___x_6060_ = ((lean_object*)(l_Std_Http_Body_Stream_interestSelector___lam__0___closed__3));
return v___x_6060_;
}
else
{
lean_object* v___x_6059_; 
v___x_6059_ = ((lean_object*)(l_Std_Http_Body_Stream_interestSelector___lam__0___closed__0));
return v___x_6059_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__0___boxed(lean_object* v_x_6062_, lean_object* v___y_6063_){
_start:
{
lean_object* v_res_6064_; 
v_res_6064_ = l_Std_Http_Body_Stream_interestSelector___lam__0(v_x_6062_);
return v_res_6064_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__3(lean_object* v_waiter_6072_, lean_object* v___y_6073_, lean_object* v_x_6074_){
_start:
{
if (lean_ptr_tag(v_x_6074_) == 0)
{
lean_object* v_a_6076_; lean_object* v___x_6078_; uint8_t v_isShared_6079_; uint8_t v_isSharedCheck_6084_; 
lean_dec_ref(v_waiter_6072_);
v_a_6076_ = lean_ctor_get(v_x_6074_, 0);
v_isSharedCheck_6084_ = !lean_is_exclusive(v_x_6074_);
if (v_isSharedCheck_6084_ == 0)
{
v___x_6078_ = v_x_6074_;
v_isShared_6079_ = v_isSharedCheck_6084_;
goto v_resetjp_6077_;
}
else
{
lean_inc(v_a_6076_);
lean_dec(v_x_6074_);
v___x_6078_ = lean_box(0);
v_isShared_6079_ = v_isSharedCheck_6084_;
goto v_resetjp_6077_;
}
v_resetjp_6077_:
{
lean_object* v___x_6081_; 
if (v_isShared_6079_ == 0)
{
v___x_6081_ = v___x_6078_;
goto v_reusejp_6080_;
}
else
{
lean_object* v_reuseFailAlloc_6083_; 
v_reuseFailAlloc_6083_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6083_, 0, v_a_6076_);
v___x_6081_ = v_reuseFailAlloc_6083_;
goto v_reusejp_6080_;
}
v_reusejp_6080_:
{
lean_object* v___x_6082_; 
v___x_6082_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6082_, 0, v___x_6081_);
return v___x_6082_;
}
}
}
else
{
lean_object* v_a_6085_; lean_object* v_pendingConsumer_6086_; 
v_a_6085_ = lean_ctor_get(v_x_6074_, 0);
lean_inc(v_a_6085_);
lean_dec_ref_known(v_x_6074_, 1);
v_pendingConsumer_6086_ = lean_ctor_get(v_a_6085_, 1);
lean_inc(v_pendingConsumer_6086_);
if (!lean_is_scalar(v_pendingConsumer_6086_))
{
lean_object* v___f_6110_; lean_object* v___x_6111_; 
lean_dec_ref_known(v_pendingConsumer_6086_, 1);
lean_dec(v_a_6085_);
v___f_6110_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6___closed__0));
v___x_6111_ = l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__1(v_waiter_6072_, v___f_6110_, v___y_6073_);
return v___x_6111_;
}
else
{
lean_object* v_ended_6087_; 
v_ended_6087_ = lean_ctor_get(v_a_6085_, 4);
lean_inc(v_ended_6087_);
if (!lean_is_scalar(v_ended_6087_))
{
lean_object* v___f_6108_; lean_object* v___x_6109_; 
lean_dec_ref_known(v_ended_6087_, 1);
lean_dec(v_a_6085_);
v___f_6108_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6___closed__0));
v___x_6109_ = l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0(v_waiter_6072_, v___f_6108_, v___y_6073_);
return v___x_6109_;
}
else
{
lean_object* v_interestWaiter_6088_; 
v_interestWaiter_6088_ = lean_ctor_get(v_a_6085_, 2);
if (!lean_is_scalar(v_interestWaiter_6088_))
{
lean_object* v___x_6107_; 
lean_dec(v_a_6085_);
lean_dec_ref(v_waiter_6072_);
v___x_6107_ = ((lean_object*)(l_Std_Http_Body_Stream_interestSelector___lam__3___closed__3));
return v___x_6107_;
}
else
{
lean_object* v_pendingProducer_6089_; lean_object* v_closedWaiter_6090_; lean_object* v_knownSize_6091_; lean_object* v_pendingIncomplete_6092_; uint8_t v_closeAfterProducer_6093_; lean_object* v___x_6095_; uint8_t v_isShared_6096_; uint8_t v_isSharedCheck_6103_; 
v_pendingProducer_6089_ = lean_ctor_get(v_a_6085_, 0);
v_closedWaiter_6090_ = lean_ctor_get(v_a_6085_, 3);
v_knownSize_6091_ = lean_ctor_get(v_a_6085_, 5);
v_pendingIncomplete_6092_ = lean_ctor_get(v_a_6085_, 6);
v_closeAfterProducer_6093_ = lean_ctor_get_uint8(v_a_6085_, sizeof(void*)*7);
v_isSharedCheck_6103_ = !lean_is_exclusive(v_a_6085_);
if (v_isSharedCheck_6103_ == 0)
{
lean_object* v_unused_6104_; lean_object* v_unused_6105_; lean_object* v_unused_6106_; 
v_unused_6104_ = lean_ctor_get(v_a_6085_, 4);
lean_dec(v_unused_6104_);
v_unused_6105_ = lean_ctor_get(v_a_6085_, 2);
lean_dec(v_unused_6105_);
v_unused_6106_ = lean_ctor_get(v_a_6085_, 1);
lean_dec(v_unused_6106_);
v___x_6095_ = v_a_6085_;
v_isShared_6096_ = v_isSharedCheck_6103_;
goto v_resetjp_6094_;
}
else
{
lean_inc(v_pendingIncomplete_6092_);
lean_inc(v_knownSize_6091_);
lean_inc(v_closedWaiter_6090_);
lean_inc(v_pendingProducer_6089_);
lean_dec(v_a_6085_);
v___x_6095_ = lean_box(0);
v_isShared_6096_ = v_isSharedCheck_6103_;
goto v_resetjp_6094_;
}
v_resetjp_6094_:
{
lean_object* v___x_6097_; lean_object* v___x_6099_; 
v___x_6097_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6097_, 0, v_waiter_6072_);
if (v_isShared_6096_ == 0)
{
lean_ctor_set(v___x_6095_, 2, v___x_6097_);
v___x_6099_ = v___x_6095_;
goto v_reusejp_6098_;
}
else
{
lean_object* v_reuseFailAlloc_6102_; 
v_reuseFailAlloc_6102_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_6102_, 0, v_pendingProducer_6089_);
lean_ctor_set(v_reuseFailAlloc_6102_, 1, v_pendingConsumer_6086_);
lean_ctor_set(v_reuseFailAlloc_6102_, 2, v___x_6097_);
lean_ctor_set(v_reuseFailAlloc_6102_, 3, v_closedWaiter_6090_);
lean_ctor_set(v_reuseFailAlloc_6102_, 4, v_ended_6087_);
lean_ctor_set(v_reuseFailAlloc_6102_, 5, v_knownSize_6091_);
lean_ctor_set(v_reuseFailAlloc_6102_, 6, v_pendingIncomplete_6092_);
lean_ctor_set_uint8(v_reuseFailAlloc_6102_, sizeof(void*)*7, v_closeAfterProducer_6093_);
v___x_6099_ = v_reuseFailAlloc_6102_;
goto v_reusejp_6098_;
}
v_reusejp_6098_:
{
lean_object* v___x_6100_; lean_object* v___x_6101_; 
v___x_6100_ = lean_st_ref_swap(v___y_6073_, v___x_6099_);
lean_dec(v___x_6100_);
v___x_6101_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_6101_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__3___boxed(lean_object* v_waiter_6112_, lean_object* v___y_6113_, lean_object* v_x_6114_, lean_object* v___y_6115_){
_start:
{
lean_object* v_res_6116_; 
v_res_6116_ = l_Std_Http_Body_Stream_interestSelector___lam__3(v_waiter_6112_, v___y_6113_, v_x_6114_);
lean_dec(v___y_6113_);
return v_res_6116_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__1(lean_object* v___y_6117_, lean_object* v___f_6118_, lean_object* v_x_6119_){
_start:
{
if (lean_ptr_tag(v_x_6119_) == 0)
{
lean_object* v___x_6121_; 
lean_dec_ref(v___f_6118_);
v___x_6121_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6121_, 0, v_x_6119_);
return v___x_6121_;
}
else
{
lean_object* v___x_6123_; uint8_t v_isShared_6124_; uint8_t v_isSharedCheck_6133_; 
v_isSharedCheck_6133_ = !lean_is_exclusive(v_x_6119_);
if (v_isSharedCheck_6133_ == 0)
{
lean_object* v_unused_6134_; 
v_unused_6134_ = lean_ctor_get(v_x_6119_, 0);
lean_dec(v_unused_6134_);
v___x_6123_ = v_x_6119_;
v_isShared_6124_ = v_isSharedCheck_6133_;
goto v_resetjp_6122_;
}
else
{
lean_dec(v_x_6119_);
v___x_6123_ = lean_box(0);
v_isShared_6124_ = v_isSharedCheck_6133_;
goto v_resetjp_6122_;
}
v_resetjp_6122_:
{
lean_object* v___x_6125_; uint8_t v___x_6126_; lean_object* v___x_6127_; lean_object* v___x_6129_; 
v___x_6125_ = lean_unsigned_to_nat(0u);
v___x_6126_ = 0;
v___x_6127_ = lean_st_ref_get(v___y_6117_);
if (v_isShared_6124_ == 0)
{
lean_ctor_set(v___x_6123_, 0, v___x_6127_);
v___x_6129_ = v___x_6123_;
goto v_reusejp_6128_;
}
else
{
lean_object* v_reuseFailAlloc_6132_; 
v_reuseFailAlloc_6132_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6132_, 0, v___x_6127_);
v___x_6129_ = v_reuseFailAlloc_6132_;
goto v_reusejp_6128_;
}
v_reusejp_6128_:
{
lean_object* v___x_6130_; lean_object* v___x_6131_; 
v___x_6130_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6130_, 0, v___x_6129_);
v___x_6131_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6125_, v___x_6126_, v___x_6130_, v___f_6118_);
return v___x_6131_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__1___boxed(lean_object* v___y_6135_, lean_object* v___f_6136_, lean_object* v_x_6137_, lean_object* v___y_6138_){
_start:
{
lean_object* v_res_6139_; 
v_res_6139_ = l_Std_Http_Body_Stream_interestSelector___lam__1(v___y_6135_, v___f_6136_, v_x_6137_);
lean_dec(v___y_6135_);
return v_res_6139_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__2(lean_object* v_waiter_6140_, lean_object* v___y_6141_){
_start:
{
lean_object* v___f_6143_; lean_object* v___f_6144_; lean_object* v___x_6145_; uint8_t v___x_6146_; lean_object* v___x_6147_; lean_object* v___x_6148_; 
lean_inc_n(v___y_6141_, 2);
v___f_6143_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_interestSelector___lam__3___boxed), 4, 2);
lean_closure_set(v___f_6143_, 0, v_waiter_6140_);
lean_closure_set(v___f_6143_, 1, v___y_6141_);
v___f_6144_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_interestSelector___lam__1___boxed), 4, 2);
lean_closure_set(v___f_6144_, 0, v___y_6141_);
lean_closure_set(v___f_6144_, 1, v___f_6143_);
v___x_6145_ = lean_unsigned_to_nat(0u);
v___x_6146_ = 0;
v___x_6147_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_6141_);
v___x_6148_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6145_, v___x_6146_, v___x_6147_, v___f_6144_);
return v___x_6148_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__2___boxed(lean_object* v_waiter_6149_, lean_object* v___y_6150_, lean_object* v___y_6151_){
_start:
{
lean_object* v_res_6152_; 
v_res_6152_ = l_Std_Http_Body_Stream_interestSelector___lam__2(v_waiter_6149_, v___y_6150_);
lean_dec(v___y_6150_);
return v_res_6152_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__4(lean_object* v_stream_6153_, lean_object* v_waiter_6154_){
_start:
{
lean_object* v___f_6156_; lean_object* v___x_6157_; 
v___f_6156_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_interestSelector___lam__2___boxed), 3, 1);
lean_closure_set(v___f_6156_, 0, v_waiter_6154_);
v___x_6157_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_6153_, v___f_6156_);
return v___x_6157_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__4___boxed(lean_object* v_stream_6158_, lean_object* v_waiter_6159_, lean_object* v___y_6160_){
_start:
{
lean_object* v_res_6161_; 
v_res_6161_ = l_Std_Http_Body_Stream_interestSelector___lam__4(v_stream_6158_, v_waiter_6159_);
return v_res_6161_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__5(lean_object* v___y_6162_, lean_object* v___f_6163_, lean_object* v_x_6164_){
_start:
{
if (lean_ptr_tag(v_x_6164_) == 0)
{
lean_object* v_a_6166_; lean_object* v___x_6168_; uint8_t v_isShared_6169_; uint8_t v_isSharedCheck_6174_; 
lean_dec_ref(v___f_6163_);
v_a_6166_ = lean_ctor_get(v_x_6164_, 0);
v_isSharedCheck_6174_ = !lean_is_exclusive(v_x_6164_);
if (v_isSharedCheck_6174_ == 0)
{
v___x_6168_ = v_x_6164_;
v_isShared_6169_ = v_isSharedCheck_6174_;
goto v_resetjp_6167_;
}
else
{
lean_inc(v_a_6166_);
lean_dec(v_x_6164_);
v___x_6168_ = lean_box(0);
v_isShared_6169_ = v_isSharedCheck_6174_;
goto v_resetjp_6167_;
}
v_resetjp_6167_:
{
lean_object* v___x_6171_; 
if (v_isShared_6169_ == 0)
{
v___x_6171_ = v___x_6168_;
goto v_reusejp_6170_;
}
else
{
lean_object* v_reuseFailAlloc_6173_; 
v_reuseFailAlloc_6173_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6173_, 0, v_a_6166_);
v___x_6171_ = v_reuseFailAlloc_6173_;
goto v_reusejp_6170_;
}
v_reusejp_6170_:
{
lean_object* v___x_6172_; 
v___x_6172_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6172_, 0, v___x_6171_);
return v___x_6172_;
}
}
}
else
{
lean_object* v___x_6176_; uint8_t v_isShared_6177_; uint8_t v_isSharedCheck_6186_; 
v_isSharedCheck_6186_ = !lean_is_exclusive(v_x_6164_);
if (v_isSharedCheck_6186_ == 0)
{
lean_object* v_unused_6187_; 
v_unused_6187_ = lean_ctor_get(v_x_6164_, 0);
lean_dec(v_unused_6187_);
v___x_6176_ = v_x_6164_;
v_isShared_6177_ = v_isSharedCheck_6186_;
goto v_resetjp_6175_;
}
else
{
lean_dec(v_x_6164_);
v___x_6176_ = lean_box(0);
v_isShared_6177_ = v_isSharedCheck_6186_;
goto v_resetjp_6175_;
}
v_resetjp_6175_:
{
lean_object* v___x_6178_; uint8_t v___x_6179_; lean_object* v___x_6180_; lean_object* v___x_6182_; 
v___x_6178_ = lean_unsigned_to_nat(0u);
v___x_6179_ = 0;
v___x_6180_ = lean_st_ref_get(v___y_6162_);
if (v_isShared_6177_ == 0)
{
lean_ctor_set(v___x_6176_, 0, v___x_6180_);
v___x_6182_ = v___x_6176_;
goto v_reusejp_6181_;
}
else
{
lean_object* v_reuseFailAlloc_6185_; 
v_reuseFailAlloc_6185_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6185_, 0, v___x_6180_);
v___x_6182_ = v_reuseFailAlloc_6185_;
goto v_reusejp_6181_;
}
v_reusejp_6181_:
{
lean_object* v___x_6183_; lean_object* v___x_6184_; 
v___x_6183_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6183_, 0, v___x_6182_);
v___x_6184_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6178_, v___x_6179_, v___x_6183_, v___f_6163_);
return v___x_6184_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__5___boxed(lean_object* v___y_6188_, lean_object* v___f_6189_, lean_object* v_x_6190_, lean_object* v___y_6191_){
_start:
{
lean_object* v_res_6192_; 
v_res_6192_ = l_Std_Http_Body_Stream_interestSelector___lam__5(v___y_6188_, v___f_6189_, v_x_6190_);
lean_dec(v___y_6188_);
return v_res_6192_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__6(lean_object* v___f_6193_, lean_object* v___y_6194_){
_start:
{
lean_object* v___f_6196_; lean_object* v___x_6197_; uint8_t v___x_6198_; lean_object* v___x_6199_; lean_object* v___x_6200_; 
lean_inc(v___y_6194_);
v___f_6196_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_interestSelector___lam__5___boxed), 4, 2);
lean_closure_set(v___f_6196_, 0, v___y_6194_);
lean_closure_set(v___f_6196_, 1, v___f_6193_);
v___x_6197_ = lean_unsigned_to_nat(0u);
v___x_6198_ = 0;
v___x_6199_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_6194_);
v___x_6200_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6197_, v___x_6198_, v___x_6199_, v___f_6196_);
return v___x_6200_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__6___boxed(lean_object* v___f_6201_, lean_object* v___y_6202_, lean_object* v___y_6203_){
_start:
{
lean_object* v_res_6204_; 
v_res_6204_ = l_Std_Http_Body_Stream_interestSelector___lam__6(v___f_6201_, v___y_6202_);
lean_dec(v___y_6202_);
return v_res_6204_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector(lean_object* v_stream_6208_){
_start:
{
lean_object* v___f_6209_; lean_object* v___f_6210_; lean_object* v___f_6211_; lean_object* v___x_6212_; lean_object* v___x_6213_; lean_object* v___x_6214_; 
v___f_6209_ = ((lean_object*)(l_Std_Http_Body_Stream_recvSelector___closed__0));
lean_inc_ref_n(v_stream_6208_, 2);
v___f_6210_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_interestSelector___lam__4___boxed), 3, 1);
lean_closure_set(v___f_6210_, 0, v_stream_6208_);
v___f_6211_ = ((lean_object*)(l_Std_Http_Body_Stream_interestSelector___closed__1));
v___x_6212_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___boxed), 5, 4);
lean_closure_set(v___x_6212_, 0, lean_box(0));
lean_closure_set(v___x_6212_, 1, lean_box(0));
lean_closure_set(v___x_6212_, 2, v_stream_6208_);
lean_closure_set(v___x_6212_, 3, v___f_6211_);
v___x_6213_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___boxed), 5, 4);
lean_closure_set(v___x_6213_, 0, lean_box(0));
lean_closure_set(v___x_6213_, 1, lean_box(0));
lean_closure_set(v___x_6213_, 2, v_stream_6208_);
lean_closure_set(v___x_6213_, 3, v___f_6209_);
v___x_6214_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6214_, 0, v___x_6212_);
lean_ctor_set(v___x_6214_, 1, v___f_6210_);
lean_ctor_set(v___x_6214_, 2, v___x_6213_);
return v___x_6214_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__1(lean_object* v_waiter_6222_, lean_object* v___y_6223_, lean_object* v_x_6224_){
_start:
{
if (lean_ptr_tag(v_x_6224_) == 0)
{
lean_object* v_a_6226_; lean_object* v___x_6228_; uint8_t v_isShared_6229_; uint8_t v_isSharedCheck_6234_; 
lean_dec_ref(v_waiter_6222_);
v_a_6226_ = lean_ctor_get(v_x_6224_, 0);
v_isSharedCheck_6234_ = !lean_is_exclusive(v_x_6224_);
if (v_isSharedCheck_6234_ == 0)
{
v___x_6228_ = v_x_6224_;
v_isShared_6229_ = v_isSharedCheck_6234_;
goto v_resetjp_6227_;
}
else
{
lean_inc(v_a_6226_);
lean_dec(v_x_6224_);
v___x_6228_ = lean_box(0);
v_isShared_6229_ = v_isSharedCheck_6234_;
goto v_resetjp_6227_;
}
v_resetjp_6227_:
{
lean_object* v___x_6231_; 
if (v_isShared_6229_ == 0)
{
v___x_6231_ = v___x_6228_;
goto v_reusejp_6230_;
}
else
{
lean_object* v_reuseFailAlloc_6233_; 
v_reuseFailAlloc_6233_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6233_, 0, v_a_6226_);
v___x_6231_ = v_reuseFailAlloc_6233_;
goto v_reusejp_6230_;
}
v_reusejp_6230_:
{
lean_object* v___x_6232_; 
v___x_6232_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6232_, 0, v___x_6231_);
return v___x_6232_;
}
}
}
else
{
lean_object* v_a_6235_; lean_object* v_ended_6236_; 
v_a_6235_ = lean_ctor_get(v_x_6224_, 0);
lean_inc(v_a_6235_);
lean_dec_ref_known(v_x_6224_, 1);
v_ended_6236_ = lean_ctor_get(v_a_6235_, 4);
lean_inc(v_ended_6236_);
if (!lean_is_scalar(v_ended_6236_))
{
lean_object* v___f_6257_; lean_object* v___x_6258_; 
lean_dec_ref_known(v_ended_6236_, 1);
lean_dec(v_a_6235_);
v___f_6257_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6___closed__0));
v___x_6258_ = l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4(v_waiter_6222_, v___f_6257_, v___y_6223_);
return v___x_6258_;
}
else
{
lean_object* v_closedWaiter_6237_; 
v_closedWaiter_6237_ = lean_ctor_get(v_a_6235_, 3);
if (!lean_is_scalar(v_closedWaiter_6237_))
{
lean_object* v___x_6256_; 
lean_dec(v_a_6235_);
lean_dec_ref(v_waiter_6222_);
v___x_6256_ = ((lean_object*)(l_Std_Http_Body_Stream_closedSelector___lam__1___closed__3));
return v___x_6256_;
}
else
{
lean_object* v_pendingProducer_6238_; lean_object* v_pendingConsumer_6239_; lean_object* v_interestWaiter_6240_; lean_object* v_knownSize_6241_; lean_object* v_pendingIncomplete_6242_; uint8_t v_closeAfterProducer_6243_; lean_object* v___x_6245_; uint8_t v_isShared_6246_; uint8_t v_isSharedCheck_6253_; 
v_pendingProducer_6238_ = lean_ctor_get(v_a_6235_, 0);
v_pendingConsumer_6239_ = lean_ctor_get(v_a_6235_, 1);
v_interestWaiter_6240_ = lean_ctor_get(v_a_6235_, 2);
v_knownSize_6241_ = lean_ctor_get(v_a_6235_, 5);
v_pendingIncomplete_6242_ = lean_ctor_get(v_a_6235_, 6);
v_closeAfterProducer_6243_ = lean_ctor_get_uint8(v_a_6235_, sizeof(void*)*7);
v_isSharedCheck_6253_ = !lean_is_exclusive(v_a_6235_);
if (v_isSharedCheck_6253_ == 0)
{
lean_object* v_unused_6254_; lean_object* v_unused_6255_; 
v_unused_6254_ = lean_ctor_get(v_a_6235_, 4);
lean_dec(v_unused_6254_);
v_unused_6255_ = lean_ctor_get(v_a_6235_, 3);
lean_dec(v_unused_6255_);
v___x_6245_ = v_a_6235_;
v_isShared_6246_ = v_isSharedCheck_6253_;
goto v_resetjp_6244_;
}
else
{
lean_inc(v_pendingIncomplete_6242_);
lean_inc(v_knownSize_6241_);
lean_inc(v_interestWaiter_6240_);
lean_inc(v_pendingConsumer_6239_);
lean_inc(v_pendingProducer_6238_);
lean_dec(v_a_6235_);
v___x_6245_ = lean_box(0);
v_isShared_6246_ = v_isSharedCheck_6253_;
goto v_resetjp_6244_;
}
v_resetjp_6244_:
{
lean_object* v___x_6247_; lean_object* v___x_6249_; 
v___x_6247_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6247_, 0, v_waiter_6222_);
if (v_isShared_6246_ == 0)
{
lean_ctor_set(v___x_6245_, 3, v___x_6247_);
v___x_6249_ = v___x_6245_;
goto v_reusejp_6248_;
}
else
{
lean_object* v_reuseFailAlloc_6252_; 
v_reuseFailAlloc_6252_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_6252_, 0, v_pendingProducer_6238_);
lean_ctor_set(v_reuseFailAlloc_6252_, 1, v_pendingConsumer_6239_);
lean_ctor_set(v_reuseFailAlloc_6252_, 2, v_interestWaiter_6240_);
lean_ctor_set(v_reuseFailAlloc_6252_, 3, v___x_6247_);
lean_ctor_set(v_reuseFailAlloc_6252_, 4, v_ended_6236_);
lean_ctor_set(v_reuseFailAlloc_6252_, 5, v_knownSize_6241_);
lean_ctor_set(v_reuseFailAlloc_6252_, 6, v_pendingIncomplete_6242_);
lean_ctor_set_uint8(v_reuseFailAlloc_6252_, sizeof(void*)*7, v_closeAfterProducer_6243_);
v___x_6249_ = v_reuseFailAlloc_6252_;
goto v_reusejp_6248_;
}
v_reusejp_6248_:
{
lean_object* v___x_6250_; lean_object* v___x_6251_; 
v___x_6250_ = lean_st_ref_swap(v___y_6223_, v___x_6249_);
lean_dec(v___x_6250_);
v___x_6251_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_6251_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__1___boxed(lean_object* v_waiter_6259_, lean_object* v___y_6260_, lean_object* v_x_6261_, lean_object* v___y_6262_){
_start:
{
lean_object* v_res_6263_; 
v_res_6263_ = l_Std_Http_Body_Stream_closedSelector___lam__1(v_waiter_6259_, v___y_6260_, v_x_6261_);
lean_dec(v___y_6260_);
return v_res_6263_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__2(lean_object* v_waiter_6264_, lean_object* v___y_6265_){
_start:
{
lean_object* v___f_6267_; lean_object* v___f_6268_; lean_object* v___x_6269_; uint8_t v___x_6270_; lean_object* v___x_6271_; lean_object* v___x_6272_; 
lean_inc_n(v___y_6265_, 2);
v___f_6267_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_closedSelector___lam__1___boxed), 4, 2);
lean_closure_set(v___f_6267_, 0, v_waiter_6264_);
lean_closure_set(v___f_6267_, 1, v___y_6265_);
v___f_6268_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_interestSelector___lam__1___boxed), 4, 2);
lean_closure_set(v___f_6268_, 0, v___y_6265_);
lean_closure_set(v___f_6268_, 1, v___f_6267_);
v___x_6269_ = lean_unsigned_to_nat(0u);
v___x_6270_ = 0;
v___x_6271_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_6265_);
v___x_6272_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6269_, v___x_6270_, v___x_6271_, v___f_6268_);
return v___x_6272_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__2___boxed(lean_object* v_waiter_6273_, lean_object* v___y_6274_, lean_object* v___y_6275_){
_start:
{
lean_object* v_res_6276_; 
v_res_6276_ = l_Std_Http_Body_Stream_closedSelector___lam__2(v_waiter_6273_, v___y_6274_);
lean_dec(v___y_6274_);
return v_res_6276_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__0(lean_object* v_stream_6277_, lean_object* v_waiter_6278_){
_start:
{
lean_object* v___f_6280_; lean_object* v___x_6281_; 
v___f_6280_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_closedSelector___lam__2___boxed), 3, 1);
lean_closure_set(v___f_6280_, 0, v_waiter_6278_);
v___x_6281_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_6277_, v___f_6280_);
return v___x_6281_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__0___boxed(lean_object* v_stream_6282_, lean_object* v_waiter_6283_, lean_object* v___y_6284_){
_start:
{
lean_object* v_res_6285_; 
v_res_6285_ = l_Std_Http_Body_Stream_closedSelector___lam__0(v_stream_6282_, v_waiter_6283_);
return v_res_6285_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__3(lean_object* v_x_6288_){
_start:
{
lean_object* v___y_6291_; 
if (lean_ptr_tag(v_x_6288_) == 0)
{
lean_object* v_a_6294_; lean_object* v___x_6296_; uint8_t v_isShared_6297_; uint8_t v_isSharedCheck_6302_; 
v_a_6294_ = lean_ctor_get(v_x_6288_, 0);
v_isSharedCheck_6302_ = !lean_is_exclusive(v_x_6288_);
if (v_isSharedCheck_6302_ == 0)
{
v___x_6296_ = v_x_6288_;
v_isShared_6297_ = v_isSharedCheck_6302_;
goto v_resetjp_6295_;
}
else
{
lean_inc(v_a_6294_);
lean_dec(v_x_6288_);
v___x_6296_ = lean_box(0);
v_isShared_6297_ = v_isSharedCheck_6302_;
goto v_resetjp_6295_;
}
v_resetjp_6295_:
{
lean_object* v___x_6299_; 
if (v_isShared_6297_ == 0)
{
v___x_6299_ = v___x_6296_;
goto v_reusejp_6298_;
}
else
{
lean_object* v_reuseFailAlloc_6301_; 
v_reuseFailAlloc_6301_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6301_, 0, v_a_6294_);
v___x_6299_ = v_reuseFailAlloc_6301_;
goto v_reusejp_6298_;
}
v_reusejp_6298_:
{
lean_object* v___x_6300_; 
v___x_6300_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6300_, 0, v___x_6299_);
return v___x_6300_;
}
}
}
else
{
lean_object* v_a_6303_; lean_object* v_ended_6304_; 
v_a_6303_ = lean_ctor_get(v_x_6288_, 0);
lean_inc(v_a_6303_);
lean_dec_ref_known(v_x_6288_, 1);
v_ended_6304_ = lean_ctor_get(v_a_6303_, 4);
lean_inc(v_ended_6304_);
lean_dec(v_a_6303_);
if (!lean_is_scalar(v_ended_6304_))
{
lean_object* v___x_6306_; 
lean_dec_ref_known(v_ended_6304_, 1);
v___x_6306_ = ((lean_object*)(l_Std_Http_Body_Stream_closedSelector___lam__3___closed__0));
v___y_6291_ = v___x_6306_;
goto v___jp_6290_;
}
else
{
lean_object* v___x_6305_; 
v___x_6305_ = lean_box(0);
v___y_6291_ = v___x_6305_;
goto v___jp_6290_;
}
}
v___jp_6290_:
{
lean_object* v___x_6292_; lean_object* v___x_6293_; 
lean_inc(v___y_6291_);
v___x_6292_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6292_, 0, v___y_6291_);
v___x_6293_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6293_, 0, v___x_6292_);
return v___x_6293_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__3___boxed(lean_object* v_x_6307_, lean_object* v___y_6308_){
_start:
{
lean_object* v_res_6309_; 
v_res_6309_ = l_Std_Http_Body_Stream_closedSelector___lam__3(v_x_6307_);
return v_res_6309_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__4(lean_object* v___f_6310_, lean_object* v___y_6311_){
_start:
{
lean_object* v___x_6313_; uint8_t v___x_6314_; lean_object* v___x_6315_; lean_object* v___x_6316_; lean_object* v___x_6317_; lean_object* v___x_6318_; 
v___x_6313_ = lean_unsigned_to_nat(0u);
v___x_6314_ = 0;
v___x_6315_ = lean_st_ref_get(v___y_6311_);
v___x_6316_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6316_, 0, v___x_6315_);
v___x_6317_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6317_, 0, v___x_6316_);
v___x_6318_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6313_, v___x_6314_, v___x_6317_, v___f_6310_);
return v___x_6318_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__4___boxed(lean_object* v___f_6319_, lean_object* v___y_6320_, lean_object* v___y_6321_){
_start:
{
lean_object* v_res_6322_; 
v_res_6322_ = l_Std_Http_Body_Stream_closedSelector___lam__4(v___f_6319_, v___y_6320_);
lean_dec(v___y_6320_);
return v_res_6322_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector(lean_object* v_stream_6326_){
_start:
{
lean_object* v___f_6327_; lean_object* v___f_6328_; lean_object* v___f_6329_; lean_object* v___x_6330_; lean_object* v___x_6331_; lean_object* v___x_6332_; 
lean_inc_ref_n(v_stream_6326_, 2);
v___f_6327_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_closedSelector___lam__0___boxed), 3, 1);
lean_closure_set(v___f_6327_, 0, v_stream_6326_);
v___f_6328_ = ((lean_object*)(l_Std_Http_Body_Stream_closedSelector___closed__1));
v___f_6329_ = ((lean_object*)(l_Std_Http_Body_Stream_recvSelector___closed__0));
v___x_6330_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___boxed), 5, 4);
lean_closure_set(v___x_6330_, 0, lean_box(0));
lean_closure_set(v___x_6330_, 1, lean_box(0));
lean_closure_set(v___x_6330_, 2, v_stream_6326_);
lean_closure_set(v___x_6330_, 3, v___f_6328_);
v___x_6331_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___boxed), 5, 4);
lean_closure_set(v___x_6331_, 0, lean_box(0));
lean_closure_set(v___x_6331_, 1, lean_box(0));
lean_closure_set(v___x_6331_, 2, v_stream_6326_);
lean_closure_set(v___x_6331_, 3, v___f_6329_);
v___x_6332_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6332_, 0, v___x_6330_);
lean_ctor_set(v___x_6332_, 1, v___f_6327_);
lean_ctor_set(v___x_6332_, 2, v___x_6331_);
return v___x_6332_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__0(lean_object* v_x_6333_, lean_object* v_x_6334_){
_start:
{
if (lean_ptr_tag(v_x_6334_) == 0)
{
lean_object* v_a_6336_; lean_object* v___x_6338_; uint8_t v_isShared_6339_; uint8_t v_isSharedCheck_6344_; 
lean_dec_ref(v_x_6333_);
v_a_6336_ = lean_ctor_get(v_x_6334_, 0);
v_isSharedCheck_6344_ = !lean_is_exclusive(v_x_6334_);
if (v_isSharedCheck_6344_ == 0)
{
v___x_6338_ = v_x_6334_;
v_isShared_6339_ = v_isSharedCheck_6344_;
goto v_resetjp_6337_;
}
else
{
lean_inc(v_a_6336_);
lean_dec(v_x_6334_);
v___x_6338_ = lean_box(0);
v_isShared_6339_ = v_isSharedCheck_6344_;
goto v_resetjp_6337_;
}
v_resetjp_6337_:
{
lean_object* v___x_6341_; 
if (v_isShared_6339_ == 0)
{
v___x_6341_ = v___x_6338_;
goto v_reusejp_6340_;
}
else
{
lean_object* v_reuseFailAlloc_6343_; 
v_reuseFailAlloc_6343_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6343_, 0, v_a_6336_);
v___x_6341_ = v_reuseFailAlloc_6343_;
goto v_reusejp_6340_;
}
v_reusejp_6340_:
{
lean_object* v___x_6342_; 
v___x_6342_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6342_, 0, v___x_6341_);
return v___x_6342_;
}
}
}
else
{
lean_object* v___x_6345_; 
lean_dec_ref_known(v_x_6334_, 1);
v___x_6345_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6345_, 0, v_x_6333_);
return v___x_6345_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__0___boxed(lean_object* v_x_6346_, lean_object* v_x_6347_, lean_object* v___y_6348_){
_start:
{
lean_object* v_res_6349_; 
v_res_6349_ = l_Std_Http_Body_stream___lam__0(v_x_6346_, v_x_6347_);
return v_res_6349_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__1(lean_object* v_a_6350_, lean_object* v_x_6351_){
_start:
{
if (lean_ptr_tag(v_x_6351_) == 0)
{
lean_object* v_a_6353_; lean_object* v___x_6354_; 
v_a_6353_ = lean_ctor_get(v_x_6351_, 0);
lean_inc(v_a_6353_);
lean_dec_ref_known(v_x_6351_, 1);
v___x_6354_ = l_Std_Http_Body_Stream_closeWithError(v_a_6350_, v_a_6353_);
return v___x_6354_;
}
else
{
lean_object* v___x_6355_; 
lean_dec_ref(v_a_6350_);
v___x_6355_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6355_, 0, v_x_6351_);
return v___x_6355_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__1___boxed(lean_object* v_a_6356_, lean_object* v_x_6357_, lean_object* v___y_6358_){
_start:
{
lean_object* v_res_6359_; 
v_res_6359_ = l_Std_Http_Body_stream___lam__1(v_a_6356_, v_x_6357_);
return v_res_6359_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__2(lean_object* v_a_6360_, lean_object* v_x_6361_){
_start:
{
if (lean_ptr_tag(v_x_6361_) == 0)
{
lean_object* v___x_6363_; 
lean_dec_ref(v_a_6360_);
v___x_6363_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6363_, 0, v_x_6361_);
return v___x_6363_;
}
else
{
lean_object* v___x_6364_; 
lean_dec_ref_known(v_x_6361_, 1);
v___x_6364_ = l_Std_Http_Body_Stream_close(v_a_6360_);
return v___x_6364_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__2___boxed(lean_object* v_a_6365_, lean_object* v_x_6366_, lean_object* v___y_6367_){
_start:
{
lean_object* v_res_6368_; 
v_res_6368_ = l_Std_Http_Body_stream___lam__2(v_a_6365_, v_x_6366_);
return v_res_6368_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__3(lean_object* v_gen_6369_, lean_object* v_a_6370_, lean_object* v___x_6371_, uint8_t v___x_6372_, lean_object* v___f_6373_, lean_object* v___f_6374_){
_start:
{
lean_object* v___x_6376_; lean_object* v___x_6377_; lean_object* v___x_6378_; 
v___x_6376_ = lean_apply_2(v_gen_6369_, v_a_6370_, lean_box(0));
lean_inc(v___x_6371_);
v___x_6377_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6371_, v___x_6372_, v___x_6376_, v___f_6373_);
v___x_6378_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6371_, v___x_6372_, v___x_6377_, v___f_6374_);
return v___x_6378_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__3___boxed(lean_object* v_gen_6379_, lean_object* v_a_6380_, lean_object* v___x_6381_, lean_object* v___x_6382_, lean_object* v___f_6383_, lean_object* v___f_6384_, lean_object* v___y_6385_){
_start:
{
uint8_t v___x_759__boxed_6386_; lean_object* v_res_6387_; 
v___x_759__boxed_6386_ = lean_unbox(v___x_6382_);
v_res_6387_ = l_Std_Http_Body_stream___lam__3(v_gen_6379_, v_a_6380_, v___x_6381_, v___x_759__boxed_6386_, v___f_6383_, v___f_6384_);
return v_res_6387_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__4(lean_object* v_gen_6388_, lean_object* v_a_6389_, lean_object* v___f_6390_, lean_object* v___f_6391_, lean_object* v___f_6392_, lean_object* v_x_6393_){
_start:
{
if (lean_ptr_tag(v_x_6393_) == 0)
{
lean_object* v_a_6395_; lean_object* v___x_6397_; uint8_t v_isShared_6398_; uint8_t v_isSharedCheck_6403_; 
lean_dec_ref(v___f_6392_);
lean_dec_ref(v___f_6391_);
lean_dec_ref(v___f_6390_);
lean_dec_ref(v_a_6389_);
lean_dec_ref(v_gen_6388_);
v_a_6395_ = lean_ctor_get(v_x_6393_, 0);
v_isSharedCheck_6403_ = !lean_is_exclusive(v_x_6393_);
if (v_isSharedCheck_6403_ == 0)
{
v___x_6397_ = v_x_6393_;
v_isShared_6398_ = v_isSharedCheck_6403_;
goto v_resetjp_6396_;
}
else
{
lean_inc(v_a_6395_);
lean_dec(v_x_6393_);
v___x_6397_ = lean_box(0);
v_isShared_6398_ = v_isSharedCheck_6403_;
goto v_resetjp_6396_;
}
v_resetjp_6396_:
{
lean_object* v___x_6400_; 
if (v_isShared_6398_ == 0)
{
v___x_6400_ = v___x_6397_;
goto v_reusejp_6399_;
}
else
{
lean_object* v_reuseFailAlloc_6402_; 
v_reuseFailAlloc_6402_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6402_, 0, v_a_6395_);
v___x_6400_ = v_reuseFailAlloc_6402_;
goto v_reusejp_6399_;
}
v_reusejp_6399_:
{
lean_object* v___x_6401_; 
v___x_6401_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6401_, 0, v___x_6400_);
return v___x_6401_;
}
}
}
else
{
lean_object* v___x_6404_; uint8_t v___x_6405_; lean_object* v___x_6406_; lean_object* v___f_6407_; lean_object* v___x_6408_; lean_object* v___x_6409_; lean_object* v___x_6410_; 
lean_dec_ref_known(v_x_6393_, 1);
v___x_6404_ = lean_unsigned_to_nat(0u);
v___x_6405_ = 0;
v___x_6406_ = lean_box(v___x_6405_);
v___f_6407_ = lean_alloc_closure((void*)(l_Std_Http_Body_stream___lam__3___boxed), 7, 6);
lean_closure_set(v___f_6407_, 0, v_gen_6388_);
lean_closure_set(v___f_6407_, 1, v_a_6389_);
lean_closure_set(v___f_6407_, 2, v___x_6404_);
lean_closure_set(v___f_6407_, 3, v___x_6406_);
lean_closure_set(v___f_6407_, 4, v___f_6390_);
lean_closure_set(v___f_6407_, 5, v___f_6391_);
v___x_6408_ = lean_io_as_task(v___f_6407_, v___x_6404_);
lean_dec_ref(v___x_6408_);
v___x_6409_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_6410_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6404_, v___x_6405_, v___x_6409_, v___f_6392_);
return v___x_6410_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__4___boxed(lean_object* v_gen_6411_, lean_object* v_a_6412_, lean_object* v___f_6413_, lean_object* v___f_6414_, lean_object* v___f_6415_, lean_object* v_x_6416_, lean_object* v___y_6417_){
_start:
{
lean_object* v_res_6418_; 
v_res_6418_ = l_Std_Http_Body_stream___lam__4(v_gen_6411_, v_a_6412_, v___f_6413_, v___f_6414_, v___f_6415_, v_x_6416_);
return v_res_6418_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__5(lean_object* v___x_6419_, lean_object* v___y_6420_){
_start:
{
lean_object* v___x_6422_; lean_object* v_pendingProducer_6423_; lean_object* v_pendingConsumer_6424_; lean_object* v_interestWaiter_6425_; lean_object* v_closedWaiter_6426_; lean_object* v_ended_6427_; lean_object* v_pendingIncomplete_6428_; uint8_t v_closeAfterProducer_6429_; lean_object* v___x_6431_; uint8_t v_isShared_6432_; uint8_t v_isSharedCheck_6438_; 
v___x_6422_ = lean_st_ref_take(v___y_6420_);
v_pendingProducer_6423_ = lean_ctor_get(v___x_6422_, 0);
v_pendingConsumer_6424_ = lean_ctor_get(v___x_6422_, 1);
v_interestWaiter_6425_ = lean_ctor_get(v___x_6422_, 2);
v_closedWaiter_6426_ = lean_ctor_get(v___x_6422_, 3);
v_ended_6427_ = lean_ctor_get(v___x_6422_, 4);
v_pendingIncomplete_6428_ = lean_ctor_get(v___x_6422_, 6);
v_closeAfterProducer_6429_ = lean_ctor_get_uint8(v___x_6422_, sizeof(void*)*7);
v_isSharedCheck_6438_ = !lean_is_exclusive(v___x_6422_);
if (v_isSharedCheck_6438_ == 0)
{
lean_object* v_unused_6439_; 
v_unused_6439_ = lean_ctor_get(v___x_6422_, 5);
lean_dec(v_unused_6439_);
v___x_6431_ = v___x_6422_;
v_isShared_6432_ = v_isSharedCheck_6438_;
goto v_resetjp_6430_;
}
else
{
lean_inc(v_pendingIncomplete_6428_);
lean_inc(v_ended_6427_);
lean_inc(v_closedWaiter_6426_);
lean_inc(v_interestWaiter_6425_);
lean_inc(v_pendingConsumer_6424_);
lean_inc(v_pendingProducer_6423_);
lean_dec(v___x_6422_);
v___x_6431_ = lean_box(0);
v_isShared_6432_ = v_isSharedCheck_6438_;
goto v_resetjp_6430_;
}
v_resetjp_6430_:
{
lean_object* v___x_6434_; 
if (v_isShared_6432_ == 0)
{
lean_ctor_set(v___x_6431_, 5, v___x_6419_);
v___x_6434_ = v___x_6431_;
goto v_reusejp_6433_;
}
else
{
lean_object* v_reuseFailAlloc_6437_; 
v_reuseFailAlloc_6437_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_6437_, 0, v_pendingProducer_6423_);
lean_ctor_set(v_reuseFailAlloc_6437_, 1, v_pendingConsumer_6424_);
lean_ctor_set(v_reuseFailAlloc_6437_, 2, v_interestWaiter_6425_);
lean_ctor_set(v_reuseFailAlloc_6437_, 3, v_closedWaiter_6426_);
lean_ctor_set(v_reuseFailAlloc_6437_, 4, v_ended_6427_);
lean_ctor_set(v_reuseFailAlloc_6437_, 5, v___x_6419_);
lean_ctor_set(v_reuseFailAlloc_6437_, 6, v_pendingIncomplete_6428_);
lean_ctor_set_uint8(v_reuseFailAlloc_6437_, sizeof(void*)*7, v_closeAfterProducer_6429_);
v___x_6434_ = v_reuseFailAlloc_6437_;
goto v_reusejp_6433_;
}
v_reusejp_6433_:
{
lean_object* v___x_6435_; lean_object* v___x_6436_; 
v___x_6435_ = lean_st_ref_put(v___y_6420_, v___x_6434_);
v___x_6436_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_6436_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__5___boxed(lean_object* v___x_6440_, lean_object* v___y_6441_, lean_object* v___y_6442_){
_start:
{
lean_object* v_res_6443_; 
v_res_6443_ = l_Std_Http_Body_stream___lam__5(v___x_6440_, v___y_6441_);
lean_dec(v___y_6441_);
return v_res_6443_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__6(lean_object* v_gen_6448_, lean_object* v_x_6449_){
_start:
{
if (lean_ptr_tag(v_x_6449_) == 0)
{
lean_object* v___x_6451_; 
lean_dec_ref(v_gen_6448_);
v___x_6451_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6451_, 0, v_x_6449_);
return v___x_6451_;
}
else
{
lean_object* v_a_6452_; lean_object* v___f_6453_; lean_object* v___f_6454_; lean_object* v___f_6455_; lean_object* v___f_6456_; lean_object* v___f_6457_; lean_object* v___x_6458_; uint8_t v___x_6459_; lean_object* v___x_6460_; lean_object* v___x_6461_; 
v_a_6452_ = lean_ctor_get(v_x_6449_, 0);
lean_inc_n(v_a_6452_, 4);
v___f_6453_ = lean_alloc_closure((void*)(l_Std_Http_Body_stream___lam__0___boxed), 3, 1);
lean_closure_set(v___f_6453_, 0, v_x_6449_);
v___f_6454_ = lean_alloc_closure((void*)(l_Std_Http_Body_stream___lam__1___boxed), 3, 1);
lean_closure_set(v___f_6454_, 0, v_a_6452_);
v___f_6455_ = lean_alloc_closure((void*)(l_Std_Http_Body_stream___lam__2___boxed), 3, 1);
lean_closure_set(v___f_6455_, 0, v_a_6452_);
v___f_6456_ = lean_alloc_closure((void*)(l_Std_Http_Body_stream___lam__4___boxed), 7, 5);
lean_closure_set(v___f_6456_, 0, v_gen_6448_);
lean_closure_set(v___f_6456_, 1, v_a_6452_);
lean_closure_set(v___f_6456_, 2, v___f_6455_);
lean_closure_set(v___f_6456_, 3, v___f_6454_);
lean_closure_set(v___f_6456_, 4, v___f_6453_);
v___f_6457_ = ((lean_object*)(l_Std_Http_Body_stream___lam__6___closed__1));
v___x_6458_ = lean_unsigned_to_nat(0u);
v___x_6459_ = 0;
v___x_6460_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_a_6452_, v___f_6457_);
v___x_6461_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6458_, v___x_6459_, v___x_6460_, v___f_6456_);
return v___x_6461_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__6___boxed(lean_object* v_gen_6462_, lean_object* v_x_6463_, lean_object* v___y_6464_){
_start:
{
lean_object* v_res_6465_; 
v_res_6465_ = l_Std_Http_Body_stream___lam__6(v_gen_6462_, v_x_6463_);
return v_res_6465_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream(lean_object* v_gen_6466_){
_start:
{
lean_object* v___f_6468_; lean_object* v___x_6469_; uint8_t v___x_6470_; lean_object* v___x_6471_; lean_object* v___x_6472_; 
v___f_6468_ = lean_alloc_closure((void*)(l_Std_Http_Body_stream___lam__6___boxed), 3, 1);
lean_closure_set(v___f_6468_, 0, v_gen_6466_);
v___x_6469_ = lean_unsigned_to_nat(0u);
v___x_6470_ = 0;
v___x_6471_ = l_Std_Http_Body_mkStream();
v___x_6472_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6469_, v___x_6470_, v___x_6471_, v___f_6468_);
return v___x_6472_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___boxed(lean_object* v_gen_6473_, lean_object* v_a_6474_){
_start:
{
lean_object* v_res_6475_; 
v_res_6475_ = l_Std_Http_Body_stream(v_gen_6473_);
return v_res_6475_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_fromBytes___lam__0(lean_object* v___x_6476_, lean_object* v_content_6477_, lean_object* v_s_6478_, lean_object* v_x_6479_){
_start:
{
if (lean_ptr_tag(v_x_6479_) == 0)
{
lean_object* v___x_6481_; 
lean_dec_ref(v_s_6478_);
lean_dec_ref(v_content_6477_);
v___x_6481_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6481_, 0, v_x_6479_);
return v___x_6481_;
}
else
{
lean_object* v___x_6482_; uint8_t v___x_6483_; 
lean_dec_ref_known(v_x_6479_, 1);
v___x_6482_ = lean_unsigned_to_nat(0u);
v___x_6483_ = lean_nat_dec_lt(v___x_6482_, v___x_6476_);
if (v___x_6483_ == 0)
{
lean_object* v___x_6484_; 
lean_dec_ref(v_s_6478_);
lean_dec_ref(v_content_6477_);
v___x_6484_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_6484_;
}
else
{
lean_object* v___x_6485_; uint8_t v___x_6486_; lean_object* v___x_6487_; 
v___x_6485_ = l_Std_Http_Chunk_ofByteArray(v_content_6477_);
v___x_6486_ = 0;
v___x_6487_ = l_Std_Http_Body_Stream_send(v_s_6478_, v___x_6485_, v___x_6486_);
return v___x_6487_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_fromBytes___lam__0___boxed(lean_object* v___x_6488_, lean_object* v_content_6489_, lean_object* v_s_6490_, lean_object* v_x_6491_, lean_object* v___y_6492_){
_start:
{
lean_object* v_res_6493_; 
v_res_6493_ = l_Std_Http_Body_fromBytes___lam__0(v___x_6488_, v_content_6489_, v_s_6490_, v_x_6491_);
lean_dec(v___x_6488_);
return v_res_6493_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_fromBytes___lam__2(lean_object* v_content_6494_, lean_object* v_s_6495_){
_start:
{
lean_object* v___x_6497_; lean_object* v___f_6498_; lean_object* v___x_6499_; lean_object* v___x_6500_; lean_object* v___f_6501_; lean_object* v___x_6502_; uint8_t v___x_6503_; lean_object* v___x_6504_; lean_object* v___x_6505_; 
v___x_6497_ = lean_byte_array_size(v_content_6494_);
lean_inc_ref(v_s_6495_);
v___f_6498_ = lean_alloc_closure((void*)(l_Std_Http_Body_fromBytes___lam__0___boxed), 5, 3);
lean_closure_set(v___f_6498_, 0, v___x_6497_);
lean_closure_set(v___f_6498_, 1, v_content_6494_);
lean_closure_set(v___f_6498_, 2, v_s_6495_);
v___x_6499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6499_, 0, v___x_6497_);
v___x_6500_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6500_, 0, v___x_6499_);
v___f_6501_ = lean_alloc_closure((void*)(l_Std_Http_Body_stream___lam__5___boxed), 3, 1);
lean_closure_set(v___f_6501_, 0, v___x_6500_);
v___x_6502_ = lean_unsigned_to_nat(0u);
v___x_6503_ = 0;
v___x_6504_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_s_6495_, v___f_6501_);
v___x_6505_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6502_, v___x_6503_, v___x_6504_, v___f_6498_);
return v___x_6505_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_fromBytes___lam__2___boxed(lean_object* v_content_6506_, lean_object* v_s_6507_, lean_object* v___y_6508_){
_start:
{
lean_object* v_res_6509_; 
v_res_6509_ = l_Std_Http_Body_fromBytes___lam__2(v_content_6506_, v_s_6507_);
return v_res_6509_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_fromBytes(lean_object* v_content_6510_){
_start:
{
lean_object* v___f_6512_; lean_object* v___x_6513_; 
v___f_6512_ = lean_alloc_closure((void*)(l_Std_Http_Body_fromBytes___lam__2___boxed), 3, 1);
lean_closure_set(v___f_6512_, 0, v_content_6510_);
v___x_6513_ = l_Std_Http_Body_stream(v___f_6512_);
return v___x_6513_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_fromBytes___boxed(lean_object* v_content_6514_, lean_object* v_a_6515_){
_start:
{
lean_object* v_res_6516_; 
v_res_6516_ = l_Std_Http_Body_fromBytes(v_content_6514_);
return v_res_6516_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_empty___lam__1(lean_object* v_a_6517_, lean_object* v___f_6518_, lean_object* v_x_6519_){
_start:
{
if (lean_ptr_tag(v_x_6519_) == 0)
{
lean_object* v_a_6521_; lean_object* v___x_6523_; uint8_t v_isShared_6524_; uint8_t v_isSharedCheck_6529_; 
lean_dec_ref(v___f_6518_);
lean_dec_ref(v_a_6517_);
v_a_6521_ = lean_ctor_get(v_x_6519_, 0);
v_isSharedCheck_6529_ = !lean_is_exclusive(v_x_6519_);
if (v_isSharedCheck_6529_ == 0)
{
v___x_6523_ = v_x_6519_;
v_isShared_6524_ = v_isSharedCheck_6529_;
goto v_resetjp_6522_;
}
else
{
lean_inc(v_a_6521_);
lean_dec(v_x_6519_);
v___x_6523_ = lean_box(0);
v_isShared_6524_ = v_isSharedCheck_6529_;
goto v_resetjp_6522_;
}
v_resetjp_6522_:
{
lean_object* v___x_6526_; 
if (v_isShared_6524_ == 0)
{
v___x_6526_ = v___x_6523_;
goto v_reusejp_6525_;
}
else
{
lean_object* v_reuseFailAlloc_6528_; 
v_reuseFailAlloc_6528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6528_, 0, v_a_6521_);
v___x_6526_ = v_reuseFailAlloc_6528_;
goto v_reusejp_6525_;
}
v_reusejp_6525_:
{
lean_object* v___x_6527_; 
v___x_6527_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6527_, 0, v___x_6526_);
return v___x_6527_;
}
}
}
else
{
lean_object* v___x_6530_; uint8_t v___x_6531_; lean_object* v___x_6532_; lean_object* v___x_6533_; 
lean_dec_ref_known(v_x_6519_, 1);
v___x_6530_ = lean_unsigned_to_nat(0u);
v___x_6531_ = 0;
v___x_6532_ = l_Std_Http_Body_Stream_close(v_a_6517_);
v___x_6533_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6530_, v___x_6531_, v___x_6532_, v___f_6518_);
return v___x_6533_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_empty___lam__1___boxed(lean_object* v_a_6534_, lean_object* v___f_6535_, lean_object* v_x_6536_, lean_object* v___y_6537_){
_start:
{
lean_object* v_res_6538_; 
v_res_6538_ = l_Std_Http_Body_empty___lam__1(v_a_6534_, v___f_6535_, v_x_6536_);
return v_res_6538_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_empty___lam__2(lean_object* v_x_6545_){
_start:
{
if (lean_ptr_tag(v_x_6545_) == 0)
{
lean_object* v___x_6547_; 
v___x_6547_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6547_, 0, v_x_6545_);
return v___x_6547_;
}
else
{
lean_object* v_a_6548_; lean_object* v___f_6549_; lean_object* v___f_6550_; lean_object* v___x_6551_; lean_object* v___f_6552_; uint8_t v___x_6553_; lean_object* v___x_6554_; lean_object* v___x_6555_; 
v_a_6548_ = lean_ctor_get(v_x_6545_, 0);
lean_inc_n(v_a_6548_, 2);
v___f_6549_ = lean_alloc_closure((void*)(l_Std_Http_Body_stream___lam__0___boxed), 3, 1);
lean_closure_set(v___f_6549_, 0, v_x_6545_);
v___f_6550_ = lean_alloc_closure((void*)(l_Std_Http_Body_empty___lam__1___boxed), 4, 2);
lean_closure_set(v___f_6550_, 0, v_a_6548_);
lean_closure_set(v___f_6550_, 1, v___f_6549_);
v___x_6551_ = lean_unsigned_to_nat(0u);
v___f_6552_ = ((lean_object*)(l_Std_Http_Body_empty___lam__2___closed__2));
v___x_6553_ = 0;
v___x_6554_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_a_6548_, v___f_6552_);
v___x_6555_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6551_, v___x_6553_, v___x_6554_, v___f_6550_);
return v___x_6555_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_empty___lam__2___boxed(lean_object* v_x_6556_, lean_object* v___y_6557_){
_start:
{
lean_object* v_res_6558_; 
v_res_6558_ = l_Std_Http_Body_empty___lam__2(v_x_6556_);
return v_res_6558_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_empty(){
_start:
{
lean_object* v___f_6561_; lean_object* v___x_6562_; uint8_t v___x_6563_; lean_object* v___x_6564_; lean_object* v___x_6565_; 
v___f_6561_ = ((lean_object*)(l_Std_Http_Body_empty___closed__0));
v___x_6562_ = lean_unsigned_to_nat(0u);
v___x_6563_ = 0;
v___x_6564_ = l_Std_Http_Body_mkStream();
v___x_6565_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6562_, v___x_6563_, v___x_6564_, v___f_6561_);
return v___x_6565_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_empty___boxed(lean_object* v_a_6566_){
_start:
{
lean_object* v_res_6567_; 
v_res_6567_ = l_Std_Http_Body_empty();
return v_res_6567_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_instCoeResponseStreamAny___lam__0(lean_object* v___x_6590_, lean_object* v_f_6591_){
_start:
{
lean_object* v_line_6592_; lean_object* v_body_6593_; lean_object* v_extensions_6594_; lean_object* v___x_6596_; uint8_t v_isShared_6597_; uint8_t v_isSharedCheck_6602_; 
v_line_6592_ = lean_ctor_get(v_f_6591_, 0);
v_body_6593_ = lean_ctor_get(v_f_6591_, 1);
v_extensions_6594_ = lean_ctor_get(v_f_6591_, 2);
v_isSharedCheck_6602_ = !lean_is_exclusive(v_f_6591_);
if (v_isSharedCheck_6602_ == 0)
{
v___x_6596_ = v_f_6591_;
v_isShared_6597_ = v_isSharedCheck_6602_;
goto v_resetjp_6595_;
}
else
{
lean_inc(v_extensions_6594_);
lean_inc(v_body_6593_);
lean_inc(v_line_6592_);
lean_dec(v_f_6591_);
v___x_6596_ = lean_box(0);
v_isShared_6597_ = v_isSharedCheck_6602_;
goto v_resetjp_6595_;
}
v_resetjp_6595_:
{
lean_object* v___x_6598_; lean_object* v___x_6600_; 
v___x_6598_ = l_Std_Http_Body_Any_ofBody___redArg(v___x_6590_, v_body_6593_);
if (v_isShared_6597_ == 0)
{
lean_ctor_set(v___x_6596_, 1, v___x_6598_);
v___x_6600_ = v___x_6596_;
goto v_reusejp_6599_;
}
else
{
lean_object* v_reuseFailAlloc_6601_; 
v_reuseFailAlloc_6601_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6601_, 0, v_line_6592_);
lean_ctor_set(v_reuseFailAlloc_6601_, 1, v___x_6598_);
lean_ctor_set(v_reuseFailAlloc_6601_, 2, v_extensions_6594_);
v___x_6600_ = v_reuseFailAlloc_6601_;
goto v_reusejp_6599_;
}
v_reusejp_6599_:
{
return v___x_6600_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___lam__0(lean_object* v___x_6606_, lean_object* v_x_6607_){
_start:
{
if (lean_ptr_tag(v_x_6607_) == 0)
{
lean_object* v_a_6609_; lean_object* v___x_6611_; uint8_t v_isShared_6612_; uint8_t v_isSharedCheck_6617_; 
lean_dec_ref(v___x_6606_);
v_a_6609_ = lean_ctor_get(v_x_6607_, 0);
v_isSharedCheck_6617_ = !lean_is_exclusive(v_x_6607_);
if (v_isSharedCheck_6617_ == 0)
{
v___x_6611_ = v_x_6607_;
v_isShared_6612_ = v_isSharedCheck_6617_;
goto v_resetjp_6610_;
}
else
{
lean_inc(v_a_6609_);
lean_dec(v_x_6607_);
v___x_6611_ = lean_box(0);
v_isShared_6612_ = v_isSharedCheck_6617_;
goto v_resetjp_6610_;
}
v_resetjp_6610_:
{
lean_object* v___x_6614_; 
if (v_isShared_6612_ == 0)
{
v___x_6614_ = v___x_6611_;
goto v_reusejp_6613_;
}
else
{
lean_object* v_reuseFailAlloc_6616_; 
v_reuseFailAlloc_6616_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6616_, 0, v_a_6609_);
v___x_6614_ = v_reuseFailAlloc_6616_;
goto v_reusejp_6613_;
}
v_reusejp_6613_:
{
lean_object* v___x_6615_; 
v___x_6615_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6615_, 0, v___x_6614_);
return v___x_6615_;
}
}
}
else
{
lean_object* v_a_6618_; lean_object* v___x_6620_; uint8_t v_isShared_6621_; uint8_t v_isSharedCheck_6637_; 
v_a_6618_ = lean_ctor_get(v_x_6607_, 0);
v_isSharedCheck_6637_ = !lean_is_exclusive(v_x_6607_);
if (v_isSharedCheck_6637_ == 0)
{
v___x_6620_ = v_x_6607_;
v_isShared_6621_ = v_isSharedCheck_6637_;
goto v_resetjp_6619_;
}
else
{
lean_inc(v_a_6618_);
lean_dec(v_x_6607_);
v___x_6620_ = lean_box(0);
v_isShared_6621_ = v_isSharedCheck_6637_;
goto v_resetjp_6619_;
}
v_resetjp_6619_:
{
lean_object* v_line_6622_; lean_object* v_body_6623_; lean_object* v_extensions_6624_; lean_object* v___x_6626_; uint8_t v_isShared_6627_; uint8_t v_isSharedCheck_6636_; 
v_line_6622_ = lean_ctor_get(v_a_6618_, 0);
v_body_6623_ = lean_ctor_get(v_a_6618_, 1);
v_extensions_6624_ = lean_ctor_get(v_a_6618_, 2);
v_isSharedCheck_6636_ = !lean_is_exclusive(v_a_6618_);
if (v_isSharedCheck_6636_ == 0)
{
v___x_6626_ = v_a_6618_;
v_isShared_6627_ = v_isSharedCheck_6636_;
goto v_resetjp_6625_;
}
else
{
lean_inc(v_extensions_6624_);
lean_inc(v_body_6623_);
lean_inc(v_line_6622_);
lean_dec(v_a_6618_);
v___x_6626_ = lean_box(0);
v_isShared_6627_ = v_isSharedCheck_6636_;
goto v_resetjp_6625_;
}
v_resetjp_6625_:
{
lean_object* v___x_6628_; lean_object* v___x_6630_; 
v___x_6628_ = l_Std_Http_Body_Any_ofBody___redArg(v___x_6606_, v_body_6623_);
if (v_isShared_6627_ == 0)
{
lean_ctor_set(v___x_6626_, 1, v___x_6628_);
v___x_6630_ = v___x_6626_;
goto v_reusejp_6629_;
}
else
{
lean_object* v_reuseFailAlloc_6635_; 
v_reuseFailAlloc_6635_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6635_, 0, v_line_6622_);
lean_ctor_set(v_reuseFailAlloc_6635_, 1, v___x_6628_);
lean_ctor_set(v_reuseFailAlloc_6635_, 2, v_extensions_6624_);
v___x_6630_ = v_reuseFailAlloc_6635_;
goto v_reusejp_6629_;
}
v_reusejp_6629_:
{
lean_object* v___x_6632_; 
if (v_isShared_6621_ == 0)
{
lean_ctor_set(v___x_6620_, 0, v___x_6630_);
v___x_6632_ = v___x_6620_;
goto v_reusejp_6631_;
}
else
{
lean_object* v_reuseFailAlloc_6634_; 
v_reuseFailAlloc_6634_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6634_, 0, v___x_6630_);
v___x_6632_ = v_reuseFailAlloc_6634_;
goto v_reusejp_6631_;
}
v_reusejp_6631_:
{
lean_object* v___x_6633_; 
v___x_6633_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6633_, 0, v___x_6632_);
return v___x_6633_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___lam__0___boxed(lean_object* v___x_6638_, lean_object* v_x_6639_, lean_object* v___y_6640_){
_start:
{
lean_object* v_res_6641_; 
v_res_6641_ = l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___lam__0(v___x_6638_, v_x_6639_);
return v_res_6641_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___lam__1(lean_object* v___f_6642_, lean_object* v_action_6643_, lean_object* v___y_6644_){
_start:
{
lean_object* v___x_6646_; uint8_t v___x_6647_; lean_object* v___x_6648_; lean_object* v___x_6649_; 
v___x_6646_ = lean_unsigned_to_nat(0u);
v___x_6647_ = 0;
lean_inc_ref(v___y_6644_);
v___x_6648_ = lean_apply_2(v_action_6643_, v___y_6644_, lean_box(0));
v___x_6649_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6646_, v___x_6647_, v___x_6648_, v___f_6642_);
return v___x_6649_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___lam__1___boxed(lean_object* v___f_6650_, lean_object* v_action_6651_, lean_object* v___y_6652_, lean_object* v___y_6653_){
_start:
{
lean_object* v_res_6654_; 
v_res_6654_ = l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___lam__1(v___f_6650_, v_action_6651_, v___y_6652_);
lean_dec_ref(v___y_6652_);
return v_res_6654_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_instCoeAsyncResponseStreamContextAsyncAny___lam__1(lean_object* v___f_6660_, lean_object* v_action_6661_, lean_object* v___y_6662_){
_start:
{
lean_object* v___x_6664_; uint8_t v___x_6665_; lean_object* v___x_6666_; lean_object* v___x_6667_; 
v___x_6664_ = lean_unsigned_to_nat(0u);
v___x_6665_ = 0;
v___x_6666_ = lean_apply_1(v_action_6661_, lean_box(0));
v___x_6667_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6664_, v___x_6665_, v___x_6666_, v___f_6660_);
return v___x_6667_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_instCoeAsyncResponseStreamContextAsyncAny___lam__1___boxed(lean_object* v___f_6668_, lean_object* v_action_6669_, lean_object* v___y_6670_, lean_object* v___y_6671_){
_start:
{
lean_object* v_res_6672_; 
v_res_6672_ = l_Std_Http_Body_instCoeAsyncResponseStreamContextAsyncAny___lam__1(v___f_6668_, v_action_6669_, v___y_6670_);
lean_dec_ref(v___y_6670_);
return v_res_6672_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Request_Builder_stream___lam__0(lean_object* v_builder_6676_, lean_object* v_x_6677_){
_start:
{
if (lean_ptr_tag(v_x_6677_) == 0)
{
lean_object* v_a_6679_; lean_object* v___x_6681_; uint8_t v_isShared_6682_; uint8_t v_isSharedCheck_6687_; 
v_a_6679_ = lean_ctor_get(v_x_6677_, 0);
v_isSharedCheck_6687_ = !lean_is_exclusive(v_x_6677_);
if (v_isSharedCheck_6687_ == 0)
{
v___x_6681_ = v_x_6677_;
v_isShared_6682_ = v_isSharedCheck_6687_;
goto v_resetjp_6680_;
}
else
{
lean_inc(v_a_6679_);
lean_dec(v_x_6677_);
v___x_6681_ = lean_box(0);
v_isShared_6682_ = v_isSharedCheck_6687_;
goto v_resetjp_6680_;
}
v_resetjp_6680_:
{
lean_object* v___x_6684_; 
if (v_isShared_6682_ == 0)
{
v___x_6684_ = v___x_6681_;
goto v_reusejp_6683_;
}
else
{
lean_object* v_reuseFailAlloc_6686_; 
v_reuseFailAlloc_6686_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6686_, 0, v_a_6679_);
v___x_6684_ = v_reuseFailAlloc_6686_;
goto v_reusejp_6683_;
}
v_reusejp_6683_:
{
lean_object* v___x_6685_; 
v___x_6685_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6685_, 0, v___x_6684_);
return v___x_6685_;
}
}
}
else
{
lean_object* v_a_6688_; lean_object* v___x_6690_; uint8_t v_isShared_6691_; uint8_t v_isSharedCheck_6697_; 
v_a_6688_ = lean_ctor_get(v_x_6677_, 0);
v_isSharedCheck_6697_ = !lean_is_exclusive(v_x_6677_);
if (v_isSharedCheck_6697_ == 0)
{
v___x_6690_ = v_x_6677_;
v_isShared_6691_ = v_isSharedCheck_6697_;
goto v_resetjp_6689_;
}
else
{
lean_inc(v_a_6688_);
lean_dec(v_x_6677_);
v___x_6690_ = lean_box(0);
v_isShared_6691_ = v_isSharedCheck_6697_;
goto v_resetjp_6689_;
}
v_resetjp_6689_:
{
lean_object* v___x_6692_; lean_object* v___x_6694_; 
v___x_6692_ = l_Std_Http_Request_Builder_body___redArg(v_builder_6676_, v_a_6688_);
if (v_isShared_6691_ == 0)
{
lean_ctor_set(v___x_6690_, 0, v___x_6692_);
v___x_6694_ = v___x_6690_;
goto v_reusejp_6693_;
}
else
{
lean_object* v_reuseFailAlloc_6696_; 
v_reuseFailAlloc_6696_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6696_, 0, v___x_6692_);
v___x_6694_ = v_reuseFailAlloc_6696_;
goto v_reusejp_6693_;
}
v_reusejp_6693_:
{
lean_object* v___x_6695_; 
v___x_6695_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6695_, 0, v___x_6694_);
return v___x_6695_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Request_Builder_stream___lam__0___boxed(lean_object* v_builder_6698_, lean_object* v_x_6699_, lean_object* v___y_6700_){
_start:
{
lean_object* v_res_6701_; 
v_res_6701_ = l_Std_Http_Request_Builder_stream___lam__0(v_builder_6698_, v_x_6699_);
lean_dec_ref(v_builder_6698_);
return v_res_6701_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Request_Builder_stream(lean_object* v_builder_6702_, lean_object* v_gen_6703_){
_start:
{
lean_object* v___f_6705_; lean_object* v___x_6706_; uint8_t v___x_6707_; lean_object* v___x_6708_; lean_object* v___x_6709_; 
v___f_6705_ = lean_alloc_closure((void*)(l_Std_Http_Request_Builder_stream___lam__0___boxed), 3, 1);
lean_closure_set(v___f_6705_, 0, v_builder_6702_);
v___x_6706_ = lean_unsigned_to_nat(0u);
v___x_6707_ = 0;
v___x_6708_ = l_Std_Http_Body_stream(v_gen_6703_);
v___x_6709_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6706_, v___x_6707_, v___x_6708_, v___f_6705_);
return v___x_6709_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Request_Builder_stream___boxed(lean_object* v_builder_6710_, lean_object* v_gen_6711_, lean_object* v_a_6712_){
_start:
{
lean_object* v_res_6713_; 
v_res_6713_ = l_Std_Http_Request_Builder_stream(v_builder_6710_, v_gen_6711_);
return v_res_6713_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Response_Builder_stream___lam__0(lean_object* v_builder_6714_, lean_object* v_x_6715_){
_start:
{
if (lean_ptr_tag(v_x_6715_) == 0)
{
lean_object* v_a_6717_; lean_object* v___x_6719_; uint8_t v_isShared_6720_; uint8_t v_isSharedCheck_6725_; 
v_a_6717_ = lean_ctor_get(v_x_6715_, 0);
v_isSharedCheck_6725_ = !lean_is_exclusive(v_x_6715_);
if (v_isSharedCheck_6725_ == 0)
{
v___x_6719_ = v_x_6715_;
v_isShared_6720_ = v_isSharedCheck_6725_;
goto v_resetjp_6718_;
}
else
{
lean_inc(v_a_6717_);
lean_dec(v_x_6715_);
v___x_6719_ = lean_box(0);
v_isShared_6720_ = v_isSharedCheck_6725_;
goto v_resetjp_6718_;
}
v_resetjp_6718_:
{
lean_object* v___x_6722_; 
if (v_isShared_6720_ == 0)
{
v___x_6722_ = v___x_6719_;
goto v_reusejp_6721_;
}
else
{
lean_object* v_reuseFailAlloc_6724_; 
v_reuseFailAlloc_6724_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6724_, 0, v_a_6717_);
v___x_6722_ = v_reuseFailAlloc_6724_;
goto v_reusejp_6721_;
}
v_reusejp_6721_:
{
lean_object* v___x_6723_; 
v___x_6723_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6723_, 0, v___x_6722_);
return v___x_6723_;
}
}
}
else
{
lean_object* v_a_6726_; lean_object* v___x_6728_; uint8_t v_isShared_6729_; uint8_t v_isSharedCheck_6735_; 
v_a_6726_ = lean_ctor_get(v_x_6715_, 0);
v_isSharedCheck_6735_ = !lean_is_exclusive(v_x_6715_);
if (v_isSharedCheck_6735_ == 0)
{
v___x_6728_ = v_x_6715_;
v_isShared_6729_ = v_isSharedCheck_6735_;
goto v_resetjp_6727_;
}
else
{
lean_inc(v_a_6726_);
lean_dec(v_x_6715_);
v___x_6728_ = lean_box(0);
v_isShared_6729_ = v_isSharedCheck_6735_;
goto v_resetjp_6727_;
}
v_resetjp_6727_:
{
lean_object* v___x_6730_; lean_object* v___x_6732_; 
v___x_6730_ = l_Std_Http_Response_Builder_body___redArg(v_builder_6714_, v_a_6726_);
if (v_isShared_6729_ == 0)
{
lean_ctor_set(v___x_6728_, 0, v___x_6730_);
v___x_6732_ = v___x_6728_;
goto v_reusejp_6731_;
}
else
{
lean_object* v_reuseFailAlloc_6734_; 
v_reuseFailAlloc_6734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6734_, 0, v___x_6730_);
v___x_6732_ = v_reuseFailAlloc_6734_;
goto v_reusejp_6731_;
}
v_reusejp_6731_:
{
lean_object* v___x_6733_; 
v___x_6733_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6733_, 0, v___x_6732_);
return v___x_6733_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Response_Builder_stream___lam__0___boxed(lean_object* v_builder_6736_, lean_object* v_x_6737_, lean_object* v___y_6738_){
_start:
{
lean_object* v_res_6739_; 
v_res_6739_ = l_Std_Http_Response_Builder_stream___lam__0(v_builder_6736_, v_x_6737_);
lean_dec_ref(v_builder_6736_);
return v_res_6739_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Response_Builder_stream(lean_object* v_builder_6740_, lean_object* v_gen_6741_){
_start:
{
lean_object* v___f_6743_; lean_object* v___x_6744_; uint8_t v___x_6745_; lean_object* v___x_6746_; lean_object* v___x_6747_; 
v___f_6743_ = lean_alloc_closure((void*)(l_Std_Http_Response_Builder_stream___lam__0___boxed), 3, 1);
lean_closure_set(v___f_6743_, 0, v_builder_6740_);
v___x_6744_ = lean_unsigned_to_nat(0u);
v___x_6745_ = 0;
v___x_6746_ = l_Std_Http_Body_stream(v_gen_6741_);
v___x_6747_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6744_, v___x_6745_, v___x_6746_, v___f_6743_);
return v___x_6747_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Response_Builder_stream___boxed(lean_object* v_builder_6748_, lean_object* v_gen_6749_, lean_object* v_a_6750_){
_start:
{
lean_object* v_res_6751_; 
v_res_6751_ = l_Std_Http_Response_Builder_stream(v_builder_6748_, v_gen_6749_);
return v_res_6751_;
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
