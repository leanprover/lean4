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
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__3(lean_object*);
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
uint8_t v___x_1681__boxed_760_; lean_object* v_res_761_; 
v___x_1681__boxed_760_ = lean_unbox(v___x_756_);
v_res_761_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__1(v_ending_754_, v_knownSize_755_, v___x_1681__boxed_760_, v___y_757_, v_inst_758_, v_a_759_);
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
uint8_t v___x_1708__boxed_806_; lean_object* v_res_807_; 
v___x_1708__boxed_806_ = lean_unbox(v___x_797_);
v_res_807_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__3(v_ending_795_, v_knownSize_796_, v___x_1708__boxed_806_, v_inst_798_, v_leftover_799_, v_toApplicative_800_, v_toBind_801_, v_inst_802_, v___f_803_, v_____r_804_, v___y_805_);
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
uint8_t v___x_1760__boxed_845_; lean_object* v_res_846_; 
v___x_1760__boxed_845_ = lean_unbox(v___x_840_);
v_res_846_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__5(v_pendingProducer_837_, v_toApplicative_838_, v___f_839_, v___x_1760__boxed_845_, v_inst_841_, v_toBind_842_, v_____r_843_, v___y_844_);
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
lean_object* v_val_868_; lean_object* v___f_869_; lean_object* v___x_870_; lean_object* v___f_871_; lean_object* v___x_872_; lean_object* v___x_1594__overap_873_; lean_object* v___x_874_; lean_object* v___x_875_; 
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
v___x_1594__overap_873_ = l_Std_Async_Waiter_race___redArg(v___x_863_, v___f_864_, v_val_868_, v___x_872_, v___f_871_);
v___x_874_ = lean_apply_1(v___x_1594__overap_873_, v___y_867_);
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
uint8_t v___x_1848__boxed_939_; lean_object* v_res_940_; 
v___x_1848__boxed_939_ = lean_unbox(v___x_923_);
v_res_940_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___redArg___lam__9(v_ending_922_, v___x_1848__boxed_939_, v_inst_924_, v_toApplicative_925_, v_toBind_926_, v_inst_927_, v___f_928_, v_pendingProducer_929_, v_closedWaiter_930_, v_inst_931_, v___x_932_, v___f_933_, v_interestWaiter_934_, v_____r_935_, v_leftover_936_, v_knownSize_937_, v___y_938_);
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
if (lean_obj_tag(v___y_1006_) == 0)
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
if (lean_obj_tag(v_ending_976_) == 0)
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
else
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
}
}
else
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
if (lean_obj_tag(v_x_1339_) == 0)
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
if (lean_obj_tag(v_x_1364_) == 0)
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
if (lean_obj_tag(v_closedWaiter_1404_) == 0)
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
else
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
if (lean_obj_tag(v_x_1440_) == 0)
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
if (lean_obj_tag(v_x_1465_) == 0)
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
if (lean_obj_tag(v_interestWaiter_1505_) == 0)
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
else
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
if (lean_obj_tag(v_x_1541_) == 0)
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
if (lean_obj_tag(v_x_1561_) == 0)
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
if (lean_obj_tag(v_x_1586_) == 0)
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
if (lean_obj_tag(v_x_1621_) == 0)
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
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__0(lean_object* v___y_1690_){
_start:
{
if (lean_obj_tag(v___y_1690_) == 0)
{
lean_object* v_a_1691_; lean_object* v___x_1693_; uint8_t v_isShared_1694_; uint8_t v_isSharedCheck_1698_; 
v_a_1691_ = lean_ctor_get(v___y_1690_, 0);
v_isSharedCheck_1698_ = !lean_is_exclusive(v___y_1690_);
if (v_isSharedCheck_1698_ == 0)
{
v___x_1693_ = v___y_1690_;
v_isShared_1694_ = v_isSharedCheck_1698_;
goto v_resetjp_1692_;
}
else
{
lean_inc(v_a_1691_);
lean_dec(v___y_1690_);
v___x_1693_ = lean_box(0);
v_isShared_1694_ = v_isSharedCheck_1698_;
goto v_resetjp_1692_;
}
v_resetjp_1692_:
{
lean_object* v___x_1696_; 
if (v_isShared_1694_ == 0)
{
v___x_1696_ = v___x_1693_;
goto v_reusejp_1695_;
}
else
{
lean_object* v_reuseFailAlloc_1697_; 
v_reuseFailAlloc_1697_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1697_, 0, v_a_1691_);
v___x_1696_ = v_reuseFailAlloc_1697_;
goto v_reusejp_1695_;
}
v_reusejp_1695_:
{
return v___x_1696_;
}
}
}
else
{
lean_object* v_a_1699_; lean_object* v___x_1701_; uint8_t v_isShared_1702_; uint8_t v_isSharedCheck_1707_; 
v_a_1699_ = lean_ctor_get(v___y_1690_, 0);
v_isSharedCheck_1707_ = !lean_is_exclusive(v___y_1690_);
if (v_isSharedCheck_1707_ == 0)
{
v___x_1701_ = v___y_1690_;
v_isShared_1702_ = v_isSharedCheck_1707_;
goto v_resetjp_1700_;
}
else
{
lean_inc(v_a_1699_);
lean_dec(v___y_1690_);
v___x_1701_ = lean_box(0);
v_isShared_1702_ = v_isSharedCheck_1707_;
goto v_resetjp_1700_;
}
v_resetjp_1700_:
{
lean_object* v_fst_1703_; lean_object* v___x_1705_; 
v_fst_1703_ = lean_ctor_get(v_a_1699_, 0);
lean_inc(v_fst_1703_);
lean_dec(v_a_1699_);
if (v_isShared_1702_ == 0)
{
lean_ctor_set(v___x_1701_, 0, v_fst_1703_);
v___x_1705_ = v___x_1701_;
goto v_reusejp_1704_;
}
else
{
lean_object* v_reuseFailAlloc_1706_; 
v_reuseFailAlloc_1706_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1706_, 0, v_fst_1703_);
v___x_1705_ = v_reuseFailAlloc_1706_;
goto v_reusejp_1704_;
}
v_reusejp_1704_:
{
return v___x_1705_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__1(lean_object* v_mutex_1708_, lean_object* v_x_1709_){
_start:
{
lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; 
v___x_1711_ = lean_io_basemutex_unlock(v_mutex_1708_);
v___x_1712_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1712_, 0, v___x_1711_);
v___x_1713_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1713_, 0, v___x_1712_);
return v___x_1713_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__1___boxed(lean_object* v_mutex_1714_, lean_object* v_x_1715_, lean_object* v___y_1716_){
_start:
{
lean_object* v_res_1717_; 
v_res_1717_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__1(v_mutex_1714_, v_x_1715_);
lean_dec(v_x_1715_);
lean_dec(v_mutex_1714_);
return v_res_1717_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__2(lean_object* v_k_1718_, lean_object* v_ref_1719_, lean_object* v_x_1720_){
_start:
{
if (lean_obj_tag(v_x_1720_) == 0)
{
lean_object* v_a_1722_; lean_object* v___x_1724_; uint8_t v_isShared_1725_; uint8_t v_isSharedCheck_1730_; 
lean_dec(v_ref_1719_);
lean_dec_ref(v_k_1718_);
v_a_1722_ = lean_ctor_get(v_x_1720_, 0);
v_isSharedCheck_1730_ = !lean_is_exclusive(v_x_1720_);
if (v_isSharedCheck_1730_ == 0)
{
v___x_1724_ = v_x_1720_;
v_isShared_1725_ = v_isSharedCheck_1730_;
goto v_resetjp_1723_;
}
else
{
lean_inc(v_a_1722_);
lean_dec(v_x_1720_);
v___x_1724_ = lean_box(0);
v_isShared_1725_ = v_isSharedCheck_1730_;
goto v_resetjp_1723_;
}
v_resetjp_1723_:
{
lean_object* v___x_1727_; 
if (v_isShared_1725_ == 0)
{
v___x_1727_ = v___x_1724_;
goto v_reusejp_1726_;
}
else
{
lean_object* v_reuseFailAlloc_1729_; 
v_reuseFailAlloc_1729_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1729_, 0, v_a_1722_);
v___x_1727_ = v_reuseFailAlloc_1729_;
goto v_reusejp_1726_;
}
v_reusejp_1726_:
{
lean_object* v___x_1728_; 
v___x_1728_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1728_, 0, v___x_1727_);
return v___x_1728_;
}
}
}
else
{
lean_object* v___x_1731_; 
lean_dec_ref_known(v_x_1720_, 1);
v___x_1731_ = lean_apply_2(v_k_1718_, v_ref_1719_, lean_box(0));
return v___x_1731_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__2___boxed(lean_object* v_k_1732_, lean_object* v_ref_1733_, lean_object* v_x_1734_, lean_object* v___y_1735_){
_start:
{
lean_object* v_res_1736_; 
v_res_1736_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__2(v_k_1732_, v_ref_1733_, v_x_1734_);
return v_res_1736_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__3(lean_object* v_mutex_1737_, lean_object* v___f_1738_){
_start:
{
lean_object* v___x_1740_; uint8_t v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; 
v___x_1740_ = lean_unsigned_to_nat(0u);
v___x_1741_ = 0;
v___x_1742_ = lean_io_basemutex_lock(v_mutex_1737_);
v___x_1743_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1743_, 0, v___x_1742_);
v___x_1744_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1744_, 0, v___x_1743_);
v___x_1745_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1740_, v___x_1741_, v___x_1744_, v___f_1738_);
return v___x_1745_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__3___boxed(lean_object* v_mutex_1746_, lean_object* v___f_1747_, lean_object* v___y_1748_){
_start:
{
lean_object* v_res_1749_; 
v_res_1749_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__3(v_mutex_1746_, v___f_1747_);
lean_dec(v_mutex_1746_);
return v_res_1749_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(lean_object* v_mutex_1751_, lean_object* v_k_1752_){
_start:
{
lean_object* v_ref_1754_; lean_object* v_mutex_1755_; lean_object* v___f_1756_; lean_object* v___f_1757_; lean_object* v___f_1758_; lean_object* v___f_1759_; lean_object* v___x_1760_; uint8_t v___x_1761_; lean_object* v___x_1762_; lean_object* v___y_1764_; 
v_ref_1754_ = lean_ctor_get(v_mutex_1751_, 0);
lean_inc(v_ref_1754_);
v_mutex_1755_ = lean_ctor_get(v_mutex_1751_, 1);
lean_inc_n(v_mutex_1755_, 2);
lean_dec_ref(v_mutex_1751_);
v___f_1756_ = ((lean_object*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___closed__0));
v___f_1757_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_1757_, 0, v_mutex_1755_);
v___f_1758_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_1758_, 0, v_k_1752_);
lean_closure_set(v___f_1758_, 1, v_ref_1754_);
v___f_1759_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___lam__3___boxed), 3, 2);
lean_closure_set(v___f_1759_, 0, v_mutex_1755_);
lean_closure_set(v___f_1759_, 1, v___f_1758_);
v___x_1760_ = lean_unsigned_to_nat(0u);
v___x_1761_ = 0;
v___x_1762_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___f_1759_, v___f_1757_, v___x_1760_, v___x_1761_);
if (lean_obj_tag(v___x_1762_) == 0)
{
lean_object* v_a_1766_; 
v_a_1766_ = lean_ctor_get(v___x_1762_, 0);
lean_inc(v_a_1766_);
lean_dec_ref_known(v___x_1762_, 1);
if (lean_obj_tag(v_a_1766_) == 0)
{
lean_object* v_a_1767_; lean_object* v___x_1769_; uint8_t v_isShared_1770_; uint8_t v_isSharedCheck_1774_; 
v_a_1767_ = lean_ctor_get(v_a_1766_, 0);
v_isSharedCheck_1774_ = !lean_is_exclusive(v_a_1766_);
if (v_isSharedCheck_1774_ == 0)
{
v___x_1769_ = v_a_1766_;
v_isShared_1770_ = v_isSharedCheck_1774_;
goto v_resetjp_1768_;
}
else
{
lean_inc(v_a_1767_);
lean_dec(v_a_1766_);
v___x_1769_ = lean_box(0);
v_isShared_1770_ = v_isSharedCheck_1774_;
goto v_resetjp_1768_;
}
v_resetjp_1768_:
{
lean_object* v___x_1772_; 
if (v_isShared_1770_ == 0)
{
v___x_1772_ = v___x_1769_;
goto v_reusejp_1771_;
}
else
{
lean_object* v_reuseFailAlloc_1773_; 
v_reuseFailAlloc_1773_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1773_, 0, v_a_1767_);
v___x_1772_ = v_reuseFailAlloc_1773_;
goto v_reusejp_1771_;
}
v_reusejp_1771_:
{
v___y_1764_ = v___x_1772_;
goto v___jp_1763_;
}
}
}
else
{
lean_object* v_a_1775_; lean_object* v___x_1777_; uint8_t v_isShared_1778_; uint8_t v_isSharedCheck_1783_; 
v_a_1775_ = lean_ctor_get(v_a_1766_, 0);
v_isSharedCheck_1783_ = !lean_is_exclusive(v_a_1766_);
if (v_isSharedCheck_1783_ == 0)
{
v___x_1777_ = v_a_1766_;
v_isShared_1778_ = v_isSharedCheck_1783_;
goto v_resetjp_1776_;
}
else
{
lean_inc(v_a_1775_);
lean_dec(v_a_1766_);
v___x_1777_ = lean_box(0);
v_isShared_1778_ = v_isSharedCheck_1783_;
goto v_resetjp_1776_;
}
v_resetjp_1776_:
{
lean_object* v_fst_1779_; lean_object* v___x_1781_; 
v_fst_1779_ = lean_ctor_get(v_a_1775_, 0);
lean_inc(v_fst_1779_);
lean_dec(v_a_1775_);
if (v_isShared_1778_ == 0)
{
lean_ctor_set(v___x_1777_, 0, v_fst_1779_);
v___x_1781_ = v___x_1777_;
goto v_reusejp_1780_;
}
else
{
lean_object* v_reuseFailAlloc_1782_; 
v_reuseFailAlloc_1782_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1782_, 0, v_fst_1779_);
v___x_1781_ = v_reuseFailAlloc_1782_;
goto v_reusejp_1780_;
}
v_reusejp_1780_:
{
v___y_1764_ = v___x_1781_;
goto v___jp_1763_;
}
}
}
}
else
{
lean_object* v_a_1784_; lean_object* v___x_1786_; uint8_t v_isShared_1787_; uint8_t v_isSharedCheck_1792_; 
v_a_1784_ = lean_ctor_get(v___x_1762_, 0);
v_isSharedCheck_1792_ = !lean_is_exclusive(v___x_1762_);
if (v_isSharedCheck_1792_ == 0)
{
v___x_1786_ = v___x_1762_;
v_isShared_1787_ = v_isSharedCheck_1792_;
goto v_resetjp_1785_;
}
else
{
lean_inc(v_a_1784_);
lean_dec(v___x_1762_);
v___x_1786_ = lean_box(0);
v_isShared_1787_ = v_isSharedCheck_1792_;
goto v_resetjp_1785_;
}
v_resetjp_1785_:
{
lean_object* v___x_1788_; lean_object* v___x_1790_; 
v___x_1788_ = lean_task_map(v___f_1756_, v_a_1784_, v___x_1760_, v___x_1761_);
if (v_isShared_1787_ == 0)
{
lean_ctor_set(v___x_1786_, 0, v___x_1788_);
v___x_1790_ = v___x_1786_;
goto v_reusejp_1789_;
}
else
{
lean_object* v_reuseFailAlloc_1791_; 
v_reuseFailAlloc_1791_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1791_, 0, v___x_1788_);
v___x_1790_ = v_reuseFailAlloc_1791_;
goto v_reusejp_1789_;
}
v_reusejp_1789_:
{
return v___x_1790_;
}
}
}
v___jp_1763_:
{
lean_object* v___x_1765_; 
v___x_1765_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1765_, 0, v___y_1764_);
return v___x_1765_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg___boxed(lean_object* v_mutex_1793_, lean_object* v_k_1794_, lean_object* v___y_1795_){
_start:
{
lean_object* v_res_1796_; 
v_res_1796_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_mutex_1793_, v_k_1794_);
return v_res_1796_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2(lean_object* v_00_u03b1_1797_, lean_object* v_00_u03b2_1798_, lean_object* v_mutex_1799_, lean_object* v_k_1800_){
_start:
{
lean_object* v___x_1802_; 
v___x_1802_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_mutex_1799_, v_k_1800_);
return v___x_1802_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___boxed(lean_object* v_00_u03b1_1803_, lean_object* v_00_u03b2_1804_, lean_object* v_mutex_1805_, lean_object* v_k_1806_, lean_object* v___y_1807_){
_start:
{
lean_object* v_res_1808_; 
v_res_1808_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2(v_00_u03b1_1803_, v_00_u03b2_1804_, v_mutex_1805_, v_k_1806_);
return v_res_1808_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___lam__0(lean_object* v_x_1809_){
_start:
{
if (lean_obj_tag(v_x_1809_) == 0)
{
lean_object* v_a_1811_; lean_object* v___x_1813_; uint8_t v_isShared_1814_; uint8_t v_isSharedCheck_1819_; 
v_a_1811_ = lean_ctor_get(v_x_1809_, 0);
v_isSharedCheck_1819_ = !lean_is_exclusive(v_x_1809_);
if (v_isSharedCheck_1819_ == 0)
{
v___x_1813_ = v_x_1809_;
v_isShared_1814_ = v_isSharedCheck_1819_;
goto v_resetjp_1812_;
}
else
{
lean_inc(v_a_1811_);
lean_dec(v_x_1809_);
v___x_1813_ = lean_box(0);
v_isShared_1814_ = v_isSharedCheck_1819_;
goto v_resetjp_1812_;
}
v_resetjp_1812_:
{
lean_object* v___x_1816_; 
if (v_isShared_1814_ == 0)
{
v___x_1816_ = v___x_1813_;
goto v_reusejp_1815_;
}
else
{
lean_object* v_reuseFailAlloc_1818_; 
v_reuseFailAlloc_1818_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1818_, 0, v_a_1811_);
v___x_1816_ = v_reuseFailAlloc_1818_;
goto v_reusejp_1815_;
}
v_reusejp_1815_:
{
lean_object* v___x_1817_; 
v___x_1817_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1817_, 0, v___x_1816_);
return v___x_1817_;
}
}
}
else
{
lean_object* v_a_1820_; lean_object* v___x_1821_; 
v_a_1820_ = lean_ctor_get(v_x_1809_, 0);
lean_inc(v_a_1820_);
lean_dec_ref_known(v_x_1809_, 1);
v___x_1821_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1821_, 0, v_a_1820_);
return v___x_1821_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___lam__0___boxed(lean_object* v_x_1822_, lean_object* v___y_1823_){
_start:
{
lean_object* v_res_1824_; 
v_res_1824_ = l_Std_Http_Body_Stream_tryRecv___lam__0(v_x_1822_);
return v_res_1824_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__1(lean_object* v_a_1825_, lean_object* v___f_1826_, lean_object* v_x_1827_){
_start:
{
if (lean_obj_tag(v_x_1827_) == 0)
{
lean_object* v_a_1829_; lean_object* v___x_1831_; uint8_t v_isShared_1832_; uint8_t v_isSharedCheck_1837_; 
lean_dec_ref(v___f_1826_);
v_a_1829_ = lean_ctor_get(v_x_1827_, 0);
v_isSharedCheck_1837_ = !lean_is_exclusive(v_x_1827_);
if (v_isSharedCheck_1837_ == 0)
{
v___x_1831_ = v_x_1827_;
v_isShared_1832_ = v_isSharedCheck_1837_;
goto v_resetjp_1830_;
}
else
{
lean_inc(v_a_1829_);
lean_dec(v_x_1827_);
v___x_1831_ = lean_box(0);
v_isShared_1832_ = v_isSharedCheck_1837_;
goto v_resetjp_1830_;
}
v_resetjp_1830_:
{
lean_object* v___x_1834_; 
if (v_isShared_1832_ == 0)
{
v___x_1834_ = v___x_1831_;
goto v_reusejp_1833_;
}
else
{
lean_object* v_reuseFailAlloc_1836_; 
v_reuseFailAlloc_1836_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1836_, 0, v_a_1829_);
v___x_1834_ = v_reuseFailAlloc_1836_;
goto v_reusejp_1833_;
}
v_reusejp_1833_:
{
lean_object* v___x_1835_; 
v___x_1835_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1835_, 0, v___x_1834_);
return v___x_1835_;
}
}
}
else
{
lean_object* v_a_1838_; 
v_a_1838_ = lean_ctor_get(v_x_1827_, 0);
lean_inc(v_a_1838_);
if (lean_obj_tag(v_a_1838_) == 1)
{
lean_object* v___x_1840_; uint8_t v_isShared_1841_; uint8_t v_isSharedCheck_1846_; 
lean_dec_ref(v___f_1826_);
v_isSharedCheck_1846_ = !lean_is_exclusive(v_a_1838_);
if (v_isSharedCheck_1846_ == 0)
{
lean_object* v_unused_1847_; 
v_unused_1847_ = lean_ctor_get(v_a_1838_, 0);
lean_dec(v_unused_1847_);
v___x_1840_ = v_a_1838_;
v_isShared_1841_ = v_isSharedCheck_1846_;
goto v_resetjp_1839_;
}
else
{
lean_dec(v_a_1838_);
v___x_1840_ = lean_box(0);
v_isShared_1841_ = v_isSharedCheck_1846_;
goto v_resetjp_1839_;
}
v_resetjp_1839_:
{
lean_object* v___x_1843_; 
if (v_isShared_1841_ == 0)
{
lean_ctor_set(v___x_1840_, 0, v_x_1827_);
v___x_1843_ = v___x_1840_;
goto v_reusejp_1842_;
}
else
{
lean_object* v_reuseFailAlloc_1845_; 
v_reuseFailAlloc_1845_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1845_, 0, v_x_1827_);
v___x_1843_ = v_reuseFailAlloc_1845_;
goto v_reusejp_1842_;
}
v_reusejp_1842_:
{
lean_object* v___x_1844_; 
v___x_1844_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1844_, 0, v___x_1843_);
return v___x_1844_;
}
}
}
else
{
lean_object* v___x_1849_; uint8_t v_isShared_1850_; uint8_t v_isSharedCheck_1859_; 
lean_dec(v_a_1838_);
v_isSharedCheck_1859_ = !lean_is_exclusive(v_x_1827_);
if (v_isSharedCheck_1859_ == 0)
{
lean_object* v_unused_1860_; 
v_unused_1860_ = lean_ctor_get(v_x_1827_, 0);
lean_dec(v_unused_1860_);
v___x_1849_ = v_x_1827_;
v_isShared_1850_ = v_isSharedCheck_1859_;
goto v_resetjp_1848_;
}
else
{
lean_dec(v_x_1827_);
v___x_1849_ = lean_box(0);
v_isShared_1850_ = v_isSharedCheck_1859_;
goto v_resetjp_1848_;
}
v_resetjp_1848_:
{
lean_object* v___x_1851_; uint8_t v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1855_; 
v___x_1851_ = lean_unsigned_to_nat(0u);
v___x_1852_ = 0;
v___x_1853_ = lean_st_ref_get(v_a_1825_);
if (v_isShared_1850_ == 0)
{
lean_ctor_set(v___x_1849_, 0, v___x_1853_);
v___x_1855_ = v___x_1849_;
goto v_reusejp_1854_;
}
else
{
lean_object* v_reuseFailAlloc_1858_; 
v_reuseFailAlloc_1858_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1858_, 0, v___x_1853_);
v___x_1855_ = v_reuseFailAlloc_1858_;
goto v_reusejp_1854_;
}
v_reusejp_1854_:
{
lean_object* v___x_1856_; lean_object* v___x_1857_; 
v___x_1856_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1856_, 0, v___x_1855_);
v___x_1857_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1851_, v___x_1852_, v___x_1856_, v___f_1826_);
return v___x_1857_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__1___boxed(lean_object* v_a_1861_, lean_object* v___f_1862_, lean_object* v_x_1863_, lean_object* v___y_1864_){
_start:
{
lean_object* v_res_1865_; 
v_res_1865_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__1(v_a_1861_, v___f_1862_, v_x_1863_);
lean_dec(v_a_1861_);
return v_res_1865_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__0(lean_object* v_x_1870_){
_start:
{
if (lean_obj_tag(v_x_1870_) == 0)
{
lean_object* v_a_1874_; lean_object* v___x_1876_; uint8_t v_isShared_1877_; uint8_t v_isSharedCheck_1882_; 
v_a_1874_ = lean_ctor_get(v_x_1870_, 0);
v_isSharedCheck_1882_ = !lean_is_exclusive(v_x_1870_);
if (v_isSharedCheck_1882_ == 0)
{
v___x_1876_ = v_x_1870_;
v_isShared_1877_ = v_isSharedCheck_1882_;
goto v_resetjp_1875_;
}
else
{
lean_inc(v_a_1874_);
lean_dec(v_x_1870_);
v___x_1876_ = lean_box(0);
v_isShared_1877_ = v_isSharedCheck_1882_;
goto v_resetjp_1875_;
}
v_resetjp_1875_:
{
lean_object* v___x_1879_; 
if (v_isShared_1877_ == 0)
{
v___x_1879_ = v___x_1876_;
goto v_reusejp_1878_;
}
else
{
lean_object* v_reuseFailAlloc_1881_; 
v_reuseFailAlloc_1881_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1881_, 0, v_a_1874_);
v___x_1879_ = v_reuseFailAlloc_1881_;
goto v_reusejp_1878_;
}
v_reusejp_1878_:
{
lean_object* v___x_1880_; 
v___x_1880_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1880_, 0, v___x_1879_);
return v___x_1880_;
}
}
}
else
{
lean_object* v_a_1883_; lean_object* v___x_1885_; uint8_t v_isShared_1886_; uint8_t v_isSharedCheck_1907_; 
v_a_1883_ = lean_ctor_get(v_x_1870_, 0);
v_isSharedCheck_1907_ = !lean_is_exclusive(v_x_1870_);
if (v_isSharedCheck_1907_ == 0)
{
v___x_1885_ = v_x_1870_;
v_isShared_1886_ = v_isSharedCheck_1907_;
goto v_resetjp_1884_;
}
else
{
lean_inc(v_a_1883_);
lean_dec(v_x_1870_);
v___x_1885_ = lean_box(0);
v_isShared_1886_ = v_isSharedCheck_1907_;
goto v_resetjp_1884_;
}
v_resetjp_1884_:
{
lean_object* v_ended_1887_; 
v_ended_1887_ = lean_ctor_get(v_a_1883_, 4);
lean_inc(v_ended_1887_);
lean_dec(v_a_1883_);
if (lean_obj_tag(v_ended_1887_) == 1)
{
lean_object* v_val_1888_; lean_object* v___x_1890_; uint8_t v_isShared_1891_; uint8_t v_isSharedCheck_1906_; 
v_val_1888_ = lean_ctor_get(v_ended_1887_, 0);
v_isSharedCheck_1906_ = !lean_is_exclusive(v_ended_1887_);
if (v_isSharedCheck_1906_ == 0)
{
v___x_1890_ = v_ended_1887_;
v_isShared_1891_ = v_isSharedCheck_1906_;
goto v_resetjp_1889_;
}
else
{
lean_inc(v_val_1888_);
lean_dec(v_ended_1887_);
v___x_1890_ = lean_box(0);
v_isShared_1891_ = v_isSharedCheck_1906_;
goto v_resetjp_1889_;
}
v_resetjp_1889_:
{
if (lean_obj_tag(v_val_1888_) == 1)
{
lean_object* v_err_1892_; lean_object* v___x_1894_; uint8_t v_isShared_1895_; uint8_t v_isSharedCheck_1905_; 
v_err_1892_ = lean_ctor_get(v_val_1888_, 0);
v_isSharedCheck_1905_ = !lean_is_exclusive(v_val_1888_);
if (v_isSharedCheck_1905_ == 0)
{
v___x_1894_ = v_val_1888_;
v_isShared_1895_ = v_isSharedCheck_1905_;
goto v_resetjp_1893_;
}
else
{
lean_inc(v_err_1892_);
lean_dec(v_val_1888_);
v___x_1894_ = lean_box(0);
v_isShared_1895_ = v_isSharedCheck_1905_;
goto v_resetjp_1893_;
}
v_resetjp_1893_:
{
lean_object* v___x_1897_; 
if (v_isShared_1886_ == 0)
{
lean_ctor_set_tag(v___x_1885_, 0);
lean_ctor_set(v___x_1885_, 0, v_err_1892_);
v___x_1897_ = v___x_1885_;
goto v_reusejp_1896_;
}
else
{
lean_object* v_reuseFailAlloc_1904_; 
v_reuseFailAlloc_1904_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1904_, 0, v_err_1892_);
v___x_1897_ = v_reuseFailAlloc_1904_;
goto v_reusejp_1896_;
}
v_reusejp_1896_:
{
lean_object* v___x_1899_; 
if (v_isShared_1895_ == 0)
{
lean_ctor_set(v___x_1894_, 0, v___x_1897_);
v___x_1899_ = v___x_1894_;
goto v_reusejp_1898_;
}
else
{
lean_object* v_reuseFailAlloc_1903_; 
v_reuseFailAlloc_1903_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1903_, 0, v___x_1897_);
v___x_1899_ = v_reuseFailAlloc_1903_;
goto v_reusejp_1898_;
}
v_reusejp_1898_:
{
lean_object* v___x_1901_; 
if (v_isShared_1891_ == 0)
{
lean_ctor_set_tag(v___x_1890_, 0);
lean_ctor_set(v___x_1890_, 0, v___x_1899_);
v___x_1901_ = v___x_1890_;
goto v_reusejp_1900_;
}
else
{
lean_object* v_reuseFailAlloc_1902_; 
v_reuseFailAlloc_1902_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1902_, 0, v___x_1899_);
v___x_1901_ = v_reuseFailAlloc_1902_;
goto v_reusejp_1900_;
}
v_reusejp_1900_:
{
return v___x_1901_;
}
}
}
}
}
else
{
lean_del_object(v___x_1890_);
lean_dec(v_val_1888_);
lean_del_object(v___x_1885_);
goto v___jp_1872_;
}
}
}
else
{
lean_dec(v_ended_1887_);
lean_del_object(v___x_1885_);
goto v___jp_1872_;
}
}
}
v___jp_1872_:
{
lean_object* v___x_1873_; 
v___x_1873_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__0___closed__1));
return v___x_1873_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__0___boxed(lean_object* v_x_1908_, lean_object* v___y_1909_){
_start:
{
lean_object* v_res_1910_; 
v_res_1910_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__0(v_x_1908_);
return v_res_1910_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__1(lean_object* v___f_1911_, lean_object* v_a_1912_, lean_object* v_x_1913_){
_start:
{
if (lean_obj_tag(v_x_1913_) == 0)
{
lean_object* v_a_1915_; lean_object* v___x_1917_; uint8_t v_isShared_1918_; uint8_t v_isSharedCheck_1923_; 
lean_dec_ref(v___f_1911_);
v_a_1915_ = lean_ctor_get(v_x_1913_, 0);
v_isSharedCheck_1923_ = !lean_is_exclusive(v_x_1913_);
if (v_isSharedCheck_1923_ == 0)
{
v___x_1917_ = v_x_1913_;
v_isShared_1918_ = v_isSharedCheck_1923_;
goto v_resetjp_1916_;
}
else
{
lean_inc(v_a_1915_);
lean_dec(v_x_1913_);
v___x_1917_ = lean_box(0);
v_isShared_1918_ = v_isSharedCheck_1923_;
goto v_resetjp_1916_;
}
v_resetjp_1916_:
{
lean_object* v___x_1920_; 
if (v_isShared_1918_ == 0)
{
v___x_1920_ = v___x_1917_;
goto v_reusejp_1919_;
}
else
{
lean_object* v_reuseFailAlloc_1922_; 
v_reuseFailAlloc_1922_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1922_, 0, v_a_1915_);
v___x_1920_ = v_reuseFailAlloc_1922_;
goto v_reusejp_1919_;
}
v_reusejp_1919_:
{
lean_object* v___x_1921_; 
v___x_1921_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1921_, 0, v___x_1920_);
return v___x_1921_;
}
}
}
else
{
lean_object* v_a_1924_; lean_object* v___x_1925_; 
v_a_1924_ = lean_ctor_get(v_x_1913_, 0);
lean_inc(v_a_1924_);
lean_dec_ref_known(v_x_1913_, 1);
lean_inc(v_a_1912_);
v___x_1925_ = lean_apply_3(v___f_1911_, v_a_1924_, v_a_1912_, lean_box(0));
return v___x_1925_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__1___boxed(lean_object* v___f_1926_, lean_object* v_a_1927_, lean_object* v_x_1928_, lean_object* v___y_1929_){
_start:
{
lean_object* v_res_1930_; 
v_res_1930_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__1(v___f_1926_, v_a_1927_, v_x_1928_);
lean_dec(v_a_1927_);
return v_res_1930_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__0(lean_object* v___y_1931_){
_start:
{
if (lean_obj_tag(v___y_1931_) == 0)
{
lean_object* v_a_1932_; lean_object* v___x_1934_; uint8_t v_isShared_1935_; uint8_t v_isSharedCheck_1939_; 
v_a_1932_ = lean_ctor_get(v___y_1931_, 0);
v_isSharedCheck_1939_ = !lean_is_exclusive(v___y_1931_);
if (v_isSharedCheck_1939_ == 0)
{
v___x_1934_ = v___y_1931_;
v_isShared_1935_ = v_isSharedCheck_1939_;
goto v_resetjp_1933_;
}
else
{
lean_inc(v_a_1932_);
lean_dec(v___y_1931_);
v___x_1934_ = lean_box(0);
v_isShared_1935_ = v_isSharedCheck_1939_;
goto v_resetjp_1933_;
}
v_resetjp_1933_:
{
lean_object* v___x_1937_; 
if (v_isShared_1935_ == 0)
{
v___x_1937_ = v___x_1934_;
goto v_reusejp_1936_;
}
else
{
lean_object* v_reuseFailAlloc_1938_; 
v_reuseFailAlloc_1938_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1938_, 0, v_a_1932_);
v___x_1937_ = v_reuseFailAlloc_1938_;
goto v_reusejp_1936_;
}
v_reusejp_1936_:
{
return v___x_1937_;
}
}
}
else
{
lean_object* v_a_1940_; lean_object* v___x_1942_; uint8_t v_isShared_1943_; uint8_t v_isSharedCheck_1948_; 
v_a_1940_ = lean_ctor_get(v___y_1931_, 0);
v_isSharedCheck_1948_ = !lean_is_exclusive(v___y_1931_);
if (v_isSharedCheck_1948_ == 0)
{
v___x_1942_ = v___y_1931_;
v_isShared_1943_ = v_isSharedCheck_1948_;
goto v_resetjp_1941_;
}
else
{
lean_inc(v_a_1940_);
lean_dec(v___y_1931_);
v___x_1942_ = lean_box(0);
v_isShared_1943_ = v_isSharedCheck_1948_;
goto v_resetjp_1941_;
}
v_resetjp_1941_:
{
lean_object* v___x_1944_; lean_object* v___x_1946_; 
v___x_1944_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1944_, 0, v_a_1940_);
if (v_isShared_1943_ == 0)
{
lean_ctor_set(v___x_1942_, 0, v___x_1944_);
v___x_1946_ = v___x_1942_;
goto v_reusejp_1945_;
}
else
{
lean_object* v_reuseFailAlloc_1947_; 
v_reuseFailAlloc_1947_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1947_, 0, v___x_1944_);
v___x_1946_ = v_reuseFailAlloc_1947_;
goto v_reusejp_1945_;
}
v_reusejp_1945_:
{
return v___x_1946_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__8(lean_object* v___f_1949_, lean_object* v___y_1950_, lean_object* v_knownSize_1951_, lean_object* v_a_1952_, lean_object* v_x_1953_){
_start:
{
if (lean_obj_tag(v_x_1953_) == 0)
{
lean_object* v___x_1955_; 
lean_dec(v_knownSize_1951_);
lean_dec(v___y_1950_);
lean_dec_ref(v___f_1949_);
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
lean_inc(v_a_1952_);
v___x_1957_ = lean_apply_5(v___f_1949_, v_a_1956_, v___y_1950_, v_knownSize_1951_, v_a_1952_, lean_box(0));
return v___x_1957_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__8___boxed(lean_object* v___f_1958_, lean_object* v___y_1959_, lean_object* v_knownSize_1960_, lean_object* v_a_1961_, lean_object* v_x_1962_, lean_object* v___y_1963_){
_start:
{
lean_object* v_res_1964_; 
v_res_1964_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__8(v___f_1958_, v___y_1959_, v_knownSize_1960_, v_a_1961_, v_x_1962_);
lean_dec(v_a_1961_);
return v_res_1964_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__4(lean_object* v___f_1965_, lean_object* v___y_1966_, lean_object* v_x_1967_){
_start:
{
if (lean_obj_tag(v_x_1967_) == 0)
{
lean_object* v___x_1969_; 
lean_dec_ref(v___f_1965_);
v___x_1969_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1969_, 0, v_x_1967_);
return v___x_1969_;
}
else
{
lean_object* v_a_1970_; lean_object* v___x_1971_; 
v_a_1970_ = lean_ctor_get(v_x_1967_, 0);
lean_inc(v_a_1970_);
lean_dec_ref_known(v_x_1967_, 1);
lean_inc(v___y_1966_);
v___x_1971_ = lean_apply_3(v___f_1965_, v_a_1970_, v___y_1966_, lean_box(0));
return v___x_1971_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__4___boxed(lean_object* v___f_1972_, lean_object* v___y_1973_, lean_object* v_x_1974_, lean_object* v___y_1975_){
_start:
{
lean_object* v_res_1976_; 
v_res_1976_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__4(v___f_1972_, v___y_1973_, v_x_1974_);
lean_dec(v___y_1973_);
return v_res_1976_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__1(lean_object* v_ending_1977_, lean_object* v_knownSize_1978_, uint8_t v___x_1979_, lean_object* v___y_1980_, lean_object* v_x_1981_){
_start:
{
if (lean_obj_tag(v_x_1981_) == 0)
{
lean_object* v_a_1983_; lean_object* v___x_1985_; uint8_t v_isShared_1986_; uint8_t v_isSharedCheck_1991_; 
lean_dec(v_knownSize_1978_);
lean_dec(v_ending_1977_);
v_a_1983_ = lean_ctor_get(v_x_1981_, 0);
v_isSharedCheck_1991_ = !lean_is_exclusive(v_x_1981_);
if (v_isSharedCheck_1991_ == 0)
{
v___x_1985_ = v_x_1981_;
v_isShared_1986_ = v_isSharedCheck_1991_;
goto v_resetjp_1984_;
}
else
{
lean_inc(v_a_1983_);
lean_dec(v_x_1981_);
v___x_1985_ = lean_box(0);
v_isShared_1986_ = v_isSharedCheck_1991_;
goto v_resetjp_1984_;
}
v_resetjp_1984_:
{
lean_object* v___x_1988_; 
if (v_isShared_1986_ == 0)
{
v___x_1988_ = v___x_1985_;
goto v_reusejp_1987_;
}
else
{
lean_object* v_reuseFailAlloc_1990_; 
v_reuseFailAlloc_1990_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1990_, 0, v_a_1983_);
v___x_1988_ = v_reuseFailAlloc_1990_;
goto v_reusejp_1987_;
}
v_reusejp_1987_:
{
lean_object* v___x_1989_; 
v___x_1989_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1989_, 0, v___x_1988_);
return v___x_1989_;
}
}
}
else
{
lean_object* v_a_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; 
v_a_1992_ = lean_ctor_get(v_x_1981_, 0);
lean_inc(v_a_1992_);
lean_dec_ref_known(v_x_1981_, 1);
v___x_1993_ = lean_box(0);
v___x_1994_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1994_, 0, v_ending_1977_);
v___x_1995_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_1995_, 0, v_a_1992_);
lean_ctor_set(v___x_1995_, 1, v___x_1993_);
lean_ctor_set(v___x_1995_, 2, v___x_1993_);
lean_ctor_set(v___x_1995_, 3, v___x_1993_);
lean_ctor_set(v___x_1995_, 4, v___x_1994_);
lean_ctor_set(v___x_1995_, 5, v_knownSize_1978_);
lean_ctor_set(v___x_1995_, 6, v___x_1993_);
lean_ctor_set_uint8(v___x_1995_, sizeof(void*)*7, v___x_1979_);
v___x_1996_ = lean_st_ref_swap(v___y_1980_, v___x_1995_);
lean_dec(v___x_1996_);
v___x_1997_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_1997_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__1___boxed(lean_object* v_ending_1998_, lean_object* v_knownSize_1999_, lean_object* v___x_2000_, lean_object* v___y_2001_, lean_object* v_x_2002_, lean_object* v___y_2003_){
_start:
{
uint8_t v___x_13340__boxed_2004_; lean_object* v_res_2005_; 
v___x_13340__boxed_2004_ = lean_unbox(v___x_2000_);
v_res_2005_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__1(v_ending_1998_, v_knownSize_1999_, v___x_13340__boxed_2004_, v___y_2001_, v_x_2002_);
lean_dec(v___y_2001_);
return v_res_2005_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__3(lean_object* v_val_2006_, lean_object* v_x_2007_){
_start:
{
if (lean_obj_tag(v_x_2007_) == 0)
{
lean_object* v_a_2009_; lean_object* v___x_2011_; uint8_t v_isShared_2012_; uint8_t v_isSharedCheck_2017_; 
lean_dec_ref(v_val_2006_);
v_a_2009_ = lean_ctor_get(v_x_2007_, 0);
v_isSharedCheck_2017_ = !lean_is_exclusive(v_x_2007_);
if (v_isSharedCheck_2017_ == 0)
{
v___x_2011_ = v_x_2007_;
v_isShared_2012_ = v_isSharedCheck_2017_;
goto v_resetjp_2010_;
}
else
{
lean_inc(v_a_2009_);
lean_dec(v_x_2007_);
v___x_2011_ = lean_box(0);
v_isShared_2012_ = v_isSharedCheck_2017_;
goto v_resetjp_2010_;
}
v_resetjp_2010_:
{
lean_object* v___x_2014_; 
if (v_isShared_2012_ == 0)
{
v___x_2014_ = v___x_2011_;
goto v_reusejp_2013_;
}
else
{
lean_object* v_reuseFailAlloc_2016_; 
v_reuseFailAlloc_2016_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2016_, 0, v_a_2009_);
v___x_2014_ = v_reuseFailAlloc_2016_;
goto v_reusejp_2013_;
}
v_reusejp_2013_:
{
lean_object* v___x_2015_; 
v___x_2015_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2015_, 0, v___x_2014_);
return v___x_2015_;
}
}
}
else
{
lean_object* v_a_2018_; lean_object* v___x_2020_; uint8_t v_isShared_2021_; uint8_t v_isSharedCheck_2027_; 
v_a_2018_ = lean_ctor_get(v_x_2007_, 0);
v_isSharedCheck_2027_ = !lean_is_exclusive(v_x_2007_);
if (v_isSharedCheck_2027_ == 0)
{
v___x_2020_ = v_x_2007_;
v_isShared_2021_ = v_isSharedCheck_2027_;
goto v_resetjp_2019_;
}
else
{
lean_inc(v_a_2018_);
lean_dec(v_x_2007_);
v___x_2020_ = lean_box(0);
v_isShared_2021_ = v_isSharedCheck_2027_;
goto v_resetjp_2019_;
}
v_resetjp_2019_:
{
lean_object* v___x_2022_; lean_object* v___x_2024_; 
v___x_2022_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2022_, 0, v_val_2006_);
lean_ctor_set(v___x_2022_, 1, v_a_2018_);
if (v_isShared_2021_ == 0)
{
lean_ctor_set(v___x_2020_, 0, v___x_2022_);
v___x_2024_ = v___x_2020_;
goto v_reusejp_2023_;
}
else
{
lean_object* v_reuseFailAlloc_2026_; 
v_reuseFailAlloc_2026_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2026_, 0, v___x_2022_);
v___x_2024_ = v_reuseFailAlloc_2026_;
goto v_reusejp_2023_;
}
v_reusejp_2023_:
{
lean_object* v___x_2025_; 
v___x_2025_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2025_, 0, v___x_2024_);
return v___x_2025_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__3___boxed(lean_object* v_val_2028_, lean_object* v_x_2029_, lean_object* v___y_2030_){
_start:
{
lean_object* v_res_2031_; 
v_res_2031_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__3(v_val_2028_, v_x_2029_);
return v_res_2031_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__2(lean_object* v_leftover_2036_, lean_object* v_ending_2037_, lean_object* v_knownSize_2038_, uint8_t v___x_2039_, lean_object* v___f_2040_, lean_object* v_____r_2041_, lean_object* v___y_2042_){
_start:
{
if (lean_obj_tag(v_leftover_2036_) == 0)
{
lean_object* v___x_2044_; lean_object* v___f_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v___x_2048_; 
lean_dec_ref(v___f_2040_);
v___x_2044_ = lean_box(v___x_2039_);
lean_inc(v___y_2042_);
v___f_2045_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__1___boxed), 6, 4);
lean_closure_set(v___f_2045_, 0, v_ending_2037_);
lean_closure_set(v___f_2045_, 1, v_knownSize_2038_);
lean_closure_set(v___f_2045_, 2, v___x_2044_);
lean_closure_set(v___f_2045_, 3, v___y_2042_);
v___x_2046_ = lean_unsigned_to_nat(0u);
v___x_2047_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__2___closed__1));
v___x_2048_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2046_, v___x_2039_, v___x_2047_, v___f_2045_);
return v___x_2048_;
}
else
{
lean_object* v_val_2049_; lean_object* v___x_2051_; uint8_t v_isShared_2052_; uint8_t v_isSharedCheck_2095_; 
v_val_2049_ = lean_ctor_get(v_leftover_2036_, 0);
v_isSharedCheck_2095_ = !lean_is_exclusive(v_leftover_2036_);
if (v_isSharedCheck_2095_ == 0)
{
v___x_2051_ = v_leftover_2036_;
v_isShared_2052_ = v_isSharedCheck_2095_;
goto v_resetjp_2050_;
}
else
{
lean_inc(v_val_2049_);
lean_dec(v_leftover_2036_);
v___x_2051_ = lean_box(0);
v_isShared_2052_ = v_isSharedCheck_2095_;
goto v_resetjp_2050_;
}
v_resetjp_2050_:
{
lean_object* v___x_2053_; lean_object* v___f_2054_; lean_object* v___f_2055_; lean_object* v___x_2056_; lean_object* v___x_2057_; lean_object* v___x_2058_; lean_object* v___x_2059_; lean_object* v___x_2060_; lean_object* v___y_2062_; 
v___x_2053_ = lean_box(v___x_2039_);
lean_inc(v___y_2042_);
v___f_2054_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__1___boxed), 6, 4);
lean_closure_set(v___f_2054_, 0, v_ending_2037_);
lean_closure_set(v___f_2054_, 1, v_knownSize_2038_);
lean_closure_set(v___f_2054_, 2, v___x_2053_);
lean_closure_set(v___f_2054_, 3, v___y_2042_);
v___f_2055_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__3___boxed), 3, 1);
lean_closure_set(v___f_2055_, 0, v_val_2049_);
v___x_2056_ = lean_unsigned_to_nat(0u);
v___x_2057_ = lean_io_promise_new();
v___x_2058_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2058_, 0, v___x_2057_);
v___x_2059_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2059_, 0, v___x_2058_);
v___x_2060_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2056_, v___x_2039_, v___x_2059_, v___f_2055_);
if (lean_obj_tag(v___x_2060_) == 0)
{
lean_object* v_a_2065_; 
lean_dec_ref(v___f_2040_);
v_a_2065_ = lean_ctor_get(v___x_2060_, 0);
lean_inc(v_a_2065_);
lean_dec_ref_known(v___x_2060_, 1);
if (lean_obj_tag(v_a_2065_) == 0)
{
lean_object* v_a_2066_; lean_object* v___x_2068_; uint8_t v_isShared_2069_; uint8_t v_isSharedCheck_2073_; 
lean_del_object(v___x_2051_);
v_a_2066_ = lean_ctor_get(v_a_2065_, 0);
v_isSharedCheck_2073_ = !lean_is_exclusive(v_a_2065_);
if (v_isSharedCheck_2073_ == 0)
{
v___x_2068_ = v_a_2065_;
v_isShared_2069_ = v_isSharedCheck_2073_;
goto v_resetjp_2067_;
}
else
{
lean_inc(v_a_2066_);
lean_dec(v_a_2065_);
v___x_2068_ = lean_box(0);
v_isShared_2069_ = v_isSharedCheck_2073_;
goto v_resetjp_2067_;
}
v_resetjp_2067_:
{
lean_object* v___x_2071_; 
if (v_isShared_2069_ == 0)
{
v___x_2071_ = v___x_2068_;
goto v_reusejp_2070_;
}
else
{
lean_object* v_reuseFailAlloc_2072_; 
v_reuseFailAlloc_2072_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2072_, 0, v_a_2066_);
v___x_2071_ = v_reuseFailAlloc_2072_;
goto v_reusejp_2070_;
}
v_reusejp_2070_:
{
v___y_2062_ = v___x_2071_;
goto v___jp_2061_;
}
}
}
else
{
lean_object* v_a_2074_; lean_object* v___x_2076_; uint8_t v_isShared_2077_; uint8_t v_isSharedCheck_2084_; 
v_a_2074_ = lean_ctor_get(v_a_2065_, 0);
v_isSharedCheck_2084_ = !lean_is_exclusive(v_a_2065_);
if (v_isSharedCheck_2084_ == 0)
{
v___x_2076_ = v_a_2065_;
v_isShared_2077_ = v_isSharedCheck_2084_;
goto v_resetjp_2075_;
}
else
{
lean_inc(v_a_2074_);
lean_dec(v_a_2065_);
v___x_2076_ = lean_box(0);
v_isShared_2077_ = v_isSharedCheck_2084_;
goto v_resetjp_2075_;
}
v_resetjp_2075_:
{
lean_object* v___x_2079_; 
if (v_isShared_2052_ == 0)
{
lean_ctor_set(v___x_2051_, 0, v_a_2074_);
v___x_2079_ = v___x_2051_;
goto v_reusejp_2078_;
}
else
{
lean_object* v_reuseFailAlloc_2083_; 
v_reuseFailAlloc_2083_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2083_, 0, v_a_2074_);
v___x_2079_ = v_reuseFailAlloc_2083_;
goto v_reusejp_2078_;
}
v_reusejp_2078_:
{
lean_object* v___x_2081_; 
if (v_isShared_2077_ == 0)
{
lean_ctor_set(v___x_2076_, 0, v___x_2079_);
v___x_2081_ = v___x_2076_;
goto v_reusejp_2080_;
}
else
{
lean_object* v_reuseFailAlloc_2082_; 
v_reuseFailAlloc_2082_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2082_, 0, v___x_2079_);
v___x_2081_ = v_reuseFailAlloc_2082_;
goto v_reusejp_2080_;
}
v_reusejp_2080_:
{
v___y_2062_ = v___x_2081_;
goto v___jp_2061_;
}
}
}
}
}
else
{
lean_object* v_a_2085_; lean_object* v___x_2087_; uint8_t v_isShared_2088_; uint8_t v_isSharedCheck_2094_; 
lean_del_object(v___x_2051_);
v_a_2085_ = lean_ctor_get(v___x_2060_, 0);
v_isSharedCheck_2094_ = !lean_is_exclusive(v___x_2060_);
if (v_isSharedCheck_2094_ == 0)
{
v___x_2087_ = v___x_2060_;
v_isShared_2088_ = v_isSharedCheck_2094_;
goto v_resetjp_2086_;
}
else
{
lean_inc(v_a_2085_);
lean_dec(v___x_2060_);
v___x_2087_ = lean_box(0);
v_isShared_2088_ = v_isSharedCheck_2094_;
goto v_resetjp_2086_;
}
v_resetjp_2086_:
{
lean_object* v___x_2089_; lean_object* v___x_2091_; 
v___x_2089_ = lean_task_map(v___f_2040_, v_a_2085_, v___x_2056_, v___x_2039_);
if (v_isShared_2088_ == 0)
{
lean_ctor_set(v___x_2087_, 0, v___x_2089_);
v___x_2091_ = v___x_2087_;
goto v_reusejp_2090_;
}
else
{
lean_object* v_reuseFailAlloc_2093_; 
v_reuseFailAlloc_2093_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2093_, 0, v___x_2089_);
v___x_2091_ = v_reuseFailAlloc_2093_;
goto v_reusejp_2090_;
}
v_reusejp_2090_:
{
lean_object* v___x_2092_; 
v___x_2092_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2056_, v___x_2039_, v___x_2091_, v___f_2054_);
return v___x_2092_;
}
}
}
v___jp_2061_:
{
lean_object* v___x_2063_; lean_object* v___x_2064_; 
v___x_2063_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2063_, 0, v___y_2062_);
v___x_2064_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2056_, v___x_2039_, v___x_2063_, v___f_2054_);
return v___x_2064_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__2___boxed(lean_object* v_leftover_2096_, lean_object* v_ending_2097_, lean_object* v_knownSize_2098_, lean_object* v___x_2099_, lean_object* v___f_2100_, lean_object* v_____r_2101_, lean_object* v___y_2102_, lean_object* v___y_2103_){
_start:
{
uint8_t v___x_13439__boxed_2104_; lean_object* v_res_2105_; 
v___x_13439__boxed_2104_ = lean_unbox(v___x_2099_);
v_res_2105_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__2(v_leftover_2096_, v_ending_2097_, v_knownSize_2098_, v___x_13439__boxed_2104_, v___f_2100_, v_____r_2101_, v___y_2102_);
lean_dec(v___y_2102_);
return v_res_2105_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4___lam__0(lean_object* v_lose_2106_, lean_object* v___y_2107_, lean_object* v___x_2108_, lean_object* v_promise_2109_, lean_object* v_x_2110_){
_start:
{
if (lean_obj_tag(v_x_2110_) == 0)
{
lean_object* v_a_2112_; lean_object* v___x_2114_; uint8_t v_isShared_2115_; uint8_t v_isSharedCheck_2120_; 
lean_dec_ref(v_lose_2106_);
v_a_2112_ = lean_ctor_get(v_x_2110_, 0);
v_isSharedCheck_2120_ = !lean_is_exclusive(v_x_2110_);
if (v_isSharedCheck_2120_ == 0)
{
v___x_2114_ = v_x_2110_;
v_isShared_2115_ = v_isSharedCheck_2120_;
goto v_resetjp_2113_;
}
else
{
lean_inc(v_a_2112_);
lean_dec(v_x_2110_);
v___x_2114_ = lean_box(0);
v_isShared_2115_ = v_isSharedCheck_2120_;
goto v_resetjp_2113_;
}
v_resetjp_2113_:
{
lean_object* v___x_2117_; 
if (v_isShared_2115_ == 0)
{
v___x_2117_ = v___x_2114_;
goto v_reusejp_2116_;
}
else
{
lean_object* v_reuseFailAlloc_2119_; 
v_reuseFailAlloc_2119_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2119_, 0, v_a_2112_);
v___x_2117_ = v_reuseFailAlloc_2119_;
goto v_reusejp_2116_;
}
v_reusejp_2116_:
{
lean_object* v___x_2118_; 
v___x_2118_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2118_, 0, v___x_2117_);
return v___x_2118_;
}
}
}
else
{
lean_object* v_a_2121_; lean_object* v___x_2123_; uint8_t v_isShared_2124_; uint8_t v_isSharedCheck_2133_; 
v_a_2121_ = lean_ctor_get(v_x_2110_, 0);
v_isSharedCheck_2133_ = !lean_is_exclusive(v_x_2110_);
if (v_isSharedCheck_2133_ == 0)
{
v___x_2123_ = v_x_2110_;
v_isShared_2124_ = v_isSharedCheck_2133_;
goto v_resetjp_2122_;
}
else
{
lean_inc(v_a_2121_);
lean_dec(v_x_2110_);
v___x_2123_ = lean_box(0);
v_isShared_2124_ = v_isSharedCheck_2133_;
goto v_resetjp_2122_;
}
v_resetjp_2122_:
{
uint8_t v___x_2125_; 
v___x_2125_ = lean_unbox(v_a_2121_);
lean_dec(v_a_2121_);
if (v___x_2125_ == 0)
{
lean_object* v___x_2126_; 
lean_del_object(v___x_2123_);
lean_inc(v___y_2107_);
v___x_2126_ = lean_apply_2(v_lose_2106_, v___y_2107_, lean_box(0));
return v___x_2126_;
}
else
{
lean_object* v___x_2128_; 
lean_dec_ref(v_lose_2106_);
if (v_isShared_2124_ == 0)
{
lean_ctor_set(v___x_2123_, 0, v___x_2108_);
v___x_2128_ = v___x_2123_;
goto v_reusejp_2127_;
}
else
{
lean_object* v_reuseFailAlloc_2132_; 
v_reuseFailAlloc_2132_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2132_, 0, v___x_2108_);
v___x_2128_ = v_reuseFailAlloc_2132_;
goto v_reusejp_2127_;
}
v_reusejp_2127_:
{
lean_object* v___x_2129_; lean_object* v___x_2130_; lean_object* v___x_2131_; 
v___x_2129_ = lean_io_promise_resolve(v___x_2128_, v_promise_2109_);
v___x_2130_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2130_, 0, v___x_2129_);
v___x_2131_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2131_, 0, v___x_2130_);
return v___x_2131_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4___lam__0___boxed(lean_object* v_lose_2134_, lean_object* v___y_2135_, lean_object* v___x_2136_, lean_object* v_promise_2137_, lean_object* v_x_2138_, lean_object* v___y_2139_){
_start:
{
lean_object* v_res_2140_; 
v_res_2140_ = l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4___lam__0(v_lose_2134_, v___y_2135_, v___x_2136_, v_promise_2137_, v_x_2138_);
lean_dec(v_promise_2137_);
lean_dec(v___y_2135_);
return v_res_2140_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4(lean_object* v_w_2141_, lean_object* v_lose_2142_, lean_object* v___y_2143_){
_start:
{
lean_object* v_finished_2145_; lean_object* v_promise_2146_; lean_object* v___x_2147_; lean_object* v___f_2148_; lean_object* v___x_2149_; uint8_t v___x_2150_; lean_object* v___x_2151_; uint8_t v___y_2153_; uint8_t v___x_2161_; 
v_finished_2145_ = lean_ctor_get(v_w_2141_, 0);
lean_inc(v_finished_2145_);
v_promise_2146_ = lean_ctor_get(v_w_2141_, 1);
lean_inc(v_promise_2146_);
lean_dec_ref(v_w_2141_);
v___x_2147_ = lean_box(0);
lean_inc(v___y_2143_);
v___f_2148_ = lean_alloc_closure((void*)(l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4___lam__0___boxed), 6, 4);
lean_closure_set(v___f_2148_, 0, v_lose_2142_);
lean_closure_set(v___f_2148_, 1, v___y_2143_);
lean_closure_set(v___f_2148_, 2, v___x_2147_);
lean_closure_set(v___f_2148_, 3, v_promise_2146_);
v___x_2149_ = lean_unsigned_to_nat(0u);
v___x_2150_ = 0;
v___x_2151_ = lean_st_ref_take(v_finished_2145_);
v___x_2161_ = lean_unbox(v___x_2151_);
lean_dec(v___x_2151_);
if (v___x_2161_ == 0)
{
uint8_t v___x_2162_; 
v___x_2162_ = 1;
v___y_2153_ = v___x_2162_;
goto v___jp_2152_;
}
else
{
v___y_2153_ = v___x_2150_;
goto v___jp_2152_;
}
v___jp_2152_:
{
uint8_t v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; 
v___x_2154_ = 1;
v___x_2155_ = lean_box(v___x_2154_);
v___x_2156_ = lean_st_ref_put(v_finished_2145_, v___x_2155_);
lean_dec(v_finished_2145_);
v___x_2157_ = lean_box(v___y_2153_);
v___x_2158_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2158_, 0, v___x_2157_);
v___x_2159_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2159_, 0, v___x_2158_);
v___x_2160_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2149_, v___x_2150_, v___x_2159_, v___f_2148_);
return v___x_2160_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4___boxed(lean_object* v_w_2163_, lean_object* v_lose_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_){
_start:
{
lean_object* v_res_2167_; 
v_res_2167_ = l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4(v_w_2163_, v_lose_2164_, v___y_2165_);
lean_dec(v___y_2165_);
return v_res_2167_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__7(lean_object* v___x_2168_, lean_object* v___y_2169_){
_start:
{
lean_object* v___x_2171_; lean_object* v___x_2172_; 
v___x_2171_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2171_, 0, v___x_2168_);
v___x_2172_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2172_, 0, v___x_2171_);
return v___x_2172_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__7___boxed(lean_object* v___x_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_){
_start:
{
lean_object* v_res_2176_; 
v_res_2176_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__7(v___x_2173_, v___y_2174_);
lean_dec(v___y_2174_);
return v_res_2176_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6(lean_object* v_closedWaiter_2179_, lean_object* v___f_2180_, uint8_t v___x_2181_, lean_object* v_____r_2182_, lean_object* v___y_2183_){
_start:
{
if (lean_obj_tag(v_closedWaiter_2179_) == 1)
{
lean_object* v_val_2185_; lean_object* v___f_2186_; lean_object* v___f_2187_; lean_object* v___x_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; 
v_val_2185_ = lean_ctor_get(v_closedWaiter_2179_, 0);
lean_inc(v_val_2185_);
lean_dec_ref_known(v_closedWaiter_2179_, 1);
lean_inc(v___y_2183_);
v___f_2186_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__4___boxed), 4, 2);
lean_closure_set(v___f_2186_, 0, v___f_2180_);
lean_closure_set(v___f_2186_, 1, v___y_2183_);
v___f_2187_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6___closed__0));
v___x_2188_ = lean_unsigned_to_nat(0u);
v___x_2189_ = l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4(v_val_2185_, v___f_2187_, v___y_2183_);
v___x_2190_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2188_, v___x_2181_, v___x_2189_, v___f_2186_);
return v___x_2190_;
}
else
{
lean_object* v___x_2191_; lean_object* v___x_2192_; 
lean_dec(v_closedWaiter_2179_);
v___x_2191_ = lean_box(0);
lean_inc(v___y_2183_);
v___x_2192_ = lean_apply_3(v___f_2180_, v___x_2191_, v___y_2183_, lean_box(0));
return v___x_2192_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6___boxed(lean_object* v_closedWaiter_2193_, lean_object* v___f_2194_, lean_object* v___x_2195_, lean_object* v_____r_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_){
_start:
{
uint8_t v___x_13674__boxed_2199_; lean_object* v_res_2200_; 
v___x_13674__boxed_2199_ = lean_unbox(v___x_2195_);
v_res_2200_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6(v_closedWaiter_2193_, v___f_2194_, v___x_13674__boxed_2199_, v_____r_2196_, v___y_2197_);
lean_dec(v___y_2197_);
return v_res_2200_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__5(lean_object* v_pendingProducer_2201_, lean_object* v___f_2202_, uint8_t v___x_2203_, lean_object* v_____r_2204_, lean_object* v___y_2205_){
_start:
{
if (lean_obj_tag(v_pendingProducer_2201_) == 1)
{
lean_object* v_val_2207_; lean_object* v_done_2208_; lean_object* v___f_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; 
v_val_2207_ = lean_ctor_get(v_pendingProducer_2201_, 0);
v_done_2208_ = lean_ctor_get(v_val_2207_, 1);
lean_inc(v___y_2205_);
v___f_2209_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__4___boxed), 4, 2);
lean_closure_set(v___f_2209_, 0, v___f_2202_);
lean_closure_set(v___f_2209_, 1, v___y_2205_);
v___x_2210_ = lean_unsigned_to_nat(0u);
v___x_2211_ = lean_box(v___x_2203_);
v___x_2212_ = lean_io_promise_resolve(v___x_2211_, v_done_2208_);
v___x_2213_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_2214_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2210_, v___x_2203_, v___x_2213_, v___f_2209_);
return v___x_2214_;
}
else
{
lean_object* v___x_2215_; lean_object* v___x_2216_; 
v___x_2215_ = lean_box(0);
lean_inc(v___y_2205_);
v___x_2216_ = lean_apply_3(v___f_2202_, v___x_2215_, v___y_2205_, lean_box(0));
return v___x_2216_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__5___boxed(lean_object* v_pendingProducer_2217_, lean_object* v___f_2218_, lean_object* v___x_2219_, lean_object* v_____r_2220_, lean_object* v___y_2221_, lean_object* v___y_2222_){
_start:
{
uint8_t v___x_13711__boxed_2223_; lean_object* v_res_2224_; 
v___x_13711__boxed_2223_ = lean_unbox(v___x_2219_);
v_res_2224_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__5(v_pendingProducer_2217_, v___f_2218_, v___x_13711__boxed_2223_, v_____r_2220_, v___y_2221_);
lean_dec(v___y_2221_);
lean_dec(v_pendingProducer_2217_);
return v_res_2224_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__9(lean_object* v_ending_2225_, uint8_t v___x_2226_, lean_object* v___f_2227_, lean_object* v_pendingProducer_2228_, lean_object* v_closedWaiter_2229_, lean_object* v_interestWaiter_2230_, lean_object* v_____r_2231_, lean_object* v_leftover_2232_, lean_object* v_knownSize_2233_, lean_object* v___y_2234_){
_start:
{
lean_object* v___x_2236_; lean_object* v___f_2237_; lean_object* v___x_2238_; lean_object* v___f_2239_; lean_object* v___x_2240_; lean_object* v___f_2241_; 
v___x_2236_ = lean_box(v___x_2226_);
v___f_2237_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__2___boxed), 8, 5);
lean_closure_set(v___f_2237_, 0, v_leftover_2232_);
lean_closure_set(v___f_2237_, 1, v_ending_2225_);
lean_closure_set(v___f_2237_, 2, v_knownSize_2233_);
lean_closure_set(v___f_2237_, 3, v___x_2236_);
lean_closure_set(v___f_2237_, 4, v___f_2227_);
v___x_2238_ = lean_box(v___x_2226_);
v___f_2239_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__5___boxed), 6, 3);
lean_closure_set(v___f_2239_, 0, v_pendingProducer_2228_);
lean_closure_set(v___f_2239_, 1, v___f_2237_);
lean_closure_set(v___f_2239_, 2, v___x_2238_);
v___x_2240_ = lean_box(v___x_2226_);
lean_inc_ref(v___f_2239_);
lean_inc(v_closedWaiter_2229_);
v___f_2241_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6___boxed), 6, 3);
lean_closure_set(v___f_2241_, 0, v_closedWaiter_2229_);
lean_closure_set(v___f_2241_, 1, v___f_2239_);
lean_closure_set(v___f_2241_, 2, v___x_2240_);
if (lean_obj_tag(v_interestWaiter_2230_) == 1)
{
lean_object* v_val_2242_; lean_object* v___f_2243_; lean_object* v___x_2244_; uint8_t v___x_2245_; lean_object* v___x_2246_; lean_object* v___x_2247_; 
lean_dec_ref(v___f_2239_);
lean_dec(v_closedWaiter_2229_);
v_val_2242_ = lean_ctor_get(v_interestWaiter_2230_, 0);
lean_inc(v___y_2234_);
v___f_2243_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__4___boxed), 4, 2);
lean_closure_set(v___f_2243_, 0, v___f_2241_);
lean_closure_set(v___f_2243_, 1, v___y_2234_);
v___x_2244_ = lean_unsigned_to_nat(0u);
v___x_2245_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_resolveInterestWaiter(v_val_2242_, v___x_2226_);
v___x_2246_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_2247_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2244_, v___x_2226_, v___x_2246_, v___f_2243_);
return v___x_2247_;
}
else
{
lean_object* v___x_2248_; lean_object* v___x_2249_; 
lean_dec_ref(v___f_2241_);
v___x_2248_ = lean_box(0);
v___x_2249_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6(v_closedWaiter_2229_, v___f_2239_, v___x_2226_, v___x_2248_, v___y_2234_);
return v___x_2249_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__9___boxed(lean_object* v_ending_2250_, lean_object* v___x_2251_, lean_object* v___f_2252_, lean_object* v_pendingProducer_2253_, lean_object* v_closedWaiter_2254_, lean_object* v_interestWaiter_2255_, lean_object* v_____r_2256_, lean_object* v_leftover_2257_, lean_object* v_knownSize_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_){
_start:
{
uint8_t v___x_13749__boxed_2261_; lean_object* v_res_2262_; 
v___x_13749__boxed_2261_ = lean_unbox(v___x_2251_);
v_res_2262_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__9(v_ending_2250_, v___x_13749__boxed_2261_, v___f_2252_, v_pendingProducer_2253_, v_closedWaiter_2254_, v_interestWaiter_2255_, v_____r_2256_, v_leftover_2257_, v_knownSize_2258_, v___y_2259_);
lean_dec(v___y_2259_);
lean_dec(v_interestWaiter_2255_);
return v_res_2262_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__10(lean_object* v___f_2263_, lean_object* v___y_2264_, lean_object* v_knownSize_2265_, lean_object* v_a_2266_, lean_object* v_val_2267_, lean_object* v_x_2268_){
_start:
{
if (lean_obj_tag(v_x_2268_) == 0)
{
lean_object* v_a_2270_; lean_object* v___x_2272_; uint8_t v_isShared_2273_; uint8_t v_isSharedCheck_2278_; 
lean_dec(v_knownSize_2265_);
lean_dec(v___y_2264_);
lean_dec_ref(v___f_2263_);
v_a_2270_ = lean_ctor_get(v_x_2268_, 0);
v_isSharedCheck_2278_ = !lean_is_exclusive(v_x_2268_);
if (v_isSharedCheck_2278_ == 0)
{
v___x_2272_ = v_x_2268_;
v_isShared_2273_ = v_isSharedCheck_2278_;
goto v_resetjp_2271_;
}
else
{
lean_inc(v_a_2270_);
lean_dec(v_x_2268_);
v___x_2272_ = lean_box(0);
v_isShared_2273_ = v_isSharedCheck_2278_;
goto v_resetjp_2271_;
}
v_resetjp_2271_:
{
lean_object* v___x_2275_; 
if (v_isShared_2273_ == 0)
{
v___x_2275_ = v___x_2272_;
goto v_reusejp_2274_;
}
else
{
lean_object* v_reuseFailAlloc_2277_; 
v_reuseFailAlloc_2277_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2277_, 0, v_a_2270_);
v___x_2275_ = v_reuseFailAlloc_2277_;
goto v_reusejp_2274_;
}
v_reusejp_2274_:
{
lean_object* v___x_2276_; 
v___x_2276_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2276_, 0, v___x_2275_);
return v___x_2276_;
}
}
}
else
{
lean_object* v_a_2279_; uint8_t v___x_2280_; 
v_a_2279_ = lean_ctor_get(v_x_2268_, 0);
lean_inc(v_a_2279_);
lean_dec_ref_known(v_x_2268_, 1);
v___x_2280_ = lean_unbox(v_a_2279_);
lean_dec(v_a_2279_);
if (v___x_2280_ == 0)
{
lean_object* v___x_2281_; lean_object* v___x_2282_; 
v___x_2281_ = lean_box(0);
lean_inc(v_a_2266_);
v___x_2282_ = lean_apply_5(v___f_2263_, v___x_2281_, v___y_2264_, v_knownSize_2265_, v_a_2266_, lean_box(0));
return v___x_2282_;
}
else
{
lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; lean_object* v___x_2286_; 
lean_dec(v___y_2264_);
v___x_2283_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize(v_knownSize_2265_, v_val_2267_);
v___x_2284_ = lean_box(0);
v___x_2285_ = lean_box(0);
lean_inc(v_a_2266_);
v___x_2286_ = lean_apply_5(v___f_2263_, v___x_2285_, v___x_2284_, v___x_2283_, v_a_2266_, lean_box(0));
return v___x_2286_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__10___boxed(lean_object* v___f_2287_, lean_object* v___y_2288_, lean_object* v_knownSize_2289_, lean_object* v_a_2290_, lean_object* v_val_2291_, lean_object* v_x_2292_, lean_object* v___y_2293_){
_start:
{
lean_object* v_res_2294_; 
v_res_2294_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__10(v___f_2287_, v___y_2288_, v_knownSize_2289_, v_a_2290_, v_val_2291_, v_x_2292_);
lean_dec_ref(v_val_2291_);
lean_dec(v_a_2290_);
return v_res_2294_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__11(lean_object* v_ending_2295_, lean_object* v___f_2296_, lean_object* v_a_2297_, lean_object* v_x_2298_){
_start:
{
if (lean_obj_tag(v_x_2298_) == 0)
{
lean_object* v_a_2300_; lean_object* v___x_2302_; uint8_t v_isShared_2303_; uint8_t v_isSharedCheck_2308_; 
lean_dec_ref(v___f_2296_);
lean_dec(v_ending_2295_);
v_a_2300_ = lean_ctor_get(v_x_2298_, 0);
v_isSharedCheck_2308_ = !lean_is_exclusive(v_x_2298_);
if (v_isSharedCheck_2308_ == 0)
{
v___x_2302_ = v_x_2298_;
v_isShared_2303_ = v_isSharedCheck_2308_;
goto v_resetjp_2301_;
}
else
{
lean_inc(v_a_2300_);
lean_dec(v_x_2298_);
v___x_2302_ = lean_box(0);
v_isShared_2303_ = v_isSharedCheck_2308_;
goto v_resetjp_2301_;
}
v_resetjp_2301_:
{
lean_object* v___x_2305_; 
if (v_isShared_2303_ == 0)
{
v___x_2305_ = v___x_2302_;
goto v_reusejp_2304_;
}
else
{
lean_object* v_reuseFailAlloc_2307_; 
v_reuseFailAlloc_2307_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2307_, 0, v_a_2300_);
v___x_2305_ = v_reuseFailAlloc_2307_;
goto v_reusejp_2304_;
}
v_reusejp_2304_:
{
lean_object* v___x_2306_; 
v___x_2306_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2306_, 0, v___x_2305_);
return v___x_2306_;
}
}
}
else
{
lean_object* v_a_2309_; lean_object* v___x_2311_; uint8_t v_isShared_2312_; uint8_t v_isSharedCheck_2386_; 
v_a_2309_ = lean_ctor_get(v_x_2298_, 0);
v_isSharedCheck_2386_ = !lean_is_exclusive(v_x_2298_);
if (v_isSharedCheck_2386_ == 0)
{
v___x_2311_ = v_x_2298_;
v_isShared_2312_ = v_isSharedCheck_2386_;
goto v_resetjp_2310_;
}
else
{
lean_inc(v_a_2309_);
lean_dec(v_x_2298_);
v___x_2311_ = lean_box(0);
v_isShared_2312_ = v_isSharedCheck_2386_;
goto v_resetjp_2310_;
}
v_resetjp_2310_:
{
lean_object* v_ended_2313_; 
v_ended_2313_ = lean_ctor_get(v_a_2309_, 4);
if (lean_obj_tag(v_ended_2313_) == 0)
{
lean_object* v_pendingProducer_2314_; lean_object* v_pendingConsumer_2315_; lean_object* v_interestWaiter_2316_; lean_object* v_closedWaiter_2317_; lean_object* v_knownSize_2318_; lean_object* v_pendingIncomplete_2319_; uint8_t v___x_2320_; lean_object* v___y_2322_; lean_object* v___y_2323_; lean_object* v___y_2324_; lean_object* v___x_2329_; lean_object* v___f_2330_; lean_object* v___y_2332_; 
v_pendingProducer_2314_ = lean_ctor_get(v_a_2309_, 0);
lean_inc_n(v_pendingProducer_2314_, 2);
v_pendingConsumer_2315_ = lean_ctor_get(v_a_2309_, 1);
lean_inc(v_pendingConsumer_2315_);
v_interestWaiter_2316_ = lean_ctor_get(v_a_2309_, 2);
lean_inc_n(v_interestWaiter_2316_, 2);
v_closedWaiter_2317_ = lean_ctor_get(v_a_2309_, 3);
lean_inc_n(v_closedWaiter_2317_, 2);
v_knownSize_2318_ = lean_ctor_get(v_a_2309_, 5);
lean_inc(v_knownSize_2318_);
v_pendingIncomplete_2319_ = lean_ctor_get(v_a_2309_, 6);
lean_inc(v_pendingIncomplete_2319_);
lean_dec(v_a_2309_);
v___x_2320_ = 0;
v___x_2329_ = lean_box(v___x_2320_);
lean_inc_ref(v___f_2296_);
lean_inc(v_ending_2295_);
v___f_2330_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__9___boxed), 11, 6);
lean_closure_set(v___f_2330_, 0, v_ending_2295_);
lean_closure_set(v___f_2330_, 1, v___x_2329_);
lean_closure_set(v___f_2330_, 2, v___f_2296_);
lean_closure_set(v___f_2330_, 3, v_pendingProducer_2314_);
lean_closure_set(v___f_2330_, 4, v_closedWaiter_2317_);
lean_closure_set(v___f_2330_, 5, v_interestWaiter_2316_);
if (lean_obj_tag(v_pendingProducer_2314_) == 0)
{
if (lean_obj_tag(v_pendingIncomplete_2319_) == 0)
{
lean_object* v___x_2369_; 
v___x_2369_ = lean_box(0);
v___y_2332_ = v___x_2369_;
goto v___jp_2331_;
}
else
{
lean_object* v_val_2370_; lean_object* v___x_2372_; uint8_t v_isShared_2373_; uint8_t v_isSharedCheck_2383_; 
v_val_2370_ = lean_ctor_get(v_pendingIncomplete_2319_, 0);
v_isSharedCheck_2383_ = !lean_is_exclusive(v_pendingIncomplete_2319_);
if (v_isSharedCheck_2383_ == 0)
{
v___x_2372_ = v_pendingIncomplete_2319_;
v_isShared_2373_ = v_isSharedCheck_2383_;
goto v_resetjp_2371_;
}
else
{
lean_inc(v_val_2370_);
lean_dec(v_pendingIncomplete_2319_);
v___x_2372_ = lean_box(0);
v_isShared_2373_ = v_isSharedCheck_2383_;
goto v_resetjp_2371_;
}
v_resetjp_2371_:
{
lean_object* v___x_2374_; lean_object* v_data_2375_; lean_object* v___x_2376_; lean_object* v___x_2377_; uint8_t v___x_2378_; 
v___x_2374_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Incomplete_toChunk(v_val_2370_);
v_data_2375_ = lean_ctor_get(v___x_2374_, 0);
v___x_2376_ = lean_unsigned_to_nat(0u);
v___x_2377_ = lean_byte_array_size(v_data_2375_);
v___x_2378_ = lean_nat_dec_lt(v___x_2376_, v___x_2377_);
if (v___x_2378_ == 0)
{
lean_object* v___x_2379_; 
lean_dec_ref(v___x_2374_);
lean_del_object(v___x_2372_);
v___x_2379_ = lean_box(0);
v___y_2332_ = v___x_2379_;
goto v___jp_2331_;
}
else
{
lean_object* v___x_2381_; 
if (v_isShared_2373_ == 0)
{
lean_ctor_set(v___x_2372_, 0, v___x_2374_);
v___x_2381_ = v___x_2372_;
goto v_reusejp_2380_;
}
else
{
lean_object* v_reuseFailAlloc_2382_; 
v_reuseFailAlloc_2382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2382_, 0, v___x_2374_);
v___x_2381_ = v_reuseFailAlloc_2382_;
goto v_reusejp_2380_;
}
v_reusejp_2380_:
{
v___y_2332_ = v___x_2381_;
goto v___jp_2331_;
}
}
}
}
}
else
{
lean_object* v___x_2384_; 
lean_dec(v_pendingIncomplete_2319_);
v___x_2384_ = lean_box(0);
v___y_2332_ = v___x_2384_;
goto v___jp_2331_;
}
v___jp_2321_:
{
lean_object* v___x_2325_; uint8_t v___x_2326_; lean_object* v___x_2327_; lean_object* v___x_2328_; 
v___x_2325_ = lean_unsigned_to_nat(0u);
v___x_2326_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve(v___y_2323_, v___y_2324_);
lean_dec_ref(v___y_2323_);
v___x_2327_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_2328_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2325_, v___x_2320_, v___x_2327_, v___y_2322_);
return v___x_2328_;
}
v___jp_2331_:
{
if (lean_obj_tag(v_pendingConsumer_2315_) == 1)
{
lean_dec(v_closedWaiter_2317_);
lean_dec(v_interestWaiter_2316_);
lean_dec(v_pendingProducer_2314_);
lean_dec_ref(v___f_2296_);
if (lean_obj_tag(v___y_2332_) == 0)
{
lean_object* v_val_2333_; lean_object* v___f_2334_; 
v_val_2333_ = lean_ctor_get(v_pendingConsumer_2315_, 0);
lean_inc(v_val_2333_);
lean_dec_ref_known(v_pendingConsumer_2315_, 1);
lean_inc(v_a_2297_);
v___f_2334_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__8___boxed), 6, 4);
lean_closure_set(v___f_2334_, 0, v___f_2330_);
lean_closure_set(v___f_2334_, 1, v___y_2332_);
lean_closure_set(v___f_2334_, 2, v_knownSize_2318_);
lean_closure_set(v___f_2334_, 3, v_a_2297_);
if (lean_obj_tag(v_ending_2295_) == 0)
{
lean_object* v___x_2336_; 
if (v_isShared_2312_ == 0)
{
lean_ctor_set(v___x_2311_, 0, v___y_2332_);
v___x_2336_ = v___x_2311_;
goto v_reusejp_2335_;
}
else
{
lean_object* v_reuseFailAlloc_2337_; 
v_reuseFailAlloc_2337_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2337_, 0, v___y_2332_);
v___x_2336_ = v_reuseFailAlloc_2337_;
goto v_reusejp_2335_;
}
v_reusejp_2335_:
{
v___y_2322_ = v___f_2334_;
v___y_2323_ = v_val_2333_;
v___y_2324_ = v___x_2336_;
goto v___jp_2321_;
}
}
else
{
lean_object* v_err_2338_; lean_object* v___x_2340_; 
v_err_2338_ = lean_ctor_get(v_ending_2295_, 0);
lean_inc(v_err_2338_);
lean_dec_ref_known(v_ending_2295_, 1);
if (v_isShared_2312_ == 0)
{
lean_ctor_set_tag(v___x_2311_, 0);
lean_ctor_set(v___x_2311_, 0, v_err_2338_);
v___x_2340_ = v___x_2311_;
goto v_reusejp_2339_;
}
else
{
lean_object* v_reuseFailAlloc_2341_; 
v_reuseFailAlloc_2341_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2341_, 0, v_err_2338_);
v___x_2340_ = v_reuseFailAlloc_2341_;
goto v_reusejp_2339_;
}
v_reusejp_2339_:
{
v___y_2322_ = v___f_2334_;
v___y_2323_ = v_val_2333_;
v___y_2324_ = v___x_2340_;
goto v___jp_2321_;
}
}
}
else
{
lean_object* v_val_2342_; lean_object* v___x_2344_; uint8_t v_isShared_2345_; uint8_t v_isSharedCheck_2366_; 
lean_dec(v_ending_2295_);
v_val_2342_ = lean_ctor_get(v_pendingConsumer_2315_, 0);
v_isSharedCheck_2366_ = !lean_is_exclusive(v_pendingConsumer_2315_);
if (v_isSharedCheck_2366_ == 0)
{
v___x_2344_ = v_pendingConsumer_2315_;
v_isShared_2345_ = v_isSharedCheck_2366_;
goto v_resetjp_2343_;
}
else
{
lean_inc(v_val_2342_);
lean_dec(v_pendingConsumer_2315_);
v___x_2344_ = lean_box(0);
v_isShared_2345_ = v_isSharedCheck_2366_;
goto v_resetjp_2343_;
}
v_resetjp_2343_:
{
lean_object* v_val_2346_; lean_object* v___f_2347_; lean_object* v___x_2349_; 
v_val_2346_ = lean_ctor_get(v___y_2332_, 0);
lean_inc(v_val_2346_);
lean_inc(v_a_2297_);
lean_inc_ref_n(v___y_2332_, 2);
v___f_2347_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__10___boxed), 7, 5);
lean_closure_set(v___f_2347_, 0, v___f_2330_);
lean_closure_set(v___f_2347_, 1, v___y_2332_);
lean_closure_set(v___f_2347_, 2, v_knownSize_2318_);
lean_closure_set(v___f_2347_, 3, v_a_2297_);
lean_closure_set(v___f_2347_, 4, v_val_2346_);
if (v_isShared_2312_ == 0)
{
lean_ctor_set(v___x_2311_, 0, v___y_2332_);
v___x_2349_ = v___x_2311_;
goto v_reusejp_2348_;
}
else
{
lean_object* v_reuseFailAlloc_2365_; 
v_reuseFailAlloc_2365_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2365_, 0, v___y_2332_);
v___x_2349_ = v_reuseFailAlloc_2365_;
goto v_reusejp_2348_;
}
v_reusejp_2348_:
{
lean_object* v___x_2351_; uint8_t v_isShared_2352_; uint8_t v_isSharedCheck_2363_; 
v_isSharedCheck_2363_ = !lean_is_exclusive(v___y_2332_);
if (v_isSharedCheck_2363_ == 0)
{
lean_object* v_unused_2364_; 
v_unused_2364_ = lean_ctor_get(v___y_2332_, 0);
lean_dec(v_unused_2364_);
v___x_2351_ = v___y_2332_;
v_isShared_2352_ = v_isSharedCheck_2363_;
goto v_resetjp_2350_;
}
else
{
lean_dec(v___y_2332_);
v___x_2351_ = lean_box(0);
v_isShared_2352_ = v_isSharedCheck_2363_;
goto v_resetjp_2350_;
}
v_resetjp_2350_:
{
lean_object* v___x_2353_; uint8_t v___x_2354_; lean_object* v___x_2355_; lean_object* v___x_2357_; 
v___x_2353_ = lean_unsigned_to_nat(0u);
v___x_2354_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve(v_val_2342_, v___x_2349_);
lean_dec(v_val_2342_);
v___x_2355_ = lean_box(v___x_2354_);
if (v_isShared_2352_ == 0)
{
lean_ctor_set(v___x_2351_, 0, v___x_2355_);
v___x_2357_ = v___x_2351_;
goto v_reusejp_2356_;
}
else
{
lean_object* v_reuseFailAlloc_2362_; 
v_reuseFailAlloc_2362_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2362_, 0, v___x_2355_);
v___x_2357_ = v_reuseFailAlloc_2362_;
goto v_reusejp_2356_;
}
v_reusejp_2356_:
{
lean_object* v___x_2359_; 
if (v_isShared_2345_ == 0)
{
lean_ctor_set_tag(v___x_2344_, 0);
lean_ctor_set(v___x_2344_, 0, v___x_2357_);
v___x_2359_ = v___x_2344_;
goto v_reusejp_2358_;
}
else
{
lean_object* v_reuseFailAlloc_2361_; 
v_reuseFailAlloc_2361_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2361_, 0, v___x_2357_);
v___x_2359_ = v_reuseFailAlloc_2361_;
goto v_reusejp_2358_;
}
v_reusejp_2358_:
{
lean_object* v___x_2360_; 
v___x_2360_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2353_, v___x_2320_, v___x_2359_, v___f_2347_);
return v___x_2360_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2367_; lean_object* v___x_2368_; 
lean_dec_ref(v___f_2330_);
lean_dec(v_pendingConsumer_2315_);
lean_del_object(v___x_2311_);
v___x_2367_ = lean_box(0);
v___x_2368_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__9(v_ending_2295_, v___x_2320_, v___f_2296_, v_pendingProducer_2314_, v_closedWaiter_2317_, v_interestWaiter_2316_, v___x_2367_, v___y_2332_, v_knownSize_2318_, v_a_2297_);
lean_dec(v_interestWaiter_2316_);
return v___x_2368_;
}
}
}
else
{
lean_object* v___x_2385_; 
lean_del_object(v___x_2311_);
lean_dec(v_a_2309_);
lean_dec_ref(v___f_2296_);
lean_dec(v_ending_2295_);
v___x_2385_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_2385_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__11___boxed(lean_object* v_ending_2387_, lean_object* v___f_2388_, lean_object* v_a_2389_, lean_object* v_x_2390_, lean_object* v___y_2391_){
_start:
{
lean_object* v_res_2392_; 
v_res_2392_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__11(v_ending_2387_, v___f_2388_, v_a_2389_, v_x_2390_);
lean_dec(v_a_2389_);
return v_res_2392_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3(lean_object* v_ending_2394_, lean_object* v_a_2395_){
_start:
{
lean_object* v___f_2397_; lean_object* v___f_2398_; lean_object* v___x_2399_; uint8_t v___x_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; 
v___f_2397_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___closed__0));
lean_inc(v_a_2395_);
v___f_2398_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__11___boxed), 5, 3);
lean_closure_set(v___f_2398_, 0, v_ending_2394_);
lean_closure_set(v___f_2398_, 1, v___f_2397_);
lean_closure_set(v___f_2398_, 2, v_a_2395_);
v___x_2399_ = lean_unsigned_to_nat(0u);
v___x_2400_ = 0;
v___x_2401_ = lean_st_ref_get(v_a_2395_);
v___x_2402_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2402_, 0, v___x_2401_);
v___x_2403_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2403_, 0, v___x_2402_);
v___x_2404_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2399_, v___x_2400_, v___x_2403_, v___f_2398_);
return v___x_2404_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___boxed(lean_object* v_ending_2405_, lean_object* v_a_2406_, lean_object* v___y_2407_){
_start:
{
lean_object* v_res_2408_; 
v_res_2408_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3(v_ending_2405_, v_a_2406_);
lean_dec(v_a_2406_);
return v_res_2408_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__2(uint8_t v_closeAfterProducer_2409_, lean_object* v___f_2410_, lean_object* v___x_2411_, lean_object* v_a_2412_, uint8_t v___x_2413_, lean_object* v___f_2414_, lean_object* v_x_2415_){
_start:
{
if (lean_obj_tag(v_x_2415_) == 0)
{
lean_object* v_a_2417_; lean_object* v___x_2419_; uint8_t v_isShared_2420_; uint8_t v_isSharedCheck_2425_; 
lean_dec_ref(v___f_2414_);
lean_dec_ref(v___f_2410_);
v_a_2417_ = lean_ctor_get(v_x_2415_, 0);
v_isSharedCheck_2425_ = !lean_is_exclusive(v_x_2415_);
if (v_isSharedCheck_2425_ == 0)
{
v___x_2419_ = v_x_2415_;
v_isShared_2420_ = v_isSharedCheck_2425_;
goto v_resetjp_2418_;
}
else
{
lean_inc(v_a_2417_);
lean_dec(v_x_2415_);
v___x_2419_ = lean_box(0);
v_isShared_2420_ = v_isSharedCheck_2425_;
goto v_resetjp_2418_;
}
v_resetjp_2418_:
{
lean_object* v___x_2422_; 
if (v_isShared_2420_ == 0)
{
v___x_2422_ = v___x_2419_;
goto v_reusejp_2421_;
}
else
{
lean_object* v_reuseFailAlloc_2424_; 
v_reuseFailAlloc_2424_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2424_, 0, v_a_2417_);
v___x_2422_ = v_reuseFailAlloc_2424_;
goto v_reusejp_2421_;
}
v_reusejp_2421_:
{
lean_object* v___x_2423_; 
v___x_2423_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2423_, 0, v___x_2422_);
return v___x_2423_;
}
}
}
else
{
lean_dec_ref_known(v_x_2415_, 1);
if (v_closeAfterProducer_2409_ == 0)
{
lean_object* v___x_2426_; 
lean_dec_ref(v___f_2414_);
lean_inc(v_a_2412_);
v___x_2426_ = lean_apply_3(v___f_2410_, v___x_2411_, v_a_2412_, lean_box(0));
return v___x_2426_;
}
else
{
lean_object* v___x_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; 
lean_dec_ref(v___f_2410_);
v___x_2427_ = lean_box(0);
v___x_2428_ = lean_unsigned_to_nat(0u);
v___x_2429_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3(v___x_2427_, v_a_2412_);
v___x_2430_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2428_, v___x_2413_, v___x_2429_, v___f_2414_);
return v___x_2430_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__2___boxed(lean_object* v_closeAfterProducer_2431_, lean_object* v___f_2432_, lean_object* v___x_2433_, lean_object* v_a_2434_, lean_object* v___x_2435_, lean_object* v___f_2436_, lean_object* v_x_2437_, lean_object* v___y_2438_){
_start:
{
uint8_t v_closeAfterProducer_boxed_2439_; uint8_t v___x_14049__boxed_2440_; lean_object* v_res_2441_; 
v_closeAfterProducer_boxed_2439_ = lean_unbox(v_closeAfterProducer_2431_);
v___x_14049__boxed_2440_ = lean_unbox(v___x_2435_);
v_res_2441_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__2(v_closeAfterProducer_boxed_2439_, v___f_2432_, v___x_2433_, v_a_2434_, v___x_14049__boxed_2440_, v___f_2436_, v_x_2437_);
lean_dec(v_a_2434_);
return v_res_2441_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__3(uint8_t v_closeAfterProducer_2442_, lean_object* v___f_2443_, lean_object* v_a_2444_, uint8_t v___x_2445_, lean_object* v___f_2446_, lean_object* v_done_2447_, lean_object* v_x_2448_){
_start:
{
if (lean_obj_tag(v_x_2448_) == 0)
{
lean_object* v_a_2450_; lean_object* v___x_2452_; uint8_t v_isShared_2453_; uint8_t v_isSharedCheck_2458_; 
lean_dec_ref(v___f_2446_);
lean_dec_ref(v___f_2443_);
v_a_2450_ = lean_ctor_get(v_x_2448_, 0);
v_isSharedCheck_2458_ = !lean_is_exclusive(v_x_2448_);
if (v_isSharedCheck_2458_ == 0)
{
v___x_2452_ = v_x_2448_;
v_isShared_2453_ = v_isSharedCheck_2458_;
goto v_resetjp_2451_;
}
else
{
lean_inc(v_a_2450_);
lean_dec(v_x_2448_);
v___x_2452_ = lean_box(0);
v_isShared_2453_ = v_isSharedCheck_2458_;
goto v_resetjp_2451_;
}
v_resetjp_2451_:
{
lean_object* v___x_2455_; 
if (v_isShared_2453_ == 0)
{
v___x_2455_ = v___x_2452_;
goto v_reusejp_2454_;
}
else
{
lean_object* v_reuseFailAlloc_2457_; 
v_reuseFailAlloc_2457_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2457_, 0, v_a_2450_);
v___x_2455_ = v_reuseFailAlloc_2457_;
goto v_reusejp_2454_;
}
v_reusejp_2454_:
{
lean_object* v___x_2456_; 
v___x_2456_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2456_, 0, v___x_2455_);
return v___x_2456_;
}
}
}
else
{
uint8_t v___x_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; lean_object* v___f_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; 
lean_dec_ref_known(v_x_2448_, 1);
v___x_2459_ = 1;
v___x_2460_ = lean_box(0);
v___x_2461_ = lean_box(v_closeAfterProducer_2442_);
v___x_2462_ = lean_box(v___x_2445_);
lean_inc(v_a_2444_);
v___f_2463_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__2___boxed), 8, 6);
lean_closure_set(v___f_2463_, 0, v___x_2461_);
lean_closure_set(v___f_2463_, 1, v___f_2443_);
lean_closure_set(v___f_2463_, 2, v___x_2460_);
lean_closure_set(v___f_2463_, 3, v_a_2444_);
lean_closure_set(v___f_2463_, 4, v___x_2462_);
lean_closure_set(v___f_2463_, 5, v___f_2446_);
v___x_2464_ = lean_unsigned_to_nat(0u);
v___x_2465_ = lean_box(v___x_2459_);
v___x_2466_ = lean_io_promise_resolve(v___x_2465_, v_done_2447_);
v___x_2467_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_2468_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2464_, v___x_2445_, v___x_2467_, v___f_2463_);
return v___x_2468_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__3___boxed(lean_object* v_closeAfterProducer_2469_, lean_object* v___f_2470_, lean_object* v_a_2471_, lean_object* v___x_2472_, lean_object* v___f_2473_, lean_object* v_done_2474_, lean_object* v_x_2475_, lean_object* v___y_2476_){
_start:
{
uint8_t v_closeAfterProducer_boxed_2477_; uint8_t v___x_14098__boxed_2478_; lean_object* v_res_2479_; 
v_closeAfterProducer_boxed_2477_ = lean_unbox(v_closeAfterProducer_2469_);
v___x_14098__boxed_2478_ = lean_unbox(v___x_2472_);
v_res_2479_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__3(v_closeAfterProducer_boxed_2477_, v___f_2470_, v_a_2471_, v___x_14098__boxed_2478_, v___f_2473_, v_done_2474_, v_x_2475_);
lean_dec(v_done_2474_);
lean_dec(v_a_2471_);
return v_res_2479_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__0(lean_object* v_chunk_2480_, lean_object* v_____r_2481_, lean_object* v___y_2482_){
_start:
{
lean_object* v___x_2484_; lean_object* v___x_2485_; lean_object* v___x_2486_; 
v___x_2484_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2484_, 0, v_chunk_2480_);
v___x_2485_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2485_, 0, v___x_2484_);
v___x_2486_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2486_, 0, v___x_2485_);
return v___x_2486_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__0___boxed(lean_object* v_chunk_2487_, lean_object* v_____r_2488_, lean_object* v___y_2489_, lean_object* v___y_2490_){
_start:
{
lean_object* v_res_2491_; 
v_res_2491_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__0(v_chunk_2487_, v_____r_2488_, v___y_2489_);
lean_dec(v___y_2489_);
return v_res_2491_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4(lean_object* v_a_2494_, lean_object* v_x_2495_){
_start:
{
if (lean_obj_tag(v_x_2495_) == 0)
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
lean_object* v_a_2506_; lean_object* v_pendingProducer_2507_; 
v_a_2506_ = lean_ctor_get(v_x_2495_, 0);
lean_inc(v_a_2506_);
lean_dec_ref_known(v_x_2495_, 1);
v_pendingProducer_2507_ = lean_ctor_get(v_a_2506_, 0);
if (lean_obj_tag(v_pendingProducer_2507_) == 1)
{
lean_object* v_val_2508_; lean_object* v_pendingConsumer_2509_; lean_object* v_interestWaiter_2510_; lean_object* v_closedWaiter_2511_; lean_object* v_ended_2512_; lean_object* v_knownSize_2513_; lean_object* v_pendingIncomplete_2514_; uint8_t v_closeAfterProducer_2515_; lean_object* v___x_2517_; uint8_t v_isShared_2518_; uint8_t v_isSharedCheck_2536_; 
v_val_2508_ = lean_ctor_get(v_pendingProducer_2507_, 0);
lean_inc(v_val_2508_);
v_pendingConsumer_2509_ = lean_ctor_get(v_a_2506_, 1);
v_interestWaiter_2510_ = lean_ctor_get(v_a_2506_, 2);
v_closedWaiter_2511_ = lean_ctor_get(v_a_2506_, 3);
v_ended_2512_ = lean_ctor_get(v_a_2506_, 4);
v_knownSize_2513_ = lean_ctor_get(v_a_2506_, 5);
v_pendingIncomplete_2514_ = lean_ctor_get(v_a_2506_, 6);
v_closeAfterProducer_2515_ = lean_ctor_get_uint8(v_a_2506_, sizeof(void*)*7);
v_isSharedCheck_2536_ = !lean_is_exclusive(v_a_2506_);
if (v_isSharedCheck_2536_ == 0)
{
lean_object* v_unused_2537_; 
v_unused_2537_ = lean_ctor_get(v_a_2506_, 0);
lean_dec(v_unused_2537_);
v___x_2517_ = v_a_2506_;
v_isShared_2518_ = v_isSharedCheck_2536_;
goto v_resetjp_2516_;
}
else
{
lean_inc(v_pendingIncomplete_2514_);
lean_inc(v_knownSize_2513_);
lean_inc(v_ended_2512_);
lean_inc(v_closedWaiter_2511_);
lean_inc(v_interestWaiter_2510_);
lean_inc(v_pendingConsumer_2509_);
lean_dec(v_a_2506_);
v___x_2517_ = lean_box(0);
v_isShared_2518_ = v_isSharedCheck_2536_;
goto v_resetjp_2516_;
}
v_resetjp_2516_:
{
lean_object* v_chunk_2519_; lean_object* v_done_2520_; lean_object* v___x_2521_; lean_object* v___f_2522_; lean_object* v___f_2523_; lean_object* v___x_2524_; uint8_t v___x_2525_; lean_object* v___x_2526_; lean_object* v___x_2527_; lean_object* v___f_2528_; lean_object* v___x_2530_; 
v_chunk_2519_ = lean_ctor_get(v_val_2508_, 0);
lean_inc_ref_n(v_chunk_2519_, 2);
v_done_2520_ = lean_ctor_get(v_val_2508_, 1);
lean_inc(v_done_2520_);
lean_dec(v_val_2508_);
v___x_2521_ = lean_box(0);
v___f_2522_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2522_, 0, v_chunk_2519_);
lean_inc_n(v_a_2494_, 2);
lean_inc_ref(v___f_2522_);
v___f_2523_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2523_, 0, v___f_2522_);
lean_closure_set(v___f_2523_, 1, v_a_2494_);
v___x_2524_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize(v_knownSize_2513_, v_chunk_2519_);
lean_dec_ref(v_chunk_2519_);
v___x_2525_ = 0;
v___x_2526_ = lean_box(v_closeAfterProducer_2515_);
v___x_2527_ = lean_box(v___x_2525_);
v___f_2528_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__3___boxed), 8, 6);
lean_closure_set(v___f_2528_, 0, v___x_2526_);
lean_closure_set(v___f_2528_, 1, v___f_2522_);
lean_closure_set(v___f_2528_, 2, v_a_2494_);
lean_closure_set(v___f_2528_, 3, v___x_2527_);
lean_closure_set(v___f_2528_, 4, v___f_2523_);
lean_closure_set(v___f_2528_, 5, v_done_2520_);
if (v_isShared_2518_ == 0)
{
lean_ctor_set(v___x_2517_, 5, v___x_2524_);
lean_ctor_set(v___x_2517_, 0, v___x_2521_);
v___x_2530_ = v___x_2517_;
goto v_reusejp_2529_;
}
else
{
lean_object* v_reuseFailAlloc_2535_; 
v_reuseFailAlloc_2535_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2535_, 0, v___x_2521_);
lean_ctor_set(v_reuseFailAlloc_2535_, 1, v_pendingConsumer_2509_);
lean_ctor_set(v_reuseFailAlloc_2535_, 2, v_interestWaiter_2510_);
lean_ctor_set(v_reuseFailAlloc_2535_, 3, v_closedWaiter_2511_);
lean_ctor_set(v_reuseFailAlloc_2535_, 4, v_ended_2512_);
lean_ctor_set(v_reuseFailAlloc_2535_, 5, v___x_2524_);
lean_ctor_set(v_reuseFailAlloc_2535_, 6, v_pendingIncomplete_2514_);
v___x_2530_ = v_reuseFailAlloc_2535_;
goto v_reusejp_2529_;
}
v_reusejp_2529_:
{
lean_object* v___x_2531_; lean_object* v___x_2532_; lean_object* v___x_2533_; lean_object* v___x_2534_; 
lean_ctor_set_uint8(v___x_2530_, sizeof(void*)*7, v___x_2525_);
v___x_2531_ = lean_unsigned_to_nat(0u);
v___x_2532_ = lean_st_ref_swap(v_a_2494_, v___x_2530_);
lean_dec(v___x_2532_);
v___x_2533_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_2534_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2531_, v___x_2525_, v___x_2533_, v___f_2528_);
return v___x_2534_;
}
}
}
else
{
lean_object* v___x_2538_; 
lean_dec(v_a_2506_);
v___x_2538_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4___closed__0));
return v___x_2538_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4___boxed(lean_object* v_a_2539_, lean_object* v_x_2540_, lean_object* v___y_2541_){
_start:
{
lean_object* v_res_2542_; 
v_res_2542_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4(v_a_2539_, v_x_2540_);
lean_dec(v_a_2539_);
return v_res_2542_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0(lean_object* v_a_2543_){
_start:
{
lean_object* v___f_2545_; lean_object* v___x_2546_; uint8_t v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; 
lean_inc(v_a_2543_);
v___f_2545_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4___boxed), 3, 1);
lean_closure_set(v___f_2545_, 0, v_a_2543_);
v___x_2546_ = lean_unsigned_to_nat(0u);
v___x_2547_ = 0;
v___x_2548_ = lean_st_ref_get(v_a_2543_);
v___x_2549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2549_, 0, v___x_2548_);
v___x_2550_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2550_, 0, v___x_2549_);
v___x_2551_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2546_, v___x_2547_, v___x_2550_, v___f_2545_);
return v___x_2551_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___boxed(lean_object* v_a_2552_, lean_object* v___y_2553_){
_start:
{
lean_object* v_res_2554_; 
v_res_2554_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0(v_a_2552_);
lean_dec(v_a_2552_);
return v_res_2554_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0(lean_object* v_a_2556_){
_start:
{
lean_object* v___f_2558_; lean_object* v___f_2559_; lean_object* v___x_2560_; uint8_t v___x_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; 
v___f_2558_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___closed__0));
lean_inc(v_a_2556_);
v___f_2559_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2559_, 0, v_a_2556_);
lean_closure_set(v___f_2559_, 1, v___f_2558_);
v___x_2560_ = lean_unsigned_to_nat(0u);
v___x_2561_ = 0;
v___x_2562_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0(v_a_2556_);
v___x_2563_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2560_, v___x_2561_, v___x_2562_, v___f_2559_);
return v___x_2563_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0___boxed(lean_object* v_a_2564_, lean_object* v___y_2565_){
_start:
{
lean_object* v_res_2566_; 
v_res_2566_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0(v_a_2564_);
lean_dec(v_a_2564_);
return v_res_2566_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___lam__1(lean_object* v___y_2567_, lean_object* v___f_2568_, lean_object* v_x_2569_){
_start:
{
if (lean_obj_tag(v_x_2569_) == 0)
{
lean_object* v_a_2571_; lean_object* v___x_2573_; uint8_t v_isShared_2574_; uint8_t v_isSharedCheck_2579_; 
lean_dec_ref(v___f_2568_);
v_a_2571_ = lean_ctor_get(v_x_2569_, 0);
v_isSharedCheck_2579_ = !lean_is_exclusive(v_x_2569_);
if (v_isSharedCheck_2579_ == 0)
{
v___x_2573_ = v_x_2569_;
v_isShared_2574_ = v_isSharedCheck_2579_;
goto v_resetjp_2572_;
}
else
{
lean_inc(v_a_2571_);
lean_dec(v_x_2569_);
v___x_2573_ = lean_box(0);
v_isShared_2574_ = v_isSharedCheck_2579_;
goto v_resetjp_2572_;
}
v_resetjp_2572_:
{
lean_object* v___x_2576_; 
if (v_isShared_2574_ == 0)
{
v___x_2576_ = v___x_2573_;
goto v_reusejp_2575_;
}
else
{
lean_object* v_reuseFailAlloc_2578_; 
v_reuseFailAlloc_2578_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2578_, 0, v_a_2571_);
v___x_2576_ = v_reuseFailAlloc_2578_;
goto v_reusejp_2575_;
}
v_reusejp_2575_:
{
lean_object* v___x_2577_; 
v___x_2577_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2577_, 0, v___x_2576_);
return v___x_2577_;
}
}
}
else
{
lean_object* v___x_2580_; uint8_t v___x_2581_; lean_object* v___x_2582_; lean_object* v___x_2583_; 
lean_dec_ref_known(v_x_2569_, 1);
v___x_2580_ = lean_unsigned_to_nat(0u);
v___x_2581_ = 0;
v___x_2582_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0(v___y_2567_);
v___x_2583_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2580_, v___x_2581_, v___x_2582_, v___f_2568_);
return v___x_2583_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___lam__1___boxed(lean_object* v___y_2584_, lean_object* v___f_2585_, lean_object* v_x_2586_, lean_object* v___y_2587_){
_start:
{
lean_object* v_res_2588_; 
v_res_2588_ = l_Std_Http_Body_Stream_tryRecv___lam__1(v___y_2584_, v___f_2585_, v_x_2586_);
lean_dec(v___y_2584_);
return v_res_2588_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___lam__2(lean_object* v___f_2589_, lean_object* v___y_2590_){
_start:
{
lean_object* v___f_2592_; lean_object* v___x_2593_; uint8_t v___x_2594_; lean_object* v___x_2595_; lean_object* v___x_2596_; 
lean_inc(v___y_2590_);
v___f_2592_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_tryRecv___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2592_, 0, v___y_2590_);
lean_closure_set(v___f_2592_, 1, v___f_2589_);
v___x_2593_ = lean_unsigned_to_nat(0u);
v___x_2594_ = 0;
v___x_2595_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_2590_);
v___x_2596_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2593_, v___x_2594_, v___x_2595_, v___f_2592_);
return v___x_2596_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___lam__2___boxed(lean_object* v___f_2597_, lean_object* v___y_2598_, lean_object* v___y_2599_){
_start:
{
lean_object* v_res_2600_; 
v_res_2600_ = l_Std_Http_Body_Stream_tryRecv___lam__2(v___f_2597_, v___y_2598_);
lean_dec(v___y_2598_);
return v_res_2600_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv(lean_object* v_stream_2604_){
_start:
{
lean_object* v___f_2606_; lean_object* v___x_2607_; 
v___f_2606_ = ((lean_object*)(l_Std_Http_Body_Stream_tryRecv___closed__1));
v___x_2607_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_2604_, v___f_2606_);
return v___x_2607_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecv___boxed(lean_object* v_stream_2608_, lean_object* v_a_2609_){
_start:
{
lean_object* v_res_2610_; 
v_res_2610_ = l_Std_Http_Body_Stream_tryRecv(v_stream_2608_);
return v_res_2610_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0___lam__0(lean_object* v_x_2611_){
_start:
{
uint8_t v___y_2614_; 
if (lean_obj_tag(v_x_2611_) == 0)
{
lean_object* v_a_2618_; lean_object* v___x_2620_; uint8_t v_isShared_2621_; uint8_t v_isSharedCheck_2626_; 
v_a_2618_ = lean_ctor_get(v_x_2611_, 0);
v_isSharedCheck_2626_ = !lean_is_exclusive(v_x_2611_);
if (v_isSharedCheck_2626_ == 0)
{
v___x_2620_ = v_x_2611_;
v_isShared_2621_ = v_isSharedCheck_2626_;
goto v_resetjp_2619_;
}
else
{
lean_inc(v_a_2618_);
lean_dec(v_x_2611_);
v___x_2620_ = lean_box(0);
v_isShared_2621_ = v_isSharedCheck_2626_;
goto v_resetjp_2619_;
}
v_resetjp_2619_:
{
lean_object* v___x_2623_; 
if (v_isShared_2621_ == 0)
{
v___x_2623_ = v___x_2620_;
goto v_reusejp_2622_;
}
else
{
lean_object* v_reuseFailAlloc_2625_; 
v_reuseFailAlloc_2625_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2625_, 0, v_a_2618_);
v___x_2623_ = v_reuseFailAlloc_2625_;
goto v_reusejp_2622_;
}
v_reusejp_2622_:
{
lean_object* v___x_2624_; 
v___x_2624_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2624_, 0, v___x_2623_);
return v___x_2624_;
}
}
}
else
{
lean_object* v_a_2627_; lean_object* v_pendingProducer_2628_; 
v_a_2627_ = lean_ctor_get(v_x_2611_, 0);
lean_inc(v_a_2627_);
lean_dec_ref_known(v_x_2611_, 1);
v_pendingProducer_2628_ = lean_ctor_get(v_a_2627_, 0);
if (lean_obj_tag(v_pendingProducer_2628_) == 0)
{
lean_object* v_ended_2629_; 
v_ended_2629_ = lean_ctor_get(v_a_2627_, 4);
lean_inc(v_ended_2629_);
lean_dec(v_a_2627_);
if (lean_obj_tag(v_ended_2629_) == 0)
{
uint8_t v___x_2630_; 
v___x_2630_ = 0;
v___y_2614_ = v___x_2630_;
goto v___jp_2613_;
}
else
{
uint8_t v___x_2631_; 
lean_dec_ref_known(v_ended_2629_, 1);
v___x_2631_ = 1;
v___y_2614_ = v___x_2631_;
goto v___jp_2613_;
}
}
else
{
uint8_t v___x_2632_; 
lean_dec(v_a_2627_);
v___x_2632_ = 1;
v___y_2614_ = v___x_2632_;
goto v___jp_2613_;
}
}
v___jp_2613_:
{
lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; 
v___x_2615_ = lean_box(v___y_2614_);
v___x_2616_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2616_, 0, v___x_2615_);
v___x_2617_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2617_, 0, v___x_2616_);
return v___x_2617_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0___lam__0___boxed(lean_object* v_x_2633_, lean_object* v___y_2634_){
_start:
{
lean_object* v_res_2635_; 
v_res_2635_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0___lam__0(v_x_2633_);
return v_res_2635_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0(lean_object* v_a_2637_){
_start:
{
lean_object* v___f_2639_; lean_object* v___x_2640_; uint8_t v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; 
v___f_2639_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0___closed__0));
v___x_2640_ = lean_unsigned_to_nat(0u);
v___x_2641_ = 0;
v___x_2642_ = lean_st_ref_get(v_a_2637_);
v___x_2643_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2643_, 0, v___x_2642_);
v___x_2644_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2644_, 0, v___x_2643_);
v___x_2645_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2640_, v___x_2641_, v___x_2644_, v___f_2639_);
return v___x_2645_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0___boxed(lean_object* v_a_2646_, lean_object* v___y_2647_){
_start:
{
lean_object* v_res_2648_; 
v_res_2648_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0(v_a_2646_);
lean_dec(v_a_2646_);
return v_res_2648_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__0(lean_object* v_x_2649_){
_start:
{
if (lean_obj_tag(v_x_2649_) == 0)
{
lean_object* v_a_2651_; lean_object* v___x_2653_; uint8_t v_isShared_2654_; uint8_t v_isSharedCheck_2659_; 
v_a_2651_ = lean_ctor_get(v_x_2649_, 0);
v_isSharedCheck_2659_ = !lean_is_exclusive(v_x_2649_);
if (v_isSharedCheck_2659_ == 0)
{
v___x_2653_ = v_x_2649_;
v_isShared_2654_ = v_isSharedCheck_2659_;
goto v_resetjp_2652_;
}
else
{
lean_inc(v_a_2651_);
lean_dec(v_x_2649_);
v___x_2653_ = lean_box(0);
v_isShared_2654_ = v_isSharedCheck_2659_;
goto v_resetjp_2652_;
}
v_resetjp_2652_:
{
lean_object* v___x_2656_; 
if (v_isShared_2654_ == 0)
{
v___x_2656_ = v___x_2653_;
goto v_reusejp_2655_;
}
else
{
lean_object* v_reuseFailAlloc_2658_; 
v_reuseFailAlloc_2658_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2658_, 0, v_a_2651_);
v___x_2656_ = v_reuseFailAlloc_2658_;
goto v_reusejp_2655_;
}
v_reusejp_2655_:
{
lean_object* v___x_2657_; 
v___x_2657_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2657_, 0, v___x_2656_);
return v___x_2657_;
}
}
}
else
{
lean_object* v_a_2660_; 
v_a_2660_ = lean_ctor_get(v_x_2649_, 0);
lean_inc(v_a_2660_);
lean_dec_ref_known(v_x_2649_, 1);
if (lean_obj_tag(v_a_2660_) == 0)
{
lean_object* v_a_2661_; lean_object* v___x_2663_; uint8_t v_isShared_2664_; uint8_t v_isSharedCheck_2669_; 
v_a_2661_ = lean_ctor_get(v_a_2660_, 0);
v_isSharedCheck_2669_ = !lean_is_exclusive(v_a_2660_);
if (v_isSharedCheck_2669_ == 0)
{
v___x_2663_ = v_a_2660_;
v_isShared_2664_ = v_isSharedCheck_2669_;
goto v_resetjp_2662_;
}
else
{
lean_inc(v_a_2661_);
lean_dec(v_a_2660_);
v___x_2663_ = lean_box(0);
v_isShared_2664_ = v_isSharedCheck_2669_;
goto v_resetjp_2662_;
}
v_resetjp_2662_:
{
lean_object* v___x_2666_; 
if (v_isShared_2664_ == 0)
{
v___x_2666_ = v___x_2663_;
goto v_reusejp_2665_;
}
else
{
lean_object* v_reuseFailAlloc_2668_; 
v_reuseFailAlloc_2668_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2668_, 0, v_a_2661_);
v___x_2666_ = v_reuseFailAlloc_2668_;
goto v_reusejp_2665_;
}
v_reusejp_2665_:
{
lean_object* v___x_2667_; 
v___x_2667_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2667_, 0, v___x_2666_);
return v___x_2667_;
}
}
}
else
{
lean_object* v_a_2670_; lean_object* v___x_2672_; uint8_t v_isShared_2673_; uint8_t v_isSharedCheck_2679_; 
v_a_2670_ = lean_ctor_get(v_a_2660_, 0);
v_isSharedCheck_2679_ = !lean_is_exclusive(v_a_2660_);
if (v_isSharedCheck_2679_ == 0)
{
v___x_2672_ = v_a_2660_;
v_isShared_2673_ = v_isSharedCheck_2679_;
goto v_resetjp_2671_;
}
else
{
lean_inc(v_a_2670_);
lean_dec(v_a_2660_);
v___x_2672_ = lean_box(0);
v_isShared_2673_ = v_isSharedCheck_2679_;
goto v_resetjp_2671_;
}
v_resetjp_2671_:
{
lean_object* v___x_2674_; lean_object* v___x_2676_; 
v___x_2674_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2674_, 0, v_a_2670_);
if (v_isShared_2673_ == 0)
{
lean_ctor_set(v___x_2672_, 0, v___x_2674_);
v___x_2676_ = v___x_2672_;
goto v_reusejp_2675_;
}
else
{
lean_object* v_reuseFailAlloc_2678_; 
v_reuseFailAlloc_2678_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2678_, 0, v___x_2674_);
v___x_2676_ = v_reuseFailAlloc_2678_;
goto v_reusejp_2675_;
}
v_reusejp_2675_:
{
lean_object* v___x_2677_; 
v___x_2677_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2677_, 0, v___x_2676_);
return v___x_2677_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__0___boxed(lean_object* v_x_2680_, lean_object* v___y_2681_){
_start:
{
lean_object* v_res_2682_; 
v_res_2682_ = l_Std_Http_Body_Stream_tryRecvBody___lam__0(v_x_2680_);
return v_res_2682_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__1(lean_object* v___y_2687_, lean_object* v___f_2688_, lean_object* v_x_2689_){
_start:
{
if (lean_obj_tag(v_x_2689_) == 0)
{
lean_object* v_a_2691_; lean_object* v___x_2693_; uint8_t v_isShared_2694_; uint8_t v_isSharedCheck_2699_; 
lean_dec_ref(v___f_2688_);
v_a_2691_ = lean_ctor_get(v_x_2689_, 0);
v_isSharedCheck_2699_ = !lean_is_exclusive(v_x_2689_);
if (v_isSharedCheck_2699_ == 0)
{
v___x_2693_ = v_x_2689_;
v_isShared_2694_ = v_isSharedCheck_2699_;
goto v_resetjp_2692_;
}
else
{
lean_inc(v_a_2691_);
lean_dec(v_x_2689_);
v___x_2693_ = lean_box(0);
v_isShared_2694_ = v_isSharedCheck_2699_;
goto v_resetjp_2692_;
}
v_resetjp_2692_:
{
lean_object* v___x_2696_; 
if (v_isShared_2694_ == 0)
{
v___x_2696_ = v___x_2693_;
goto v_reusejp_2695_;
}
else
{
lean_object* v_reuseFailAlloc_2698_; 
v_reuseFailAlloc_2698_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2698_, 0, v_a_2691_);
v___x_2696_ = v_reuseFailAlloc_2698_;
goto v_reusejp_2695_;
}
v_reusejp_2695_:
{
lean_object* v___x_2697_; 
v___x_2697_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2697_, 0, v___x_2696_);
return v___x_2697_;
}
}
}
else
{
lean_object* v_a_2700_; uint8_t v___x_2701_; 
v_a_2700_ = lean_ctor_get(v_x_2689_, 0);
lean_inc(v_a_2700_);
lean_dec_ref_known(v_x_2689_, 1);
v___x_2701_ = lean_unbox(v_a_2700_);
lean_dec(v_a_2700_);
if (v___x_2701_ == 0)
{
lean_object* v___x_2702_; 
lean_dec_ref(v___f_2688_);
v___x_2702_ = ((lean_object*)(l_Std_Http_Body_Stream_tryRecvBody___lam__1___closed__1));
return v___x_2702_;
}
else
{
lean_object* v___x_2703_; uint8_t v___x_2704_; lean_object* v___x_2705_; lean_object* v___x_2706_; 
v___x_2703_ = lean_unsigned_to_nat(0u);
v___x_2704_ = 0;
v___x_2705_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0(v___y_2687_);
v___x_2706_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2703_, v___x_2704_, v___x_2705_, v___f_2688_);
return v___x_2706_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__1___boxed(lean_object* v___y_2707_, lean_object* v___f_2708_, lean_object* v_x_2709_, lean_object* v___y_2710_){
_start:
{
lean_object* v_res_2711_; 
v_res_2711_ = l_Std_Http_Body_Stream_tryRecvBody___lam__1(v___y_2707_, v___f_2708_, v_x_2709_);
lean_dec(v___y_2707_);
return v_res_2711_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__2(lean_object* v___y_2712_, lean_object* v___f_2713_, lean_object* v_x_2714_){
_start:
{
if (lean_obj_tag(v_x_2714_) == 0)
{
lean_object* v_a_2716_; lean_object* v___x_2718_; uint8_t v_isShared_2719_; uint8_t v_isSharedCheck_2724_; 
lean_dec_ref(v___f_2713_);
v_a_2716_ = lean_ctor_get(v_x_2714_, 0);
v_isSharedCheck_2724_ = !lean_is_exclusive(v_x_2714_);
if (v_isSharedCheck_2724_ == 0)
{
v___x_2718_ = v_x_2714_;
v_isShared_2719_ = v_isSharedCheck_2724_;
goto v_resetjp_2717_;
}
else
{
lean_inc(v_a_2716_);
lean_dec(v_x_2714_);
v___x_2718_ = lean_box(0);
v_isShared_2719_ = v_isSharedCheck_2724_;
goto v_resetjp_2717_;
}
v_resetjp_2717_:
{
lean_object* v___x_2721_; 
if (v_isShared_2719_ == 0)
{
v___x_2721_ = v___x_2718_;
goto v_reusejp_2720_;
}
else
{
lean_object* v_reuseFailAlloc_2723_; 
v_reuseFailAlloc_2723_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2723_, 0, v_a_2716_);
v___x_2721_ = v_reuseFailAlloc_2723_;
goto v_reusejp_2720_;
}
v_reusejp_2720_:
{
lean_object* v___x_2722_; 
v___x_2722_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2722_, 0, v___x_2721_);
return v___x_2722_;
}
}
}
else
{
lean_object* v___x_2725_; uint8_t v___x_2726_; lean_object* v___x_2727_; lean_object* v___x_2728_; 
lean_dec_ref_known(v_x_2714_, 1);
v___x_2725_ = lean_unsigned_to_nat(0u);
v___x_2726_ = 0;
v___x_2727_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0(v___y_2712_);
v___x_2728_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2725_, v___x_2726_, v___x_2727_, v___f_2713_);
return v___x_2728_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__2___boxed(lean_object* v___y_2729_, lean_object* v___f_2730_, lean_object* v_x_2731_, lean_object* v___y_2732_){
_start:
{
lean_object* v_res_2733_; 
v_res_2733_ = l_Std_Http_Body_Stream_tryRecvBody___lam__2(v___y_2729_, v___f_2730_, v_x_2731_);
lean_dec(v___y_2729_);
return v_res_2733_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__3(lean_object* v___f_2734_, lean_object* v___y_2735_){
_start:
{
lean_object* v___f_2737_; lean_object* v___f_2738_; lean_object* v___x_2739_; uint8_t v___x_2740_; lean_object* v___x_2741_; lean_object* v___x_2742_; 
lean_inc_n(v___y_2735_, 2);
v___f_2737_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_tryRecvBody___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2737_, 0, v___y_2735_);
lean_closure_set(v___f_2737_, 1, v___f_2734_);
v___f_2738_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_tryRecvBody___lam__2___boxed), 4, 2);
lean_closure_set(v___f_2738_, 0, v___y_2735_);
lean_closure_set(v___f_2738_, 1, v___f_2737_);
v___x_2739_ = lean_unsigned_to_nat(0u);
v___x_2740_ = 0;
v___x_2741_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_2735_);
v___x_2742_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2739_, v___x_2740_, v___x_2741_, v___f_2738_);
return v___x_2742_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___lam__3___boxed(lean_object* v___f_2743_, lean_object* v___y_2744_, lean_object* v___y_2745_){
_start:
{
lean_object* v_res_2746_; 
v_res_2746_ = l_Std_Http_Body_Stream_tryRecvBody___lam__3(v___f_2743_, v___y_2744_);
lean_dec(v___y_2744_);
return v_res_2746_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody(lean_object* v_stream_2750_){
_start:
{
lean_object* v___f_2752_; lean_object* v___x_2753_; 
v___f_2752_ = ((lean_object*)(l_Std_Http_Body_Stream_tryRecvBody___closed__1));
v___x_2753_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_2750_, v___f_2752_);
return v___x_2753_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_tryRecvBody___boxed(lean_object* v_stream_2754_, lean_object* v_a_2755_){
_start:
{
lean_object* v_res_2756_; 
v_res_2756_ = l_Std_Http_Body_Stream_tryRecvBody(v_stream_2754_);
return v_res_2756_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__0(lean_object* v_a_2757_){
_start:
{
lean_object* v___x_2759_; lean_object* v_pendingProducer_2760_; lean_object* v_pendingConsumer_2761_; lean_object* v_interestWaiter_2762_; lean_object* v_closedWaiter_2763_; lean_object* v_ended_2764_; lean_object* v_knownSize_2765_; lean_object* v_pendingIncomplete_2766_; uint8_t v_closeAfterProducer_2767_; lean_object* v___x_2769_; uint8_t v_isShared_2770_; uint8_t v_isSharedCheck_2804_; 
v___x_2759_ = lean_st_ref_get(v_a_2757_);
v_pendingProducer_2760_ = lean_ctor_get(v___x_2759_, 0);
v_pendingConsumer_2761_ = lean_ctor_get(v___x_2759_, 1);
v_interestWaiter_2762_ = lean_ctor_get(v___x_2759_, 2);
v_closedWaiter_2763_ = lean_ctor_get(v___x_2759_, 3);
v_ended_2764_ = lean_ctor_get(v___x_2759_, 4);
v_knownSize_2765_ = lean_ctor_get(v___x_2759_, 5);
v_pendingIncomplete_2766_ = lean_ctor_get(v___x_2759_, 6);
v_closeAfterProducer_2767_ = lean_ctor_get_uint8(v___x_2759_, sizeof(void*)*7);
v_isSharedCheck_2804_ = !lean_is_exclusive(v___x_2759_);
if (v_isSharedCheck_2804_ == 0)
{
v___x_2769_ = v___x_2759_;
v_isShared_2770_ = v_isSharedCheck_2804_;
goto v_resetjp_2768_;
}
else
{
lean_inc(v_pendingIncomplete_2766_);
lean_inc(v_knownSize_2765_);
lean_inc(v_ended_2764_);
lean_inc(v_closedWaiter_2763_);
lean_inc(v_interestWaiter_2762_);
lean_inc(v_pendingConsumer_2761_);
lean_inc(v_pendingProducer_2760_);
lean_dec(v___x_2759_);
v___x_2769_ = lean_box(0);
v_isShared_2770_ = v_isSharedCheck_2804_;
goto v_resetjp_2768_;
}
v_resetjp_2768_:
{
lean_object* v___y_2772_; lean_object* v___y_2773_; lean_object* v_closedWaiter_2774_; lean_object* v___y_2775_; lean_object* v___y_2782_; lean_object* v_interestWaiter_2783_; lean_object* v___y_2784_; lean_object* v_pendingConsumer_2791_; lean_object* v___y_2792_; 
if (lean_obj_tag(v_pendingConsumer_2761_) == 1)
{
lean_object* v_val_2798_; 
v_val_2798_ = lean_ctor_get(v_pendingConsumer_2761_, 0);
if (lean_obj_tag(v_val_2798_) == 1)
{
lean_object* v_finished_2799_; lean_object* v_finished_2800_; lean_object* v___x_2801_; uint8_t v___x_2802_; 
v_finished_2799_ = lean_ctor_get(v_val_2798_, 0);
v_finished_2800_ = lean_ctor_get(v_finished_2799_, 0);
v___x_2801_ = lean_st_ref_get(v_finished_2800_);
v___x_2802_ = lean_unbox(v___x_2801_);
lean_dec(v___x_2801_);
if (v___x_2802_ == 0)
{
v_pendingConsumer_2791_ = v_pendingConsumer_2761_;
v___y_2792_ = v_a_2757_;
goto v___jp_2790_;
}
else
{
lean_object* v___x_2803_; 
lean_dec_ref_known(v_pendingConsumer_2761_, 1);
v___x_2803_ = lean_box(0);
v_pendingConsumer_2791_ = v___x_2803_;
v___y_2792_ = v_a_2757_;
goto v___jp_2790_;
}
}
else
{
v_pendingConsumer_2791_ = v_pendingConsumer_2761_;
v___y_2792_ = v_a_2757_;
goto v___jp_2790_;
}
}
else
{
v_pendingConsumer_2791_ = v_pendingConsumer_2761_;
v___y_2792_ = v_a_2757_;
goto v___jp_2790_;
}
v___jp_2771_:
{
lean_object* v___x_2777_; 
if (v_isShared_2770_ == 0)
{
lean_ctor_set(v___x_2769_, 3, v_closedWaiter_2774_);
lean_ctor_set(v___x_2769_, 2, v___y_2772_);
lean_ctor_set(v___x_2769_, 1, v___y_2773_);
v___x_2777_ = v___x_2769_;
goto v_reusejp_2776_;
}
else
{
lean_object* v_reuseFailAlloc_2780_; 
v_reuseFailAlloc_2780_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2780_, 0, v_pendingProducer_2760_);
lean_ctor_set(v_reuseFailAlloc_2780_, 1, v___y_2773_);
lean_ctor_set(v_reuseFailAlloc_2780_, 2, v___y_2772_);
lean_ctor_set(v_reuseFailAlloc_2780_, 3, v_closedWaiter_2774_);
lean_ctor_set(v_reuseFailAlloc_2780_, 4, v_ended_2764_);
lean_ctor_set(v_reuseFailAlloc_2780_, 5, v_knownSize_2765_);
lean_ctor_set(v_reuseFailAlloc_2780_, 6, v_pendingIncomplete_2766_);
lean_ctor_set_uint8(v_reuseFailAlloc_2780_, sizeof(void*)*7, v_closeAfterProducer_2767_);
v___x_2777_ = v_reuseFailAlloc_2780_;
goto v_reusejp_2776_;
}
v_reusejp_2776_:
{
lean_object* v___x_2778_; lean_object* v___x_2779_; 
v___x_2778_ = lean_box(0);
v___x_2779_ = lean_st_ref_swap(v___y_2775_, v___x_2777_);
lean_dec(v___x_2779_);
return v___x_2778_;
}
}
v___jp_2781_:
{
if (lean_obj_tag(v_closedWaiter_2763_) == 0)
{
v___y_2772_ = v_interestWaiter_2783_;
v___y_2773_ = v___y_2782_;
v_closedWaiter_2774_ = v_closedWaiter_2763_;
v___y_2775_ = v___y_2784_;
goto v___jp_2771_;
}
else
{
lean_object* v_val_2785_; lean_object* v_finished_2786_; lean_object* v___x_2787_; uint8_t v___x_2788_; 
v_val_2785_ = lean_ctor_get(v_closedWaiter_2763_, 0);
v_finished_2786_ = lean_ctor_get(v_val_2785_, 0);
v___x_2787_ = lean_st_ref_get(v_finished_2786_);
v___x_2788_ = lean_unbox(v___x_2787_);
lean_dec(v___x_2787_);
if (v___x_2788_ == 0)
{
v___y_2772_ = v_interestWaiter_2783_;
v___y_2773_ = v___y_2782_;
v_closedWaiter_2774_ = v_closedWaiter_2763_;
v___y_2775_ = v___y_2784_;
goto v___jp_2771_;
}
else
{
lean_object* v___x_2789_; 
lean_dec_ref_known(v_closedWaiter_2763_, 1);
v___x_2789_ = lean_box(0);
v___y_2772_ = v_interestWaiter_2783_;
v___y_2773_ = v___y_2782_;
v_closedWaiter_2774_ = v___x_2789_;
v___y_2775_ = v___y_2784_;
goto v___jp_2771_;
}
}
}
v___jp_2790_:
{
if (lean_obj_tag(v_interestWaiter_2762_) == 0)
{
v___y_2782_ = v_pendingConsumer_2791_;
v_interestWaiter_2783_ = v_interestWaiter_2762_;
v___y_2784_ = v___y_2792_;
goto v___jp_2781_;
}
else
{
lean_object* v_val_2793_; lean_object* v_finished_2794_; lean_object* v___x_2795_; uint8_t v___x_2796_; 
v_val_2793_ = lean_ctor_get(v_interestWaiter_2762_, 0);
v_finished_2794_ = lean_ctor_get(v_val_2793_, 0);
v___x_2795_ = lean_st_ref_get(v_finished_2794_);
v___x_2796_ = lean_unbox(v___x_2795_);
lean_dec(v___x_2795_);
if (v___x_2796_ == 0)
{
v___y_2782_ = v_pendingConsumer_2791_;
v_interestWaiter_2783_ = v_interestWaiter_2762_;
v___y_2784_ = v___y_2792_;
goto v___jp_2781_;
}
else
{
lean_object* v___x_2797_; 
lean_dec_ref_known(v_interestWaiter_2762_, 1);
v___x_2797_ = lean_box(0);
v___y_2782_ = v_pendingConsumer_2791_;
v_interestWaiter_2783_ = v___x_2797_;
v___y_2784_ = v___y_2792_;
goto v___jp_2781_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__0___boxed(lean_object* v_a_2805_, lean_object* v___y_2806_){
_start:
{
lean_object* v_res_2807_; 
v_res_2807_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__0(v_a_2805_);
lean_dec(v_a_2805_);
return v_res_2807_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__2(lean_object* v_a_2808_){
_start:
{
lean_object* v___x_2810_; lean_object* v_interestWaiter_2811_; 
v___x_2810_ = lean_st_ref_get(v_a_2808_);
v_interestWaiter_2811_ = lean_ctor_get(v___x_2810_, 2);
lean_inc(v_interestWaiter_2811_);
if (lean_obj_tag(v_interestWaiter_2811_) == 1)
{
lean_object* v_pendingProducer_2812_; lean_object* v_pendingConsumer_2813_; lean_object* v_closedWaiter_2814_; lean_object* v_ended_2815_; lean_object* v_knownSize_2816_; lean_object* v_pendingIncomplete_2817_; uint8_t v_closeAfterProducer_2818_; lean_object* v___x_2820_; uint8_t v_isShared_2821_; uint8_t v_isSharedCheck_2831_; 
v_pendingProducer_2812_ = lean_ctor_get(v___x_2810_, 0);
v_pendingConsumer_2813_ = lean_ctor_get(v___x_2810_, 1);
v_closedWaiter_2814_ = lean_ctor_get(v___x_2810_, 3);
v_ended_2815_ = lean_ctor_get(v___x_2810_, 4);
v_knownSize_2816_ = lean_ctor_get(v___x_2810_, 5);
v_pendingIncomplete_2817_ = lean_ctor_get(v___x_2810_, 6);
v_closeAfterProducer_2818_ = lean_ctor_get_uint8(v___x_2810_, sizeof(void*)*7);
v_isSharedCheck_2831_ = !lean_is_exclusive(v___x_2810_);
if (v_isSharedCheck_2831_ == 0)
{
lean_object* v_unused_2832_; 
v_unused_2832_ = lean_ctor_get(v___x_2810_, 2);
lean_dec(v_unused_2832_);
v___x_2820_ = v___x_2810_;
v_isShared_2821_ = v_isSharedCheck_2831_;
goto v_resetjp_2819_;
}
else
{
lean_inc(v_pendingIncomplete_2817_);
lean_inc(v_knownSize_2816_);
lean_inc(v_ended_2815_);
lean_inc(v_closedWaiter_2814_);
lean_inc(v_pendingConsumer_2813_);
lean_inc(v_pendingProducer_2812_);
lean_dec(v___x_2810_);
v___x_2820_ = lean_box(0);
v_isShared_2821_ = v_isSharedCheck_2831_;
goto v_resetjp_2819_;
}
v_resetjp_2819_:
{
lean_object* v_val_2822_; uint8_t v___x_2823_; uint8_t v___x_2824_; lean_object* v___x_2825_; lean_object* v___x_2827_; 
v_val_2822_ = lean_ctor_get(v_interestWaiter_2811_, 0);
lean_inc(v_val_2822_);
lean_dec_ref_known(v_interestWaiter_2811_, 1);
v___x_2823_ = 1;
v___x_2824_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_resolveInterestWaiter(v_val_2822_, v___x_2823_);
lean_dec(v_val_2822_);
v___x_2825_ = lean_box(0);
if (v_isShared_2821_ == 0)
{
lean_ctor_set(v___x_2820_, 2, v___x_2825_);
v___x_2827_ = v___x_2820_;
goto v_reusejp_2826_;
}
else
{
lean_object* v_reuseFailAlloc_2830_; 
v_reuseFailAlloc_2830_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2830_, 0, v_pendingProducer_2812_);
lean_ctor_set(v_reuseFailAlloc_2830_, 1, v_pendingConsumer_2813_);
lean_ctor_set(v_reuseFailAlloc_2830_, 2, v___x_2825_);
lean_ctor_set(v_reuseFailAlloc_2830_, 3, v_closedWaiter_2814_);
lean_ctor_set(v_reuseFailAlloc_2830_, 4, v_ended_2815_);
lean_ctor_set(v_reuseFailAlloc_2830_, 5, v_knownSize_2816_);
lean_ctor_set(v_reuseFailAlloc_2830_, 6, v_pendingIncomplete_2817_);
lean_ctor_set_uint8(v_reuseFailAlloc_2830_, sizeof(void*)*7, v_closeAfterProducer_2818_);
v___x_2827_ = v_reuseFailAlloc_2830_;
goto v_reusejp_2826_;
}
v_reusejp_2826_:
{
lean_object* v___x_2828_; lean_object* v___x_2829_; 
v___x_2828_ = lean_box(0);
v___x_2829_ = lean_st_ref_swap(v_a_2808_, v___x_2827_);
lean_dec(v___x_2829_);
return v___x_2828_;
}
}
}
else
{
lean_object* v___x_2833_; 
lean_dec(v_interestWaiter_2811_);
lean_dec(v___x_2810_);
v___x_2833_ = lean_box(0);
return v___x_2833_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__2___boxed(lean_object* v_a_2834_, lean_object* v___y_2835_){
_start:
{
lean_object* v_res_2836_; 
v_res_2836_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__2(v_a_2834_);
lean_dec(v_a_2834_);
return v_res_2836_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3___redArg(lean_object* v_mutex_2837_, lean_object* v_k_2838_){
_start:
{
lean_object* v_ref_2840_; lean_object* v_mutex_2841_; lean_object* v___x_2842_; lean_object* v___x_2843_; lean_object* v___x_2844_; 
v_ref_2840_ = lean_ctor_get(v_mutex_2837_, 0);
lean_inc(v_ref_2840_);
v_mutex_2841_ = lean_ctor_get(v_mutex_2837_, 1);
lean_inc(v_mutex_2841_);
lean_dec_ref(v_mutex_2837_);
v___x_2842_ = lean_io_basemutex_lock(v_mutex_2841_);
v___x_2843_ = lean_apply_2(v_k_2838_, v_ref_2840_, lean_box(0));
v___x_2844_ = lean_io_basemutex_unlock(v_mutex_2841_);
lean_dec(v_mutex_2841_);
return v___x_2843_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3___redArg___boxed(lean_object* v_mutex_2845_, lean_object* v_k_2846_, lean_object* v___y_2847_){
_start:
{
lean_object* v_res_2848_; 
v_res_2848_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3___redArg(v_mutex_2845_, v_k_2846_);
return v_res_2848_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3(lean_object* v_00_u03b1_2849_, lean_object* v_00_u03b2_2850_, lean_object* v_mutex_2851_, lean_object* v_k_2852_){
_start:
{
lean_object* v___x_2854_; 
v___x_2854_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3___redArg(v_mutex_2851_, v_k_2852_);
return v___x_2854_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3___boxed(lean_object* v_00_u03b1_2855_, lean_object* v_00_u03b2_2856_, lean_object* v_mutex_2857_, lean_object* v_k_2858_, lean_object* v___y_2859_){
_start:
{
lean_object* v_res_2860_; 
v_res_2860_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3(v_00_u03b1_2855_, v_00_u03b2_2856_, v_mutex_2857_, v_k_2858_);
return v_res_2860_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__0(lean_object* v_x_2866_){
_start:
{
if (lean_obj_tag(v_x_2866_) == 0)
{
lean_object* v___x_2867_; 
v___x_2867_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__0___closed__2));
return v___x_2867_;
}
else
{
lean_object* v_val_2868_; 
v_val_2868_ = lean_ctor_get(v_x_2866_, 0);
lean_inc(v_val_2868_);
return v_val_2868_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__0___boxed(lean_object* v_x_2869_){
_start:
{
lean_object* v_res_2870_; 
v_res_2870_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__0(v_x_2869_);
lean_dec(v_x_2869_);
return v_res_2870_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1___lam__0(lean_object* v___x_2871_, lean_object* v___y_2872_){
_start:
{
return v___x_2871_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1___lam__0___boxed(lean_object* v___x_2874_, lean_object* v___y_2875_, lean_object* v___y_2876_){
_start:
{
lean_object* v_res_2877_; 
v_res_2877_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1___lam__0(v___x_2874_, v___y_2875_);
lean_dec(v___y_2875_);
return v_res_2877_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1_spec__4(lean_object* v_w_2878_, lean_object* v_lose_2879_, lean_object* v___y_2880_){
_start:
{
lean_object* v_finished_2882_; lean_object* v_promise_2883_; lean_object* v___x_2884_; uint8_t v___y_2886_; uint8_t v___x_2893_; 
v_finished_2882_ = lean_ctor_get(v_w_2878_, 0);
v_promise_2883_ = lean_ctor_get(v_w_2878_, 1);
v___x_2884_ = lean_st_ref_take(v_finished_2882_);
v___x_2893_ = lean_unbox(v___x_2884_);
lean_dec(v___x_2884_);
if (v___x_2893_ == 0)
{
uint8_t v___x_2894_; 
v___x_2894_ = 1;
v___y_2886_ = v___x_2894_;
goto v___jp_2885_;
}
else
{
uint8_t v___x_2895_; 
v___x_2895_ = 0;
v___y_2886_ = v___x_2895_;
goto v___jp_2885_;
}
v___jp_2885_:
{
uint8_t v___x_2887_; lean_object* v___x_2888_; lean_object* v___x_2889_; 
v___x_2887_ = 1;
v___x_2888_ = lean_box(v___x_2887_);
v___x_2889_ = lean_st_ref_put(v_finished_2882_, v___x_2888_);
if (v___y_2886_ == 0)
{
lean_object* v___x_2890_; 
lean_inc(v___y_2880_);
v___x_2890_ = lean_apply_2(v_lose_2879_, v___y_2880_, lean_box(0));
return v___x_2890_;
}
else
{
lean_object* v___x_2891_; lean_object* v___x_2892_; 
lean_dec_ref(v_lose_2879_);
v___x_2891_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__0));
v___x_2892_ = lean_io_promise_resolve(v___x_2891_, v_promise_2883_);
return v___x_2892_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1_spec__4___boxed(lean_object* v_w_2896_, lean_object* v_lose_2897_, lean_object* v___y_2898_, lean_object* v___y_2899_){
_start:
{
lean_object* v_res_2900_; 
v_res_2900_ = l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1_spec__4(v_w_2896_, v_lose_2897_, v___y_2898_);
lean_dec(v___y_2898_);
lean_dec_ref(v_w_2896_);
return v_res_2900_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1(lean_object* v_ending_2903_, lean_object* v_a_2904_){
_start:
{
lean_object* v___x_2906_; lean_object* v_ended_2907_; 
v___x_2906_ = lean_st_ref_get(v_a_2904_);
v_ended_2907_ = lean_ctor_get(v___x_2906_, 4);
if (lean_obj_tag(v_ended_2907_) == 0)
{
lean_object* v_pendingProducer_2908_; lean_object* v_pendingConsumer_2909_; lean_object* v_interestWaiter_2910_; lean_object* v_closedWaiter_2911_; lean_object* v_knownSize_2912_; lean_object* v_pendingIncomplete_2913_; lean_object* v___x_2915_; uint8_t v_isShared_2916_; uint8_t v_isSharedCheck_3019_; 
v_pendingProducer_2908_ = lean_ctor_get(v___x_2906_, 0);
v_pendingConsumer_2909_ = lean_ctor_get(v___x_2906_, 1);
v_interestWaiter_2910_ = lean_ctor_get(v___x_2906_, 2);
v_closedWaiter_2911_ = lean_ctor_get(v___x_2906_, 3);
v_knownSize_2912_ = lean_ctor_get(v___x_2906_, 5);
v_pendingIncomplete_2913_ = lean_ctor_get(v___x_2906_, 6);
v_isSharedCheck_3019_ = !lean_is_exclusive(v___x_2906_);
if (v_isSharedCheck_3019_ == 0)
{
lean_object* v_unused_3020_; 
v_unused_3020_ = lean_ctor_get(v___x_2906_, 4);
lean_dec(v_unused_3020_);
v___x_2915_ = v___x_2906_;
v_isShared_2916_ = v_isSharedCheck_3019_;
goto v_resetjp_2914_;
}
else
{
lean_inc(v_pendingIncomplete_2913_);
lean_inc(v_knownSize_2912_);
lean_inc(v_closedWaiter_2911_);
lean_inc(v_interestWaiter_2910_);
lean_inc(v_pendingConsumer_2909_);
lean_inc(v_pendingProducer_2908_);
lean_dec(v___x_2906_);
v___x_2915_ = lean_box(0);
v_isShared_2916_ = v_isSharedCheck_3019_;
goto v_resetjp_2914_;
}
v_resetjp_2914_:
{
uint8_t v___x_2917_; lean_object* v___y_2919_; lean_object* v___y_2920_; lean_object* v___y_2921_; lean_object* v___y_2947_; lean_object* v___y_2948_; lean_object* v___y_2949_; lean_object* v___y_2955_; lean_object* v___y_2956_; lean_object* v___y_2957_; lean_object* v_leftover_2962_; lean_object* v_knownSize_2963_; lean_object* v___y_2964_; lean_object* v___y_2968_; lean_object* v___y_2969_; lean_object* v___y_2970_; lean_object* v___y_2973_; 
v___x_2917_ = 0;
if (lean_obj_tag(v_pendingProducer_2908_) == 0)
{
if (lean_obj_tag(v_pendingIncomplete_2913_) == 0)
{
lean_object* v___x_3003_; 
v___x_3003_ = lean_box(0);
v___y_2973_ = v___x_3003_;
goto v___jp_2972_;
}
else
{
lean_object* v_val_3004_; lean_object* v___x_3006_; uint8_t v_isShared_3007_; uint8_t v_isSharedCheck_3017_; 
v_val_3004_ = lean_ctor_get(v_pendingIncomplete_2913_, 0);
v_isSharedCheck_3017_ = !lean_is_exclusive(v_pendingIncomplete_2913_);
if (v_isSharedCheck_3017_ == 0)
{
v___x_3006_ = v_pendingIncomplete_2913_;
v_isShared_3007_ = v_isSharedCheck_3017_;
goto v_resetjp_3005_;
}
else
{
lean_inc(v_val_3004_);
lean_dec(v_pendingIncomplete_2913_);
v___x_3006_ = lean_box(0);
v_isShared_3007_ = v_isSharedCheck_3017_;
goto v_resetjp_3005_;
}
v_resetjp_3005_:
{
lean_object* v___x_3008_; lean_object* v_data_3009_; lean_object* v___x_3010_; lean_object* v___x_3011_; uint8_t v___x_3012_; 
v___x_3008_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Incomplete_toChunk(v_val_3004_);
v_data_3009_ = lean_ctor_get(v___x_3008_, 0);
v___x_3010_ = lean_unsigned_to_nat(0u);
v___x_3011_ = lean_byte_array_size(v_data_3009_);
v___x_3012_ = lean_nat_dec_lt(v___x_3010_, v___x_3011_);
if (v___x_3012_ == 0)
{
lean_object* v___x_3013_; 
lean_dec_ref(v___x_3008_);
lean_del_object(v___x_3006_);
v___x_3013_ = lean_box(0);
v___y_2973_ = v___x_3013_;
goto v___jp_2972_;
}
else
{
lean_object* v___x_3015_; 
if (v_isShared_3007_ == 0)
{
lean_ctor_set(v___x_3006_, 0, v___x_3008_);
v___x_3015_ = v___x_3006_;
goto v_reusejp_3014_;
}
else
{
lean_object* v_reuseFailAlloc_3016_; 
v_reuseFailAlloc_3016_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3016_, 0, v___x_3008_);
v___x_3015_ = v_reuseFailAlloc_3016_;
goto v_reusejp_3014_;
}
v_reusejp_3014_:
{
v___y_2973_ = v___x_3015_;
goto v___jp_2972_;
}
}
}
}
}
else
{
lean_object* v___x_3018_; 
lean_dec(v_pendingIncomplete_2913_);
v___x_3018_ = lean_box(0);
v___y_2973_ = v___x_3018_;
goto v___jp_2972_;
}
v___jp_2918_:
{
if (lean_obj_tag(v___y_2919_) == 0)
{
lean_object* v___x_2922_; lean_object* v___x_2923_; lean_object* v___x_2925_; 
v___x_2922_ = lean_box(0);
v___x_2923_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2923_, 0, v_ending_2903_);
if (v_isShared_2916_ == 0)
{
lean_ctor_set(v___x_2915_, 6, v___x_2922_);
lean_ctor_set(v___x_2915_, 5, v___y_2920_);
lean_ctor_set(v___x_2915_, 4, v___x_2923_);
lean_ctor_set(v___x_2915_, 3, v___x_2922_);
lean_ctor_set(v___x_2915_, 2, v___x_2922_);
lean_ctor_set(v___x_2915_, 1, v___x_2922_);
lean_ctor_set(v___x_2915_, 0, v___x_2922_);
v___x_2925_ = v___x_2915_;
goto v_reusejp_2924_;
}
else
{
lean_object* v_reuseFailAlloc_2928_; 
v_reuseFailAlloc_2928_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2928_, 0, v___x_2922_);
lean_ctor_set(v_reuseFailAlloc_2928_, 1, v___x_2922_);
lean_ctor_set(v_reuseFailAlloc_2928_, 2, v___x_2922_);
lean_ctor_set(v_reuseFailAlloc_2928_, 3, v___x_2922_);
lean_ctor_set(v_reuseFailAlloc_2928_, 4, v___x_2923_);
lean_ctor_set(v_reuseFailAlloc_2928_, 5, v___y_2920_);
lean_ctor_set(v_reuseFailAlloc_2928_, 6, v___x_2922_);
v___x_2925_ = v_reuseFailAlloc_2928_;
goto v_reusejp_2924_;
}
v_reusejp_2924_:
{
lean_object* v___x_2926_; lean_object* v___x_2927_; 
lean_ctor_set_uint8(v___x_2925_, sizeof(void*)*7, v___x_2917_);
v___x_2926_ = lean_box(0);
v___x_2927_ = lean_st_ref_swap(v___y_2921_, v___x_2925_);
lean_dec(v___x_2927_);
return v___x_2926_;
}
}
else
{
lean_object* v_val_2929_; lean_object* v___x_2931_; uint8_t v_isShared_2932_; uint8_t v_isSharedCheck_2945_; 
v_val_2929_ = lean_ctor_get(v___y_2919_, 0);
v_isSharedCheck_2945_ = !lean_is_exclusive(v___y_2919_);
if (v_isSharedCheck_2945_ == 0)
{
v___x_2931_ = v___y_2919_;
v_isShared_2932_ = v_isSharedCheck_2945_;
goto v_resetjp_2930_;
}
else
{
lean_inc(v_val_2929_);
lean_dec(v___y_2919_);
v___x_2931_ = lean_box(0);
v_isShared_2932_ = v_isSharedCheck_2945_;
goto v_resetjp_2930_;
}
v_resetjp_2930_:
{
lean_object* v___x_2933_; lean_object* v___x_2934_; lean_object* v___x_2936_; 
v___x_2933_ = lean_io_promise_new();
v___x_2934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2934_, 0, v_val_2929_);
lean_ctor_set(v___x_2934_, 1, v___x_2933_);
if (v_isShared_2932_ == 0)
{
lean_ctor_set(v___x_2931_, 0, v___x_2934_);
v___x_2936_ = v___x_2931_;
goto v_reusejp_2935_;
}
else
{
lean_object* v_reuseFailAlloc_2944_; 
v_reuseFailAlloc_2944_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2944_, 0, v___x_2934_);
v___x_2936_ = v_reuseFailAlloc_2944_;
goto v_reusejp_2935_;
}
v_reusejp_2935_:
{
lean_object* v___x_2937_; lean_object* v___x_2938_; lean_object* v___x_2940_; 
v___x_2937_ = lean_box(0);
v___x_2938_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2938_, 0, v_ending_2903_);
if (v_isShared_2916_ == 0)
{
lean_ctor_set(v___x_2915_, 6, v___x_2937_);
lean_ctor_set(v___x_2915_, 5, v___y_2920_);
lean_ctor_set(v___x_2915_, 4, v___x_2938_);
lean_ctor_set(v___x_2915_, 3, v___x_2937_);
lean_ctor_set(v___x_2915_, 2, v___x_2937_);
lean_ctor_set(v___x_2915_, 1, v___x_2937_);
lean_ctor_set(v___x_2915_, 0, v___x_2936_);
v___x_2940_ = v___x_2915_;
goto v_reusejp_2939_;
}
else
{
lean_object* v_reuseFailAlloc_2943_; 
v_reuseFailAlloc_2943_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2943_, 0, v___x_2936_);
lean_ctor_set(v_reuseFailAlloc_2943_, 1, v___x_2937_);
lean_ctor_set(v_reuseFailAlloc_2943_, 2, v___x_2937_);
lean_ctor_set(v_reuseFailAlloc_2943_, 3, v___x_2937_);
lean_ctor_set(v_reuseFailAlloc_2943_, 4, v___x_2938_);
lean_ctor_set(v_reuseFailAlloc_2943_, 5, v___y_2920_);
lean_ctor_set(v_reuseFailAlloc_2943_, 6, v___x_2937_);
v___x_2940_ = v_reuseFailAlloc_2943_;
goto v_reusejp_2939_;
}
v_reusejp_2939_:
{
lean_object* v___x_2941_; lean_object* v___x_2942_; 
lean_ctor_set_uint8(v___x_2940_, sizeof(void*)*7, v___x_2917_);
v___x_2941_ = lean_box(0);
v___x_2942_ = lean_st_ref_swap(v___y_2921_, v___x_2940_);
lean_dec(v___x_2942_);
return v___x_2941_;
}
}
}
}
}
v___jp_2946_:
{
if (lean_obj_tag(v_pendingProducer_2908_) == 1)
{
lean_object* v_val_2950_; lean_object* v_done_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; 
v_val_2950_ = lean_ctor_get(v_pendingProducer_2908_, 0);
lean_inc(v_val_2950_);
lean_dec_ref_known(v_pendingProducer_2908_, 1);
v_done_2951_ = lean_ctor_get(v_val_2950_, 1);
lean_inc(v_done_2951_);
lean_dec(v_val_2950_);
v___x_2952_ = lean_box(v___x_2917_);
v___x_2953_ = lean_io_promise_resolve(v___x_2952_, v_done_2951_);
lean_dec(v_done_2951_);
v___y_2919_ = v___y_2947_;
v___y_2920_ = v___y_2948_;
v___y_2921_ = v___y_2949_;
goto v___jp_2918_;
}
else
{
lean_dec(v_pendingProducer_2908_);
v___y_2919_ = v___y_2947_;
v___y_2920_ = v___y_2948_;
v___y_2921_ = v___y_2949_;
goto v___jp_2918_;
}
}
v___jp_2954_:
{
if (lean_obj_tag(v_closedWaiter_2911_) == 1)
{
lean_object* v_val_2958_; lean_object* v___f_2959_; lean_object* v___x_2960_; 
v_val_2958_ = lean_ctor_get(v_closedWaiter_2911_, 0);
lean_inc(v_val_2958_);
lean_dec_ref_known(v_closedWaiter_2911_, 1);
v___f_2959_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1___closed__0));
v___x_2960_ = l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1_spec__4(v_val_2958_, v___f_2959_, v___y_2957_);
lean_dec(v_val_2958_);
v___y_2947_ = v___y_2955_;
v___y_2948_ = v___y_2956_;
v___y_2949_ = v___y_2957_;
goto v___jp_2946_;
}
else
{
lean_dec(v_closedWaiter_2911_);
v___y_2947_ = v___y_2955_;
v___y_2948_ = v___y_2956_;
v___y_2949_ = v___y_2957_;
goto v___jp_2946_;
}
}
v___jp_2961_:
{
if (lean_obj_tag(v_interestWaiter_2910_) == 1)
{
lean_object* v_val_2965_; uint8_t v___x_2966_; 
v_val_2965_ = lean_ctor_get(v_interestWaiter_2910_, 0);
lean_inc(v_val_2965_);
lean_dec_ref_known(v_interestWaiter_2910_, 1);
v___x_2966_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_resolveInterestWaiter(v_val_2965_, v___x_2917_);
lean_dec(v_val_2965_);
v___y_2955_ = v_leftover_2962_;
v___y_2956_ = v_knownSize_2963_;
v___y_2957_ = v___y_2964_;
goto v___jp_2954_;
}
else
{
lean_dec(v_interestWaiter_2910_);
v___y_2955_ = v_leftover_2962_;
v___y_2956_ = v_knownSize_2963_;
v___y_2957_ = v___y_2964_;
goto v___jp_2954_;
}
}
v___jp_2967_:
{
uint8_t v___x_2971_; 
v___x_2971_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve(v___y_2969_, v___y_2970_);
lean_dec_ref(v___y_2969_);
v_leftover_2962_ = v___y_2968_;
v_knownSize_2963_ = v_knownSize_2912_;
v___y_2964_ = v_a_2904_;
goto v___jp_2961_;
}
v___jp_2972_:
{
if (lean_obj_tag(v_pendingConsumer_2909_) == 1)
{
if (lean_obj_tag(v___y_2973_) == 0)
{
if (lean_obj_tag(v_ending_2903_) == 0)
{
lean_object* v_val_2974_; lean_object* v___x_2976_; uint8_t v_isShared_2977_; uint8_t v_isSharedCheck_2981_; 
v_val_2974_ = lean_ctor_get(v_pendingConsumer_2909_, 0);
v_isSharedCheck_2981_ = !lean_is_exclusive(v_pendingConsumer_2909_);
if (v_isSharedCheck_2981_ == 0)
{
v___x_2976_ = v_pendingConsumer_2909_;
v_isShared_2977_ = v_isSharedCheck_2981_;
goto v_resetjp_2975_;
}
else
{
lean_inc(v_val_2974_);
lean_dec(v_pendingConsumer_2909_);
v___x_2976_ = lean_box(0);
v_isShared_2977_ = v_isSharedCheck_2981_;
goto v_resetjp_2975_;
}
v_resetjp_2975_:
{
lean_object* v___x_2979_; 
if (v_isShared_2977_ == 0)
{
lean_ctor_set(v___x_2976_, 0, v___y_2973_);
v___x_2979_ = v___x_2976_;
goto v_reusejp_2978_;
}
else
{
lean_object* v_reuseFailAlloc_2980_; 
v_reuseFailAlloc_2980_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2980_, 0, v___y_2973_);
v___x_2979_ = v_reuseFailAlloc_2980_;
goto v_reusejp_2978_;
}
v_reusejp_2978_:
{
v___y_2968_ = v___y_2973_;
v___y_2969_ = v_val_2974_;
v___y_2970_ = v___x_2979_;
goto v___jp_2967_;
}
}
}
else
{
lean_object* v_val_2982_; lean_object* v___x_2984_; uint8_t v_isShared_2985_; uint8_t v_isSharedCheck_2990_; 
v_val_2982_ = lean_ctor_get(v_pendingConsumer_2909_, 0);
v_isSharedCheck_2990_ = !lean_is_exclusive(v_pendingConsumer_2909_);
if (v_isSharedCheck_2990_ == 0)
{
v___x_2984_ = v_pendingConsumer_2909_;
v_isShared_2985_ = v_isSharedCheck_2990_;
goto v_resetjp_2983_;
}
else
{
lean_inc(v_val_2982_);
lean_dec(v_pendingConsumer_2909_);
v___x_2984_ = lean_box(0);
v_isShared_2985_ = v_isSharedCheck_2990_;
goto v_resetjp_2983_;
}
v_resetjp_2983_:
{
lean_object* v_err_2986_; lean_object* v___x_2988_; 
v_err_2986_ = lean_ctor_get(v_ending_2903_, 0);
lean_inc(v_err_2986_);
if (v_isShared_2985_ == 0)
{
lean_ctor_set_tag(v___x_2984_, 0);
lean_ctor_set(v___x_2984_, 0, v_err_2986_);
v___x_2988_ = v___x_2984_;
goto v_reusejp_2987_;
}
else
{
lean_object* v_reuseFailAlloc_2989_; 
v_reuseFailAlloc_2989_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2989_, 0, v_err_2986_);
v___x_2988_ = v_reuseFailAlloc_2989_;
goto v_reusejp_2987_;
}
v_reusejp_2987_:
{
v___y_2968_ = v___y_2973_;
v___y_2969_ = v_val_2982_;
v___y_2970_ = v___x_2988_;
goto v___jp_2967_;
}
}
}
}
else
{
lean_object* v_val_2991_; lean_object* v___x_2993_; uint8_t v_isShared_2994_; uint8_t v_isSharedCheck_3002_; 
v_val_2991_ = lean_ctor_get(v_pendingConsumer_2909_, 0);
v_isSharedCheck_3002_ = !lean_is_exclusive(v_pendingConsumer_2909_);
if (v_isSharedCheck_3002_ == 0)
{
v___x_2993_ = v_pendingConsumer_2909_;
v_isShared_2994_ = v_isSharedCheck_3002_;
goto v_resetjp_2992_;
}
else
{
lean_inc(v_val_2991_);
lean_dec(v_pendingConsumer_2909_);
v___x_2993_ = lean_box(0);
v_isShared_2994_ = v_isSharedCheck_3002_;
goto v_resetjp_2992_;
}
v_resetjp_2992_:
{
lean_object* v_val_2995_; lean_object* v___x_2997_; 
v_val_2995_ = lean_ctor_get(v___y_2973_, 0);
lean_inc_ref(v___y_2973_);
if (v_isShared_2994_ == 0)
{
lean_ctor_set(v___x_2993_, 0, v___y_2973_);
v___x_2997_ = v___x_2993_;
goto v_reusejp_2996_;
}
else
{
lean_object* v_reuseFailAlloc_3001_; 
v_reuseFailAlloc_3001_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3001_, 0, v___y_2973_);
v___x_2997_ = v_reuseFailAlloc_3001_;
goto v_reusejp_2996_;
}
v_reusejp_2996_:
{
uint8_t v___x_2998_; 
v___x_2998_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve(v_val_2991_, v___x_2997_);
lean_dec(v_val_2991_);
if (v___x_2998_ == 0)
{
v_leftover_2962_ = v___y_2973_;
v_knownSize_2963_ = v_knownSize_2912_;
v___y_2964_ = v_a_2904_;
goto v___jp_2961_;
}
else
{
lean_object* v___x_2999_; lean_object* v___x_3000_; 
lean_inc(v_val_2995_);
lean_dec_ref_known(v___y_2973_, 1);
v___x_2999_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize(v_knownSize_2912_, v_val_2995_);
lean_dec(v_val_2995_);
v___x_3000_ = lean_box(0);
v_leftover_2962_ = v___x_3000_;
v_knownSize_2963_ = v___x_2999_;
v___y_2964_ = v_a_2904_;
goto v___jp_2961_;
}
}
}
}
}
else
{
lean_dec(v_pendingConsumer_2909_);
v_leftover_2962_ = v___y_2973_;
v_knownSize_2963_ = v_knownSize_2912_;
v___y_2964_ = v_a_2904_;
goto v___jp_2961_;
}
}
}
}
else
{
lean_object* v___x_3021_; 
lean_dec(v___x_2906_);
lean_dec(v_ending_2903_);
v___x_3021_ = lean_box(0);
return v___x_3021_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1___boxed(lean_object* v_ending_3022_, lean_object* v_a_3023_, lean_object* v___y_3024_){
_start:
{
lean_object* v_res_3025_; 
v_res_3025_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1(v_ending_3022_, v_a_3023_);
lean_dec(v_a_3023_);
return v_res_3025_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1(lean_object* v_a_3026_){
_start:
{
lean_object* v___x_3028_; lean_object* v_pendingProducer_3029_; 
v___x_3028_ = lean_st_ref_get(v_a_3026_);
v_pendingProducer_3029_ = lean_ctor_get(v___x_3028_, 0);
lean_inc(v_pendingProducer_3029_);
if (lean_obj_tag(v_pendingProducer_3029_) == 1)
{
lean_object* v_val_3030_; lean_object* v___x_3032_; uint8_t v_isShared_3033_; uint8_t v_isSharedCheck_3064_; 
v_val_3030_ = lean_ctor_get(v_pendingProducer_3029_, 0);
v_isSharedCheck_3064_ = !lean_is_exclusive(v_pendingProducer_3029_);
if (v_isSharedCheck_3064_ == 0)
{
v___x_3032_ = v_pendingProducer_3029_;
v_isShared_3033_ = v_isSharedCheck_3064_;
goto v_resetjp_3031_;
}
else
{
lean_inc(v_val_3030_);
lean_dec(v_pendingProducer_3029_);
v___x_3032_ = lean_box(0);
v_isShared_3033_ = v_isSharedCheck_3064_;
goto v_resetjp_3031_;
}
v_resetjp_3031_:
{
lean_object* v_pendingConsumer_3034_; lean_object* v_interestWaiter_3035_; lean_object* v_closedWaiter_3036_; lean_object* v_ended_3037_; lean_object* v_knownSize_3038_; lean_object* v_pendingIncomplete_3039_; uint8_t v_closeAfterProducer_3040_; lean_object* v___x_3042_; uint8_t v_isShared_3043_; uint8_t v_isSharedCheck_3062_; 
v_pendingConsumer_3034_ = lean_ctor_get(v___x_3028_, 1);
v_interestWaiter_3035_ = lean_ctor_get(v___x_3028_, 2);
v_closedWaiter_3036_ = lean_ctor_get(v___x_3028_, 3);
v_ended_3037_ = lean_ctor_get(v___x_3028_, 4);
v_knownSize_3038_ = lean_ctor_get(v___x_3028_, 5);
v_pendingIncomplete_3039_ = lean_ctor_get(v___x_3028_, 6);
v_closeAfterProducer_3040_ = lean_ctor_get_uint8(v___x_3028_, sizeof(void*)*7);
v_isSharedCheck_3062_ = !lean_is_exclusive(v___x_3028_);
if (v_isSharedCheck_3062_ == 0)
{
lean_object* v_unused_3063_; 
v_unused_3063_ = lean_ctor_get(v___x_3028_, 0);
lean_dec(v_unused_3063_);
v___x_3042_ = v___x_3028_;
v_isShared_3043_ = v_isSharedCheck_3062_;
goto v_resetjp_3041_;
}
else
{
lean_inc(v_pendingIncomplete_3039_);
lean_inc(v_knownSize_3038_);
lean_inc(v_ended_3037_);
lean_inc(v_closedWaiter_3036_);
lean_inc(v_interestWaiter_3035_);
lean_inc(v_pendingConsumer_3034_);
lean_dec(v___x_3028_);
v___x_3042_ = lean_box(0);
v_isShared_3043_ = v_isSharedCheck_3062_;
goto v_resetjp_3041_;
}
v_resetjp_3041_:
{
lean_object* v_chunk_3044_; lean_object* v_done_3045_; lean_object* v___x_3050_; lean_object* v___x_3051_; uint8_t v___x_3052_; lean_object* v___x_3054_; 
v_chunk_3044_ = lean_ctor_get(v_val_3030_, 0);
lean_inc_ref(v_chunk_3044_);
v_done_3045_ = lean_ctor_get(v_val_3030_, 1);
lean_inc(v_done_3045_);
lean_dec(v_val_3030_);
v___x_3050_ = lean_box(0);
v___x_3051_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize(v_knownSize_3038_, v_chunk_3044_);
v___x_3052_ = 0;
if (v_isShared_3043_ == 0)
{
lean_ctor_set(v___x_3042_, 5, v___x_3051_);
lean_ctor_set(v___x_3042_, 0, v___x_3050_);
v___x_3054_ = v___x_3042_;
goto v_reusejp_3053_;
}
else
{
lean_object* v_reuseFailAlloc_3061_; 
v_reuseFailAlloc_3061_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_3061_, 0, v___x_3050_);
lean_ctor_set(v_reuseFailAlloc_3061_, 1, v_pendingConsumer_3034_);
lean_ctor_set(v_reuseFailAlloc_3061_, 2, v_interestWaiter_3035_);
lean_ctor_set(v_reuseFailAlloc_3061_, 3, v_closedWaiter_3036_);
lean_ctor_set(v_reuseFailAlloc_3061_, 4, v_ended_3037_);
lean_ctor_set(v_reuseFailAlloc_3061_, 5, v___x_3051_);
lean_ctor_set(v_reuseFailAlloc_3061_, 6, v_pendingIncomplete_3039_);
v___x_3054_ = v_reuseFailAlloc_3061_;
goto v_reusejp_3053_;
}
v___jp_3046_:
{
lean_object* v___x_3048_; 
if (v_isShared_3033_ == 0)
{
lean_ctor_set(v___x_3032_, 0, v_chunk_3044_);
v___x_3048_ = v___x_3032_;
goto v_reusejp_3047_;
}
else
{
lean_object* v_reuseFailAlloc_3049_; 
v_reuseFailAlloc_3049_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3049_, 0, v_chunk_3044_);
v___x_3048_ = v_reuseFailAlloc_3049_;
goto v_reusejp_3047_;
}
v_reusejp_3047_:
{
return v___x_3048_;
}
}
v_reusejp_3053_:
{
lean_object* v___x_3055_; uint8_t v___x_3056_; lean_object* v___x_3057_; lean_object* v___x_3058_; 
lean_ctor_set_uint8(v___x_3054_, sizeof(void*)*7, v___x_3052_);
v___x_3055_ = lean_st_ref_swap(v_a_3026_, v___x_3054_);
lean_dec(v___x_3055_);
v___x_3056_ = 1;
v___x_3057_ = lean_box(v___x_3056_);
v___x_3058_ = lean_io_promise_resolve(v___x_3057_, v_done_3045_);
lean_dec(v_done_3045_);
if (v_closeAfterProducer_3040_ == 0)
{
goto v___jp_3046_;
}
else
{
lean_object* v___x_3059_; lean_object* v___x_3060_; 
v___x_3059_ = lean_box(0);
v___x_3060_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1_spec__1(v___x_3059_, v_a_3026_);
goto v___jp_3046_;
}
}
}
}
}
else
{
lean_object* v___x_3065_; 
lean_dec(v_pendingProducer_3029_);
lean_dec(v___x_3028_);
v___x_3065_ = lean_box(0);
return v___x_3065_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1___boxed(lean_object* v_a_3066_, lean_object* v___y_3067_){
_start:
{
lean_object* v_res_3068_; 
v_res_3068_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1(v_a_3066_);
lean_dec(v_a_3066_);
return v_res_3068_;
}
}
static lean_object* _init_l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__3(void){
_start:
{
lean_object* v___x_3074_; lean_object* v___x_3075_; 
v___x_3074_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__2));
v___x_3075_ = lean_task_pure(v___x_3074_);
return v___x_3075_;
}
}
static lean_object* _init_l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__4(void){
_start:
{
lean_object* v___x_3076_; lean_object* v___x_3077_; 
v___x_3076_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___lam__0___closed__0));
v___x_3077_ = lean_task_pure(v___x_3076_);
return v___x_3077_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1(lean_object* v___f_3078_, lean_object* v___y_3079_){
_start:
{
lean_object* v___x_3081_; lean_object* v___x_3082_; 
v___x_3081_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__0(v___y_3079_);
v___x_3082_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__1(v___y_3079_);
if (lean_obj_tag(v___x_3082_) == 1)
{
lean_object* v___x_3083_; lean_object* v___x_3084_; 
lean_dec_ref(v___f_3078_);
v___x_3083_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3083_, 0, v___x_3082_);
v___x_3084_ = lean_task_pure(v___x_3083_);
return v___x_3084_;
}
else
{
lean_object* v___x_3085_; lean_object* v_ended_3086_; 
lean_dec(v___x_3082_);
v___x_3085_ = lean_st_ref_get(v___y_3079_);
v_ended_3086_ = lean_ctor_get(v___x_3085_, 4);
lean_inc(v_ended_3086_);
if (lean_obj_tag(v_ended_3086_) == 0)
{
lean_object* v_pendingConsumer_3087_; 
v_pendingConsumer_3087_ = lean_ctor_get(v___x_3085_, 1);
if (lean_obj_tag(v_pendingConsumer_3087_) == 0)
{
lean_object* v_pendingProducer_3088_; lean_object* v_interestWaiter_3089_; lean_object* v_closedWaiter_3090_; lean_object* v_knownSize_3091_; lean_object* v_pendingIncomplete_3092_; uint8_t v_closeAfterProducer_3093_; lean_object* v___x_3095_; uint8_t v_isShared_3096_; uint8_t v_isSharedCheck_3109_; 
v_pendingProducer_3088_ = lean_ctor_get(v___x_3085_, 0);
v_interestWaiter_3089_ = lean_ctor_get(v___x_3085_, 2);
v_closedWaiter_3090_ = lean_ctor_get(v___x_3085_, 3);
v_knownSize_3091_ = lean_ctor_get(v___x_3085_, 5);
v_pendingIncomplete_3092_ = lean_ctor_get(v___x_3085_, 6);
v_closeAfterProducer_3093_ = lean_ctor_get_uint8(v___x_3085_, sizeof(void*)*7);
v_isSharedCheck_3109_ = !lean_is_exclusive(v___x_3085_);
if (v_isSharedCheck_3109_ == 0)
{
lean_object* v_unused_3110_; lean_object* v_unused_3111_; 
v_unused_3110_ = lean_ctor_get(v___x_3085_, 4);
lean_dec(v_unused_3110_);
v_unused_3111_ = lean_ctor_get(v___x_3085_, 1);
lean_dec(v_unused_3111_);
v___x_3095_ = v___x_3085_;
v_isShared_3096_ = v_isSharedCheck_3109_;
goto v_resetjp_3094_;
}
else
{
lean_inc(v_pendingIncomplete_3092_);
lean_inc(v_knownSize_3091_);
lean_inc(v_closedWaiter_3090_);
lean_inc(v_interestWaiter_3089_);
lean_inc(v_pendingProducer_3088_);
lean_dec(v___x_3085_);
v___x_3095_ = lean_box(0);
v_isShared_3096_ = v_isSharedCheck_3109_;
goto v_resetjp_3094_;
}
v_resetjp_3094_:
{
uint8_t v___x_3097_; lean_object* v___x_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; lean_object* v___x_3102_; 
v___x_3097_ = 1;
v___x_3098_ = lean_io_promise_new();
lean_inc(v___x_3098_);
v___x_3099_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3099_, 0, v___x_3098_);
v___x_3100_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3100_, 0, v___x_3099_);
if (v_isShared_3096_ == 0)
{
lean_ctor_set(v___x_3095_, 1, v___x_3100_);
v___x_3102_ = v___x_3095_;
goto v_reusejp_3101_;
}
else
{
lean_object* v_reuseFailAlloc_3108_; 
v_reuseFailAlloc_3108_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_3108_, 0, v_pendingProducer_3088_);
lean_ctor_set(v_reuseFailAlloc_3108_, 1, v___x_3100_);
lean_ctor_set(v_reuseFailAlloc_3108_, 2, v_interestWaiter_3089_);
lean_ctor_set(v_reuseFailAlloc_3108_, 3, v_closedWaiter_3090_);
lean_ctor_set(v_reuseFailAlloc_3108_, 4, v_ended_3086_);
lean_ctor_set(v_reuseFailAlloc_3108_, 5, v_knownSize_3091_);
lean_ctor_set(v_reuseFailAlloc_3108_, 6, v_pendingIncomplete_3092_);
lean_ctor_set_uint8(v_reuseFailAlloc_3108_, sizeof(void*)*7, v_closeAfterProducer_3093_);
v___x_3102_ = v_reuseFailAlloc_3108_;
goto v_reusejp_3101_;
}
v_reusejp_3101_:
{
lean_object* v___x_3103_; lean_object* v___x_3104_; lean_object* v___x_3105_; lean_object* v___x_3106_; lean_object* v___x_3107_; 
v___x_3103_ = lean_st_ref_swap(v___y_3079_, v___x_3102_);
lean_dec(v___x_3103_);
v___x_3104_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__2(v___y_3079_);
v___x_3105_ = lean_io_promise_result_opt(v___x_3098_);
lean_dec(v___x_3098_);
v___x_3106_ = lean_unsigned_to_nat(0u);
v___x_3107_ = lean_task_map(v___f_3078_, v___x_3105_, v___x_3106_, v___x_3097_);
return v___x_3107_;
}
}
}
else
{
lean_object* v___x_3112_; 
lean_dec(v___x_3085_);
lean_dec_ref(v___f_3078_);
v___x_3112_ = lean_obj_once(&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__3, &l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__3_once, _init_l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__3);
return v___x_3112_;
}
}
else
{
lean_object* v_val_3113_; 
lean_dec(v___x_3085_);
lean_dec_ref(v___f_3078_);
v_val_3113_ = lean_ctor_get(v_ended_3086_, 0);
lean_inc(v_val_3113_);
lean_dec_ref_known(v_ended_3086_, 1);
if (lean_obj_tag(v_val_3113_) == 0)
{
lean_object* v___x_3114_; 
v___x_3114_ = lean_obj_once(&l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__4, &l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__4_once, _init_l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___closed__4);
return v___x_3114_;
}
else
{
lean_object* v_err_3115_; lean_object* v___x_3117_; uint8_t v_isShared_3118_; uint8_t v_isSharedCheck_3123_; 
v_err_3115_ = lean_ctor_get(v_val_3113_, 0);
v_isSharedCheck_3123_ = !lean_is_exclusive(v_val_3113_);
if (v_isSharedCheck_3123_ == 0)
{
v___x_3117_ = v_val_3113_;
v_isShared_3118_ = v_isSharedCheck_3123_;
goto v_resetjp_3116_;
}
else
{
lean_inc(v_err_3115_);
lean_dec(v_val_3113_);
v___x_3117_ = lean_box(0);
v_isShared_3118_ = v_isSharedCheck_3123_;
goto v_resetjp_3116_;
}
v_resetjp_3116_:
{
lean_object* v___x_3120_; 
if (v_isShared_3118_ == 0)
{
lean_ctor_set_tag(v___x_3117_, 0);
v___x_3120_ = v___x_3117_;
goto v_reusejp_3119_;
}
else
{
lean_object* v_reuseFailAlloc_3122_; 
v_reuseFailAlloc_3122_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3122_, 0, v_err_3115_);
v___x_3120_ = v_reuseFailAlloc_3122_;
goto v_reusejp_3119_;
}
v_reusejp_3119_:
{
lean_object* v___x_3121_; 
v___x_3121_ = lean_task_pure(v___x_3120_);
return v___x_3121_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1___boxed(lean_object* v___f_3124_, lean_object* v___y_3125_, lean_object* v___y_3126_){
_start:
{
lean_object* v_res_3127_; 
v_res_3127_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___lam__1(v___f_3124_, v___y_3125_);
lean_dec(v___y_3125_);
return v_res_3127_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27(lean_object* v_stream_3131_){
_start:
{
lean_object* v___f_3133_; lean_object* v___x_3134_; 
v___f_3133_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___closed__1));
v___x_3134_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3___redArg(v_stream_3131_, v___f_3133_);
return v___x_3134_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27___boxed(lean_object* v_stream_3135_, lean_object* v_a_3136_){
_start:
{
lean_object* v_res_3137_; 
v_res_3137_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27(v_stream_3135_);
return v_res_3137_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recv___lam__0(lean_object* v_x_3138_){
_start:
{
if (lean_obj_tag(v_x_3138_) == 0)
{
lean_object* v_a_3140_; lean_object* v___x_3142_; uint8_t v_isShared_3143_; uint8_t v_isSharedCheck_3148_; 
v_a_3140_ = lean_ctor_get(v_x_3138_, 0);
v_isSharedCheck_3148_ = !lean_is_exclusive(v_x_3138_);
if (v_isSharedCheck_3148_ == 0)
{
v___x_3142_ = v_x_3138_;
v_isShared_3143_ = v_isSharedCheck_3148_;
goto v_resetjp_3141_;
}
else
{
lean_inc(v_a_3140_);
lean_dec(v_x_3138_);
v___x_3142_ = lean_box(0);
v_isShared_3143_ = v_isSharedCheck_3148_;
goto v_resetjp_3141_;
}
v_resetjp_3141_:
{
lean_object* v___x_3145_; 
if (v_isShared_3143_ == 0)
{
v___x_3145_ = v___x_3142_;
goto v_reusejp_3144_;
}
else
{
lean_object* v_reuseFailAlloc_3147_; 
v_reuseFailAlloc_3147_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3147_, 0, v_a_3140_);
v___x_3145_ = v_reuseFailAlloc_3147_;
goto v_reusejp_3144_;
}
v_reusejp_3144_:
{
lean_object* v___x_3146_; 
v___x_3146_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3146_, 0, v___x_3145_);
return v___x_3146_;
}
}
}
else
{
lean_object* v_a_3149_; lean_object* v___x_3150_; 
v_a_3149_ = lean_ctor_get(v_x_3138_, 0);
lean_inc(v_a_3149_);
lean_dec_ref_known(v_x_3138_, 1);
v___x_3150_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3150_, 0, v_a_3149_);
return v___x_3150_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recv___lam__0___boxed(lean_object* v_x_3151_, lean_object* v___y_3152_){
_start:
{
lean_object* v_res_3153_; 
v_res_3153_ = l_Std_Http_Body_Stream_recv___lam__0(v_x_3151_);
return v_res_3153_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recv(lean_object* v_stream_3155_){
_start:
{
lean_object* v___f_3157_; lean_object* v___x_3158_; uint8_t v___x_3159_; lean_object* v___x_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; 
v___f_3157_ = ((lean_object*)(l_Std_Http_Body_Stream_recv___closed__0));
v___x_3158_ = lean_unsigned_to_nat(0u);
v___x_3159_ = 0;
v___x_3160_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27(v_stream_3155_);
v___x_3161_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3161_, 0, v___x_3160_);
v___x_3162_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3162_, 0, v___x_3161_);
v___x_3163_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3158_, v___x_3159_, v___x_3162_, v___f_3157_);
return v___x_3163_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recv___boxed(lean_object* v_stream_3164_, lean_object* v_a_3165_){
_start:
{
lean_object* v_res_3166_; 
v_res_3166_ = l_Std_Http_Body_Stream_recv(v_stream_3164_);
return v_res_3166_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_close___lam__0(lean_object* v___x_3167_, lean_object* v___y_3168_){
_start:
{
lean_object* v___x_3170_; 
v___x_3170_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3(v___x_3167_, v___y_3168_);
return v___x_3170_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_close___lam__0___boxed(lean_object* v___x_3171_, lean_object* v___y_3172_, lean_object* v___y_3173_){
_start:
{
lean_object* v_res_3174_; 
v_res_3174_ = l_Std_Http_Body_Stream_close___lam__0(v___x_3171_, v___y_3172_);
lean_dec(v___y_3172_);
return v_res_3174_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_close(lean_object* v_stream_3177_){
_start:
{
lean_object* v___f_3179_; lean_object* v___x_3180_; 
v___f_3179_ = ((lean_object*)(l_Std_Http_Body_Stream_close___closed__0));
v___x_3180_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_3177_, v___f_3179_);
return v___x_3180_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_close___boxed(lean_object* v_stream_3181_, lean_object* v_a_3182_){
_start:
{
lean_object* v_res_3183_; 
v_res_3183_ = l_Std_Http_Body_Stream_close(v_stream_3181_);
return v_res_3183_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__0(uint8_t v___x_3184_, lean_object* v_x_3185_){
_start:
{
if (lean_obj_tag(v_x_3185_) == 0)
{
lean_object* v_a_3187_; lean_object* v___x_3189_; uint8_t v_isShared_3190_; uint8_t v_isSharedCheck_3195_; 
v_a_3187_ = lean_ctor_get(v_x_3185_, 0);
v_isSharedCheck_3195_ = !lean_is_exclusive(v_x_3185_);
if (v_isSharedCheck_3195_ == 0)
{
v___x_3189_ = v_x_3185_;
v_isShared_3190_ = v_isSharedCheck_3195_;
goto v_resetjp_3188_;
}
else
{
lean_inc(v_a_3187_);
lean_dec(v_x_3185_);
v___x_3189_ = lean_box(0);
v_isShared_3190_ = v_isSharedCheck_3195_;
goto v_resetjp_3188_;
}
v_resetjp_3188_:
{
lean_object* v___x_3192_; 
if (v_isShared_3190_ == 0)
{
v___x_3192_ = v___x_3189_;
goto v_reusejp_3191_;
}
else
{
lean_object* v_reuseFailAlloc_3194_; 
v_reuseFailAlloc_3194_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3194_, 0, v_a_3187_);
v___x_3192_ = v_reuseFailAlloc_3194_;
goto v_reusejp_3191_;
}
v_reusejp_3191_:
{
lean_object* v___x_3193_; 
v___x_3193_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3193_, 0, v___x_3192_);
return v___x_3193_;
}
}
}
else
{
lean_object* v___x_3197_; uint8_t v_isShared_3198_; uint8_t v_isSharedCheck_3204_; 
v_isSharedCheck_3204_ = !lean_is_exclusive(v_x_3185_);
if (v_isSharedCheck_3204_ == 0)
{
lean_object* v_unused_3205_; 
v_unused_3205_ = lean_ctor_get(v_x_3185_, 0);
lean_dec(v_unused_3205_);
v___x_3197_ = v_x_3185_;
v_isShared_3198_ = v_isSharedCheck_3204_;
goto v_resetjp_3196_;
}
else
{
lean_dec(v_x_3185_);
v___x_3197_ = lean_box(0);
v_isShared_3198_ = v_isSharedCheck_3204_;
goto v_resetjp_3196_;
}
v_resetjp_3196_:
{
lean_object* v___x_3199_; lean_object* v___x_3201_; 
v___x_3199_ = lean_box(v___x_3184_);
if (v_isShared_3198_ == 0)
{
lean_ctor_set(v___x_3197_, 0, v___x_3199_);
v___x_3201_ = v___x_3197_;
goto v_reusejp_3200_;
}
else
{
lean_object* v_reuseFailAlloc_3203_; 
v_reuseFailAlloc_3203_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3203_, 0, v___x_3199_);
v___x_3201_ = v_reuseFailAlloc_3203_;
goto v_reusejp_3200_;
}
v_reusejp_3200_:
{
lean_object* v___x_3202_; 
v___x_3202_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3202_, 0, v___x_3201_);
return v___x_3202_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__0___boxed(lean_object* v___x_3206_, lean_object* v_x_3207_, lean_object* v___y_3208_){
_start:
{
uint8_t v___x_1436__boxed_3209_; lean_object* v_res_3210_; 
v___x_1436__boxed_3209_ = lean_unbox(v___x_3206_);
v_res_3210_ = l_Std_Http_Body_Stream_closeIfAbandoned___lam__0(v___x_1436__boxed_3209_, v_x_3207_);
return v_res_3210_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__1(lean_object* v___y_3214_, lean_object* v_x_3215_){
_start:
{
uint8_t v___y_3218_; 
if (lean_obj_tag(v_x_3215_) == 0)
{
lean_object* v_a_3222_; lean_object* v___x_3224_; uint8_t v_isShared_3225_; uint8_t v_isSharedCheck_3230_; 
v_a_3222_ = lean_ctor_get(v_x_3215_, 0);
v_isSharedCheck_3230_ = !lean_is_exclusive(v_x_3215_);
if (v_isSharedCheck_3230_ == 0)
{
v___x_3224_ = v_x_3215_;
v_isShared_3225_ = v_isSharedCheck_3230_;
goto v_resetjp_3223_;
}
else
{
lean_inc(v_a_3222_);
lean_dec(v_x_3215_);
v___x_3224_ = lean_box(0);
v_isShared_3225_ = v_isSharedCheck_3230_;
goto v_resetjp_3223_;
}
v_resetjp_3223_:
{
lean_object* v___x_3227_; 
if (v_isShared_3225_ == 0)
{
v___x_3227_ = v___x_3224_;
goto v_reusejp_3226_;
}
else
{
lean_object* v_reuseFailAlloc_3229_; 
v_reuseFailAlloc_3229_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3229_, 0, v_a_3222_);
v___x_3227_ = v_reuseFailAlloc_3229_;
goto v_reusejp_3226_;
}
v_reusejp_3226_:
{
lean_object* v___x_3228_; 
v___x_3228_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3228_, 0, v___x_3227_);
return v___x_3228_;
}
}
}
else
{
lean_object* v_a_3231_; lean_object* v_ended_3232_; 
v_a_3231_ = lean_ctor_get(v_x_3215_, 0);
lean_inc(v_a_3231_);
lean_dec_ref_known(v_x_3215_, 1);
v_ended_3232_ = lean_ctor_get(v_a_3231_, 4);
if (lean_obj_tag(v_ended_3232_) == 0)
{
lean_object* v_pendingConsumer_3233_; 
v_pendingConsumer_3233_ = lean_ctor_get(v_a_3231_, 1);
lean_inc(v_pendingConsumer_3233_);
lean_dec(v_a_3231_);
if (lean_obj_tag(v_pendingConsumer_3233_) == 0)
{
lean_object* v___f_3234_; lean_object* v___x_3235_; lean_object* v___x_3236_; uint8_t v___x_3237_; lean_object* v___x_3238_; lean_object* v___x_3239_; 
v___f_3234_ = ((lean_object*)(l_Std_Http_Body_Stream_closeIfAbandoned___lam__1___closed__0));
v___x_3235_ = lean_box(0);
v___x_3236_ = lean_unsigned_to_nat(0u);
v___x_3237_ = 0;
v___x_3238_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3(v___x_3235_, v___y_3214_);
v___x_3239_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3236_, v___x_3237_, v___x_3238_, v___f_3234_);
return v___x_3239_;
}
else
{
uint8_t v___x_3240_; 
lean_dec_ref_known(v_pendingConsumer_3233_, 1);
v___x_3240_ = 0;
v___y_3218_ = v___x_3240_;
goto v___jp_3217_;
}
}
else
{
uint8_t v___x_3241_; 
lean_dec(v_a_3231_);
v___x_3241_ = 0;
v___y_3218_ = v___x_3241_;
goto v___jp_3217_;
}
}
v___jp_3217_:
{
lean_object* v___x_3219_; lean_object* v___x_3220_; lean_object* v___x_3221_; 
v___x_3219_ = lean_box(v___y_3218_);
v___x_3220_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3220_, 0, v___x_3219_);
v___x_3221_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3221_, 0, v___x_3220_);
return v___x_3221_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__1___boxed(lean_object* v___y_3242_, lean_object* v_x_3243_, lean_object* v___y_3244_){
_start:
{
lean_object* v_res_3245_; 
v_res_3245_ = l_Std_Http_Body_Stream_closeIfAbandoned___lam__1(v___y_3242_, v_x_3243_);
lean_dec(v___y_3242_);
return v_res_3245_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__2(lean_object* v___y_3246_, lean_object* v___f_3247_, lean_object* v_x_3248_){
_start:
{
if (lean_obj_tag(v_x_3248_) == 0)
{
lean_object* v_a_3250_; lean_object* v___x_3252_; uint8_t v_isShared_3253_; uint8_t v_isSharedCheck_3258_; 
lean_dec_ref(v___f_3247_);
v_a_3250_ = lean_ctor_get(v_x_3248_, 0);
v_isSharedCheck_3258_ = !lean_is_exclusive(v_x_3248_);
if (v_isSharedCheck_3258_ == 0)
{
v___x_3252_ = v_x_3248_;
v_isShared_3253_ = v_isSharedCheck_3258_;
goto v_resetjp_3251_;
}
else
{
lean_inc(v_a_3250_);
lean_dec(v_x_3248_);
v___x_3252_ = lean_box(0);
v_isShared_3253_ = v_isSharedCheck_3258_;
goto v_resetjp_3251_;
}
v_resetjp_3251_:
{
lean_object* v___x_3255_; 
if (v_isShared_3253_ == 0)
{
v___x_3255_ = v___x_3252_;
goto v_reusejp_3254_;
}
else
{
lean_object* v_reuseFailAlloc_3257_; 
v_reuseFailAlloc_3257_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3257_, 0, v_a_3250_);
v___x_3255_ = v_reuseFailAlloc_3257_;
goto v_reusejp_3254_;
}
v_reusejp_3254_:
{
lean_object* v___x_3256_; 
v___x_3256_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3256_, 0, v___x_3255_);
return v___x_3256_;
}
}
}
else
{
lean_object* v___x_3260_; uint8_t v_isShared_3261_; uint8_t v_isSharedCheck_3270_; 
v_isSharedCheck_3270_ = !lean_is_exclusive(v_x_3248_);
if (v_isSharedCheck_3270_ == 0)
{
lean_object* v_unused_3271_; 
v_unused_3271_ = lean_ctor_get(v_x_3248_, 0);
lean_dec(v_unused_3271_);
v___x_3260_ = v_x_3248_;
v_isShared_3261_ = v_isSharedCheck_3270_;
goto v_resetjp_3259_;
}
else
{
lean_dec(v_x_3248_);
v___x_3260_ = lean_box(0);
v_isShared_3261_ = v_isSharedCheck_3270_;
goto v_resetjp_3259_;
}
v_resetjp_3259_:
{
lean_object* v___x_3262_; uint8_t v___x_3263_; lean_object* v___x_3264_; lean_object* v___x_3266_; 
v___x_3262_ = lean_unsigned_to_nat(0u);
v___x_3263_ = 0;
v___x_3264_ = lean_st_ref_get(v___y_3246_);
if (v_isShared_3261_ == 0)
{
lean_ctor_set(v___x_3260_, 0, v___x_3264_);
v___x_3266_ = v___x_3260_;
goto v_reusejp_3265_;
}
else
{
lean_object* v_reuseFailAlloc_3269_; 
v_reuseFailAlloc_3269_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3269_, 0, v___x_3264_);
v___x_3266_ = v_reuseFailAlloc_3269_;
goto v_reusejp_3265_;
}
v_reusejp_3265_:
{
lean_object* v___x_3267_; lean_object* v___x_3268_; 
v___x_3267_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3267_, 0, v___x_3266_);
v___x_3268_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3262_, v___x_3263_, v___x_3267_, v___f_3247_);
return v___x_3268_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__2___boxed(lean_object* v___y_3272_, lean_object* v___f_3273_, lean_object* v_x_3274_, lean_object* v___y_3275_){
_start:
{
lean_object* v_res_3276_; 
v_res_3276_ = l_Std_Http_Body_Stream_closeIfAbandoned___lam__2(v___y_3272_, v___f_3273_, v_x_3274_);
lean_dec(v___y_3272_);
return v_res_3276_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__3(lean_object* v___y_3277_){
_start:
{
lean_object* v___f_3279_; lean_object* v___f_3280_; lean_object* v___x_3281_; uint8_t v___x_3282_; lean_object* v___x_3283_; lean_object* v___x_3284_; 
lean_inc_n(v___y_3277_, 2);
v___f_3279_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_closeIfAbandoned___lam__1___boxed), 3, 1);
lean_closure_set(v___f_3279_, 0, v___y_3277_);
v___f_3280_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_closeIfAbandoned___lam__2___boxed), 4, 2);
lean_closure_set(v___f_3280_, 0, v___y_3277_);
lean_closure_set(v___f_3280_, 1, v___f_3279_);
v___x_3281_ = lean_unsigned_to_nat(0u);
v___x_3282_ = 0;
v___x_3283_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_3277_);
v___x_3284_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3281_, v___x_3282_, v___x_3283_, v___f_3280_);
return v___x_3284_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___lam__3___boxed(lean_object* v___y_3285_, lean_object* v___y_3286_){
_start:
{
lean_object* v_res_3287_; 
v_res_3287_ = l_Std_Http_Body_Stream_closeIfAbandoned___lam__3(v___y_3285_);
lean_dec(v___y_3285_);
return v_res_3287_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned(lean_object* v_stream_3289_){
_start:
{
lean_object* v___f_3291_; lean_object* v___x_3292_; 
v___f_3291_ = ((lean_object*)(l_Std_Http_Body_Stream_closeIfAbandoned___closed__0));
v___x_3292_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_3289_, v___f_3291_);
return v___x_3292_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeIfAbandoned___boxed(lean_object* v_stream_3293_, lean_object* v_a_3294_){
_start:
{
lean_object* v_res_3295_; 
v_res_3295_ = l_Std_Http_Body_Stream_closeIfAbandoned(v_stream_3293_);
return v_res_3295_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeWithError___lam__0(lean_object* v_err_3296_, lean_object* v___y_3297_, lean_object* v_x_3298_){
_start:
{
if (lean_obj_tag(v_x_3298_) == 0)
{
lean_object* v_a_3300_; lean_object* v___x_3302_; uint8_t v_isShared_3303_; uint8_t v_isSharedCheck_3308_; 
lean_dec(v_err_3296_);
v_a_3300_ = lean_ctor_get(v_x_3298_, 0);
v_isSharedCheck_3308_ = !lean_is_exclusive(v_x_3298_);
if (v_isSharedCheck_3308_ == 0)
{
v___x_3302_ = v_x_3298_;
v_isShared_3303_ = v_isSharedCheck_3308_;
goto v_resetjp_3301_;
}
else
{
lean_inc(v_a_3300_);
lean_dec(v_x_3298_);
v___x_3302_ = lean_box(0);
v_isShared_3303_ = v_isSharedCheck_3308_;
goto v_resetjp_3301_;
}
v_resetjp_3301_:
{
lean_object* v___x_3305_; 
if (v_isShared_3303_ == 0)
{
v___x_3305_ = v___x_3302_;
goto v_reusejp_3304_;
}
else
{
lean_object* v_reuseFailAlloc_3307_; 
v_reuseFailAlloc_3307_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3307_, 0, v_a_3300_);
v___x_3305_ = v_reuseFailAlloc_3307_;
goto v_reusejp_3304_;
}
v_reusejp_3304_:
{
lean_object* v___x_3306_; 
v___x_3306_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3306_, 0, v___x_3305_);
return v___x_3306_;
}
}
}
else
{
lean_object* v_a_3309_; uint8_t v_closeAfterProducer_3310_; 
v_a_3309_ = lean_ctor_get(v_x_3298_, 0);
lean_inc(v_a_3309_);
lean_dec_ref_known(v_x_3298_, 1);
v_closeAfterProducer_3310_ = lean_ctor_get_uint8(v_a_3309_, sizeof(void*)*7);
lean_dec(v_a_3309_);
if (v_closeAfterProducer_3310_ == 0)
{
lean_object* v___x_3311_; lean_object* v___x_3312_; 
v___x_3311_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3311_, 0, v_err_3296_);
v___x_3312_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3(v___x_3311_, v___y_3297_);
return v___x_3312_;
}
else
{
lean_object* v___x_3313_; 
lean_dec(v_err_3296_);
v___x_3313_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_3313_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeWithError___lam__0___boxed(lean_object* v_err_3314_, lean_object* v___y_3315_, lean_object* v_x_3316_, lean_object* v___y_3317_){
_start:
{
lean_object* v_res_3318_; 
v_res_3318_ = l_Std_Http_Body_Stream_closeWithError___lam__0(v_err_3314_, v___y_3315_, v_x_3316_);
lean_dec(v___y_3315_);
return v_res_3318_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeWithError___lam__1(lean_object* v_err_3319_, lean_object* v___y_3320_){
_start:
{
lean_object* v___f_3322_; lean_object* v___x_3323_; uint8_t v___x_3324_; lean_object* v___x_3325_; lean_object* v___x_3326_; lean_object* v___x_3327_; lean_object* v___x_3328_; 
lean_inc(v___y_3320_);
v___f_3322_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_closeWithError___lam__0___boxed), 4, 2);
lean_closure_set(v___f_3322_, 0, v_err_3319_);
lean_closure_set(v___f_3322_, 1, v___y_3320_);
v___x_3323_ = lean_unsigned_to_nat(0u);
v___x_3324_ = 0;
v___x_3325_ = lean_st_ref_get(v___y_3320_);
v___x_3326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3326_, 0, v___x_3325_);
v___x_3327_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3327_, 0, v___x_3326_);
v___x_3328_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3323_, v___x_3324_, v___x_3327_, v___f_3322_);
return v___x_3328_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeWithError___lam__1___boxed(lean_object* v_err_3329_, lean_object* v___y_3330_, lean_object* v___y_3331_){
_start:
{
lean_object* v_res_3332_; 
v_res_3332_ = l_Std_Http_Body_Stream_closeWithError___lam__1(v_err_3329_, v___y_3330_);
lean_dec(v___y_3330_);
return v_res_3332_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeWithError(lean_object* v_stream_3333_, lean_object* v_err_3334_){
_start:
{
lean_object* v___f_3336_; lean_object* v___x_3337_; 
v___f_3336_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_closeWithError___lam__1___boxed), 3, 1);
lean_closure_set(v___f_3336_, 0, v_err_3334_);
v___x_3337_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_3333_, v___f_3336_);
return v___x_3337_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closeWithError___boxed(lean_object* v_stream_3338_, lean_object* v_err_3339_, lean_object* v_a_3340_){
_start:
{
lean_object* v_res_3341_; 
v_res_3341_ = l_Std_Http_Body_Stream_closeWithError(v_stream_3338_, v_err_3339_);
return v_res_3341_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_isClosed___lam__0(lean_object* v_____do__lift_3342_, lean_object* v___y_3343_){
_start:
{
uint8_t v___y_3346_; lean_object* v_ended_3350_; 
v_ended_3350_ = lean_ctor_get(v_____do__lift_3342_, 4);
if (lean_obj_tag(v_ended_3350_) == 0)
{
uint8_t v___x_3351_; 
v___x_3351_ = 0;
v___y_3346_ = v___x_3351_;
goto v___jp_3345_;
}
else
{
uint8_t v___x_3352_; 
v___x_3352_ = 1;
v___y_3346_ = v___x_3352_;
goto v___jp_3345_;
}
v___jp_3345_:
{
lean_object* v___x_3347_; lean_object* v___x_3348_; lean_object* v___x_3349_; 
v___x_3347_ = lean_box(v___y_3346_);
v___x_3348_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3348_, 0, v___x_3347_);
v___x_3349_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3349_, 0, v___x_3348_);
return v___x_3349_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_isClosed___lam__0___boxed(lean_object* v_____do__lift_3353_, lean_object* v___y_3354_, lean_object* v___y_3355_){
_start:
{
lean_object* v_res_3356_; 
v_res_3356_ = l_Std_Http_Body_Stream_isClosed___lam__0(v_____do__lift_3353_, v___y_3354_);
lean_dec(v___y_3354_);
lean_dec_ref(v_____do__lift_3353_);
return v_res_3356_;
}
}
static lean_object* _init_l_Std_Http_Body_Stream_isClosed___closed__1(void){
_start:
{
lean_object* v___x_3358_; 
v___x_3358_ = l_Std_Async_EAsync_instMonad___redArg();
return v___x_3358_;
}
}
static lean_object* _init_l_Std_Http_Body_Stream_isClosed___closed__2(void){
_start:
{
lean_object* v___x_3359_; 
v___x_3359_ = l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg();
return v___x_3359_;
}
}
static lean_object* _init_l_Std_Http_Body_Stream_isClosed___closed__6(void){
_start:
{
lean_object* v___x_3365_; lean_object* v___f_3366_; lean_object* v___f_3367_; 
v___x_3365_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__2, &l_Std_Http_Body_Stream_isClosed___closed__2_once, _init_l_Std_Http_Body_Stream_isClosed___closed__2);
v___f_3366_ = ((lean_object*)(l_Std_Http_Body_Stream_isClosed___closed__5));
v___f_3367_ = lean_alloc_closure((void*)(l_instMonadLiftTOfMonadLift___redArg___lam__0), 4, 2);
lean_closure_set(v___f_3367_, 0, v___f_3366_);
lean_closure_set(v___f_3367_, 1, v___x_3365_);
return v___f_3367_;
}
}
static lean_object* _init_l_Std_Http_Body_Stream_isClosed___closed__11(void){
_start:
{
lean_object* v___x_3376_; lean_object* v___f_3377_; lean_object* v___f_3378_; 
v___x_3376_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__2, &l_Std_Http_Body_Stream_isClosed___closed__2_once, _init_l_Std_Http_Body_Stream_isClosed___closed__2);
v___f_3377_ = ((lean_object*)(l_Std_Http_Body_Stream_isClosed___closed__10));
v___f_3378_ = lean_alloc_closure((void*)(l_instMonadLiftTOfMonadLift___redArg___lam__0), 4, 2);
lean_closure_set(v___f_3378_, 0, v___f_3377_);
lean_closure_set(v___f_3378_, 1, v___x_3376_);
return v___f_3378_;
}
}
static lean_object* _init_l_Std_Http_Body_Stream_isClosed___closed__12(void){
_start:
{
lean_object* v___f_3379_; lean_object* v___x_3380_; 
v___f_3379_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__11, &l_Std_Http_Body_Stream_isClosed___closed__11_once, _init_l_Std_Http_Body_Stream_isClosed___closed__11);
v___x_3380_ = lean_alloc_closure((void*)(l_StateRefT_x27_get___boxed), 5, 4);
lean_closure_set(v___x_3380_, 0, lean_box(0));
lean_closure_set(v___x_3380_, 1, lean_box(0));
lean_closure_set(v___x_3380_, 2, lean_box(0));
lean_closure_set(v___x_3380_, 3, v___f_3379_);
return v___x_3380_;
}
}
static lean_object* _init_l_Std_Http_Body_Stream_isClosed___closed__13(void){
_start:
{
lean_object* v___f_3381_; lean_object* v___x_3382_; lean_object* v___x_3383_; lean_object* v___x_3384_; 
v___f_3381_ = ((lean_object*)(l_Std_Http_Body_Stream_isClosed___closed__0));
v___x_3382_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__12, &l_Std_Http_Body_Stream_isClosed___closed__12_once, _init_l_Std_Http_Body_Stream_isClosed___closed__12);
v___x_3383_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__1, &l_Std_Http_Body_Stream_isClosed___closed__1_once, _init_l_Std_Http_Body_Stream_isClosed___closed__1);
v___x_3384_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_3384_, 0, lean_box(0));
lean_closure_set(v___x_3384_, 1, lean_box(0));
lean_closure_set(v___x_3384_, 2, v___x_3383_);
lean_closure_set(v___x_3384_, 3, lean_box(0));
lean_closure_set(v___x_3384_, 4, lean_box(0));
lean_closure_set(v___x_3384_, 5, v___x_3382_);
lean_closure_set(v___x_3384_, 6, v___f_3381_);
return v___x_3384_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_isClosed(lean_object* v_stream_3385_){
_start:
{
lean_object* v___x_3387_; lean_object* v___f_3388_; lean_object* v___f_3389_; lean_object* v___x_3390_; lean_object* v___x_220__overap_3391_; lean_object* v___x_3392_; 
v___x_3387_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__1, &l_Std_Http_Body_Stream_isClosed___closed__1_once, _init_l_Std_Http_Body_Stream_isClosed___closed__1);
v___f_3388_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__6, &l_Std_Http_Body_Stream_isClosed___closed__6_once, _init_l_Std_Http_Body_Stream_isClosed___closed__6);
v___f_3389_ = ((lean_object*)(l_Std_Http_Body_Stream_isClosed___closed__7));
v___x_3390_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__13, &l_Std_Http_Body_Stream_isClosed___closed__13_once, _init_l_Std_Http_Body_Stream_isClosed___closed__13);
v___x_220__overap_3391_ = l_Std_Mutex_atomically___redArg(v___x_3387_, v___f_3388_, v___f_3389_, v_stream_3385_, v___x_3390_);
v___x_3392_ = lean_apply_1(v___x_220__overap_3391_, lean_box(0));
return v___x_3392_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_isClosed___boxed(lean_object* v_stream_3393_, lean_object* v_a_3394_){
_start:
{
lean_object* v_res_3395_; 
v_res_3395_ = l_Std_Http_Body_Stream_isClosed(v_stream_3393_);
return v_res_3395_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_getKnownSize___lam__0(lean_object* v_____do__lift_3396_, lean_object* v___y_3397_){
_start:
{
lean_object* v_knownSize_3399_; lean_object* v___x_3400_; lean_object* v___x_3401_; 
v_knownSize_3399_ = lean_ctor_get(v_____do__lift_3396_, 5);
lean_inc(v_knownSize_3399_);
v___x_3400_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3400_, 0, v_knownSize_3399_);
v___x_3401_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3401_, 0, v___x_3400_);
return v___x_3401_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_getKnownSize___lam__0___boxed(lean_object* v_____do__lift_3402_, lean_object* v___y_3403_, lean_object* v___y_3404_){
_start:
{
lean_object* v_res_3405_; 
v_res_3405_ = l_Std_Http_Body_Stream_getKnownSize___lam__0(v_____do__lift_3402_, v___y_3403_);
lean_dec(v___y_3403_);
lean_dec_ref(v_____do__lift_3402_);
return v_res_3405_;
}
}
static lean_object* _init_l_Std_Http_Body_Stream_getKnownSize___closed__1(void){
_start:
{
lean_object* v___f_3407_; lean_object* v___x_3408_; lean_object* v___x_3409_; lean_object* v___x_3410_; 
v___f_3407_ = ((lean_object*)(l_Std_Http_Body_Stream_getKnownSize___closed__0));
v___x_3408_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__12, &l_Std_Http_Body_Stream_isClosed___closed__12_once, _init_l_Std_Http_Body_Stream_isClosed___closed__12);
v___x_3409_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__1, &l_Std_Http_Body_Stream_isClosed___closed__1_once, _init_l_Std_Http_Body_Stream_isClosed___closed__1);
v___x_3410_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_3410_, 0, lean_box(0));
lean_closure_set(v___x_3410_, 1, lean_box(0));
lean_closure_set(v___x_3410_, 2, v___x_3409_);
lean_closure_set(v___x_3410_, 3, lean_box(0));
lean_closure_set(v___x_3410_, 4, lean_box(0));
lean_closure_set(v___x_3410_, 5, v___x_3408_);
lean_closure_set(v___x_3410_, 6, v___f_3407_);
return v___x_3410_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_getKnownSize(lean_object* v_stream_3411_){
_start:
{
lean_object* v___x_3413_; lean_object* v___f_3414_; lean_object* v___f_3415_; lean_object* v___x_3416_; lean_object* v___x_214__overap_3417_; lean_object* v___x_3418_; 
v___x_3413_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__1, &l_Std_Http_Body_Stream_isClosed___closed__1_once, _init_l_Std_Http_Body_Stream_isClosed___closed__1);
v___f_3414_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__6, &l_Std_Http_Body_Stream_isClosed___closed__6_once, _init_l_Std_Http_Body_Stream_isClosed___closed__6);
v___f_3415_ = ((lean_object*)(l_Std_Http_Body_Stream_isClosed___closed__7));
v___x_3416_ = lean_obj_once(&l_Std_Http_Body_Stream_getKnownSize___closed__1, &l_Std_Http_Body_Stream_getKnownSize___closed__1_once, _init_l_Std_Http_Body_Stream_getKnownSize___closed__1);
v___x_214__overap_3417_ = l_Std_Mutex_atomically___redArg(v___x_3413_, v___f_3414_, v___f_3415_, v_stream_3411_, v___x_3416_);
v___x_3418_ = lean_apply_1(v___x_214__overap_3417_, lean_box(0));
return v___x_3418_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_getKnownSize___boxed(lean_object* v_stream_3419_, lean_object* v_a_3420_){
_start:
{
lean_object* v_res_3421_; 
v_res_3421_ = l_Std_Http_Body_Stream_getKnownSize(v_stream_3419_);
return v_res_3421_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_setKnownSize___lam__0(lean_object* v_size_3422_, lean_object* v___y_3423_){
_start:
{
lean_object* v___x_3425_; lean_object* v_pendingProducer_3426_; lean_object* v_pendingConsumer_3427_; lean_object* v_interestWaiter_3428_; lean_object* v_closedWaiter_3429_; lean_object* v_ended_3430_; lean_object* v_pendingIncomplete_3431_; uint8_t v_closeAfterProducer_3432_; lean_object* v___x_3434_; uint8_t v_isShared_3435_; uint8_t v_isSharedCheck_3441_; 
v___x_3425_ = lean_st_ref_take(v___y_3423_);
v_pendingProducer_3426_ = lean_ctor_get(v___x_3425_, 0);
v_pendingConsumer_3427_ = lean_ctor_get(v___x_3425_, 1);
v_interestWaiter_3428_ = lean_ctor_get(v___x_3425_, 2);
v_closedWaiter_3429_ = lean_ctor_get(v___x_3425_, 3);
v_ended_3430_ = lean_ctor_get(v___x_3425_, 4);
v_pendingIncomplete_3431_ = lean_ctor_get(v___x_3425_, 6);
v_closeAfterProducer_3432_ = lean_ctor_get_uint8(v___x_3425_, sizeof(void*)*7);
v_isSharedCheck_3441_ = !lean_is_exclusive(v___x_3425_);
if (v_isSharedCheck_3441_ == 0)
{
lean_object* v_unused_3442_; 
v_unused_3442_ = lean_ctor_get(v___x_3425_, 5);
lean_dec(v_unused_3442_);
v___x_3434_ = v___x_3425_;
v_isShared_3435_ = v_isSharedCheck_3441_;
goto v_resetjp_3433_;
}
else
{
lean_inc(v_pendingIncomplete_3431_);
lean_inc(v_ended_3430_);
lean_inc(v_closedWaiter_3429_);
lean_inc(v_interestWaiter_3428_);
lean_inc(v_pendingConsumer_3427_);
lean_inc(v_pendingProducer_3426_);
lean_dec(v___x_3425_);
v___x_3434_ = lean_box(0);
v_isShared_3435_ = v_isSharedCheck_3441_;
goto v_resetjp_3433_;
}
v_resetjp_3433_:
{
lean_object* v___x_3437_; 
if (v_isShared_3435_ == 0)
{
lean_ctor_set(v___x_3434_, 5, v_size_3422_);
v___x_3437_ = v___x_3434_;
goto v_reusejp_3436_;
}
else
{
lean_object* v_reuseFailAlloc_3440_; 
v_reuseFailAlloc_3440_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_3440_, 0, v_pendingProducer_3426_);
lean_ctor_set(v_reuseFailAlloc_3440_, 1, v_pendingConsumer_3427_);
lean_ctor_set(v_reuseFailAlloc_3440_, 2, v_interestWaiter_3428_);
lean_ctor_set(v_reuseFailAlloc_3440_, 3, v_closedWaiter_3429_);
lean_ctor_set(v_reuseFailAlloc_3440_, 4, v_ended_3430_);
lean_ctor_set(v_reuseFailAlloc_3440_, 5, v_size_3422_);
lean_ctor_set(v_reuseFailAlloc_3440_, 6, v_pendingIncomplete_3431_);
lean_ctor_set_uint8(v_reuseFailAlloc_3440_, sizeof(void*)*7, v_closeAfterProducer_3432_);
v___x_3437_ = v_reuseFailAlloc_3440_;
goto v_reusejp_3436_;
}
v_reusejp_3436_:
{
lean_object* v___x_3438_; lean_object* v___x_3439_; 
v___x_3438_ = lean_st_ref_put(v___y_3423_, v___x_3437_);
v___x_3439_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_3439_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_setKnownSize___lam__0___boxed(lean_object* v_size_3443_, lean_object* v___y_3444_, lean_object* v___y_3445_){
_start:
{
lean_object* v_res_3446_; 
v_res_3446_ = l_Std_Http_Body_Stream_setKnownSize___lam__0(v_size_3443_, v___y_3444_);
lean_dec(v___y_3444_);
return v_res_3446_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_setKnownSize(lean_object* v_stream_3447_, lean_object* v_size_3448_){
_start:
{
lean_object* v___f_3450_; lean_object* v___x_3451_; lean_object* v___f_3452_; lean_object* v___f_3453_; lean_object* v___x_210__overap_3454_; lean_object* v___x_3455_; 
v___f_3450_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_setKnownSize___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3450_, 0, v_size_3448_);
v___x_3451_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__1, &l_Std_Http_Body_Stream_isClosed___closed__1_once, _init_l_Std_Http_Body_Stream_isClosed___closed__1);
v___f_3452_ = lean_obj_once(&l_Std_Http_Body_Stream_isClosed___closed__6, &l_Std_Http_Body_Stream_isClosed___closed__6_once, _init_l_Std_Http_Body_Stream_isClosed___closed__6);
v___f_3453_ = ((lean_object*)(l_Std_Http_Body_Stream_isClosed___closed__7));
v___x_210__overap_3454_ = l_Std_Mutex_atomically___redArg(v___x_3451_, v___f_3452_, v___f_3453_, v_stream_3447_, v___f_3450_);
v___x_3455_ = lean_apply_1(v___x_210__overap_3454_, lean_box(0));
return v___x_3455_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_setKnownSize___boxed(lean_object* v_stream_3456_, lean_object* v_size_3457_, lean_object* v_a_3458_){
_start:
{
lean_object* v_res_3459_; 
v_res_3459_ = l_Std_Http_Body_Stream_setKnownSize(v_stream_3456_, v_size_3457_);
return v_res_3459_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___lam__0(lean_object* v_pendingProducer_3460_, lean_object* v_pendingConsumer_3461_, lean_object* v_closedWaiter_3462_, lean_object* v_ended_3463_, lean_object* v_knownSize_3464_, lean_object* v_pendingIncomplete_3465_, uint8_t v_closeAfterProducer_3466_, lean_object* v_a_3467_, lean_object* v___x_3468_, lean_object* v_x_3469_){
_start:
{
if (lean_obj_tag(v_x_3469_) == 0)
{
lean_object* v___x_3471_; 
lean_dec(v_pendingIncomplete_3465_);
lean_dec(v_knownSize_3464_);
lean_dec(v_ended_3463_);
lean_dec(v_closedWaiter_3462_);
lean_dec(v_pendingConsumer_3461_);
lean_dec(v_pendingProducer_3460_);
v___x_3471_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3471_, 0, v_x_3469_);
return v___x_3471_;
}
else
{
lean_object* v___x_3473_; uint8_t v_isShared_3474_; uint8_t v_isSharedCheck_3482_; 
v_isSharedCheck_3482_ = !lean_is_exclusive(v_x_3469_);
if (v_isSharedCheck_3482_ == 0)
{
lean_object* v_unused_3483_; 
v_unused_3483_ = lean_ctor_get(v_x_3469_, 0);
lean_dec(v_unused_3483_);
v___x_3473_ = v_x_3469_;
v_isShared_3474_ = v_isSharedCheck_3482_;
goto v_resetjp_3472_;
}
else
{
lean_dec(v_x_3469_);
v___x_3473_ = lean_box(0);
v_isShared_3474_ = v_isSharedCheck_3482_;
goto v_resetjp_3472_;
}
v_resetjp_3472_:
{
lean_object* v___x_3475_; lean_object* v___x_3476_; lean_object* v___x_3477_; lean_object* v___x_3479_; 
v___x_3475_ = lean_box(0);
v___x_3476_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_3476_, 0, v_pendingProducer_3460_);
lean_ctor_set(v___x_3476_, 1, v_pendingConsumer_3461_);
lean_ctor_set(v___x_3476_, 2, v___x_3475_);
lean_ctor_set(v___x_3476_, 3, v_closedWaiter_3462_);
lean_ctor_set(v___x_3476_, 4, v_ended_3463_);
lean_ctor_set(v___x_3476_, 5, v_knownSize_3464_);
lean_ctor_set(v___x_3476_, 6, v_pendingIncomplete_3465_);
lean_ctor_set_uint8(v___x_3476_, sizeof(void*)*7, v_closeAfterProducer_3466_);
v___x_3477_ = lean_st_ref_swap(v_a_3467_, v___x_3476_);
lean_dec(v___x_3477_);
if (v_isShared_3474_ == 0)
{
lean_ctor_set(v___x_3473_, 0, v___x_3468_);
v___x_3479_ = v___x_3473_;
goto v_reusejp_3478_;
}
else
{
lean_object* v_reuseFailAlloc_3481_; 
v_reuseFailAlloc_3481_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3481_, 0, v___x_3468_);
v___x_3479_ = v_reuseFailAlloc_3481_;
goto v_reusejp_3478_;
}
v_reusejp_3478_:
{
lean_object* v___x_3480_; 
v___x_3480_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3480_, 0, v___x_3479_);
return v___x_3480_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___lam__0___boxed(lean_object* v_pendingProducer_3484_, lean_object* v_pendingConsumer_3485_, lean_object* v_closedWaiter_3486_, lean_object* v_ended_3487_, lean_object* v_knownSize_3488_, lean_object* v_pendingIncomplete_3489_, lean_object* v_closeAfterProducer_3490_, lean_object* v_a_3491_, lean_object* v___x_3492_, lean_object* v_x_3493_, lean_object* v___y_3494_){
_start:
{
uint8_t v_closeAfterProducer_boxed_3495_; lean_object* v_res_3496_; 
v_closeAfterProducer_boxed_3495_ = lean_unbox(v_closeAfterProducer_3490_);
v_res_3496_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___lam__0(v_pendingProducer_3484_, v_pendingConsumer_3485_, v_closedWaiter_3486_, v_ended_3487_, v_knownSize_3488_, v_pendingIncomplete_3489_, v_closeAfterProducer_boxed_3495_, v_a_3491_, v___x_3492_, v_x_3493_);
lean_dec(v_a_3491_);
return v_res_3496_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___lam__1(lean_object* v_a_3497_, lean_object* v_x_3498_){
_start:
{
if (lean_obj_tag(v_x_3498_) == 0)
{
lean_object* v_a_3500_; lean_object* v___x_3502_; uint8_t v_isShared_3503_; uint8_t v_isSharedCheck_3508_; 
v_a_3500_ = lean_ctor_get(v_x_3498_, 0);
v_isSharedCheck_3508_ = !lean_is_exclusive(v_x_3498_);
if (v_isSharedCheck_3508_ == 0)
{
v___x_3502_ = v_x_3498_;
v_isShared_3503_ = v_isSharedCheck_3508_;
goto v_resetjp_3501_;
}
else
{
lean_inc(v_a_3500_);
lean_dec(v_x_3498_);
v___x_3502_ = lean_box(0);
v_isShared_3503_ = v_isSharedCheck_3508_;
goto v_resetjp_3501_;
}
v_resetjp_3501_:
{
lean_object* v___x_3505_; 
if (v_isShared_3503_ == 0)
{
v___x_3505_ = v___x_3502_;
goto v_reusejp_3504_;
}
else
{
lean_object* v_reuseFailAlloc_3507_; 
v_reuseFailAlloc_3507_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3507_, 0, v_a_3500_);
v___x_3505_ = v_reuseFailAlloc_3507_;
goto v_reusejp_3504_;
}
v_reusejp_3504_:
{
lean_object* v___x_3506_; 
v___x_3506_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3506_, 0, v___x_3505_);
return v___x_3506_;
}
}
}
else
{
lean_object* v_a_3509_; lean_object* v_interestWaiter_3510_; 
v_a_3509_ = lean_ctor_get(v_x_3498_, 0);
lean_inc(v_a_3509_);
lean_dec_ref_known(v_x_3498_, 1);
v_interestWaiter_3510_ = lean_ctor_get(v_a_3509_, 2);
lean_inc(v_interestWaiter_3510_);
if (lean_obj_tag(v_interestWaiter_3510_) == 1)
{
lean_object* v_pendingProducer_3511_; lean_object* v_pendingConsumer_3512_; lean_object* v_closedWaiter_3513_; lean_object* v_ended_3514_; lean_object* v_knownSize_3515_; lean_object* v_pendingIncomplete_3516_; uint8_t v_closeAfterProducer_3517_; lean_object* v_val_3518_; uint8_t v___x_3519_; lean_object* v___x_3520_; lean_object* v___x_3521_; lean_object* v___f_3522_; lean_object* v___x_3523_; uint8_t v___x_3524_; uint8_t v___x_3525_; lean_object* v___x_3526_; lean_object* v___x_3527_; 
v_pendingProducer_3511_ = lean_ctor_get(v_a_3509_, 0);
lean_inc(v_pendingProducer_3511_);
v_pendingConsumer_3512_ = lean_ctor_get(v_a_3509_, 1);
lean_inc(v_pendingConsumer_3512_);
v_closedWaiter_3513_ = lean_ctor_get(v_a_3509_, 3);
lean_inc(v_closedWaiter_3513_);
v_ended_3514_ = lean_ctor_get(v_a_3509_, 4);
lean_inc(v_ended_3514_);
v_knownSize_3515_ = lean_ctor_get(v_a_3509_, 5);
lean_inc(v_knownSize_3515_);
v_pendingIncomplete_3516_ = lean_ctor_get(v_a_3509_, 6);
lean_inc(v_pendingIncomplete_3516_);
v_closeAfterProducer_3517_ = lean_ctor_get_uint8(v_a_3509_, sizeof(void*)*7);
lean_dec(v_a_3509_);
v_val_3518_ = lean_ctor_get(v_interestWaiter_3510_, 0);
lean_inc(v_val_3518_);
lean_dec_ref_known(v_interestWaiter_3510_, 1);
v___x_3519_ = 1;
v___x_3520_ = lean_box(0);
v___x_3521_ = lean_box(v_closeAfterProducer_3517_);
lean_inc(v_a_3497_);
v___f_3522_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___lam__0___boxed), 11, 9);
lean_closure_set(v___f_3522_, 0, v_pendingProducer_3511_);
lean_closure_set(v___f_3522_, 1, v_pendingConsumer_3512_);
lean_closure_set(v___f_3522_, 2, v_closedWaiter_3513_);
lean_closure_set(v___f_3522_, 3, v_ended_3514_);
lean_closure_set(v___f_3522_, 4, v_knownSize_3515_);
lean_closure_set(v___f_3522_, 5, v_pendingIncomplete_3516_);
lean_closure_set(v___f_3522_, 6, v___x_3521_);
lean_closure_set(v___f_3522_, 7, v_a_3497_);
lean_closure_set(v___f_3522_, 8, v___x_3520_);
v___x_3523_ = lean_unsigned_to_nat(0u);
v___x_3524_ = 0;
v___x_3525_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_resolveInterestWaiter(v_val_3518_, v___x_3519_);
lean_dec(v_val_3518_);
v___x_3526_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_3527_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3523_, v___x_3524_, v___x_3526_, v___f_3522_);
return v___x_3527_;
}
else
{
lean_object* v___x_3528_; 
lean_dec(v_interestWaiter_3510_);
lean_dec(v_a_3509_);
v___x_3528_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_3528_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___lam__1___boxed(lean_object* v_a_3529_, lean_object* v_x_3530_, lean_object* v___y_3531_){
_start:
{
lean_object* v_res_3532_; 
v_res_3532_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___lam__1(v_a_3529_, v_x_3530_);
lean_dec(v_a_3529_);
return v_res_3532_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0(lean_object* v_a_3533_){
_start:
{
lean_object* v___f_3535_; lean_object* v___x_3536_; uint8_t v___x_3537_; lean_object* v___x_3538_; lean_object* v___x_3539_; lean_object* v___x_3540_; lean_object* v___x_3541_; 
lean_inc(v_a_3533_);
v___f_3535_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___lam__1___boxed), 3, 1);
lean_closure_set(v___f_3535_, 0, v_a_3533_);
v___x_3536_ = lean_unsigned_to_nat(0u);
v___x_3537_ = 0;
v___x_3538_ = lean_st_ref_get(v_a_3533_);
v___x_3539_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3539_, 0, v___x_3538_);
v___x_3540_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3540_, 0, v___x_3539_);
v___x_3541_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3536_, v___x_3537_, v___x_3540_, v___f_3535_);
return v___x_3541_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0___boxed(lean_object* v_a_3542_, lean_object* v___y_3543_){
_start:
{
lean_object* v_res_3544_; 
v_res_3544_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0(v_a_3542_);
lean_dec(v_a_3542_);
return v_res_3544_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___lam__0(lean_object* v_promise_3545_, lean_object* v_x_3546_){
_start:
{
if (lean_obj_tag(v_x_3546_) == 0)
{
lean_object* v_a_3548_; lean_object* v___x_3550_; uint8_t v_isShared_3551_; uint8_t v_isSharedCheck_3556_; 
v_a_3548_ = lean_ctor_get(v_x_3546_, 0);
v_isSharedCheck_3556_ = !lean_is_exclusive(v_x_3546_);
if (v_isSharedCheck_3556_ == 0)
{
v___x_3550_ = v_x_3546_;
v_isShared_3551_ = v_isSharedCheck_3556_;
goto v_resetjp_3549_;
}
else
{
lean_inc(v_a_3548_);
lean_dec(v_x_3546_);
v___x_3550_ = lean_box(0);
v_isShared_3551_ = v_isSharedCheck_3556_;
goto v_resetjp_3549_;
}
v_resetjp_3549_:
{
lean_object* v___x_3553_; 
if (v_isShared_3551_ == 0)
{
v___x_3553_ = v___x_3550_;
goto v_reusejp_3552_;
}
else
{
lean_object* v_reuseFailAlloc_3555_; 
v_reuseFailAlloc_3555_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3555_, 0, v_a_3548_);
v___x_3553_ = v_reuseFailAlloc_3555_;
goto v_reusejp_3552_;
}
v_reusejp_3552_:
{
lean_object* v___x_3554_; 
v___x_3554_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3554_, 0, v___x_3553_);
return v___x_3554_;
}
}
}
else
{
lean_object* v_a_3557_; lean_object* v___x_3559_; uint8_t v_isShared_3560_; uint8_t v_isSharedCheck_3566_; 
v_a_3557_ = lean_ctor_get(v_x_3546_, 0);
v_isSharedCheck_3566_ = !lean_is_exclusive(v_x_3546_);
if (v_isSharedCheck_3566_ == 0)
{
v___x_3559_ = v_x_3546_;
v_isShared_3560_ = v_isSharedCheck_3566_;
goto v_resetjp_3558_;
}
else
{
lean_inc(v_a_3557_);
lean_dec(v_x_3546_);
v___x_3559_ = lean_box(0);
v_isShared_3560_ = v_isSharedCheck_3566_;
goto v_resetjp_3558_;
}
v_resetjp_3558_:
{
lean_object* v___x_3561_; lean_object* v___x_3563_; 
v___x_3561_ = lean_io_promise_resolve(v_a_3557_, v_promise_3545_);
if (v_isShared_3560_ == 0)
{
lean_ctor_set(v___x_3559_, 0, v___x_3561_);
v___x_3563_ = v___x_3559_;
goto v_reusejp_3562_;
}
else
{
lean_object* v_reuseFailAlloc_3565_; 
v_reuseFailAlloc_3565_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3565_, 0, v___x_3561_);
v___x_3563_ = v_reuseFailAlloc_3565_;
goto v_reusejp_3562_;
}
v_reusejp_3562_:
{
lean_object* v___x_3564_; 
v___x_3564_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3564_, 0, v___x_3563_);
return v___x_3564_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___lam__0___boxed(lean_object* v_promise_3567_, lean_object* v_x_3568_, lean_object* v___y_3569_){
_start:
{
lean_object* v_res_3570_; 
v_res_3570_ = l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___lam__0(v_promise_3567_, v_x_3568_);
lean_dec(v_promise_3567_);
return v_res_3570_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___lam__1(lean_object* v_lose_3571_, lean_object* v___y_3572_, lean_object* v___f_3573_, lean_object* v_x_3574_){
_start:
{
if (lean_obj_tag(v_x_3574_) == 0)
{
lean_object* v_a_3576_; lean_object* v___x_3578_; uint8_t v_isShared_3579_; uint8_t v_isSharedCheck_3584_; 
lean_dec_ref(v___f_3573_);
lean_dec_ref(v_lose_3571_);
v_a_3576_ = lean_ctor_get(v_x_3574_, 0);
v_isSharedCheck_3584_ = !lean_is_exclusive(v_x_3574_);
if (v_isSharedCheck_3584_ == 0)
{
v___x_3578_ = v_x_3574_;
v_isShared_3579_ = v_isSharedCheck_3584_;
goto v_resetjp_3577_;
}
else
{
lean_inc(v_a_3576_);
lean_dec(v_x_3574_);
v___x_3578_ = lean_box(0);
v_isShared_3579_ = v_isSharedCheck_3584_;
goto v_resetjp_3577_;
}
v_resetjp_3577_:
{
lean_object* v___x_3581_; 
if (v_isShared_3579_ == 0)
{
v___x_3581_ = v___x_3578_;
goto v_reusejp_3580_;
}
else
{
lean_object* v_reuseFailAlloc_3583_; 
v_reuseFailAlloc_3583_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3583_, 0, v_a_3576_);
v___x_3581_ = v_reuseFailAlloc_3583_;
goto v_reusejp_3580_;
}
v_reusejp_3580_:
{
lean_object* v___x_3582_; 
v___x_3582_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3582_, 0, v___x_3581_);
return v___x_3582_;
}
}
}
else
{
lean_object* v_a_3585_; uint8_t v___x_3586_; 
v_a_3585_ = lean_ctor_get(v_x_3574_, 0);
lean_inc(v_a_3585_);
lean_dec_ref_known(v_x_3574_, 1);
v___x_3586_ = lean_unbox(v_a_3585_);
lean_dec(v_a_3585_);
if (v___x_3586_ == 0)
{
lean_object* v___x_3587_; 
lean_dec_ref(v___f_3573_);
lean_inc(v___y_3572_);
v___x_3587_ = lean_apply_2(v_lose_3571_, v___y_3572_, lean_box(0));
return v___x_3587_;
}
else
{
lean_object* v___x_3588_; uint8_t v___x_3589_; lean_object* v___x_3590_; lean_object* v___x_3591_; 
lean_dec_ref(v_lose_3571_);
v___x_3588_ = lean_unsigned_to_nat(0u);
v___x_3589_ = 0;
v___x_3590_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0(v___y_3572_);
v___x_3591_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3588_, v___x_3589_, v___x_3590_, v___f_3573_);
return v___x_3591_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___lam__1___boxed(lean_object* v_lose_3592_, lean_object* v___y_3593_, lean_object* v___f_3594_, lean_object* v_x_3595_, lean_object* v___y_3596_){
_start:
{
lean_object* v_res_3597_; 
v_res_3597_ = l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___lam__1(v_lose_3592_, v___y_3593_, v___f_3594_, v_x_3595_);
lean_dec(v___y_3593_);
return v_res_3597_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1(lean_object* v_w_3598_, lean_object* v_lose_3599_, lean_object* v___y_3600_){
_start:
{
lean_object* v_finished_3602_; lean_object* v_promise_3603_; lean_object* v___f_3604_; lean_object* v___f_3605_; lean_object* v___x_3606_; uint8_t v___x_3607_; lean_object* v___x_3608_; uint8_t v___y_3610_; uint8_t v___x_3618_; 
v_finished_3602_ = lean_ctor_get(v_w_3598_, 0);
lean_inc(v_finished_3602_);
v_promise_3603_ = lean_ctor_get(v_w_3598_, 1);
lean_inc(v_promise_3603_);
lean_dec_ref(v_w_3598_);
v___f_3604_ = lean_alloc_closure((void*)(l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3604_, 0, v_promise_3603_);
lean_inc(v___y_3600_);
v___f_3605_ = lean_alloc_closure((void*)(l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___lam__1___boxed), 5, 3);
lean_closure_set(v___f_3605_, 0, v_lose_3599_);
lean_closure_set(v___f_3605_, 1, v___y_3600_);
lean_closure_set(v___f_3605_, 2, v___f_3604_);
v___x_3606_ = lean_unsigned_to_nat(0u);
v___x_3607_ = 0;
v___x_3608_ = lean_st_ref_take(v_finished_3602_);
v___x_3618_ = lean_unbox(v___x_3608_);
lean_dec(v___x_3608_);
if (v___x_3618_ == 0)
{
uint8_t v___x_3619_; 
v___x_3619_ = 1;
v___y_3610_ = v___x_3619_;
goto v___jp_3609_;
}
else
{
v___y_3610_ = v___x_3607_;
goto v___jp_3609_;
}
v___jp_3609_:
{
uint8_t v___x_3611_; lean_object* v___x_3612_; lean_object* v___x_3613_; lean_object* v___x_3614_; lean_object* v___x_3615_; lean_object* v___x_3616_; lean_object* v___x_3617_; 
v___x_3611_ = 1;
v___x_3612_ = lean_box(v___x_3611_);
v___x_3613_ = lean_st_ref_put(v_finished_3602_, v___x_3612_);
lean_dec(v_finished_3602_);
v___x_3614_ = lean_box(v___y_3610_);
v___x_3615_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3615_, 0, v___x_3614_);
v___x_3616_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3616_, 0, v___x_3615_);
v___x_3617_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3606_, v___x_3607_, v___x_3616_, v___f_3605_);
return v___x_3617_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1___boxed(lean_object* v_w_3620_, lean_object* v_lose_3621_, lean_object* v___y_3622_, lean_object* v___y_3623_){
_start:
{
lean_object* v_res_3624_; 
v_res_3624_ = l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1(v_w_3620_, v_lose_3621_, v___y_3622_);
lean_dec(v___y_3622_);
return v_res_3624_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__1(lean_object* v___y_3625_, lean_object* v_x_3626_){
_start:
{
if (lean_obj_tag(v_x_3626_) == 0)
{
lean_object* v___x_3628_; 
v___x_3628_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3628_, 0, v_x_3626_);
return v___x_3628_;
}
else
{
lean_object* v___x_3629_; 
lean_dec_ref_known(v_x_3626_, 1);
v___x_3629_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_signalInterest___at___00Std_Http_Body_Stream_recvSelector_spec__0(v___y_3625_);
return v___x_3629_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__1___boxed(lean_object* v___y_3630_, lean_object* v_x_3631_, lean_object* v___y_3632_){
_start:
{
lean_object* v_res_3633_; 
v_res_3633_ = l_Std_Http_Body_Stream_recvSelector___lam__1(v___y_3630_, v_x_3631_);
lean_dec(v___y_3630_);
return v_res_3633_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__0(lean_object* v_waiter_3634_, lean_object* v_pendingProducer_3635_, lean_object* v_interestWaiter_3636_, lean_object* v_closedWaiter_3637_, lean_object* v_ended_3638_, lean_object* v_knownSize_3639_, lean_object* v_pendingIncomplete_3640_, uint8_t v_closeAfterProducer_3641_, uint8_t v_a_3642_, lean_object* v_____r_3643_, lean_object* v___y_3644_){
_start:
{
lean_object* v___f_3646_; lean_object* v___x_3647_; lean_object* v___x_3648_; lean_object* v___x_3649_; lean_object* v___x_3650_; lean_object* v___x_3651_; lean_object* v___x_3652_; lean_object* v___x_3653_; 
lean_inc(v___y_3644_);
v___f_3646_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_recvSelector___lam__1___boxed), 3, 1);
lean_closure_set(v___f_3646_, 0, v___y_3644_);
v___x_3647_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3647_, 0, v_waiter_3634_);
v___x_3648_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3648_, 0, v___x_3647_);
v___x_3649_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_3649_, 0, v_pendingProducer_3635_);
lean_ctor_set(v___x_3649_, 1, v___x_3648_);
lean_ctor_set(v___x_3649_, 2, v_interestWaiter_3636_);
lean_ctor_set(v___x_3649_, 3, v_closedWaiter_3637_);
lean_ctor_set(v___x_3649_, 4, v_ended_3638_);
lean_ctor_set(v___x_3649_, 5, v_knownSize_3639_);
lean_ctor_set(v___x_3649_, 6, v_pendingIncomplete_3640_);
lean_ctor_set_uint8(v___x_3649_, sizeof(void*)*7, v_closeAfterProducer_3641_);
v___x_3650_ = lean_unsigned_to_nat(0u);
v___x_3651_ = lean_st_ref_swap(v___y_3644_, v___x_3649_);
lean_dec(v___x_3651_);
v___x_3652_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_3653_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3650_, v_a_3642_, v___x_3652_, v___f_3646_);
return v___x_3653_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__0___boxed(lean_object* v_waiter_3654_, lean_object* v_pendingProducer_3655_, lean_object* v_interestWaiter_3656_, lean_object* v_closedWaiter_3657_, lean_object* v_ended_3658_, lean_object* v_knownSize_3659_, lean_object* v_pendingIncomplete_3660_, lean_object* v_closeAfterProducer_3661_, lean_object* v_a_3662_, lean_object* v_____r_3663_, lean_object* v___y_3664_, lean_object* v___y_3665_){
_start:
{
uint8_t v_closeAfterProducer_boxed_3666_; uint8_t v_a_5685__boxed_3667_; lean_object* v_res_3668_; 
v_closeAfterProducer_boxed_3666_ = lean_unbox(v_closeAfterProducer_3661_);
v_a_5685__boxed_3667_ = lean_unbox(v_a_3662_);
v_res_3668_ = l_Std_Http_Body_Stream_recvSelector___lam__0(v_waiter_3654_, v_pendingProducer_3655_, v_interestWaiter_3656_, v_closedWaiter_3657_, v_ended_3658_, v_knownSize_3659_, v_pendingIncomplete_3660_, v_closeAfterProducer_boxed_3666_, v_a_5685__boxed_3667_, v_____r_3663_, v___y_3664_);
lean_dec(v___y_3664_);
return v_res_3668_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__3(lean_object* v_waiter_3673_, uint8_t v_a_3674_, lean_object* v___y_3675_, lean_object* v_x_3676_){
_start:
{
if (lean_obj_tag(v_x_3676_) == 0)
{
lean_object* v_a_3678_; lean_object* v___x_3680_; uint8_t v_isShared_3681_; uint8_t v_isSharedCheck_3686_; 
lean_dec_ref(v_waiter_3673_);
v_a_3678_ = lean_ctor_get(v_x_3676_, 0);
v_isSharedCheck_3686_ = !lean_is_exclusive(v_x_3676_);
if (v_isSharedCheck_3686_ == 0)
{
v___x_3680_ = v_x_3676_;
v_isShared_3681_ = v_isSharedCheck_3686_;
goto v_resetjp_3679_;
}
else
{
lean_inc(v_a_3678_);
lean_dec(v_x_3676_);
v___x_3680_ = lean_box(0);
v_isShared_3681_ = v_isSharedCheck_3686_;
goto v_resetjp_3679_;
}
v_resetjp_3679_:
{
lean_object* v___x_3683_; 
if (v_isShared_3681_ == 0)
{
v___x_3683_ = v___x_3680_;
goto v_reusejp_3682_;
}
else
{
lean_object* v_reuseFailAlloc_3685_; 
v_reuseFailAlloc_3685_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3685_, 0, v_a_3678_);
v___x_3683_ = v_reuseFailAlloc_3685_;
goto v_reusejp_3682_;
}
v_reusejp_3682_:
{
lean_object* v___x_3684_; 
v___x_3684_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3684_, 0, v___x_3683_);
return v___x_3684_;
}
}
}
else
{
lean_object* v_a_3687_; lean_object* v_pendingProducer_3688_; lean_object* v_pendingConsumer_3689_; lean_object* v_interestWaiter_3690_; lean_object* v_closedWaiter_3691_; lean_object* v_ended_3692_; lean_object* v_knownSize_3693_; lean_object* v_pendingIncomplete_3694_; uint8_t v_closeAfterProducer_3695_; lean_object* v___x_3696_; lean_object* v___x_3697_; lean_object* v___f_3698_; 
v_a_3687_ = lean_ctor_get(v_x_3676_, 0);
lean_inc(v_a_3687_);
lean_dec_ref_known(v_x_3676_, 1);
v_pendingProducer_3688_ = lean_ctor_get(v_a_3687_, 0);
lean_inc_n(v_pendingProducer_3688_, 2);
v_pendingConsumer_3689_ = lean_ctor_get(v_a_3687_, 1);
lean_inc(v_pendingConsumer_3689_);
v_interestWaiter_3690_ = lean_ctor_get(v_a_3687_, 2);
lean_inc_n(v_interestWaiter_3690_, 2);
v_closedWaiter_3691_ = lean_ctor_get(v_a_3687_, 3);
lean_inc_n(v_closedWaiter_3691_, 2);
v_ended_3692_ = lean_ctor_get(v_a_3687_, 4);
lean_inc_n(v_ended_3692_, 2);
v_knownSize_3693_ = lean_ctor_get(v_a_3687_, 5);
lean_inc_n(v_knownSize_3693_, 2);
v_pendingIncomplete_3694_ = lean_ctor_get(v_a_3687_, 6);
lean_inc_n(v_pendingIncomplete_3694_, 2);
v_closeAfterProducer_3695_ = lean_ctor_get_uint8(v_a_3687_, sizeof(void*)*7);
lean_dec(v_a_3687_);
v___x_3696_ = lean_box(v_closeAfterProducer_3695_);
v___x_3697_ = lean_box(v_a_3674_);
lean_inc_ref(v_waiter_3673_);
v___f_3698_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_recvSelector___lam__0___boxed), 12, 9);
lean_closure_set(v___f_3698_, 0, v_waiter_3673_);
lean_closure_set(v___f_3698_, 1, v_pendingProducer_3688_);
lean_closure_set(v___f_3698_, 2, v_interestWaiter_3690_);
lean_closure_set(v___f_3698_, 3, v_closedWaiter_3691_);
lean_closure_set(v___f_3698_, 4, v_ended_3692_);
lean_closure_set(v___f_3698_, 5, v_knownSize_3693_);
lean_closure_set(v___f_3698_, 6, v_pendingIncomplete_3694_);
lean_closure_set(v___f_3698_, 7, v___x_3696_);
lean_closure_set(v___f_3698_, 8, v___x_3697_);
if (lean_obj_tag(v_pendingConsumer_3689_) == 0)
{
lean_object* v___x_3699_; lean_object* v___x_3700_; 
lean_dec_ref(v___f_3698_);
v___x_3699_ = lean_box(0);
v___x_3700_ = l_Std_Http_Body_Stream_recvSelector___lam__0(v_waiter_3673_, v_pendingProducer_3688_, v_interestWaiter_3690_, v_closedWaiter_3691_, v_ended_3692_, v_knownSize_3693_, v_pendingIncomplete_3694_, v_closeAfterProducer_3695_, v_a_3674_, v___x_3699_, v___y_3675_);
return v___x_3700_;
}
else
{
lean_object* v___f_3701_; lean_object* v___x_3702_; lean_object* v___x_3703_; lean_object* v___x_3704_; 
lean_dec_ref_known(v_pendingConsumer_3689_, 1);
lean_dec(v_pendingIncomplete_3694_);
lean_dec(v_knownSize_3693_);
lean_dec(v_ended_3692_);
lean_dec(v_closedWaiter_3691_);
lean_dec(v_interestWaiter_3690_);
lean_dec(v_pendingProducer_3688_);
lean_dec_ref(v_waiter_3673_);
lean_inc(v___y_3675_);
v___f_3701_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__4___boxed), 4, 2);
lean_closure_set(v___f_3701_, 0, v___f_3698_);
lean_closure_set(v___f_3701_, 1, v___y_3675_);
v___x_3702_ = lean_unsigned_to_nat(0u);
v___x_3703_ = ((lean_object*)(l_Std_Http_Body_Stream_recvSelector___lam__3___closed__1));
v___x_3704_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3702_, v_a_3674_, v___x_3703_, v___f_3701_);
return v___x_3704_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__3___boxed(lean_object* v_waiter_3705_, lean_object* v_a_3706_, lean_object* v___y_3707_, lean_object* v_x_3708_, lean_object* v___y_3709_){
_start:
{
uint8_t v_a_5726__boxed_3710_; lean_object* v_res_3711_; 
v_a_5726__boxed_3710_ = lean_unbox(v_a_3706_);
v_res_3711_ = l_Std_Http_Body_Stream_recvSelector___lam__3(v_waiter_3705_, v_a_5726__boxed_3710_, v___y_3707_, v_x_3708_);
lean_dec(v___y_3707_);
return v_res_3711_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__4(lean_object* v_waiter_3712_, lean_object* v___y_3713_, lean_object* v_x_3714_){
_start:
{
if (lean_obj_tag(v_x_3714_) == 0)
{
lean_object* v_a_3716_; lean_object* v___x_3718_; uint8_t v_isShared_3719_; uint8_t v_isSharedCheck_3724_; 
lean_dec_ref(v_waiter_3712_);
v_a_3716_ = lean_ctor_get(v_x_3714_, 0);
v_isSharedCheck_3724_ = !lean_is_exclusive(v_x_3714_);
if (v_isSharedCheck_3724_ == 0)
{
v___x_3718_ = v_x_3714_;
v_isShared_3719_ = v_isSharedCheck_3724_;
goto v_resetjp_3717_;
}
else
{
lean_inc(v_a_3716_);
lean_dec(v_x_3714_);
v___x_3718_ = lean_box(0);
v_isShared_3719_ = v_isSharedCheck_3724_;
goto v_resetjp_3717_;
}
v_resetjp_3717_:
{
lean_object* v___x_3721_; 
if (v_isShared_3719_ == 0)
{
v___x_3721_ = v___x_3718_;
goto v_reusejp_3720_;
}
else
{
lean_object* v_reuseFailAlloc_3723_; 
v_reuseFailAlloc_3723_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3723_, 0, v_a_3716_);
v___x_3721_ = v_reuseFailAlloc_3723_;
goto v_reusejp_3720_;
}
v_reusejp_3720_:
{
lean_object* v___x_3722_; 
v___x_3722_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3722_, 0, v___x_3721_);
return v___x_3722_;
}
}
}
else
{
lean_object* v_a_3725_; lean_object* v___x_3727_; uint8_t v_isShared_3728_; uint8_t v_isSharedCheck_3741_; 
v_a_3725_ = lean_ctor_get(v_x_3714_, 0);
v_isSharedCheck_3741_ = !lean_is_exclusive(v_x_3714_);
if (v_isSharedCheck_3741_ == 0)
{
v___x_3727_ = v_x_3714_;
v_isShared_3728_ = v_isSharedCheck_3741_;
goto v_resetjp_3726_;
}
else
{
lean_inc(v_a_3725_);
lean_dec(v_x_3714_);
v___x_3727_ = lean_box(0);
v_isShared_3728_ = v_isSharedCheck_3741_;
goto v_resetjp_3726_;
}
v_resetjp_3726_:
{
uint8_t v___x_3729_; 
v___x_3729_ = lean_unbox(v_a_3725_);
if (v___x_3729_ == 0)
{
lean_object* v___f_3730_; lean_object* v___x_3731_; lean_object* v___x_3732_; lean_object* v___x_3734_; 
lean_inc(v___y_3713_);
lean_inc(v_a_3725_);
v___f_3730_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_recvSelector___lam__3___boxed), 5, 3);
lean_closure_set(v___f_3730_, 0, v_waiter_3712_);
lean_closure_set(v___f_3730_, 1, v_a_3725_);
lean_closure_set(v___f_3730_, 2, v___y_3713_);
v___x_3731_ = lean_unsigned_to_nat(0u);
v___x_3732_ = lean_st_ref_get(v___y_3713_);
if (v_isShared_3728_ == 0)
{
lean_ctor_set(v___x_3727_, 0, v___x_3732_);
v___x_3734_ = v___x_3727_;
goto v_reusejp_3733_;
}
else
{
lean_object* v_reuseFailAlloc_3738_; 
v_reuseFailAlloc_3738_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3738_, 0, v___x_3732_);
v___x_3734_ = v_reuseFailAlloc_3738_;
goto v_reusejp_3733_;
}
v_reusejp_3733_:
{
lean_object* v___x_3735_; uint8_t v___x_3736_; lean_object* v___x_3737_; 
v___x_3735_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3735_, 0, v___x_3734_);
v___x_3736_ = lean_unbox(v_a_3725_);
lean_dec(v_a_3725_);
v___x_3737_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3731_, v___x_3736_, v___x_3735_, v___f_3730_);
return v___x_3737_;
}
}
else
{
lean_object* v___f_3739_; lean_object* v___x_3740_; 
lean_del_object(v___x_3727_);
lean_dec(v_a_3725_);
v___f_3739_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6___closed__0));
v___x_3740_ = l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_recvSelector_spec__1(v_waiter_3712_, v___f_3739_, v___y_3713_);
return v___x_3740_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__4___boxed(lean_object* v_waiter_3742_, lean_object* v___y_3743_, lean_object* v_x_3744_, lean_object* v___y_3745_){
_start:
{
lean_object* v_res_3746_; 
v_res_3746_ = l_Std_Http_Body_Stream_recvSelector___lam__4(v_waiter_3742_, v___y_3743_, v_x_3744_);
lean_dec(v___y_3743_);
return v_res_3746_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__2(lean_object* v___y_3747_, lean_object* v___f_3748_, lean_object* v_x_3749_){
_start:
{
if (lean_obj_tag(v_x_3749_) == 0)
{
lean_object* v___x_3751_; 
lean_dec_ref(v___f_3748_);
v___x_3751_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3751_, 0, v_x_3749_);
return v___x_3751_;
}
else
{
lean_object* v___x_3752_; uint8_t v___x_3753_; lean_object* v___x_3754_; lean_object* v___x_3755_; 
lean_dec_ref_known(v_x_3749_, 1);
v___x_3752_ = lean_unsigned_to_nat(0u);
v___x_3753_ = 0;
v___x_3754_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReady_x27___at___00Std_Http_Body_Stream_tryRecvBody_spec__0(v___y_3747_);
v___x_3755_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3752_, v___x_3753_, v___x_3754_, v___f_3748_);
return v___x_3755_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__2___boxed(lean_object* v___y_3756_, lean_object* v___f_3757_, lean_object* v_x_3758_, lean_object* v___y_3759_){
_start:
{
lean_object* v_res_3760_; 
v_res_3760_ = l_Std_Http_Body_Stream_recvSelector___lam__2(v___y_3756_, v___f_3757_, v_x_3758_);
lean_dec(v___y_3756_);
return v_res_3760_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__5(lean_object* v_waiter_3761_, lean_object* v___y_3762_){
_start:
{
lean_object* v___f_3764_; lean_object* v___f_3765_; lean_object* v___x_3766_; uint8_t v___x_3767_; lean_object* v___x_3768_; lean_object* v___x_3769_; 
lean_inc_n(v___y_3762_, 2);
v___f_3764_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_recvSelector___lam__4___boxed), 4, 2);
lean_closure_set(v___f_3764_, 0, v_waiter_3761_);
lean_closure_set(v___f_3764_, 1, v___y_3762_);
v___f_3765_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_recvSelector___lam__2___boxed), 4, 2);
lean_closure_set(v___f_3765_, 0, v___y_3762_);
lean_closure_set(v___f_3765_, 1, v___f_3764_);
v___x_3766_ = lean_unsigned_to_nat(0u);
v___x_3767_ = 0;
v___x_3768_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_3762_);
v___x_3769_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3766_, v___x_3767_, v___x_3768_, v___f_3765_);
return v___x_3769_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__5___boxed(lean_object* v_waiter_3770_, lean_object* v___y_3771_, lean_object* v___y_3772_){
_start:
{
lean_object* v_res_3773_; 
v_res_3773_ = l_Std_Http_Body_Stream_recvSelector___lam__5(v_waiter_3770_, v___y_3771_);
lean_dec(v___y_3771_);
return v_res_3773_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__6(lean_object* v_stream_3774_, lean_object* v_waiter_3775_){
_start:
{
lean_object* v___f_3777_; lean_object* v___x_3778_; 
v___f_3777_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_recvSelector___lam__5___boxed), 3, 1);
lean_closure_set(v___f_3777_, 0, v_waiter_3775_);
v___x_3778_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_3774_, v___f_3777_);
return v___x_3778_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector___lam__6___boxed(lean_object* v_stream_3779_, lean_object* v_waiter_3780_, lean_object* v___y_3781_){
_start:
{
lean_object* v_res_3782_; 
v_res_3782_ = l_Std_Http_Body_Stream_recvSelector___lam__6(v_stream_3779_, v_waiter_3780_);
return v_res_3782_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_recvSelector(lean_object* v_stream_3784_){
_start:
{
lean_object* v___f_3785_; lean_object* v___f_3786_; lean_object* v___f_3787_; lean_object* v___x_3788_; lean_object* v___x_3789_; lean_object* v___x_3790_; 
v___f_3785_ = ((lean_object*)(l_Std_Http_Body_Stream_recvSelector___closed__0));
lean_inc_ref_n(v_stream_3784_, 2);
v___f_3786_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_recvSelector___lam__6___boxed), 3, 1);
lean_closure_set(v___f_3786_, 0, v_stream_3784_);
v___f_3787_ = ((lean_object*)(l_Std_Http_Body_Stream_tryRecvBody___closed__1));
v___x_3788_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___boxed), 5, 4);
lean_closure_set(v___x_3788_, 0, lean_box(0));
lean_closure_set(v___x_3788_, 1, lean_box(0));
lean_closure_set(v___x_3788_, 2, v_stream_3784_);
lean_closure_set(v___x_3788_, 3, v___f_3787_);
v___x_3789_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___boxed), 5, 4);
lean_closure_set(v___x_3789_, 0, lean_box(0));
lean_closure_set(v___x_3789_, 1, lean_box(0));
lean_closure_set(v___x_3789_, 2, v_stream_3784_);
lean_closure_set(v___x_3789_, 3, v___f_3785_);
v___x_3790_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3790_, 0, v___x_3788_);
lean_ctor_set(v___x_3790_, 1, v___f_3786_);
lean_ctor_set(v___x_3790_, 2, v___x_3789_);
return v___x_3790_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___redArg___lam__0(lean_object* v_step_3791_, lean_object* v_acc_3792_, lean_object* v_x_3793_){
_start:
{
if (lean_obj_tag(v_x_3793_) == 0)
{
lean_object* v_a_3795_; lean_object* v___x_3797_; uint8_t v_isShared_3798_; uint8_t v_isSharedCheck_3803_; 
lean_dec(v_acc_3792_);
lean_dec_ref(v_step_3791_);
v_a_3795_ = lean_ctor_get(v_x_3793_, 0);
v_isSharedCheck_3803_ = !lean_is_exclusive(v_x_3793_);
if (v_isSharedCheck_3803_ == 0)
{
v___x_3797_ = v_x_3793_;
v_isShared_3798_ = v_isSharedCheck_3803_;
goto v_resetjp_3796_;
}
else
{
lean_inc(v_a_3795_);
lean_dec(v_x_3793_);
v___x_3797_ = lean_box(0);
v_isShared_3798_ = v_isSharedCheck_3803_;
goto v_resetjp_3796_;
}
v_resetjp_3796_:
{
lean_object* v___x_3800_; 
if (v_isShared_3798_ == 0)
{
v___x_3800_ = v___x_3797_;
goto v_reusejp_3799_;
}
else
{
lean_object* v_reuseFailAlloc_3802_; 
v_reuseFailAlloc_3802_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3802_, 0, v_a_3795_);
v___x_3800_ = v_reuseFailAlloc_3802_;
goto v_reusejp_3799_;
}
v_reusejp_3799_:
{
lean_object* v___x_3801_; 
v___x_3801_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3801_, 0, v___x_3800_);
return v___x_3801_;
}
}
}
else
{
lean_object* v_a_3804_; lean_object* v___x_3806_; uint8_t v_isShared_3807_; uint8_t v_isSharedCheck_3815_; 
v_a_3804_ = lean_ctor_get(v_x_3793_, 0);
v_isSharedCheck_3815_ = !lean_is_exclusive(v_x_3793_);
if (v_isSharedCheck_3815_ == 0)
{
v___x_3806_ = v_x_3793_;
v_isShared_3807_ = v_isSharedCheck_3815_;
goto v_resetjp_3805_;
}
else
{
lean_inc(v_a_3804_);
lean_dec(v_x_3793_);
v___x_3806_ = lean_box(0);
v_isShared_3807_ = v_isSharedCheck_3815_;
goto v_resetjp_3805_;
}
v_resetjp_3805_:
{
if (lean_obj_tag(v_a_3804_) == 1)
{
lean_object* v_val_3808_; lean_object* v___x_3809_; 
lean_del_object(v___x_3806_);
v_val_3808_ = lean_ctor_get(v_a_3804_, 0);
lean_inc(v_val_3808_);
lean_dec_ref_known(v_a_3804_, 1);
v___x_3809_ = lean_apply_3(v_step_3791_, v_val_3808_, v_acc_3792_, lean_box(0));
return v___x_3809_;
}
else
{
lean_object* v___x_3810_; lean_object* v___x_3812_; 
lean_dec(v_a_3804_);
lean_dec_ref(v_step_3791_);
v___x_3810_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3810_, 0, v_acc_3792_);
if (v_isShared_3807_ == 0)
{
lean_ctor_set(v___x_3806_, 0, v___x_3810_);
v___x_3812_ = v___x_3806_;
goto v_reusejp_3811_;
}
else
{
lean_object* v_reuseFailAlloc_3814_; 
v_reuseFailAlloc_3814_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3814_, 0, v___x_3810_);
v___x_3812_ = v_reuseFailAlloc_3814_;
goto v_reusejp_3811_;
}
v_reusejp_3811_:
{
lean_object* v___x_3813_; 
v___x_3813_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3813_, 0, v___x_3812_);
return v___x_3813_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___redArg___lam__0___boxed(lean_object* v_step_3816_, lean_object* v_acc_3817_, lean_object* v_x_3818_, lean_object* v___y_3819_){
_start:
{
lean_object* v_res_3820_; 
v_res_3820_ = l_Std_Http_Body_Stream_forIn___redArg___lam__0(v_step_3816_, v_acc_3817_, v_x_3818_);
return v_res_3820_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___redArg___lam__1(lean_object* v_step_3821_, lean_object* v_stream_3822_, lean_object* v_x_3823_, lean_object* v_acc_3824_){
_start:
{
lean_object* v___f_3826_; lean_object* v___x_3827_; uint8_t v___x_3828_; lean_object* v___x_3829_; lean_object* v___x_3830_; 
v___f_3826_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_forIn___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_3826_, 0, v_step_3821_);
lean_closure_set(v___f_3826_, 1, v_acc_3824_);
v___x_3827_ = lean_unsigned_to_nat(0u);
v___x_3828_ = 0;
v___x_3829_ = l_Std_Http_Body_Stream_recv(v_stream_3822_);
v___x_3830_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3827_, v___x_3828_, v___x_3829_, v___f_3826_);
return v___x_3830_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___redArg___lam__1___boxed(lean_object* v_step_3831_, lean_object* v_stream_3832_, lean_object* v_x_3833_, lean_object* v_acc_3834_, lean_object* v___y_3835_){
_start:
{
lean_object* v_res_3836_; 
v_res_3836_ = l_Std_Http_Body_Stream_forIn___redArg___lam__1(v_step_3831_, v_stream_3832_, v_x_3833_, v_acc_3834_);
return v_res_3836_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___redArg___lam__2(lean_object* v___x_3837_, lean_object* v_x_3838_){
_start:
{
lean_object* v___x_3839_; lean_object* v___x_3840_; 
v___x_3839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3839_, 0, v___x_3837_);
lean_ctor_set(v___x_3839_, 1, v___x_3837_);
v___x_3840_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3840_, 0, v___x_3839_);
return v___x_3840_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___redArg(lean_object* v_stream_3843_, lean_object* v_acc_3844_, lean_object* v_step_3845_){
_start:
{
lean_object* v___f_3847_; lean_object* v___x_3848_; lean_object* v___x_3849_; lean_object* v___f_3850_; lean_object* v___x_3851_; 
v___f_3847_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_forIn___redArg___lam__1___boxed), 5, 2);
lean_closure_set(v___f_3847_, 0, v_step_3845_);
lean_closure_set(v___f_3847_, 1, v_stream_3843_);
v___x_3848_ = lean_unsigned_to_nat(0u);
v___x_3849_ = lean_box(0);
v___f_3850_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn___redArg___closed__0));
v___x_3851_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_3850_, v___f_3847_, v___x_3848_, v___x_3849_, v_acc_3844_);
return v___x_3851_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___redArg___boxed(lean_object* v_stream_3852_, lean_object* v_acc_3853_, lean_object* v_step_3854_, lean_object* v_a_3855_){
_start:
{
lean_object* v_res_3856_; 
v_res_3856_ = l_Std_Http_Body_Stream_forIn___redArg(v_stream_3852_, v_acc_3853_, v_step_3854_);
return v_res_3856_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn(lean_object* v_00_u03b2_3857_, lean_object* v_stream_3858_, lean_object* v_acc_3859_, lean_object* v_step_3860_){
_start:
{
lean_object* v___f_3862_; lean_object* v___x_3863_; lean_object* v___x_3864_; lean_object* v___f_3865_; lean_object* v___x_3866_; 
v___f_3862_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_forIn___redArg___lam__1___boxed), 5, 2);
lean_closure_set(v___f_3862_, 0, v_step_3860_);
lean_closure_set(v___f_3862_, 1, v_stream_3858_);
v___x_3863_ = lean_unsigned_to_nat(0u);
v___x_3864_ = lean_box(0);
v___f_3865_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn___redArg___closed__0));
v___x_3866_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_3865_, v___f_3862_, v___x_3863_, v___x_3864_, v_acc_3859_);
return v___x_3866_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn___boxed(lean_object* v_00_u03b2_3867_, lean_object* v_stream_3868_, lean_object* v_acc_3869_, lean_object* v_step_3870_, lean_object* v_a_3871_){
_start:
{
lean_object* v_res_3872_; 
v_res_3872_ = l_Std_Http_Body_Stream_forIn(v_00_u03b2_3867_, v_stream_3868_, v_acc_3869_, v_step_3870_);
return v_res_3872_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__0(lean_object* v___y_3873_){
_start:
{
lean_object* v___x_3875_; lean_object* v___x_3876_; 
v___x_3875_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3875_, 0, v___y_3873_);
v___x_3876_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3876_, 0, v___x_3875_);
return v___x_3876_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__0___boxed(lean_object* v___y_3877_, lean_object* v___y_3878_){
_start:
{
lean_object* v_res_3879_; 
v_res_3879_ = l_Std_Http_Body_Stream_forIn_x27___redArg___lam__0(v___y_3877_);
return v_res_3879_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__1(lean_object* v_x_3880_){
_start:
{
lean_object* v___x_3882_; 
v___x_3882_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0___lam__4___closed__0));
return v___x_3882_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__1___boxed(lean_object* v_x_3883_, lean_object* v___y_3884_){
_start:
{
lean_object* v_res_3885_; 
v_res_3885_ = l_Std_Http_Body_Stream_forIn_x27___redArg___lam__1(v_x_3883_);
return v_res_3885_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__2(lean_object* v_x_3886_){
_start:
{
if (lean_obj_tag(v_x_3886_) == 0)
{
lean_object* v_a_3888_; lean_object* v___x_3890_; uint8_t v_isShared_3891_; uint8_t v_isSharedCheck_3896_; 
v_a_3888_ = lean_ctor_get(v_x_3886_, 0);
v_isSharedCheck_3896_ = !lean_is_exclusive(v_x_3886_);
if (v_isSharedCheck_3896_ == 0)
{
v___x_3890_ = v_x_3886_;
v_isShared_3891_ = v_isSharedCheck_3896_;
goto v_resetjp_3889_;
}
else
{
lean_inc(v_a_3888_);
lean_dec(v_x_3886_);
v___x_3890_ = lean_box(0);
v_isShared_3891_ = v_isSharedCheck_3896_;
goto v_resetjp_3889_;
}
v_resetjp_3889_:
{
lean_object* v___x_3893_; 
if (v_isShared_3891_ == 0)
{
v___x_3893_ = v___x_3890_;
goto v_reusejp_3892_;
}
else
{
lean_object* v_reuseFailAlloc_3895_; 
v_reuseFailAlloc_3895_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3895_, 0, v_a_3888_);
v___x_3893_ = v_reuseFailAlloc_3895_;
goto v_reusejp_3892_;
}
v_reusejp_3892_:
{
lean_object* v___x_3894_; 
v___x_3894_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3894_, 0, v___x_3893_);
return v___x_3894_;
}
}
}
else
{
lean_object* v_a_3897_; lean_object* v___x_3899_; uint8_t v_isShared_3900_; uint8_t v_isSharedCheck_3907_; 
v_a_3897_ = lean_ctor_get(v_x_3886_, 0);
v_isSharedCheck_3907_ = !lean_is_exclusive(v_x_3886_);
if (v_isSharedCheck_3907_ == 0)
{
v___x_3899_ = v_x_3886_;
v_isShared_3900_ = v_isSharedCheck_3907_;
goto v_resetjp_3898_;
}
else
{
lean_inc(v_a_3897_);
lean_dec(v_x_3886_);
v___x_3899_ = lean_box(0);
v_isShared_3900_ = v_isSharedCheck_3907_;
goto v_resetjp_3898_;
}
v_resetjp_3898_:
{
lean_object* v_token_3901_; lean_object* v___x_3902_; lean_object* v___x_3904_; 
v_token_3901_ = lean_ctor_get(v_a_3897_, 1);
lean_inc_ref(v_token_3901_);
lean_dec(v_a_3897_);
v___x_3902_ = l_Std_CancellationToken_selector(v_token_3901_);
if (v_isShared_3900_ == 0)
{
lean_ctor_set(v___x_3899_, 0, v___x_3902_);
v___x_3904_ = v___x_3899_;
goto v_reusejp_3903_;
}
else
{
lean_object* v_reuseFailAlloc_3906_; 
v_reuseFailAlloc_3906_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3906_, 0, v___x_3902_);
v___x_3904_ = v_reuseFailAlloc_3906_;
goto v_reusejp_3903_;
}
v_reusejp_3903_:
{
lean_object* v___x_3905_; 
v___x_3905_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3905_, 0, v___x_3904_);
return v___x_3905_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__2___boxed(lean_object* v_x_3908_, lean_object* v___y_3909_){
_start:
{
lean_object* v_res_3910_; 
v_res_3910_ = l_Std_Http_Body_Stream_forIn_x27___redArg___lam__2(v_x_3908_);
return v_res_3910_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__3(lean_object* v_step_3911_, lean_object* v_b_3912_, lean_object* v_a_3913_, lean_object* v_x_3914_){
_start:
{
if (lean_obj_tag(v_x_3914_) == 0)
{
lean_object* v_a_3916_; lean_object* v___x_3918_; uint8_t v_isShared_3919_; uint8_t v_isSharedCheck_3924_; 
lean_dec(v_b_3912_);
lean_dec_ref(v_step_3911_);
v_a_3916_ = lean_ctor_get(v_x_3914_, 0);
v_isSharedCheck_3924_ = !lean_is_exclusive(v_x_3914_);
if (v_isSharedCheck_3924_ == 0)
{
v___x_3918_ = v_x_3914_;
v_isShared_3919_ = v_isSharedCheck_3924_;
goto v_resetjp_3917_;
}
else
{
lean_inc(v_a_3916_);
lean_dec(v_x_3914_);
v___x_3918_ = lean_box(0);
v_isShared_3919_ = v_isSharedCheck_3924_;
goto v_resetjp_3917_;
}
v_resetjp_3917_:
{
lean_object* v___x_3921_; 
if (v_isShared_3919_ == 0)
{
v___x_3921_ = v___x_3918_;
goto v_reusejp_3920_;
}
else
{
lean_object* v_reuseFailAlloc_3923_; 
v_reuseFailAlloc_3923_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3923_, 0, v_a_3916_);
v___x_3921_ = v_reuseFailAlloc_3923_;
goto v_reusejp_3920_;
}
v_reusejp_3920_:
{
lean_object* v___x_3922_; 
v___x_3922_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3922_, 0, v___x_3921_);
return v___x_3922_;
}
}
}
else
{
lean_object* v_a_3925_; lean_object* v___x_3927_; uint8_t v_isShared_3928_; uint8_t v_isSharedCheck_3936_; 
v_a_3925_ = lean_ctor_get(v_x_3914_, 0);
v_isSharedCheck_3936_ = !lean_is_exclusive(v_x_3914_);
if (v_isSharedCheck_3936_ == 0)
{
v___x_3927_ = v_x_3914_;
v_isShared_3928_ = v_isSharedCheck_3936_;
goto v_resetjp_3926_;
}
else
{
lean_inc(v_a_3925_);
lean_dec(v_x_3914_);
v___x_3927_ = lean_box(0);
v_isShared_3928_ = v_isSharedCheck_3936_;
goto v_resetjp_3926_;
}
v_resetjp_3926_:
{
if (lean_obj_tag(v_a_3925_) == 1)
{
lean_object* v_val_3929_; lean_object* v___x_3930_; 
lean_del_object(v___x_3927_);
v_val_3929_ = lean_ctor_get(v_a_3925_, 0);
lean_inc(v_val_3929_);
lean_dec_ref_known(v_a_3925_, 1);
lean_inc_ref(v_a_3913_);
v___x_3930_ = lean_apply_4(v_step_3911_, v_val_3929_, v_b_3912_, v_a_3913_, lean_box(0));
return v___x_3930_;
}
else
{
lean_object* v___x_3931_; lean_object* v___x_3933_; 
lean_dec(v_a_3925_);
lean_dec_ref(v_step_3911_);
v___x_3931_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3931_, 0, v_b_3912_);
if (v_isShared_3928_ == 0)
{
lean_ctor_set(v___x_3927_, 0, v___x_3931_);
v___x_3933_ = v___x_3927_;
goto v_reusejp_3932_;
}
else
{
lean_object* v_reuseFailAlloc_3935_; 
v_reuseFailAlloc_3935_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3935_, 0, v___x_3931_);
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
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__3___boxed(lean_object* v_step_3937_, lean_object* v_b_3938_, lean_object* v_a_3939_, lean_object* v_x_3940_, lean_object* v___y_3941_){
_start:
{
lean_object* v_res_3942_; 
v_res_3942_ = l_Std_Http_Body_Stream_forIn_x27___redArg___lam__3(v_step_3937_, v_b_3938_, v_a_3939_, v_x_3940_);
lean_dec_ref(v_a_3939_);
return v_res_3942_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__4(lean_object* v_stream_3943_, lean_object* v___f_3944_, lean_object* v___f_3945_, lean_object* v___f_3946_, lean_object* v_x_3947_){
_start:
{
if (lean_obj_tag(v_x_3947_) == 0)
{
lean_object* v_a_3949_; lean_object* v___x_3951_; uint8_t v_isShared_3952_; uint8_t v_isSharedCheck_3957_; 
lean_dec_ref(v___f_3946_);
lean_dec_ref(v___f_3945_);
lean_dec_ref(v___f_3944_);
lean_dec_ref(v_stream_3943_);
v_a_3949_ = lean_ctor_get(v_x_3947_, 0);
v_isSharedCheck_3957_ = !lean_is_exclusive(v_x_3947_);
if (v_isSharedCheck_3957_ == 0)
{
v___x_3951_ = v_x_3947_;
v_isShared_3952_ = v_isSharedCheck_3957_;
goto v_resetjp_3950_;
}
else
{
lean_inc(v_a_3949_);
lean_dec(v_x_3947_);
v___x_3951_ = lean_box(0);
v_isShared_3952_ = v_isSharedCheck_3957_;
goto v_resetjp_3950_;
}
v_resetjp_3950_:
{
lean_object* v___x_3954_; 
if (v_isShared_3952_ == 0)
{
v___x_3954_ = v___x_3951_;
goto v_reusejp_3953_;
}
else
{
lean_object* v_reuseFailAlloc_3956_; 
v_reuseFailAlloc_3956_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3956_, 0, v_a_3949_);
v___x_3954_ = v_reuseFailAlloc_3956_;
goto v_reusejp_3953_;
}
v_reusejp_3953_:
{
lean_object* v___x_3955_; 
v___x_3955_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3955_, 0, v___x_3954_);
return v___x_3955_;
}
}
}
else
{
lean_object* v_a_3958_; lean_object* v___x_3959_; lean_object* v___x_3960_; lean_object* v___x_3961_; lean_object* v___x_3962_; lean_object* v___x_3963_; lean_object* v___x_3964_; lean_object* v___x_3965_; lean_object* v___x_3966_; uint8_t v___x_3967_; lean_object* v___x_3968_; lean_object* v___x_3969_; 
v_a_3958_ = lean_ctor_get(v_x_3947_, 0);
lean_inc(v_a_3958_);
lean_dec_ref_known(v_x_3947_, 1);
v___x_3959_ = l_Std_Http_Body_Stream_recvSelector(v_stream_3943_);
v___x_3960_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3960_, 0, v___x_3959_);
lean_ctor_set(v___x_3960_, 1, v___f_3944_);
v___x_3961_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3961_, 0, v_a_3958_);
lean_ctor_set(v___x_3961_, 1, v___f_3945_);
v___x_3962_ = lean_unsigned_to_nat(2u);
v___x_3963_ = lean_mk_empty_array_with_capacity(v___x_3962_);
v___x_3964_ = lean_array_push(v___x_3963_, v___x_3960_);
v___x_3965_ = lean_array_push(v___x_3964_, v___x_3961_);
v___x_3966_ = lean_unsigned_to_nat(0u);
v___x_3967_ = 0;
v___x_3968_ = l_Std_Async_Selectable_one___redArg(v___x_3965_);
v___x_3969_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3966_, v___x_3967_, v___x_3968_, v___f_3946_);
return v___x_3969_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__4___boxed(lean_object* v_stream_3970_, lean_object* v___f_3971_, lean_object* v___f_3972_, lean_object* v___f_3973_, lean_object* v_x_3974_, lean_object* v___y_3975_){
_start:
{
lean_object* v_res_3976_; 
v_res_3976_ = l_Std_Http_Body_Stream_forIn_x27___redArg___lam__4(v_stream_3970_, v___f_3971_, v___f_3972_, v___f_3973_, v_x_3974_);
return v_res_3976_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__5(lean_object* v_step_3977_, lean_object* v_a_3978_, lean_object* v_stream_3979_, lean_object* v___f_3980_, lean_object* v___f_3981_, lean_object* v___f_3982_, lean_object* v_u_3983_, lean_object* v_b_3984_){
_start:
{
lean_object* v___f_3986_; lean_object* v___f_3987_; lean_object* v___x_3988_; uint8_t v___x_3989_; lean_object* v___x_3990_; lean_object* v___x_3991_; lean_object* v___x_3992_; lean_object* v___x_3993_; 
lean_inc_ref_n(v_a_3978_, 2);
v___f_3986_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_forIn_x27___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_3986_, 0, v_step_3977_);
lean_closure_set(v___f_3986_, 1, v_b_3984_);
lean_closure_set(v___f_3986_, 2, v_a_3978_);
v___f_3987_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_forIn_x27___redArg___lam__4___boxed), 6, 4);
lean_closure_set(v___f_3987_, 0, v_stream_3979_);
lean_closure_set(v___f_3987_, 1, v___f_3980_);
lean_closure_set(v___f_3987_, 2, v___f_3981_);
lean_closure_set(v___f_3987_, 3, v___f_3986_);
v___x_3988_ = lean_unsigned_to_nat(0u);
v___x_3989_ = 0;
v___x_3990_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3990_, 0, v_a_3978_);
v___x_3991_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3991_, 0, v___x_3990_);
v___x_3992_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3988_, v___x_3989_, v___x_3991_, v___f_3982_);
v___x_3993_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3988_, v___x_3989_, v___x_3992_, v___f_3987_);
return v___x_3993_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___lam__5___boxed(lean_object* v_step_3994_, lean_object* v_a_3995_, lean_object* v_stream_3996_, lean_object* v___f_3997_, lean_object* v___f_3998_, lean_object* v___f_3999_, lean_object* v_u_4000_, lean_object* v_b_4001_, lean_object* v___y_4002_){
_start:
{
lean_object* v_res_4003_; 
v_res_4003_ = l_Std_Http_Body_Stream_forIn_x27___redArg___lam__5(v_step_3994_, v_a_3995_, v_stream_3996_, v___f_3997_, v___f_3998_, v___f_3999_, v_u_4000_, v_b_4001_);
lean_dec_ref(v_a_3995_);
return v_res_4003_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg(lean_object* v_stream_4007_, lean_object* v_acc_4008_, lean_object* v_step_4009_, lean_object* v_a_4010_){
_start:
{
lean_object* v___f_4012_; lean_object* v___f_4013_; lean_object* v___f_4014_; lean_object* v___f_4015_; lean_object* v___x_4016_; lean_object* v___x_4017_; lean_object* v___f_4018_; lean_object* v___x_4019_; 
v___f_4012_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn_x27___redArg___closed__0));
v___f_4013_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn_x27___redArg___closed__1));
v___f_4014_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn_x27___redArg___closed__2));
lean_inc_ref(v_a_4010_);
v___f_4015_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_forIn_x27___redArg___lam__5___boxed), 9, 6);
lean_closure_set(v___f_4015_, 0, v_step_4009_);
lean_closure_set(v___f_4015_, 1, v_a_4010_);
lean_closure_set(v___f_4015_, 2, v_stream_4007_);
lean_closure_set(v___f_4015_, 3, v___f_4012_);
lean_closure_set(v___f_4015_, 4, v___f_4013_);
lean_closure_set(v___f_4015_, 5, v___f_4014_);
v___x_4016_ = lean_unsigned_to_nat(0u);
v___x_4017_ = lean_box(0);
v___f_4018_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn___redArg___closed__0));
v___x_4019_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_4018_, v___f_4015_, v___x_4016_, v___x_4017_, v_acc_4008_);
return v___x_4019_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___redArg___boxed(lean_object* v_stream_4020_, lean_object* v_acc_4021_, lean_object* v_step_4022_, lean_object* v_a_4023_, lean_object* v_a_4024_){
_start:
{
lean_object* v_res_4025_; 
v_res_4025_ = l_Std_Http_Body_Stream_forIn_x27___redArg(v_stream_4020_, v_acc_4021_, v_step_4022_, v_a_4023_);
lean_dec_ref(v_a_4023_);
return v_res_4025_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27(lean_object* v_00_u03b2_4026_, lean_object* v_stream_4027_, lean_object* v_acc_4028_, lean_object* v_step_4029_, lean_object* v_a_4030_){
_start:
{
lean_object* v___f_4032_; lean_object* v___f_4033_; lean_object* v___f_4034_; lean_object* v___f_4035_; lean_object* v___x_4036_; lean_object* v___x_4037_; lean_object* v___f_4038_; lean_object* v___x_4039_; 
v___f_4032_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn_x27___redArg___closed__0));
v___f_4033_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn_x27___redArg___closed__1));
v___f_4034_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn_x27___redArg___closed__2));
lean_inc_ref(v_a_4030_);
v___f_4035_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_forIn_x27___redArg___lam__5___boxed), 9, 6);
lean_closure_set(v___f_4035_, 0, v_step_4029_);
lean_closure_set(v___f_4035_, 1, v_a_4030_);
lean_closure_set(v___f_4035_, 2, v_stream_4027_);
lean_closure_set(v___f_4035_, 3, v___f_4032_);
lean_closure_set(v___f_4035_, 4, v___f_4033_);
lean_closure_set(v___f_4035_, 5, v___f_4034_);
v___x_4036_ = lean_unsigned_to_nat(0u);
v___x_4037_ = lean_box(0);
v___f_4038_ = ((lean_object*)(l_Std_Http_Body_Stream_forIn___redArg___closed__0));
v___x_4039_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_4038_, v___f_4035_, v___x_4036_, v___x_4037_, v_acc_4028_);
return v___x_4039_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_forIn_x27___boxed(lean_object* v_00_u03b2_4040_, lean_object* v_stream_4041_, lean_object* v_acc_4042_, lean_object* v_step_4043_, lean_object* v_a_4044_, lean_object* v_a_4045_){
_start:
{
lean_object* v_res_4046_; 
v_res_4046_ = l_Std_Http_Body_Stream_forIn_x27(v_00_u03b2_4040_, v_stream_4041_, v_acc_4042_, v_step_4043_, v_a_4044_);
lean_dec_ref(v_a_4044_);
return v_res_4046_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1(lean_object* v_x_4056_){
_start:
{
if (lean_obj_tag(v_x_4056_) == 0)
{
lean_object* v_a_4058_; lean_object* v___x_4060_; uint8_t v_isShared_4061_; uint8_t v_isSharedCheck_4066_; 
v_a_4058_ = lean_ctor_get(v_x_4056_, 0);
v_isSharedCheck_4066_ = !lean_is_exclusive(v_x_4056_);
if (v_isSharedCheck_4066_ == 0)
{
v___x_4060_ = v_x_4056_;
v_isShared_4061_ = v_isSharedCheck_4066_;
goto v_resetjp_4059_;
}
else
{
lean_inc(v_a_4058_);
lean_dec(v_x_4056_);
v___x_4060_ = lean_box(0);
v_isShared_4061_ = v_isSharedCheck_4066_;
goto v_resetjp_4059_;
}
v_resetjp_4059_:
{
lean_object* v___x_4063_; 
if (v_isShared_4061_ == 0)
{
v___x_4063_ = v___x_4060_;
goto v_reusejp_4062_;
}
else
{
lean_object* v_reuseFailAlloc_4065_; 
v_reuseFailAlloc_4065_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4065_, 0, v_a_4058_);
v___x_4063_ = v_reuseFailAlloc_4065_;
goto v_reusejp_4062_;
}
v_reusejp_4062_:
{
lean_object* v___x_4064_; 
v___x_4064_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4064_, 0, v___x_4063_);
return v___x_4064_;
}
}
}
else
{
lean_object* v_a_4067_; lean_object* v___x_4069_; uint8_t v_isShared_4070_; uint8_t v_isSharedCheck_4083_; 
v_a_4067_ = lean_ctor_get(v_x_4056_, 0);
v_isSharedCheck_4083_ = !lean_is_exclusive(v_x_4056_);
if (v_isSharedCheck_4083_ == 0)
{
v___x_4069_ = v_x_4056_;
v_isShared_4070_ = v_isSharedCheck_4083_;
goto v_resetjp_4068_;
}
else
{
lean_inc(v_a_4067_);
lean_dec(v_x_4056_);
v___x_4069_ = lean_box(0);
v_isShared_4070_ = v_isSharedCheck_4083_;
goto v_resetjp_4068_;
}
v_resetjp_4068_:
{
if (lean_obj_tag(v_a_4067_) == 1)
{
lean_object* v_val_4071_; lean_object* v___x_4073_; uint8_t v_isShared_4074_; uint8_t v_isSharedCheck_4081_; 
v_val_4071_ = lean_ctor_get(v_a_4067_, 0);
v_isSharedCheck_4081_ = !lean_is_exclusive(v_a_4067_);
if (v_isSharedCheck_4081_ == 0)
{
v___x_4073_ = v_a_4067_;
v_isShared_4074_ = v_isSharedCheck_4081_;
goto v_resetjp_4072_;
}
else
{
lean_inc(v_val_4071_);
lean_dec(v_a_4067_);
v___x_4073_ = lean_box(0);
v_isShared_4074_ = v_isSharedCheck_4081_;
goto v_resetjp_4072_;
}
v_resetjp_4072_:
{
lean_object* v___x_4076_; 
if (v_isShared_4070_ == 0)
{
lean_ctor_set(v___x_4069_, 0, v_val_4071_);
v___x_4076_ = v___x_4069_;
goto v_reusejp_4075_;
}
else
{
lean_object* v_reuseFailAlloc_4080_; 
v_reuseFailAlloc_4080_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4080_, 0, v_val_4071_);
v___x_4076_ = v_reuseFailAlloc_4080_;
goto v_reusejp_4075_;
}
v_reusejp_4075_:
{
lean_object* v___x_4078_; 
if (v_isShared_4074_ == 0)
{
lean_ctor_set_tag(v___x_4073_, 0);
lean_ctor_set(v___x_4073_, 0, v___x_4076_);
v___x_4078_ = v___x_4073_;
goto v_reusejp_4077_;
}
else
{
lean_object* v_reuseFailAlloc_4079_; 
v_reuseFailAlloc_4079_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4079_, 0, v___x_4076_);
v___x_4078_ = v_reuseFailAlloc_4079_;
goto v_reusejp_4077_;
}
v_reusejp_4077_:
{
return v___x_4078_;
}
}
}
}
else
{
lean_object* v___x_4082_; 
lean_del_object(v___x_4069_);
lean_dec(v_a_4067_);
v___x_4082_ = ((lean_object*)(l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1___closed__3));
return v___x_4082_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1___boxed(lean_object* v_x_4084_, lean_object* v___y_4085_){
_start:
{
lean_object* v_res_4086_; 
v_res_4086_ = l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__1(v_x_4084_);
return v_res_4086_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__2(lean_object* v_stream_4087_, lean_object* v___f_4088_, lean_object* v_x_4089_){
_start:
{
lean_object* v___x_4091_; uint8_t v___x_4092_; lean_object* v___x_4093_; lean_object* v___x_4094_; 
v___x_4091_ = lean_unsigned_to_nat(0u);
v___x_4092_ = 0;
v___x_4093_ = l_Std_Http_Body_Stream_tryRecvBody(v_stream_4087_);
v___x_4094_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4091_, v___x_4092_, v___x_4093_, v___f_4088_);
return v___x_4094_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__2___boxed(lean_object* v_stream_4095_, lean_object* v___f_4096_, lean_object* v_x_4097_, lean_object* v___y_4098_){
_start:
{
lean_object* v_res_4099_; 
v_res_4099_ = l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__2(v_stream_4095_, v___f_4096_, v_x_4097_);
return v_res_4099_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__0(lean_object* v_stream_4100_, lean_object* v___f_4101_, lean_object* v___f_4102_, lean_object* v_x_4103_){
_start:
{
if (lean_obj_tag(v_x_4103_) == 0)
{
lean_object* v_a_4105_; lean_object* v___x_4107_; uint8_t v_isShared_4108_; uint8_t v_isSharedCheck_4113_; 
lean_dec_ref(v___f_4102_);
lean_dec_ref(v___f_4101_);
lean_dec_ref(v_stream_4100_);
v_a_4105_ = lean_ctor_get(v_x_4103_, 0);
v_isSharedCheck_4113_ = !lean_is_exclusive(v_x_4103_);
if (v_isSharedCheck_4113_ == 0)
{
v___x_4107_ = v_x_4103_;
v_isShared_4108_ = v_isSharedCheck_4113_;
goto v_resetjp_4106_;
}
else
{
lean_inc(v_a_4105_);
lean_dec(v_x_4103_);
v___x_4107_ = lean_box(0);
v_isShared_4108_ = v_isSharedCheck_4113_;
goto v_resetjp_4106_;
}
v_resetjp_4106_:
{
lean_object* v___x_4110_; 
if (v_isShared_4108_ == 0)
{
v___x_4110_ = v___x_4107_;
goto v_reusejp_4109_;
}
else
{
lean_object* v_reuseFailAlloc_4112_; 
v_reuseFailAlloc_4112_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4112_, 0, v_a_4105_);
v___x_4110_ = v_reuseFailAlloc_4112_;
goto v_reusejp_4109_;
}
v_reusejp_4109_:
{
lean_object* v___x_4111_; 
v___x_4111_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4111_, 0, v___x_4110_);
return v___x_4111_;
}
}
}
else
{
lean_object* v_a_4114_; lean_object* v___x_4115_; lean_object* v___x_4116_; lean_object* v___x_4117_; lean_object* v___x_4118_; lean_object* v___x_4119_; lean_object* v___x_4120_; lean_object* v___x_4121_; lean_object* v___x_4122_; 
v_a_4114_ = lean_ctor_get(v_x_4103_, 0);
lean_inc(v_a_4114_);
lean_dec_ref_known(v_x_4103_, 1);
v___x_4115_ = l_Std_Http_Body_Stream_recvSelector(v_stream_4100_);
v___x_4116_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4116_, 0, v___x_4115_);
lean_ctor_set(v___x_4116_, 1, v___f_4101_);
v___x_4117_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4117_, 0, v_a_4114_);
lean_ctor_set(v___x_4117_, 1, v___f_4102_);
v___x_4118_ = lean_unsigned_to_nat(2u);
v___x_4119_ = lean_mk_empty_array_with_capacity(v___x_4118_);
v___x_4120_ = lean_array_push(v___x_4119_, v___x_4116_);
v___x_4121_ = lean_array_push(v___x_4120_, v___x_4117_);
v___x_4122_ = l_Std_Async_Selectable_one___redArg(v___x_4121_);
return v___x_4122_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__0___boxed(lean_object* v_stream_4123_, lean_object* v___f_4124_, lean_object* v___f_4125_, lean_object* v_x_4126_, lean_object* v___y_4127_){
_start:
{
lean_object* v_res_4128_; 
v_res_4128_ = l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__0(v_stream_4123_, v___f_4124_, v___f_4125_, v_x_4126_);
return v_res_4128_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__3(lean_object* v___f_4129_, lean_object* v___f_4130_, lean_object* v___f_4131_, lean_object* v_stream_4132_, lean_object* v___y_4133_){
_start:
{
lean_object* v___f_4135_; lean_object* v___f_4136_; lean_object* v___x_4137_; uint8_t v___x_4138_; lean_object* v___x_4139_; lean_object* v___x_4140_; lean_object* v___x_4141_; lean_object* v___x_4142_; 
lean_inc_ref(v_stream_4132_);
v___f_4135_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__2___boxed), 4, 2);
lean_closure_set(v___f_4135_, 0, v_stream_4132_);
lean_closure_set(v___f_4135_, 1, v___f_4129_);
v___f_4136_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__0___boxed), 5, 3);
lean_closure_set(v___f_4136_, 0, v_stream_4132_);
lean_closure_set(v___f_4136_, 1, v___f_4130_);
lean_closure_set(v___f_4136_, 2, v___f_4135_);
v___x_4137_ = lean_unsigned_to_nat(0u);
v___x_4138_ = 0;
lean_inc_ref(v___y_4133_);
v___x_4139_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4139_, 0, v___y_4133_);
v___x_4140_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4140_, 0, v___x_4139_);
v___x_4141_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4137_, v___x_4138_, v___x_4140_, v___f_4131_);
v___x_4142_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4137_, v___x_4138_, v___x_4141_, v___f_4136_);
return v___x_4142_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__3___boxed(lean_object* v___f_4143_, lean_object* v___f_4144_, lean_object* v___f_4145_, lean_object* v_stream_4146_, lean_object* v___y_4147_, lean_object* v___y_4148_){
_start:
{
lean_object* v_res_4149_; 
v_res_4149_ = l_Std_Http_Body_Stream_instNextChunkContextAsync___lam__3(v___f_4143_, v___f_4144_, v___f_4145_, v_stream_4146_, v___y_4147_);
lean_dec_ref(v___y_4147_);
return v_res_4149_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__1(lean_object* v___f_4156_, lean_object* v_____r_4157_){
_start:
{
lean_object* v___x_4158_; 
v___x_4158_ = lean_apply_1(v___f_4156_, v_____r_4157_);
return v___x_4158_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__2(lean_object* v_inst_4161_, uint64_t v_val_4162_, lean_object* v_toBind_4163_, lean_object* v___f_4164_, lean_object* v_____r_4165_){
_start:
{
lean_object* v_throw_4166_; lean_object* v___x_4167_; lean_object* v___x_4168_; lean_object* v___x_4169_; lean_object* v___x_4170_; lean_object* v___x_4171_; lean_object* v___x_4172_; lean_object* v___x_4173_; lean_object* v___x_4174_; lean_object* v___x_4175_; 
v_throw_4166_ = lean_ctor_get(v_inst_4161_, 0);
lean_inc(v_throw_4166_);
lean_dec_ref(v_inst_4161_);
v___x_4167_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__2___closed__0));
v___x_4168_ = lean_uint64_to_nat(v_val_4162_);
v___x_4169_ = l_Nat_reprFast(v___x_4168_);
lean_dec(v___x_4168_);
v___x_4170_ = lean_string_append(v___x_4167_, v___x_4169_);
lean_dec_ref(v___x_4169_);
v___x_4171_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__2___closed__1));
v___x_4172_ = lean_string_append(v___x_4170_, v___x_4171_);
v___x_4173_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_4173_, 0, v___x_4172_);
v___x_4174_ = lean_apply_2(v_throw_4166_, lean_box(0), v___x_4173_);
v___x_4175_ = lean_apply_4(v_toBind_4163_, lean_box(0), lean_box(0), v___x_4174_, v___f_4164_);
return v___x_4175_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__2___boxed(lean_object* v_inst_4176_, lean_object* v_val_4177_, lean_object* v_toBind_4178_, lean_object* v___f_4179_, lean_object* v_____r_4180_){
_start:
{
uint64_t v_val_253__boxed_4181_; lean_object* v_res_4182_; 
v_val_253__boxed_4181_ = lean_unbox_uint64(v_val_4177_);
lean_dec_ref(v_val_4177_);
v_res_4182_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__2(v_inst_4176_, v_val_253__boxed_4181_, v_toBind_4178_, v___f_4179_, v_____r_4180_);
return v_res_4182_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__3(lean_object* v_pieces_4183_, lean_object* v_size_4184_, lean_object* v_toPure_4185_, lean_object* v_inst_4186_, lean_object* v_inst_4187_, lean_object* v_inst_4188_, lean_object* v_inst_4189_, lean_object* v_stream_4190_, lean_object* v_maximumSize_4191_, lean_object* v_toBind_4192_, lean_object* v_____do__lift_4193_){
_start:
{
if (lean_obj_tag(v_____do__lift_4193_) == 0)
{
lean_object* v___x_4194_; lean_object* v___x_4195_; 
lean_dec(v_toBind_4192_);
lean_dec(v_maximumSize_4191_);
lean_dec_ref(v_stream_4190_);
lean_dec(v_inst_4189_);
lean_dec(v_inst_4188_);
lean_dec_ref(v_inst_4187_);
lean_dec_ref(v_inst_4186_);
v___x_4194_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_joinPieces(v_pieces_4183_, v_size_4184_);
v___x_4195_ = lean_apply_2(v_toPure_4185_, lean_box(0), v___x_4194_);
return v___x_4195_;
}
else
{
lean_object* v_val_4196_; lean_object* v_data_4197_; lean_object* v___x_4198_; lean_object* v_size_4199_; lean_object* v___f_4200_; 
lean_dec(v_toPure_4185_);
v_val_4196_ = lean_ctor_get(v_____do__lift_4193_, 0);
lean_inc(v_val_4196_);
lean_dec_ref_known(v_____do__lift_4193_, 1);
v_data_4197_ = lean_ctor_get(v_val_4196_, 0);
lean_inc_ref_n(v_data_4197_, 2);
lean_dec(v_val_4196_);
v___x_4198_ = lean_byte_array_size(v_data_4197_);
v_size_4199_ = lean_nat_add(v_size_4184_, v___x_4198_);
lean_inc(v_size_4199_);
lean_inc(v_maximumSize_4191_);
lean_inc_ref(v_stream_4190_);
lean_inc(v_inst_4189_);
lean_inc(v_inst_4188_);
lean_inc_ref(v_inst_4187_);
lean_inc_ref(v_inst_4186_);
lean_inc(v_pieces_4183_);
v___f_4200_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__0), 10, 9);
lean_closure_set(v___f_4200_, 0, v_data_4197_);
lean_closure_set(v___f_4200_, 1, v_pieces_4183_);
lean_closure_set(v___f_4200_, 2, v_inst_4186_);
lean_closure_set(v___f_4200_, 3, v_inst_4187_);
lean_closure_set(v___f_4200_, 4, v_inst_4188_);
lean_closure_set(v___f_4200_, 5, v_inst_4189_);
lean_closure_set(v___f_4200_, 6, v_stream_4190_);
lean_closure_set(v___f_4200_, 7, v_maximumSize_4191_);
lean_closure_set(v___f_4200_, 8, v_size_4199_);
if (lean_obj_tag(v_maximumSize_4191_) == 1)
{
lean_object* v_val_4201_; uint64_t v___x_4202_; uint64_t v___x_4203_; uint8_t v___x_4204_; 
v_val_4201_ = lean_ctor_get(v_maximumSize_4191_, 0);
v___x_4202_ = lean_uint64_of_nat(v_size_4199_);
v___x_4203_ = lean_unbox_uint64(v_val_4201_);
v___x_4204_ = lean_uint64_dec_lt(v___x_4203_, v___x_4202_);
if (v___x_4204_ == 0)
{
lean_object* v___x_4205_; lean_object* v___x_4206_; 
lean_dec_ref(v___f_4200_);
lean_dec(v_toBind_4192_);
v___x_4205_ = lean_box(0);
v___x_4206_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__0(v_data_4197_, v_pieces_4183_, v_inst_4186_, v_inst_4187_, v_inst_4188_, v_inst_4189_, v_stream_4190_, v_maximumSize_4191_, v_size_4199_, v___x_4205_);
return v___x_4206_;
}
else
{
lean_object* v___f_4207_; lean_object* v___f_4208_; lean_object* v___x_4209_; lean_object* v___x_4210_; lean_object* v___x_4211_; 
lean_inc(v_val_4201_);
lean_dec_ref_known(v_maximumSize_4191_, 1);
lean_dec(v_size_4199_);
lean_dec_ref(v_data_4197_);
lean_dec(v_inst_4189_);
lean_dec_ref(v_inst_4186_);
lean_dec(v_pieces_4183_);
v___f_4207_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__1), 2, 1);
lean_closure_set(v___f_4207_, 0, v___f_4200_);
lean_inc(v_toBind_4192_);
v___f_4208_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__2___boxed), 5, 4);
lean_closure_set(v___f_4208_, 0, v_inst_4187_);
lean_closure_set(v___f_4208_, 1, v_val_4201_);
lean_closure_set(v___f_4208_, 2, v_toBind_4192_);
lean_closure_set(v___f_4208_, 3, v___f_4207_);
v___x_4209_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_close___boxed), 2, 1);
lean_closure_set(v___x_4209_, 0, v_stream_4190_);
v___x_4210_ = lean_apply_2(v_inst_4188_, lean_box(0), v___x_4209_);
v___x_4211_ = lean_apply_4(v_toBind_4192_, lean_box(0), lean_box(0), v___x_4210_, v___f_4208_);
return v___x_4211_;
}
}
else
{
lean_object* v___x_4212_; lean_object* v___x_4213_; 
lean_dec_ref(v___f_4200_);
lean_dec(v_toBind_4192_);
v___x_4212_ = lean_box(0);
v___x_4213_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__0(v_data_4197_, v_pieces_4183_, v_inst_4186_, v_inst_4187_, v_inst_4188_, v_inst_4189_, v_stream_4190_, v_maximumSize_4191_, v_size_4199_, v___x_4212_);
return v___x_4213_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__3___boxed(lean_object* v_pieces_4214_, lean_object* v_size_4215_, lean_object* v_toPure_4216_, lean_object* v_inst_4217_, lean_object* v_inst_4218_, lean_object* v_inst_4219_, lean_object* v_inst_4220_, lean_object* v_stream_4221_, lean_object* v_maximumSize_4222_, lean_object* v_toBind_4223_, lean_object* v_____do__lift_4224_){
_start:
{
lean_object* v_res_4225_; 
v_res_4225_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__3(v_pieces_4214_, v_size_4215_, v_toPure_4216_, v_inst_4217_, v_inst_4218_, v_inst_4219_, v_inst_4220_, v_stream_4221_, v_maximumSize_4222_, v_toBind_4223_, v_____do__lift_4224_);
lean_dec(v_size_4215_);
return v_res_4225_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg(lean_object* v_inst_4226_, lean_object* v_inst_4227_, lean_object* v_inst_4228_, lean_object* v_inst_4229_, lean_object* v_stream_4230_, lean_object* v_maximumSize_4231_, lean_object* v_pieces_4232_, lean_object* v_size_4233_){
_start:
{
lean_object* v_toApplicative_4234_; lean_object* v_toBind_4235_; lean_object* v_toPure_4236_; lean_object* v___x_4237_; lean_object* v___f_4238_; lean_object* v___x_4239_; 
v_toApplicative_4234_ = lean_ctor_get(v_inst_4226_, 0);
v_toBind_4235_ = lean_ctor_get(v_inst_4226_, 1);
lean_inc_n(v_toBind_4235_, 2);
v_toPure_4236_ = lean_ctor_get(v_toApplicative_4234_, 1);
lean_inc(v_toPure_4236_);
lean_inc(v_inst_4229_);
lean_inc_ref(v_stream_4230_);
v___x_4237_ = lean_apply_1(v_inst_4229_, v_stream_4230_);
v___f_4238_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__3___boxed), 11, 10);
lean_closure_set(v___f_4238_, 0, v_pieces_4232_);
lean_closure_set(v___f_4238_, 1, v_size_4233_);
lean_closure_set(v___f_4238_, 2, v_toPure_4236_);
lean_closure_set(v___f_4238_, 3, v_inst_4226_);
lean_closure_set(v___f_4238_, 4, v_inst_4227_);
lean_closure_set(v___f_4238_, 5, v_inst_4228_);
lean_closure_set(v___f_4238_, 6, v_inst_4229_);
lean_closure_set(v___f_4238_, 7, v_stream_4230_);
lean_closure_set(v___f_4238_, 8, v_maximumSize_4231_);
lean_closure_set(v___f_4238_, 9, v_toBind_4235_);
v___x_4239_ = lean_apply_4(v_toBind_4235_, lean_box(0), lean_box(0), v___x_4237_, v___f_4238_);
return v___x_4239_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg___lam__0(lean_object* v_data_4240_, lean_object* v_pieces_4241_, lean_object* v_inst_4242_, lean_object* v_inst_4243_, lean_object* v_inst_4244_, lean_object* v_inst_4245_, lean_object* v_stream_4246_, lean_object* v_maximumSize_4247_, lean_object* v_size_4248_, lean_object* v_____r_4249_){
_start:
{
lean_object* v___x_4250_; lean_object* v___x_4251_; 
v___x_4250_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4250_, 0, v_data_4240_);
lean_ctor_set(v___x_4250_, 1, v_pieces_4241_);
v___x_4251_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg(v_inst_4242_, v_inst_4243_, v_inst_4244_, v_inst_4245_, v_stream_4246_, v_maximumSize_4247_, v___x_4250_, v_size_4248_);
return v___x_4251_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop(lean_object* v_m_4252_, lean_object* v_inst_4253_, lean_object* v_inst_4254_, lean_object* v_inst_4255_, lean_object* v_inst_4256_, lean_object* v_stream_4257_, lean_object* v_maximumSize_4258_, lean_object* v_pieces_4259_, lean_object* v_size_4260_){
_start:
{
lean_object* v___x_4261_; 
v___x_4261_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg(v_inst_4253_, v_inst_4254_, v_inst_4255_, v_inst_4256_, v_stream_4257_, v_maximumSize_4258_, v_pieces_4259_, v_size_4260_);
return v___x_4261_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_readAll___redArg___lam__0(lean_object* v_inst_4262_, lean_object* v_inst_4263_, lean_object* v_toPure_4264_, lean_object* v_result_4265_){
_start:
{
lean_object* v___x_4266_; 
v___x_4266_ = lean_apply_1(v_inst_4262_, v_result_4265_);
if (lean_obj_tag(v___x_4266_) == 0)
{
lean_object* v_a_4267_; lean_object* v___x_4269_; uint8_t v_isShared_4270_; uint8_t v_isSharedCheck_4276_; 
lean_dec(v_toPure_4264_);
v_a_4267_ = lean_ctor_get(v___x_4266_, 0);
v_isSharedCheck_4276_ = !lean_is_exclusive(v___x_4266_);
if (v_isSharedCheck_4276_ == 0)
{
v___x_4269_ = v___x_4266_;
v_isShared_4270_ = v_isSharedCheck_4276_;
goto v_resetjp_4268_;
}
else
{
lean_inc(v_a_4267_);
lean_dec(v___x_4266_);
v___x_4269_ = lean_box(0);
v_isShared_4270_ = v_isSharedCheck_4276_;
goto v_resetjp_4268_;
}
v_resetjp_4268_:
{
lean_object* v_throw_4271_; lean_object* v___x_4273_; 
v_throw_4271_ = lean_ctor_get(v_inst_4263_, 0);
lean_inc(v_throw_4271_);
lean_dec_ref(v_inst_4263_);
if (v_isShared_4270_ == 0)
{
lean_ctor_set_tag(v___x_4269_, 18);
v___x_4273_ = v___x_4269_;
goto v_reusejp_4272_;
}
else
{
lean_object* v_reuseFailAlloc_4275_; 
v_reuseFailAlloc_4275_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4275_, 0, v_a_4267_);
v___x_4273_ = v_reuseFailAlloc_4275_;
goto v_reusejp_4272_;
}
v_reusejp_4272_:
{
lean_object* v___x_4274_; 
v___x_4274_ = lean_apply_2(v_throw_4271_, lean_box(0), v___x_4273_);
return v___x_4274_;
}
}
}
else
{
lean_object* v_a_4277_; lean_object* v___x_4278_; 
lean_dec_ref(v_inst_4263_);
v_a_4277_ = lean_ctor_get(v___x_4266_, 0);
lean_inc(v_a_4277_);
lean_dec_ref_known(v___x_4266_, 1);
v___x_4278_ = lean_apply_2(v_toPure_4264_, lean_box(0), v_a_4277_);
return v___x_4278_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_readAll___redArg(lean_object* v_inst_4279_, lean_object* v_inst_4280_, lean_object* v_inst_4281_, lean_object* v_inst_4282_, lean_object* v_inst_4283_, lean_object* v_stream_4284_, lean_object* v_maximumSize_4285_){
_start:
{
lean_object* v_toApplicative_4286_; lean_object* v_toBind_4287_; lean_object* v_toPure_4288_; lean_object* v___x_4289_; lean_object* v___x_4290_; lean_object* v___x_4291_; lean_object* v___f_4292_; lean_object* v___x_4293_; 
v_toApplicative_4286_ = lean_ctor_get(v_inst_4280_, 0);
v_toBind_4287_ = lean_ctor_get(v_inst_4280_, 1);
lean_inc(v_toBind_4287_);
v_toPure_4288_ = lean_ctor_get(v_toApplicative_4286_, 1);
lean_inc(v_toPure_4288_);
v___x_4289_ = lean_box(0);
v___x_4290_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_inst_4281_);
v___x_4291_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_readAll_loop___redArg(v_inst_4280_, v_inst_4281_, v_inst_4282_, v_inst_4283_, v_stream_4284_, v_maximumSize_4285_, v___x_4289_, v___x_4290_);
v___f_4292_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_readAll___redArg___lam__0), 4, 3);
lean_closure_set(v___f_4292_, 0, v_inst_4279_);
lean_closure_set(v___f_4292_, 1, v_inst_4281_);
lean_closure_set(v___f_4292_, 2, v_toPure_4288_);
v___x_4293_ = lean_apply_4(v_toBind_4287_, lean_box(0), lean_box(0), v___x_4291_, v___f_4292_);
return v___x_4293_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_readAll(lean_object* v_00_u03b1_4294_, lean_object* v_m_4295_, lean_object* v_inst_4296_, lean_object* v_inst_4297_, lean_object* v_inst_4298_, lean_object* v_inst_4299_, lean_object* v_inst_4300_, lean_object* v_stream_4301_, lean_object* v_maximumSize_4302_){
_start:
{
lean_object* v___x_4303_; 
v___x_4303_ = l_Std_Http_Body_Stream_readAll___redArg(v_inst_4296_, v_inst_4297_, v_inst_4298_, v_inst_4299_, v_inst_4300_, v_stream_4301_, v_maximumSize_4302_);
return v___x_4303_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg___lam__0(lean_object* v_toPure_4304_, lean_object* v_____r_4305_){
_start:
{
lean_object* v___x_4306_; lean_object* v___x_4307_; 
v___x_4306_ = lean_box(0);
v___x_4307_ = lean_apply_2(v_toPure_4304_, lean_box(0), v___x_4306_);
return v___x_4307_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg___lam__1(lean_object* v_toPure_4308_, uint64_t v_consumed_4309_, lean_object* v_drainLimit_4310_, lean_object* v_inst_4311_, lean_object* v_inst_4312_, lean_object* v_stream_4313_, lean_object* v_closeStream_4314_, lean_object* v_toBind_4315_, lean_object* v___f_4316_, lean_object* v_____do__lift_4317_){
_start:
{
if (lean_obj_tag(v_____do__lift_4317_) == 0)
{
lean_object* v___x_4318_; lean_object* v___x_4319_; 
lean_dec(v___f_4316_);
lean_dec(v_toBind_4315_);
lean_dec(v_closeStream_4314_);
lean_dec_ref(v_stream_4313_);
lean_dec(v_inst_4312_);
lean_dec_ref(v_inst_4311_);
lean_dec(v_drainLimit_4310_);
v___x_4318_ = lean_box(0);
v___x_4319_ = lean_apply_2(v_toPure_4308_, lean_box(0), v___x_4318_);
return v___x_4319_;
}
else
{
lean_object* v_val_4320_; lean_object* v_data_4321_; lean_object* v___x_4322_; uint64_t v___x_4323_; uint64_t v_consumed_4324_; 
lean_dec(v_toPure_4308_);
v_val_4320_ = lean_ctor_get(v_____do__lift_4317_, 0);
v_data_4321_ = lean_ctor_get(v_val_4320_, 0);
v___x_4322_ = lean_byte_array_size(v_data_4321_);
v___x_4323_ = lean_uint64_of_nat(v___x_4322_);
v_consumed_4324_ = lean_uint64_add(v_consumed_4309_, v___x_4323_);
if (lean_obj_tag(v_drainLimit_4310_) == 1)
{
lean_object* v_val_4325_; uint64_t v___x_4326_; uint8_t v___x_4327_; 
v_val_4325_ = lean_ctor_get(v_drainLimit_4310_, 0);
v___x_4326_ = lean_unbox_uint64(v_val_4325_);
v___x_4327_ = lean_uint64_dec_lt(v___x_4326_, v_consumed_4324_);
if (v___x_4327_ == 0)
{
lean_object* v___x_4328_; 
lean_dec(v___f_4316_);
lean_dec(v_toBind_4315_);
v___x_4328_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg(v_inst_4311_, v_inst_4312_, v_stream_4313_, v_drainLimit_4310_, v_closeStream_4314_, v_consumed_4324_);
return v___x_4328_;
}
else
{
lean_object* v___x_4329_; 
lean_dec_ref_known(v_drainLimit_4310_, 1);
lean_dec_ref(v_stream_4313_);
lean_dec(v_inst_4312_);
lean_dec_ref(v_inst_4311_);
v___x_4329_ = lean_apply_4(v_toBind_4315_, lean_box(0), lean_box(0), v_closeStream_4314_, v___f_4316_);
return v___x_4329_;
}
}
else
{
lean_object* v___x_4330_; 
lean_dec(v___f_4316_);
lean_dec(v_toBind_4315_);
v___x_4330_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg(v_inst_4311_, v_inst_4312_, v_stream_4313_, v_drainLimit_4310_, v_closeStream_4314_, v_consumed_4324_);
return v___x_4330_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg___lam__1___boxed(lean_object* v_toPure_4331_, lean_object* v_consumed_4332_, lean_object* v_drainLimit_4333_, lean_object* v_inst_4334_, lean_object* v_inst_4335_, lean_object* v_stream_4336_, lean_object* v_closeStream_4337_, lean_object* v_toBind_4338_, lean_object* v___f_4339_, lean_object* v_____do__lift_4340_){
_start:
{
uint64_t v_consumed_boxed_4341_; lean_object* v_res_4342_; 
v_consumed_boxed_4341_ = lean_unbox_uint64(v_consumed_4332_);
lean_dec_ref(v_consumed_4332_);
v_res_4342_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg___lam__1(v_toPure_4331_, v_consumed_boxed_4341_, v_drainLimit_4333_, v_inst_4334_, v_inst_4335_, v_stream_4336_, v_closeStream_4337_, v_toBind_4338_, v___f_4339_, v_____do__lift_4340_);
lean_dec(v_____do__lift_4340_);
return v_res_4342_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg(lean_object* v_inst_4343_, lean_object* v_inst_4344_, lean_object* v_stream_4345_, lean_object* v_drainLimit_4346_, lean_object* v_closeStream_4347_, uint64_t v_consumed_4348_){
_start:
{
lean_object* v_toApplicative_4349_; lean_object* v_toBind_4350_; lean_object* v_toPure_4351_; lean_object* v___x_4352_; lean_object* v___f_4353_; lean_object* v___x_4354_; lean_object* v___f_4355_; lean_object* v___x_4356_; 
v_toApplicative_4349_ = lean_ctor_get(v_inst_4343_, 0);
v_toBind_4350_ = lean_ctor_get(v_inst_4343_, 1);
lean_inc_n(v_toBind_4350_, 2);
v_toPure_4351_ = lean_ctor_get(v_toApplicative_4349_, 1);
lean_inc_n(v_toPure_4351_, 2);
lean_inc(v_inst_4344_);
lean_inc_ref(v_stream_4345_);
v___x_4352_ = lean_apply_1(v_inst_4344_, v_stream_4345_);
v___f_4353_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4353_, 0, v_toPure_4351_);
v___x_4354_ = lean_box_uint64(v_consumed_4348_);
v___f_4355_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg___lam__1___boxed), 10, 9);
lean_closure_set(v___f_4355_, 0, v_toPure_4351_);
lean_closure_set(v___f_4355_, 1, v___x_4354_);
lean_closure_set(v___f_4355_, 2, v_drainLimit_4346_);
lean_closure_set(v___f_4355_, 3, v_inst_4343_);
lean_closure_set(v___f_4355_, 4, v_inst_4344_);
lean_closure_set(v___f_4355_, 5, v_stream_4345_);
lean_closure_set(v___f_4355_, 6, v_closeStream_4347_);
lean_closure_set(v___f_4355_, 7, v_toBind_4350_);
lean_closure_set(v___f_4355_, 8, v___f_4353_);
v___x_4356_ = lean_apply_4(v_toBind_4350_, lean_box(0), lean_box(0), v___x_4352_, v___f_4355_);
return v___x_4356_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg___boxed(lean_object* v_inst_4357_, lean_object* v_inst_4358_, lean_object* v_stream_4359_, lean_object* v_drainLimit_4360_, lean_object* v_closeStream_4361_, lean_object* v_consumed_4362_){
_start:
{
uint64_t v_consumed_boxed_4363_; lean_object* v_res_4364_; 
v_consumed_boxed_4363_ = lean_unbox_uint64(v_consumed_4362_);
lean_dec_ref(v_consumed_4362_);
v_res_4364_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg(v_inst_4357_, v_inst_4358_, v_stream_4359_, v_drainLimit_4360_, v_closeStream_4361_, v_consumed_boxed_4363_);
return v_res_4364_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop(lean_object* v_m_4365_, lean_object* v_inst_4366_, lean_object* v_inst_4367_, lean_object* v_stream_4368_, lean_object* v_drainLimit_4369_, lean_object* v_closeStream_4370_, uint64_t v_consumed_4371_){
_start:
{
lean_object* v___x_4372_; 
v___x_4372_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg(v_inst_4366_, v_inst_4367_, v_stream_4368_, v_drainLimit_4369_, v_closeStream_4370_, v_consumed_4371_);
return v___x_4372_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___boxed(lean_object* v_m_4373_, lean_object* v_inst_4374_, lean_object* v_inst_4375_, lean_object* v_stream_4376_, lean_object* v_drainLimit_4377_, lean_object* v_closeStream_4378_, lean_object* v_consumed_4379_){
_start:
{
uint64_t v_consumed_boxed_4380_; lean_object* v_res_4381_; 
v_consumed_boxed_4380_ = lean_unbox_uint64(v_consumed_4379_);
lean_dec_ref(v_consumed_4379_);
v_res_4381_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop(v_m_4373_, v_inst_4374_, v_inst_4375_, v_stream_4376_, v_drainLimit_4377_, v_closeStream_4378_, v_consumed_boxed_4380_);
return v_res_4381_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_drain___redArg(lean_object* v_inst_4382_, lean_object* v_inst_4383_, lean_object* v_stream_4384_, lean_object* v_drainLimit_4385_, lean_object* v_closeStream_4386_){
_start:
{
uint64_t v___x_4387_; lean_object* v___x_4388_; 
v___x_4387_ = 0ULL;
v___x_4388_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_drain_loop___redArg(v_inst_4382_, v_inst_4383_, v_stream_4384_, v_drainLimit_4385_, v_closeStream_4386_, v___x_4387_);
return v___x_4388_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_drain(lean_object* v_m_4389_, lean_object* v_inst_4390_, lean_object* v_inst_4391_, lean_object* v_stream_4392_, lean_object* v_drainLimit_4393_, lean_object* v_closeStream_4394_){
_start:
{
lean_object* v___x_4395_; 
v___x_4395_ = l_Std_Http_Body_Stream_drain___redArg(v_inst_4390_, v_inst_4391_, v_stream_4392_, v_drainLimit_4393_, v_closeStream_4394_);
return v___x_4395_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0(lean_object* v_chunk_4401_, uint8_t v_incomplete_4402_, lean_object* v___y_4403_){
_start:
{
lean_object* v___x_4405_; lean_object* v___x_4406_; lean_object* v_ended_4407_; 
v___x_4405_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__0(v___y_4403_);
v___x_4406_ = lean_st_ref_get(v___y_4403_);
v_ended_4407_ = lean_ctor_get(v___x_4406_, 4);
lean_inc(v_ended_4407_);
if (lean_obj_tag(v_ended_4407_) == 0)
{
lean_object* v_pendingProducer_4408_; lean_object* v_pendingConsumer_4409_; lean_object* v_interestWaiter_4410_; lean_object* v_closedWaiter_4411_; lean_object* v_knownSize_4412_; lean_object* v_pendingIncomplete_4413_; uint8_t v_closeAfterProducer_4414_; lean_object* v___x_4416_; uint8_t v_isShared_4417_; uint8_t v_isSharedCheck_4433_; 
v_pendingProducer_4408_ = lean_ctor_get(v___x_4406_, 0);
v_pendingConsumer_4409_ = lean_ctor_get(v___x_4406_, 1);
v_interestWaiter_4410_ = lean_ctor_get(v___x_4406_, 2);
v_closedWaiter_4411_ = lean_ctor_get(v___x_4406_, 3);
v_knownSize_4412_ = lean_ctor_get(v___x_4406_, 5);
v_pendingIncomplete_4413_ = lean_ctor_get(v___x_4406_, 6);
v_closeAfterProducer_4414_ = lean_ctor_get_uint8(v___x_4406_, sizeof(void*)*7);
v_isSharedCheck_4433_ = !lean_is_exclusive(v___x_4406_);
if (v_isSharedCheck_4433_ == 0)
{
lean_object* v_unused_4434_; 
v_unused_4434_ = lean_ctor_get(v___x_4406_, 4);
lean_dec(v_unused_4434_);
v___x_4416_ = v___x_4406_;
v_isShared_4417_ = v_isSharedCheck_4433_;
goto v_resetjp_4415_;
}
else
{
lean_inc(v_pendingIncomplete_4413_);
lean_inc(v_knownSize_4412_);
lean_inc(v_closedWaiter_4411_);
lean_inc(v_interestWaiter_4410_);
lean_inc(v_pendingConsumer_4409_);
lean_inc(v_pendingProducer_4408_);
lean_dec(v___x_4406_);
v___x_4416_ = lean_box(0);
v_isShared_4417_ = v_isSharedCheck_4433_;
goto v_resetjp_4415_;
}
v_resetjp_4415_:
{
lean_object* v___x_4418_; 
v___x_4418_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Incomplete_push(v_pendingIncomplete_4413_, v_chunk_4401_);
if (v_incomplete_4402_ == 0)
{
lean_object* v___x_4419_; lean_object* v___x_4421_; 
v___x_4419_ = lean_box(0);
if (v_isShared_4417_ == 0)
{
lean_ctor_set(v___x_4416_, 6, v___x_4419_);
v___x_4421_ = v___x_4416_;
goto v_reusejp_4420_;
}
else
{
lean_object* v_reuseFailAlloc_4426_; 
v_reuseFailAlloc_4426_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_4426_, 0, v_pendingProducer_4408_);
lean_ctor_set(v_reuseFailAlloc_4426_, 1, v_pendingConsumer_4409_);
lean_ctor_set(v_reuseFailAlloc_4426_, 2, v_interestWaiter_4410_);
lean_ctor_set(v_reuseFailAlloc_4426_, 3, v_closedWaiter_4411_);
lean_ctor_set(v_reuseFailAlloc_4426_, 4, v_ended_4407_);
lean_ctor_set(v_reuseFailAlloc_4426_, 5, v_knownSize_4412_);
lean_ctor_set(v_reuseFailAlloc_4426_, 6, v___x_4419_);
lean_ctor_set_uint8(v_reuseFailAlloc_4426_, sizeof(void*)*7, v_closeAfterProducer_4414_);
v___x_4421_ = v_reuseFailAlloc_4426_;
goto v_reusejp_4420_;
}
v_reusejp_4420_:
{
lean_object* v___x_4422_; lean_object* v___x_4423_; lean_object* v___x_4424_; lean_object* v___x_4425_; 
v___x_4422_ = lean_st_ref_swap(v___y_4403_, v___x_4421_);
lean_dec(v___x_4422_);
v___x_4423_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Incomplete_toChunk(v___x_4418_);
v___x_4424_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4424_, 0, v___x_4423_);
v___x_4425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4425_, 0, v___x_4424_);
return v___x_4425_;
}
}
else
{
lean_object* v___x_4427_; lean_object* v___x_4429_; 
v___x_4427_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4427_, 0, v___x_4418_);
if (v_isShared_4417_ == 0)
{
lean_ctor_set(v___x_4416_, 6, v___x_4427_);
v___x_4429_ = v___x_4416_;
goto v_reusejp_4428_;
}
else
{
lean_object* v_reuseFailAlloc_4432_; 
v_reuseFailAlloc_4432_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_4432_, 0, v_pendingProducer_4408_);
lean_ctor_set(v_reuseFailAlloc_4432_, 1, v_pendingConsumer_4409_);
lean_ctor_set(v_reuseFailAlloc_4432_, 2, v_interestWaiter_4410_);
lean_ctor_set(v_reuseFailAlloc_4432_, 3, v_closedWaiter_4411_);
lean_ctor_set(v_reuseFailAlloc_4432_, 4, v_ended_4407_);
lean_ctor_set(v_reuseFailAlloc_4432_, 5, v_knownSize_4412_);
lean_ctor_set(v_reuseFailAlloc_4432_, 6, v___x_4427_);
lean_ctor_set_uint8(v_reuseFailAlloc_4432_, sizeof(void*)*7, v_closeAfterProducer_4414_);
v___x_4429_ = v_reuseFailAlloc_4432_;
goto v_reusejp_4428_;
}
v_reusejp_4428_:
{
lean_object* v___x_4430_; lean_object* v___x_4431_; 
v___x_4430_ = lean_st_ref_swap(v___y_4403_, v___x_4429_);
lean_dec(v___x_4430_);
v___x_4431_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___redArg___lam__0___closed__0));
return v___x_4431_;
}
}
}
}
else
{
lean_object* v___x_4435_; 
lean_dec_ref_known(v_ended_4407_, 1);
lean_dec(v___x_4406_);
lean_dec_ref(v_chunk_4401_);
v___x_4435_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0___closed__2));
return v___x_4435_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0___boxed(lean_object* v_chunk_4436_, lean_object* v_incomplete_4437_, lean_object* v___y_4438_, lean_object* v___y_4439_){
_start:
{
uint8_t v_incomplete_boxed_4440_; lean_object* v_res_4441_; 
v_incomplete_boxed_4440_ = lean_unbox(v_incomplete_4437_);
v_res_4441_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0(v_chunk_4436_, v_incomplete_boxed_4440_, v___y_4438_);
lean_dec(v___y_4438_);
return v_res_4441_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend(lean_object* v_stream_4442_, lean_object* v_chunk_4443_, uint8_t v_incomplete_4444_){
_start:
{
lean_object* v___x_4446_; lean_object* v___f_4447_; lean_object* v___x_4448_; 
v___x_4446_ = lean_box(v_incomplete_4444_);
v___f_4447_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___lam__0___boxed), 4, 2);
lean_closure_set(v___f_4447_, 0, v_chunk_4443_);
lean_closure_set(v___f_4447_, 1, v___x_4446_);
v___x_4448_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_recv_x27_spec__3___redArg(v_stream_4442_, v___f_4447_);
return v___x_4448_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend___boxed(lean_object* v_stream_4449_, lean_object* v_chunk_4450_, lean_object* v_incomplete_4451_, lean_object* v_a_4452_){
_start:
{
uint8_t v_incomplete_boxed_4453_; lean_object* v_res_4454_; 
v_incomplete_boxed_4453_ = lean_unbox(v_incomplete_4451_);
v_res_4454_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend(v_stream_4449_, v_chunk_4450_, v_incomplete_boxed_4453_);
return v_res_4454_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__0(lean_object* v_x_4461_){
_start:
{
if (lean_obj_tag(v_x_4461_) == 0)
{
lean_object* v_a_4463_; lean_object* v___x_4465_; uint8_t v_isShared_4466_; uint8_t v_isSharedCheck_4471_; 
v_a_4463_ = lean_ctor_get(v_x_4461_, 0);
v_isSharedCheck_4471_ = !lean_is_exclusive(v_x_4461_);
if (v_isSharedCheck_4471_ == 0)
{
v___x_4465_ = v_x_4461_;
v_isShared_4466_ = v_isSharedCheck_4471_;
goto v_resetjp_4464_;
}
else
{
lean_inc(v_a_4463_);
lean_dec(v_x_4461_);
v___x_4465_ = lean_box(0);
v_isShared_4466_ = v_isSharedCheck_4471_;
goto v_resetjp_4464_;
}
v_resetjp_4464_:
{
lean_object* v___x_4468_; 
if (v_isShared_4466_ == 0)
{
v___x_4468_ = v___x_4465_;
goto v_reusejp_4467_;
}
else
{
lean_object* v_reuseFailAlloc_4470_; 
v_reuseFailAlloc_4470_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4470_, 0, v_a_4463_);
v___x_4468_ = v_reuseFailAlloc_4470_;
goto v_reusejp_4467_;
}
v_reusejp_4467_:
{
lean_object* v___x_4469_; 
v___x_4469_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4469_, 0, v___x_4468_);
return v___x_4469_;
}
}
}
else
{
lean_object* v___x_4472_; 
lean_dec_ref_known(v_x_4461_, 1);
v___x_4472_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__0___closed__2));
return v___x_4472_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__0___boxed(lean_object* v_x_4473_, lean_object* v___y_4474_){
_start:
{
lean_object* v_res_4475_; 
v_res_4475_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__0(v_x_4473_);
return v_res_4475_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__1(lean_object* v_00___4476_){
_start:
{
lean_object* v___x_4478_; 
v___x_4478_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_4478_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__1___boxed(lean_object* v_00___4479_, lean_object* v___y_4480_){
_start:
{
lean_object* v_res_4481_; 
v_res_4481_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__1(v_00___4479_);
return v_res_4481_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__2(lean_object* v___f_4486_, lean_object* v_x_4487_){
_start:
{
if (lean_obj_tag(v_x_4487_) == 0)
{
lean_object* v_a_4491_; lean_object* v___x_4493_; uint8_t v_isShared_4494_; uint8_t v_isSharedCheck_4499_; 
lean_dec_ref(v___f_4486_);
v_a_4491_ = lean_ctor_get(v_x_4487_, 0);
v_isSharedCheck_4499_ = !lean_is_exclusive(v_x_4487_);
if (v_isSharedCheck_4499_ == 0)
{
v___x_4493_ = v_x_4487_;
v_isShared_4494_ = v_isSharedCheck_4499_;
goto v_resetjp_4492_;
}
else
{
lean_inc(v_a_4491_);
lean_dec(v_x_4487_);
v___x_4493_ = lean_box(0);
v_isShared_4494_ = v_isSharedCheck_4499_;
goto v_resetjp_4492_;
}
v_resetjp_4492_:
{
lean_object* v___x_4496_; 
if (v_isShared_4494_ == 0)
{
v___x_4496_ = v___x_4493_;
goto v_reusejp_4495_;
}
else
{
lean_object* v_reuseFailAlloc_4498_; 
v_reuseFailAlloc_4498_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4498_, 0, v_a_4491_);
v___x_4496_ = v_reuseFailAlloc_4498_;
goto v_reusejp_4495_;
}
v_reusejp_4495_:
{
lean_object* v___x_4497_; 
v___x_4497_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4497_, 0, v___x_4496_);
return v___x_4497_;
}
}
}
else
{
lean_object* v_a_4500_; 
v_a_4500_ = lean_ctor_get(v_x_4487_, 0);
lean_inc(v_a_4500_);
lean_dec_ref_known(v_x_4487_, 1);
if (lean_obj_tag(v_a_4500_) == 1)
{
lean_object* v_val_4501_; uint8_t v___x_4502_; 
v_val_4501_ = lean_ctor_get(v_a_4500_, 0);
lean_inc(v_val_4501_);
lean_dec_ref_known(v_a_4500_, 1);
v___x_4502_ = lean_unbox(v_val_4501_);
lean_dec(v_val_4501_);
if (v___x_4502_ == 1)
{
lean_object* v___x_4503_; lean_object* v___x_4504_; 
v___x_4503_ = lean_box(0);
v___x_4504_ = lean_apply_2(v___f_4486_, v___x_4503_, lean_box(0));
return v___x_4504_;
}
else
{
lean_dec_ref(v___f_4486_);
goto v___jp_4489_;
}
}
else
{
lean_dec(v_a_4500_);
lean_dec_ref(v___f_4486_);
goto v___jp_4489_;
}
}
v___jp_4489_:
{
lean_object* v___x_4490_; 
v___x_4490_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__2___closed__1));
return v___x_4490_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__2___boxed(lean_object* v___f_4505_, lean_object* v_x_4506_, lean_object* v___y_4507_){
_start:
{
lean_object* v_res_4508_; 
v_res_4508_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__2(v___f_4505_, v_x_4506_);
return v_res_4508_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__3(lean_object* v_a_4509_){
_start:
{
lean_object* v___x_4510_; 
v___x_4510_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4510_, 0, v_a_4509_);
return v___x_4510_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__4(uint8_t v___x_4511_, lean_object* v_x_4512_){
_start:
{
if (lean_obj_tag(v_x_4512_) == 0)
{
lean_object* v_a_4514_; lean_object* v___x_4516_; uint8_t v_isShared_4517_; uint8_t v_isSharedCheck_4522_; 
v_a_4514_ = lean_ctor_get(v_x_4512_, 0);
v_isSharedCheck_4522_ = !lean_is_exclusive(v_x_4512_);
if (v_isSharedCheck_4522_ == 0)
{
v___x_4516_ = v_x_4512_;
v_isShared_4517_ = v_isSharedCheck_4522_;
goto v_resetjp_4515_;
}
else
{
lean_inc(v_a_4514_);
lean_dec(v_x_4512_);
v___x_4516_ = lean_box(0);
v_isShared_4517_ = v_isSharedCheck_4522_;
goto v_resetjp_4515_;
}
v_resetjp_4515_:
{
lean_object* v___x_4519_; 
if (v_isShared_4517_ == 0)
{
v___x_4519_ = v___x_4516_;
goto v_reusejp_4518_;
}
else
{
lean_object* v_reuseFailAlloc_4521_; 
v_reuseFailAlloc_4521_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4521_, 0, v_a_4514_);
v___x_4519_ = v_reuseFailAlloc_4521_;
goto v_reusejp_4518_;
}
v_reusejp_4518_:
{
lean_object* v___x_4520_; 
v___x_4520_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4520_, 0, v___x_4519_);
return v___x_4520_;
}
}
}
else
{
lean_object* v___x_4524_; uint8_t v_isShared_4525_; uint8_t v_isSharedCheck_4533_; 
v_isSharedCheck_4533_ = !lean_is_exclusive(v_x_4512_);
if (v_isSharedCheck_4533_ == 0)
{
lean_object* v_unused_4534_; 
v_unused_4534_ = lean_ctor_get(v_x_4512_, 0);
lean_dec(v_unused_4534_);
v___x_4524_ = v_x_4512_;
v_isShared_4525_ = v_isSharedCheck_4533_;
goto v_resetjp_4523_;
}
else
{
lean_dec(v_x_4512_);
v___x_4524_ = lean_box(0);
v_isShared_4525_ = v_isSharedCheck_4533_;
goto v_resetjp_4523_;
}
v_resetjp_4523_:
{
lean_object* v___x_4526_; lean_object* v___x_4527_; lean_object* v___x_4529_; 
v___x_4526_ = lean_box(v___x_4511_);
v___x_4527_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4527_, 0, v___x_4526_);
if (v_isShared_4525_ == 0)
{
lean_ctor_set(v___x_4524_, 0, v___x_4527_);
v___x_4529_ = v___x_4524_;
goto v_reusejp_4528_;
}
else
{
lean_object* v_reuseFailAlloc_4532_; 
v_reuseFailAlloc_4532_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4532_, 0, v___x_4527_);
v___x_4529_ = v_reuseFailAlloc_4532_;
goto v_reusejp_4528_;
}
v_reusejp_4528_:
{
lean_object* v___x_4530_; lean_object* v___x_4531_; 
v___x_4530_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4530_, 0, v___x_4529_);
v___x_4531_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4531_, 0, v___x_4530_);
return v___x_4531_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__4___boxed(lean_object* v___x_4535_, lean_object* v_x_4536_, lean_object* v___y_4537_){
_start:
{
uint8_t v___x_5433__boxed_4538_; lean_object* v_res_4539_; 
v___x_5433__boxed_4538_ = lean_unbox(v___x_4535_);
v_res_4539_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__4(v___x_5433__boxed_4538_, v_x_4536_);
return v_res_4539_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__5(uint8_t v_a_4540_, lean_object* v_x_4541_){
_start:
{
if (lean_obj_tag(v_x_4541_) == 0)
{
lean_object* v_a_4543_; lean_object* v___x_4545_; uint8_t v_isShared_4546_; uint8_t v_isSharedCheck_4551_; 
v_a_4543_ = lean_ctor_get(v_x_4541_, 0);
v_isSharedCheck_4551_ = !lean_is_exclusive(v_x_4541_);
if (v_isSharedCheck_4551_ == 0)
{
v___x_4545_ = v_x_4541_;
v_isShared_4546_ = v_isSharedCheck_4551_;
goto v_resetjp_4544_;
}
else
{
lean_inc(v_a_4543_);
lean_dec(v_x_4541_);
v___x_4545_ = lean_box(0);
v_isShared_4546_ = v_isSharedCheck_4551_;
goto v_resetjp_4544_;
}
v_resetjp_4544_:
{
lean_object* v___x_4548_; 
if (v_isShared_4546_ == 0)
{
v___x_4548_ = v___x_4545_;
goto v_reusejp_4547_;
}
else
{
lean_object* v_reuseFailAlloc_4550_; 
v_reuseFailAlloc_4550_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4550_, 0, v_a_4543_);
v___x_4548_ = v_reuseFailAlloc_4550_;
goto v_reusejp_4547_;
}
v_reusejp_4547_:
{
lean_object* v___x_4549_; 
v___x_4549_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4549_, 0, v___x_4548_);
return v___x_4549_;
}
}
}
else
{
lean_object* v___x_4553_; uint8_t v_isShared_4554_; uint8_t v_isSharedCheck_4562_; 
v_isSharedCheck_4562_ = !lean_is_exclusive(v_x_4541_);
if (v_isSharedCheck_4562_ == 0)
{
lean_object* v_unused_4563_; 
v_unused_4563_ = lean_ctor_get(v_x_4541_, 0);
lean_dec(v_unused_4563_);
v___x_4553_ = v_x_4541_;
v_isShared_4554_ = v_isSharedCheck_4562_;
goto v_resetjp_4552_;
}
else
{
lean_dec(v_x_4541_);
v___x_4553_ = lean_box(0);
v_isShared_4554_ = v_isSharedCheck_4562_;
goto v_resetjp_4552_;
}
v_resetjp_4552_:
{
lean_object* v___x_4555_; lean_object* v___x_4556_; lean_object* v___x_4558_; 
v___x_4555_ = lean_box(v_a_4540_);
v___x_4556_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4556_, 0, v___x_4555_);
if (v_isShared_4554_ == 0)
{
lean_ctor_set(v___x_4553_, 0, v___x_4556_);
v___x_4558_ = v___x_4553_;
goto v_reusejp_4557_;
}
else
{
lean_object* v_reuseFailAlloc_4561_; 
v_reuseFailAlloc_4561_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4561_, 0, v___x_4556_);
v___x_4558_ = v_reuseFailAlloc_4561_;
goto v_reusejp_4557_;
}
v_reusejp_4557_:
{
lean_object* v___x_4559_; lean_object* v___x_4560_; 
v___x_4559_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4559_, 0, v___x_4558_);
v___x_4560_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4560_, 0, v___x_4559_);
return v___x_4560_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__5___boxed(lean_object* v_a_4564_, lean_object* v_x_4565_, lean_object* v___y_4566_){
_start:
{
uint8_t v_a_5485__boxed_4567_; lean_object* v_res_4568_; 
v_a_5485__boxed_4567_ = lean_unbox(v_a_4564_);
v_res_4568_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__5(v_a_5485__boxed_4567_, v_x_4565_);
return v_res_4568_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__6(lean_object* v_pendingProducer_4569_, lean_object* v_interestWaiter_4570_, lean_object* v_closedWaiter_4571_, lean_object* v_ended_4572_, lean_object* v_knownSize_4573_, lean_object* v_pendingIncomplete_4574_, uint8_t v_closeAfterProducer_4575_, lean_object* v___y_4576_, lean_object* v_chunk_4577_, uint8_t v___x_4578_, lean_object* v___f_4579_, lean_object* v_x_4580_){
_start:
{
if (lean_obj_tag(v_x_4580_) == 0)
{
lean_object* v_a_4582_; lean_object* v___x_4584_; uint8_t v_isShared_4585_; uint8_t v_isSharedCheck_4590_; 
lean_dec_ref(v___f_4579_);
lean_dec(v_pendingIncomplete_4574_);
lean_dec(v_knownSize_4573_);
lean_dec(v_ended_4572_);
lean_dec(v_closedWaiter_4571_);
lean_dec(v_interestWaiter_4570_);
lean_dec(v_pendingProducer_4569_);
v_a_4582_ = lean_ctor_get(v_x_4580_, 0);
v_isSharedCheck_4590_ = !lean_is_exclusive(v_x_4580_);
if (v_isSharedCheck_4590_ == 0)
{
v___x_4584_ = v_x_4580_;
v_isShared_4585_ = v_isSharedCheck_4590_;
goto v_resetjp_4583_;
}
else
{
lean_inc(v_a_4582_);
lean_dec(v_x_4580_);
v___x_4584_ = lean_box(0);
v_isShared_4585_ = v_isSharedCheck_4590_;
goto v_resetjp_4583_;
}
v_resetjp_4583_:
{
lean_object* v___x_4587_; 
if (v_isShared_4585_ == 0)
{
v___x_4587_ = v___x_4584_;
goto v_reusejp_4586_;
}
else
{
lean_object* v_reuseFailAlloc_4589_; 
v_reuseFailAlloc_4589_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4589_, 0, v_a_4582_);
v___x_4587_ = v_reuseFailAlloc_4589_;
goto v_reusejp_4586_;
}
v_reusejp_4586_:
{
lean_object* v___x_4588_; 
v___x_4588_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4588_, 0, v___x_4587_);
return v___x_4588_;
}
}
}
else
{
lean_object* v_a_4591_; uint8_t v___x_4592_; 
v_a_4591_ = lean_ctor_get(v_x_4580_, 0);
lean_inc(v_a_4591_);
lean_dec_ref_known(v_x_4580_, 1);
v___x_4592_ = lean_unbox(v_a_4591_);
if (v___x_4592_ == 0)
{
lean_object* v___f_4593_; lean_object* v___x_4594_; lean_object* v___x_4595_; lean_object* v___x_4596_; lean_object* v___x_4597_; lean_object* v___x_4598_; uint8_t v___x_4599_; lean_object* v___x_4600_; 
lean_dec_ref(v___f_4579_);
lean_inc(v_a_4591_);
v___f_4593_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__5___boxed), 3, 1);
lean_closure_set(v___f_4593_, 0, v_a_4591_);
v___x_4594_ = lean_box(0);
v___x_4595_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_4595_, 0, v_pendingProducer_4569_);
lean_ctor_set(v___x_4595_, 1, v___x_4594_);
lean_ctor_set(v___x_4595_, 2, v_interestWaiter_4570_);
lean_ctor_set(v___x_4595_, 3, v_closedWaiter_4571_);
lean_ctor_set(v___x_4595_, 4, v_ended_4572_);
lean_ctor_set(v___x_4595_, 5, v_knownSize_4573_);
lean_ctor_set(v___x_4595_, 6, v_pendingIncomplete_4574_);
lean_ctor_set_uint8(v___x_4595_, sizeof(void*)*7, v_closeAfterProducer_4575_);
v___x_4596_ = lean_unsigned_to_nat(0u);
v___x_4597_ = lean_st_ref_swap(v___y_4576_, v___x_4595_);
lean_dec(v___x_4597_);
v___x_4598_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_4599_ = lean_unbox(v_a_4591_);
lean_dec(v_a_4591_);
v___x_4600_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4596_, v___x_4599_, v___x_4598_, v___f_4593_);
return v___x_4600_;
}
else
{
lean_object* v___x_4601_; lean_object* v___x_4602_; lean_object* v___x_4603_; lean_object* v___x_4604_; lean_object* v___x_4605_; lean_object* v___x_4606_; lean_object* v___x_4607_; 
lean_dec(v_a_4591_);
v___x_4601_ = lean_box(0);
v___x_4602_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize(v_knownSize_4573_, v_chunk_4577_);
v___x_4603_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_4603_, 0, v_pendingProducer_4569_);
lean_ctor_set(v___x_4603_, 1, v___x_4601_);
lean_ctor_set(v___x_4603_, 2, v_interestWaiter_4570_);
lean_ctor_set(v___x_4603_, 3, v_closedWaiter_4571_);
lean_ctor_set(v___x_4603_, 4, v_ended_4572_);
lean_ctor_set(v___x_4603_, 5, v___x_4602_);
lean_ctor_set(v___x_4603_, 6, v_pendingIncomplete_4574_);
lean_ctor_set_uint8(v___x_4603_, sizeof(void*)*7, v_closeAfterProducer_4575_);
v___x_4604_ = lean_unsigned_to_nat(0u);
v___x_4605_ = lean_st_ref_swap(v___y_4576_, v___x_4603_);
lean_dec(v___x_4605_);
v___x_4606_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_4607_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4604_, v___x_4578_, v___x_4606_, v___f_4579_);
return v___x_4607_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__6___boxed(lean_object* v_pendingProducer_4608_, lean_object* v_interestWaiter_4609_, lean_object* v_closedWaiter_4610_, lean_object* v_ended_4611_, lean_object* v_knownSize_4612_, lean_object* v_pendingIncomplete_4613_, lean_object* v_closeAfterProducer_4614_, lean_object* v___y_4615_, lean_object* v_chunk_4616_, lean_object* v___x_4617_, lean_object* v___f_4618_, lean_object* v_x_4619_, lean_object* v___y_4620_){
_start:
{
uint8_t v_closeAfterProducer_boxed_4621_; uint8_t v___x_5546__boxed_4622_; lean_object* v_res_4623_; 
v_closeAfterProducer_boxed_4621_ = lean_unbox(v_closeAfterProducer_4614_);
v___x_5546__boxed_4622_ = lean_unbox(v___x_4617_);
v_res_4623_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__6(v_pendingProducer_4608_, v_interestWaiter_4609_, v_closedWaiter_4610_, v_ended_4611_, v_knownSize_4612_, v_pendingIncomplete_4613_, v_closeAfterProducer_boxed_4621_, v___y_4615_, v_chunk_4616_, v___x_5546__boxed_4622_, v___f_4618_, v_x_4619_);
lean_dec_ref(v_chunk_4616_);
lean_dec(v___y_4615_);
return v_res_4623_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7(lean_object* v___y_4642_, lean_object* v_chunk_4643_, lean_object* v_a_4644_, lean_object* v___f_4645_, lean_object* v_x_4646_){
_start:
{
if (lean_obj_tag(v_x_4646_) == 0)
{
lean_object* v_a_4648_; lean_object* v___x_4650_; uint8_t v_isShared_4651_; uint8_t v_isSharedCheck_4656_; 
lean_dec_ref(v___f_4645_);
lean_dec(v_a_4644_);
lean_dec_ref(v_chunk_4643_);
v_a_4648_ = lean_ctor_get(v_x_4646_, 0);
v_isSharedCheck_4656_ = !lean_is_exclusive(v_x_4646_);
if (v_isSharedCheck_4656_ == 0)
{
v___x_4650_ = v_x_4646_;
v_isShared_4651_ = v_isSharedCheck_4656_;
goto v_resetjp_4649_;
}
else
{
lean_inc(v_a_4648_);
lean_dec(v_x_4646_);
v___x_4650_ = lean_box(0);
v_isShared_4651_ = v_isSharedCheck_4656_;
goto v_resetjp_4649_;
}
v_resetjp_4649_:
{
lean_object* v___x_4653_; 
if (v_isShared_4651_ == 0)
{
v___x_4653_ = v___x_4650_;
goto v_reusejp_4652_;
}
else
{
lean_object* v_reuseFailAlloc_4655_; 
v_reuseFailAlloc_4655_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4655_, 0, v_a_4648_);
v___x_4653_ = v_reuseFailAlloc_4655_;
goto v_reusejp_4652_;
}
v_reusejp_4652_:
{
lean_object* v___x_4654_; 
v___x_4654_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4654_, 0, v___x_4653_);
return v___x_4654_;
}
}
}
else
{
lean_object* v_a_4657_; lean_object* v___x_4659_; uint8_t v_isShared_4660_; uint8_t v_isSharedCheck_4707_; 
v_a_4657_ = lean_ctor_get(v_x_4646_, 0);
v_isSharedCheck_4707_ = !lean_is_exclusive(v_x_4646_);
if (v_isSharedCheck_4707_ == 0)
{
v___x_4659_ = v_x_4646_;
v_isShared_4660_ = v_isSharedCheck_4707_;
goto v_resetjp_4658_;
}
else
{
lean_inc(v_a_4657_);
lean_dec(v_x_4646_);
v___x_4659_ = lean_box(0);
v_isShared_4660_ = v_isSharedCheck_4707_;
goto v_resetjp_4658_;
}
v_resetjp_4658_:
{
lean_object* v_ended_4661_; 
v_ended_4661_ = lean_ctor_get(v_a_4657_, 4);
lean_inc(v_ended_4661_);
if (lean_obj_tag(v_ended_4661_) == 0)
{
lean_object* v_pendingProducer_4662_; lean_object* v_pendingConsumer_4663_; lean_object* v_interestWaiter_4664_; lean_object* v_closedWaiter_4665_; lean_object* v_knownSize_4666_; lean_object* v_pendingIncomplete_4667_; uint8_t v_closeAfterProducer_4668_; lean_object* v___x_4670_; uint8_t v_isShared_4671_; uint8_t v_isSharedCheck_4704_; 
v_pendingProducer_4662_ = lean_ctor_get(v_a_4657_, 0);
v_pendingConsumer_4663_ = lean_ctor_get(v_a_4657_, 1);
v_interestWaiter_4664_ = lean_ctor_get(v_a_4657_, 2);
v_closedWaiter_4665_ = lean_ctor_get(v_a_4657_, 3);
v_knownSize_4666_ = lean_ctor_get(v_a_4657_, 5);
v_pendingIncomplete_4667_ = lean_ctor_get(v_a_4657_, 6);
v_closeAfterProducer_4668_ = lean_ctor_get_uint8(v_a_4657_, sizeof(void*)*7);
v_isSharedCheck_4704_ = !lean_is_exclusive(v_a_4657_);
if (v_isSharedCheck_4704_ == 0)
{
lean_object* v_unused_4705_; 
v_unused_4705_ = lean_ctor_get(v_a_4657_, 4);
lean_dec(v_unused_4705_);
v___x_4670_ = v_a_4657_;
v_isShared_4671_ = v_isSharedCheck_4704_;
goto v_resetjp_4669_;
}
else
{
lean_inc(v_pendingIncomplete_4667_);
lean_inc(v_knownSize_4666_);
lean_inc(v_closedWaiter_4665_);
lean_inc(v_interestWaiter_4664_);
lean_inc(v_pendingConsumer_4663_);
lean_inc(v_pendingProducer_4662_);
lean_dec(v_a_4657_);
v___x_4670_ = lean_box(0);
v_isShared_4671_ = v_isSharedCheck_4704_;
goto v_resetjp_4669_;
}
v_resetjp_4669_:
{
uint8_t v___x_4672_; 
v___x_4672_ = 0;
if (lean_obj_tag(v_pendingConsumer_4663_) == 1)
{
lean_object* v_val_4673_; lean_object* v___x_4675_; uint8_t v_isShared_4676_; uint8_t v_isSharedCheck_4693_; 
lean_del_object(v___x_4670_);
lean_dec_ref(v___f_4645_);
lean_dec(v_a_4644_);
v_val_4673_ = lean_ctor_get(v_pendingConsumer_4663_, 0);
v_isSharedCheck_4693_ = !lean_is_exclusive(v_pendingConsumer_4663_);
if (v_isSharedCheck_4693_ == 0)
{
v___x_4675_ = v_pendingConsumer_4663_;
v_isShared_4676_ = v_isSharedCheck_4693_;
goto v_resetjp_4674_;
}
else
{
lean_inc(v_val_4673_);
lean_dec(v_pendingConsumer_4663_);
v___x_4675_ = lean_box(0);
v_isShared_4676_ = v_isSharedCheck_4693_;
goto v_resetjp_4674_;
}
v_resetjp_4674_:
{
lean_object* v___f_4677_; lean_object* v___x_4678_; lean_object* v___x_4679_; lean_object* v___f_4680_; lean_object* v___x_4682_; 
v___f_4677_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__0));
v___x_4678_ = lean_box(v_closeAfterProducer_4668_);
v___x_4679_ = lean_box(v___x_4672_);
lean_inc_ref(v_chunk_4643_);
lean_inc(v___y_4642_);
v___f_4680_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__6___boxed), 13, 11);
lean_closure_set(v___f_4680_, 0, v_pendingProducer_4662_);
lean_closure_set(v___f_4680_, 1, v_interestWaiter_4664_);
lean_closure_set(v___f_4680_, 2, v_closedWaiter_4665_);
lean_closure_set(v___f_4680_, 3, v_ended_4661_);
lean_closure_set(v___f_4680_, 4, v_knownSize_4666_);
lean_closure_set(v___f_4680_, 5, v_pendingIncomplete_4667_);
lean_closure_set(v___f_4680_, 6, v___x_4678_);
lean_closure_set(v___f_4680_, 7, v___y_4642_);
lean_closure_set(v___f_4680_, 8, v_chunk_4643_);
lean_closure_set(v___f_4680_, 9, v___x_4679_);
lean_closure_set(v___f_4680_, 10, v___f_4677_);
if (v_isShared_4676_ == 0)
{
lean_ctor_set(v___x_4675_, 0, v_chunk_4643_);
v___x_4682_ = v___x_4675_;
goto v_reusejp_4681_;
}
else
{
lean_object* v_reuseFailAlloc_4692_; 
v_reuseFailAlloc_4692_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4692_, 0, v_chunk_4643_);
v___x_4682_ = v_reuseFailAlloc_4692_;
goto v_reusejp_4681_;
}
v_reusejp_4681_:
{
lean_object* v___x_4684_; 
if (v_isShared_4660_ == 0)
{
lean_ctor_set(v___x_4659_, 0, v___x_4682_);
v___x_4684_ = v___x_4659_;
goto v_reusejp_4683_;
}
else
{
lean_object* v_reuseFailAlloc_4691_; 
v_reuseFailAlloc_4691_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4691_, 0, v___x_4682_);
v___x_4684_ = v_reuseFailAlloc_4691_;
goto v_reusejp_4683_;
}
v_reusejp_4683_:
{
lean_object* v___x_4685_; uint8_t v___x_4686_; lean_object* v___x_4687_; lean_object* v___x_4688_; lean_object* v___x_4689_; lean_object* v___x_4690_; 
v___x_4685_ = lean_unsigned_to_nat(0u);
v___x_4686_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve(v_val_4673_, v___x_4684_);
lean_dec(v_val_4673_);
v___x_4687_ = lean_box(v___x_4686_);
v___x_4688_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4688_, 0, v___x_4687_);
v___x_4689_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4689_, 0, v___x_4688_);
v___x_4690_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4685_, v___x_4672_, v___x_4689_, v___f_4680_);
return v___x_4690_;
}
}
}
}
else
{
lean_del_object(v___x_4659_);
if (lean_obj_tag(v_pendingProducer_4662_) == 0)
{
lean_object* v___x_4694_; lean_object* v___x_4695_; lean_object* v___x_4697_; 
v___x_4694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4694_, 0, v_chunk_4643_);
lean_ctor_set(v___x_4694_, 1, v_a_4644_);
v___x_4695_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4695_, 0, v___x_4694_);
if (v_isShared_4671_ == 0)
{
lean_ctor_set(v___x_4670_, 0, v___x_4695_);
v___x_4697_ = v___x_4670_;
goto v_reusejp_4696_;
}
else
{
lean_object* v_reuseFailAlloc_4702_; 
v_reuseFailAlloc_4702_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_4702_, 0, v___x_4695_);
lean_ctor_set(v_reuseFailAlloc_4702_, 1, v_pendingConsumer_4663_);
lean_ctor_set(v_reuseFailAlloc_4702_, 2, v_interestWaiter_4664_);
lean_ctor_set(v_reuseFailAlloc_4702_, 3, v_closedWaiter_4665_);
lean_ctor_set(v_reuseFailAlloc_4702_, 4, v_ended_4661_);
lean_ctor_set(v_reuseFailAlloc_4702_, 5, v_knownSize_4666_);
lean_ctor_set(v_reuseFailAlloc_4702_, 6, v_pendingIncomplete_4667_);
lean_ctor_set_uint8(v_reuseFailAlloc_4702_, sizeof(void*)*7, v_closeAfterProducer_4668_);
v___x_4697_ = v_reuseFailAlloc_4702_;
goto v_reusejp_4696_;
}
v_reusejp_4696_:
{
lean_object* v___x_4698_; lean_object* v___x_4699_; lean_object* v___x_4700_; lean_object* v___x_4701_; 
v___x_4698_ = lean_unsigned_to_nat(0u);
v___x_4699_ = lean_st_ref_swap(v___y_4642_, v___x_4697_);
lean_dec(v___x_4699_);
v___x_4700_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_4701_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4698_, v___x_4672_, v___x_4700_, v___f_4645_);
return v___x_4701_;
}
}
else
{
lean_object* v___x_4703_; 
lean_dec_ref_known(v_pendingProducer_4662_, 1);
lean_del_object(v___x_4670_);
lean_dec(v_pendingIncomplete_4667_);
lean_dec(v_knownSize_4666_);
lean_dec(v_closedWaiter_4665_);
lean_dec(v_interestWaiter_4664_);
lean_dec(v_pendingConsumer_4663_);
lean_dec_ref(v___f_4645_);
lean_dec(v_a_4644_);
lean_dec_ref(v_chunk_4643_);
v___x_4703_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__5));
return v___x_4703_;
}
}
}
}
else
{
lean_object* v___x_4706_; 
lean_dec_ref_known(v_ended_4661_, 1);
lean_del_object(v___x_4659_);
lean_dec(v_a_4657_);
lean_dec_ref(v___f_4645_);
lean_dec(v_a_4644_);
lean_dec_ref(v_chunk_4643_);
v___x_4706_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___closed__8));
return v___x_4706_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___boxed(lean_object* v___y_4708_, lean_object* v_chunk_4709_, lean_object* v_a_4710_, lean_object* v___f_4711_, lean_object* v_x_4712_, lean_object* v___y_4713_){
_start:
{
lean_object* v_res_4714_; 
v_res_4714_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7(v___y_4708_, v_chunk_4709_, v_a_4710_, v___f_4711_, v_x_4712_);
lean_dec(v___y_4708_);
return v_res_4714_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__8(lean_object* v___y_4715_, lean_object* v___f_4716_, lean_object* v_x_4717_){
_start:
{
if (lean_obj_tag(v_x_4717_) == 0)
{
lean_object* v_a_4719_; lean_object* v___x_4721_; uint8_t v_isShared_4722_; uint8_t v_isSharedCheck_4727_; 
lean_dec_ref(v___f_4716_);
v_a_4719_ = lean_ctor_get(v_x_4717_, 0);
v_isSharedCheck_4727_ = !lean_is_exclusive(v_x_4717_);
if (v_isSharedCheck_4727_ == 0)
{
v___x_4721_ = v_x_4717_;
v_isShared_4722_ = v_isSharedCheck_4727_;
goto v_resetjp_4720_;
}
else
{
lean_inc(v_a_4719_);
lean_dec(v_x_4717_);
v___x_4721_ = lean_box(0);
v_isShared_4722_ = v_isSharedCheck_4727_;
goto v_resetjp_4720_;
}
v_resetjp_4720_:
{
lean_object* v___x_4724_; 
if (v_isShared_4722_ == 0)
{
v___x_4724_ = v___x_4721_;
goto v_reusejp_4723_;
}
else
{
lean_object* v_reuseFailAlloc_4726_; 
v_reuseFailAlloc_4726_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4726_, 0, v_a_4719_);
v___x_4724_ = v_reuseFailAlloc_4726_;
goto v_reusejp_4723_;
}
v_reusejp_4723_:
{
lean_object* v___x_4725_; 
v___x_4725_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4725_, 0, v___x_4724_);
return v___x_4725_;
}
}
}
else
{
lean_object* v___x_4729_; uint8_t v_isShared_4730_; uint8_t v_isSharedCheck_4739_; 
v_isSharedCheck_4739_ = !lean_is_exclusive(v_x_4717_);
if (v_isSharedCheck_4739_ == 0)
{
lean_object* v_unused_4740_; 
v_unused_4740_ = lean_ctor_get(v_x_4717_, 0);
lean_dec(v_unused_4740_);
v___x_4729_ = v_x_4717_;
v_isShared_4730_ = v_isSharedCheck_4739_;
goto v_resetjp_4728_;
}
else
{
lean_dec(v_x_4717_);
v___x_4729_ = lean_box(0);
v_isShared_4730_ = v_isSharedCheck_4739_;
goto v_resetjp_4728_;
}
v_resetjp_4728_:
{
lean_object* v___x_4731_; uint8_t v___x_4732_; lean_object* v___x_4733_; lean_object* v___x_4735_; 
v___x_4731_ = lean_unsigned_to_nat(0u);
v___x_4732_ = 0;
v___x_4733_ = lean_st_ref_get(v___y_4715_);
if (v_isShared_4730_ == 0)
{
lean_ctor_set(v___x_4729_, 0, v___x_4733_);
v___x_4735_ = v___x_4729_;
goto v_reusejp_4734_;
}
else
{
lean_object* v_reuseFailAlloc_4738_; 
v_reuseFailAlloc_4738_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4738_, 0, v___x_4733_);
v___x_4735_ = v_reuseFailAlloc_4738_;
goto v_reusejp_4734_;
}
v_reusejp_4734_:
{
lean_object* v___x_4736_; lean_object* v___x_4737_; 
v___x_4736_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4736_, 0, v___x_4735_);
v___x_4737_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4731_, v___x_4732_, v___x_4736_, v___f_4716_);
return v___x_4737_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__8___boxed(lean_object* v___y_4741_, lean_object* v___f_4742_, lean_object* v_x_4743_, lean_object* v___y_4744_){
_start:
{
lean_object* v_res_4745_; 
v_res_4745_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__8(v___y_4741_, v___f_4742_, v_x_4743_);
lean_dec(v___y_4741_);
return v_res_4745_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__9(lean_object* v_chunk_4746_, lean_object* v_a_4747_, lean_object* v___f_4748_, lean_object* v___y_4749_){
_start:
{
lean_object* v___f_4751_; lean_object* v___f_4752_; lean_object* v___x_4753_; uint8_t v___x_4754_; lean_object* v___x_4755_; lean_object* v___x_4756_; 
lean_inc_n(v___y_4749_, 2);
v___f_4751_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__7___boxed), 6, 4);
lean_closure_set(v___f_4751_, 0, v___y_4749_);
lean_closure_set(v___f_4751_, 1, v_chunk_4746_);
lean_closure_set(v___f_4751_, 2, v_a_4747_);
lean_closure_set(v___f_4751_, 3, v___f_4748_);
v___f_4752_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__8___boxed), 4, 2);
lean_closure_set(v___f_4752_, 0, v___y_4749_);
lean_closure_set(v___f_4752_, 1, v___f_4751_);
v___x_4753_ = lean_unsigned_to_nat(0u);
v___x_4754_ = 0;
v___x_4755_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_4749_);
v___x_4756_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4753_, v___x_4754_, v___x_4755_, v___f_4752_);
return v___x_4756_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__9___boxed(lean_object* v_chunk_4757_, lean_object* v_a_4758_, lean_object* v___f_4759_, lean_object* v___y_4760_, lean_object* v___y_4761_){
_start:
{
lean_object* v_res_4762_; 
v_res_4762_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__9(v_chunk_4757_, v_a_4758_, v___f_4759_, v___y_4760_);
lean_dec(v___y_4760_);
return v_res_4762_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__10(lean_object* v_a_4768_, lean_object* v___f_4769_, lean_object* v___f_4770_, lean_object* v_stream_4771_, lean_object* v_chunk_4772_, lean_object* v___f_4773_, lean_object* v_x_4774_){
_start:
{
if (lean_obj_tag(v_x_4774_) == 0)
{
lean_object* v_a_4776_; lean_object* v___x_4778_; uint8_t v_isShared_4779_; uint8_t v_isSharedCheck_4784_; 
lean_dec_ref(v___f_4773_);
lean_dec_ref(v_chunk_4772_);
lean_dec_ref(v_stream_4771_);
lean_dec_ref(v___f_4770_);
lean_dec_ref(v___f_4769_);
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
lean_object* v_a_4785_; 
v_a_4785_ = lean_ctor_get(v_x_4774_, 0);
lean_inc(v_a_4785_);
lean_dec_ref_known(v_x_4774_, 1);
if (lean_obj_tag(v_a_4785_) == 0)
{
lean_object* v_a_4786_; lean_object* v___x_4788_; uint8_t v_isShared_4789_; uint8_t v_isSharedCheck_4794_; 
lean_dec_ref(v___f_4773_);
lean_dec_ref(v_chunk_4772_);
lean_dec_ref(v_stream_4771_);
lean_dec_ref(v___f_4770_);
lean_dec_ref(v___f_4769_);
v_a_4786_ = lean_ctor_get(v_a_4785_, 0);
v_isSharedCheck_4794_ = !lean_is_exclusive(v_a_4785_);
if (v_isSharedCheck_4794_ == 0)
{
v___x_4788_ = v_a_4785_;
v_isShared_4789_ = v_isSharedCheck_4794_;
goto v_resetjp_4787_;
}
else
{
lean_inc(v_a_4786_);
lean_dec(v_a_4785_);
v___x_4788_ = lean_box(0);
v_isShared_4789_ = v_isSharedCheck_4794_;
goto v_resetjp_4787_;
}
v_resetjp_4787_:
{
lean_object* v___x_4791_; 
if (v_isShared_4789_ == 0)
{
v___x_4791_ = v___x_4788_;
goto v_reusejp_4790_;
}
else
{
lean_object* v_reuseFailAlloc_4793_; 
v_reuseFailAlloc_4793_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4793_, 0, v_a_4786_);
v___x_4791_ = v_reuseFailAlloc_4793_;
goto v_reusejp_4790_;
}
v_reusejp_4790_:
{
lean_object* v___x_4792_; 
v___x_4792_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4792_, 0, v___x_4791_);
return v___x_4792_;
}
}
}
else
{
lean_object* v_a_4795_; 
v_a_4795_ = lean_ctor_get(v_a_4785_, 0);
lean_inc(v_a_4795_);
lean_dec_ref_known(v_a_4785_, 1);
if (lean_obj_tag(v_a_4795_) == 0)
{
lean_object* v___x_4796_; lean_object* v___x_4797_; uint8_t v___x_4798_; uint8_t v___x_4799_; lean_object* v___x_4800_; lean_object* v___x_4801_; lean_object* v___x_4802_; 
lean_dec_ref(v___f_4773_);
lean_dec_ref(v_chunk_4772_);
lean_dec_ref(v_stream_4771_);
v___x_4796_ = lean_io_promise_result_opt(v_a_4768_);
v___x_4797_ = lean_unsigned_to_nat(0u);
v___x_4798_ = 0;
v___x_4799_ = 1;
v___x_4800_ = lean_task_map(v___f_4769_, v___x_4796_, v___x_4797_, v___x_4799_);
v___x_4801_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4801_, 0, v___x_4800_);
v___x_4802_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4797_, v___x_4798_, v___x_4801_, v___f_4770_);
return v___x_4802_;
}
else
{
lean_object* v_val_4803_; uint8_t v___x_4804_; 
lean_dec_ref(v___f_4770_);
lean_dec_ref(v___f_4769_);
v_val_4803_ = lean_ctor_get(v_a_4795_, 0);
lean_inc(v_val_4803_);
lean_dec_ref_known(v_a_4795_, 1);
v___x_4804_ = lean_unbox(v_val_4803_);
lean_dec(v_val_4803_);
if (v___x_4804_ == 0)
{
lean_object* v___x_4805_; 
lean_dec_ref(v___f_4773_);
v___x_4805_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27(v_stream_4771_, v_chunk_4772_);
return v___x_4805_;
}
else
{
lean_object* v___x_4806_; lean_object* v___x_4807_; 
lean_dec_ref(v_chunk_4772_);
lean_dec_ref(v_stream_4771_);
v___x_4806_ = lean_box(0);
v___x_4807_ = lean_apply_2(v___f_4773_, v___x_4806_, lean_box(0));
return v___x_4807_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__10___boxed(lean_object* v_a_4808_, lean_object* v___f_4809_, lean_object* v___f_4810_, lean_object* v_stream_4811_, lean_object* v_chunk_4812_, lean_object* v___f_4813_, lean_object* v_x_4814_, lean_object* v___y_4815_){
_start:
{
lean_object* v_res_4816_; 
v_res_4816_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__10(v_a_4808_, v___f_4809_, v___f_4810_, v_stream_4811_, v_chunk_4812_, v___f_4813_, v_x_4814_);
lean_dec(v_a_4808_);
return v_res_4816_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__11(lean_object* v_chunk_4817_, lean_object* v___f_4818_, lean_object* v___f_4819_, lean_object* v___f_4820_, lean_object* v_stream_4821_, lean_object* v___f_4822_, lean_object* v_x_4823_){
_start:
{
if (lean_obj_tag(v_x_4823_) == 0)
{
lean_object* v_a_4825_; lean_object* v___x_4827_; uint8_t v_isShared_4828_; uint8_t v_isSharedCheck_4833_; 
lean_dec_ref(v___f_4822_);
lean_dec_ref(v_stream_4821_);
lean_dec_ref(v___f_4820_);
lean_dec_ref(v___f_4819_);
lean_dec_ref(v___f_4818_);
lean_dec_ref(v_chunk_4817_);
v_a_4825_ = lean_ctor_get(v_x_4823_, 0);
v_isSharedCheck_4833_ = !lean_is_exclusive(v_x_4823_);
if (v_isSharedCheck_4833_ == 0)
{
v___x_4827_ = v_x_4823_;
v_isShared_4828_ = v_isSharedCheck_4833_;
goto v_resetjp_4826_;
}
else
{
lean_inc(v_a_4825_);
lean_dec(v_x_4823_);
v___x_4827_ = lean_box(0);
v_isShared_4828_ = v_isSharedCheck_4833_;
goto v_resetjp_4826_;
}
v_resetjp_4826_:
{
lean_object* v___x_4830_; 
if (v_isShared_4828_ == 0)
{
v___x_4830_ = v___x_4827_;
goto v_reusejp_4829_;
}
else
{
lean_object* v_reuseFailAlloc_4832_; 
v_reuseFailAlloc_4832_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4832_, 0, v_a_4825_);
v___x_4830_ = v_reuseFailAlloc_4832_;
goto v_reusejp_4829_;
}
v_reusejp_4829_:
{
lean_object* v___x_4831_; 
v___x_4831_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4831_, 0, v___x_4830_);
return v___x_4831_;
}
}
}
else
{
lean_object* v_a_4834_; lean_object* v___f_4835_; lean_object* v___f_4836_; lean_object* v___x_4837_; uint8_t v___x_4838_; lean_object* v___x_4839_; lean_object* v___x_4840_; 
v_a_4834_ = lean_ctor_get(v_x_4823_, 0);
lean_inc_n(v_a_4834_, 2);
lean_dec_ref_known(v_x_4823_, 1);
lean_inc_ref(v_chunk_4817_);
v___f_4835_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__9___boxed), 5, 3);
lean_closure_set(v___f_4835_, 0, v_chunk_4817_);
lean_closure_set(v___f_4835_, 1, v_a_4834_);
lean_closure_set(v___f_4835_, 2, v___f_4818_);
lean_inc_ref(v_stream_4821_);
v___f_4836_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__10___boxed), 8, 6);
lean_closure_set(v___f_4836_, 0, v_a_4834_);
lean_closure_set(v___f_4836_, 1, v___f_4819_);
lean_closure_set(v___f_4836_, 2, v___f_4820_);
lean_closure_set(v___f_4836_, 3, v_stream_4821_);
lean_closure_set(v___f_4836_, 4, v_chunk_4817_);
lean_closure_set(v___f_4836_, 5, v___f_4822_);
v___x_4837_ = lean_unsigned_to_nat(0u);
v___x_4838_ = 0;
v___x_4839_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_4821_, v___f_4835_);
v___x_4840_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4837_, v___x_4838_, v___x_4839_, v___f_4836_);
return v___x_4840_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__11___boxed(lean_object* v_chunk_4841_, lean_object* v___f_4842_, lean_object* v___f_4843_, lean_object* v___f_4844_, lean_object* v_stream_4845_, lean_object* v___f_4846_, lean_object* v_x_4847_, lean_object* v___y_4848_){
_start:
{
lean_object* v_res_4849_; 
v_res_4849_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__11(v_chunk_4841_, v___f_4842_, v___f_4843_, v___f_4844_, v_stream_4845_, v___f_4846_, v_x_4847_);
return v_res_4849_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27(lean_object* v_stream_4850_, lean_object* v_chunk_4851_){
_start:
{
lean_object* v___f_4853_; lean_object* v___f_4854_; lean_object* v___f_4855_; lean_object* v___f_4856_; lean_object* v___f_4857_; lean_object* v___x_4858_; uint8_t v___x_4859_; lean_object* v___x_4860_; lean_object* v___x_4861_; lean_object* v___x_4862_; lean_object* v___x_4863_; 
v___f_4853_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___closed__0));
v___f_4854_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___closed__1));
v___f_4855_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___closed__2));
v___f_4856_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___closed__3));
v___f_4857_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___lam__11___boxed), 8, 6);
lean_closure_set(v___f_4857_, 0, v_chunk_4851_);
lean_closure_set(v___f_4857_, 1, v___f_4853_);
lean_closure_set(v___f_4857_, 2, v___f_4856_);
lean_closure_set(v___f_4857_, 3, v___f_4855_);
lean_closure_set(v___f_4857_, 4, v_stream_4850_);
lean_closure_set(v___f_4857_, 5, v___f_4854_);
v___x_4858_ = lean_unsigned_to_nat(0u);
v___x_4859_ = 0;
v___x_4860_ = lean_io_promise_new();
v___x_4861_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4861_, 0, v___x_4860_);
v___x_4862_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4862_, 0, v___x_4861_);
v___x_4863_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4858_, v___x_4859_, v___x_4862_, v___f_4857_);
return v___x_4863_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27___boxed(lean_object* v_stream_4864_, lean_object* v_chunk_4865_, lean_object* v_a_4866_){
_start:
{
lean_object* v_res_4867_; 
v_res_4867_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27(v_stream_4864_, v_chunk_4865_);
return v_res_4867_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_send___lam__0(lean_object* v_stream_4868_, lean_object* v_x_4869_){
_start:
{
if (lean_obj_tag(v_x_4869_) == 0)
{
lean_object* v_a_4871_; lean_object* v___x_4873_; uint8_t v_isShared_4874_; uint8_t v_isSharedCheck_4879_; 
lean_dec_ref(v_stream_4868_);
v_a_4871_ = lean_ctor_get(v_x_4869_, 0);
v_isSharedCheck_4879_ = !lean_is_exclusive(v_x_4869_);
if (v_isSharedCheck_4879_ == 0)
{
v___x_4873_ = v_x_4869_;
v_isShared_4874_ = v_isSharedCheck_4879_;
goto v_resetjp_4872_;
}
else
{
lean_inc(v_a_4871_);
lean_dec(v_x_4869_);
v___x_4873_ = lean_box(0);
v_isShared_4874_ = v_isSharedCheck_4879_;
goto v_resetjp_4872_;
}
v_resetjp_4872_:
{
lean_object* v___x_4876_; 
if (v_isShared_4874_ == 0)
{
v___x_4876_ = v___x_4873_;
goto v_reusejp_4875_;
}
else
{
lean_object* v_reuseFailAlloc_4878_; 
v_reuseFailAlloc_4878_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4878_, 0, v_a_4871_);
v___x_4876_ = v_reuseFailAlloc_4878_;
goto v_reusejp_4875_;
}
v_reusejp_4875_:
{
lean_object* v___x_4877_; 
v___x_4877_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4877_, 0, v___x_4876_);
return v___x_4877_;
}
}
}
else
{
lean_object* v_a_4880_; 
v_a_4880_ = lean_ctor_get(v_x_4869_, 0);
lean_inc(v_a_4880_);
lean_dec_ref_known(v_x_4869_, 1);
if (lean_obj_tag(v_a_4880_) == 0)
{
lean_object* v_a_4881_; lean_object* v___x_4883_; uint8_t v_isShared_4884_; uint8_t v_isSharedCheck_4889_; 
lean_dec_ref(v_stream_4868_);
v_a_4881_ = lean_ctor_get(v_a_4880_, 0);
v_isSharedCheck_4889_ = !lean_is_exclusive(v_a_4880_);
if (v_isSharedCheck_4889_ == 0)
{
v___x_4883_ = v_a_4880_;
v_isShared_4884_ = v_isSharedCheck_4889_;
goto v_resetjp_4882_;
}
else
{
lean_inc(v_a_4881_);
lean_dec(v_a_4880_);
v___x_4883_ = lean_box(0);
v_isShared_4884_ = v_isSharedCheck_4889_;
goto v_resetjp_4882_;
}
v_resetjp_4882_:
{
lean_object* v___x_4886_; 
if (v_isShared_4884_ == 0)
{
v___x_4886_ = v___x_4883_;
goto v_reusejp_4885_;
}
else
{
lean_object* v_reuseFailAlloc_4888_; 
v_reuseFailAlloc_4888_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4888_, 0, v_a_4881_);
v___x_4886_ = v_reuseFailAlloc_4888_;
goto v_reusejp_4885_;
}
v_reusejp_4885_:
{
lean_object* v___x_4887_; 
v___x_4887_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4887_, 0, v___x_4886_);
return v___x_4887_;
}
}
}
else
{
lean_object* v_a_4890_; 
v_a_4890_ = lean_ctor_get(v_a_4880_, 0);
lean_inc(v_a_4890_);
lean_dec_ref_known(v_a_4880_, 1);
if (lean_obj_tag(v_a_4890_) == 0)
{
lean_object* v___x_4891_; 
lean_dec_ref(v_stream_4868_);
v___x_4891_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_4891_;
}
else
{
lean_object* v_val_4892_; lean_object* v_data_4893_; lean_object* v_extensions_4894_; uint8_t v___x_4895_; 
v_val_4892_ = lean_ctor_get(v_a_4890_, 0);
lean_inc(v_val_4892_);
lean_dec_ref_known(v_a_4890_, 1);
v_data_4893_ = lean_ctor_get(v_val_4892_, 0);
v_extensions_4894_ = lean_ctor_get(v_val_4892_, 1);
v___x_4895_ = l_ByteArray_isEmpty(v_data_4893_);
if (v___x_4895_ == 0)
{
lean_object* v___x_4896_; 
v___x_4896_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27(v_stream_4868_, v_val_4892_);
return v___x_4896_;
}
else
{
lean_object* v___x_4897_; lean_object* v___x_4898_; uint8_t v___x_4899_; 
v___x_4897_ = lean_array_get_size(v_extensions_4894_);
v___x_4898_ = lean_unsigned_to_nat(0u);
v___x_4899_ = lean_nat_dec_eq(v___x_4897_, v___x_4898_);
if (v___x_4899_ == 0)
{
lean_object* v___x_4900_; 
v___x_4900_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_send_x27(v_stream_4868_, v_val_4892_);
return v___x_4900_;
}
else
{
lean_object* v___x_4901_; 
lean_dec(v_val_4892_);
lean_dec_ref(v_stream_4868_);
v___x_4901_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_4901_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_send___lam__0___boxed(lean_object* v_stream_4902_, lean_object* v_x_4903_, lean_object* v___y_4904_){
_start:
{
lean_object* v_res_4905_; 
v_res_4905_ = l_Std_Http_Body_Stream_send___lam__0(v_stream_4902_, v_x_4903_);
return v_res_4905_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_send(lean_object* v_stream_4906_, lean_object* v_chunk_4907_, uint8_t v_incomplete_4908_){
_start:
{
lean_object* v___f_4910_; lean_object* v___x_4911_; uint8_t v___x_4912_; lean_object* v___x_4913_; lean_object* v___x_4914_; lean_object* v___x_4915_; lean_object* v___x_4916_; 
lean_inc_ref(v_stream_4906_);
v___f_4910_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_send___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4910_, 0, v_stream_4906_);
v___x_4911_ = lean_unsigned_to_nat(0u);
v___x_4912_ = 0;
v___x_4913_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend(v_stream_4906_, v_chunk_4907_, v_incomplete_4908_);
v___x_4914_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4914_, 0, v___x_4913_);
v___x_4915_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4915_, 0, v___x_4914_);
v___x_4916_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4911_, v___x_4912_, v___x_4915_, v___f_4910_);
return v___x_4916_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_send___boxed(lean_object* v_stream_4917_, lean_object* v_chunk_4918_, lean_object* v_incomplete_4919_, lean_object* v_a_4920_){
_start:
{
uint8_t v_incomplete_boxed_4921_; lean_object* v_res_4922_; 
v_incomplete_boxed_4921_ = lean_unbox(v_incomplete_4919_);
v_res_4922_ = l_Std_Http_Body_Stream_send(v_stream_4917_, v_chunk_4918_, v_incomplete_boxed_4921_);
return v_res_4922_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__0(lean_object* v_x_4927_){
_start:
{
if (lean_obj_tag(v_x_4927_) == 0)
{
lean_object* v_a_4929_; lean_object* v___x_4931_; uint8_t v_isShared_4932_; uint8_t v_isSharedCheck_4937_; 
v_a_4929_ = lean_ctor_get(v_x_4927_, 0);
v_isSharedCheck_4937_ = !lean_is_exclusive(v_x_4927_);
if (v_isSharedCheck_4937_ == 0)
{
v___x_4931_ = v_x_4927_;
v_isShared_4932_ = v_isSharedCheck_4937_;
goto v_resetjp_4930_;
}
else
{
lean_inc(v_a_4929_);
lean_dec(v_x_4927_);
v___x_4931_ = lean_box(0);
v_isShared_4932_ = v_isSharedCheck_4937_;
goto v_resetjp_4930_;
}
v_resetjp_4930_:
{
lean_object* v___x_4934_; 
if (v_isShared_4932_ == 0)
{
v___x_4934_ = v___x_4931_;
goto v_reusejp_4933_;
}
else
{
lean_object* v_reuseFailAlloc_4936_; 
v_reuseFailAlloc_4936_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4936_, 0, v_a_4929_);
v___x_4934_ = v_reuseFailAlloc_4936_;
goto v_reusejp_4933_;
}
v_reusejp_4933_:
{
lean_object* v___x_4935_; 
v___x_4935_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4935_, 0, v___x_4934_);
return v___x_4935_;
}
}
}
else
{
lean_object* v___x_4938_; 
lean_dec_ref_known(v_x_4927_, 1);
v___x_4938_ = ((lean_object*)(l_Std_Http_Body_Stream_offer___lam__0___closed__1));
return v___x_4938_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__0___boxed(lean_object* v_x_4939_, lean_object* v___y_4940_){
_start:
{
lean_object* v_res_4941_; 
v_res_4941_ = l_Std_Http_Body_Stream_offer___lam__0(v_x_4939_);
return v_res_4941_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__1(lean_object* v_____r_4942_, lean_object* v___y_4943_){
_start:
{
lean_object* v___x_4945_; 
v___x_4945_ = ((lean_object*)(l_Std_Http_Body_Stream_offer___lam__0___closed__1));
return v___x_4945_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__1___boxed(lean_object* v_____r_4946_, lean_object* v___y_4947_, lean_object* v___y_4948_){
_start:
{
lean_object* v_res_4949_; 
v_res_4949_ = l_Std_Http_Body_Stream_offer___lam__1(v_____r_4946_, v___y_4947_);
lean_dec(v___y_4947_);
return v_res_4949_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__3(lean_object* v_x_4950_){
_start:
{
if (lean_obj_tag(v_x_4950_) == 0)
{
lean_object* v_a_4952_; lean_object* v___x_4954_; uint8_t v_isShared_4955_; uint8_t v_isSharedCheck_4960_; 
v_a_4952_ = lean_ctor_get(v_x_4950_, 0);
v_isSharedCheck_4960_ = !lean_is_exclusive(v_x_4950_);
if (v_isSharedCheck_4960_ == 0)
{
v___x_4954_ = v_x_4950_;
v_isShared_4955_ = v_isSharedCheck_4960_;
goto v_resetjp_4953_;
}
else
{
lean_inc(v_a_4952_);
lean_dec(v_x_4950_);
v___x_4954_ = lean_box(0);
v_isShared_4955_ = v_isSharedCheck_4960_;
goto v_resetjp_4953_;
}
v_resetjp_4953_:
{
lean_object* v___x_4957_; 
if (v_isShared_4955_ == 0)
{
v___x_4957_ = v___x_4954_;
goto v_reusejp_4956_;
}
else
{
lean_object* v_reuseFailAlloc_4959_; 
v_reuseFailAlloc_4959_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4959_, 0, v_a_4952_);
v___x_4957_ = v_reuseFailAlloc_4959_;
goto v_reusejp_4956_;
}
v_reusejp_4956_:
{
lean_object* v___x_4958_; 
v___x_4958_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4958_, 0, v___x_4957_);
return v___x_4958_;
}
}
}
else
{
lean_object* v_a_4961_; lean_object* v___x_4963_; uint8_t v_isShared_4964_; uint8_t v_isSharedCheck_4977_; 
v_a_4961_ = lean_ctor_get(v_x_4950_, 0);
v_isSharedCheck_4977_ = !lean_is_exclusive(v_x_4950_);
if (v_isSharedCheck_4977_ == 0)
{
v___x_4963_ = v_x_4950_;
v_isShared_4964_ = v_isSharedCheck_4977_;
goto v_resetjp_4962_;
}
else
{
lean_inc(v_a_4961_);
lean_dec(v_x_4950_);
v___x_4963_ = lean_box(0);
v_isShared_4964_ = v_isSharedCheck_4977_;
goto v_resetjp_4962_;
}
v_resetjp_4962_:
{
if (lean_obj_tag(v_a_4961_) == 1)
{
lean_object* v_val_4965_; lean_object* v___x_4967_; uint8_t v_isShared_4968_; uint8_t v_isSharedCheck_4975_; 
v_val_4965_ = lean_ctor_get(v_a_4961_, 0);
v_isSharedCheck_4975_ = !lean_is_exclusive(v_a_4961_);
if (v_isSharedCheck_4975_ == 0)
{
v___x_4967_ = v_a_4961_;
v_isShared_4968_ = v_isSharedCheck_4975_;
goto v_resetjp_4966_;
}
else
{
lean_inc(v_val_4965_);
lean_dec(v_a_4961_);
v___x_4967_ = lean_box(0);
v_isShared_4968_ = v_isSharedCheck_4975_;
goto v_resetjp_4966_;
}
v_resetjp_4966_:
{
lean_object* v___x_4970_; 
if (v_isShared_4964_ == 0)
{
lean_ctor_set_tag(v___x_4963_, 0);
lean_ctor_set(v___x_4963_, 0, v_val_4965_);
v___x_4970_ = v___x_4963_;
goto v_reusejp_4969_;
}
else
{
lean_object* v_reuseFailAlloc_4974_; 
v_reuseFailAlloc_4974_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4974_, 0, v_val_4965_);
v___x_4970_ = v_reuseFailAlloc_4974_;
goto v_reusejp_4969_;
}
v_reusejp_4969_:
{
lean_object* v___x_4972_; 
if (v_isShared_4968_ == 0)
{
lean_ctor_set_tag(v___x_4967_, 0);
lean_ctor_set(v___x_4967_, 0, v___x_4970_);
v___x_4972_ = v___x_4967_;
goto v_reusejp_4971_;
}
else
{
lean_object* v_reuseFailAlloc_4973_; 
v_reuseFailAlloc_4973_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4973_, 0, v___x_4970_);
v___x_4972_ = v_reuseFailAlloc_4973_;
goto v_reusejp_4971_;
}
v_reusejp_4971_:
{
return v___x_4972_;
}
}
}
}
else
{
lean_object* v___x_4976_; 
lean_del_object(v___x_4963_);
lean_dec(v_a_4961_);
v___x_4976_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_4976_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__3___boxed(lean_object* v_x_4978_, lean_object* v___y_4979_){
_start:
{
lean_object* v_res_4980_; 
v_res_4980_ = l_Std_Http_Body_Stream_offer___lam__3(v_x_4978_);
return v_res_4980_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__2(lean_object* v___f_4981_, lean_object* v___y_4982_, lean_object* v_x_4983_){
_start:
{
if (lean_obj_tag(v_x_4983_) == 0)
{
lean_object* v_a_4985_; lean_object* v___x_4987_; uint8_t v_isShared_4988_; uint8_t v_isSharedCheck_4993_; 
lean_dec_ref(v___f_4981_);
v_a_4985_ = lean_ctor_get(v_x_4983_, 0);
v_isSharedCheck_4993_ = !lean_is_exclusive(v_x_4983_);
if (v_isSharedCheck_4993_ == 0)
{
v___x_4987_ = v_x_4983_;
v_isShared_4988_ = v_isSharedCheck_4993_;
goto v_resetjp_4986_;
}
else
{
lean_inc(v_a_4985_);
lean_dec(v_x_4983_);
v___x_4987_ = lean_box(0);
v_isShared_4988_ = v_isSharedCheck_4993_;
goto v_resetjp_4986_;
}
v_resetjp_4986_:
{
lean_object* v___x_4990_; 
if (v_isShared_4988_ == 0)
{
v___x_4990_ = v___x_4987_;
goto v_reusejp_4989_;
}
else
{
lean_object* v_reuseFailAlloc_4992_; 
v_reuseFailAlloc_4992_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4992_, 0, v_a_4985_);
v___x_4990_ = v_reuseFailAlloc_4992_;
goto v_reusejp_4989_;
}
v_reusejp_4989_:
{
lean_object* v___x_4991_; 
v___x_4991_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4991_, 0, v___x_4990_);
return v___x_4991_;
}
}
}
else
{
lean_object* v_a_4994_; lean_object* v___x_4995_; 
v_a_4994_ = lean_ctor_get(v_x_4983_, 0);
lean_inc(v_a_4994_);
lean_dec_ref_known(v_x_4983_, 1);
lean_inc(v___y_4982_);
v___x_4995_ = lean_apply_3(v___f_4981_, v_a_4994_, v___y_4982_, lean_box(0));
return v___x_4995_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__2___boxed(lean_object* v___f_4996_, lean_object* v___y_4997_, lean_object* v_x_4998_, lean_object* v___y_4999_){
_start:
{
lean_object* v_res_5000_; 
v_res_5000_ = l_Std_Http_Body_Stream_offer___lam__2(v___f_4996_, v___y_4997_, v_x_4998_);
lean_dec(v___y_4997_);
return v_res_5000_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__5(lean_object* v_toSend_5007_, lean_object* v_a_5008_, uint8_t v_closeAfter_5009_, lean_object* v___y_5010_, uint8_t v___y_5011_, lean_object* v___f_5012_, lean_object* v_x_5013_){
_start:
{
if (lean_obj_tag(v_x_5013_) == 0)
{
lean_object* v_a_5015_; lean_object* v___x_5017_; uint8_t v_isShared_5018_; uint8_t v_isSharedCheck_5023_; 
lean_dec_ref(v___f_5012_);
lean_dec(v_a_5008_);
lean_dec_ref(v_toSend_5007_);
v_a_5015_ = lean_ctor_get(v_x_5013_, 0);
v_isSharedCheck_5023_ = !lean_is_exclusive(v_x_5013_);
if (v_isSharedCheck_5023_ == 0)
{
v___x_5017_ = v_x_5013_;
v_isShared_5018_ = v_isSharedCheck_5023_;
goto v_resetjp_5016_;
}
else
{
lean_inc(v_a_5015_);
lean_dec(v_x_5013_);
v___x_5017_ = lean_box(0);
v_isShared_5018_ = v_isSharedCheck_5023_;
goto v_resetjp_5016_;
}
v_resetjp_5016_:
{
lean_object* v___x_5020_; 
if (v_isShared_5018_ == 0)
{
v___x_5020_ = v___x_5017_;
goto v_reusejp_5019_;
}
else
{
lean_object* v_reuseFailAlloc_5022_; 
v_reuseFailAlloc_5022_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5022_, 0, v_a_5015_);
v___x_5020_ = v_reuseFailAlloc_5022_;
goto v_reusejp_5019_;
}
v_reusejp_5019_:
{
lean_object* v___x_5021_; 
v___x_5021_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5021_, 0, v___x_5020_);
return v___x_5021_;
}
}
}
else
{
lean_object* v_a_5024_; lean_object* v_pendingProducer_5025_; 
v_a_5024_ = lean_ctor_get(v_x_5013_, 0);
lean_inc(v_a_5024_);
lean_dec_ref_known(v_x_5013_, 1);
v_pendingProducer_5025_ = lean_ctor_get(v_a_5024_, 0);
if (lean_obj_tag(v_pendingProducer_5025_) == 0)
{
lean_object* v_pendingConsumer_5026_; lean_object* v_interestWaiter_5027_; lean_object* v_closedWaiter_5028_; lean_object* v_ended_5029_; lean_object* v_knownSize_5030_; lean_object* v_pendingIncomplete_5031_; lean_object* v___x_5033_; uint8_t v_isShared_5034_; uint8_t v_isSharedCheck_5044_; 
v_pendingConsumer_5026_ = lean_ctor_get(v_a_5024_, 1);
v_interestWaiter_5027_ = lean_ctor_get(v_a_5024_, 2);
v_closedWaiter_5028_ = lean_ctor_get(v_a_5024_, 3);
v_ended_5029_ = lean_ctor_get(v_a_5024_, 4);
v_knownSize_5030_ = lean_ctor_get(v_a_5024_, 5);
v_pendingIncomplete_5031_ = lean_ctor_get(v_a_5024_, 6);
v_isSharedCheck_5044_ = !lean_is_exclusive(v_a_5024_);
if (v_isSharedCheck_5044_ == 0)
{
lean_object* v_unused_5045_; 
v_unused_5045_ = lean_ctor_get(v_a_5024_, 0);
lean_dec(v_unused_5045_);
v___x_5033_ = v_a_5024_;
v_isShared_5034_ = v_isSharedCheck_5044_;
goto v_resetjp_5032_;
}
else
{
lean_inc(v_pendingIncomplete_5031_);
lean_inc(v_knownSize_5030_);
lean_inc(v_ended_5029_);
lean_inc(v_closedWaiter_5028_);
lean_inc(v_interestWaiter_5027_);
lean_inc(v_pendingConsumer_5026_);
lean_dec(v_a_5024_);
v___x_5033_ = lean_box(0);
v_isShared_5034_ = v_isSharedCheck_5044_;
goto v_resetjp_5032_;
}
v_resetjp_5032_:
{
lean_object* v___x_5035_; lean_object* v___x_5036_; lean_object* v___x_5038_; 
v___x_5035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5035_, 0, v_toSend_5007_);
lean_ctor_set(v___x_5035_, 1, v_a_5008_);
v___x_5036_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5036_, 0, v___x_5035_);
if (v_isShared_5034_ == 0)
{
lean_ctor_set(v___x_5033_, 0, v___x_5036_);
v___x_5038_ = v___x_5033_;
goto v_reusejp_5037_;
}
else
{
lean_object* v_reuseFailAlloc_5043_; 
v_reuseFailAlloc_5043_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_5043_, 0, v___x_5036_);
lean_ctor_set(v_reuseFailAlloc_5043_, 1, v_pendingConsumer_5026_);
lean_ctor_set(v_reuseFailAlloc_5043_, 2, v_interestWaiter_5027_);
lean_ctor_set(v_reuseFailAlloc_5043_, 3, v_closedWaiter_5028_);
lean_ctor_set(v_reuseFailAlloc_5043_, 4, v_ended_5029_);
lean_ctor_set(v_reuseFailAlloc_5043_, 5, v_knownSize_5030_);
lean_ctor_set(v_reuseFailAlloc_5043_, 6, v_pendingIncomplete_5031_);
v___x_5038_ = v_reuseFailAlloc_5043_;
goto v_reusejp_5037_;
}
v_reusejp_5037_:
{
lean_object* v___x_5039_; lean_object* v___x_5040_; lean_object* v___x_5041_; lean_object* v___x_5042_; 
lean_ctor_set_uint8(v___x_5038_, sizeof(void*)*7, v_closeAfter_5009_);
v___x_5039_ = lean_unsigned_to_nat(0u);
v___x_5040_ = lean_st_ref_swap(v___y_5010_, v___x_5038_);
lean_dec(v___x_5040_);
v___x_5041_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_5042_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5039_, v___y_5011_, v___x_5041_, v___f_5012_);
return v___x_5042_;
}
}
}
else
{
lean_object* v___x_5046_; 
lean_dec(v_a_5024_);
lean_dec_ref(v___f_5012_);
lean_dec(v_a_5008_);
lean_dec_ref(v_toSend_5007_);
v___x_5046_ = ((lean_object*)(l_Std_Http_Body_Stream_offer___lam__5___closed__2));
return v___x_5046_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__5___boxed(lean_object* v_toSend_5047_, lean_object* v_a_5048_, lean_object* v_closeAfter_5049_, lean_object* v___y_5050_, lean_object* v___y_5051_, lean_object* v___f_5052_, lean_object* v_x_5053_, lean_object* v___y_5054_){
_start:
{
uint8_t v_closeAfter_boxed_5055_; uint8_t v___y_8600__boxed_5056_; lean_object* v_res_5057_; 
v_closeAfter_boxed_5055_ = lean_unbox(v_closeAfter_5049_);
v___y_8600__boxed_5056_ = lean_unbox(v___y_5051_);
v_res_5057_ = l_Std_Http_Body_Stream_offer___lam__5(v_toSend_5047_, v_a_5048_, v_closeAfter_boxed_5055_, v___y_5050_, v___y_8600__boxed_5056_, v___f_5052_, v_x_5053_);
lean_dec(v___y_5050_);
return v_res_5057_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__4(lean_object* v_toSend_5058_, lean_object* v_a_5059_, uint8_t v_closeAfter_5060_, uint8_t v___y_5061_, lean_object* v___f_5062_, lean_object* v_____r_5063_, lean_object* v___y_5064_){
_start:
{
lean_object* v___x_5066_; lean_object* v___x_5067_; lean_object* v___f_5068_; lean_object* v___x_5069_; lean_object* v___x_5070_; lean_object* v___x_5071_; lean_object* v___x_5072_; lean_object* v___x_5073_; 
v___x_5066_ = lean_box(v_closeAfter_5060_);
v___x_5067_ = lean_box(v___y_5061_);
lean_inc(v___y_5064_);
v___f_5068_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__5___boxed), 8, 6);
lean_closure_set(v___f_5068_, 0, v_toSend_5058_);
lean_closure_set(v___f_5068_, 1, v_a_5059_);
lean_closure_set(v___f_5068_, 2, v___x_5066_);
lean_closure_set(v___f_5068_, 3, v___y_5064_);
lean_closure_set(v___f_5068_, 4, v___x_5067_);
lean_closure_set(v___f_5068_, 5, v___f_5062_);
v___x_5069_ = lean_unsigned_to_nat(0u);
v___x_5070_ = lean_st_ref_get(v___y_5064_);
v___x_5071_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5071_, 0, v___x_5070_);
v___x_5072_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5072_, 0, v___x_5071_);
v___x_5073_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5069_, v___y_5061_, v___x_5072_, v___f_5068_);
return v___x_5073_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__4___boxed(lean_object* v_toSend_5074_, lean_object* v_a_5075_, lean_object* v_closeAfter_5076_, lean_object* v___y_5077_, lean_object* v___f_5078_, lean_object* v_____r_5079_, lean_object* v___y_5080_, lean_object* v___y_5081_){
_start:
{
uint8_t v_closeAfter_boxed_5082_; uint8_t v___y_8674__boxed_5083_; lean_object* v_res_5084_; 
v_closeAfter_boxed_5082_ = lean_unbox(v_closeAfter_5076_);
v___y_8674__boxed_5083_ = lean_unbox(v___y_5077_);
v_res_5084_ = l_Std_Http_Body_Stream_offer___lam__4(v_toSend_5074_, v_a_5075_, v_closeAfter_boxed_5082_, v___y_8674__boxed_5083_, v___f_5078_, v_____r_5079_, v___y_5080_);
lean_dec(v___y_5080_);
return v_res_5084_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__6(uint8_t v_closeAfter_5085_, lean_object* v___f_5086_, lean_object* v___y_5087_, uint8_t v___y_5088_, lean_object* v___f_5089_, lean_object* v_x_5090_){
_start:
{
if (lean_obj_tag(v_x_5090_) == 0)
{
lean_object* v_a_5092_; lean_object* v___x_5094_; uint8_t v_isShared_5095_; uint8_t v_isSharedCheck_5100_; 
lean_dec_ref(v___f_5089_);
lean_dec_ref(v___f_5086_);
v_a_5092_ = lean_ctor_get(v_x_5090_, 0);
v_isSharedCheck_5100_ = !lean_is_exclusive(v_x_5090_);
if (v_isSharedCheck_5100_ == 0)
{
v___x_5094_ = v_x_5090_;
v_isShared_5095_ = v_isSharedCheck_5100_;
goto v_resetjp_5093_;
}
else
{
lean_inc(v_a_5092_);
lean_dec(v_x_5090_);
v___x_5094_ = lean_box(0);
v_isShared_5095_ = v_isSharedCheck_5100_;
goto v_resetjp_5093_;
}
v_resetjp_5093_:
{
lean_object* v___x_5097_; 
if (v_isShared_5095_ == 0)
{
v___x_5097_ = v___x_5094_;
goto v_reusejp_5096_;
}
else
{
lean_object* v_reuseFailAlloc_5099_; 
v_reuseFailAlloc_5099_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5099_, 0, v_a_5092_);
v___x_5097_ = v_reuseFailAlloc_5099_;
goto v_reusejp_5096_;
}
v_reusejp_5096_:
{
lean_object* v___x_5098_; 
v___x_5098_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5098_, 0, v___x_5097_);
return v___x_5098_;
}
}
}
else
{
lean_dec_ref_known(v_x_5090_, 1);
if (v_closeAfter_5085_ == 0)
{
lean_object* v___x_5101_; lean_object* v___x_5102_; 
lean_dec_ref(v___f_5089_);
v___x_5101_ = lean_box(0);
lean_inc(v___y_5087_);
v___x_5102_ = lean_apply_3(v___f_5086_, v___x_5101_, v___y_5087_, lean_box(0));
return v___x_5102_;
}
else
{
lean_object* v___x_5103_; lean_object* v___x_5104_; lean_object* v___x_5105_; lean_object* v___x_5106_; 
lean_dec_ref(v___f_5086_);
v___x_5103_ = lean_box(0);
v___x_5104_ = lean_unsigned_to_nat(0u);
v___x_5105_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3(v___x_5103_, v___y_5087_);
v___x_5106_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5104_, v___y_5088_, v___x_5105_, v___f_5089_);
return v___x_5106_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__6___boxed(lean_object* v_closeAfter_5107_, lean_object* v___f_5108_, lean_object* v___y_5109_, lean_object* v___y_5110_, lean_object* v___f_5111_, lean_object* v_x_5112_, lean_object* v___y_5113_){
_start:
{
uint8_t v_closeAfter_boxed_5114_; uint8_t v___y_8709__boxed_5115_; lean_object* v_res_5116_; 
v_closeAfter_boxed_5114_ = lean_unbox(v_closeAfter_5107_);
v___y_8709__boxed_5115_ = lean_unbox(v___y_5110_);
v_res_5116_ = l_Std_Http_Body_Stream_offer___lam__6(v_closeAfter_boxed_5114_, v___f_5108_, v___y_5109_, v___y_8709__boxed_5115_, v___f_5111_, v_x_5112_);
lean_dec(v___y_5109_);
return v_res_5116_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__7(lean_object* v___f_5117_, lean_object* v___y_5118_, lean_object* v_toSend_5119_, uint8_t v___y_5120_, lean_object* v___f_5121_, lean_object* v_x_5122_){
_start:
{
if (lean_obj_tag(v_x_5122_) == 0)
{
lean_object* v_a_5124_; lean_object* v___x_5126_; uint8_t v_isShared_5127_; uint8_t v_isSharedCheck_5132_; 
lean_dec_ref(v___f_5121_);
lean_dec_ref(v___f_5117_);
v_a_5124_ = lean_ctor_get(v_x_5122_, 0);
v_isSharedCheck_5132_ = !lean_is_exclusive(v_x_5122_);
if (v_isSharedCheck_5132_ == 0)
{
v___x_5126_ = v_x_5122_;
v_isShared_5127_ = v_isSharedCheck_5132_;
goto v_resetjp_5125_;
}
else
{
lean_inc(v_a_5124_);
lean_dec(v_x_5122_);
v___x_5126_ = lean_box(0);
v_isShared_5127_ = v_isSharedCheck_5132_;
goto v_resetjp_5125_;
}
v_resetjp_5125_:
{
lean_object* v___x_5129_; 
if (v_isShared_5127_ == 0)
{
v___x_5129_ = v___x_5126_;
goto v_reusejp_5128_;
}
else
{
lean_object* v_reuseFailAlloc_5131_; 
v_reuseFailAlloc_5131_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5131_, 0, v_a_5124_);
v___x_5129_ = v_reuseFailAlloc_5131_;
goto v_reusejp_5128_;
}
v_reusejp_5128_:
{
lean_object* v___x_5130_; 
v___x_5130_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5130_, 0, v___x_5129_);
return v___x_5130_;
}
}
}
else
{
lean_object* v_a_5133_; uint8_t v___x_5134_; 
v_a_5133_ = lean_ctor_get(v_x_5122_, 0);
lean_inc(v_a_5133_);
lean_dec_ref_known(v_x_5122_, 1);
v___x_5134_ = lean_unbox(v_a_5133_);
lean_dec(v_a_5133_);
if (v___x_5134_ == 0)
{
lean_object* v___x_5135_; lean_object* v___x_5136_; 
lean_dec_ref(v___f_5121_);
v___x_5135_ = lean_box(0);
lean_inc(v___y_5118_);
v___x_5136_ = lean_apply_3(v___f_5117_, v___x_5135_, v___y_5118_, lean_box(0));
return v___x_5136_;
}
else
{
lean_object* v___x_5137_; lean_object* v___x_5138_; lean_object* v_pendingProducer_5139_; lean_object* v_pendingConsumer_5140_; lean_object* v_interestWaiter_5141_; lean_object* v_closedWaiter_5142_; lean_object* v_ended_5143_; lean_object* v_knownSize_5144_; lean_object* v_pendingIncomplete_5145_; uint8_t v_closeAfterProducer_5146_; lean_object* v___x_5148_; uint8_t v_isShared_5149_; uint8_t v_isSharedCheck_5157_; 
lean_dec_ref(v___f_5117_);
v___x_5137_ = lean_unsigned_to_nat(0u);
v___x_5138_ = lean_st_ref_take(v___y_5118_);
v_pendingProducer_5139_ = lean_ctor_get(v___x_5138_, 0);
v_pendingConsumer_5140_ = lean_ctor_get(v___x_5138_, 1);
v_interestWaiter_5141_ = lean_ctor_get(v___x_5138_, 2);
v_closedWaiter_5142_ = lean_ctor_get(v___x_5138_, 3);
v_ended_5143_ = lean_ctor_get(v___x_5138_, 4);
v_knownSize_5144_ = lean_ctor_get(v___x_5138_, 5);
v_pendingIncomplete_5145_ = lean_ctor_get(v___x_5138_, 6);
v_closeAfterProducer_5146_ = lean_ctor_get_uint8(v___x_5138_, sizeof(void*)*7);
v_isSharedCheck_5157_ = !lean_is_exclusive(v___x_5138_);
if (v_isSharedCheck_5157_ == 0)
{
v___x_5148_ = v___x_5138_;
v_isShared_5149_ = v_isSharedCheck_5157_;
goto v_resetjp_5147_;
}
else
{
lean_inc(v_pendingIncomplete_5145_);
lean_inc(v_knownSize_5144_);
lean_inc(v_ended_5143_);
lean_inc(v_closedWaiter_5142_);
lean_inc(v_interestWaiter_5141_);
lean_inc(v_pendingConsumer_5140_);
lean_inc(v_pendingProducer_5139_);
lean_dec(v___x_5138_);
v___x_5148_ = lean_box(0);
v_isShared_5149_ = v_isSharedCheck_5157_;
goto v_resetjp_5147_;
}
v_resetjp_5147_:
{
lean_object* v___x_5150_; lean_object* v___x_5152_; 
v___x_5150_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize(v_knownSize_5144_, v_toSend_5119_);
if (v_isShared_5149_ == 0)
{
lean_ctor_set(v___x_5148_, 5, v___x_5150_);
v___x_5152_ = v___x_5148_;
goto v_reusejp_5151_;
}
else
{
lean_object* v_reuseFailAlloc_5156_; 
v_reuseFailAlloc_5156_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_5156_, 0, v_pendingProducer_5139_);
lean_ctor_set(v_reuseFailAlloc_5156_, 1, v_pendingConsumer_5140_);
lean_ctor_set(v_reuseFailAlloc_5156_, 2, v_interestWaiter_5141_);
lean_ctor_set(v_reuseFailAlloc_5156_, 3, v_closedWaiter_5142_);
lean_ctor_set(v_reuseFailAlloc_5156_, 4, v_ended_5143_);
lean_ctor_set(v_reuseFailAlloc_5156_, 5, v___x_5150_);
lean_ctor_set(v_reuseFailAlloc_5156_, 6, v_pendingIncomplete_5145_);
lean_ctor_set_uint8(v_reuseFailAlloc_5156_, sizeof(void*)*7, v_closeAfterProducer_5146_);
v___x_5152_ = v_reuseFailAlloc_5156_;
goto v_reusejp_5151_;
}
v_reusejp_5151_:
{
lean_object* v___x_5153_; lean_object* v___x_5154_; lean_object* v___x_5155_; 
v___x_5153_ = lean_st_ref_put(v___y_5118_, v___x_5152_);
v___x_5154_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_5155_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5137_, v___y_5120_, v___x_5154_, v___f_5121_);
return v___x_5155_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__7___boxed(lean_object* v___f_5158_, lean_object* v___y_5159_, lean_object* v_toSend_5160_, lean_object* v___y_5161_, lean_object* v___f_5162_, lean_object* v_x_5163_, lean_object* v___y_5164_){
_start:
{
uint8_t v___y_8761__boxed_5165_; lean_object* v_res_5166_; 
v___y_8761__boxed_5165_ = lean_unbox(v___y_5161_);
v_res_5166_ = l_Std_Http_Body_Stream_offer___lam__7(v___f_5158_, v___y_5159_, v_toSend_5160_, v___y_8761__boxed_5165_, v___f_5162_, v_x_5163_);
lean_dec_ref(v_toSend_5160_);
lean_dec(v___y_5159_);
return v_res_5166_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__8(lean_object* v_toSend_5167_, lean_object* v_val_5168_, uint8_t v___y_5169_, lean_object* v___f_5170_, lean_object* v_x_5171_){
_start:
{
if (lean_obj_tag(v_x_5171_) == 0)
{
lean_object* v_a_5173_; lean_object* v___x_5175_; uint8_t v_isShared_5176_; uint8_t v_isSharedCheck_5181_; 
lean_dec_ref(v___f_5170_);
lean_dec_ref(v_toSend_5167_);
v_a_5173_ = lean_ctor_get(v_x_5171_, 0);
v_isSharedCheck_5181_ = !lean_is_exclusive(v_x_5171_);
if (v_isSharedCheck_5181_ == 0)
{
v___x_5175_ = v_x_5171_;
v_isShared_5176_ = v_isSharedCheck_5181_;
goto v_resetjp_5174_;
}
else
{
lean_inc(v_a_5173_);
lean_dec(v_x_5171_);
v___x_5175_ = lean_box(0);
v_isShared_5176_ = v_isSharedCheck_5181_;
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
lean_object* v_reuseFailAlloc_5180_; 
v_reuseFailAlloc_5180_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5180_, 0, v_a_5173_);
v___x_5178_ = v_reuseFailAlloc_5180_;
goto v_reusejp_5177_;
}
v_reusejp_5177_:
{
lean_object* v___x_5179_; 
v___x_5179_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5179_, 0, v___x_5178_);
return v___x_5179_;
}
}
}
else
{
lean_object* v___x_5183_; uint8_t v_isShared_5184_; uint8_t v_isSharedCheck_5195_; 
v_isSharedCheck_5195_ = !lean_is_exclusive(v_x_5171_);
if (v_isSharedCheck_5195_ == 0)
{
lean_object* v_unused_5196_; 
v_unused_5196_ = lean_ctor_get(v_x_5171_, 0);
lean_dec(v_unused_5196_);
v___x_5183_ = v_x_5171_;
v_isShared_5184_ = v_isSharedCheck_5195_;
goto v_resetjp_5182_;
}
else
{
lean_dec(v_x_5171_);
v___x_5183_ = lean_box(0);
v_isShared_5184_ = v_isSharedCheck_5195_;
goto v_resetjp_5182_;
}
v_resetjp_5182_:
{
lean_object* v___x_5185_; lean_object* v___x_5187_; 
v___x_5185_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5185_, 0, v_toSend_5167_);
if (v_isShared_5184_ == 0)
{
lean_ctor_set(v___x_5183_, 0, v___x_5185_);
v___x_5187_ = v___x_5183_;
goto v_reusejp_5186_;
}
else
{
lean_object* v_reuseFailAlloc_5194_; 
v_reuseFailAlloc_5194_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5194_, 0, v___x_5185_);
v___x_5187_ = v_reuseFailAlloc_5194_;
goto v_reusejp_5186_;
}
v_reusejp_5186_:
{
lean_object* v___x_5188_; uint8_t v___x_5189_; lean_object* v___x_5190_; lean_object* v___x_5191_; lean_object* v___x_5192_; lean_object* v___x_5193_; 
v___x_5188_ = lean_unsigned_to_nat(0u);
v___x_5189_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve(v_val_5168_, v___x_5187_);
v___x_5190_ = lean_box(v___x_5189_);
v___x_5191_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5191_, 0, v___x_5190_);
v___x_5192_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5192_, 0, v___x_5191_);
v___x_5193_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5188_, v___y_5169_, v___x_5192_, v___f_5170_);
return v___x_5193_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__8___boxed(lean_object* v_toSend_5197_, lean_object* v_val_5198_, lean_object* v___y_5199_, lean_object* v___f_5200_, lean_object* v_x_5201_, lean_object* v___y_5202_){
_start:
{
uint8_t v___y_8832__boxed_5203_; lean_object* v_res_5204_; 
v___y_8832__boxed_5203_ = lean_unbox(v___y_5199_);
v_res_5204_ = l_Std_Http_Body_Stream_offer___lam__8(v_toSend_5197_, v_val_5198_, v___y_8832__boxed_5203_, v___f_5200_, v_x_5201_);
lean_dec_ref(v_val_5198_);
return v_res_5204_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__9(lean_object* v_toSend_5211_, lean_object* v_a_5212_, uint8_t v_closeAfter_5213_, lean_object* v___f_5214_, lean_object* v___f_5215_, lean_object* v___y_5216_, lean_object* v___f_5217_, lean_object* v___f_5218_, lean_object* v___f_5219_, lean_object* v_x_5220_){
_start:
{
if (lean_obj_tag(v_x_5220_) == 0)
{
lean_object* v_a_5222_; lean_object* v___x_5224_; uint8_t v_isShared_5225_; uint8_t v_isSharedCheck_5230_; 
lean_dec_ref(v___f_5219_);
lean_dec_ref(v___f_5218_);
lean_dec_ref(v___f_5217_);
lean_dec_ref(v___f_5215_);
lean_dec_ref(v___f_5214_);
lean_dec(v_a_5212_);
lean_dec_ref(v_toSend_5211_);
v_a_5222_ = lean_ctor_get(v_x_5220_, 0);
v_isSharedCheck_5230_ = !lean_is_exclusive(v_x_5220_);
if (v_isSharedCheck_5230_ == 0)
{
v___x_5224_ = v_x_5220_;
v_isShared_5225_ = v_isSharedCheck_5230_;
goto v_resetjp_5223_;
}
else
{
lean_inc(v_a_5222_);
lean_dec(v_x_5220_);
v___x_5224_ = lean_box(0);
v_isShared_5225_ = v_isSharedCheck_5230_;
goto v_resetjp_5223_;
}
v_resetjp_5223_:
{
lean_object* v___x_5227_; 
if (v_isShared_5225_ == 0)
{
v___x_5227_ = v___x_5224_;
goto v_reusejp_5226_;
}
else
{
lean_object* v_reuseFailAlloc_5229_; 
v_reuseFailAlloc_5229_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5229_, 0, v_a_5222_);
v___x_5227_ = v_reuseFailAlloc_5229_;
goto v_reusejp_5226_;
}
v_reusejp_5226_:
{
lean_object* v___x_5228_; 
v___x_5228_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5228_, 0, v___x_5227_);
return v___x_5228_;
}
}
}
else
{
lean_object* v_a_5231_; lean_object* v_pendingProducer_5232_; lean_object* v_pendingConsumer_5233_; lean_object* v_interestWaiter_5234_; lean_object* v_closedWaiter_5235_; lean_object* v_ended_5236_; lean_object* v_knownSize_5237_; lean_object* v_pendingIncomplete_5238_; uint8_t v_closeAfterProducer_5239_; lean_object* v___x_5241_; uint8_t v_isShared_5242_; uint8_t v_isSharedCheck_5279_; 
v_a_5231_ = lean_ctor_get(v_x_5220_, 0);
lean_inc(v_a_5231_);
lean_dec_ref_known(v_x_5220_, 1);
v_pendingProducer_5232_ = lean_ctor_get(v_a_5231_, 0);
v_pendingConsumer_5233_ = lean_ctor_get(v_a_5231_, 1);
v_interestWaiter_5234_ = lean_ctor_get(v_a_5231_, 2);
v_closedWaiter_5235_ = lean_ctor_get(v_a_5231_, 3);
v_ended_5236_ = lean_ctor_get(v_a_5231_, 4);
v_knownSize_5237_ = lean_ctor_get(v_a_5231_, 5);
v_pendingIncomplete_5238_ = lean_ctor_get(v_a_5231_, 6);
v_closeAfterProducer_5239_ = lean_ctor_get_uint8(v_a_5231_, sizeof(void*)*7);
v_isSharedCheck_5279_ = !lean_is_exclusive(v_a_5231_);
if (v_isSharedCheck_5279_ == 0)
{
v___x_5241_ = v_a_5231_;
v_isShared_5242_ = v_isSharedCheck_5279_;
goto v_resetjp_5240_;
}
else
{
lean_inc(v_pendingIncomplete_5238_);
lean_inc(v_knownSize_5237_);
lean_inc(v_ended_5236_);
lean_inc(v_closedWaiter_5235_);
lean_inc(v_interestWaiter_5234_);
lean_inc(v_pendingConsumer_5233_);
lean_inc(v_pendingProducer_5232_);
lean_dec(v_a_5231_);
v___x_5241_ = lean_box(0);
v_isShared_5242_ = v_isSharedCheck_5279_;
goto v_resetjp_5240_;
}
v_resetjp_5240_:
{
uint8_t v___y_5244_; 
if (lean_obj_tag(v_ended_5236_) == 0)
{
lean_object* v_data_5266_; lean_object* v_extensions_5267_; uint8_t v___x_5268_; 
v_data_5266_ = lean_ctor_get(v_toSend_5211_, 0);
v_extensions_5267_ = lean_ctor_get(v_toSend_5211_, 1);
v___x_5268_ = l_ByteArray_isEmpty(v_data_5266_);
if (v___x_5268_ == 0)
{
lean_dec_ref(v___f_5219_);
lean_dec_ref(v___f_5218_);
v___y_5244_ = v___x_5268_;
goto v___jp_5243_;
}
else
{
lean_object* v___x_5269_; lean_object* v___x_5270_; uint8_t v___x_5271_; 
v___x_5269_ = lean_array_get_size(v_extensions_5267_);
v___x_5270_ = lean_unsigned_to_nat(0u);
v___x_5271_ = lean_nat_dec_eq(v___x_5269_, v___x_5270_);
if (v___x_5271_ == 0)
{
lean_dec_ref(v___f_5219_);
lean_dec_ref(v___f_5218_);
v___y_5244_ = v___x_5271_;
goto v___jp_5243_;
}
else
{
lean_del_object(v___x_5241_);
lean_dec(v_pendingIncomplete_5238_);
lean_dec(v_knownSize_5237_);
lean_dec(v_closedWaiter_5235_);
lean_dec(v_interestWaiter_5234_);
lean_dec(v_pendingConsumer_5233_);
lean_dec(v_pendingProducer_5232_);
lean_dec_ref(v___f_5217_);
lean_dec_ref(v___f_5215_);
lean_dec_ref(v___f_5214_);
lean_dec(v_a_5212_);
lean_dec_ref(v_toSend_5211_);
if (v_closeAfter_5213_ == 0)
{
lean_object* v___x_5272_; lean_object* v___x_5273_; 
lean_dec_ref(v___f_5219_);
v___x_5272_ = lean_box(0);
lean_inc(v___y_5216_);
v___x_5273_ = lean_apply_3(v___f_5218_, v___x_5272_, v___y_5216_, lean_box(0));
return v___x_5273_;
}
else
{
uint8_t v___x_5274_; lean_object* v___x_5275_; lean_object* v___x_5276_; lean_object* v___x_5277_; 
lean_dec_ref(v___f_5218_);
v___x_5274_ = 0;
v___x_5275_ = lean_box(0);
v___x_5276_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3(v___x_5275_, v___y_5216_);
v___x_5277_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5270_, v___x_5274_, v___x_5276_, v___f_5219_);
return v___x_5277_;
}
}
}
}
else
{
lean_object* v___x_5278_; 
lean_dec_ref_known(v_ended_5236_, 1);
lean_del_object(v___x_5241_);
lean_dec(v_pendingIncomplete_5238_);
lean_dec(v_knownSize_5237_);
lean_dec(v_closedWaiter_5235_);
lean_dec(v_interestWaiter_5234_);
lean_dec(v_pendingConsumer_5233_);
lean_dec(v_pendingProducer_5232_);
lean_dec_ref(v___f_5219_);
lean_dec_ref(v___f_5218_);
lean_dec_ref(v___f_5217_);
lean_dec_ref(v___f_5215_);
lean_dec_ref(v___f_5214_);
lean_dec(v_a_5212_);
lean_dec_ref(v_toSend_5211_);
v___x_5278_ = ((lean_object*)(l_Std_Http_Body_Stream_offer___lam__9___closed__2));
return v___x_5278_;
}
v___jp_5243_:
{
lean_object* v___x_5245_; lean_object* v___x_5246_; lean_object* v___f_5247_; 
v___x_5245_ = lean_box(v_closeAfter_5213_);
v___x_5246_ = lean_box(v___y_5244_);
lean_inc_ref(v___f_5214_);
lean_inc(v_a_5212_);
lean_inc_ref(v_toSend_5211_);
v___f_5247_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__4___boxed), 8, 5);
lean_closure_set(v___f_5247_, 0, v_toSend_5211_);
lean_closure_set(v___f_5247_, 1, v_a_5212_);
lean_closure_set(v___f_5247_, 2, v___x_5245_);
lean_closure_set(v___f_5247_, 3, v___x_5246_);
lean_closure_set(v___f_5247_, 4, v___f_5214_);
if (lean_obj_tag(v_pendingConsumer_5233_) == 1)
{
lean_object* v_val_5248_; lean_object* v___x_5249_; lean_object* v___x_5250_; lean_object* v___f_5251_; lean_object* v___x_5252_; lean_object* v___f_5253_; lean_object* v___x_5254_; lean_object* v___f_5255_; lean_object* v___x_5256_; lean_object* v___x_5258_; 
lean_dec_ref(v___f_5214_);
lean_dec(v_a_5212_);
v_val_5248_ = lean_ctor_get(v_pendingConsumer_5233_, 0);
lean_inc(v_val_5248_);
lean_dec_ref_known(v_pendingConsumer_5233_, 1);
v___x_5249_ = lean_box(v_closeAfter_5213_);
v___x_5250_ = lean_box(v___y_5244_);
lean_inc_n(v___y_5216_, 2);
v___f_5251_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__6___boxed), 7, 5);
lean_closure_set(v___f_5251_, 0, v___x_5249_);
lean_closure_set(v___f_5251_, 1, v___f_5215_);
lean_closure_set(v___f_5251_, 2, v___y_5216_);
lean_closure_set(v___f_5251_, 3, v___x_5250_);
lean_closure_set(v___f_5251_, 4, v___f_5217_);
v___x_5252_ = lean_box(v___y_5244_);
lean_inc_ref(v_toSend_5211_);
v___f_5253_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__7___boxed), 7, 5);
lean_closure_set(v___f_5253_, 0, v___f_5247_);
lean_closure_set(v___f_5253_, 1, v___y_5216_);
lean_closure_set(v___f_5253_, 2, v_toSend_5211_);
lean_closure_set(v___f_5253_, 3, v___x_5252_);
lean_closure_set(v___f_5253_, 4, v___f_5251_);
v___x_5254_ = lean_box(v___y_5244_);
v___f_5255_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__8___boxed), 6, 4);
lean_closure_set(v___f_5255_, 0, v_toSend_5211_);
lean_closure_set(v___f_5255_, 1, v_val_5248_);
lean_closure_set(v___f_5255_, 2, v___x_5254_);
lean_closure_set(v___f_5255_, 3, v___f_5253_);
v___x_5256_ = lean_box(0);
if (v_isShared_5242_ == 0)
{
lean_ctor_set(v___x_5241_, 1, v___x_5256_);
v___x_5258_ = v___x_5241_;
goto v_reusejp_5257_;
}
else
{
lean_object* v_reuseFailAlloc_5263_; 
v_reuseFailAlloc_5263_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_5263_, 0, v_pendingProducer_5232_);
lean_ctor_set(v_reuseFailAlloc_5263_, 1, v___x_5256_);
lean_ctor_set(v_reuseFailAlloc_5263_, 2, v_interestWaiter_5234_);
lean_ctor_set(v_reuseFailAlloc_5263_, 3, v_closedWaiter_5235_);
lean_ctor_set(v_reuseFailAlloc_5263_, 4, v_ended_5236_);
lean_ctor_set(v_reuseFailAlloc_5263_, 5, v_knownSize_5237_);
lean_ctor_set(v_reuseFailAlloc_5263_, 6, v_pendingIncomplete_5238_);
lean_ctor_set_uint8(v_reuseFailAlloc_5263_, sizeof(void*)*7, v_closeAfterProducer_5239_);
v___x_5258_ = v_reuseFailAlloc_5263_;
goto v_reusejp_5257_;
}
v_reusejp_5257_:
{
lean_object* v___x_5259_; lean_object* v___x_5260_; lean_object* v___x_5261_; lean_object* v___x_5262_; 
v___x_5259_ = lean_unsigned_to_nat(0u);
v___x_5260_ = lean_st_ref_swap(v___y_5216_, v___x_5258_);
lean_dec(v___x_5260_);
v___x_5261_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_5262_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5259_, v___y_5244_, v___x_5261_, v___f_5255_);
return v___x_5262_;
}
}
else
{
lean_object* v___x_5264_; lean_object* v___x_5265_; 
lean_dec_ref(v___f_5247_);
lean_del_object(v___x_5241_);
lean_dec(v_pendingIncomplete_5238_);
lean_dec(v_knownSize_5237_);
lean_dec(v_ended_5236_);
lean_dec(v_closedWaiter_5235_);
lean_dec(v_interestWaiter_5234_);
lean_dec(v_pendingConsumer_5233_);
lean_dec(v_pendingProducer_5232_);
lean_dec_ref(v___f_5217_);
lean_dec_ref(v___f_5215_);
v___x_5264_ = lean_box(0);
v___x_5265_ = l_Std_Http_Body_Stream_offer___lam__4(v_toSend_5211_, v_a_5212_, v_closeAfter_5213_, v___y_5244_, v___f_5214_, v___x_5264_, v___y_5216_);
return v___x_5265_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__9___boxed(lean_object* v_toSend_5280_, lean_object* v_a_5281_, lean_object* v_closeAfter_5282_, lean_object* v___f_5283_, lean_object* v___f_5284_, lean_object* v___y_5285_, lean_object* v___f_5286_, lean_object* v___f_5287_, lean_object* v___f_5288_, lean_object* v_x_5289_, lean_object* v___y_5290_){
_start:
{
uint8_t v_closeAfter_boxed_5291_; lean_object* v_res_5292_; 
v_closeAfter_boxed_5291_ = lean_unbox(v_closeAfter_5282_);
v_res_5292_ = l_Std_Http_Body_Stream_offer___lam__9(v_toSend_5280_, v_a_5281_, v_closeAfter_boxed_5291_, v___f_5283_, v___f_5284_, v___y_5285_, v___f_5286_, v___f_5287_, v___f_5288_, v_x_5289_);
lean_dec(v___y_5285_);
return v_res_5292_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__10(lean_object* v___y_5293_, lean_object* v___f_5294_, lean_object* v_x_5295_){
_start:
{
if (lean_obj_tag(v_x_5295_) == 0)
{
lean_object* v_a_5297_; lean_object* v___x_5299_; uint8_t v_isShared_5300_; uint8_t v_isSharedCheck_5305_; 
lean_dec_ref(v___f_5294_);
v_a_5297_ = lean_ctor_get(v_x_5295_, 0);
v_isSharedCheck_5305_ = !lean_is_exclusive(v_x_5295_);
if (v_isSharedCheck_5305_ == 0)
{
v___x_5299_ = v_x_5295_;
v_isShared_5300_ = v_isSharedCheck_5305_;
goto v_resetjp_5298_;
}
else
{
lean_inc(v_a_5297_);
lean_dec(v_x_5295_);
v___x_5299_ = lean_box(0);
v_isShared_5300_ = v_isSharedCheck_5305_;
goto v_resetjp_5298_;
}
v_resetjp_5298_:
{
lean_object* v___x_5302_; 
if (v_isShared_5300_ == 0)
{
v___x_5302_ = v___x_5299_;
goto v_reusejp_5301_;
}
else
{
lean_object* v_reuseFailAlloc_5304_; 
v_reuseFailAlloc_5304_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5304_, 0, v_a_5297_);
v___x_5302_ = v_reuseFailAlloc_5304_;
goto v_reusejp_5301_;
}
v_reusejp_5301_:
{
lean_object* v___x_5303_; 
v___x_5303_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5303_, 0, v___x_5302_);
return v___x_5303_;
}
}
}
else
{
lean_object* v___x_5307_; uint8_t v_isShared_5308_; uint8_t v_isSharedCheck_5317_; 
v_isSharedCheck_5317_ = !lean_is_exclusive(v_x_5295_);
if (v_isSharedCheck_5317_ == 0)
{
lean_object* v_unused_5318_; 
v_unused_5318_ = lean_ctor_get(v_x_5295_, 0);
lean_dec(v_unused_5318_);
v___x_5307_ = v_x_5295_;
v_isShared_5308_ = v_isSharedCheck_5317_;
goto v_resetjp_5306_;
}
else
{
lean_dec(v_x_5295_);
v___x_5307_ = lean_box(0);
v_isShared_5308_ = v_isSharedCheck_5317_;
goto v_resetjp_5306_;
}
v_resetjp_5306_:
{
lean_object* v___x_5309_; uint8_t v___x_5310_; lean_object* v___x_5311_; lean_object* v___x_5313_; 
v___x_5309_ = lean_unsigned_to_nat(0u);
v___x_5310_ = 0;
v___x_5311_ = lean_st_ref_get(v___y_5293_);
if (v_isShared_5308_ == 0)
{
lean_ctor_set(v___x_5307_, 0, v___x_5311_);
v___x_5313_ = v___x_5307_;
goto v_reusejp_5312_;
}
else
{
lean_object* v_reuseFailAlloc_5316_; 
v_reuseFailAlloc_5316_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5316_, 0, v___x_5311_);
v___x_5313_ = v_reuseFailAlloc_5316_;
goto v_reusejp_5312_;
}
v_reusejp_5312_:
{
lean_object* v___x_5314_; lean_object* v___x_5315_; 
v___x_5314_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5314_, 0, v___x_5313_);
v___x_5315_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5309_, v___x_5310_, v___x_5314_, v___f_5294_);
return v___x_5315_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__10___boxed(lean_object* v___y_5319_, lean_object* v___f_5320_, lean_object* v_x_5321_, lean_object* v___y_5322_){
_start:
{
lean_object* v_res_5323_; 
v_res_5323_ = l_Std_Http_Body_Stream_offer___lam__10(v___y_5319_, v___f_5320_, v_x_5321_);
lean_dec(v___y_5319_);
return v_res_5323_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__11(lean_object* v___f_5324_, lean_object* v___f_5325_, lean_object* v_toSend_5326_, lean_object* v_a_5327_, uint8_t v_closeAfter_5328_, lean_object* v___f_5329_, lean_object* v___y_5330_){
_start:
{
lean_object* v___f_5332_; lean_object* v___f_5333_; lean_object* v___x_5334_; lean_object* v___f_5335_; lean_object* v___f_5336_; lean_object* v___x_5337_; uint8_t v___x_5338_; lean_object* v___x_5339_; lean_object* v___x_5340_; 
lean_inc_n(v___y_5330_, 4);
lean_inc_ref(v___f_5324_);
v___f_5332_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__2___boxed), 4, 2);
lean_closure_set(v___f_5332_, 0, v___f_5324_);
lean_closure_set(v___f_5332_, 1, v___y_5330_);
lean_inc_ref(v___f_5325_);
v___f_5333_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__2___boxed), 4, 2);
lean_closure_set(v___f_5333_, 0, v___f_5325_);
lean_closure_set(v___f_5333_, 1, v___y_5330_);
v___x_5334_ = lean_box(v_closeAfter_5328_);
v___f_5335_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__9___boxed), 11, 9);
lean_closure_set(v___f_5335_, 0, v_toSend_5326_);
lean_closure_set(v___f_5335_, 1, v_a_5327_);
lean_closure_set(v___f_5335_, 2, v___x_5334_);
lean_closure_set(v___f_5335_, 3, v___f_5329_);
lean_closure_set(v___f_5335_, 4, v___f_5325_);
lean_closure_set(v___f_5335_, 5, v___y_5330_);
lean_closure_set(v___f_5335_, 6, v___f_5333_);
lean_closure_set(v___f_5335_, 7, v___f_5324_);
lean_closure_set(v___f_5335_, 8, v___f_5332_);
v___f_5336_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__10___boxed), 4, 2);
lean_closure_set(v___f_5336_, 0, v___y_5330_);
lean_closure_set(v___f_5336_, 1, v___f_5335_);
v___x_5337_ = lean_unsigned_to_nat(0u);
v___x_5338_ = 0;
v___x_5339_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_5330_);
v___x_5340_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5337_, v___x_5338_, v___x_5339_, v___f_5336_);
return v___x_5340_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__11___boxed(lean_object* v___f_5341_, lean_object* v___f_5342_, lean_object* v_toSend_5343_, lean_object* v_a_5344_, lean_object* v_closeAfter_5345_, lean_object* v___f_5346_, lean_object* v___y_5347_, lean_object* v___y_5348_){
_start:
{
uint8_t v_closeAfter_boxed_5349_; lean_object* v_res_5350_; 
v_closeAfter_boxed_5349_ = lean_unbox(v_closeAfter_5345_);
v_res_5350_ = l_Std_Http_Body_Stream_offer___lam__11(v___f_5341_, v___f_5342_, v_toSend_5343_, v_a_5344_, v_closeAfter_boxed_5349_, v___f_5346_, v___y_5347_);
lean_dec(v___y_5347_);
return v_res_5350_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__12(lean_object* v___f_5351_, lean_object* v___f_5352_, lean_object* v_toSend_5353_, uint8_t v_closeAfter_5354_, lean_object* v___f_5355_, lean_object* v_stream_5356_, lean_object* v___f_5357_, lean_object* v_x_5358_){
_start:
{
if (lean_obj_tag(v_x_5358_) == 0)
{
lean_object* v_a_5360_; lean_object* v___x_5362_; uint8_t v_isShared_5363_; uint8_t v_isSharedCheck_5368_; 
lean_dec_ref(v___f_5357_);
lean_dec_ref(v_stream_5356_);
lean_dec_ref(v___f_5355_);
lean_dec_ref(v_toSend_5353_);
lean_dec_ref(v___f_5352_);
lean_dec_ref(v___f_5351_);
v_a_5360_ = lean_ctor_get(v_x_5358_, 0);
v_isSharedCheck_5368_ = !lean_is_exclusive(v_x_5358_);
if (v_isSharedCheck_5368_ == 0)
{
v___x_5362_ = v_x_5358_;
v_isShared_5363_ = v_isSharedCheck_5368_;
goto v_resetjp_5361_;
}
else
{
lean_inc(v_a_5360_);
lean_dec(v_x_5358_);
v___x_5362_ = lean_box(0);
v_isShared_5363_ = v_isSharedCheck_5368_;
goto v_resetjp_5361_;
}
v_resetjp_5361_:
{
lean_object* v___x_5365_; 
if (v_isShared_5363_ == 0)
{
v___x_5365_ = v___x_5362_;
goto v_reusejp_5364_;
}
else
{
lean_object* v_reuseFailAlloc_5367_; 
v_reuseFailAlloc_5367_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5367_, 0, v_a_5360_);
v___x_5365_ = v_reuseFailAlloc_5367_;
goto v_reusejp_5364_;
}
v_reusejp_5364_:
{
lean_object* v___x_5366_; 
v___x_5366_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5366_, 0, v___x_5365_);
return v___x_5366_;
}
}
}
else
{
lean_object* v_a_5369_; lean_object* v___x_5370_; lean_object* v___f_5371_; lean_object* v___x_5372_; uint8_t v___x_5373_; lean_object* v___x_5374_; lean_object* v___x_5375_; 
v_a_5369_ = lean_ctor_get(v_x_5358_, 0);
lean_inc(v_a_5369_);
lean_dec_ref_known(v_x_5358_, 1);
v___x_5370_ = lean_box(v_closeAfter_5354_);
v___f_5371_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__11___boxed), 8, 6);
lean_closure_set(v___f_5371_, 0, v___f_5351_);
lean_closure_set(v___f_5371_, 1, v___f_5352_);
lean_closure_set(v___f_5371_, 2, v_toSend_5353_);
lean_closure_set(v___f_5371_, 3, v_a_5369_);
lean_closure_set(v___f_5371_, 4, v___x_5370_);
lean_closure_set(v___f_5371_, 5, v___f_5355_);
v___x_5372_ = lean_unsigned_to_nat(0u);
v___x_5373_ = 0;
v___x_5374_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_5356_, v___f_5371_);
v___x_5375_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5372_, v___x_5373_, v___x_5374_, v___f_5357_);
return v___x_5375_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__12___boxed(lean_object* v___f_5376_, lean_object* v___f_5377_, lean_object* v_toSend_5378_, lean_object* v_closeAfter_5379_, lean_object* v___f_5380_, lean_object* v_stream_5381_, lean_object* v___f_5382_, lean_object* v_x_5383_, lean_object* v___y_5384_){
_start:
{
uint8_t v_closeAfter_boxed_5385_; lean_object* v_res_5386_; 
v_closeAfter_boxed_5385_ = lean_unbox(v_closeAfter_5379_);
v_res_5386_ = l_Std_Http_Body_Stream_offer___lam__12(v___f_5376_, v___f_5377_, v_toSend_5378_, v_closeAfter_boxed_5385_, v___f_5380_, v_stream_5381_, v___f_5382_, v_x_5383_);
return v_res_5386_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__13(lean_object* v___f_5387_, lean_object* v___f_5388_, uint8_t v_closeAfter_5389_, lean_object* v___f_5390_, lean_object* v_stream_5391_, lean_object* v___f_5392_, lean_object* v_toSend_5393_){
_start:
{
lean_object* v___x_5395_; lean_object* v___f_5396_; lean_object* v___x_5397_; uint8_t v___x_5398_; lean_object* v___x_5399_; lean_object* v___x_5400_; lean_object* v___x_5401_; lean_object* v___x_5402_; 
v___x_5395_ = lean_box(v_closeAfter_5389_);
v___f_5396_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__12___boxed), 9, 7);
lean_closure_set(v___f_5396_, 0, v___f_5387_);
lean_closure_set(v___f_5396_, 1, v___f_5388_);
lean_closure_set(v___f_5396_, 2, v_toSend_5393_);
lean_closure_set(v___f_5396_, 3, v___x_5395_);
lean_closure_set(v___f_5396_, 4, v___f_5390_);
lean_closure_set(v___f_5396_, 5, v_stream_5391_);
lean_closure_set(v___f_5396_, 6, v___f_5392_);
v___x_5397_ = lean_unsigned_to_nat(0u);
v___x_5398_ = 0;
v___x_5399_ = lean_io_promise_new();
v___x_5400_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5400_, 0, v___x_5399_);
v___x_5401_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5401_, 0, v___x_5400_);
v___x_5402_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5397_, v___x_5398_, v___x_5401_, v___f_5396_);
return v___x_5402_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__13___boxed(lean_object* v___f_5403_, lean_object* v___f_5404_, lean_object* v_closeAfter_5405_, lean_object* v___f_5406_, lean_object* v_stream_5407_, lean_object* v___f_5408_, lean_object* v_toSend_5409_, lean_object* v___y_5410_){
_start:
{
uint8_t v_closeAfter_boxed_5411_; lean_object* v_res_5412_; 
v_closeAfter_boxed_5411_ = lean_unbox(v_closeAfter_5405_);
v_res_5412_ = l_Std_Http_Body_Stream_offer___lam__13(v___f_5403_, v___f_5404_, v_closeAfter_boxed_5411_, v___f_5406_, v_stream_5407_, v___f_5408_, v_toSend_5409_);
return v_res_5412_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__14(lean_object* v___f_5413_, lean_object* v_x_5414_){
_start:
{
if (lean_obj_tag(v_x_5414_) == 0)
{
lean_object* v_a_5416_; lean_object* v___x_5418_; uint8_t v_isShared_5419_; uint8_t v_isSharedCheck_5424_; 
lean_dec_ref(v___f_5413_);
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
lean_object* v_a_5425_; lean_object* v___x_5426_; 
v_a_5425_ = lean_ctor_get(v_x_5414_, 0);
lean_inc(v_a_5425_);
lean_dec_ref_known(v_x_5414_, 1);
v___x_5426_ = lean_apply_2(v___f_5413_, v_a_5425_, lean_box(0));
return v___x_5426_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__14___boxed(lean_object* v___f_5427_, lean_object* v_x_5428_, lean_object* v___y_5429_){
_start:
{
lean_object* v_res_5430_; 
v_res_5430_ = l_Std_Http_Body_Stream_offer___lam__14(v___f_5427_, v_x_5428_);
return v_res_5430_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__16(lean_object* v___f_5431_, lean_object* v___f_5432_, lean_object* v_x_5433_){
_start:
{
if (lean_obj_tag(v_x_5433_) == 0)
{
lean_object* v_a_5435_; lean_object* v___x_5437_; uint8_t v_isShared_5438_; uint8_t v_isSharedCheck_5443_; 
lean_dec_ref(v___f_5432_);
lean_dec_ref(v___f_5431_);
v_a_5435_ = lean_ctor_get(v_x_5433_, 0);
v_isSharedCheck_5443_ = !lean_is_exclusive(v_x_5433_);
if (v_isSharedCheck_5443_ == 0)
{
v___x_5437_ = v_x_5433_;
v_isShared_5438_ = v_isSharedCheck_5443_;
goto v_resetjp_5436_;
}
else
{
lean_inc(v_a_5435_);
lean_dec(v_x_5433_);
v___x_5437_ = lean_box(0);
v_isShared_5438_ = v_isSharedCheck_5443_;
goto v_resetjp_5436_;
}
v_resetjp_5436_:
{
lean_object* v___x_5440_; 
if (v_isShared_5438_ == 0)
{
v___x_5440_ = v___x_5437_;
goto v_reusejp_5439_;
}
else
{
lean_object* v_reuseFailAlloc_5442_; 
v_reuseFailAlloc_5442_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5442_, 0, v_a_5435_);
v___x_5440_ = v_reuseFailAlloc_5442_;
goto v_reusejp_5439_;
}
v_reusejp_5439_:
{
lean_object* v___x_5441_; 
v___x_5441_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5441_, 0, v___x_5440_);
return v___x_5441_;
}
}
}
else
{
lean_object* v_a_5444_; 
v_a_5444_ = lean_ctor_get(v_x_5433_, 0);
lean_inc(v_a_5444_);
lean_dec_ref_known(v_x_5433_, 1);
if (lean_obj_tag(v_a_5444_) == 0)
{
lean_object* v_a_5445_; lean_object* v___x_5447_; uint8_t v_isShared_5448_; uint8_t v_isSharedCheck_5456_; 
lean_dec_ref(v___f_5432_);
v_a_5445_ = lean_ctor_get(v_a_5444_, 0);
v_isSharedCheck_5456_ = !lean_is_exclusive(v_a_5444_);
if (v_isSharedCheck_5456_ == 0)
{
v___x_5447_ = v_a_5444_;
v_isShared_5448_ = v_isSharedCheck_5456_;
goto v_resetjp_5446_;
}
else
{
lean_inc(v_a_5445_);
lean_dec(v_a_5444_);
v___x_5447_ = lean_box(0);
v_isShared_5448_ = v_isSharedCheck_5456_;
goto v_resetjp_5446_;
}
v_resetjp_5446_:
{
lean_object* v___x_5449_; uint8_t v___x_5450_; lean_object* v___x_5452_; 
v___x_5449_ = lean_unsigned_to_nat(0u);
v___x_5450_ = 0;
if (v_isShared_5448_ == 0)
{
v___x_5452_ = v___x_5447_;
goto v_reusejp_5451_;
}
else
{
lean_object* v_reuseFailAlloc_5455_; 
v_reuseFailAlloc_5455_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5455_, 0, v_a_5445_);
v___x_5452_ = v_reuseFailAlloc_5455_;
goto v_reusejp_5451_;
}
v_reusejp_5451_:
{
lean_object* v___x_5453_; lean_object* v___x_5454_; 
v___x_5453_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5453_, 0, v___x_5452_);
v___x_5454_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5449_, v___x_5450_, v___x_5453_, v___f_5431_);
return v___x_5454_;
}
}
}
else
{
lean_object* v_a_5457_; lean_object* v___x_5459_; uint8_t v_isShared_5460_; uint8_t v_isSharedCheck_5476_; 
lean_dec_ref(v___f_5431_);
v_a_5457_ = lean_ctor_get(v_a_5444_, 0);
v_isSharedCheck_5476_ = !lean_is_exclusive(v_a_5444_);
if (v_isSharedCheck_5476_ == 0)
{
v___x_5459_ = v_a_5444_;
v_isShared_5460_ = v_isSharedCheck_5476_;
goto v_resetjp_5458_;
}
else
{
lean_inc(v_a_5457_);
lean_dec(v_a_5444_);
v___x_5459_ = lean_box(0);
v_isShared_5460_ = v_isSharedCheck_5476_;
goto v_resetjp_5458_;
}
v_resetjp_5458_:
{
if (lean_obj_tag(v_a_5457_) == 0)
{
lean_object* v___x_5461_; 
lean_del_object(v___x_5459_);
lean_dec_ref(v___f_5432_);
v___x_5461_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_5461_;
}
else
{
lean_object* v_val_5462_; lean_object* v___x_5464_; uint8_t v_isShared_5465_; uint8_t v_isSharedCheck_5475_; 
v_val_5462_ = lean_ctor_get(v_a_5457_, 0);
v_isSharedCheck_5475_ = !lean_is_exclusive(v_a_5457_);
if (v_isSharedCheck_5475_ == 0)
{
v___x_5464_ = v_a_5457_;
v_isShared_5465_ = v_isSharedCheck_5475_;
goto v_resetjp_5463_;
}
else
{
lean_inc(v_val_5462_);
lean_dec(v_a_5457_);
v___x_5464_ = lean_box(0);
v_isShared_5465_ = v_isSharedCheck_5475_;
goto v_resetjp_5463_;
}
v_resetjp_5463_:
{
lean_object* v___x_5466_; uint8_t v___x_5467_; lean_object* v___x_5469_; 
v___x_5466_ = lean_unsigned_to_nat(0u);
v___x_5467_ = 0;
if (v_isShared_5460_ == 0)
{
lean_ctor_set(v___x_5459_, 0, v_val_5462_);
v___x_5469_ = v___x_5459_;
goto v_reusejp_5468_;
}
else
{
lean_object* v_reuseFailAlloc_5474_; 
v_reuseFailAlloc_5474_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5474_, 0, v_val_5462_);
v___x_5469_ = v_reuseFailAlloc_5474_;
goto v_reusejp_5468_;
}
v_reusejp_5468_:
{
lean_object* v___x_5471_; 
if (v_isShared_5465_ == 0)
{
lean_ctor_set_tag(v___x_5464_, 0);
lean_ctor_set(v___x_5464_, 0, v___x_5469_);
v___x_5471_ = v___x_5464_;
goto v_reusejp_5470_;
}
else
{
lean_object* v_reuseFailAlloc_5473_; 
v_reuseFailAlloc_5473_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5473_, 0, v___x_5469_);
v___x_5471_ = v_reuseFailAlloc_5473_;
goto v_reusejp_5470_;
}
v_reusejp_5470_:
{
lean_object* v___x_5472_; 
v___x_5472_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5466_, v___x_5467_, v___x_5471_, v___f_5432_);
return v___x_5472_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___lam__16___boxed(lean_object* v___f_5477_, lean_object* v___f_5478_, lean_object* v_x_5479_, lean_object* v___y_5480_){
_start:
{
lean_object* v_res_5481_; 
v_res_5481_ = l_Std_Http_Body_Stream_offer___lam__16(v___f_5477_, v___f_5478_, v_x_5479_);
return v_res_5481_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer(lean_object* v_stream_5485_, lean_object* v_chunk_5486_, uint8_t v_incomplete_5487_, uint8_t v_closeAfter_5488_){
_start:
{
lean_object* v___f_5490_; lean_object* v___f_5491_; lean_object* v___f_5492_; lean_object* v___x_5493_; lean_object* v___f_5494_; lean_object* v___f_5495_; lean_object* v___f_5496_; uint8_t v___y_5498_; 
v___f_5490_ = ((lean_object*)(l_Std_Http_Body_Stream_offer___closed__0));
v___f_5491_ = ((lean_object*)(l_Std_Http_Body_Stream_offer___closed__1));
v___f_5492_ = ((lean_object*)(l_Std_Http_Body_Stream_offer___closed__2));
v___x_5493_ = lean_box(v_closeAfter_5488_);
lean_inc_ref(v_stream_5485_);
v___f_5494_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__13___boxed), 8, 6);
lean_closure_set(v___f_5494_, 0, v___f_5491_);
lean_closure_set(v___f_5494_, 1, v___f_5491_);
lean_closure_set(v___f_5494_, 2, v___x_5493_);
lean_closure_set(v___f_5494_, 3, v___f_5490_);
lean_closure_set(v___f_5494_, 4, v_stream_5485_);
lean_closure_set(v___f_5494_, 5, v___f_5492_);
v___f_5495_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__14___boxed), 3, 1);
lean_closure_set(v___f_5495_, 0, v___f_5494_);
lean_inc_ref(v___f_5495_);
v___f_5496_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_offer___lam__16___boxed), 4, 2);
lean_closure_set(v___f_5496_, 0, v___f_5495_);
lean_closure_set(v___f_5496_, 1, v___f_5495_);
if (v_incomplete_5487_ == 0)
{
v___y_5498_ = v_incomplete_5487_;
goto v___jp_5497_;
}
else
{
if (v_closeAfter_5488_ == 0)
{
v___y_5498_ = v_incomplete_5487_;
goto v___jp_5497_;
}
else
{
uint8_t v___x_5505_; 
v___x_5505_ = 0;
v___y_5498_ = v___x_5505_;
goto v___jp_5497_;
}
}
v___jp_5497_:
{
lean_object* v___x_5499_; uint8_t v___x_5500_; lean_object* v___x_5501_; lean_object* v___x_5502_; lean_object* v___x_5503_; lean_object* v___x_5504_; 
v___x_5499_ = lean_unsigned_to_nat(0u);
v___x_5500_ = 0;
v___x_5501_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend(v_stream_5485_, v_chunk_5486_, v___y_5498_);
v___x_5502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5502_, 0, v___x_5501_);
v___x_5503_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5503_, 0, v___x_5502_);
v___x_5504_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5499_, v___x_5500_, v___x_5503_, v___f_5496_);
return v___x_5504_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_offer___boxed(lean_object* v_stream_5506_, lean_object* v_chunk_5507_, lean_object* v_incomplete_5508_, lean_object* v_closeAfter_5509_, lean_object* v_a_5510_){
_start:
{
uint8_t v_incomplete_boxed_5511_; uint8_t v_closeAfter_boxed_5512_; lean_object* v_res_5513_; 
v_incomplete_boxed_5511_ = lean_unbox(v_incomplete_5508_);
v_closeAfter_boxed_5512_ = lean_unbox(v_closeAfter_5509_);
v_res_5513_ = l_Std_Http_Body_Stream_offer(v_stream_5506_, v_chunk_5507_, v_incomplete_boxed_5511_, v_closeAfter_boxed_5512_);
return v_res_5513_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__0(lean_object* v_x_5514_){
_start:
{
if (lean_obj_tag(v_x_5514_) == 0)
{
lean_object* v_a_5516_; lean_object* v___x_5518_; uint8_t v_isShared_5519_; uint8_t v_isSharedCheck_5524_; 
v_a_5516_ = lean_ctor_get(v_x_5514_, 0);
v_isSharedCheck_5524_ = !lean_is_exclusive(v_x_5514_);
if (v_isSharedCheck_5524_ == 0)
{
v___x_5518_ = v_x_5514_;
v_isShared_5519_ = v_isSharedCheck_5524_;
goto v_resetjp_5517_;
}
else
{
lean_inc(v_a_5516_);
lean_dec(v_x_5514_);
v___x_5518_ = lean_box(0);
v_isShared_5519_ = v_isSharedCheck_5524_;
goto v_resetjp_5517_;
}
v_resetjp_5517_:
{
lean_object* v___x_5521_; 
if (v_isShared_5519_ == 0)
{
v___x_5521_ = v___x_5518_;
goto v_reusejp_5520_;
}
else
{
lean_object* v_reuseFailAlloc_5523_; 
v_reuseFailAlloc_5523_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5523_, 0, v_a_5516_);
v___x_5521_ = v_reuseFailAlloc_5523_;
goto v_reusejp_5520_;
}
v_reusejp_5520_:
{
lean_object* v___x_5522_; 
v___x_5522_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5522_, 0, v___x_5521_);
return v___x_5522_;
}
}
}
else
{
lean_object* v_a_5525_; lean_object* v___x_5526_; 
v_a_5525_ = lean_ctor_get(v_x_5514_, 0);
lean_inc(v_a_5525_);
lean_dec_ref_known(v_x_5514_, 1);
v___x_5526_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5526_, 0, v_a_5525_);
return v___x_5526_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__0___boxed(lean_object* v_x_5527_, lean_object* v___y_5528_){
_start:
{
lean_object* v_res_5529_; 
v_res_5529_ = l_Std_Http_Body_Stream_trySend___lam__0(v_x_5527_);
return v_res_5529_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__1(uint8_t v___x_5530_, lean_object* v_x_5531_){
_start:
{
if (lean_obj_tag(v_x_5531_) == 0)
{
lean_object* v_a_5533_; lean_object* v___x_5535_; uint8_t v_isShared_5536_; uint8_t v_isSharedCheck_5541_; 
v_a_5533_ = lean_ctor_get(v_x_5531_, 0);
v_isSharedCheck_5541_ = !lean_is_exclusive(v_x_5531_);
if (v_isSharedCheck_5541_ == 0)
{
v___x_5535_ = v_x_5531_;
v_isShared_5536_ = v_isSharedCheck_5541_;
goto v_resetjp_5534_;
}
else
{
lean_inc(v_a_5533_);
lean_dec(v_x_5531_);
v___x_5535_ = lean_box(0);
v_isShared_5536_ = v_isSharedCheck_5541_;
goto v_resetjp_5534_;
}
v_resetjp_5534_:
{
lean_object* v___x_5538_; 
if (v_isShared_5536_ == 0)
{
v___x_5538_ = v___x_5535_;
goto v_reusejp_5537_;
}
else
{
lean_object* v_reuseFailAlloc_5540_; 
v_reuseFailAlloc_5540_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5540_, 0, v_a_5533_);
v___x_5538_ = v_reuseFailAlloc_5540_;
goto v_reusejp_5537_;
}
v_reusejp_5537_:
{
lean_object* v___x_5539_; 
v___x_5539_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5539_, 0, v___x_5538_);
return v___x_5539_;
}
}
}
else
{
lean_object* v___x_5543_; uint8_t v_isShared_5544_; uint8_t v_isSharedCheck_5551_; 
v_isSharedCheck_5551_ = !lean_is_exclusive(v_x_5531_);
if (v_isSharedCheck_5551_ == 0)
{
lean_object* v_unused_5552_; 
v_unused_5552_ = lean_ctor_get(v_x_5531_, 0);
lean_dec(v_unused_5552_);
v___x_5543_ = v_x_5531_;
v_isShared_5544_ = v_isSharedCheck_5551_;
goto v_resetjp_5542_;
}
else
{
lean_dec(v_x_5531_);
v___x_5543_ = lean_box(0);
v_isShared_5544_ = v_isSharedCheck_5551_;
goto v_resetjp_5542_;
}
v_resetjp_5542_:
{
lean_object* v___x_5545_; lean_object* v___x_5547_; 
v___x_5545_ = lean_box(v___x_5530_);
if (v_isShared_5544_ == 0)
{
lean_ctor_set(v___x_5543_, 0, v___x_5545_);
v___x_5547_ = v___x_5543_;
goto v_reusejp_5546_;
}
else
{
lean_object* v_reuseFailAlloc_5550_; 
v_reuseFailAlloc_5550_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5550_, 0, v___x_5545_);
v___x_5547_ = v_reuseFailAlloc_5550_;
goto v_reusejp_5546_;
}
v_reusejp_5546_:
{
lean_object* v___x_5548_; lean_object* v___x_5549_; 
v___x_5548_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5548_, 0, v___x_5547_);
v___x_5549_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5549_, 0, v___x_5548_);
return v___x_5549_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__1___boxed(lean_object* v___x_5553_, lean_object* v_x_5554_, lean_object* v___y_5555_){
_start:
{
uint8_t v___x_5199__boxed_5556_; lean_object* v_res_5557_; 
v___x_5199__boxed_5556_ = lean_unbox(v___x_5553_);
v_res_5557_ = l_Std_Http_Body_Stream_trySend___lam__1(v___x_5199__boxed_5556_, v_x_5554_);
return v_res_5557_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__2(lean_object* v___y_5558_, lean_object* v_toSend_5559_, uint8_t v___y_5560_, lean_object* v___f_5561_, lean_object* v_x_5562_){
_start:
{
if (lean_obj_tag(v_x_5562_) == 0)
{
lean_object* v_a_5564_; lean_object* v___x_5566_; uint8_t v_isShared_5567_; uint8_t v_isSharedCheck_5572_; 
lean_dec_ref(v___f_5561_);
v_a_5564_ = lean_ctor_get(v_x_5562_, 0);
v_isSharedCheck_5572_ = !lean_is_exclusive(v_x_5562_);
if (v_isSharedCheck_5572_ == 0)
{
v___x_5566_ = v_x_5562_;
v_isShared_5567_ = v_isSharedCheck_5572_;
goto v_resetjp_5565_;
}
else
{
lean_inc(v_a_5564_);
lean_dec(v_x_5562_);
v___x_5566_ = lean_box(0);
v_isShared_5567_ = v_isSharedCheck_5572_;
goto v_resetjp_5565_;
}
v_resetjp_5565_:
{
lean_object* v___x_5569_; 
if (v_isShared_5567_ == 0)
{
v___x_5569_ = v___x_5566_;
goto v_reusejp_5568_;
}
else
{
lean_object* v_reuseFailAlloc_5571_; 
v_reuseFailAlloc_5571_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5571_, 0, v_a_5564_);
v___x_5569_ = v_reuseFailAlloc_5571_;
goto v_reusejp_5568_;
}
v_reusejp_5568_:
{
lean_object* v___x_5570_; 
v___x_5570_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5570_, 0, v___x_5569_);
return v___x_5570_;
}
}
}
else
{
lean_object* v_a_5573_; uint8_t v___x_5574_; 
v_a_5573_ = lean_ctor_get(v_x_5562_, 0);
v___x_5574_ = lean_unbox(v_a_5573_);
if (v___x_5574_ == 0)
{
lean_object* v___x_5575_; lean_object* v___x_5576_; 
lean_dec_ref(v___f_5561_);
v___x_5575_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5575_, 0, v_x_5562_);
v___x_5576_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5576_, 0, v___x_5575_);
return v___x_5576_;
}
else
{
lean_object* v___x_5577_; lean_object* v___x_5578_; lean_object* v_pendingProducer_5579_; lean_object* v_pendingConsumer_5580_; lean_object* v_interestWaiter_5581_; lean_object* v_closedWaiter_5582_; lean_object* v_ended_5583_; lean_object* v_knownSize_5584_; lean_object* v_pendingIncomplete_5585_; uint8_t v_closeAfterProducer_5586_; lean_object* v___x_5588_; uint8_t v_isShared_5589_; uint8_t v_isSharedCheck_5597_; 
lean_dec_ref_known(v_x_5562_, 1);
v___x_5577_ = lean_unsigned_to_nat(0u);
v___x_5578_ = lean_st_ref_take(v___y_5558_);
v_pendingProducer_5579_ = lean_ctor_get(v___x_5578_, 0);
v_pendingConsumer_5580_ = lean_ctor_get(v___x_5578_, 1);
v_interestWaiter_5581_ = lean_ctor_get(v___x_5578_, 2);
v_closedWaiter_5582_ = lean_ctor_get(v___x_5578_, 3);
v_ended_5583_ = lean_ctor_get(v___x_5578_, 4);
v_knownSize_5584_ = lean_ctor_get(v___x_5578_, 5);
v_pendingIncomplete_5585_ = lean_ctor_get(v___x_5578_, 6);
v_closeAfterProducer_5586_ = lean_ctor_get_uint8(v___x_5578_, sizeof(void*)*7);
v_isSharedCheck_5597_ = !lean_is_exclusive(v___x_5578_);
if (v_isSharedCheck_5597_ == 0)
{
v___x_5588_ = v___x_5578_;
v_isShared_5589_ = v_isSharedCheck_5597_;
goto v_resetjp_5587_;
}
else
{
lean_inc(v_pendingIncomplete_5585_);
lean_inc(v_knownSize_5584_);
lean_inc(v_ended_5583_);
lean_inc(v_closedWaiter_5582_);
lean_inc(v_interestWaiter_5581_);
lean_inc(v_pendingConsumer_5580_);
lean_inc(v_pendingProducer_5579_);
lean_dec(v___x_5578_);
v___x_5588_ = lean_box(0);
v_isShared_5589_ = v_isSharedCheck_5597_;
goto v_resetjp_5587_;
}
v_resetjp_5587_:
{
lean_object* v___x_5590_; lean_object* v___x_5592_; 
v___x_5590_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_decreaseKnownSize(v_knownSize_5584_, v_toSend_5559_);
if (v_isShared_5589_ == 0)
{
lean_ctor_set(v___x_5588_, 5, v___x_5590_);
v___x_5592_ = v___x_5588_;
goto v_reusejp_5591_;
}
else
{
lean_object* v_reuseFailAlloc_5596_; 
v_reuseFailAlloc_5596_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_5596_, 0, v_pendingProducer_5579_);
lean_ctor_set(v_reuseFailAlloc_5596_, 1, v_pendingConsumer_5580_);
lean_ctor_set(v_reuseFailAlloc_5596_, 2, v_interestWaiter_5581_);
lean_ctor_set(v_reuseFailAlloc_5596_, 3, v_closedWaiter_5582_);
lean_ctor_set(v_reuseFailAlloc_5596_, 4, v_ended_5583_);
lean_ctor_set(v_reuseFailAlloc_5596_, 5, v___x_5590_);
lean_ctor_set(v_reuseFailAlloc_5596_, 6, v_pendingIncomplete_5585_);
lean_ctor_set_uint8(v_reuseFailAlloc_5596_, sizeof(void*)*7, v_closeAfterProducer_5586_);
v___x_5592_ = v_reuseFailAlloc_5596_;
goto v_reusejp_5591_;
}
v_reusejp_5591_:
{
lean_object* v___x_5593_; lean_object* v___x_5594_; lean_object* v___x_5595_; 
v___x_5593_ = lean_st_ref_put(v___y_5558_, v___x_5592_);
v___x_5594_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_5595_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5577_, v___y_5560_, v___x_5594_, v___f_5561_);
return v___x_5595_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__2___boxed(lean_object* v___y_5598_, lean_object* v_toSend_5599_, lean_object* v___y_5600_, lean_object* v___f_5601_, lean_object* v_x_5602_, lean_object* v___y_5603_){
_start:
{
uint8_t v___y_5254__boxed_5604_; lean_object* v_res_5605_; 
v___y_5254__boxed_5604_ = lean_unbox(v___y_5600_);
v_res_5605_ = l_Std_Http_Body_Stream_trySend___lam__2(v___y_5598_, v_toSend_5599_, v___y_5254__boxed_5604_, v___f_5601_, v_x_5602_);
lean_dec_ref(v_toSend_5599_);
lean_dec(v___y_5598_);
return v_res_5605_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__3(lean_object* v_toSend_5606_, lean_object* v_val_5607_, uint8_t v___y_5608_, lean_object* v___f_5609_, lean_object* v_x_5610_){
_start:
{
if (lean_obj_tag(v_x_5610_) == 0)
{
lean_object* v_a_5612_; lean_object* v___x_5614_; uint8_t v_isShared_5615_; uint8_t v_isSharedCheck_5620_; 
lean_dec_ref(v___f_5609_);
lean_dec_ref(v_toSend_5606_);
v_a_5612_ = lean_ctor_get(v_x_5610_, 0);
v_isSharedCheck_5620_ = !lean_is_exclusive(v_x_5610_);
if (v_isSharedCheck_5620_ == 0)
{
v___x_5614_ = v_x_5610_;
v_isShared_5615_ = v_isSharedCheck_5620_;
goto v_resetjp_5613_;
}
else
{
lean_inc(v_a_5612_);
lean_dec(v_x_5610_);
v___x_5614_ = lean_box(0);
v_isShared_5615_ = v_isSharedCheck_5620_;
goto v_resetjp_5613_;
}
v_resetjp_5613_:
{
lean_object* v___x_5617_; 
if (v_isShared_5615_ == 0)
{
v___x_5617_ = v___x_5614_;
goto v_reusejp_5616_;
}
else
{
lean_object* v_reuseFailAlloc_5619_; 
v_reuseFailAlloc_5619_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5619_, 0, v_a_5612_);
v___x_5617_ = v_reuseFailAlloc_5619_;
goto v_reusejp_5616_;
}
v_reusejp_5616_:
{
lean_object* v___x_5618_; 
v___x_5618_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5618_, 0, v___x_5617_);
return v___x_5618_;
}
}
}
else
{
lean_object* v___x_5622_; uint8_t v_isShared_5623_; uint8_t v_isSharedCheck_5634_; 
v_isSharedCheck_5634_ = !lean_is_exclusive(v_x_5610_);
if (v_isSharedCheck_5634_ == 0)
{
lean_object* v_unused_5635_; 
v_unused_5635_ = lean_ctor_get(v_x_5610_, 0);
lean_dec(v_unused_5635_);
v___x_5622_ = v_x_5610_;
v_isShared_5623_ = v_isSharedCheck_5634_;
goto v_resetjp_5621_;
}
else
{
lean_dec(v_x_5610_);
v___x_5622_ = lean_box(0);
v_isShared_5623_ = v_isSharedCheck_5634_;
goto v_resetjp_5621_;
}
v_resetjp_5621_:
{
lean_object* v___x_5624_; lean_object* v___x_5626_; 
v___x_5624_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5624_, 0, v_toSend_5606_);
if (v_isShared_5623_ == 0)
{
lean_ctor_set(v___x_5622_, 0, v___x_5624_);
v___x_5626_ = v___x_5622_;
goto v_reusejp_5625_;
}
else
{
lean_object* v_reuseFailAlloc_5633_; 
v_reuseFailAlloc_5633_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5633_, 0, v___x_5624_);
v___x_5626_ = v_reuseFailAlloc_5633_;
goto v_reusejp_5625_;
}
v_reusejp_5625_:
{
lean_object* v___x_5627_; uint8_t v___x_5628_; lean_object* v___x_5629_; lean_object* v___x_5630_; lean_object* v___x_5631_; lean_object* v___x_5632_; 
v___x_5627_ = lean_unsigned_to_nat(0u);
v___x_5628_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_Consumer_resolve(v_val_5607_, v___x_5626_);
v___x_5629_ = lean_box(v___x_5628_);
v___x_5630_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5630_, 0, v___x_5629_);
v___x_5631_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5631_, 0, v___x_5630_);
v___x_5632_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5627_, v___y_5608_, v___x_5631_, v___f_5609_);
return v___x_5632_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__3___boxed(lean_object* v_toSend_5636_, lean_object* v_val_5637_, lean_object* v___y_5638_, lean_object* v___f_5639_, lean_object* v_x_5640_, lean_object* v___y_5641_){
_start:
{
uint8_t v___y_5323__boxed_5642_; lean_object* v_res_5643_; 
v___y_5323__boxed_5642_ = lean_unbox(v___y_5638_);
v_res_5643_ = l_Std_Http_Body_Stream_trySend___lam__3(v_toSend_5636_, v_val_5637_, v___y_5323__boxed_5642_, v___f_5639_, v_x_5640_);
lean_dec_ref(v_val_5637_);
return v_res_5643_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__4(lean_object* v_toSend_5650_, uint8_t v___y_5651_, lean_object* v___f_5652_, lean_object* v___y_5653_, lean_object* v_x_5654_){
_start:
{
if (lean_obj_tag(v_x_5654_) == 0)
{
lean_object* v_a_5656_; lean_object* v___x_5658_; uint8_t v_isShared_5659_; uint8_t v_isSharedCheck_5664_; 
lean_dec_ref(v___f_5652_);
lean_dec_ref(v_toSend_5650_);
v_a_5656_ = lean_ctor_get(v_x_5654_, 0);
v_isSharedCheck_5664_ = !lean_is_exclusive(v_x_5654_);
if (v_isSharedCheck_5664_ == 0)
{
v___x_5658_ = v_x_5654_;
v_isShared_5659_ = v_isSharedCheck_5664_;
goto v_resetjp_5657_;
}
else
{
lean_inc(v_a_5656_);
lean_dec(v_x_5654_);
v___x_5658_ = lean_box(0);
v_isShared_5659_ = v_isSharedCheck_5664_;
goto v_resetjp_5657_;
}
v_resetjp_5657_:
{
lean_object* v___x_5661_; 
if (v_isShared_5659_ == 0)
{
v___x_5661_ = v___x_5658_;
goto v_reusejp_5660_;
}
else
{
lean_object* v_reuseFailAlloc_5663_; 
v_reuseFailAlloc_5663_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5663_, 0, v_a_5656_);
v___x_5661_ = v_reuseFailAlloc_5663_;
goto v_reusejp_5660_;
}
v_reusejp_5660_:
{
lean_object* v___x_5662_; 
v___x_5662_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5662_, 0, v___x_5661_);
return v___x_5662_;
}
}
}
else
{
lean_object* v_a_5665_; lean_object* v___x_5667_; uint8_t v_isShared_5668_; uint8_t v_isSharedCheck_5701_; 
v_a_5665_ = lean_ctor_get(v_x_5654_, 0);
v_isSharedCheck_5701_ = !lean_is_exclusive(v_x_5654_);
if (v_isSharedCheck_5701_ == 0)
{
v___x_5667_ = v_x_5654_;
v_isShared_5668_ = v_isSharedCheck_5701_;
goto v_resetjp_5666_;
}
else
{
lean_inc(v_a_5665_);
lean_dec(v_x_5654_);
v___x_5667_ = lean_box(0);
v_isShared_5668_ = v_isSharedCheck_5701_;
goto v_resetjp_5666_;
}
v_resetjp_5666_:
{
lean_object* v_ended_5669_; 
v_ended_5669_ = lean_ctor_get(v_a_5665_, 4);
lean_inc(v_ended_5669_);
if (lean_obj_tag(v_ended_5669_) == 0)
{
lean_object* v_pendingConsumer_5670_; 
v_pendingConsumer_5670_ = lean_ctor_get(v_a_5665_, 1);
lean_inc(v_pendingConsumer_5670_);
if (lean_obj_tag(v_pendingConsumer_5670_) == 1)
{
lean_object* v_pendingProducer_5671_; lean_object* v_interestWaiter_5672_; lean_object* v_closedWaiter_5673_; lean_object* v_knownSize_5674_; lean_object* v_pendingIncomplete_5675_; uint8_t v_closeAfterProducer_5676_; lean_object* v___x_5678_; uint8_t v_isShared_5679_; uint8_t v_isSharedCheck_5691_; 
lean_del_object(v___x_5667_);
v_pendingProducer_5671_ = lean_ctor_get(v_a_5665_, 0);
v_interestWaiter_5672_ = lean_ctor_get(v_a_5665_, 2);
v_closedWaiter_5673_ = lean_ctor_get(v_a_5665_, 3);
v_knownSize_5674_ = lean_ctor_get(v_a_5665_, 5);
v_pendingIncomplete_5675_ = lean_ctor_get(v_a_5665_, 6);
v_closeAfterProducer_5676_ = lean_ctor_get_uint8(v_a_5665_, sizeof(void*)*7);
v_isSharedCheck_5691_ = !lean_is_exclusive(v_a_5665_);
if (v_isSharedCheck_5691_ == 0)
{
lean_object* v_unused_5692_; lean_object* v_unused_5693_; 
v_unused_5692_ = lean_ctor_get(v_a_5665_, 4);
lean_dec(v_unused_5692_);
v_unused_5693_ = lean_ctor_get(v_a_5665_, 1);
lean_dec(v_unused_5693_);
v___x_5678_ = v_a_5665_;
v_isShared_5679_ = v_isSharedCheck_5691_;
goto v_resetjp_5677_;
}
else
{
lean_inc(v_pendingIncomplete_5675_);
lean_inc(v_knownSize_5674_);
lean_inc(v_closedWaiter_5673_);
lean_inc(v_interestWaiter_5672_);
lean_inc(v_pendingProducer_5671_);
lean_dec(v_a_5665_);
v___x_5678_ = lean_box(0);
v_isShared_5679_ = v_isSharedCheck_5691_;
goto v_resetjp_5677_;
}
v_resetjp_5677_:
{
lean_object* v_val_5680_; lean_object* v___x_5681_; lean_object* v___f_5682_; lean_object* v___x_5683_; lean_object* v___x_5685_; 
v_val_5680_ = lean_ctor_get(v_pendingConsumer_5670_, 0);
lean_inc(v_val_5680_);
lean_dec_ref_known(v_pendingConsumer_5670_, 1);
v___x_5681_ = lean_box(v___y_5651_);
v___f_5682_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_trySend___lam__3___boxed), 6, 4);
lean_closure_set(v___f_5682_, 0, v_toSend_5650_);
lean_closure_set(v___f_5682_, 1, v_val_5680_);
lean_closure_set(v___f_5682_, 2, v___x_5681_);
lean_closure_set(v___f_5682_, 3, v___f_5652_);
v___x_5683_ = lean_box(0);
if (v_isShared_5679_ == 0)
{
lean_ctor_set(v___x_5678_, 1, v___x_5683_);
v___x_5685_ = v___x_5678_;
goto v_reusejp_5684_;
}
else
{
lean_object* v_reuseFailAlloc_5690_; 
v_reuseFailAlloc_5690_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_5690_, 0, v_pendingProducer_5671_);
lean_ctor_set(v_reuseFailAlloc_5690_, 1, v___x_5683_);
lean_ctor_set(v_reuseFailAlloc_5690_, 2, v_interestWaiter_5672_);
lean_ctor_set(v_reuseFailAlloc_5690_, 3, v_closedWaiter_5673_);
lean_ctor_set(v_reuseFailAlloc_5690_, 4, v_ended_5669_);
lean_ctor_set(v_reuseFailAlloc_5690_, 5, v_knownSize_5674_);
lean_ctor_set(v_reuseFailAlloc_5690_, 6, v_pendingIncomplete_5675_);
lean_ctor_set_uint8(v_reuseFailAlloc_5690_, sizeof(void*)*7, v_closeAfterProducer_5676_);
v___x_5685_ = v_reuseFailAlloc_5690_;
goto v_reusejp_5684_;
}
v_reusejp_5684_:
{
lean_object* v___x_5686_; lean_object* v___x_5687_; lean_object* v___x_5688_; lean_object* v___x_5689_; 
v___x_5686_ = lean_unsigned_to_nat(0u);
v___x_5687_ = lean_st_ref_swap(v___y_5653_, v___x_5685_);
lean_dec(v___x_5687_);
v___x_5688_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_5689_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5686_, v___y_5651_, v___x_5688_, v___f_5682_);
return v___x_5689_;
}
}
}
else
{
lean_object* v___x_5694_; lean_object* v___x_5696_; 
lean_dec(v_pendingConsumer_5670_);
lean_dec(v_a_5665_);
lean_dec_ref(v___f_5652_);
lean_dec_ref(v_toSend_5650_);
v___x_5694_ = lean_box(v___y_5651_);
if (v_isShared_5668_ == 0)
{
lean_ctor_set(v___x_5667_, 0, v___x_5694_);
v___x_5696_ = v___x_5667_;
goto v_reusejp_5695_;
}
else
{
lean_object* v_reuseFailAlloc_5699_; 
v_reuseFailAlloc_5699_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5699_, 0, v___x_5694_);
v___x_5696_ = v_reuseFailAlloc_5699_;
goto v_reusejp_5695_;
}
v_reusejp_5695_:
{
lean_object* v___x_5697_; lean_object* v___x_5698_; 
v___x_5697_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5697_, 0, v___x_5696_);
v___x_5698_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5698_, 0, v___x_5697_);
return v___x_5698_;
}
}
}
else
{
lean_object* v___x_5700_; 
lean_dec_ref_known(v_ended_5669_, 1);
lean_del_object(v___x_5667_);
lean_dec(v_a_5665_);
lean_dec_ref(v___f_5652_);
lean_dec_ref(v_toSend_5650_);
v___x_5700_ = ((lean_object*)(l_Std_Http_Body_Stream_trySend___lam__4___closed__2));
return v___x_5700_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__4___boxed(lean_object* v_toSend_5702_, lean_object* v___y_5703_, lean_object* v___f_5704_, lean_object* v___y_5705_, lean_object* v_x_5706_, lean_object* v___y_5707_){
_start:
{
uint8_t v___y_5405__boxed_5708_; lean_object* v_res_5709_; 
v___y_5405__boxed_5708_ = lean_unbox(v___y_5703_);
v_res_5709_ = l_Std_Http_Body_Stream_trySend___lam__4(v_toSend_5702_, v___y_5405__boxed_5708_, v___f_5704_, v___y_5705_, v_x_5706_);
lean_dec(v___y_5705_);
return v_res_5709_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__5(lean_object* v___y_5710_, uint8_t v___y_5711_, lean_object* v___f_5712_, lean_object* v_x_5713_){
_start:
{
if (lean_obj_tag(v_x_5713_) == 0)
{
lean_object* v_a_5715_; lean_object* v___x_5717_; uint8_t v_isShared_5718_; uint8_t v_isSharedCheck_5723_; 
lean_dec_ref(v___f_5712_);
v_a_5715_ = lean_ctor_get(v_x_5713_, 0);
v_isSharedCheck_5723_ = !lean_is_exclusive(v_x_5713_);
if (v_isSharedCheck_5723_ == 0)
{
v___x_5717_ = v_x_5713_;
v_isShared_5718_ = v_isSharedCheck_5723_;
goto v_resetjp_5716_;
}
else
{
lean_inc(v_a_5715_);
lean_dec(v_x_5713_);
v___x_5717_ = lean_box(0);
v_isShared_5718_ = v_isSharedCheck_5723_;
goto v_resetjp_5716_;
}
v_resetjp_5716_:
{
lean_object* v___x_5720_; 
if (v_isShared_5718_ == 0)
{
v___x_5720_ = v___x_5717_;
goto v_reusejp_5719_;
}
else
{
lean_object* v_reuseFailAlloc_5722_; 
v_reuseFailAlloc_5722_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5722_, 0, v_a_5715_);
v___x_5720_ = v_reuseFailAlloc_5722_;
goto v_reusejp_5719_;
}
v_reusejp_5719_:
{
lean_object* v___x_5721_; 
v___x_5721_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5721_, 0, v___x_5720_);
return v___x_5721_;
}
}
}
else
{
lean_object* v___x_5725_; uint8_t v_isShared_5726_; uint8_t v_isSharedCheck_5734_; 
v_isSharedCheck_5734_ = !lean_is_exclusive(v_x_5713_);
if (v_isSharedCheck_5734_ == 0)
{
lean_object* v_unused_5735_; 
v_unused_5735_ = lean_ctor_get(v_x_5713_, 0);
lean_dec(v_unused_5735_);
v___x_5725_ = v_x_5713_;
v_isShared_5726_ = v_isSharedCheck_5734_;
goto v_resetjp_5724_;
}
else
{
lean_dec(v_x_5713_);
v___x_5725_ = lean_box(0);
v_isShared_5726_ = v_isSharedCheck_5734_;
goto v_resetjp_5724_;
}
v_resetjp_5724_:
{
lean_object* v___x_5727_; lean_object* v___x_5728_; lean_object* v___x_5730_; 
v___x_5727_ = lean_unsigned_to_nat(0u);
v___x_5728_ = lean_st_ref_get(v___y_5710_);
if (v_isShared_5726_ == 0)
{
lean_ctor_set(v___x_5725_, 0, v___x_5728_);
v___x_5730_ = v___x_5725_;
goto v_reusejp_5729_;
}
else
{
lean_object* v_reuseFailAlloc_5733_; 
v_reuseFailAlloc_5733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5733_, 0, v___x_5728_);
v___x_5730_ = v_reuseFailAlloc_5733_;
goto v_reusejp_5729_;
}
v_reusejp_5729_:
{
lean_object* v___x_5731_; lean_object* v___x_5732_; 
v___x_5731_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5731_, 0, v___x_5730_);
v___x_5732_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5727_, v___y_5711_, v___x_5731_, v___f_5712_);
return v___x_5732_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__5___boxed(lean_object* v___y_5736_, lean_object* v___y_5737_, lean_object* v___f_5738_, lean_object* v_x_5739_, lean_object* v___y_5740_){
_start:
{
uint8_t v___y_5504__boxed_5741_; lean_object* v_res_5742_; 
v___y_5504__boxed_5741_ = lean_unbox(v___y_5737_);
v_res_5742_ = l_Std_Http_Body_Stream_trySend___lam__5(v___y_5736_, v___y_5504__boxed_5741_, v___f_5738_, v_x_5739_);
lean_dec(v___y_5736_);
return v_res_5742_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__6(lean_object* v_toSend_5743_, uint8_t v___y_5744_, lean_object* v___f_5745_, lean_object* v___y_5746_){
_start:
{
lean_object* v___x_5748_; lean_object* v___f_5749_; lean_object* v___x_5750_; lean_object* v___f_5751_; lean_object* v___x_5752_; lean_object* v___f_5753_; lean_object* v___x_5754_; uint8_t v___x_5755_; lean_object* v___x_5756_; lean_object* v___x_5757_; 
v___x_5748_ = lean_box(v___y_5744_);
lean_inc_ref(v_toSend_5743_);
lean_inc_n(v___y_5746_, 3);
v___f_5749_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_trySend___lam__2___boxed), 6, 4);
lean_closure_set(v___f_5749_, 0, v___y_5746_);
lean_closure_set(v___f_5749_, 1, v_toSend_5743_);
lean_closure_set(v___f_5749_, 2, v___x_5748_);
lean_closure_set(v___f_5749_, 3, v___f_5745_);
v___x_5750_ = lean_box(v___y_5744_);
v___f_5751_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_trySend___lam__4___boxed), 6, 4);
lean_closure_set(v___f_5751_, 0, v_toSend_5743_);
lean_closure_set(v___f_5751_, 1, v___x_5750_);
lean_closure_set(v___f_5751_, 2, v___f_5749_);
lean_closure_set(v___f_5751_, 3, v___y_5746_);
v___x_5752_ = lean_box(v___y_5744_);
v___f_5753_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_trySend___lam__5___boxed), 5, 3);
lean_closure_set(v___f_5753_, 0, v___y_5746_);
lean_closure_set(v___f_5753_, 1, v___x_5752_);
lean_closure_set(v___f_5753_, 2, v___f_5751_);
v___x_5754_ = lean_unsigned_to_nat(0u);
v___x_5755_ = 0;
v___x_5756_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_5746_);
v___x_5757_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5754_, v___x_5755_, v___x_5756_, v___f_5753_);
return v___x_5757_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__6___boxed(lean_object* v_toSend_5758_, lean_object* v___y_5759_, lean_object* v___f_5760_, lean_object* v___y_5761_, lean_object* v___y_5762_){
_start:
{
uint8_t v___y_5561__boxed_5763_; lean_object* v_res_5764_; 
v___y_5561__boxed_5763_ = lean_unbox(v___y_5759_);
v_res_5764_ = l_Std_Http_Body_Stream_trySend___lam__6(v_toSend_5758_, v___y_5561__boxed_5763_, v___f_5760_, v___y_5761_);
lean_dec(v___y_5761_);
return v_res_5764_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__7(lean_object* v_stream_5773_, lean_object* v___f_5774_, lean_object* v_toSend_5775_){
_start:
{
lean_object* v_data_5777_; lean_object* v_extensions_5778_; uint8_t v___x_5779_; lean_object* v___f_5780_; uint8_t v___y_5782_; 
v_data_5777_ = lean_ctor_get(v_toSend_5775_, 0);
v_extensions_5778_ = lean_ctor_get(v_toSend_5775_, 1);
v___x_5779_ = l_ByteArray_isEmpty(v_data_5777_);
v___f_5780_ = ((lean_object*)(l_Std_Http_Body_Stream_trySend___lam__7___closed__0));
if (v___x_5779_ == 0)
{
v___y_5782_ = v___x_5779_;
goto v___jp_5781_;
}
else
{
lean_object* v___x_5788_; lean_object* v___x_5789_; uint8_t v___x_5790_; 
v___x_5788_ = lean_array_get_size(v_extensions_5778_);
v___x_5789_ = lean_unsigned_to_nat(0u);
v___x_5790_ = lean_nat_dec_eq(v___x_5788_, v___x_5789_);
if (v___x_5790_ == 0)
{
v___y_5782_ = v___x_5790_;
goto v___jp_5781_;
}
else
{
lean_object* v___x_5791_; 
lean_dec_ref(v_toSend_5775_);
lean_dec_ref(v___f_5774_);
lean_dec_ref(v_stream_5773_);
v___x_5791_ = ((lean_object*)(l_Std_Http_Body_Stream_trySend___lam__7___closed__2));
return v___x_5791_;
}
}
v___jp_5781_:
{
lean_object* v___x_5783_; lean_object* v___f_5784_; lean_object* v___x_5785_; lean_object* v___x_5786_; lean_object* v___x_5787_; 
v___x_5783_ = lean_box(v___y_5782_);
v___f_5784_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_trySend___lam__6___boxed), 5, 3);
lean_closure_set(v___f_5784_, 0, v_toSend_5775_);
lean_closure_set(v___f_5784_, 1, v___x_5783_);
lean_closure_set(v___f_5784_, 2, v___f_5780_);
v___x_5785_ = lean_unsigned_to_nat(0u);
v___x_5786_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_5773_, v___f_5784_);
v___x_5787_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5785_, v___y_5782_, v___x_5786_, v___f_5774_);
return v___x_5787_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__7___boxed(lean_object* v_stream_5792_, lean_object* v___f_5793_, lean_object* v_toSend_5794_, lean_object* v___y_5795_){
_start:
{
lean_object* v_res_5796_; 
v_res_5796_ = l_Std_Http_Body_Stream_trySend___lam__7(v_stream_5792_, v___f_5793_, v_toSend_5794_);
return v_res_5796_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__8(lean_object* v___f_5797_, lean_object* v_x_5798_){
_start:
{
if (lean_obj_tag(v_x_5798_) == 0)
{
lean_object* v_a_5800_; lean_object* v___x_5802_; uint8_t v_isShared_5803_; uint8_t v_isSharedCheck_5808_; 
lean_dec_ref(v___f_5797_);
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
lean_object* v_a_5809_; lean_object* v___x_5810_; 
v_a_5809_ = lean_ctor_get(v_x_5798_, 0);
lean_inc(v_a_5809_);
lean_dec_ref_known(v_x_5798_, 1);
v___x_5810_ = lean_apply_2(v___f_5797_, v_a_5809_, lean_box(0));
return v___x_5810_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__8___boxed(lean_object* v___f_5811_, lean_object* v_x_5812_, lean_object* v___y_5813_){
_start:
{
lean_object* v_res_5814_; 
v_res_5814_ = l_Std_Http_Body_Stream_trySend___lam__8(v___f_5811_, v_x_5812_);
return v_res_5814_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__10(lean_object* v___f_5815_, lean_object* v___f_5816_, lean_object* v_x_5817_){
_start:
{
if (lean_obj_tag(v_x_5817_) == 0)
{
lean_object* v_a_5819_; lean_object* v___x_5821_; uint8_t v_isShared_5822_; uint8_t v_isSharedCheck_5827_; 
lean_dec_ref(v___f_5816_);
lean_dec_ref(v___f_5815_);
v_a_5819_ = lean_ctor_get(v_x_5817_, 0);
v_isSharedCheck_5827_ = !lean_is_exclusive(v_x_5817_);
if (v_isSharedCheck_5827_ == 0)
{
v___x_5821_ = v_x_5817_;
v_isShared_5822_ = v_isSharedCheck_5827_;
goto v_resetjp_5820_;
}
else
{
lean_inc(v_a_5819_);
lean_dec(v_x_5817_);
v___x_5821_ = lean_box(0);
v_isShared_5822_ = v_isSharedCheck_5827_;
goto v_resetjp_5820_;
}
v_resetjp_5820_:
{
lean_object* v___x_5824_; 
if (v_isShared_5822_ == 0)
{
v___x_5824_ = v___x_5821_;
goto v_reusejp_5823_;
}
else
{
lean_object* v_reuseFailAlloc_5826_; 
v_reuseFailAlloc_5826_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5826_, 0, v_a_5819_);
v___x_5824_ = v_reuseFailAlloc_5826_;
goto v_reusejp_5823_;
}
v_reusejp_5823_:
{
lean_object* v___x_5825_; 
v___x_5825_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5825_, 0, v___x_5824_);
return v___x_5825_;
}
}
}
else
{
lean_object* v_a_5828_; 
v_a_5828_ = lean_ctor_get(v_x_5817_, 0);
lean_inc(v_a_5828_);
lean_dec_ref_known(v_x_5817_, 1);
if (lean_obj_tag(v_a_5828_) == 0)
{
lean_object* v_a_5829_; lean_object* v___x_5831_; uint8_t v_isShared_5832_; uint8_t v_isSharedCheck_5840_; 
lean_dec_ref(v___f_5816_);
v_a_5829_ = lean_ctor_get(v_a_5828_, 0);
v_isSharedCheck_5840_ = !lean_is_exclusive(v_a_5828_);
if (v_isSharedCheck_5840_ == 0)
{
v___x_5831_ = v_a_5828_;
v_isShared_5832_ = v_isSharedCheck_5840_;
goto v_resetjp_5830_;
}
else
{
lean_inc(v_a_5829_);
lean_dec(v_a_5828_);
v___x_5831_ = lean_box(0);
v_isShared_5832_ = v_isSharedCheck_5840_;
goto v_resetjp_5830_;
}
v_resetjp_5830_:
{
lean_object* v___x_5833_; uint8_t v___x_5834_; lean_object* v___x_5836_; 
v___x_5833_ = lean_unsigned_to_nat(0u);
v___x_5834_ = 0;
if (v_isShared_5832_ == 0)
{
v___x_5836_ = v___x_5831_;
goto v_reusejp_5835_;
}
else
{
lean_object* v_reuseFailAlloc_5839_; 
v_reuseFailAlloc_5839_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5839_, 0, v_a_5829_);
v___x_5836_ = v_reuseFailAlloc_5839_;
goto v_reusejp_5835_;
}
v_reusejp_5835_:
{
lean_object* v___x_5837_; lean_object* v___x_5838_; 
v___x_5837_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5837_, 0, v___x_5836_);
v___x_5838_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5833_, v___x_5834_, v___x_5837_, v___f_5815_);
return v___x_5838_;
}
}
}
else
{
lean_object* v_a_5841_; lean_object* v___x_5843_; uint8_t v_isShared_5844_; uint8_t v_isSharedCheck_5860_; 
lean_dec_ref(v___f_5815_);
v_a_5841_ = lean_ctor_get(v_a_5828_, 0);
v_isSharedCheck_5860_ = !lean_is_exclusive(v_a_5828_);
if (v_isSharedCheck_5860_ == 0)
{
v___x_5843_ = v_a_5828_;
v_isShared_5844_ = v_isSharedCheck_5860_;
goto v_resetjp_5842_;
}
else
{
lean_inc(v_a_5841_);
lean_dec(v_a_5828_);
v___x_5843_ = lean_box(0);
v_isShared_5844_ = v_isSharedCheck_5860_;
goto v_resetjp_5842_;
}
v_resetjp_5842_:
{
if (lean_obj_tag(v_a_5841_) == 0)
{
lean_object* v___x_5845_; 
lean_del_object(v___x_5843_);
lean_dec_ref(v___f_5816_);
v___x_5845_ = ((lean_object*)(l_Std_Http_Body_Stream_trySend___lam__7___closed__2));
return v___x_5845_;
}
else
{
lean_object* v_val_5846_; lean_object* v___x_5848_; uint8_t v_isShared_5849_; uint8_t v_isSharedCheck_5859_; 
v_val_5846_ = lean_ctor_get(v_a_5841_, 0);
v_isSharedCheck_5859_ = !lean_is_exclusive(v_a_5841_);
if (v_isSharedCheck_5859_ == 0)
{
v___x_5848_ = v_a_5841_;
v_isShared_5849_ = v_isSharedCheck_5859_;
goto v_resetjp_5847_;
}
else
{
lean_inc(v_val_5846_);
lean_dec(v_a_5841_);
v___x_5848_ = lean_box(0);
v_isShared_5849_ = v_isSharedCheck_5859_;
goto v_resetjp_5847_;
}
v_resetjp_5847_:
{
lean_object* v___x_5850_; uint8_t v___x_5851_; lean_object* v___x_5853_; 
v___x_5850_ = lean_unsigned_to_nat(0u);
v___x_5851_ = 0;
if (v_isShared_5844_ == 0)
{
lean_ctor_set(v___x_5843_, 0, v_val_5846_);
v___x_5853_ = v___x_5843_;
goto v_reusejp_5852_;
}
else
{
lean_object* v_reuseFailAlloc_5858_; 
v_reuseFailAlloc_5858_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5858_, 0, v_val_5846_);
v___x_5853_ = v_reuseFailAlloc_5858_;
goto v_reusejp_5852_;
}
v_reusejp_5852_:
{
lean_object* v___x_5855_; 
if (v_isShared_5849_ == 0)
{
lean_ctor_set_tag(v___x_5848_, 0);
lean_ctor_set(v___x_5848_, 0, v___x_5853_);
v___x_5855_ = v___x_5848_;
goto v_reusejp_5854_;
}
else
{
lean_object* v_reuseFailAlloc_5857_; 
v_reuseFailAlloc_5857_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5857_, 0, v___x_5853_);
v___x_5855_ = v_reuseFailAlloc_5857_;
goto v_reusejp_5854_;
}
v_reusejp_5854_:
{
lean_object* v___x_5856_; 
v___x_5856_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5850_, v___x_5851_, v___x_5855_, v___f_5816_);
return v___x_5856_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___lam__10___boxed(lean_object* v___f_5861_, lean_object* v___f_5862_, lean_object* v_x_5863_, lean_object* v___y_5864_){
_start:
{
lean_object* v_res_5865_; 
v_res_5865_ = l_Std_Http_Body_Stream_trySend___lam__10(v___f_5861_, v___f_5862_, v_x_5863_);
return v_res_5865_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend(lean_object* v_stream_5867_, lean_object* v_chunk_5868_, uint8_t v_incomplete_5869_){
_start:
{
lean_object* v___f_5871_; lean_object* v___f_5872_; lean_object* v___f_5873_; lean_object* v___f_5874_; lean_object* v___x_5875_; uint8_t v___x_5876_; lean_object* v___x_5877_; lean_object* v___x_5878_; lean_object* v___x_5879_; lean_object* v___x_5880_; 
v___f_5871_ = ((lean_object*)(l_Std_Http_Body_Stream_trySend___closed__0));
lean_inc_ref(v_stream_5867_);
v___f_5872_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_trySend___lam__7___boxed), 4, 2);
lean_closure_set(v___f_5872_, 0, v_stream_5867_);
lean_closure_set(v___f_5872_, 1, v___f_5871_);
v___f_5873_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_trySend___lam__8___boxed), 3, 1);
lean_closure_set(v___f_5873_, 0, v___f_5872_);
lean_inc_ref(v___f_5873_);
v___f_5874_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_trySend___lam__10___boxed), 4, 2);
lean_closure_set(v___f_5874_, 0, v___f_5873_);
lean_closure_set(v___f_5874_, 1, v___f_5873_);
v___x_5875_ = lean_unsigned_to_nat(0u);
v___x_5876_ = 0;
v___x_5877_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Stream_collapseForSend(v_stream_5867_, v_chunk_5868_, v_incomplete_5869_);
v___x_5878_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5878_, 0, v___x_5877_);
v___x_5879_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5879_, 0, v___x_5878_);
v___x_5880_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5875_, v___x_5876_, v___x_5879_, v___f_5874_);
return v___x_5880_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_trySend___boxed(lean_object* v_stream_5881_, lean_object* v_chunk_5882_, lean_object* v_incomplete_5883_, lean_object* v_a_5884_){
_start:
{
uint8_t v_incomplete_boxed_5885_; lean_object* v_res_5886_; 
v_incomplete_boxed_5885_ = lean_unbox(v_incomplete_5883_);
v_res_5886_ = l_Std_Http_Body_Stream_trySend(v_stream_5881_, v_chunk_5882_, v_incomplete_boxed_5885_);
return v_res_5886_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0___lam__0(lean_object* v_x_5887_){
_start:
{
uint8_t v___y_5890_; 
if (lean_obj_tag(v_x_5887_) == 0)
{
lean_object* v_a_5894_; lean_object* v___x_5896_; uint8_t v_isShared_5897_; uint8_t v_isSharedCheck_5902_; 
v_a_5894_ = lean_ctor_get(v_x_5887_, 0);
v_isSharedCheck_5902_ = !lean_is_exclusive(v_x_5887_);
if (v_isSharedCheck_5902_ == 0)
{
v___x_5896_ = v_x_5887_;
v_isShared_5897_ = v_isSharedCheck_5902_;
goto v_resetjp_5895_;
}
else
{
lean_inc(v_a_5894_);
lean_dec(v_x_5887_);
v___x_5896_ = lean_box(0);
v_isShared_5897_ = v_isSharedCheck_5902_;
goto v_resetjp_5895_;
}
v_resetjp_5895_:
{
lean_object* v___x_5899_; 
if (v_isShared_5897_ == 0)
{
v___x_5899_ = v___x_5896_;
goto v_reusejp_5898_;
}
else
{
lean_object* v_reuseFailAlloc_5901_; 
v_reuseFailAlloc_5901_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5901_, 0, v_a_5894_);
v___x_5899_ = v_reuseFailAlloc_5901_;
goto v_reusejp_5898_;
}
v_reusejp_5898_:
{
lean_object* v___x_5900_; 
v___x_5900_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5900_, 0, v___x_5899_);
return v___x_5900_;
}
}
}
else
{
lean_object* v_a_5903_; lean_object* v_pendingConsumer_5904_; 
v_a_5903_ = lean_ctor_get(v_x_5887_, 0);
lean_inc(v_a_5903_);
lean_dec_ref_known(v_x_5887_, 1);
v_pendingConsumer_5904_ = lean_ctor_get(v_a_5903_, 1);
lean_inc(v_pendingConsumer_5904_);
lean_dec(v_a_5903_);
if (lean_obj_tag(v_pendingConsumer_5904_) == 0)
{
uint8_t v___x_5905_; 
v___x_5905_ = 0;
v___y_5890_ = v___x_5905_;
goto v___jp_5889_;
}
else
{
uint8_t v___x_5906_; 
lean_dec_ref_known(v_pendingConsumer_5904_, 1);
v___x_5906_ = 1;
v___y_5890_ = v___x_5906_;
goto v___jp_5889_;
}
}
v___jp_5889_:
{
lean_object* v___x_5891_; lean_object* v___x_5892_; lean_object* v___x_5893_; 
v___x_5891_ = lean_box(v___y_5890_);
v___x_5892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5892_, 0, v___x_5891_);
v___x_5893_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5893_, 0, v___x_5892_);
return v___x_5893_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0___lam__0___boxed(lean_object* v_x_5907_, lean_object* v___y_5908_){
_start:
{
lean_object* v_res_5909_; 
v_res_5909_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0___lam__0(v_x_5907_);
return v_res_5909_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0(lean_object* v_a_5911_){
_start:
{
lean_object* v___f_5913_; lean_object* v___x_5914_; uint8_t v___x_5915_; lean_object* v___x_5916_; lean_object* v___x_5917_; lean_object* v___x_5918_; lean_object* v___x_5919_; 
v___f_5913_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0___closed__0));
v___x_5914_ = lean_unsigned_to_nat(0u);
v___x_5915_ = 0;
v___x_5916_ = lean_st_ref_get(v_a_5911_);
v___x_5917_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5917_, 0, v___x_5916_);
v___x_5918_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5918_, 0, v___x_5917_);
v___x_5919_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5914_, v___x_5915_, v___x_5918_, v___f_5913_);
return v___x_5919_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0___boxed(lean_object* v_a_5920_, lean_object* v___y_5921_){
_start:
{
lean_object* v_res_5922_; 
v_res_5922_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0(v_a_5920_);
lean_dec(v_a_5920_);
return v_res_5922_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_hasInterest___lam__0(lean_object* v___y_5923_, lean_object* v_x_5924_){
_start:
{
if (lean_obj_tag(v_x_5924_) == 0)
{
lean_object* v_a_5926_; lean_object* v___x_5928_; uint8_t v_isShared_5929_; uint8_t v_isSharedCheck_5934_; 
v_a_5926_ = lean_ctor_get(v_x_5924_, 0);
v_isSharedCheck_5934_ = !lean_is_exclusive(v_x_5924_);
if (v_isSharedCheck_5934_ == 0)
{
v___x_5928_ = v_x_5924_;
v_isShared_5929_ = v_isSharedCheck_5934_;
goto v_resetjp_5927_;
}
else
{
lean_inc(v_a_5926_);
lean_dec(v_x_5924_);
v___x_5928_ = lean_box(0);
v_isShared_5929_ = v_isSharedCheck_5934_;
goto v_resetjp_5927_;
}
v_resetjp_5927_:
{
lean_object* v___x_5931_; 
if (v_isShared_5929_ == 0)
{
v___x_5931_ = v___x_5928_;
goto v_reusejp_5930_;
}
else
{
lean_object* v_reuseFailAlloc_5933_; 
v_reuseFailAlloc_5933_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5933_, 0, v_a_5926_);
v___x_5931_ = v_reuseFailAlloc_5933_;
goto v_reusejp_5930_;
}
v_reusejp_5930_:
{
lean_object* v___x_5932_; 
v___x_5932_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5932_, 0, v___x_5931_);
return v___x_5932_;
}
}
}
else
{
lean_object* v___x_5935_; 
lean_dec_ref_known(v_x_5924_, 1);
v___x_5935_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_hasInterest_x27___at___00Std_Http_Body_Stream_hasInterest_spec__0(v___y_5923_);
return v___x_5935_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_hasInterest___lam__0___boxed(lean_object* v___y_5936_, lean_object* v_x_5937_, lean_object* v___y_5938_){
_start:
{
lean_object* v_res_5939_; 
v_res_5939_ = l_Std_Http_Body_Stream_hasInterest___lam__0(v___y_5936_, v_x_5937_);
lean_dec(v___y_5936_);
return v_res_5939_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_hasInterest___lam__1(lean_object* v___y_5940_){
_start:
{
lean_object* v___f_5942_; lean_object* v___x_5943_; uint8_t v___x_5944_; lean_object* v___x_5945_; lean_object* v___x_5946_; 
lean_inc(v___y_5940_);
v___f_5942_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_hasInterest___lam__0___boxed), 3, 1);
lean_closure_set(v___f_5942_, 0, v___y_5940_);
v___x_5943_ = lean_unsigned_to_nat(0u);
v___x_5944_ = 0;
v___x_5945_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_5940_);
v___x_5946_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5943_, v___x_5944_, v___x_5945_, v___f_5942_);
return v___x_5946_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_hasInterest___lam__1___boxed(lean_object* v___y_5947_, lean_object* v___y_5948_){
_start:
{
lean_object* v_res_5949_; 
v_res_5949_ = l_Std_Http_Body_Stream_hasInterest___lam__1(v___y_5947_);
lean_dec(v___y_5947_);
return v_res_5949_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_hasInterest(lean_object* v_stream_5951_){
_start:
{
lean_object* v___f_5953_; lean_object* v___x_5954_; 
v___f_5953_ = ((lean_object*)(l_Std_Http_Body_Stream_hasInterest___closed__0));
v___x_5954_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_5951_, v___f_5953_);
return v___x_5954_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_hasInterest___boxed(lean_object* v_stream_5955_, lean_object* v_a_5956_){
_start:
{
lean_object* v_res_5957_; 
v_res_5957_ = l_Std_Http_Body_Stream_hasInterest(v_stream_5955_);
return v_res_5957_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0___lam__0(lean_object* v_lose_5958_, lean_object* v___y_5959_, uint8_t v___x_5960_, lean_object* v_promise_5961_, lean_object* v_x_5962_){
_start:
{
if (lean_obj_tag(v_x_5962_) == 0)
{
lean_object* v_a_5964_; lean_object* v___x_5966_; uint8_t v_isShared_5967_; uint8_t v_isSharedCheck_5972_; 
lean_dec_ref(v_lose_5958_);
v_a_5964_ = lean_ctor_get(v_x_5962_, 0);
v_isSharedCheck_5972_ = !lean_is_exclusive(v_x_5962_);
if (v_isSharedCheck_5972_ == 0)
{
v___x_5966_ = v_x_5962_;
v_isShared_5967_ = v_isSharedCheck_5972_;
goto v_resetjp_5965_;
}
else
{
lean_inc(v_a_5964_);
lean_dec(v_x_5962_);
v___x_5966_ = lean_box(0);
v_isShared_5967_ = v_isSharedCheck_5972_;
goto v_resetjp_5965_;
}
v_resetjp_5965_:
{
lean_object* v___x_5969_; 
if (v_isShared_5967_ == 0)
{
v___x_5969_ = v___x_5966_;
goto v_reusejp_5968_;
}
else
{
lean_object* v_reuseFailAlloc_5971_; 
v_reuseFailAlloc_5971_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5971_, 0, v_a_5964_);
v___x_5969_ = v_reuseFailAlloc_5971_;
goto v_reusejp_5968_;
}
v_reusejp_5968_:
{
lean_object* v___x_5970_; 
v___x_5970_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5970_, 0, v___x_5969_);
return v___x_5970_;
}
}
}
else
{
lean_object* v_a_5973_; lean_object* v___x_5975_; uint8_t v_isShared_5976_; uint8_t v_isSharedCheck_5986_; 
v_a_5973_ = lean_ctor_get(v_x_5962_, 0);
v_isSharedCheck_5986_ = !lean_is_exclusive(v_x_5962_);
if (v_isSharedCheck_5986_ == 0)
{
v___x_5975_ = v_x_5962_;
v_isShared_5976_ = v_isSharedCheck_5986_;
goto v_resetjp_5974_;
}
else
{
lean_inc(v_a_5973_);
lean_dec(v_x_5962_);
v___x_5975_ = lean_box(0);
v_isShared_5976_ = v_isSharedCheck_5986_;
goto v_resetjp_5974_;
}
v_resetjp_5974_:
{
uint8_t v___x_5977_; 
v___x_5977_ = lean_unbox(v_a_5973_);
lean_dec(v_a_5973_);
if (v___x_5977_ == 0)
{
lean_object* v___x_5978_; 
lean_del_object(v___x_5975_);
lean_inc(v___y_5959_);
v___x_5978_ = lean_apply_2(v_lose_5958_, v___y_5959_, lean_box(0));
return v___x_5978_;
}
else
{
lean_object* v___x_5979_; lean_object* v___x_5981_; 
lean_dec_ref(v_lose_5958_);
v___x_5979_ = lean_box(v___x_5960_);
if (v_isShared_5976_ == 0)
{
lean_ctor_set(v___x_5975_, 0, v___x_5979_);
v___x_5981_ = v___x_5975_;
goto v_reusejp_5980_;
}
else
{
lean_object* v_reuseFailAlloc_5985_; 
v_reuseFailAlloc_5985_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5985_, 0, v___x_5979_);
v___x_5981_ = v_reuseFailAlloc_5985_;
goto v_reusejp_5980_;
}
v_reusejp_5980_:
{
lean_object* v___x_5982_; lean_object* v___x_5983_; lean_object* v___x_5984_; 
v___x_5982_ = lean_io_promise_resolve(v___x_5981_, v_promise_5961_);
v___x_5983_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5983_, 0, v___x_5982_);
v___x_5984_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5984_, 0, v___x_5983_);
return v___x_5984_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0___lam__0___boxed(lean_object* v_lose_5987_, lean_object* v___y_5988_, lean_object* v___x_5989_, lean_object* v_promise_5990_, lean_object* v_x_5991_, lean_object* v___y_5992_){
_start:
{
uint8_t v___x_4309__boxed_5993_; lean_object* v_res_5994_; 
v___x_4309__boxed_5993_ = lean_unbox(v___x_5989_);
v_res_5994_ = l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0___lam__0(v_lose_5987_, v___y_5988_, v___x_4309__boxed_5993_, v_promise_5990_, v_x_5991_);
lean_dec(v_promise_5990_);
lean_dec(v___y_5988_);
return v_res_5994_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0(lean_object* v_w_5995_, lean_object* v_lose_5996_, lean_object* v___y_5997_){
_start:
{
lean_object* v_finished_5999_; lean_object* v_promise_6000_; uint8_t v___x_6001_; lean_object* v___x_6002_; lean_object* v___f_6003_; lean_object* v___x_6004_; lean_object* v___x_6005_; uint8_t v___y_6007_; uint8_t v___x_6015_; 
v_finished_5999_ = lean_ctor_get(v_w_5995_, 0);
lean_inc(v_finished_5999_);
v_promise_6000_ = lean_ctor_get(v_w_5995_, 1);
lean_inc(v_promise_6000_);
lean_dec_ref(v_w_5995_);
v___x_6001_ = 0;
v___x_6002_ = lean_box(v___x_6001_);
lean_inc(v___y_5997_);
v___f_6003_ = lean_alloc_closure((void*)(l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0___lam__0___boxed), 6, 4);
lean_closure_set(v___f_6003_, 0, v_lose_5996_);
lean_closure_set(v___f_6003_, 1, v___y_5997_);
lean_closure_set(v___f_6003_, 2, v___x_6002_);
lean_closure_set(v___f_6003_, 3, v_promise_6000_);
v___x_6004_ = lean_unsigned_to_nat(0u);
v___x_6005_ = lean_st_ref_take(v_finished_5999_);
v___x_6015_ = lean_unbox(v___x_6005_);
lean_dec(v___x_6005_);
if (v___x_6015_ == 0)
{
uint8_t v___x_6016_; 
v___x_6016_ = 1;
v___y_6007_ = v___x_6016_;
goto v___jp_6006_;
}
else
{
v___y_6007_ = v___x_6001_;
goto v___jp_6006_;
}
v___jp_6006_:
{
uint8_t v___x_6008_; lean_object* v___x_6009_; lean_object* v___x_6010_; lean_object* v___x_6011_; lean_object* v___x_6012_; lean_object* v___x_6013_; lean_object* v___x_6014_; 
v___x_6008_ = 1;
v___x_6009_ = lean_box(v___x_6008_);
v___x_6010_ = lean_st_ref_put(v_finished_5999_, v___x_6009_);
lean_dec(v_finished_5999_);
v___x_6011_ = lean_box(v___y_6007_);
v___x_6012_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6012_, 0, v___x_6011_);
v___x_6013_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6013_, 0, v___x_6012_);
v___x_6014_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6004_, v___x_6001_, v___x_6013_, v___f_6003_);
return v___x_6014_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0___boxed(lean_object* v_w_6017_, lean_object* v_lose_6018_, lean_object* v___y_6019_, lean_object* v___y_6020_){
_start:
{
lean_object* v_res_6021_; 
v_res_6021_ = l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0(v_w_6017_, v_lose_6018_, v___y_6019_);
lean_dec(v___y_6019_);
return v_res_6021_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__1(lean_object* v_w_6022_, lean_object* v_lose_6023_, lean_object* v___y_6024_){
_start:
{
lean_object* v_finished_6026_; lean_object* v_promise_6027_; uint8_t v___x_6028_; lean_object* v___x_6029_; lean_object* v___f_6030_; lean_object* v___x_6031_; uint8_t v___x_6032_; lean_object* v___x_6033_; uint8_t v___y_6035_; uint8_t v___x_6042_; 
v_finished_6026_ = lean_ctor_get(v_w_6022_, 0);
lean_inc(v_finished_6026_);
v_promise_6027_ = lean_ctor_get(v_w_6022_, 1);
lean_inc(v_promise_6027_);
lean_dec_ref(v_w_6022_);
v___x_6028_ = 1;
v___x_6029_ = lean_box(v___x_6028_);
lean_inc(v___y_6024_);
v___f_6030_ = lean_alloc_closure((void*)(l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0___lam__0___boxed), 6, 4);
lean_closure_set(v___f_6030_, 0, v_lose_6023_);
lean_closure_set(v___f_6030_, 1, v___y_6024_);
lean_closure_set(v___f_6030_, 2, v___x_6029_);
lean_closure_set(v___f_6030_, 3, v_promise_6027_);
v___x_6031_ = lean_unsigned_to_nat(0u);
v___x_6032_ = 0;
v___x_6033_ = lean_st_ref_take(v_finished_6026_);
v___x_6042_ = lean_unbox(v___x_6033_);
lean_dec(v___x_6033_);
if (v___x_6042_ == 0)
{
v___y_6035_ = v___x_6028_;
goto v___jp_6034_;
}
else
{
v___y_6035_ = v___x_6032_;
goto v___jp_6034_;
}
v___jp_6034_:
{
lean_object* v___x_6036_; lean_object* v___x_6037_; lean_object* v___x_6038_; lean_object* v___x_6039_; lean_object* v___x_6040_; lean_object* v___x_6041_; 
v___x_6036_ = lean_box(v___x_6028_);
v___x_6037_ = lean_st_ref_put(v_finished_6026_, v___x_6036_);
lean_dec(v_finished_6026_);
v___x_6038_ = lean_box(v___y_6035_);
v___x_6039_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6039_, 0, v___x_6038_);
v___x_6040_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6040_, 0, v___x_6039_);
v___x_6041_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6031_, v___x_6032_, v___x_6040_, v___f_6030_);
return v___x_6041_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__1___boxed(lean_object* v_w_6043_, lean_object* v_lose_6044_, lean_object* v___y_6045_, lean_object* v___y_6046_){
_start:
{
lean_object* v_res_6047_; 
v_res_6047_ = l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__1(v_w_6043_, v_lose_6044_, v___y_6045_);
lean_dec(v___y_6045_);
return v_res_6047_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__0(lean_object* v_x_6064_){
_start:
{
if (lean_obj_tag(v_x_6064_) == 0)
{
lean_object* v_a_6066_; lean_object* v___x_6068_; uint8_t v_isShared_6069_; uint8_t v_isSharedCheck_6074_; 
v_a_6066_ = lean_ctor_get(v_x_6064_, 0);
v_isSharedCheck_6074_ = !lean_is_exclusive(v_x_6064_);
if (v_isSharedCheck_6074_ == 0)
{
v___x_6068_ = v_x_6064_;
v_isShared_6069_ = v_isSharedCheck_6074_;
goto v_resetjp_6067_;
}
else
{
lean_inc(v_a_6066_);
lean_dec(v_x_6064_);
v___x_6068_ = lean_box(0);
v_isShared_6069_ = v_isSharedCheck_6074_;
goto v_resetjp_6067_;
}
v_resetjp_6067_:
{
lean_object* v___x_6071_; 
if (v_isShared_6069_ == 0)
{
v___x_6071_ = v___x_6068_;
goto v_reusejp_6070_;
}
else
{
lean_object* v_reuseFailAlloc_6073_; 
v_reuseFailAlloc_6073_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6073_, 0, v_a_6066_);
v___x_6071_ = v_reuseFailAlloc_6073_;
goto v_reusejp_6070_;
}
v_reusejp_6070_:
{
lean_object* v___x_6072_; 
v___x_6072_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6072_, 0, v___x_6071_);
return v___x_6072_;
}
}
}
else
{
lean_object* v_a_6075_; lean_object* v_pendingConsumer_6076_; 
v_a_6075_ = lean_ctor_get(v_x_6064_, 0);
lean_inc(v_a_6075_);
lean_dec_ref_known(v_x_6064_, 1);
v_pendingConsumer_6076_ = lean_ctor_get(v_a_6075_, 1);
if (lean_obj_tag(v_pendingConsumer_6076_) == 0)
{
lean_object* v_ended_6077_; 
v_ended_6077_ = lean_ctor_get(v_a_6075_, 4);
lean_inc(v_ended_6077_);
lean_dec(v_a_6075_);
if (lean_obj_tag(v_ended_6077_) == 0)
{
lean_object* v___x_6078_; 
v___x_6078_ = ((lean_object*)(l_Std_Http_Body_Stream_interestSelector___lam__0___closed__0));
return v___x_6078_;
}
else
{
lean_object* v___x_6079_; 
lean_dec_ref_known(v_ended_6077_, 1);
v___x_6079_ = ((lean_object*)(l_Std_Http_Body_Stream_interestSelector___lam__0___closed__3));
return v___x_6079_;
}
}
else
{
lean_object* v___x_6080_; 
lean_dec(v_a_6075_);
v___x_6080_ = ((lean_object*)(l_Std_Http_Body_Stream_interestSelector___lam__0___closed__6));
return v___x_6080_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__0___boxed(lean_object* v_x_6081_, lean_object* v___y_6082_){
_start:
{
lean_object* v_res_6083_; 
v_res_6083_ = l_Std_Http_Body_Stream_interestSelector___lam__0(v_x_6081_);
return v_res_6083_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__3(lean_object* v_waiter_6091_, lean_object* v___y_6092_, lean_object* v_x_6093_){
_start:
{
if (lean_obj_tag(v_x_6093_) == 0)
{
lean_object* v_a_6095_; lean_object* v___x_6097_; uint8_t v_isShared_6098_; uint8_t v_isSharedCheck_6103_; 
lean_dec_ref(v_waiter_6091_);
v_a_6095_ = lean_ctor_get(v_x_6093_, 0);
v_isSharedCheck_6103_ = !lean_is_exclusive(v_x_6093_);
if (v_isSharedCheck_6103_ == 0)
{
v___x_6097_ = v_x_6093_;
v_isShared_6098_ = v_isSharedCheck_6103_;
goto v_resetjp_6096_;
}
else
{
lean_inc(v_a_6095_);
lean_dec(v_x_6093_);
v___x_6097_ = lean_box(0);
v_isShared_6098_ = v_isSharedCheck_6103_;
goto v_resetjp_6096_;
}
v_resetjp_6096_:
{
lean_object* v___x_6100_; 
if (v_isShared_6098_ == 0)
{
v___x_6100_ = v___x_6097_;
goto v_reusejp_6099_;
}
else
{
lean_object* v_reuseFailAlloc_6102_; 
v_reuseFailAlloc_6102_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6102_, 0, v_a_6095_);
v___x_6100_ = v_reuseFailAlloc_6102_;
goto v_reusejp_6099_;
}
v_reusejp_6099_:
{
lean_object* v___x_6101_; 
v___x_6101_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6101_, 0, v___x_6100_);
return v___x_6101_;
}
}
}
else
{
lean_object* v_a_6104_; lean_object* v_pendingConsumer_6105_; 
v_a_6104_ = lean_ctor_get(v_x_6093_, 0);
lean_inc(v_a_6104_);
lean_dec_ref_known(v_x_6093_, 1);
v_pendingConsumer_6105_ = lean_ctor_get(v_a_6104_, 1);
lean_inc(v_pendingConsumer_6105_);
if (lean_obj_tag(v_pendingConsumer_6105_) == 0)
{
lean_object* v_ended_6106_; 
v_ended_6106_ = lean_ctor_get(v_a_6104_, 4);
lean_inc(v_ended_6106_);
if (lean_obj_tag(v_ended_6106_) == 0)
{
lean_object* v_interestWaiter_6107_; 
v_interestWaiter_6107_ = lean_ctor_get(v_a_6104_, 2);
if (lean_obj_tag(v_interestWaiter_6107_) == 0)
{
lean_object* v_pendingProducer_6108_; lean_object* v_closedWaiter_6109_; lean_object* v_knownSize_6110_; lean_object* v_pendingIncomplete_6111_; uint8_t v_closeAfterProducer_6112_; lean_object* v___x_6114_; uint8_t v_isShared_6115_; uint8_t v_isSharedCheck_6122_; 
v_pendingProducer_6108_ = lean_ctor_get(v_a_6104_, 0);
v_closedWaiter_6109_ = lean_ctor_get(v_a_6104_, 3);
v_knownSize_6110_ = lean_ctor_get(v_a_6104_, 5);
v_pendingIncomplete_6111_ = lean_ctor_get(v_a_6104_, 6);
v_closeAfterProducer_6112_ = lean_ctor_get_uint8(v_a_6104_, sizeof(void*)*7);
v_isSharedCheck_6122_ = !lean_is_exclusive(v_a_6104_);
if (v_isSharedCheck_6122_ == 0)
{
lean_object* v_unused_6123_; lean_object* v_unused_6124_; lean_object* v_unused_6125_; 
v_unused_6123_ = lean_ctor_get(v_a_6104_, 4);
lean_dec(v_unused_6123_);
v_unused_6124_ = lean_ctor_get(v_a_6104_, 2);
lean_dec(v_unused_6124_);
v_unused_6125_ = lean_ctor_get(v_a_6104_, 1);
lean_dec(v_unused_6125_);
v___x_6114_ = v_a_6104_;
v_isShared_6115_ = v_isSharedCheck_6122_;
goto v_resetjp_6113_;
}
else
{
lean_inc(v_pendingIncomplete_6111_);
lean_inc(v_knownSize_6110_);
lean_inc(v_closedWaiter_6109_);
lean_inc(v_pendingProducer_6108_);
lean_dec(v_a_6104_);
v___x_6114_ = lean_box(0);
v_isShared_6115_ = v_isSharedCheck_6122_;
goto v_resetjp_6113_;
}
v_resetjp_6113_:
{
lean_object* v___x_6116_; lean_object* v___x_6118_; 
v___x_6116_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6116_, 0, v_waiter_6091_);
if (v_isShared_6115_ == 0)
{
lean_ctor_set(v___x_6114_, 2, v___x_6116_);
v___x_6118_ = v___x_6114_;
goto v_reusejp_6117_;
}
else
{
lean_object* v_reuseFailAlloc_6121_; 
v_reuseFailAlloc_6121_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_6121_, 0, v_pendingProducer_6108_);
lean_ctor_set(v_reuseFailAlloc_6121_, 1, v_pendingConsumer_6105_);
lean_ctor_set(v_reuseFailAlloc_6121_, 2, v___x_6116_);
lean_ctor_set(v_reuseFailAlloc_6121_, 3, v_closedWaiter_6109_);
lean_ctor_set(v_reuseFailAlloc_6121_, 4, v_ended_6106_);
lean_ctor_set(v_reuseFailAlloc_6121_, 5, v_knownSize_6110_);
lean_ctor_set(v_reuseFailAlloc_6121_, 6, v_pendingIncomplete_6111_);
lean_ctor_set_uint8(v_reuseFailAlloc_6121_, sizeof(void*)*7, v_closeAfterProducer_6112_);
v___x_6118_ = v_reuseFailAlloc_6121_;
goto v_reusejp_6117_;
}
v_reusejp_6117_:
{
lean_object* v___x_6119_; lean_object* v___x_6120_; 
v___x_6119_ = lean_st_ref_swap(v___y_6092_, v___x_6118_);
lean_dec(v___x_6119_);
v___x_6120_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_6120_;
}
}
}
else
{
lean_object* v___x_6126_; 
lean_dec(v_a_6104_);
lean_dec_ref(v_waiter_6091_);
v___x_6126_ = ((lean_object*)(l_Std_Http_Body_Stream_interestSelector___lam__3___closed__3));
return v___x_6126_;
}
}
else
{
lean_object* v___f_6127_; lean_object* v___x_6128_; 
lean_dec_ref_known(v_ended_6106_, 1);
lean_dec(v_a_6104_);
v___f_6127_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6___closed__0));
v___x_6128_ = l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__0(v_waiter_6091_, v___f_6127_, v___y_6092_);
return v___x_6128_;
}
}
else
{
lean_object* v___f_6129_; lean_object* v___x_6130_; 
lean_dec_ref_known(v_pendingConsumer_6105_, 1);
lean_dec(v_a_6104_);
v___f_6129_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6___closed__0));
v___x_6130_ = l_Std_Async_Waiter_race___at___00Std_Http_Body_Stream_interestSelector_spec__1(v_waiter_6091_, v___f_6129_, v___y_6092_);
return v___x_6130_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__3___boxed(lean_object* v_waiter_6131_, lean_object* v___y_6132_, lean_object* v_x_6133_, lean_object* v___y_6134_){
_start:
{
lean_object* v_res_6135_; 
v_res_6135_ = l_Std_Http_Body_Stream_interestSelector___lam__3(v_waiter_6131_, v___y_6132_, v_x_6133_);
lean_dec(v___y_6132_);
return v_res_6135_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__1(lean_object* v___y_6136_, lean_object* v___f_6137_, lean_object* v_x_6138_){
_start:
{
if (lean_obj_tag(v_x_6138_) == 0)
{
lean_object* v___x_6140_; 
lean_dec_ref(v___f_6137_);
v___x_6140_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6140_, 0, v_x_6138_);
return v___x_6140_;
}
else
{
lean_object* v___x_6142_; uint8_t v_isShared_6143_; uint8_t v_isSharedCheck_6152_; 
v_isSharedCheck_6152_ = !lean_is_exclusive(v_x_6138_);
if (v_isSharedCheck_6152_ == 0)
{
lean_object* v_unused_6153_; 
v_unused_6153_ = lean_ctor_get(v_x_6138_, 0);
lean_dec(v_unused_6153_);
v___x_6142_ = v_x_6138_;
v_isShared_6143_ = v_isSharedCheck_6152_;
goto v_resetjp_6141_;
}
else
{
lean_dec(v_x_6138_);
v___x_6142_ = lean_box(0);
v_isShared_6143_ = v_isSharedCheck_6152_;
goto v_resetjp_6141_;
}
v_resetjp_6141_:
{
lean_object* v___x_6144_; uint8_t v___x_6145_; lean_object* v___x_6146_; lean_object* v___x_6148_; 
v___x_6144_ = lean_unsigned_to_nat(0u);
v___x_6145_ = 0;
v___x_6146_ = lean_st_ref_get(v___y_6136_);
if (v_isShared_6143_ == 0)
{
lean_ctor_set(v___x_6142_, 0, v___x_6146_);
v___x_6148_ = v___x_6142_;
goto v_reusejp_6147_;
}
else
{
lean_object* v_reuseFailAlloc_6151_; 
v_reuseFailAlloc_6151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6151_, 0, v___x_6146_);
v___x_6148_ = v_reuseFailAlloc_6151_;
goto v_reusejp_6147_;
}
v_reusejp_6147_:
{
lean_object* v___x_6149_; lean_object* v___x_6150_; 
v___x_6149_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6149_, 0, v___x_6148_);
v___x_6150_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6144_, v___x_6145_, v___x_6149_, v___f_6137_);
return v___x_6150_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__1___boxed(lean_object* v___y_6154_, lean_object* v___f_6155_, lean_object* v_x_6156_, lean_object* v___y_6157_){
_start:
{
lean_object* v_res_6158_; 
v_res_6158_ = l_Std_Http_Body_Stream_interestSelector___lam__1(v___y_6154_, v___f_6155_, v_x_6156_);
lean_dec(v___y_6154_);
return v_res_6158_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__2(lean_object* v_waiter_6159_, lean_object* v___y_6160_){
_start:
{
lean_object* v___f_6162_; lean_object* v___f_6163_; lean_object* v___x_6164_; uint8_t v___x_6165_; lean_object* v___x_6166_; lean_object* v___x_6167_; 
lean_inc_n(v___y_6160_, 2);
v___f_6162_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_interestSelector___lam__3___boxed), 4, 2);
lean_closure_set(v___f_6162_, 0, v_waiter_6159_);
lean_closure_set(v___f_6162_, 1, v___y_6160_);
v___f_6163_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_interestSelector___lam__1___boxed), 4, 2);
lean_closure_set(v___f_6163_, 0, v___y_6160_);
lean_closure_set(v___f_6163_, 1, v___f_6162_);
v___x_6164_ = lean_unsigned_to_nat(0u);
v___x_6165_ = 0;
v___x_6166_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_6160_);
v___x_6167_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6164_, v___x_6165_, v___x_6166_, v___f_6163_);
return v___x_6167_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__2___boxed(lean_object* v_waiter_6168_, lean_object* v___y_6169_, lean_object* v___y_6170_){
_start:
{
lean_object* v_res_6171_; 
v_res_6171_ = l_Std_Http_Body_Stream_interestSelector___lam__2(v_waiter_6168_, v___y_6169_);
lean_dec(v___y_6169_);
return v_res_6171_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__4(lean_object* v_stream_6172_, lean_object* v_waiter_6173_){
_start:
{
lean_object* v___f_6175_; lean_object* v___x_6176_; 
v___f_6175_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_interestSelector___lam__2___boxed), 3, 1);
lean_closure_set(v___f_6175_, 0, v_waiter_6173_);
v___x_6176_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_6172_, v___f_6175_);
return v___x_6176_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__4___boxed(lean_object* v_stream_6177_, lean_object* v_waiter_6178_, lean_object* v___y_6179_){
_start:
{
lean_object* v_res_6180_; 
v_res_6180_ = l_Std_Http_Body_Stream_interestSelector___lam__4(v_stream_6177_, v_waiter_6178_);
return v_res_6180_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__5(lean_object* v___y_6181_, lean_object* v___f_6182_, lean_object* v_x_6183_){
_start:
{
if (lean_obj_tag(v_x_6183_) == 0)
{
lean_object* v_a_6185_; lean_object* v___x_6187_; uint8_t v_isShared_6188_; uint8_t v_isSharedCheck_6193_; 
lean_dec_ref(v___f_6182_);
v_a_6185_ = lean_ctor_get(v_x_6183_, 0);
v_isSharedCheck_6193_ = !lean_is_exclusive(v_x_6183_);
if (v_isSharedCheck_6193_ == 0)
{
v___x_6187_ = v_x_6183_;
v_isShared_6188_ = v_isSharedCheck_6193_;
goto v_resetjp_6186_;
}
else
{
lean_inc(v_a_6185_);
lean_dec(v_x_6183_);
v___x_6187_ = lean_box(0);
v_isShared_6188_ = v_isSharedCheck_6193_;
goto v_resetjp_6186_;
}
v_resetjp_6186_:
{
lean_object* v___x_6190_; 
if (v_isShared_6188_ == 0)
{
v___x_6190_ = v___x_6187_;
goto v_reusejp_6189_;
}
else
{
lean_object* v_reuseFailAlloc_6192_; 
v_reuseFailAlloc_6192_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6192_, 0, v_a_6185_);
v___x_6190_ = v_reuseFailAlloc_6192_;
goto v_reusejp_6189_;
}
v_reusejp_6189_:
{
lean_object* v___x_6191_; 
v___x_6191_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6191_, 0, v___x_6190_);
return v___x_6191_;
}
}
}
else
{
lean_object* v___x_6195_; uint8_t v_isShared_6196_; uint8_t v_isSharedCheck_6205_; 
v_isSharedCheck_6205_ = !lean_is_exclusive(v_x_6183_);
if (v_isSharedCheck_6205_ == 0)
{
lean_object* v_unused_6206_; 
v_unused_6206_ = lean_ctor_get(v_x_6183_, 0);
lean_dec(v_unused_6206_);
v___x_6195_ = v_x_6183_;
v_isShared_6196_ = v_isSharedCheck_6205_;
goto v_resetjp_6194_;
}
else
{
lean_dec(v_x_6183_);
v___x_6195_ = lean_box(0);
v_isShared_6196_ = v_isSharedCheck_6205_;
goto v_resetjp_6194_;
}
v_resetjp_6194_:
{
lean_object* v___x_6197_; uint8_t v___x_6198_; lean_object* v___x_6199_; lean_object* v___x_6201_; 
v___x_6197_ = lean_unsigned_to_nat(0u);
v___x_6198_ = 0;
v___x_6199_ = lean_st_ref_get(v___y_6181_);
if (v_isShared_6196_ == 0)
{
lean_ctor_set(v___x_6195_, 0, v___x_6199_);
v___x_6201_ = v___x_6195_;
goto v_reusejp_6200_;
}
else
{
lean_object* v_reuseFailAlloc_6204_; 
v_reuseFailAlloc_6204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6204_, 0, v___x_6199_);
v___x_6201_ = v_reuseFailAlloc_6204_;
goto v_reusejp_6200_;
}
v_reusejp_6200_:
{
lean_object* v___x_6202_; lean_object* v___x_6203_; 
v___x_6202_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6202_, 0, v___x_6201_);
v___x_6203_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6197_, v___x_6198_, v___x_6202_, v___f_6182_);
return v___x_6203_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__5___boxed(lean_object* v___y_6207_, lean_object* v___f_6208_, lean_object* v_x_6209_, lean_object* v___y_6210_){
_start:
{
lean_object* v_res_6211_; 
v_res_6211_ = l_Std_Http_Body_Stream_interestSelector___lam__5(v___y_6207_, v___f_6208_, v_x_6209_);
lean_dec(v___y_6207_);
return v_res_6211_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__6(lean_object* v___f_6212_, lean_object* v___y_6213_){
_start:
{
lean_object* v___f_6215_; lean_object* v___x_6216_; uint8_t v___x_6217_; lean_object* v___x_6218_; lean_object* v___x_6219_; 
lean_inc(v___y_6213_);
v___f_6215_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_interestSelector___lam__5___boxed), 4, 2);
lean_closure_set(v___f_6215_, 0, v___y_6213_);
lean_closure_set(v___f_6215_, 1, v___f_6212_);
v___x_6216_ = lean_unsigned_to_nat(0u);
v___x_6217_ = 0;
v___x_6218_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_6213_);
v___x_6219_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6216_, v___x_6217_, v___x_6218_, v___f_6215_);
return v___x_6219_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector___lam__6___boxed(lean_object* v___f_6220_, lean_object* v___y_6221_, lean_object* v___y_6222_){
_start:
{
lean_object* v_res_6223_; 
v_res_6223_ = l_Std_Http_Body_Stream_interestSelector___lam__6(v___f_6220_, v___y_6221_);
lean_dec(v___y_6221_);
return v_res_6223_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_interestSelector(lean_object* v_stream_6227_){
_start:
{
lean_object* v___f_6228_; lean_object* v___f_6229_; lean_object* v___f_6230_; lean_object* v___x_6231_; lean_object* v___x_6232_; lean_object* v___x_6233_; 
v___f_6228_ = ((lean_object*)(l_Std_Http_Body_Stream_recvSelector___closed__0));
lean_inc_ref_n(v_stream_6227_, 2);
v___f_6229_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_interestSelector___lam__4___boxed), 3, 1);
lean_closure_set(v___f_6229_, 0, v_stream_6227_);
v___f_6230_ = ((lean_object*)(l_Std_Http_Body_Stream_interestSelector___closed__1));
v___x_6231_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___boxed), 5, 4);
lean_closure_set(v___x_6231_, 0, lean_box(0));
lean_closure_set(v___x_6231_, 1, lean_box(0));
lean_closure_set(v___x_6231_, 2, v_stream_6227_);
lean_closure_set(v___x_6231_, 3, v___f_6230_);
v___x_6232_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___boxed), 5, 4);
lean_closure_set(v___x_6232_, 0, lean_box(0));
lean_closure_set(v___x_6232_, 1, lean_box(0));
lean_closure_set(v___x_6232_, 2, v_stream_6227_);
lean_closure_set(v___x_6232_, 3, v___f_6228_);
v___x_6233_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6233_, 0, v___x_6231_);
lean_ctor_set(v___x_6233_, 1, v___f_6229_);
lean_ctor_set(v___x_6233_, 2, v___x_6232_);
return v___x_6233_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__1(lean_object* v_waiter_6241_, lean_object* v___y_6242_, lean_object* v_x_6243_){
_start:
{
if (lean_obj_tag(v_x_6243_) == 0)
{
lean_object* v_a_6245_; lean_object* v___x_6247_; uint8_t v_isShared_6248_; uint8_t v_isSharedCheck_6253_; 
lean_dec_ref(v_waiter_6241_);
v_a_6245_ = lean_ctor_get(v_x_6243_, 0);
v_isSharedCheck_6253_ = !lean_is_exclusive(v_x_6243_);
if (v_isSharedCheck_6253_ == 0)
{
v___x_6247_ = v_x_6243_;
v_isShared_6248_ = v_isSharedCheck_6253_;
goto v_resetjp_6246_;
}
else
{
lean_inc(v_a_6245_);
lean_dec(v_x_6243_);
v___x_6247_ = lean_box(0);
v_isShared_6248_ = v_isSharedCheck_6253_;
goto v_resetjp_6246_;
}
v_resetjp_6246_:
{
lean_object* v___x_6250_; 
if (v_isShared_6248_ == 0)
{
v___x_6250_ = v___x_6247_;
goto v_reusejp_6249_;
}
else
{
lean_object* v_reuseFailAlloc_6252_; 
v_reuseFailAlloc_6252_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6252_, 0, v_a_6245_);
v___x_6250_ = v_reuseFailAlloc_6252_;
goto v_reusejp_6249_;
}
v_reusejp_6249_:
{
lean_object* v___x_6251_; 
v___x_6251_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6251_, 0, v___x_6250_);
return v___x_6251_;
}
}
}
else
{
lean_object* v_a_6254_; lean_object* v_ended_6255_; 
v_a_6254_ = lean_ctor_get(v_x_6243_, 0);
lean_inc(v_a_6254_);
lean_dec_ref_known(v_x_6243_, 1);
v_ended_6255_ = lean_ctor_get(v_a_6254_, 4);
lean_inc(v_ended_6255_);
if (lean_obj_tag(v_ended_6255_) == 0)
{
lean_object* v_closedWaiter_6256_; 
v_closedWaiter_6256_ = lean_ctor_get(v_a_6254_, 3);
if (lean_obj_tag(v_closedWaiter_6256_) == 0)
{
lean_object* v_pendingProducer_6257_; lean_object* v_pendingConsumer_6258_; lean_object* v_interestWaiter_6259_; lean_object* v_knownSize_6260_; lean_object* v_pendingIncomplete_6261_; uint8_t v_closeAfterProducer_6262_; lean_object* v___x_6264_; uint8_t v_isShared_6265_; uint8_t v_isSharedCheck_6272_; 
v_pendingProducer_6257_ = lean_ctor_get(v_a_6254_, 0);
v_pendingConsumer_6258_ = lean_ctor_get(v_a_6254_, 1);
v_interestWaiter_6259_ = lean_ctor_get(v_a_6254_, 2);
v_knownSize_6260_ = lean_ctor_get(v_a_6254_, 5);
v_pendingIncomplete_6261_ = lean_ctor_get(v_a_6254_, 6);
v_closeAfterProducer_6262_ = lean_ctor_get_uint8(v_a_6254_, sizeof(void*)*7);
v_isSharedCheck_6272_ = !lean_is_exclusive(v_a_6254_);
if (v_isSharedCheck_6272_ == 0)
{
lean_object* v_unused_6273_; lean_object* v_unused_6274_; 
v_unused_6273_ = lean_ctor_get(v_a_6254_, 4);
lean_dec(v_unused_6273_);
v_unused_6274_ = lean_ctor_get(v_a_6254_, 3);
lean_dec(v_unused_6274_);
v___x_6264_ = v_a_6254_;
v_isShared_6265_ = v_isSharedCheck_6272_;
goto v_resetjp_6263_;
}
else
{
lean_inc(v_pendingIncomplete_6261_);
lean_inc(v_knownSize_6260_);
lean_inc(v_interestWaiter_6259_);
lean_inc(v_pendingConsumer_6258_);
lean_inc(v_pendingProducer_6257_);
lean_dec(v_a_6254_);
v___x_6264_ = lean_box(0);
v_isShared_6265_ = v_isSharedCheck_6272_;
goto v_resetjp_6263_;
}
v_resetjp_6263_:
{
lean_object* v___x_6266_; lean_object* v___x_6268_; 
v___x_6266_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6266_, 0, v_waiter_6241_);
if (v_isShared_6265_ == 0)
{
lean_ctor_set(v___x_6264_, 3, v___x_6266_);
v___x_6268_ = v___x_6264_;
goto v_reusejp_6267_;
}
else
{
lean_object* v_reuseFailAlloc_6271_; 
v_reuseFailAlloc_6271_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_6271_, 0, v_pendingProducer_6257_);
lean_ctor_set(v_reuseFailAlloc_6271_, 1, v_pendingConsumer_6258_);
lean_ctor_set(v_reuseFailAlloc_6271_, 2, v_interestWaiter_6259_);
lean_ctor_set(v_reuseFailAlloc_6271_, 3, v___x_6266_);
lean_ctor_set(v_reuseFailAlloc_6271_, 4, v_ended_6255_);
lean_ctor_set(v_reuseFailAlloc_6271_, 5, v_knownSize_6260_);
lean_ctor_set(v_reuseFailAlloc_6271_, 6, v_pendingIncomplete_6261_);
lean_ctor_set_uint8(v_reuseFailAlloc_6271_, sizeof(void*)*7, v_closeAfterProducer_6262_);
v___x_6268_ = v_reuseFailAlloc_6271_;
goto v_reusejp_6267_;
}
v_reusejp_6267_:
{
lean_object* v___x_6269_; lean_object* v___x_6270_; 
v___x_6269_ = lean_st_ref_swap(v___y_6242_, v___x_6268_);
lean_dec(v___x_6269_);
v___x_6270_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_6270_;
}
}
}
else
{
lean_object* v___x_6275_; 
lean_dec(v_a_6254_);
lean_dec_ref(v_waiter_6241_);
v___x_6275_ = ((lean_object*)(l_Std_Http_Body_Stream_closedSelector___lam__1___closed__3));
return v___x_6275_;
}
}
else
{
lean_object* v___f_6276_; lean_object* v___x_6277_; 
lean_dec_ref_known(v_ended_6255_, 1);
lean_dec(v_a_6254_);
v___f_6276_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3___lam__6___closed__0));
v___x_6277_ = l_Std_Async_Waiter_race___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_close_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_tryRecv_x27___at___00__private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_recvReadyResult_x27___at___00Std_Http_Body_Stream_tryRecv_spec__0_spec__0_spec__3_spec__4(v_waiter_6241_, v___f_6276_, v___y_6242_);
return v___x_6277_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__1___boxed(lean_object* v_waiter_6278_, lean_object* v___y_6279_, lean_object* v_x_6280_, lean_object* v___y_6281_){
_start:
{
lean_object* v_res_6282_; 
v_res_6282_ = l_Std_Http_Body_Stream_closedSelector___lam__1(v_waiter_6278_, v___y_6279_, v_x_6280_);
lean_dec(v___y_6279_);
return v_res_6282_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__2(lean_object* v_waiter_6283_, lean_object* v___y_6284_){
_start:
{
lean_object* v___f_6286_; lean_object* v___f_6287_; lean_object* v___x_6288_; uint8_t v___x_6289_; lean_object* v___x_6290_; lean_object* v___x_6291_; 
lean_inc_n(v___y_6284_, 2);
v___f_6286_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_closedSelector___lam__1___boxed), 4, 2);
lean_closure_set(v___f_6286_, 0, v_waiter_6283_);
lean_closure_set(v___f_6286_, 1, v___y_6284_);
v___f_6287_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_interestSelector___lam__1___boxed), 4, 2);
lean_closure_set(v___f_6287_, 0, v___y_6284_);
lean_closure_set(v___f_6287_, 1, v___f_6286_);
v___x_6288_ = lean_unsigned_to_nat(0u);
v___x_6289_ = 0;
v___x_6290_ = l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1(v___y_6284_);
v___x_6291_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6288_, v___x_6289_, v___x_6290_, v___f_6287_);
return v___x_6291_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__2___boxed(lean_object* v_waiter_6292_, lean_object* v___y_6293_, lean_object* v___y_6294_){
_start:
{
lean_object* v_res_6295_; 
v_res_6295_ = l_Std_Http_Body_Stream_closedSelector___lam__2(v_waiter_6292_, v___y_6293_);
lean_dec(v___y_6293_);
return v_res_6295_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__0(lean_object* v_stream_6296_, lean_object* v_waiter_6297_){
_start:
{
lean_object* v___f_6299_; lean_object* v___x_6300_; 
v___f_6299_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_closedSelector___lam__2___boxed), 3, 1);
lean_closure_set(v___f_6299_, 0, v_waiter_6297_);
v___x_6300_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_stream_6296_, v___f_6299_);
return v___x_6300_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__0___boxed(lean_object* v_stream_6301_, lean_object* v_waiter_6302_, lean_object* v___y_6303_){
_start:
{
lean_object* v_res_6304_; 
v_res_6304_ = l_Std_Http_Body_Stream_closedSelector___lam__0(v_stream_6301_, v_waiter_6302_);
return v_res_6304_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__3(lean_object* v_x_6307_){
_start:
{
lean_object* v___y_6310_; 
if (lean_obj_tag(v_x_6307_) == 0)
{
lean_object* v_a_6313_; lean_object* v___x_6315_; uint8_t v_isShared_6316_; uint8_t v_isSharedCheck_6321_; 
v_a_6313_ = lean_ctor_get(v_x_6307_, 0);
v_isSharedCheck_6321_ = !lean_is_exclusive(v_x_6307_);
if (v_isSharedCheck_6321_ == 0)
{
v___x_6315_ = v_x_6307_;
v_isShared_6316_ = v_isSharedCheck_6321_;
goto v_resetjp_6314_;
}
else
{
lean_inc(v_a_6313_);
lean_dec(v_x_6307_);
v___x_6315_ = lean_box(0);
v_isShared_6316_ = v_isSharedCheck_6321_;
goto v_resetjp_6314_;
}
v_resetjp_6314_:
{
lean_object* v___x_6318_; 
if (v_isShared_6316_ == 0)
{
v___x_6318_ = v___x_6315_;
goto v_reusejp_6317_;
}
else
{
lean_object* v_reuseFailAlloc_6320_; 
v_reuseFailAlloc_6320_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6320_, 0, v_a_6313_);
v___x_6318_ = v_reuseFailAlloc_6320_;
goto v_reusejp_6317_;
}
v_reusejp_6317_:
{
lean_object* v___x_6319_; 
v___x_6319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6319_, 0, v___x_6318_);
return v___x_6319_;
}
}
}
else
{
lean_object* v_a_6322_; lean_object* v_ended_6323_; 
v_a_6322_ = lean_ctor_get(v_x_6307_, 0);
lean_inc(v_a_6322_);
lean_dec_ref_known(v_x_6307_, 1);
v_ended_6323_ = lean_ctor_get(v_a_6322_, 4);
lean_inc(v_ended_6323_);
lean_dec(v_a_6322_);
if (lean_obj_tag(v_ended_6323_) == 0)
{
lean_object* v___x_6324_; 
v___x_6324_ = lean_box(0);
v___y_6310_ = v___x_6324_;
goto v___jp_6309_;
}
else
{
lean_object* v___x_6325_; 
lean_dec_ref_known(v_ended_6323_, 1);
v___x_6325_ = ((lean_object*)(l_Std_Http_Body_Stream_closedSelector___lam__3___closed__0));
v___y_6310_ = v___x_6325_;
goto v___jp_6309_;
}
}
v___jp_6309_:
{
lean_object* v___x_6311_; lean_object* v___x_6312_; 
lean_inc(v___y_6310_);
v___x_6311_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6311_, 0, v___y_6310_);
v___x_6312_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6312_, 0, v___x_6311_);
return v___x_6312_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__3___boxed(lean_object* v_x_6326_, lean_object* v___y_6327_){
_start:
{
lean_object* v_res_6328_; 
v_res_6328_ = l_Std_Http_Body_Stream_closedSelector___lam__3(v_x_6326_);
return v_res_6328_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__4(lean_object* v___f_6329_, lean_object* v___y_6330_){
_start:
{
lean_object* v___x_6332_; uint8_t v___x_6333_; lean_object* v___x_6334_; lean_object* v___x_6335_; lean_object* v___x_6336_; lean_object* v___x_6337_; 
v___x_6332_ = lean_unsigned_to_nat(0u);
v___x_6333_ = 0;
v___x_6334_ = lean_st_ref_get(v___y_6330_);
v___x_6335_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6335_, 0, v___x_6334_);
v___x_6336_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6336_, 0, v___x_6335_);
v___x_6337_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6332_, v___x_6333_, v___x_6336_, v___f_6329_);
return v___x_6337_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector___lam__4___boxed(lean_object* v___f_6338_, lean_object* v___y_6339_, lean_object* v___y_6340_){
_start:
{
lean_object* v_res_6341_; 
v_res_6341_ = l_Std_Http_Body_Stream_closedSelector___lam__4(v___f_6338_, v___y_6339_);
lean_dec(v___y_6339_);
return v_res_6341_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_Stream_closedSelector(lean_object* v_stream_6345_){
_start:
{
lean_object* v___f_6346_; lean_object* v___f_6347_; lean_object* v___f_6348_; lean_object* v___x_6349_; lean_object* v___x_6350_; lean_object* v___x_6351_; 
lean_inc_ref_n(v_stream_6345_, 2);
v___f_6346_ = lean_alloc_closure((void*)(l_Std_Http_Body_Stream_closedSelector___lam__0___boxed), 3, 1);
lean_closure_set(v___f_6346_, 0, v_stream_6345_);
v___f_6347_ = ((lean_object*)(l_Std_Http_Body_Stream_closedSelector___closed__1));
v___f_6348_ = ((lean_object*)(l_Std_Http_Body_Stream_recvSelector___closed__0));
v___x_6349_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___boxed), 5, 4);
lean_closure_set(v___x_6349_, 0, lean_box(0));
lean_closure_set(v___x_6349_, 1, lean_box(0));
lean_closure_set(v___x_6349_, 2, v_stream_6345_);
lean_closure_set(v___x_6349_, 3, v___f_6347_);
v___x_6350_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___boxed), 5, 4);
lean_closure_set(v___x_6350_, 0, lean_box(0));
lean_closure_set(v___x_6350_, 1, lean_box(0));
lean_closure_set(v___x_6350_, 2, v_stream_6345_);
lean_closure_set(v___x_6350_, 3, v___f_6348_);
v___x_6351_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6351_, 0, v___x_6349_);
lean_ctor_set(v___x_6351_, 1, v___f_6346_);
lean_ctor_set(v___x_6351_, 2, v___x_6350_);
return v___x_6351_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__0(lean_object* v_x_6352_, lean_object* v_x_6353_){
_start:
{
if (lean_obj_tag(v_x_6353_) == 0)
{
lean_object* v_a_6355_; lean_object* v___x_6357_; uint8_t v_isShared_6358_; uint8_t v_isSharedCheck_6363_; 
lean_dec_ref(v_x_6352_);
v_a_6355_ = lean_ctor_get(v_x_6353_, 0);
v_isSharedCheck_6363_ = !lean_is_exclusive(v_x_6353_);
if (v_isSharedCheck_6363_ == 0)
{
v___x_6357_ = v_x_6353_;
v_isShared_6358_ = v_isSharedCheck_6363_;
goto v_resetjp_6356_;
}
else
{
lean_inc(v_a_6355_);
lean_dec(v_x_6353_);
v___x_6357_ = lean_box(0);
v_isShared_6358_ = v_isSharedCheck_6363_;
goto v_resetjp_6356_;
}
v_resetjp_6356_:
{
lean_object* v___x_6360_; 
if (v_isShared_6358_ == 0)
{
v___x_6360_ = v___x_6357_;
goto v_reusejp_6359_;
}
else
{
lean_object* v_reuseFailAlloc_6362_; 
v_reuseFailAlloc_6362_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6362_, 0, v_a_6355_);
v___x_6360_ = v_reuseFailAlloc_6362_;
goto v_reusejp_6359_;
}
v_reusejp_6359_:
{
lean_object* v___x_6361_; 
v___x_6361_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6361_, 0, v___x_6360_);
return v___x_6361_;
}
}
}
else
{
lean_object* v___x_6364_; 
lean_dec_ref_known(v_x_6353_, 1);
v___x_6364_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6364_, 0, v_x_6352_);
return v___x_6364_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__0___boxed(lean_object* v_x_6365_, lean_object* v_x_6366_, lean_object* v___y_6367_){
_start:
{
lean_object* v_res_6368_; 
v_res_6368_ = l_Std_Http_Body_stream___lam__0(v_x_6365_, v_x_6366_);
return v_res_6368_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__1(lean_object* v_a_6369_, lean_object* v_x_6370_){
_start:
{
if (lean_obj_tag(v_x_6370_) == 0)
{
lean_object* v_a_6372_; lean_object* v___x_6373_; 
v_a_6372_ = lean_ctor_get(v_x_6370_, 0);
lean_inc(v_a_6372_);
lean_dec_ref_known(v_x_6370_, 1);
v___x_6373_ = l_Std_Http_Body_Stream_closeWithError(v_a_6369_, v_a_6372_);
return v___x_6373_;
}
else
{
lean_object* v___x_6374_; 
lean_dec_ref(v_a_6369_);
v___x_6374_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6374_, 0, v_x_6370_);
return v___x_6374_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__1___boxed(lean_object* v_a_6375_, lean_object* v_x_6376_, lean_object* v___y_6377_){
_start:
{
lean_object* v_res_6378_; 
v_res_6378_ = l_Std_Http_Body_stream___lam__1(v_a_6375_, v_x_6376_);
return v_res_6378_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__2(lean_object* v_a_6379_, lean_object* v_x_6380_){
_start:
{
if (lean_obj_tag(v_x_6380_) == 0)
{
lean_object* v___x_6382_; 
lean_dec_ref(v_a_6379_);
v___x_6382_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6382_, 0, v_x_6380_);
return v___x_6382_;
}
else
{
lean_object* v___x_6383_; 
lean_dec_ref_known(v_x_6380_, 1);
v___x_6383_ = l_Std_Http_Body_Stream_close(v_a_6379_);
return v___x_6383_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__2___boxed(lean_object* v_a_6384_, lean_object* v_x_6385_, lean_object* v___y_6386_){
_start:
{
lean_object* v_res_6387_; 
v_res_6387_ = l_Std_Http_Body_stream___lam__2(v_a_6384_, v_x_6385_);
return v_res_6387_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__3(lean_object* v_gen_6388_, lean_object* v_a_6389_, lean_object* v___x_6390_, uint8_t v___x_6391_, lean_object* v___f_6392_, lean_object* v___f_6393_){
_start:
{
lean_object* v___x_6395_; lean_object* v___x_6396_; lean_object* v___x_6397_; 
v___x_6395_ = lean_apply_2(v_gen_6388_, v_a_6389_, lean_box(0));
lean_inc(v___x_6390_);
v___x_6396_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6390_, v___x_6391_, v___x_6395_, v___f_6392_);
v___x_6397_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6390_, v___x_6391_, v___x_6396_, v___f_6393_);
return v___x_6397_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__3___boxed(lean_object* v_gen_6398_, lean_object* v_a_6399_, lean_object* v___x_6400_, lean_object* v___x_6401_, lean_object* v___f_6402_, lean_object* v___f_6403_, lean_object* v___y_6404_){
_start:
{
uint8_t v___x_1068__boxed_6405_; lean_object* v_res_6406_; 
v___x_1068__boxed_6405_ = lean_unbox(v___x_6401_);
v_res_6406_ = l_Std_Http_Body_stream___lam__3(v_gen_6398_, v_a_6399_, v___x_6400_, v___x_1068__boxed_6405_, v___f_6402_, v___f_6403_);
return v_res_6406_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__4(lean_object* v_gen_6407_, lean_object* v_a_6408_, lean_object* v___f_6409_, lean_object* v___f_6410_, lean_object* v___f_6411_, lean_object* v_x_6412_){
_start:
{
if (lean_obj_tag(v_x_6412_) == 0)
{
lean_object* v_a_6414_; lean_object* v___x_6416_; uint8_t v_isShared_6417_; uint8_t v_isSharedCheck_6422_; 
lean_dec_ref(v___f_6411_);
lean_dec_ref(v___f_6410_);
lean_dec_ref(v___f_6409_);
lean_dec_ref(v_a_6408_);
lean_dec_ref(v_gen_6407_);
v_a_6414_ = lean_ctor_get(v_x_6412_, 0);
v_isSharedCheck_6422_ = !lean_is_exclusive(v_x_6412_);
if (v_isSharedCheck_6422_ == 0)
{
v___x_6416_ = v_x_6412_;
v_isShared_6417_ = v_isSharedCheck_6422_;
goto v_resetjp_6415_;
}
else
{
lean_inc(v_a_6414_);
lean_dec(v_x_6412_);
v___x_6416_ = lean_box(0);
v_isShared_6417_ = v_isSharedCheck_6422_;
goto v_resetjp_6415_;
}
v_resetjp_6415_:
{
lean_object* v___x_6419_; 
if (v_isShared_6417_ == 0)
{
v___x_6419_ = v___x_6416_;
goto v_reusejp_6418_;
}
else
{
lean_object* v_reuseFailAlloc_6421_; 
v_reuseFailAlloc_6421_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6421_, 0, v_a_6414_);
v___x_6419_ = v_reuseFailAlloc_6421_;
goto v_reusejp_6418_;
}
v_reusejp_6418_:
{
lean_object* v___x_6420_; 
v___x_6420_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6420_, 0, v___x_6419_);
return v___x_6420_;
}
}
}
else
{
lean_object* v___x_6423_; uint8_t v___x_6424_; lean_object* v___x_6425_; lean_object* v___f_6426_; lean_object* v___x_6427_; lean_object* v___x_6428_; lean_object* v___x_6429_; 
lean_dec_ref_known(v_x_6412_, 1);
v___x_6423_ = lean_unsigned_to_nat(0u);
v___x_6424_ = 0;
v___x_6425_ = lean_box(v___x_6424_);
v___f_6426_ = lean_alloc_closure((void*)(l_Std_Http_Body_stream___lam__3___boxed), 7, 6);
lean_closure_set(v___f_6426_, 0, v_gen_6407_);
lean_closure_set(v___f_6426_, 1, v_a_6408_);
lean_closure_set(v___f_6426_, 2, v___x_6423_);
lean_closure_set(v___f_6426_, 3, v___x_6425_);
lean_closure_set(v___f_6426_, 4, v___f_6409_);
lean_closure_set(v___f_6426_, 5, v___f_6410_);
v___x_6427_ = lean_io_as_task(v___f_6426_, v___x_6423_);
lean_dec_ref(v___x_6427_);
v___x_6428_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
v___x_6429_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6423_, v___x_6424_, v___x_6428_, v___f_6411_);
return v___x_6429_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__4___boxed(lean_object* v_gen_6430_, lean_object* v_a_6431_, lean_object* v___f_6432_, lean_object* v___f_6433_, lean_object* v___f_6434_, lean_object* v_x_6435_, lean_object* v___y_6436_){
_start:
{
lean_object* v_res_6437_; 
v_res_6437_ = l_Std_Http_Body_stream___lam__4(v_gen_6430_, v_a_6431_, v___f_6432_, v___f_6433_, v___f_6434_, v_x_6435_);
return v_res_6437_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__5(lean_object* v___x_6438_, lean_object* v___y_6439_){
_start:
{
lean_object* v___x_6441_; lean_object* v_pendingProducer_6442_; lean_object* v_pendingConsumer_6443_; lean_object* v_interestWaiter_6444_; lean_object* v_closedWaiter_6445_; lean_object* v_ended_6446_; lean_object* v_pendingIncomplete_6447_; uint8_t v_closeAfterProducer_6448_; lean_object* v___x_6450_; uint8_t v_isShared_6451_; uint8_t v_isSharedCheck_6457_; 
v___x_6441_ = lean_st_ref_take(v___y_6439_);
v_pendingProducer_6442_ = lean_ctor_get(v___x_6441_, 0);
v_pendingConsumer_6443_ = lean_ctor_get(v___x_6441_, 1);
v_interestWaiter_6444_ = lean_ctor_get(v___x_6441_, 2);
v_closedWaiter_6445_ = lean_ctor_get(v___x_6441_, 3);
v_ended_6446_ = lean_ctor_get(v___x_6441_, 4);
v_pendingIncomplete_6447_ = lean_ctor_get(v___x_6441_, 6);
v_closeAfterProducer_6448_ = lean_ctor_get_uint8(v___x_6441_, sizeof(void*)*7);
v_isSharedCheck_6457_ = !lean_is_exclusive(v___x_6441_);
if (v_isSharedCheck_6457_ == 0)
{
lean_object* v_unused_6458_; 
v_unused_6458_ = lean_ctor_get(v___x_6441_, 5);
lean_dec(v_unused_6458_);
v___x_6450_ = v___x_6441_;
v_isShared_6451_ = v_isSharedCheck_6457_;
goto v_resetjp_6449_;
}
else
{
lean_inc(v_pendingIncomplete_6447_);
lean_inc(v_ended_6446_);
lean_inc(v_closedWaiter_6445_);
lean_inc(v_interestWaiter_6444_);
lean_inc(v_pendingConsumer_6443_);
lean_inc(v_pendingProducer_6442_);
lean_dec(v___x_6441_);
v___x_6450_ = lean_box(0);
v_isShared_6451_ = v_isSharedCheck_6457_;
goto v_resetjp_6449_;
}
v_resetjp_6449_:
{
lean_object* v___x_6453_; 
if (v_isShared_6451_ == 0)
{
lean_ctor_set(v___x_6450_, 5, v___x_6438_);
v___x_6453_ = v___x_6450_;
goto v_reusejp_6452_;
}
else
{
lean_object* v_reuseFailAlloc_6456_; 
v_reuseFailAlloc_6456_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_6456_, 0, v_pendingProducer_6442_);
lean_ctor_set(v_reuseFailAlloc_6456_, 1, v_pendingConsumer_6443_);
lean_ctor_set(v_reuseFailAlloc_6456_, 2, v_interestWaiter_6444_);
lean_ctor_set(v_reuseFailAlloc_6456_, 3, v_closedWaiter_6445_);
lean_ctor_set(v_reuseFailAlloc_6456_, 4, v_ended_6446_);
lean_ctor_set(v_reuseFailAlloc_6456_, 5, v___x_6438_);
lean_ctor_set(v_reuseFailAlloc_6456_, 6, v_pendingIncomplete_6447_);
lean_ctor_set_uint8(v_reuseFailAlloc_6456_, sizeof(void*)*7, v_closeAfterProducer_6448_);
v___x_6453_ = v_reuseFailAlloc_6456_;
goto v_reusejp_6452_;
}
v_reusejp_6452_:
{
lean_object* v___x_6454_; lean_object* v___x_6455_; 
v___x_6454_ = lean_st_ref_put(v___y_6439_, v___x_6453_);
v___x_6455_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_6455_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__5___boxed(lean_object* v___x_6459_, lean_object* v___y_6460_, lean_object* v___y_6461_){
_start:
{
lean_object* v_res_6462_; 
v_res_6462_ = l_Std_Http_Body_stream___lam__5(v___x_6459_, v___y_6460_);
lean_dec(v___y_6460_);
return v_res_6462_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__6(lean_object* v_gen_6467_, lean_object* v_x_6468_){
_start:
{
if (lean_obj_tag(v_x_6468_) == 0)
{
lean_object* v___x_6470_; 
lean_dec_ref(v_gen_6467_);
v___x_6470_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6470_, 0, v_x_6468_);
return v___x_6470_;
}
else
{
lean_object* v_a_6471_; lean_object* v___f_6472_; lean_object* v___f_6473_; lean_object* v___f_6474_; lean_object* v___f_6475_; lean_object* v___f_6476_; lean_object* v___x_6477_; uint8_t v___x_6478_; lean_object* v___x_6479_; lean_object* v___x_6480_; 
v_a_6471_ = lean_ctor_get(v_x_6468_, 0);
lean_inc_n(v_a_6471_, 4);
v___f_6472_ = lean_alloc_closure((void*)(l_Std_Http_Body_stream___lam__0___boxed), 3, 1);
lean_closure_set(v___f_6472_, 0, v_x_6468_);
v___f_6473_ = lean_alloc_closure((void*)(l_Std_Http_Body_stream___lam__1___boxed), 3, 1);
lean_closure_set(v___f_6473_, 0, v_a_6471_);
v___f_6474_ = lean_alloc_closure((void*)(l_Std_Http_Body_stream___lam__2___boxed), 3, 1);
lean_closure_set(v___f_6474_, 0, v_a_6471_);
v___f_6475_ = lean_alloc_closure((void*)(l_Std_Http_Body_stream___lam__4___boxed), 7, 5);
lean_closure_set(v___f_6475_, 0, v_gen_6467_);
lean_closure_set(v___f_6475_, 1, v_a_6471_);
lean_closure_set(v___f_6475_, 2, v___f_6474_);
lean_closure_set(v___f_6475_, 3, v___f_6473_);
lean_closure_set(v___f_6475_, 4, v___f_6472_);
v___f_6476_ = ((lean_object*)(l_Std_Http_Body_stream___lam__6___closed__1));
v___x_6477_ = lean_unsigned_to_nat(0u);
v___x_6478_ = 0;
v___x_6479_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_a_6471_, v___f_6476_);
v___x_6480_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6477_, v___x_6478_, v___x_6479_, v___f_6475_);
return v___x_6480_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___lam__6___boxed(lean_object* v_gen_6481_, lean_object* v_x_6482_, lean_object* v___y_6483_){
_start:
{
lean_object* v_res_6484_; 
v_res_6484_ = l_Std_Http_Body_stream___lam__6(v_gen_6481_, v_x_6482_);
return v_res_6484_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream(lean_object* v_gen_6485_){
_start:
{
lean_object* v___f_6487_; lean_object* v___x_6488_; uint8_t v___x_6489_; lean_object* v___x_6490_; lean_object* v___x_6491_; 
v___f_6487_ = lean_alloc_closure((void*)(l_Std_Http_Body_stream___lam__6___boxed), 3, 1);
lean_closure_set(v___f_6487_, 0, v_gen_6485_);
v___x_6488_ = lean_unsigned_to_nat(0u);
v___x_6489_ = 0;
v___x_6490_ = l_Std_Http_Body_mkStream();
v___x_6491_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6488_, v___x_6489_, v___x_6490_, v___f_6487_);
return v___x_6491_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_stream___boxed(lean_object* v_gen_6492_, lean_object* v_a_6493_){
_start:
{
lean_object* v_res_6494_; 
v_res_6494_ = l_Std_Http_Body_stream(v_gen_6492_);
return v_res_6494_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_fromBytes___lam__0(lean_object* v___x_6495_, lean_object* v_content_6496_, lean_object* v_s_6497_, lean_object* v_x_6498_){
_start:
{
if (lean_obj_tag(v_x_6498_) == 0)
{
lean_object* v___x_6500_; 
lean_dec_ref(v_s_6497_);
lean_dec_ref(v_content_6496_);
v___x_6500_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6500_, 0, v_x_6498_);
return v___x_6500_;
}
else
{
lean_object* v___x_6501_; uint8_t v___x_6502_; 
lean_dec_ref_known(v_x_6498_, 1);
v___x_6501_ = lean_unsigned_to_nat(0u);
v___x_6502_ = lean_nat_dec_lt(v___x_6501_, v___x_6495_);
if (v___x_6502_ == 0)
{
lean_object* v___x_6503_; 
lean_dec_ref(v_s_6497_);
lean_dec_ref(v_content_6496_);
v___x_6503_ = ((lean_object*)(l___private_Std_Http_Data_Body_Stream_0__Std_Http_Body_Channel_pruneFinishedWaiters___at___00Std_Http_Body_Stream_tryRecv_spec__1___lam__0___closed__1));
return v___x_6503_;
}
else
{
lean_object* v___x_6504_; uint8_t v___x_6505_; lean_object* v___x_6506_; 
v___x_6504_ = l_Std_Http_Chunk_ofByteArray(v_content_6496_);
v___x_6505_ = 0;
v___x_6506_ = l_Std_Http_Body_Stream_send(v_s_6497_, v___x_6504_, v___x_6505_);
return v___x_6506_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_fromBytes___lam__0___boxed(lean_object* v___x_6507_, lean_object* v_content_6508_, lean_object* v_s_6509_, lean_object* v_x_6510_, lean_object* v___y_6511_){
_start:
{
lean_object* v_res_6512_; 
v_res_6512_ = l_Std_Http_Body_fromBytes___lam__0(v___x_6507_, v_content_6508_, v_s_6509_, v_x_6510_);
lean_dec(v___x_6507_);
return v_res_6512_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_fromBytes___lam__2(lean_object* v_content_6513_, lean_object* v_s_6514_){
_start:
{
lean_object* v___x_6516_; lean_object* v___f_6517_; lean_object* v___x_6518_; lean_object* v___x_6519_; lean_object* v___f_6520_; lean_object* v___x_6521_; uint8_t v___x_6522_; lean_object* v___x_6523_; lean_object* v___x_6524_; 
v___x_6516_ = lean_byte_array_size(v_content_6513_);
lean_inc_ref(v_s_6514_);
v___f_6517_ = lean_alloc_closure((void*)(l_Std_Http_Body_fromBytes___lam__0___boxed), 5, 3);
lean_closure_set(v___f_6517_, 0, v___x_6516_);
lean_closure_set(v___f_6517_, 1, v_content_6513_);
lean_closure_set(v___f_6517_, 2, v_s_6514_);
v___x_6518_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6518_, 0, v___x_6516_);
v___x_6519_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6519_, 0, v___x_6518_);
v___f_6520_ = lean_alloc_closure((void*)(l_Std_Http_Body_stream___lam__5___boxed), 3, 1);
lean_closure_set(v___f_6520_, 0, v___x_6519_);
v___x_6521_ = lean_unsigned_to_nat(0u);
v___x_6522_ = 0;
v___x_6523_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_s_6514_, v___f_6520_);
v___x_6524_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6521_, v___x_6522_, v___x_6523_, v___f_6517_);
return v___x_6524_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_fromBytes___lam__2___boxed(lean_object* v_content_6525_, lean_object* v_s_6526_, lean_object* v___y_6527_){
_start:
{
lean_object* v_res_6528_; 
v_res_6528_ = l_Std_Http_Body_fromBytes___lam__2(v_content_6525_, v_s_6526_);
return v_res_6528_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_fromBytes(lean_object* v_content_6529_){
_start:
{
lean_object* v___f_6531_; lean_object* v___x_6532_; 
v___f_6531_ = lean_alloc_closure((void*)(l_Std_Http_Body_fromBytes___lam__2___boxed), 3, 1);
lean_closure_set(v___f_6531_, 0, v_content_6529_);
v___x_6532_ = l_Std_Http_Body_stream(v___f_6531_);
return v___x_6532_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_fromBytes___boxed(lean_object* v_content_6533_, lean_object* v_a_6534_){
_start:
{
lean_object* v_res_6535_; 
v_res_6535_ = l_Std_Http_Body_fromBytes(v_content_6533_);
return v_res_6535_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_empty___lam__1(lean_object* v_a_6536_, lean_object* v___f_6537_, lean_object* v_x_6538_){
_start:
{
if (lean_obj_tag(v_x_6538_) == 0)
{
lean_object* v_a_6540_; lean_object* v___x_6542_; uint8_t v_isShared_6543_; uint8_t v_isSharedCheck_6548_; 
lean_dec_ref(v___f_6537_);
lean_dec_ref(v_a_6536_);
v_a_6540_ = lean_ctor_get(v_x_6538_, 0);
v_isSharedCheck_6548_ = !lean_is_exclusive(v_x_6538_);
if (v_isSharedCheck_6548_ == 0)
{
v___x_6542_ = v_x_6538_;
v_isShared_6543_ = v_isSharedCheck_6548_;
goto v_resetjp_6541_;
}
else
{
lean_inc(v_a_6540_);
lean_dec(v_x_6538_);
v___x_6542_ = lean_box(0);
v_isShared_6543_ = v_isSharedCheck_6548_;
goto v_resetjp_6541_;
}
v_resetjp_6541_:
{
lean_object* v___x_6545_; 
if (v_isShared_6543_ == 0)
{
v___x_6545_ = v___x_6542_;
goto v_reusejp_6544_;
}
else
{
lean_object* v_reuseFailAlloc_6547_; 
v_reuseFailAlloc_6547_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6547_, 0, v_a_6540_);
v___x_6545_ = v_reuseFailAlloc_6547_;
goto v_reusejp_6544_;
}
v_reusejp_6544_:
{
lean_object* v___x_6546_; 
v___x_6546_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6546_, 0, v___x_6545_);
return v___x_6546_;
}
}
}
else
{
lean_object* v___x_6549_; uint8_t v___x_6550_; lean_object* v___x_6551_; lean_object* v___x_6552_; 
lean_dec_ref_known(v_x_6538_, 1);
v___x_6549_ = lean_unsigned_to_nat(0u);
v___x_6550_ = 0;
v___x_6551_ = l_Std_Http_Body_Stream_close(v_a_6536_);
v___x_6552_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6549_, v___x_6550_, v___x_6551_, v___f_6537_);
return v___x_6552_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_empty___lam__1___boxed(lean_object* v_a_6553_, lean_object* v___f_6554_, lean_object* v_x_6555_, lean_object* v___y_6556_){
_start:
{
lean_object* v_res_6557_; 
v_res_6557_ = l_Std_Http_Body_empty___lam__1(v_a_6553_, v___f_6554_, v_x_6555_);
return v_res_6557_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_empty___lam__2(lean_object* v_x_6564_){
_start:
{
if (lean_obj_tag(v_x_6564_) == 0)
{
lean_object* v___x_6566_; 
v___x_6566_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6566_, 0, v_x_6564_);
return v___x_6566_;
}
else
{
lean_object* v_a_6567_; lean_object* v___f_6568_; lean_object* v___f_6569_; lean_object* v___x_6570_; lean_object* v___f_6571_; uint8_t v___x_6572_; lean_object* v___x_6573_; lean_object* v___x_6574_; 
v_a_6567_ = lean_ctor_get(v_x_6564_, 0);
lean_inc_n(v_a_6567_, 2);
v___f_6568_ = lean_alloc_closure((void*)(l_Std_Http_Body_stream___lam__0___boxed), 3, 1);
lean_closure_set(v___f_6568_, 0, v_x_6564_);
v___f_6569_ = lean_alloc_closure((void*)(l_Std_Http_Body_empty___lam__1___boxed), 4, 2);
lean_closure_set(v___f_6569_, 0, v_a_6567_);
lean_closure_set(v___f_6569_, 1, v___f_6568_);
v___x_6570_ = lean_unsigned_to_nat(0u);
v___f_6571_ = ((lean_object*)(l_Std_Http_Body_empty___lam__2___closed__2));
v___x_6572_ = 0;
v___x_6573_ = l_Std_Mutex_atomically___at___00Std_Http_Body_Stream_tryRecv_spec__2___redArg(v_a_6567_, v___f_6571_);
v___x_6574_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6570_, v___x_6572_, v___x_6573_, v___f_6569_);
return v___x_6574_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_empty___lam__2___boxed(lean_object* v_x_6575_, lean_object* v___y_6576_){
_start:
{
lean_object* v_res_6577_; 
v_res_6577_ = l_Std_Http_Body_empty___lam__2(v_x_6575_);
return v_res_6577_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_empty(){
_start:
{
lean_object* v___f_6580_; lean_object* v___x_6581_; uint8_t v___x_6582_; lean_object* v___x_6583_; lean_object* v___x_6584_; 
v___f_6580_ = ((lean_object*)(l_Std_Http_Body_empty___closed__0));
v___x_6581_ = lean_unsigned_to_nat(0u);
v___x_6582_ = 0;
v___x_6583_ = l_Std_Http_Body_mkStream();
v___x_6584_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6581_, v___x_6582_, v___x_6583_, v___f_6580_);
return v___x_6584_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_empty___boxed(lean_object* v_a_6585_){
_start:
{
lean_object* v_res_6586_; 
v_res_6586_ = l_Std_Http_Body_empty();
return v_res_6586_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_instCoeResponseStreamAny___lam__0(lean_object* v___x_6609_, lean_object* v_f_6610_){
_start:
{
lean_object* v_line_6611_; lean_object* v_body_6612_; lean_object* v_extensions_6613_; lean_object* v___x_6615_; uint8_t v_isShared_6616_; uint8_t v_isSharedCheck_6621_; 
v_line_6611_ = lean_ctor_get(v_f_6610_, 0);
v_body_6612_ = lean_ctor_get(v_f_6610_, 1);
v_extensions_6613_ = lean_ctor_get(v_f_6610_, 2);
v_isSharedCheck_6621_ = !lean_is_exclusive(v_f_6610_);
if (v_isSharedCheck_6621_ == 0)
{
v___x_6615_ = v_f_6610_;
v_isShared_6616_ = v_isSharedCheck_6621_;
goto v_resetjp_6614_;
}
else
{
lean_inc(v_extensions_6613_);
lean_inc(v_body_6612_);
lean_inc(v_line_6611_);
lean_dec(v_f_6610_);
v___x_6615_ = lean_box(0);
v_isShared_6616_ = v_isSharedCheck_6621_;
goto v_resetjp_6614_;
}
v_resetjp_6614_:
{
lean_object* v___x_6617_; lean_object* v___x_6619_; 
v___x_6617_ = l_Std_Http_Body_Any_ofBody___redArg(v___x_6609_, v_body_6612_);
if (v_isShared_6616_ == 0)
{
lean_ctor_set(v___x_6615_, 1, v___x_6617_);
v___x_6619_ = v___x_6615_;
goto v_reusejp_6618_;
}
else
{
lean_object* v_reuseFailAlloc_6620_; 
v_reuseFailAlloc_6620_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6620_, 0, v_line_6611_);
lean_ctor_set(v_reuseFailAlloc_6620_, 1, v___x_6617_);
lean_ctor_set(v_reuseFailAlloc_6620_, 2, v_extensions_6613_);
v___x_6619_ = v_reuseFailAlloc_6620_;
goto v_reusejp_6618_;
}
v_reusejp_6618_:
{
return v___x_6619_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___lam__0(lean_object* v___x_6625_, lean_object* v_x_6626_){
_start:
{
if (lean_obj_tag(v_x_6626_) == 0)
{
lean_object* v_a_6628_; lean_object* v___x_6630_; uint8_t v_isShared_6631_; uint8_t v_isSharedCheck_6636_; 
lean_dec_ref(v___x_6625_);
v_a_6628_ = lean_ctor_get(v_x_6626_, 0);
v_isSharedCheck_6636_ = !lean_is_exclusive(v_x_6626_);
if (v_isSharedCheck_6636_ == 0)
{
v___x_6630_ = v_x_6626_;
v_isShared_6631_ = v_isSharedCheck_6636_;
goto v_resetjp_6629_;
}
else
{
lean_inc(v_a_6628_);
lean_dec(v_x_6626_);
v___x_6630_ = lean_box(0);
v_isShared_6631_ = v_isSharedCheck_6636_;
goto v_resetjp_6629_;
}
v_resetjp_6629_:
{
lean_object* v___x_6633_; 
if (v_isShared_6631_ == 0)
{
v___x_6633_ = v___x_6630_;
goto v_reusejp_6632_;
}
else
{
lean_object* v_reuseFailAlloc_6635_; 
v_reuseFailAlloc_6635_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6635_, 0, v_a_6628_);
v___x_6633_ = v_reuseFailAlloc_6635_;
goto v_reusejp_6632_;
}
v_reusejp_6632_:
{
lean_object* v___x_6634_; 
v___x_6634_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6634_, 0, v___x_6633_);
return v___x_6634_;
}
}
}
else
{
lean_object* v_a_6637_; lean_object* v___x_6639_; uint8_t v_isShared_6640_; uint8_t v_isSharedCheck_6656_; 
v_a_6637_ = lean_ctor_get(v_x_6626_, 0);
v_isSharedCheck_6656_ = !lean_is_exclusive(v_x_6626_);
if (v_isSharedCheck_6656_ == 0)
{
v___x_6639_ = v_x_6626_;
v_isShared_6640_ = v_isSharedCheck_6656_;
goto v_resetjp_6638_;
}
else
{
lean_inc(v_a_6637_);
lean_dec(v_x_6626_);
v___x_6639_ = lean_box(0);
v_isShared_6640_ = v_isSharedCheck_6656_;
goto v_resetjp_6638_;
}
v_resetjp_6638_:
{
lean_object* v_line_6641_; lean_object* v_body_6642_; lean_object* v_extensions_6643_; lean_object* v___x_6645_; uint8_t v_isShared_6646_; uint8_t v_isSharedCheck_6655_; 
v_line_6641_ = lean_ctor_get(v_a_6637_, 0);
v_body_6642_ = lean_ctor_get(v_a_6637_, 1);
v_extensions_6643_ = lean_ctor_get(v_a_6637_, 2);
v_isSharedCheck_6655_ = !lean_is_exclusive(v_a_6637_);
if (v_isSharedCheck_6655_ == 0)
{
v___x_6645_ = v_a_6637_;
v_isShared_6646_ = v_isSharedCheck_6655_;
goto v_resetjp_6644_;
}
else
{
lean_inc(v_extensions_6643_);
lean_inc(v_body_6642_);
lean_inc(v_line_6641_);
lean_dec(v_a_6637_);
v___x_6645_ = lean_box(0);
v_isShared_6646_ = v_isSharedCheck_6655_;
goto v_resetjp_6644_;
}
v_resetjp_6644_:
{
lean_object* v___x_6647_; lean_object* v___x_6649_; 
v___x_6647_ = l_Std_Http_Body_Any_ofBody___redArg(v___x_6625_, v_body_6642_);
if (v_isShared_6646_ == 0)
{
lean_ctor_set(v___x_6645_, 1, v___x_6647_);
v___x_6649_ = v___x_6645_;
goto v_reusejp_6648_;
}
else
{
lean_object* v_reuseFailAlloc_6654_; 
v_reuseFailAlloc_6654_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6654_, 0, v_line_6641_);
lean_ctor_set(v_reuseFailAlloc_6654_, 1, v___x_6647_);
lean_ctor_set(v_reuseFailAlloc_6654_, 2, v_extensions_6643_);
v___x_6649_ = v_reuseFailAlloc_6654_;
goto v_reusejp_6648_;
}
v_reusejp_6648_:
{
lean_object* v___x_6651_; 
if (v_isShared_6640_ == 0)
{
lean_ctor_set(v___x_6639_, 0, v___x_6649_);
v___x_6651_ = v___x_6639_;
goto v_reusejp_6650_;
}
else
{
lean_object* v_reuseFailAlloc_6653_; 
v_reuseFailAlloc_6653_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6653_, 0, v___x_6649_);
v___x_6651_ = v_reuseFailAlloc_6653_;
goto v_reusejp_6650_;
}
v_reusejp_6650_:
{
lean_object* v___x_6652_; 
v___x_6652_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6652_, 0, v___x_6651_);
return v___x_6652_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___lam__0___boxed(lean_object* v___x_6657_, lean_object* v_x_6658_, lean_object* v___y_6659_){
_start:
{
lean_object* v_res_6660_; 
v_res_6660_ = l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___lam__0(v___x_6657_, v_x_6658_);
return v_res_6660_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___lam__1(lean_object* v___f_6661_, lean_object* v_action_6662_, lean_object* v___y_6663_){
_start:
{
lean_object* v___x_6665_; uint8_t v___x_6666_; lean_object* v___x_6667_; lean_object* v___x_6668_; 
v___x_6665_ = lean_unsigned_to_nat(0u);
v___x_6666_ = 0;
lean_inc_ref(v___y_6663_);
v___x_6667_ = lean_apply_2(v_action_6662_, v___y_6663_, lean_box(0));
v___x_6668_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6665_, v___x_6666_, v___x_6667_, v___f_6661_);
return v___x_6668_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___lam__1___boxed(lean_object* v___f_6669_, lean_object* v_action_6670_, lean_object* v___y_6671_, lean_object* v___y_6672_){
_start:
{
lean_object* v_res_6673_; 
v_res_6673_ = l_Std_Http_Body_instCoeContextAsyncResponseStreamAny___lam__1(v___f_6669_, v_action_6670_, v___y_6671_);
lean_dec_ref(v___y_6671_);
return v_res_6673_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_instCoeAsyncResponseStreamContextAsyncAny___lam__1(lean_object* v___f_6679_, lean_object* v_action_6680_, lean_object* v___y_6681_){
_start:
{
lean_object* v___x_6683_; uint8_t v___x_6684_; lean_object* v___x_6685_; lean_object* v___x_6686_; 
v___x_6683_ = lean_unsigned_to_nat(0u);
v___x_6684_ = 0;
v___x_6685_ = lean_apply_1(v_action_6680_, lean_box(0));
v___x_6686_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6683_, v___x_6684_, v___x_6685_, v___f_6679_);
return v___x_6686_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_instCoeAsyncResponseStreamContextAsyncAny___lam__1___boxed(lean_object* v___f_6687_, lean_object* v_action_6688_, lean_object* v___y_6689_, lean_object* v___y_6690_){
_start:
{
lean_object* v_res_6691_; 
v_res_6691_ = l_Std_Http_Body_instCoeAsyncResponseStreamContextAsyncAny___lam__1(v___f_6687_, v_action_6688_, v___y_6689_);
lean_dec_ref(v___y_6689_);
return v_res_6691_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Request_Builder_stream___lam__0(lean_object* v_builder_6695_, lean_object* v_x_6696_){
_start:
{
if (lean_obj_tag(v_x_6696_) == 0)
{
lean_object* v_a_6698_; lean_object* v___x_6700_; uint8_t v_isShared_6701_; uint8_t v_isSharedCheck_6706_; 
v_a_6698_ = lean_ctor_get(v_x_6696_, 0);
v_isSharedCheck_6706_ = !lean_is_exclusive(v_x_6696_);
if (v_isSharedCheck_6706_ == 0)
{
v___x_6700_ = v_x_6696_;
v_isShared_6701_ = v_isSharedCheck_6706_;
goto v_resetjp_6699_;
}
else
{
lean_inc(v_a_6698_);
lean_dec(v_x_6696_);
v___x_6700_ = lean_box(0);
v_isShared_6701_ = v_isSharedCheck_6706_;
goto v_resetjp_6699_;
}
v_resetjp_6699_:
{
lean_object* v___x_6703_; 
if (v_isShared_6701_ == 0)
{
v___x_6703_ = v___x_6700_;
goto v_reusejp_6702_;
}
else
{
lean_object* v_reuseFailAlloc_6705_; 
v_reuseFailAlloc_6705_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6705_, 0, v_a_6698_);
v___x_6703_ = v_reuseFailAlloc_6705_;
goto v_reusejp_6702_;
}
v_reusejp_6702_:
{
lean_object* v___x_6704_; 
v___x_6704_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6704_, 0, v___x_6703_);
return v___x_6704_;
}
}
}
else
{
lean_object* v_a_6707_; lean_object* v___x_6709_; uint8_t v_isShared_6710_; uint8_t v_isSharedCheck_6716_; 
v_a_6707_ = lean_ctor_get(v_x_6696_, 0);
v_isSharedCheck_6716_ = !lean_is_exclusive(v_x_6696_);
if (v_isSharedCheck_6716_ == 0)
{
v___x_6709_ = v_x_6696_;
v_isShared_6710_ = v_isSharedCheck_6716_;
goto v_resetjp_6708_;
}
else
{
lean_inc(v_a_6707_);
lean_dec(v_x_6696_);
v___x_6709_ = lean_box(0);
v_isShared_6710_ = v_isSharedCheck_6716_;
goto v_resetjp_6708_;
}
v_resetjp_6708_:
{
lean_object* v___x_6711_; lean_object* v___x_6713_; 
v___x_6711_ = l_Std_Http_Request_Builder_body___redArg(v_builder_6695_, v_a_6707_);
if (v_isShared_6710_ == 0)
{
lean_ctor_set(v___x_6709_, 0, v___x_6711_);
v___x_6713_ = v___x_6709_;
goto v_reusejp_6712_;
}
else
{
lean_object* v_reuseFailAlloc_6715_; 
v_reuseFailAlloc_6715_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6715_, 0, v___x_6711_);
v___x_6713_ = v_reuseFailAlloc_6715_;
goto v_reusejp_6712_;
}
v_reusejp_6712_:
{
lean_object* v___x_6714_; 
v___x_6714_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6714_, 0, v___x_6713_);
return v___x_6714_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Request_Builder_stream___lam__0___boxed(lean_object* v_builder_6717_, lean_object* v_x_6718_, lean_object* v___y_6719_){
_start:
{
lean_object* v_res_6720_; 
v_res_6720_ = l_Std_Http_Request_Builder_stream___lam__0(v_builder_6717_, v_x_6718_);
lean_dec_ref(v_builder_6717_);
return v_res_6720_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Request_Builder_stream(lean_object* v_builder_6721_, lean_object* v_gen_6722_){
_start:
{
lean_object* v___f_6724_; lean_object* v___x_6725_; uint8_t v___x_6726_; lean_object* v___x_6727_; lean_object* v___x_6728_; 
v___f_6724_ = lean_alloc_closure((void*)(l_Std_Http_Request_Builder_stream___lam__0___boxed), 3, 1);
lean_closure_set(v___f_6724_, 0, v_builder_6721_);
v___x_6725_ = lean_unsigned_to_nat(0u);
v___x_6726_ = 0;
v___x_6727_ = l_Std_Http_Body_stream(v_gen_6722_);
v___x_6728_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6725_, v___x_6726_, v___x_6727_, v___f_6724_);
return v___x_6728_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Request_Builder_stream___boxed(lean_object* v_builder_6729_, lean_object* v_gen_6730_, lean_object* v_a_6731_){
_start:
{
lean_object* v_res_6732_; 
v_res_6732_ = l_Std_Http_Request_Builder_stream(v_builder_6729_, v_gen_6730_);
return v_res_6732_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Response_Builder_stream___lam__0(lean_object* v_builder_6733_, lean_object* v_x_6734_){
_start:
{
if (lean_obj_tag(v_x_6734_) == 0)
{
lean_object* v_a_6736_; lean_object* v___x_6738_; uint8_t v_isShared_6739_; uint8_t v_isSharedCheck_6744_; 
v_a_6736_ = lean_ctor_get(v_x_6734_, 0);
v_isSharedCheck_6744_ = !lean_is_exclusive(v_x_6734_);
if (v_isSharedCheck_6744_ == 0)
{
v___x_6738_ = v_x_6734_;
v_isShared_6739_ = v_isSharedCheck_6744_;
goto v_resetjp_6737_;
}
else
{
lean_inc(v_a_6736_);
lean_dec(v_x_6734_);
v___x_6738_ = lean_box(0);
v_isShared_6739_ = v_isSharedCheck_6744_;
goto v_resetjp_6737_;
}
v_resetjp_6737_:
{
lean_object* v___x_6741_; 
if (v_isShared_6739_ == 0)
{
v___x_6741_ = v___x_6738_;
goto v_reusejp_6740_;
}
else
{
lean_object* v_reuseFailAlloc_6743_; 
v_reuseFailAlloc_6743_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6743_, 0, v_a_6736_);
v___x_6741_ = v_reuseFailAlloc_6743_;
goto v_reusejp_6740_;
}
v_reusejp_6740_:
{
lean_object* v___x_6742_; 
v___x_6742_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6742_, 0, v___x_6741_);
return v___x_6742_;
}
}
}
else
{
lean_object* v_a_6745_; lean_object* v___x_6747_; uint8_t v_isShared_6748_; uint8_t v_isSharedCheck_6754_; 
v_a_6745_ = lean_ctor_get(v_x_6734_, 0);
v_isSharedCheck_6754_ = !lean_is_exclusive(v_x_6734_);
if (v_isSharedCheck_6754_ == 0)
{
v___x_6747_ = v_x_6734_;
v_isShared_6748_ = v_isSharedCheck_6754_;
goto v_resetjp_6746_;
}
else
{
lean_inc(v_a_6745_);
lean_dec(v_x_6734_);
v___x_6747_ = lean_box(0);
v_isShared_6748_ = v_isSharedCheck_6754_;
goto v_resetjp_6746_;
}
v_resetjp_6746_:
{
lean_object* v___x_6749_; lean_object* v___x_6751_; 
v___x_6749_ = l_Std_Http_Response_Builder_body___redArg(v_builder_6733_, v_a_6745_);
if (v_isShared_6748_ == 0)
{
lean_ctor_set(v___x_6747_, 0, v___x_6749_);
v___x_6751_ = v___x_6747_;
goto v_reusejp_6750_;
}
else
{
lean_object* v_reuseFailAlloc_6753_; 
v_reuseFailAlloc_6753_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6753_, 0, v___x_6749_);
v___x_6751_ = v_reuseFailAlloc_6753_;
goto v_reusejp_6750_;
}
v_reusejp_6750_:
{
lean_object* v___x_6752_; 
v___x_6752_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6752_, 0, v___x_6751_);
return v___x_6752_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Response_Builder_stream___lam__0___boxed(lean_object* v_builder_6755_, lean_object* v_x_6756_, lean_object* v___y_6757_){
_start:
{
lean_object* v_res_6758_; 
v_res_6758_ = l_Std_Http_Response_Builder_stream___lam__0(v_builder_6755_, v_x_6756_);
lean_dec_ref(v_builder_6755_);
return v_res_6758_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Response_Builder_stream(lean_object* v_builder_6759_, lean_object* v_gen_6760_){
_start:
{
lean_object* v___f_6762_; lean_object* v___x_6763_; uint8_t v___x_6764_; lean_object* v___x_6765_; lean_object* v___x_6766_; 
v___f_6762_ = lean_alloc_closure((void*)(l_Std_Http_Response_Builder_stream___lam__0___boxed), 3, 1);
lean_closure_set(v___f_6762_, 0, v_builder_6759_);
v___x_6763_ = lean_unsigned_to_nat(0u);
v___x_6764_ = 0;
v___x_6765_ = l_Std_Http_Body_stream(v_gen_6760_);
v___x_6766_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_6763_, v___x_6764_, v___x_6765_, v___f_6762_);
return v___x_6766_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Response_Builder_stream___boxed(lean_object* v_builder_6767_, lean_object* v_gen_6768_, lean_object* v_a_6769_){
_start:
{
lean_object* v_res_6770_; 
v_res_6770_ = l_Std_Http_Response_Builder_stream(v_builder_6767_, v_gen_6768_);
return v_res_6770_;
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
