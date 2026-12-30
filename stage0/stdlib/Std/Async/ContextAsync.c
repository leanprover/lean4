// Lean compiler output
// Module: Std.Async.ContextAsync
// Imports: public import Std.Internal.UV public import Std.Async.Timer public import Std.Sync.CancellationContext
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
lean_object* l_Std_CancellationContext_cancel(lean_object*, lean_object*);
lean_object* l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Except_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_task_map(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Std_Async_BaseAsync_toRawBaseIO___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_as_task(lean_object*, lean_object*);
lean_object* lean_task_bind(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Std_CancellationContext_fork(lean_object*);
lean_object* lean_io_promise_resolve(lean_object*, lean_object*);
lean_object* l_IO_Promise_result_x21___redArg(lean_object*);
lean_object* l_BaseIO_chainTask___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_io_promise_new();
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Std_Async_EAsync_forInCursorSync___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_CancellationToken_selector(lean_object*);
lean_object* lean_task_pure(lean_object*);
lean_object* l_Std_Async_EAsync_instMonad___redArg();
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Function_const___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_CancellationContext_new();
lean_object* l_Std_CancellationToken_getCancellationReason(lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Std_Async_EAsync_bind___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Std_CancellationToken_wait(lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Std_CancellationToken_isCancelled(lean_object*);
uint8_t lean_io_check_canceled();
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_runIn___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_runIn___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_runIn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_runIn___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_run___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_run___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_run___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_run___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_run___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_run___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ContextAsync_run___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_run___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ContextAsync_run___redArg___closed__0 = (const lean_object*)&l_Std_Async_ContextAsync_run___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_run___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_run___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_run(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_run___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_getContext(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_getContext___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_isCancelled___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_isCancelled___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_isCancelled___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_isCancelled___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ContextAsync_isCancelled___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_isCancelled___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ContextAsync_isCancelled___closed__0 = (const lean_object*)&l_Std_Async_ContextAsync_isCancelled___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_isCancelled(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_isCancelled___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_getCancellationReason___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_getCancellationReason___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ContextAsync_getCancellationReason___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_getCancellationReason___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ContextAsync_getCancellationReason___closed__0 = (const lean_object*)&l_Std_Async_ContextAsync_getCancellationReason___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_getCancellationReason(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_getCancellationReason___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_cancel___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_cancel___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_cancel(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_cancel___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_doneSelector___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_doneSelector___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ContextAsync_doneSelector___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_doneSelector___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ContextAsync_doneSelector___closed__0 = (const lean_object*)&l_Std_Async_ContextAsync_doneSelector___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_doneSelector(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_doneSelector___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_awaitCancellation___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_awaitCancellation___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_awaitCancellation___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_awaitCancellation___lam__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ContextAsync_awaitCancellation___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_awaitCancellation___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ContextAsync_awaitCancellation___closed__0 = (const lean_object*)&l_Std_Async_ContextAsync_awaitCancellation___closed__0_value;
static const lean_closure_object l_Std_Async_ContextAsync_awaitCancellation___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_awaitCancellation___lam__1___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_ContextAsync_awaitCancellation___closed__0_value)} };
static const lean_object* l_Std_Async_ContextAsync_awaitCancellation___closed__1 = (const lean_object*)&l_Std_Async_ContextAsync_awaitCancellation___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_awaitCancellation(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_awaitCancellation___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__11(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__11___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__12(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__16(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__16___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ContextAsync_concurrently___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_concurrently___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ContextAsync_concurrently___redArg___closed__0 = (const lean_object*)&l_Std_Async_ContextAsync_concurrently___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__0 = (const lean_object*)&l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__0_value;
static const lean_closure_object l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__1___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__1 = (const lean_object*)&l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__1_value;
static lean_once_cell_t l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__2;
static lean_once_cell_t l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__3;
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Async_ContextAsync_background___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Async_ContextAsync_background___redArg___lam__3___closed__0 = (const lean_object*)&l_Std_Async_ContextAsync_background___redArg___lam__3___closed__0_value;
static const lean_ctor_object l_Std_Async_ContextAsync_background___redArg___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_ContextAsync_background___redArg___lam__3___closed__0_value)}};
static const lean_object* l_Std_Async_ContextAsync_background___redArg___lam__3___closed__1 = (const lean_object*)&l_Std_Async_ContextAsync_background___redArg___lam__3___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_disown___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_disown___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_disown___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_disown___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_disown(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_disown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__2(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Async_ContextAsync_raceAll___redArg___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "ContextAsync.raceAll requires at least one computation"};
static const lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__4___closed__0 = (const lean_object*)&l_Std_Async_ContextAsync_raceAll___redArg___lam__4___closed__0_value;
static const lean_ctor_object l_Std_Async_ContextAsync_raceAll___redArg___lam__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_Std_Async_ContextAsync_raceAll___redArg___lam__4___closed__0_value)}};
static const lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__4___closed__1 = (const lean_object*)&l_Std_Async_ContextAsync_raceAll___redArg___lam__4___closed__1_value;
static const lean_ctor_object l_Std_Async_ContextAsync_raceAll___redArg___lam__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_ContextAsync_raceAll___redArg___lam__4___closed__1_value)}};
static const lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__4___closed__2 = (const lean_object*)&l_Std_Async_ContextAsync_raceAll___redArg___lam__4___closed__2_value;
static const lean_ctor_object l_Std_Async_ContextAsync_raceAll___redArg___lam__4___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_ContextAsync_raceAll___redArg___lam__4___closed__2_value)}};
static const lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__4___closed__3 = (const lean_object*)&l_Std_Async_ContextAsync_raceAll___redArg___lam__4___closed__3_value;
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__13(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__17(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__17___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ContextAsync_raceAll___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_raceAll___redArg___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ContextAsync_raceAll___redArg___closed__0 = (const lean_object*)&l_Std_Async_ContextAsync_raceAll___redArg___closed__0_value;
static const lean_closure_object l_Std_Async_ContextAsync_raceAll___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_raceAll___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ContextAsync_raceAll___redArg___closed__1 = (const lean_object*)&l_Std_Async_ContextAsync_raceAll___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadAsyncAsyncTask___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadAsyncAsyncTask___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ContextAsync_instMonadAsyncAsyncTask___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_instMonadAsyncAsyncTask___lam__5___boxed, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Std_Async_ContextAsync_run___redArg___closed__0_value),((lean_object*)&l_Std_Async_ContextAsync_concurrently___redArg___closed__0_value)} };
static const lean_object* l_Std_Async_ContextAsync_instMonadAsyncAsyncTask___closed__0 = (const lean_object*)&l_Std_Async_ContextAsync_instMonadAsyncAsyncTask___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Async_ContextAsync_instMonadAsyncAsyncTask = (const lean_object*)&l_Std_Async_ContextAsync_instMonadAsyncAsyncTask___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instFunctor___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instFunctor___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instFunctor___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instFunctor___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ContextAsync_instFunctor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_instFunctor___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ContextAsync_instFunctor___closed__0 = (const lean_object*)&l_Std_Async_ContextAsync_instFunctor___closed__0_value;
static const lean_closure_object l_Std_Async_ContextAsync_instFunctor___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_instFunctor___lam__1___boxed, .m_arity = 7, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_ContextAsync_instFunctor___closed__0_value)} };
static const lean_object* l_Std_Async_ContextAsync_instFunctor___closed__1 = (const lean_object*)&l_Std_Async_ContextAsync_instFunctor___closed__1_value;
static const lean_ctor_object l_Std_Async_ContextAsync_instFunctor___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_ContextAsync_instFunctor___closed__0_value),((lean_object*)&l_Std_Async_ContextAsync_instFunctor___closed__1_value)}};
static const lean_object* l_Std_Async_ContextAsync_instFunctor___closed__2 = (const lean_object*)&l_Std_Async_ContextAsync_instFunctor___closed__2_value;
LEAN_EXPORT const lean_object* l_Std_Async_ContextAsync_instFunctor = (const lean_object*)&l_Std_Async_ContextAsync_instFunctor___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ContextAsync_instMonad___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_instMonad___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ContextAsync_instMonad___closed__0 = (const lean_object*)&l_Std_Async_ContextAsync_instMonad___closed__0_value;
static const lean_closure_object l_Std_Async_ContextAsync_instMonad___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_instMonad___lam__2___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ContextAsync_instMonad___closed__1 = (const lean_object*)&l_Std_Async_ContextAsync_instMonad___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad;
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadLiftIO___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadLiftIO___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ContextAsync_instMonadLiftIO___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_instMonadLiftIO___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ContextAsync_instMonadLiftIO___closed__0 = (const lean_object*)&l_Std_Async_ContextAsync_instMonadLiftIO___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Async_ContextAsync_instMonadLiftIO = (const lean_object*)&l_Std_Async_ContextAsync_instMonadLiftIO___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadLiftBaseIO___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadLiftBaseIO___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ContextAsync_instMonadLiftBaseIO___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_instMonadLiftBaseIO___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ContextAsync_instMonadLiftBaseIO___closed__0 = (const lean_object*)&l_Std_Async_ContextAsync_instMonadLiftBaseIO___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Async_ContextAsync_instMonadLiftBaseIO = (const lean_object*)&l_Std_Async_ContextAsync_instMonadLiftBaseIO___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ContextAsync_instMonadExceptError___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_instMonadExceptError___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ContextAsync_instMonadExceptError___closed__0 = (const lean_object*)&l_Std_Async_ContextAsync_instMonadExceptError___closed__0_value;
static const lean_closure_object l_Std_Async_ContextAsync_instMonadExceptError___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_instMonadExceptError___lam__2___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ContextAsync_instMonadExceptError___closed__1 = (const lean_object*)&l_Std_Async_ContextAsync_instMonadExceptError___closed__1_value;
static const lean_ctor_object l_Std_Async_ContextAsync_instMonadExceptError___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_ContextAsync_instMonadExceptError___closed__0_value),((lean_object*)&l_Std_Async_ContextAsync_instMonadExceptError___closed__1_value)}};
static const lean_object* l_Std_Async_ContextAsync_instMonadExceptError___closed__2 = (const lean_object*)&l_Std_Async_ContextAsync_instMonadExceptError___closed__2_value;
LEAN_EXPORT const lean_object* l_Std_Async_ContextAsync_instMonadExceptError = (const lean_object*)&l_Std_Async_ContextAsync_instMonadExceptError___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadFinally___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadFinally___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadFinally___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadFinally___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ContextAsync_instMonadFinally___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_instMonadFinally___lam__1___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ContextAsync_instMonadFinally___closed__0 = (const lean_object*)&l_Std_Async_ContextAsync_instMonadFinally___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Async_ContextAsync_instMonadFinally = (const lean_object*)&l_Std_Async_ContextAsync_instMonadFinally___closed__0_value;
static const lean_string_object l_Std_Async_ContextAsync_instInhabited___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "(`Inhabited.default` for `IO.Error`)"};
static const lean_object* l_Std_Async_ContextAsync_instInhabited___redArg___lam__0___closed__0 = (const lean_object*)&l_Std_Async_ContextAsync_instInhabited___redArg___lam__0___closed__0_value;
static const lean_ctor_object l_Std_Async_ContextAsync_instInhabited___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_Std_Async_ContextAsync_instInhabited___redArg___lam__0___closed__0_value)}};
static const lean_object* l_Std_Async_ContextAsync_instInhabited___redArg___lam__0___closed__1 = (const lean_object*)&l_Std_Async_ContextAsync_instInhabited___redArg___lam__0___closed__1_value;
static const lean_ctor_object l_Std_Async_ContextAsync_instInhabited___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_ContextAsync_instInhabited___redArg___lam__0___closed__1_value)}};
static const lean_object* l_Std_Async_ContextAsync_instInhabited___redArg___lam__0___closed__2 = (const lean_object*)&l_Std_Async_ContextAsync_instInhabited___redArg___lam__0___closed__2_value;
static const lean_ctor_object l_Std_Async_ContextAsync_instInhabited___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_ContextAsync_instInhabited___redArg___lam__0___closed__2_value)}};
static const lean_object* l_Std_Async_ContextAsync_instInhabited___redArg___lam__0___closed__3 = (const lean_object*)&l_Std_Async_ContextAsync_instInhabited___redArg___lam__0___closed__3_value;
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ContextAsync_instInhabited___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_instInhabited___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ContextAsync_instInhabited___redArg___closed__0 = (const lean_object*)&l_Std_Async_ContextAsync_instInhabited___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited___redArg();
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadAwaitAsyncTask___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadAwaitAsyncTask___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ContextAsync_instMonadAwaitAsyncTask___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_instMonadAwaitAsyncTask___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ContextAsync_instMonadAwaitAsyncTask___closed__0 = (const lean_object*)&l_Std_Async_ContextAsync_instMonadAwaitAsyncTask___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Async_ContextAsync_instMonadAwaitAsyncTask = (const lean_object*)&l_Std_Async_ContextAsync_instMonadAwaitAsyncTask___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___redArg___lam__1(lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ContextAsync_forIn___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_forIn___redArg___lam__1, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Std_Async_ContextAsync_forIn___redArg___closed__0 = (const lean_object*)&l_Std_Async_ContextAsync_forIn___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInLoopUnit___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInLoopUnit___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInLoopUnit___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInLoopUnit___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ContextAsync_instForInLoopUnit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_instForInLoopUnit___lam__2___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ContextAsync_instForInLoopUnit___closed__0 = (const lean_object*)&l_Std_Async_ContextAsync_instForInLoopUnit___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Async_ContextAsync_instForInLoopUnit = (const lean_object*)&l_Std_Async_ContextAsync_instForInLoopUnit___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ContextAsync_instForInList___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_instForInList___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ContextAsync_instForInList___redArg___closed__0 = (const lean_object*)&l_Std_Async_ContextAsync_instForInList___redArg___closed__0_value;
static const lean_closure_object l_Std_Async_ContextAsync_instForInList___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_instForInList___redArg___lam__2___boxed, .m_arity = 7, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_ContextAsync_instForInList___redArg___closed__0_value)} };
static const lean_object* l_Std_Async_ContextAsync_instForInList___redArg___closed__1 = (const lean_object*)&l_Std_Async_ContextAsync_instForInList___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg();
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_Async_ContextAsync_instForInList___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_ContextAsync_instForInList___closed__0;
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ContextAsync_instForInArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_instForInArray___redArg___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ContextAsync_instForInArray___redArg___closed__0 = (const lean_object*)&l_Std_Async_ContextAsync_instForInArray___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg();
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ContextAsync_instForInRangeNat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_instForInRangeNat___lam__2___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ContextAsync_instForInRangeNat___closed__0 = (const lean_object*)&l_Std_Async_ContextAsync_instForInRangeNat___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Async_ContextAsync_instForInRangeNat = (const lean_object*)&l_Std_Async_ContextAsync_instForInRangeNat___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRcoNat___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRcoNat___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRcoNat___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRcoNat___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ContextAsync_instForInRcoNat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_instForInRcoNat___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ContextAsync_instForInRcoNat___closed__0 = (const lean_object*)&l_Std_Async_ContextAsync_instForInRcoNat___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Async_ContextAsync_instForInRcoNat = (const lean_object*)&l_Std_Async_ContextAsync_instForInRcoNat___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRioNat___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRioNat___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRioNat___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRioNat___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ContextAsync_instForInRioNat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_instForInRioNat___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ContextAsync_instForInRioNat___closed__0 = (const lean_object*)&l_Std_Async_ContextAsync_instForInRioNat___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Async_ContextAsync_instForInRioNat = (const lean_object*)&l_Std_Async_ContextAsync_instForInRioNat___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__4(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Selector_cancelled(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Selector_cancelled___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_runIn___redArg(lean_object* v_ctx_1_, lean_object* v_x_2_){
_start:
{
lean_object* v___x_4_; 
v___x_4_ = lean_apply_2(v_x_2_, v_ctx_1_, lean_box(0));
return v___x_4_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_runIn___redArg___boxed(lean_object* v_ctx_5_, lean_object* v_x_6_, lean_object* v_a_7_){
_start:
{
lean_object* v_res_8_; 
v_res_8_ = l_Std_Async_ContextAsync_runIn___redArg(v_ctx_5_, v_x_6_);
return v_res_8_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_runIn(lean_object* v_00_u03b1_9_, lean_object* v_ctx_10_, lean_object* v_x_11_){
_start:
{
lean_object* v___x_13_; 
v___x_13_ = lean_apply_2(v_x_11_, v_ctx_10_, lean_box(0));
return v___x_13_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_runIn___boxed(lean_object* v_00_u03b1_14_, lean_object* v_ctx_15_, lean_object* v_x_16_, lean_object* v_a_17_){
_start:
{
lean_object* v_res_18_; 
v_res_18_ = l_Std_Async_ContextAsync_runIn(v_00_u03b1_14_, v_ctx_15_, v_x_16_);
return v_res_18_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_run___redArg___lam__0(lean_object* v_x_19_){
_start:
{
lean_object* v_fst_20_; 
v_fst_20_ = lean_ctor_get(v_x_19_, 0);
lean_inc(v_fst_20_);
return v_fst_20_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_run___redArg___lam__0___boxed(lean_object* v_x_21_){
_start:
{
lean_object* v_res_22_; 
v_res_22_ = l_Std_Async_ContextAsync_run___redArg___lam__0(v_x_21_);
lean_dec_ref(v_x_21_);
return v_res_22_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_run___redArg___lam__1(lean_object* v_a_23_, lean_object* v___x_24_, lean_object* v_x_25_){
_start:
{
lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; 
v___x_27_ = l_Std_CancellationContext_cancel(v_a_23_, v___x_24_);
v___x_28_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_28_, 0, v___x_27_);
v___x_29_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_29_, 0, v___x_28_);
return v___x_29_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_run___redArg___lam__1___boxed(lean_object* v_a_30_, lean_object* v___x_31_, lean_object* v_x_32_, lean_object* v___y_33_){
_start:
{
lean_object* v_res_34_; 
v_res_34_ = l_Std_Async_ContextAsync_run___redArg___lam__1(v_a_30_, v___x_31_, v_x_32_);
lean_dec(v_x_32_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_run___redArg___lam__2(lean_object* v_x_35_, lean_object* v___f_36_, lean_object* v_x_37_){
_start:
{
if (lean_ptr_tag(v_x_37_) == 0)
{
lean_object* v_a_39_; lean_object* v___x_41_; uint8_t v_isShared_42_; uint8_t v_isSharedCheck_47_; 
lean_dec(v___f_36_);
lean_dec_ref(v_x_35_);
v_a_39_ = lean_ctor_get(v_x_37_, 0);
v_isSharedCheck_47_ = !lean_is_exclusive(v_x_37_);
if (v_isSharedCheck_47_ == 0)
{
v___x_41_ = v_x_37_;
v_isShared_42_ = v_isSharedCheck_47_;
goto v_resetjp_40_;
}
else
{
lean_inc(v_a_39_);
lean_dec(v_x_37_);
v___x_41_ = lean_box(0);
v_isShared_42_ = v_isSharedCheck_47_;
goto v_resetjp_40_;
}
v_resetjp_40_:
{
lean_object* v___x_44_; 
if (v_isShared_42_ == 0)
{
v___x_44_ = v___x_41_;
goto v_reusejp_43_;
}
else
{
lean_object* v_reuseFailAlloc_46_; 
v_reuseFailAlloc_46_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_46_, 0, v_a_39_);
v___x_44_ = v_reuseFailAlloc_46_;
goto v_reusejp_43_;
}
v_reusejp_43_:
{
lean_object* v___x_45_; 
v___x_45_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_45_, 0, v___x_44_);
return v___x_45_;
}
}
}
else
{
lean_object* v_a_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___f_51_; lean_object* v___x_52_; lean_object* v___x_53_; uint8_t v___x_54_; lean_object* v___x_55_; lean_object* v___y_57_; 
v_a_48_ = lean_ctor_get(v_x_37_, 0);
lean_inc_n(v_a_48_, 2);
lean_dec_ref_known(v_x_37_, 1);
v___x_49_ = lean_apply_1(v_x_35_, v_a_48_);
v___x_50_ = lean_box(2);
v___f_51_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_run___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_51_, 0, v_a_48_);
lean_closure_set(v___f_51_, 1, v___x_50_);
v___x_52_ = lean_alloc_closure((void*)(l_Except_map), 5, 4);
lean_closure_set(v___x_52_, 0, lean_box(0));
lean_closure_set(v___x_52_, 1, lean_box(0));
lean_closure_set(v___x_52_, 2, lean_box(0));
lean_closure_set(v___x_52_, 3, v___f_36_);
v___x_53_ = lean_unsigned_to_nat(0u);
v___x_54_ = 0;
v___x_55_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___x_49_, v___f_51_, v___x_53_, v___x_54_);
if (lean_ptr_tag(v___x_55_) == 0)
{
lean_object* v_a_59_; 
lean_dec_ref(v___x_52_);
v_a_59_ = lean_ctor_get(v___x_55_, 0);
lean_inc(v_a_59_);
lean_dec_ref_known(v___x_55_, 1);
if (lean_obj_tag(v_a_59_) == 0)
{
lean_object* v_a_60_; lean_object* v___x_62_; uint8_t v_isShared_63_; uint8_t v_isSharedCheck_67_; 
v_a_60_ = lean_ctor_get(v_a_59_, 0);
v_isSharedCheck_67_ = !lean_is_exclusive(v_a_59_);
if (v_isSharedCheck_67_ == 0)
{
v___x_62_ = v_a_59_;
v_isShared_63_ = v_isSharedCheck_67_;
goto v_resetjp_61_;
}
else
{
lean_inc(v_a_60_);
lean_dec(v_a_59_);
v___x_62_ = lean_box(0);
v_isShared_63_ = v_isSharedCheck_67_;
goto v_resetjp_61_;
}
v_resetjp_61_:
{
lean_object* v___x_65_; 
if (v_isShared_63_ == 0)
{
v___x_65_ = v___x_62_;
goto v_reusejp_64_;
}
else
{
lean_object* v_reuseFailAlloc_66_; 
v_reuseFailAlloc_66_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_66_, 0, v_a_60_);
v___x_65_ = v_reuseFailAlloc_66_;
goto v_reusejp_64_;
}
v_reusejp_64_:
{
v___y_57_ = v___x_65_;
goto v___jp_56_;
}
}
}
else
{
lean_object* v_a_68_; lean_object* v___x_70_; uint8_t v_isShared_71_; uint8_t v_isSharedCheck_76_; 
v_a_68_ = lean_ctor_get(v_a_59_, 0);
v_isSharedCheck_76_ = !lean_is_exclusive(v_a_59_);
if (v_isSharedCheck_76_ == 0)
{
v___x_70_ = v_a_59_;
v_isShared_71_ = v_isSharedCheck_76_;
goto v_resetjp_69_;
}
else
{
lean_inc(v_a_68_);
lean_dec(v_a_59_);
v___x_70_ = lean_box(0);
v_isShared_71_ = v_isSharedCheck_76_;
goto v_resetjp_69_;
}
v_resetjp_69_:
{
lean_object* v_fst_72_; lean_object* v___x_74_; 
v_fst_72_ = lean_ctor_get(v_a_68_, 0);
lean_inc(v_fst_72_);
lean_dec(v_a_68_);
if (v_isShared_71_ == 0)
{
lean_ctor_set(v___x_70_, 0, v_fst_72_);
v___x_74_ = v___x_70_;
goto v_reusejp_73_;
}
else
{
lean_object* v_reuseFailAlloc_75_; 
v_reuseFailAlloc_75_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_75_, 0, v_fst_72_);
v___x_74_ = v_reuseFailAlloc_75_;
goto v_reusejp_73_;
}
v_reusejp_73_:
{
v___y_57_ = v___x_74_;
goto v___jp_56_;
}
}
}
}
else
{
lean_object* v_a_77_; lean_object* v___x_79_; uint8_t v_isShared_80_; uint8_t v_isSharedCheck_85_; 
v_a_77_ = lean_ctor_get(v___x_55_, 0);
v_isSharedCheck_85_ = !lean_is_exclusive(v___x_55_);
if (v_isSharedCheck_85_ == 0)
{
v___x_79_ = v___x_55_;
v_isShared_80_ = v_isSharedCheck_85_;
goto v_resetjp_78_;
}
else
{
lean_inc(v_a_77_);
lean_dec(v___x_55_);
v___x_79_ = lean_box(0);
v_isShared_80_ = v_isSharedCheck_85_;
goto v_resetjp_78_;
}
v_resetjp_78_:
{
lean_object* v___x_81_; lean_object* v___x_83_; 
v___x_81_ = lean_task_map(v___x_52_, v_a_77_, v___x_53_, v___x_54_);
if (v_isShared_80_ == 0)
{
lean_ctor_set(v___x_79_, 0, v___x_81_);
v___x_83_ = v___x_79_;
goto v_reusejp_82_;
}
else
{
lean_object* v_reuseFailAlloc_84_; 
v_reuseFailAlloc_84_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_84_, 0, v___x_81_);
v___x_83_ = v_reuseFailAlloc_84_;
goto v_reusejp_82_;
}
v_reusejp_82_:
{
return v___x_83_;
}
}
}
v___jp_56_:
{
lean_object* v___x_58_; 
v___x_58_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_58_, 0, v___y_57_);
return v___x_58_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_run___redArg___lam__2___boxed(lean_object* v_x_86_, lean_object* v___f_87_, lean_object* v_x_88_, lean_object* v___y_89_){
_start:
{
lean_object* v_res_90_; 
v_res_90_ = l_Std_Async_ContextAsync_run___redArg___lam__2(v_x_86_, v___f_87_, v_x_88_);
return v_res_90_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_run___redArg(lean_object* v_x_92_){
_start:
{
lean_object* v___f_94_; lean_object* v___f_95_; lean_object* v___x_96_; uint8_t v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; 
v___f_94_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___f_95_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_run___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_95_, 0, v_x_92_);
lean_closure_set(v___f_95_, 1, v___f_94_);
v___x_96_ = lean_unsigned_to_nat(0u);
v___x_97_ = 0;
v___x_98_ = l_Std_CancellationContext_new();
v___x_99_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_99_, 0, v___x_98_);
v___x_100_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_100_, 0, v___x_99_);
v___x_101_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_96_, v___x_97_, v___x_100_, v___f_95_);
return v___x_101_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_run___redArg___boxed(lean_object* v_x_102_, lean_object* v_a_103_){
_start:
{
lean_object* v_res_104_; 
v_res_104_ = l_Std_Async_ContextAsync_run___redArg(v_x_102_);
return v_res_104_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_run(lean_object* v_00_u03b1_105_, lean_object* v_x_106_){
_start:
{
lean_object* v___f_108_; lean_object* v___f_109_; lean_object* v___x_110_; uint8_t v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; 
v___f_108_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___f_109_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_run___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_109_, 0, v_x_106_);
lean_closure_set(v___f_109_, 1, v___f_108_);
v___x_110_ = lean_unsigned_to_nat(0u);
v___x_111_ = 0;
v___x_112_ = l_Std_CancellationContext_new();
v___x_113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_113_, 0, v___x_112_);
v___x_114_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_114_, 0, v___x_113_);
v___x_115_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_110_, v___x_111_, v___x_114_, v___f_109_);
return v___x_115_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_run___boxed(lean_object* v_00_u03b1_116_, lean_object* v_x_117_, lean_object* v_a_118_){
_start:
{
lean_object* v_res_119_; 
v_res_119_ = l_Std_Async_ContextAsync_run(v_00_u03b1_116_, v_x_117_);
return v_res_119_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_getContext(lean_object* v_ctx_120_){
_start:
{
lean_object* v___x_122_; lean_object* v___x_123_; 
lean_inc_ref(v_ctx_120_);
v___x_122_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_122_, 0, v_ctx_120_);
v___x_123_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_123_, 0, v___x_122_);
return v___x_123_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_getContext___boxed(lean_object* v_ctx_124_, lean_object* v_a_125_){
_start:
{
lean_object* v_res_126_; 
v_res_126_ = l_Std_Async_ContextAsync_getContext(v_ctx_124_);
lean_dec_ref(v_ctx_124_);
return v_res_126_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_isCancelled___lam__0(lean_object* v_x_127_){
_start:
{
if (lean_ptr_tag(v_x_127_) == 0)
{
lean_object* v_a_129_; lean_object* v___x_131_; uint8_t v_isShared_132_; uint8_t v_isSharedCheck_137_; 
v_a_129_ = lean_ctor_get(v_x_127_, 0);
v_isSharedCheck_137_ = !lean_is_exclusive(v_x_127_);
if (v_isSharedCheck_137_ == 0)
{
v___x_131_ = v_x_127_;
v_isShared_132_ = v_isSharedCheck_137_;
goto v_resetjp_130_;
}
else
{
lean_inc(v_a_129_);
lean_dec(v_x_127_);
v___x_131_ = lean_box(0);
v_isShared_132_ = v_isSharedCheck_137_;
goto v_resetjp_130_;
}
v_resetjp_130_:
{
lean_object* v___x_134_; 
if (v_isShared_132_ == 0)
{
v___x_134_ = v___x_131_;
goto v_reusejp_133_;
}
else
{
lean_object* v_reuseFailAlloc_136_; 
v_reuseFailAlloc_136_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_136_, 0, v_a_129_);
v___x_134_ = v_reuseFailAlloc_136_;
goto v_reusejp_133_;
}
v_reusejp_133_:
{
lean_object* v___x_135_; 
v___x_135_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_135_, 0, v___x_134_);
return v___x_135_;
}
}
}
else
{
lean_object* v_a_138_; lean_object* v___x_140_; uint8_t v_isShared_141_; uint8_t v_isSharedCheck_149_; 
v_a_138_ = lean_ctor_get(v_x_127_, 0);
v_isSharedCheck_149_ = !lean_is_exclusive(v_x_127_);
if (v_isSharedCheck_149_ == 0)
{
v___x_140_ = v_x_127_;
v_isShared_141_ = v_isSharedCheck_149_;
goto v_resetjp_139_;
}
else
{
lean_inc(v_a_138_);
lean_dec(v_x_127_);
v___x_140_ = lean_box(0);
v_isShared_141_ = v_isSharedCheck_149_;
goto v_resetjp_139_;
}
v_resetjp_139_:
{
lean_object* v_token_142_; uint8_t v___x_143_; lean_object* v___x_144_; lean_object* v___x_146_; 
v_token_142_ = lean_ctor_get(v_a_138_, 1);
lean_inc_ref(v_token_142_);
lean_dec(v_a_138_);
v___x_143_ = l_Std_CancellationToken_isCancelled(v_token_142_);
v___x_144_ = lean_box(v___x_143_);
if (v_isShared_141_ == 0)
{
lean_ctor_set(v___x_140_, 0, v___x_144_);
v___x_146_ = v___x_140_;
goto v_reusejp_145_;
}
else
{
lean_object* v_reuseFailAlloc_148_; 
v_reuseFailAlloc_148_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_148_, 0, v___x_144_);
v___x_146_ = v_reuseFailAlloc_148_;
goto v_reusejp_145_;
}
v_reusejp_145_:
{
lean_object* v___x_147_; 
v___x_147_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_147_, 0, v___x_146_);
return v___x_147_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_isCancelled___lam__0___boxed(lean_object* v_x_150_, lean_object* v___y_151_){
_start:
{
lean_object* v_res_152_; 
v_res_152_ = l_Std_Async_ContextAsync_isCancelled___lam__0(v_x_150_);
return v_res_152_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_isCancelled___lam__1(lean_object* v_a_153_, lean_object* v___f_154_, lean_object* v_x_155_){
_start:
{
if (lean_ptr_tag(v_x_155_) == 0)
{
lean_object* v___x_157_; 
lean_dec_ref(v___f_154_);
v___x_157_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_157_, 0, v_x_155_);
return v___x_157_;
}
else
{
lean_object* v_a_158_; uint8_t v___x_159_; 
v_a_158_ = lean_ctor_get(v_x_155_, 0);
v___x_159_ = lean_unbox(v_a_158_);
if (v___x_159_ == 0)
{
lean_object* v___x_161_; uint8_t v_isShared_162_; uint8_t v_isSharedCheck_170_; 
lean_inc(v_a_158_);
v_isSharedCheck_170_ = !lean_is_exclusive(v_x_155_);
if (v_isSharedCheck_170_ == 0)
{
lean_object* v_unused_171_; 
v_unused_171_ = lean_ctor_get(v_x_155_, 0);
lean_dec(v_unused_171_);
v___x_161_ = v_x_155_;
v_isShared_162_ = v_isSharedCheck_170_;
goto v_resetjp_160_;
}
else
{
lean_dec(v_x_155_);
v___x_161_ = lean_box(0);
v_isShared_162_ = v_isSharedCheck_170_;
goto v_resetjp_160_;
}
v_resetjp_160_:
{
lean_object* v___x_163_; lean_object* v___x_165_; 
v___x_163_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_a_153_);
if (v_isShared_162_ == 0)
{
lean_ctor_set(v___x_161_, 0, v_a_153_);
v___x_165_ = v___x_161_;
goto v_reusejp_164_;
}
else
{
lean_object* v_reuseFailAlloc_169_; 
v_reuseFailAlloc_169_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_169_, 0, v_a_153_);
v___x_165_ = v_reuseFailAlloc_169_;
goto v_reusejp_164_;
}
v_reusejp_164_:
{
lean_object* v___x_166_; uint8_t v___x_167_; lean_object* v___x_168_; 
v___x_166_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_166_, 0, v___x_165_);
v___x_167_ = lean_unbox(v_a_158_);
lean_dec(v_a_158_);
v___x_168_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_163_, v___x_167_, v___x_166_, v___f_154_);
return v___x_168_;
}
}
}
else
{
lean_object* v___x_172_; 
lean_dec_ref(v___f_154_);
v___x_172_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_172_, 0, v_x_155_);
return v___x_172_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_isCancelled___lam__1___boxed(lean_object* v_a_173_, lean_object* v___f_174_, lean_object* v_x_175_, lean_object* v___y_176_){
_start:
{
lean_object* v_res_177_; 
v_res_177_ = l_Std_Async_ContextAsync_isCancelled___lam__1(v_a_173_, v___f_174_, v_x_175_);
lean_dec_ref(v_a_173_);
return v_res_177_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_isCancelled(lean_object* v_a_179_){
_start:
{
lean_object* v___f_181_; lean_object* v___f_182_; lean_object* v___x_183_; uint8_t v___x_184_; uint8_t v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; 
v___f_181_ = ((lean_object*)(l_Std_Async_ContextAsync_isCancelled___closed__0));
lean_inc_ref(v_a_179_);
v___f_182_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_isCancelled___lam__1___boxed), 4, 2);
lean_closure_set(v___f_182_, 0, v_a_179_);
lean_closure_set(v___f_182_, 1, v___f_181_);
v___x_183_ = lean_unsigned_to_nat(0u);
v___x_184_ = 0;
v___x_185_ = lean_io_check_canceled();
v___x_186_ = lean_box(v___x_185_);
v___x_187_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_187_, 0, v___x_186_);
v___x_188_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_188_, 0, v___x_187_);
v___x_189_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_183_, v___x_184_, v___x_188_, v___f_182_);
return v___x_189_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_isCancelled___boxed(lean_object* v_a_190_, lean_object* v_a_191_){
_start:
{
lean_object* v_res_192_; 
v_res_192_ = l_Std_Async_ContextAsync_isCancelled(v_a_190_);
lean_dec_ref(v_a_190_);
return v_res_192_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_getCancellationReason___lam__0(lean_object* v_x_193_){
_start:
{
if (lean_ptr_tag(v_x_193_) == 0)
{
lean_object* v_a_195_; lean_object* v___x_197_; uint8_t v_isShared_198_; uint8_t v_isSharedCheck_203_; 
v_a_195_ = lean_ctor_get(v_x_193_, 0);
v_isSharedCheck_203_ = !lean_is_exclusive(v_x_193_);
if (v_isSharedCheck_203_ == 0)
{
v___x_197_ = v_x_193_;
v_isShared_198_ = v_isSharedCheck_203_;
goto v_resetjp_196_;
}
else
{
lean_inc(v_a_195_);
lean_dec(v_x_193_);
v___x_197_ = lean_box(0);
v_isShared_198_ = v_isSharedCheck_203_;
goto v_resetjp_196_;
}
v_resetjp_196_:
{
lean_object* v___x_200_; 
if (v_isShared_198_ == 0)
{
v___x_200_ = v___x_197_;
goto v_reusejp_199_;
}
else
{
lean_object* v_reuseFailAlloc_202_; 
v_reuseFailAlloc_202_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_202_, 0, v_a_195_);
v___x_200_ = v_reuseFailAlloc_202_;
goto v_reusejp_199_;
}
v_reusejp_199_:
{
lean_object* v___x_201_; 
v___x_201_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_201_, 0, v___x_200_);
return v___x_201_;
}
}
}
else
{
lean_object* v_a_204_; lean_object* v___x_206_; uint8_t v_isShared_207_; uint8_t v_isSharedCheck_214_; 
v_a_204_ = lean_ctor_get(v_x_193_, 0);
v_isSharedCheck_214_ = !lean_is_exclusive(v_x_193_);
if (v_isSharedCheck_214_ == 0)
{
v___x_206_ = v_x_193_;
v_isShared_207_ = v_isSharedCheck_214_;
goto v_resetjp_205_;
}
else
{
lean_inc(v_a_204_);
lean_dec(v_x_193_);
v___x_206_ = lean_box(0);
v_isShared_207_ = v_isSharedCheck_214_;
goto v_resetjp_205_;
}
v_resetjp_205_:
{
lean_object* v_token_208_; lean_object* v___x_209_; lean_object* v___x_211_; 
v_token_208_ = lean_ctor_get(v_a_204_, 1);
lean_inc_ref(v_token_208_);
lean_dec(v_a_204_);
v___x_209_ = l_Std_CancellationToken_getCancellationReason(v_token_208_);
if (v_isShared_207_ == 0)
{
lean_ctor_set(v___x_206_, 0, v___x_209_);
v___x_211_ = v___x_206_;
goto v_reusejp_210_;
}
else
{
lean_object* v_reuseFailAlloc_213_; 
v_reuseFailAlloc_213_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_213_, 0, v___x_209_);
v___x_211_ = v_reuseFailAlloc_213_;
goto v_reusejp_210_;
}
v_reusejp_210_:
{
lean_object* v___x_212_; 
v___x_212_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_212_, 0, v___x_211_);
return v___x_212_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_getCancellationReason___lam__0___boxed(lean_object* v_x_215_, lean_object* v___y_216_){
_start:
{
lean_object* v_res_217_; 
v_res_217_ = l_Std_Async_ContextAsync_getCancellationReason___lam__0(v_x_215_);
return v_res_217_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_getCancellationReason(lean_object* v_a_219_){
_start:
{
lean_object* v___f_221_; lean_object* v___x_222_; uint8_t v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; 
v___f_221_ = ((lean_object*)(l_Std_Async_ContextAsync_getCancellationReason___closed__0));
v___x_222_ = lean_unsigned_to_nat(0u);
v___x_223_ = 0;
lean_inc_ref(v_a_219_);
v___x_224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_224_, 0, v_a_219_);
v___x_225_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_225_, 0, v___x_224_);
v___x_226_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_222_, v___x_223_, v___x_225_, v___f_221_);
return v___x_226_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_getCancellationReason___boxed(lean_object* v_a_227_, lean_object* v_a_228_){
_start:
{
lean_object* v_res_229_; 
v_res_229_ = l_Std_Async_ContextAsync_getCancellationReason(v_a_227_);
lean_dec_ref(v_a_227_);
return v_res_229_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_cancel___lam__0(lean_object* v_reason_230_, lean_object* v_x_231_){
_start:
{
if (lean_ptr_tag(v_x_231_) == 0)
{
lean_object* v_a_233_; lean_object* v___x_235_; uint8_t v_isShared_236_; uint8_t v_isSharedCheck_241_; 
lean_dec(v_reason_230_);
v_a_233_ = lean_ctor_get(v_x_231_, 0);
v_isSharedCheck_241_ = !lean_is_exclusive(v_x_231_);
if (v_isSharedCheck_241_ == 0)
{
v___x_235_ = v_x_231_;
v_isShared_236_ = v_isSharedCheck_241_;
goto v_resetjp_234_;
}
else
{
lean_inc(v_a_233_);
lean_dec(v_x_231_);
v___x_235_ = lean_box(0);
v_isShared_236_ = v_isSharedCheck_241_;
goto v_resetjp_234_;
}
v_resetjp_234_:
{
lean_object* v___x_238_; 
if (v_isShared_236_ == 0)
{
v___x_238_ = v___x_235_;
goto v_reusejp_237_;
}
else
{
lean_object* v_reuseFailAlloc_240_; 
v_reuseFailAlloc_240_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_240_, 0, v_a_233_);
v___x_238_ = v_reuseFailAlloc_240_;
goto v_reusejp_237_;
}
v_reusejp_237_:
{
lean_object* v___x_239_; 
v___x_239_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_239_, 0, v___x_238_);
return v___x_239_;
}
}
}
else
{
lean_object* v_a_242_; lean_object* v___x_244_; uint8_t v_isShared_245_; uint8_t v_isSharedCheck_251_; 
v_a_242_ = lean_ctor_get(v_x_231_, 0);
v_isSharedCheck_251_ = !lean_is_exclusive(v_x_231_);
if (v_isSharedCheck_251_ == 0)
{
v___x_244_ = v_x_231_;
v_isShared_245_ = v_isSharedCheck_251_;
goto v_resetjp_243_;
}
else
{
lean_inc(v_a_242_);
lean_dec(v_x_231_);
v___x_244_ = lean_box(0);
v_isShared_245_ = v_isSharedCheck_251_;
goto v_resetjp_243_;
}
v_resetjp_243_:
{
lean_object* v___x_246_; lean_object* v___x_248_; 
v___x_246_ = l_Std_CancellationContext_cancel(v_a_242_, v_reason_230_);
if (v_isShared_245_ == 0)
{
lean_ctor_set(v___x_244_, 0, v___x_246_);
v___x_248_ = v___x_244_;
goto v_reusejp_247_;
}
else
{
lean_object* v_reuseFailAlloc_250_; 
v_reuseFailAlloc_250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_250_, 0, v___x_246_);
v___x_248_ = v_reuseFailAlloc_250_;
goto v_reusejp_247_;
}
v_reusejp_247_:
{
lean_object* v___x_249_; 
v___x_249_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_249_, 0, v___x_248_);
return v___x_249_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_cancel___lam__0___boxed(lean_object* v_reason_252_, lean_object* v_x_253_, lean_object* v___y_254_){
_start:
{
lean_object* v_res_255_; 
v_res_255_ = l_Std_Async_ContextAsync_cancel___lam__0(v_reason_252_, v_x_253_);
return v_res_255_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_cancel(lean_object* v_reason_256_, lean_object* v_a_257_){
_start:
{
lean_object* v___f_259_; lean_object* v___x_260_; uint8_t v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; 
v___f_259_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_cancel___lam__0___boxed), 3, 1);
lean_closure_set(v___f_259_, 0, v_reason_256_);
v___x_260_ = lean_unsigned_to_nat(0u);
v___x_261_ = 0;
lean_inc_ref(v_a_257_);
v___x_262_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_262_, 0, v_a_257_);
v___x_263_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_263_, 0, v___x_262_);
v___x_264_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_260_, v___x_261_, v___x_263_, v___f_259_);
return v___x_264_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_cancel___boxed(lean_object* v_reason_265_, lean_object* v_a_266_, lean_object* v_a_267_){
_start:
{
lean_object* v_res_268_; 
v_res_268_ = l_Std_Async_ContextAsync_cancel(v_reason_265_, v_a_266_);
lean_dec_ref(v_a_266_);
return v_res_268_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_doneSelector___lam__0(lean_object* v_x_269_){
_start:
{
if (lean_ptr_tag(v_x_269_) == 0)
{
lean_object* v_a_271_; lean_object* v___x_273_; uint8_t v_isShared_274_; uint8_t v_isSharedCheck_279_; 
v_a_271_ = lean_ctor_get(v_x_269_, 0);
v_isSharedCheck_279_ = !lean_is_exclusive(v_x_269_);
if (v_isSharedCheck_279_ == 0)
{
v___x_273_ = v_x_269_;
v_isShared_274_ = v_isSharedCheck_279_;
goto v_resetjp_272_;
}
else
{
lean_inc(v_a_271_);
lean_dec(v_x_269_);
v___x_273_ = lean_box(0);
v_isShared_274_ = v_isSharedCheck_279_;
goto v_resetjp_272_;
}
v_resetjp_272_:
{
lean_object* v___x_276_; 
if (v_isShared_274_ == 0)
{
v___x_276_ = v___x_273_;
goto v_reusejp_275_;
}
else
{
lean_object* v_reuseFailAlloc_278_; 
v_reuseFailAlloc_278_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_278_, 0, v_a_271_);
v___x_276_ = v_reuseFailAlloc_278_;
goto v_reusejp_275_;
}
v_reusejp_275_:
{
lean_object* v___x_277_; 
v___x_277_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_277_, 0, v___x_276_);
return v___x_277_;
}
}
}
else
{
lean_object* v_a_280_; lean_object* v___x_282_; uint8_t v_isShared_283_; uint8_t v_isSharedCheck_290_; 
v_a_280_ = lean_ctor_get(v_x_269_, 0);
v_isSharedCheck_290_ = !lean_is_exclusive(v_x_269_);
if (v_isSharedCheck_290_ == 0)
{
v___x_282_ = v_x_269_;
v_isShared_283_ = v_isSharedCheck_290_;
goto v_resetjp_281_;
}
else
{
lean_inc(v_a_280_);
lean_dec(v_x_269_);
v___x_282_ = lean_box(0);
v_isShared_283_ = v_isSharedCheck_290_;
goto v_resetjp_281_;
}
v_resetjp_281_:
{
lean_object* v_token_284_; lean_object* v___x_285_; lean_object* v___x_287_; 
v_token_284_ = lean_ctor_get(v_a_280_, 1);
lean_inc_ref(v_token_284_);
lean_dec(v_a_280_);
v___x_285_ = l_Std_CancellationToken_selector(v_token_284_);
if (v_isShared_283_ == 0)
{
lean_ctor_set(v___x_282_, 0, v___x_285_);
v___x_287_ = v___x_282_;
goto v_reusejp_286_;
}
else
{
lean_object* v_reuseFailAlloc_289_; 
v_reuseFailAlloc_289_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_289_, 0, v___x_285_);
v___x_287_ = v_reuseFailAlloc_289_;
goto v_reusejp_286_;
}
v_reusejp_286_:
{
lean_object* v___x_288_; 
v___x_288_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_288_, 0, v___x_287_);
return v___x_288_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_doneSelector___lam__0___boxed(lean_object* v_x_291_, lean_object* v___y_292_){
_start:
{
lean_object* v_res_293_; 
v_res_293_ = l_Std_Async_ContextAsync_doneSelector___lam__0(v_x_291_);
return v_res_293_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_doneSelector(lean_object* v_a_295_){
_start:
{
lean_object* v___f_297_; lean_object* v___x_298_; uint8_t v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; 
v___f_297_ = ((lean_object*)(l_Std_Async_ContextAsync_doneSelector___closed__0));
v___x_298_ = lean_unsigned_to_nat(0u);
v___x_299_ = 0;
lean_inc_ref(v_a_295_);
v___x_300_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_300_, 0, v_a_295_);
v___x_301_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_301_, 0, v___x_300_);
v___x_302_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_298_, v___x_299_, v___x_301_, v___f_297_);
return v___x_302_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_doneSelector___boxed(lean_object* v_a_303_, lean_object* v_a_304_){
_start:
{
lean_object* v_res_305_; 
v_res_305_ = l_Std_Async_ContextAsync_doneSelector(v_a_303_);
lean_dec_ref(v_a_303_);
return v_res_305_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_awaitCancellation___lam__0(lean_object* v_x_306_){
_start:
{
if (lean_ptr_tag(v_x_306_) == 0)
{
lean_object* v_a_308_; lean_object* v___x_310_; uint8_t v_isShared_311_; uint8_t v_isSharedCheck_316_; 
v_a_308_ = lean_ctor_get(v_x_306_, 0);
v_isSharedCheck_316_ = !lean_is_exclusive(v_x_306_);
if (v_isSharedCheck_316_ == 0)
{
v___x_310_ = v_x_306_;
v_isShared_311_ = v_isSharedCheck_316_;
goto v_resetjp_309_;
}
else
{
lean_inc(v_a_308_);
lean_dec(v_x_306_);
v___x_310_ = lean_box(0);
v_isShared_311_ = v_isSharedCheck_316_;
goto v_resetjp_309_;
}
v_resetjp_309_:
{
lean_object* v___x_313_; 
if (v_isShared_311_ == 0)
{
v___x_313_ = v___x_310_;
goto v_reusejp_312_;
}
else
{
lean_object* v_reuseFailAlloc_315_; 
v_reuseFailAlloc_315_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_315_, 0, v_a_308_);
v___x_313_ = v_reuseFailAlloc_315_;
goto v_reusejp_312_;
}
v_reusejp_312_:
{
lean_object* v___x_314_; 
v___x_314_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_314_, 0, v___x_313_);
return v___x_314_;
}
}
}
else
{
lean_object* v_a_317_; lean_object* v___x_318_; 
v_a_317_ = lean_ctor_get(v_x_306_, 0);
lean_inc(v_a_317_);
lean_dec_ref_known(v_x_306_, 1);
v___x_318_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_318_, 0, v_a_317_);
return v___x_318_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_awaitCancellation___lam__0___boxed(lean_object* v_x_319_, lean_object* v___y_320_){
_start:
{
lean_object* v_res_321_; 
v_res_321_ = l_Std_Async_ContextAsync_awaitCancellation___lam__0(v_x_319_);
return v_res_321_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_awaitCancellation___lam__1(lean_object* v___f_322_, lean_object* v_x_323_){
_start:
{
if (lean_ptr_tag(v_x_323_) == 0)
{
lean_object* v_a_325_; lean_object* v___x_327_; uint8_t v_isShared_328_; uint8_t v_isSharedCheck_333_; 
lean_dec_ref(v___f_322_);
v_a_325_ = lean_ctor_get(v_x_323_, 0);
v_isSharedCheck_333_ = !lean_is_exclusive(v_x_323_);
if (v_isSharedCheck_333_ == 0)
{
v___x_327_ = v_x_323_;
v_isShared_328_ = v_isSharedCheck_333_;
goto v_resetjp_326_;
}
else
{
lean_inc(v_a_325_);
lean_dec(v_x_323_);
v___x_327_ = lean_box(0);
v_isShared_328_ = v_isSharedCheck_333_;
goto v_resetjp_326_;
}
v_resetjp_326_:
{
lean_object* v___x_330_; 
if (v_isShared_328_ == 0)
{
v___x_330_ = v___x_327_;
goto v_reusejp_329_;
}
else
{
lean_object* v_reuseFailAlloc_332_; 
v_reuseFailAlloc_332_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_332_, 0, v_a_325_);
v___x_330_ = v_reuseFailAlloc_332_;
goto v_reusejp_329_;
}
v_reusejp_329_:
{
lean_object* v___x_331_; 
v___x_331_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_331_, 0, v___x_330_);
return v___x_331_;
}
}
}
else
{
lean_object* v_a_334_; lean_object* v___x_336_; uint8_t v_isShared_337_; uint8_t v_isSharedCheck_354_; 
v_a_334_ = lean_ctor_get(v_x_323_, 0);
v_isSharedCheck_354_ = !lean_is_exclusive(v_x_323_);
if (v_isSharedCheck_354_ == 0)
{
v___x_336_ = v_x_323_;
v_isShared_337_ = v_isSharedCheck_354_;
goto v_resetjp_335_;
}
else
{
lean_inc(v_a_334_);
lean_dec(v_x_323_);
v___x_336_ = lean_box(0);
v_isShared_337_ = v_isSharedCheck_354_;
goto v_resetjp_335_;
}
v_resetjp_335_:
{
lean_object* v_token_338_; lean_object* v___x_339_; uint8_t v___x_340_; lean_object* v_val_342_; lean_object* v___x_345_; 
v_token_338_ = lean_ctor_get(v_a_334_, 1);
lean_inc_ref(v_token_338_);
lean_dec(v_a_334_);
v___x_339_ = lean_unsigned_to_nat(0u);
v___x_340_ = 0;
v___x_345_ = l_Std_CancellationToken_wait(v_token_338_);
if (lean_ptr_tag(v___x_345_) == 0)
{
lean_object* v_a_346_; lean_object* v___x_348_; 
v_a_346_ = lean_ctor_get(v___x_345_, 0);
lean_inc(v_a_346_);
lean_dec_ref_known(v___x_345_, 1);
if (v_isShared_337_ == 0)
{
lean_ctor_set(v___x_336_, 0, v_a_346_);
v___x_348_ = v___x_336_;
goto v_reusejp_347_;
}
else
{
lean_object* v_reuseFailAlloc_349_; 
v_reuseFailAlloc_349_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_349_, 0, v_a_346_);
v___x_348_ = v_reuseFailAlloc_349_;
goto v_reusejp_347_;
}
v_reusejp_347_:
{
v_val_342_ = v___x_348_;
goto v___jp_341_;
}
}
else
{
lean_object* v_a_350_; lean_object* v___x_352_; 
v_a_350_ = lean_ctor_get(v___x_345_, 0);
lean_inc(v_a_350_);
lean_dec_ref_known(v___x_345_, 1);
if (v_isShared_337_ == 0)
{
lean_ctor_set_tag(v___x_336_, 0);
lean_ctor_set(v___x_336_, 0, v_a_350_);
v___x_352_ = v___x_336_;
goto v_reusejp_351_;
}
else
{
lean_object* v_reuseFailAlloc_353_; 
v_reuseFailAlloc_353_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_353_, 0, v_a_350_);
v___x_352_ = v_reuseFailAlloc_353_;
goto v_reusejp_351_;
}
v_reusejp_351_:
{
v_val_342_ = v___x_352_;
goto v___jp_341_;
}
}
v___jp_341_:
{
lean_object* v___x_343_; lean_object* v___x_344_; 
v___x_343_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_343_, 0, v_val_342_);
v___x_344_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_339_, v___x_340_, v___x_343_, v___f_322_);
return v___x_344_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_awaitCancellation___lam__1___boxed(lean_object* v___f_355_, lean_object* v_x_356_, lean_object* v___y_357_){
_start:
{
lean_object* v_res_358_; 
v_res_358_ = l_Std_Async_ContextAsync_awaitCancellation___lam__1(v___f_355_, v_x_356_);
return v_res_358_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_awaitCancellation(lean_object* v_a_362_){
_start:
{
lean_object* v___f_364_; lean_object* v___x_365_; uint8_t v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; 
v___f_364_ = ((lean_object*)(l_Std_Async_ContextAsync_awaitCancellation___closed__1));
v___x_365_ = lean_unsigned_to_nat(0u);
v___x_366_ = 0;
lean_inc_ref(v_a_362_);
v___x_367_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_367_, 0, v_a_362_);
v___x_368_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_368_, 0, v___x_367_);
v___x_369_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_365_, v___x_366_, v___x_368_, v___f_364_);
return v___x_369_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_awaitCancellation___boxed(lean_object* v_a_370_, lean_object* v_a_371_){
_start:
{
lean_object* v_res_372_; 
v_res_372_ = l_Std_Async_ContextAsync_awaitCancellation(v_a_370_);
lean_dec_ref(v_a_370_);
return v_res_372_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__0(lean_object* v_x_373_){
_start:
{
if (lean_ptr_tag(v_x_373_) == 0)
{
lean_object* v_a_374_; lean_object* v___x_375_; 
v_a_374_ = lean_ctor_get(v_x_373_, 0);
lean_inc(v_a_374_);
lean_dec_ref_known(v_x_373_, 1);
v___x_375_ = lean_task_pure(v_a_374_);
return v___x_375_;
}
else
{
lean_object* v_a_376_; 
v_a_376_ = lean_ctor_get(v_x_373_, 0);
lean_inc_ref(v_a_376_);
lean_dec_ref_known(v_x_373_, 1);
return v_a_376_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__4(lean_object* v_x_377_, lean_object* v_x_378_){
_start:
{
if (lean_ptr_tag(v_x_378_) == 0)
{
lean_object* v_a_380_; lean_object* v___x_382_; uint8_t v_isShared_383_; uint8_t v_isSharedCheck_388_; 
lean_dec_ref(v_x_377_);
v_a_380_ = lean_ctor_get(v_x_378_, 0);
v_isSharedCheck_388_ = !lean_is_exclusive(v_x_378_);
if (v_isSharedCheck_388_ == 0)
{
v___x_382_ = v_x_378_;
v_isShared_383_ = v_isSharedCheck_388_;
goto v_resetjp_381_;
}
else
{
lean_inc(v_a_380_);
lean_dec(v_x_378_);
v___x_382_ = lean_box(0);
v_isShared_383_ = v_isSharedCheck_388_;
goto v_resetjp_381_;
}
v_resetjp_381_:
{
lean_object* v___x_385_; 
if (v_isShared_383_ == 0)
{
v___x_385_ = v___x_382_;
goto v_reusejp_384_;
}
else
{
lean_object* v_reuseFailAlloc_387_; 
v_reuseFailAlloc_387_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_387_, 0, v_a_380_);
v___x_385_ = v_reuseFailAlloc_387_;
goto v_reusejp_384_;
}
v_reusejp_384_:
{
lean_object* v___x_386_; 
v___x_386_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_386_, 0, v___x_385_);
return v___x_386_;
}
}
}
else
{
lean_object* v___x_389_; 
lean_dec_ref_known(v_x_378_, 1);
v___x_389_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_389_, 0, v_x_377_);
return v___x_389_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__4___boxed(lean_object* v_x_390_, lean_object* v_x_391_, lean_object* v___y_392_){
_start:
{
lean_object* v_res_393_; 
v_res_393_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__4(v_x_390_, v_x_391_);
return v_res_393_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__1(lean_object* v_a_394_, lean_object* v_x_395_){
_start:
{
if (lean_ptr_tag(v_x_395_) == 0)
{
lean_object* v___f_397_; lean_object* v___x_398_; lean_object* v___x_399_; uint8_t v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; 
v___f_397_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__4___boxed), 3, 1);
lean_closure_set(v___f_397_, 0, v_x_395_);
v___x_398_ = lean_box(2);
v___x_399_ = lean_unsigned_to_nat(0u);
v___x_400_ = 0;
v___x_401_ = l_Std_CancellationContext_cancel(v_a_394_, v___x_398_);
v___x_402_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_402_, 0, v___x_401_);
v___x_403_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_403_, 0, v___x_402_);
v___x_404_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_399_, v___x_400_, v___x_403_, v___f_397_);
return v___x_404_;
}
else
{
lean_object* v___x_405_; 
lean_dec_ref(v_a_394_);
v___x_405_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_405_, 0, v_x_395_);
return v___x_405_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__1___boxed(lean_object* v_a_406_, lean_object* v_x_407_, lean_object* v___y_408_){
_start:
{
lean_object* v_res_409_; 
v_res_409_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__1(v_a_406_, v_x_407_);
return v_res_409_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__2(lean_object* v_x_410_, lean_object* v_a_411_, lean_object* v___f_412_){
_start:
{
lean_object* v___x_414_; uint8_t v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; 
v___x_414_ = lean_unsigned_to_nat(0u);
v___x_415_ = 0;
v___x_416_ = lean_apply_2(v_x_410_, v_a_411_, lean_box(0));
v___x_417_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_414_, v___x_415_, v___x_416_, v___f_412_);
return v___x_417_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__2___boxed(lean_object* v_x_418_, lean_object* v_a_419_, lean_object* v___f_420_, lean_object* v___y_421_){
_start:
{
lean_object* v_res_422_; 
v_res_422_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__2(v_x_418_, v_a_419_, v___f_420_);
return v_res_422_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__5(lean_object* v___f_423_, lean_object* v___f_424_, lean_object* v___f_425_){
_start:
{
lean_object* v___x_427_; lean_object* v___x_428_; uint8_t v___x_429_; lean_object* v___x_430_; lean_object* v___y_432_; 
v___x_427_ = lean_alloc_closure((void*)(l_Except_map), 5, 4);
lean_closure_set(v___x_427_, 0, lean_box(0));
lean_closure_set(v___x_427_, 1, lean_box(0));
lean_closure_set(v___x_427_, 2, lean_box(0));
lean_closure_set(v___x_427_, 3, v___f_423_);
v___x_428_ = lean_unsigned_to_nat(0u);
v___x_429_ = 0;
v___x_430_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___f_424_, v___f_425_, v___x_428_, v___x_429_);
if (lean_ptr_tag(v___x_430_) == 0)
{
lean_object* v_a_434_; 
lean_dec_ref(v___x_427_);
v_a_434_ = lean_ctor_get(v___x_430_, 0);
lean_inc(v_a_434_);
lean_dec_ref_known(v___x_430_, 1);
if (lean_obj_tag(v_a_434_) == 0)
{
lean_object* v_a_435_; lean_object* v___x_437_; uint8_t v_isShared_438_; uint8_t v_isSharedCheck_442_; 
v_a_435_ = lean_ctor_get(v_a_434_, 0);
v_isSharedCheck_442_ = !lean_is_exclusive(v_a_434_);
if (v_isSharedCheck_442_ == 0)
{
v___x_437_ = v_a_434_;
v_isShared_438_ = v_isSharedCheck_442_;
goto v_resetjp_436_;
}
else
{
lean_inc(v_a_435_);
lean_dec(v_a_434_);
v___x_437_ = lean_box(0);
v_isShared_438_ = v_isSharedCheck_442_;
goto v_resetjp_436_;
}
v_resetjp_436_:
{
lean_object* v___x_440_; 
if (v_isShared_438_ == 0)
{
v___x_440_ = v___x_437_;
goto v_reusejp_439_;
}
else
{
lean_object* v_reuseFailAlloc_441_; 
v_reuseFailAlloc_441_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_441_, 0, v_a_435_);
v___x_440_ = v_reuseFailAlloc_441_;
goto v_reusejp_439_;
}
v_reusejp_439_:
{
v___y_432_ = v___x_440_;
goto v___jp_431_;
}
}
}
else
{
lean_object* v_a_443_; lean_object* v___x_445_; uint8_t v_isShared_446_; uint8_t v_isSharedCheck_451_; 
v_a_443_ = lean_ctor_get(v_a_434_, 0);
v_isSharedCheck_451_ = !lean_is_exclusive(v_a_434_);
if (v_isSharedCheck_451_ == 0)
{
v___x_445_ = v_a_434_;
v_isShared_446_ = v_isSharedCheck_451_;
goto v_resetjp_444_;
}
else
{
lean_inc(v_a_443_);
lean_dec(v_a_434_);
v___x_445_ = lean_box(0);
v_isShared_446_ = v_isSharedCheck_451_;
goto v_resetjp_444_;
}
v_resetjp_444_:
{
lean_object* v_fst_447_; lean_object* v___x_449_; 
v_fst_447_ = lean_ctor_get(v_a_443_, 0);
lean_inc(v_fst_447_);
lean_dec(v_a_443_);
if (v_isShared_446_ == 0)
{
lean_ctor_set(v___x_445_, 0, v_fst_447_);
v___x_449_ = v___x_445_;
goto v_reusejp_448_;
}
else
{
lean_object* v_reuseFailAlloc_450_; 
v_reuseFailAlloc_450_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_450_, 0, v_fst_447_);
v___x_449_ = v_reuseFailAlloc_450_;
goto v_reusejp_448_;
}
v_reusejp_448_:
{
v___y_432_ = v___x_449_;
goto v___jp_431_;
}
}
}
}
else
{
lean_object* v_a_452_; lean_object* v___x_454_; uint8_t v_isShared_455_; uint8_t v_isSharedCheck_460_; 
v_a_452_ = lean_ctor_get(v___x_430_, 0);
v_isSharedCheck_460_ = !lean_is_exclusive(v___x_430_);
if (v_isSharedCheck_460_ == 0)
{
v___x_454_ = v___x_430_;
v_isShared_455_ = v_isSharedCheck_460_;
goto v_resetjp_453_;
}
else
{
lean_inc(v_a_452_);
lean_dec(v___x_430_);
v___x_454_ = lean_box(0);
v_isShared_455_ = v_isSharedCheck_460_;
goto v_resetjp_453_;
}
v_resetjp_453_:
{
lean_object* v___x_456_; lean_object* v___x_458_; 
v___x_456_ = lean_task_map(v___x_427_, v_a_452_, v___x_428_, v___x_429_);
if (v_isShared_455_ == 0)
{
lean_ctor_set(v___x_454_, 0, v___x_456_);
v___x_458_ = v___x_454_;
goto v_reusejp_457_;
}
else
{
lean_object* v_reuseFailAlloc_459_; 
v_reuseFailAlloc_459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_459_, 0, v___x_456_);
v___x_458_ = v_reuseFailAlloc_459_;
goto v_reusejp_457_;
}
v_reusejp_457_:
{
return v___x_458_;
}
}
}
v___jp_431_:
{
lean_object* v___x_433_; 
v___x_433_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_433_, 0, v___y_432_);
return v___x_433_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__5___boxed(lean_object* v___f_461_, lean_object* v___f_462_, lean_object* v___f_463_, lean_object* v___y_464_){
_start:
{
lean_object* v_res_465_; 
v_res_465_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__5(v___f_461_, v___f_462_, v___f_463_);
return v_res_465_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__6(lean_object* v_a_466_, lean_object* v___x_467_, lean_object* v_x_468_){
_start:
{
if (lean_ptr_tag(v_x_468_) == 0)
{
lean_object* v___f_470_; lean_object* v___x_471_; uint8_t v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; 
v___f_470_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__4___boxed), 3, 1);
lean_closure_set(v___f_470_, 0, v_x_468_);
v___x_471_ = lean_unsigned_to_nat(0u);
v___x_472_ = 0;
v___x_473_ = l_Std_CancellationContext_cancel(v_a_466_, v___x_467_);
v___x_474_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_474_, 0, v___x_473_);
v___x_475_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_475_, 0, v___x_474_);
v___x_476_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_471_, v___x_472_, v___x_475_, v___f_470_);
return v___x_476_;
}
else
{
lean_object* v___x_477_; 
lean_dec(v___x_467_);
lean_dec_ref(v_a_466_);
v___x_477_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_477_, 0, v_x_468_);
return v___x_477_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__6___boxed(lean_object* v_a_478_, lean_object* v___x_479_, lean_object* v_x_480_, lean_object* v___y_481_){
_start:
{
lean_object* v_res_482_; 
v_res_482_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__6(v_a_478_, v___x_479_, v_x_480_);
return v_res_482_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__3(lean_object* v_y_483_, lean_object* v_a_484_, lean_object* v___f_485_){
_start:
{
lean_object* v___x_487_; uint8_t v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; 
v___x_487_ = lean_unsigned_to_nat(0u);
v___x_488_ = 0;
v___x_489_ = lean_apply_2(v_y_483_, v_a_484_, lean_box(0));
v___x_490_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_487_, v___x_488_, v___x_489_, v___f_485_);
return v___x_490_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__3___boxed(lean_object* v_y_491_, lean_object* v_a_492_, lean_object* v___f_493_, lean_object* v___y_494_){
_start:
{
lean_object* v_res_495_; 
v_res_495_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__3(v_y_491_, v_a_492_, v___f_493_);
return v_res_495_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__9(lean_object* v_a_496_, lean_object* v_x_497_){
_start:
{
if (lean_ptr_tag(v_x_497_) == 0)
{
lean_object* v_a_499_; lean_object* v___x_501_; uint8_t v_isShared_502_; uint8_t v_isSharedCheck_507_; 
lean_dec(v_a_496_);
v_a_499_ = lean_ctor_get(v_x_497_, 0);
v_isSharedCheck_507_ = !lean_is_exclusive(v_x_497_);
if (v_isSharedCheck_507_ == 0)
{
v___x_501_ = v_x_497_;
v_isShared_502_ = v_isSharedCheck_507_;
goto v_resetjp_500_;
}
else
{
lean_inc(v_a_499_);
lean_dec(v_x_497_);
v___x_501_ = lean_box(0);
v_isShared_502_ = v_isSharedCheck_507_;
goto v_resetjp_500_;
}
v_resetjp_500_:
{
lean_object* v___x_504_; 
if (v_isShared_502_ == 0)
{
v___x_504_ = v___x_501_;
goto v_reusejp_503_;
}
else
{
lean_object* v_reuseFailAlloc_506_; 
v_reuseFailAlloc_506_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_506_, 0, v_a_499_);
v___x_504_ = v_reuseFailAlloc_506_;
goto v_reusejp_503_;
}
v_reusejp_503_:
{
lean_object* v___x_505_; 
v___x_505_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_505_, 0, v___x_504_);
return v___x_505_;
}
}
}
else
{
lean_object* v_a_508_; lean_object* v___x_510_; uint8_t v_isShared_511_; uint8_t v_isSharedCheck_517_; 
v_a_508_ = lean_ctor_get(v_x_497_, 0);
v_isSharedCheck_517_ = !lean_is_exclusive(v_x_497_);
if (v_isSharedCheck_517_ == 0)
{
v___x_510_ = v_x_497_;
v_isShared_511_ = v_isSharedCheck_517_;
goto v_resetjp_509_;
}
else
{
lean_inc(v_a_508_);
lean_dec(v_x_497_);
v___x_510_ = lean_box(0);
v_isShared_511_ = v_isSharedCheck_517_;
goto v_resetjp_509_;
}
v_resetjp_509_:
{
lean_object* v___x_512_; lean_object* v___x_514_; 
v___x_512_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_512_, 0, v_a_496_);
lean_ctor_set(v___x_512_, 1, v_a_508_);
if (v_isShared_511_ == 0)
{
lean_ctor_set(v___x_510_, 0, v___x_512_);
v___x_514_ = v___x_510_;
goto v_reusejp_513_;
}
else
{
lean_object* v_reuseFailAlloc_516_; 
v_reuseFailAlloc_516_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_516_, 0, v___x_512_);
v___x_514_ = v_reuseFailAlloc_516_;
goto v_reusejp_513_;
}
v_reusejp_513_:
{
lean_object* v___x_515_; 
v___x_515_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_515_, 0, v___x_514_);
return v___x_515_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__9___boxed(lean_object* v_a_518_, lean_object* v_x_519_, lean_object* v___y_520_){
_start:
{
lean_object* v_res_521_; 
v_res_521_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__9(v_a_518_, v_x_519_);
return v_res_521_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__7(lean_object* v_a_522_, lean_object* v_x_523_){
_start:
{
if (lean_ptr_tag(v_x_523_) == 0)
{
lean_object* v_a_525_; lean_object* v___x_527_; uint8_t v_isShared_528_; uint8_t v_isSharedCheck_533_; 
lean_dec_ref(v_a_522_);
v_a_525_ = lean_ctor_get(v_x_523_, 0);
v_isSharedCheck_533_ = !lean_is_exclusive(v_x_523_);
if (v_isSharedCheck_533_ == 0)
{
v___x_527_ = v_x_523_;
v_isShared_528_ = v_isSharedCheck_533_;
goto v_resetjp_526_;
}
else
{
lean_inc(v_a_525_);
lean_dec(v_x_523_);
v___x_527_ = lean_box(0);
v_isShared_528_ = v_isSharedCheck_533_;
goto v_resetjp_526_;
}
v_resetjp_526_:
{
lean_object* v___x_530_; 
if (v_isShared_528_ == 0)
{
v___x_530_ = v___x_527_;
goto v_reusejp_529_;
}
else
{
lean_object* v_reuseFailAlloc_532_; 
v_reuseFailAlloc_532_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_532_, 0, v_a_525_);
v___x_530_ = v_reuseFailAlloc_532_;
goto v_reusejp_529_;
}
v_reusejp_529_:
{
lean_object* v___x_531_; 
v___x_531_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_531_, 0, v___x_530_);
return v___x_531_;
}
}
}
else
{
lean_object* v_a_534_; lean_object* v___f_535_; lean_object* v___x_536_; uint8_t v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; 
v_a_534_ = lean_ctor_get(v_x_523_, 0);
lean_inc(v_a_534_);
lean_dec_ref_known(v_x_523_, 1);
v___f_535_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__9___boxed), 3, 1);
lean_closure_set(v___f_535_, 0, v_a_534_);
v___x_536_ = lean_unsigned_to_nat(0u);
v___x_537_ = 0;
v___x_538_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_538_, 0, v_a_522_);
v___x_539_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_536_, v___x_537_, v___x_538_, v___f_535_);
return v___x_539_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__7___boxed(lean_object* v_a_540_, lean_object* v_x_541_, lean_object* v___y_542_){
_start:
{
lean_object* v_res_543_; 
v_res_543_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__7(v_a_540_, v_x_541_);
return v_res_543_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__8(lean_object* v_a_544_, lean_object* v_x_545_){
_start:
{
if (lean_ptr_tag(v_x_545_) == 0)
{
lean_object* v_a_547_; lean_object* v___x_549_; uint8_t v_isShared_550_; uint8_t v_isSharedCheck_555_; 
lean_dec_ref(v_a_544_);
v_a_547_ = lean_ctor_get(v_x_545_, 0);
v_isSharedCheck_555_ = !lean_is_exclusive(v_x_545_);
if (v_isSharedCheck_555_ == 0)
{
v___x_549_ = v_x_545_;
v_isShared_550_ = v_isSharedCheck_555_;
goto v_resetjp_548_;
}
else
{
lean_inc(v_a_547_);
lean_dec(v_x_545_);
v___x_549_ = lean_box(0);
v_isShared_550_ = v_isSharedCheck_555_;
goto v_resetjp_548_;
}
v_resetjp_548_:
{
lean_object* v___x_552_; 
if (v_isShared_550_ == 0)
{
v___x_552_ = v___x_549_;
goto v_reusejp_551_;
}
else
{
lean_object* v_reuseFailAlloc_554_; 
v_reuseFailAlloc_554_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_554_, 0, v_a_547_);
v___x_552_ = v_reuseFailAlloc_554_;
goto v_reusejp_551_;
}
v_reusejp_551_:
{
lean_object* v___x_553_; 
v___x_553_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_553_, 0, v___x_552_);
return v___x_553_;
}
}
}
else
{
lean_object* v_a_556_; lean_object* v___f_557_; lean_object* v___x_558_; uint8_t v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; 
v_a_556_ = lean_ctor_get(v_x_545_, 0);
lean_inc(v_a_556_);
lean_dec_ref_known(v_x_545_, 1);
v___f_557_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__7___boxed), 3, 1);
lean_closure_set(v___f_557_, 0, v_a_556_);
v___x_558_ = lean_unsigned_to_nat(0u);
v___x_559_ = 0;
v___x_560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_560_, 0, v_a_544_);
v___x_561_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_558_, v___x_559_, v___x_560_, v___f_557_);
return v___x_561_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__8___boxed(lean_object* v_a_562_, lean_object* v_x_563_, lean_object* v___y_564_){
_start:
{
lean_object* v_res_565_; 
v_res_565_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__8(v_a_562_, v_x_563_);
return v_res_565_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__10(lean_object* v___f_566_, lean_object* v_prio_567_, lean_object* v___f_568_, lean_object* v_x_569_){
_start:
{
if (lean_ptr_tag(v_x_569_) == 0)
{
lean_object* v_a_571_; lean_object* v___x_573_; uint8_t v_isShared_574_; uint8_t v_isSharedCheck_579_; 
lean_dec_ref(v___f_568_);
lean_dec(v_prio_567_);
lean_dec_ref(v___f_566_);
v_a_571_ = lean_ctor_get(v_x_569_, 0);
v_isSharedCheck_579_ = !lean_is_exclusive(v_x_569_);
if (v_isSharedCheck_579_ == 0)
{
v___x_573_ = v_x_569_;
v_isShared_574_ = v_isSharedCheck_579_;
goto v_resetjp_572_;
}
else
{
lean_inc(v_a_571_);
lean_dec(v_x_569_);
v___x_573_ = lean_box(0);
v_isShared_574_ = v_isSharedCheck_579_;
goto v_resetjp_572_;
}
v_resetjp_572_:
{
lean_object* v___x_576_; 
if (v_isShared_574_ == 0)
{
v___x_576_ = v___x_573_;
goto v_reusejp_575_;
}
else
{
lean_object* v_reuseFailAlloc_578_; 
v_reuseFailAlloc_578_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_578_, 0, v_a_571_);
v___x_576_ = v_reuseFailAlloc_578_;
goto v_reusejp_575_;
}
v_reusejp_575_:
{
lean_object* v___x_577_; 
v___x_577_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_577_, 0, v___x_576_);
return v___x_577_;
}
}
}
else
{
lean_object* v_a_580_; lean_object* v___x_582_; uint8_t v_isShared_583_; uint8_t v_isSharedCheck_596_; 
v_a_580_ = lean_ctor_get(v_x_569_, 0);
v_isSharedCheck_596_ = !lean_is_exclusive(v_x_569_);
if (v_isSharedCheck_596_ == 0)
{
v___x_582_ = v_x_569_;
v_isShared_583_ = v_isSharedCheck_596_;
goto v_resetjp_581_;
}
else
{
lean_inc(v_a_580_);
lean_dec(v_x_569_);
v___x_582_ = lean_box(0);
v_isShared_583_ = v_isSharedCheck_596_;
goto v_resetjp_581_;
}
v_resetjp_581_:
{
lean_object* v___f_584_; lean_object* v___x_585_; uint8_t v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; uint8_t v___x_589_; lean_object* v___x_590_; lean_object* v___x_592_; 
v___f_584_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__8___boxed), 3, 1);
lean_closure_set(v___f_584_, 0, v_a_580_);
v___x_585_ = lean_unsigned_to_nat(0u);
v___x_586_ = 0;
v___x_587_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_587_, 0, lean_box(0));
lean_closure_set(v___x_587_, 1, v___f_566_);
v___x_588_ = lean_io_as_task(v___x_587_, v_prio_567_);
v___x_589_ = 1;
v___x_590_ = lean_task_bind(v___x_588_, v___f_568_, v___x_585_, v___x_589_);
if (v_isShared_583_ == 0)
{
lean_ctor_set(v___x_582_, 0, v___x_590_);
v___x_592_ = v___x_582_;
goto v_reusejp_591_;
}
else
{
lean_object* v_reuseFailAlloc_595_; 
v_reuseFailAlloc_595_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_595_, 0, v___x_590_);
v___x_592_ = v_reuseFailAlloc_595_;
goto v_reusejp_591_;
}
v_reusejp_591_:
{
lean_object* v___x_593_; lean_object* v___x_594_; 
v___x_593_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_593_, 0, v___x_592_);
v___x_594_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_585_, v___x_586_, v___x_593_, v___f_584_);
return v___x_594_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__10___boxed(lean_object* v___f_597_, lean_object* v_prio_598_, lean_object* v___f_599_, lean_object* v_x_600_, lean_object* v___y_601_){
_start:
{
lean_object* v_res_602_; 
v_res_602_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__10(v___f_597_, v_prio_598_, v___f_599_, v_x_600_);
return v_res_602_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__11(lean_object* v_x_603_, lean_object* v_x_604_){
_start:
{
if (lean_ptr_tag(v_x_604_) == 0)
{
lean_object* v_a_606_; lean_object* v___x_608_; uint8_t v_isShared_609_; uint8_t v_isSharedCheck_614_; 
lean_dec_ref(v_x_603_);
v_a_606_ = lean_ctor_get(v_x_604_, 0);
v_isSharedCheck_614_ = !lean_is_exclusive(v_x_604_);
if (v_isSharedCheck_614_ == 0)
{
v___x_608_ = v_x_604_;
v_isShared_609_ = v_isSharedCheck_614_;
goto v_resetjp_607_;
}
else
{
lean_inc(v_a_606_);
lean_dec(v_x_604_);
v___x_608_ = lean_box(0);
v_isShared_609_ = v_isSharedCheck_614_;
goto v_resetjp_607_;
}
v_resetjp_607_:
{
lean_object* v___x_611_; 
if (v_isShared_609_ == 0)
{
v___x_611_ = v___x_608_;
goto v_reusejp_610_;
}
else
{
lean_object* v_reuseFailAlloc_613_; 
v_reuseFailAlloc_613_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_613_, 0, v_a_606_);
v___x_611_ = v_reuseFailAlloc_613_;
goto v_reusejp_610_;
}
v_reusejp_610_:
{
lean_object* v___x_612_; 
v___x_612_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_612_, 0, v___x_611_);
return v___x_612_;
}
}
}
else
{
lean_object* v___x_615_; 
lean_dec_ref_known(v_x_604_, 1);
v___x_615_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_615_, 0, v_x_603_);
return v___x_615_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__11___boxed(lean_object* v_x_616_, lean_object* v_x_617_, lean_object* v___y_618_){
_start:
{
lean_object* v_res_619_; 
v_res_619_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__11(v_x_616_, v_x_617_);
return v_res_619_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__12(lean_object* v_a_620_, lean_object* v___x_621_, lean_object* v_x_622_){
_start:
{
if (lean_ptr_tag(v_x_622_) == 0)
{
lean_object* v___x_624_; 
lean_dec(v___x_621_);
lean_dec_ref(v_a_620_);
v___x_624_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_624_, 0, v_x_622_);
return v___x_624_;
}
else
{
lean_object* v___f_625_; lean_object* v___x_626_; uint8_t v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; 
v___f_625_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__11___boxed), 3, 1);
lean_closure_set(v___f_625_, 0, v_x_622_);
v___x_626_ = lean_unsigned_to_nat(0u);
v___x_627_ = 0;
v___x_628_ = l_Std_CancellationContext_cancel(v_a_620_, v___x_621_);
v___x_629_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_629_, 0, v___x_628_);
v___x_630_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_630_, 0, v___x_629_);
v___x_631_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_626_, v___x_627_, v___x_630_, v___f_625_);
return v___x_631_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__12___boxed(lean_object* v_a_632_, lean_object* v___x_633_, lean_object* v_x_634_, lean_object* v___y_635_){
_start:
{
lean_object* v_res_636_; 
v_res_636_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__12(v_a_632_, v___x_633_, v_x_634_);
return v_res_636_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__13(lean_object* v_a_637_, lean_object* v___f_638_, lean_object* v___f_639_, lean_object* v_a_640_, lean_object* v_y_641_, lean_object* v___f_642_, lean_object* v_prio_643_, lean_object* v___f_644_, lean_object* v___f_645_, lean_object* v_x_646_){
_start:
{
if (lean_ptr_tag(v_x_646_) == 0)
{
lean_object* v_a_648_; lean_object* v___x_650_; uint8_t v_isShared_651_; uint8_t v_isSharedCheck_656_; 
lean_dec_ref(v___f_645_);
lean_dec_ref(v___f_644_);
lean_dec(v_prio_643_);
lean_dec(v___f_642_);
lean_dec_ref(v_y_641_);
lean_dec_ref(v_a_640_);
lean_dec_ref(v___f_639_);
lean_dec(v___f_638_);
lean_dec_ref(v_a_637_);
v_a_648_ = lean_ctor_get(v_x_646_, 0);
v_isSharedCheck_656_ = !lean_is_exclusive(v_x_646_);
if (v_isSharedCheck_656_ == 0)
{
v___x_650_ = v_x_646_;
v_isShared_651_ = v_isSharedCheck_656_;
goto v_resetjp_649_;
}
else
{
lean_inc(v_a_648_);
lean_dec(v_x_646_);
v___x_650_ = lean_box(0);
v_isShared_651_ = v_isSharedCheck_656_;
goto v_resetjp_649_;
}
v_resetjp_649_:
{
lean_object* v___x_653_; 
if (v_isShared_651_ == 0)
{
v___x_653_ = v___x_650_;
goto v_reusejp_652_;
}
else
{
lean_object* v_reuseFailAlloc_655_; 
v_reuseFailAlloc_655_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_655_, 0, v_a_648_);
v___x_653_ = v_reuseFailAlloc_655_;
goto v_reusejp_652_;
}
v_reusejp_652_:
{
lean_object* v___x_654_; 
v___x_654_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_654_, 0, v___x_653_);
return v___x_654_;
}
}
}
else
{
lean_object* v_a_657_; lean_object* v___x_659_; uint8_t v_isShared_660_; uint8_t v_isSharedCheck_682_; 
v_a_657_ = lean_ctor_get(v_x_646_, 0);
v_isSharedCheck_682_ = !lean_is_exclusive(v_x_646_);
if (v_isSharedCheck_682_ == 0)
{
v___x_659_ = v_x_646_;
v_isShared_660_ = v_isSharedCheck_682_;
goto v_resetjp_658_;
}
else
{
lean_inc(v_a_657_);
lean_dec(v_x_646_);
v___x_659_ = lean_box(0);
v_isShared_660_ = v_isSharedCheck_682_;
goto v_resetjp_658_;
}
v_resetjp_658_:
{
lean_object* v___x_661_; lean_object* v___f_662_; lean_object* v___f_663_; lean_object* v___f_664_; lean_object* v___f_665_; lean_object* v___f_666_; lean_object* v___f_667_; lean_object* v___f_668_; lean_object* v___f_669_; lean_object* v___x_670_; uint8_t v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; uint8_t v___x_674_; lean_object* v___x_675_; lean_object* v___x_677_; 
v___x_661_ = lean_box(2);
v___f_662_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_run___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_662_, 0, v_a_637_);
lean_closure_set(v___f_662_, 1, v___x_661_);
v___f_663_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__5___boxed), 4, 3);
lean_closure_set(v___f_663_, 0, v___f_638_);
lean_closure_set(v___f_663_, 1, v___f_639_);
lean_closure_set(v___f_663_, 2, v___f_662_);
lean_inc_ref(v_a_640_);
v___f_664_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__6___boxed), 4, 2);
lean_closure_set(v___f_664_, 0, v_a_640_);
lean_closure_set(v___f_664_, 1, v___x_661_);
lean_inc(v_a_657_);
v___f_665_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__3___boxed), 4, 3);
lean_closure_set(v___f_665_, 0, v_y_641_);
lean_closure_set(v___f_665_, 1, v_a_657_);
lean_closure_set(v___f_665_, 2, v___f_664_);
v___f_666_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_run___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_666_, 0, v_a_657_);
lean_closure_set(v___f_666_, 1, v___x_661_);
v___f_667_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__5___boxed), 4, 3);
lean_closure_set(v___f_667_, 0, v___f_642_);
lean_closure_set(v___f_667_, 1, v___f_665_);
lean_closure_set(v___f_667_, 2, v___f_666_);
lean_inc(v_prio_643_);
v___f_668_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__10___boxed), 5, 3);
lean_closure_set(v___f_668_, 0, v___f_667_);
lean_closure_set(v___f_668_, 1, v_prio_643_);
lean_closure_set(v___f_668_, 2, v___f_644_);
v___f_669_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__12___boxed), 4, 2);
lean_closure_set(v___f_669_, 0, v_a_640_);
lean_closure_set(v___f_669_, 1, v___x_661_);
v___x_670_ = lean_unsigned_to_nat(0u);
v___x_671_ = 0;
v___x_672_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_672_, 0, lean_box(0));
lean_closure_set(v___x_672_, 1, v___f_663_);
v___x_673_ = lean_io_as_task(v___x_672_, v_prio_643_);
v___x_674_ = 1;
v___x_675_ = lean_task_bind(v___x_673_, v___f_645_, v___x_670_, v___x_674_);
if (v_isShared_660_ == 0)
{
lean_ctor_set(v___x_659_, 0, v___x_675_);
v___x_677_ = v___x_659_;
goto v_reusejp_676_;
}
else
{
lean_object* v_reuseFailAlloc_681_; 
v_reuseFailAlloc_681_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_681_, 0, v___x_675_);
v___x_677_ = v_reuseFailAlloc_681_;
goto v_reusejp_676_;
}
v_reusejp_676_:
{
lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; 
v___x_678_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_678_, 0, v___x_677_);
v___x_679_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_670_, v___x_671_, v___x_678_, v___f_668_);
v___x_680_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_670_, v___x_671_, v___x_679_, v___f_669_);
return v___x_680_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__13___boxed(lean_object* v_a_683_, lean_object* v___f_684_, lean_object* v___f_685_, lean_object* v_a_686_, lean_object* v_y_687_, lean_object* v___f_688_, lean_object* v_prio_689_, lean_object* v___f_690_, lean_object* v___f_691_, lean_object* v_x_692_, lean_object* v___y_693_){
_start:
{
lean_object* v_res_694_; 
v_res_694_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__13(v_a_683_, v___f_684_, v___f_685_, v_a_686_, v_y_687_, v___f_688_, v_prio_689_, v___f_690_, v___f_691_, v_x_692_);
return v_res_694_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__14(lean_object* v_x_695_, lean_object* v___f_696_, lean_object* v___f_697_, lean_object* v_a_698_, lean_object* v_y_699_, lean_object* v___f_700_, lean_object* v_prio_701_, lean_object* v___f_702_, lean_object* v___f_703_, lean_object* v_x_704_){
_start:
{
if (lean_ptr_tag(v_x_704_) == 0)
{
lean_object* v_a_706_; lean_object* v___x_708_; uint8_t v_isShared_709_; uint8_t v_isSharedCheck_714_; 
lean_dec_ref(v___f_703_);
lean_dec_ref(v___f_702_);
lean_dec(v_prio_701_);
lean_dec(v___f_700_);
lean_dec_ref(v_y_699_);
lean_dec_ref(v_a_698_);
lean_dec(v___f_697_);
lean_dec_ref(v___f_696_);
lean_dec_ref(v_x_695_);
v_a_706_ = lean_ctor_get(v_x_704_, 0);
v_isSharedCheck_714_ = !lean_is_exclusive(v_x_704_);
if (v_isSharedCheck_714_ == 0)
{
v___x_708_ = v_x_704_;
v_isShared_709_ = v_isSharedCheck_714_;
goto v_resetjp_707_;
}
else
{
lean_inc(v_a_706_);
lean_dec(v_x_704_);
v___x_708_ = lean_box(0);
v_isShared_709_ = v_isSharedCheck_714_;
goto v_resetjp_707_;
}
v_resetjp_707_:
{
lean_object* v___x_711_; 
if (v_isShared_709_ == 0)
{
v___x_711_ = v___x_708_;
goto v_reusejp_710_;
}
else
{
lean_object* v_reuseFailAlloc_713_; 
v_reuseFailAlloc_713_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_713_, 0, v_a_706_);
v___x_711_ = v_reuseFailAlloc_713_;
goto v_reusejp_710_;
}
v_reusejp_710_:
{
lean_object* v___x_712_; 
v___x_712_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_712_, 0, v___x_711_);
return v___x_712_;
}
}
}
else
{
lean_object* v_a_715_; lean_object* v___x_717_; uint8_t v_isShared_718_; uint8_t v_isSharedCheck_729_; 
v_a_715_ = lean_ctor_get(v_x_704_, 0);
v_isSharedCheck_729_ = !lean_is_exclusive(v_x_704_);
if (v_isSharedCheck_729_ == 0)
{
v___x_717_ = v_x_704_;
v_isShared_718_ = v_isSharedCheck_729_;
goto v_resetjp_716_;
}
else
{
lean_inc(v_a_715_);
lean_dec(v_x_704_);
v___x_717_ = lean_box(0);
v_isShared_718_ = v_isSharedCheck_729_;
goto v_resetjp_716_;
}
v_resetjp_716_:
{
lean_object* v___f_719_; lean_object* v___f_720_; lean_object* v___x_721_; uint8_t v___x_722_; lean_object* v___x_723_; lean_object* v___x_725_; 
lean_inc(v_a_715_);
v___f_719_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__2___boxed), 4, 3);
lean_closure_set(v___f_719_, 0, v_x_695_);
lean_closure_set(v___f_719_, 1, v_a_715_);
lean_closure_set(v___f_719_, 2, v___f_696_);
lean_inc_ref(v_a_698_);
v___f_720_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__13___boxed), 11, 9);
lean_closure_set(v___f_720_, 0, v_a_715_);
lean_closure_set(v___f_720_, 1, v___f_697_);
lean_closure_set(v___f_720_, 2, v___f_719_);
lean_closure_set(v___f_720_, 3, v_a_698_);
lean_closure_set(v___f_720_, 4, v_y_699_);
lean_closure_set(v___f_720_, 5, v___f_700_);
lean_closure_set(v___f_720_, 6, v_prio_701_);
lean_closure_set(v___f_720_, 7, v___f_702_);
lean_closure_set(v___f_720_, 8, v___f_703_);
v___x_721_ = lean_unsigned_to_nat(0u);
v___x_722_ = 0;
v___x_723_ = l_Std_CancellationContext_fork(v_a_698_);
if (v_isShared_718_ == 0)
{
lean_ctor_set(v___x_717_, 0, v___x_723_);
v___x_725_ = v___x_717_;
goto v_reusejp_724_;
}
else
{
lean_object* v_reuseFailAlloc_728_; 
v_reuseFailAlloc_728_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_728_, 0, v___x_723_);
v___x_725_ = v_reuseFailAlloc_728_;
goto v_reusejp_724_;
}
v_reusejp_724_:
{
lean_object* v___x_726_; lean_object* v___x_727_; 
v___x_726_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_726_, 0, v___x_725_);
v___x_727_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_721_, v___x_722_, v___x_726_, v___f_720_);
return v___x_727_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__14___boxed(lean_object* v_x_730_, lean_object* v___f_731_, lean_object* v___f_732_, lean_object* v_a_733_, lean_object* v_y_734_, lean_object* v___f_735_, lean_object* v_prio_736_, lean_object* v___f_737_, lean_object* v___f_738_, lean_object* v_x_739_, lean_object* v___y_740_){
_start:
{
lean_object* v_res_741_; 
v_res_741_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__14(v_x_730_, v___f_731_, v___f_732_, v_a_733_, v_y_734_, v___f_735_, v_prio_736_, v___f_737_, v___f_738_, v_x_739_);
return v_res_741_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__15(lean_object* v_x_742_, lean_object* v___f_743_, lean_object* v_y_744_, lean_object* v___f_745_, lean_object* v_prio_746_, lean_object* v___f_747_, lean_object* v___f_748_, lean_object* v_x_749_){
_start:
{
if (lean_ptr_tag(v_x_749_) == 0)
{
lean_object* v_a_751_; lean_object* v___x_753_; uint8_t v_isShared_754_; uint8_t v_isSharedCheck_759_; 
lean_dec_ref(v___f_748_);
lean_dec_ref(v___f_747_);
lean_dec(v_prio_746_);
lean_dec(v___f_745_);
lean_dec_ref(v_y_744_);
lean_dec(v___f_743_);
lean_dec_ref(v_x_742_);
v_a_751_ = lean_ctor_get(v_x_749_, 0);
v_isSharedCheck_759_ = !lean_is_exclusive(v_x_749_);
if (v_isSharedCheck_759_ == 0)
{
v___x_753_ = v_x_749_;
v_isShared_754_ = v_isSharedCheck_759_;
goto v_resetjp_752_;
}
else
{
lean_inc(v_a_751_);
lean_dec(v_x_749_);
v___x_753_ = lean_box(0);
v_isShared_754_ = v_isSharedCheck_759_;
goto v_resetjp_752_;
}
v_resetjp_752_:
{
lean_object* v___x_756_; 
if (v_isShared_754_ == 0)
{
v___x_756_ = v___x_753_;
goto v_reusejp_755_;
}
else
{
lean_object* v_reuseFailAlloc_758_; 
v_reuseFailAlloc_758_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_758_, 0, v_a_751_);
v___x_756_ = v_reuseFailAlloc_758_;
goto v_reusejp_755_;
}
v_reusejp_755_:
{
lean_object* v___x_757_; 
v___x_757_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_757_, 0, v___x_756_);
return v___x_757_;
}
}
}
else
{
lean_object* v_a_760_; lean_object* v___x_762_; uint8_t v_isShared_763_; uint8_t v_isSharedCheck_774_; 
v_a_760_ = lean_ctor_get(v_x_749_, 0);
v_isSharedCheck_774_ = !lean_is_exclusive(v_x_749_);
if (v_isSharedCheck_774_ == 0)
{
v___x_762_ = v_x_749_;
v_isShared_763_ = v_isSharedCheck_774_;
goto v_resetjp_761_;
}
else
{
lean_inc(v_a_760_);
lean_dec(v_x_749_);
v___x_762_ = lean_box(0);
v_isShared_763_ = v_isSharedCheck_774_;
goto v_resetjp_761_;
}
v_resetjp_761_:
{
lean_object* v___f_764_; lean_object* v___f_765_; lean_object* v___x_766_; uint8_t v___x_767_; lean_object* v___x_768_; lean_object* v___x_770_; 
lean_inc_n(v_a_760_, 2);
v___f_764_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_764_, 0, v_a_760_);
v___f_765_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__14___boxed), 11, 9);
lean_closure_set(v___f_765_, 0, v_x_742_);
lean_closure_set(v___f_765_, 1, v___f_764_);
lean_closure_set(v___f_765_, 2, v___f_743_);
lean_closure_set(v___f_765_, 3, v_a_760_);
lean_closure_set(v___f_765_, 4, v_y_744_);
lean_closure_set(v___f_765_, 5, v___f_745_);
lean_closure_set(v___f_765_, 6, v_prio_746_);
lean_closure_set(v___f_765_, 7, v___f_747_);
lean_closure_set(v___f_765_, 8, v___f_748_);
v___x_766_ = lean_unsigned_to_nat(0u);
v___x_767_ = 0;
v___x_768_ = l_Std_CancellationContext_fork(v_a_760_);
if (v_isShared_763_ == 0)
{
lean_ctor_set(v___x_762_, 0, v___x_768_);
v___x_770_ = v___x_762_;
goto v_reusejp_769_;
}
else
{
lean_object* v_reuseFailAlloc_773_; 
v_reuseFailAlloc_773_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_773_, 0, v___x_768_);
v___x_770_ = v_reuseFailAlloc_773_;
goto v_reusejp_769_;
}
v_reusejp_769_:
{
lean_object* v___x_771_; lean_object* v___x_772_; 
v___x_771_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_771_, 0, v___x_770_);
v___x_772_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_766_, v___x_767_, v___x_771_, v___f_765_);
return v___x_772_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__15___boxed(lean_object* v_x_775_, lean_object* v___f_776_, lean_object* v_y_777_, lean_object* v___f_778_, lean_object* v_prio_779_, lean_object* v___f_780_, lean_object* v___f_781_, lean_object* v_x_782_, lean_object* v___y_783_){
_start:
{
lean_object* v_res_784_; 
v_res_784_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__15(v_x_775_, v___f_776_, v_y_777_, v___f_778_, v_prio_779_, v___f_780_, v___f_781_, v_x_782_);
return v_res_784_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__16(lean_object* v___f_785_, lean_object* v_x_786_){
_start:
{
if (lean_ptr_tag(v_x_786_) == 0)
{
lean_object* v_a_788_; lean_object* v___x_790_; uint8_t v_isShared_791_; uint8_t v_isSharedCheck_796_; 
lean_dec_ref(v___f_785_);
v_a_788_ = lean_ctor_get(v_x_786_, 0);
v_isSharedCheck_796_ = !lean_is_exclusive(v_x_786_);
if (v_isSharedCheck_796_ == 0)
{
v___x_790_ = v_x_786_;
v_isShared_791_ = v_isSharedCheck_796_;
goto v_resetjp_789_;
}
else
{
lean_inc(v_a_788_);
lean_dec(v_x_786_);
v___x_790_ = lean_box(0);
v_isShared_791_ = v_isSharedCheck_796_;
goto v_resetjp_789_;
}
v_resetjp_789_:
{
lean_object* v___x_793_; 
if (v_isShared_791_ == 0)
{
v___x_793_ = v___x_790_;
goto v_reusejp_792_;
}
else
{
lean_object* v_reuseFailAlloc_795_; 
v_reuseFailAlloc_795_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_795_, 0, v_a_788_);
v___x_793_ = v_reuseFailAlloc_795_;
goto v_reusejp_792_;
}
v_reusejp_792_:
{
lean_object* v___x_794_; 
v___x_794_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_794_, 0, v___x_793_);
return v___x_794_;
}
}
}
else
{
lean_object* v_a_797_; lean_object* v___x_799_; uint8_t v_isShared_800_; uint8_t v_isSharedCheck_809_; 
v_a_797_ = lean_ctor_get(v_x_786_, 0);
v_isSharedCheck_809_ = !lean_is_exclusive(v_x_786_);
if (v_isSharedCheck_809_ == 0)
{
v___x_799_ = v_x_786_;
v_isShared_800_ = v_isSharedCheck_809_;
goto v_resetjp_798_;
}
else
{
lean_inc(v_a_797_);
lean_dec(v_x_786_);
v___x_799_ = lean_box(0);
v_isShared_800_ = v_isSharedCheck_809_;
goto v_resetjp_798_;
}
v_resetjp_798_:
{
lean_object* v___x_801_; uint8_t v___x_802_; lean_object* v___x_803_; lean_object* v___x_805_; 
v___x_801_ = lean_unsigned_to_nat(0u);
v___x_802_ = 0;
v___x_803_ = l_Std_CancellationContext_fork(v_a_797_);
if (v_isShared_800_ == 0)
{
lean_ctor_set(v___x_799_, 0, v___x_803_);
v___x_805_ = v___x_799_;
goto v_reusejp_804_;
}
else
{
lean_object* v_reuseFailAlloc_808_; 
v_reuseFailAlloc_808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_808_, 0, v___x_803_);
v___x_805_ = v_reuseFailAlloc_808_;
goto v_reusejp_804_;
}
v_reusejp_804_:
{
lean_object* v___x_806_; lean_object* v___x_807_; 
v___x_806_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_806_, 0, v___x_805_);
v___x_807_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_801_, v___x_802_, v___x_806_, v___f_785_);
return v___x_807_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__16___boxed(lean_object* v___f_810_, lean_object* v_x_811_, lean_object* v___y_812_){
_start:
{
lean_object* v_res_813_; 
v_res_813_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__16(v___f_810_, v_x_811_);
return v_res_813_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg(lean_object* v_x_815_, lean_object* v_y_816_, lean_object* v_prio_817_, lean_object* v_a_818_){
_start:
{
lean_object* v___f_820_; lean_object* v___f_821_; lean_object* v___f_822_; lean_object* v___f_823_; lean_object* v___x_824_; uint8_t v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; 
v___f_820_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_821_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___f_822_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__15___boxed), 9, 7);
lean_closure_set(v___f_822_, 0, v_x_815_);
lean_closure_set(v___f_822_, 1, v___f_821_);
lean_closure_set(v___f_822_, 2, v_y_816_);
lean_closure_set(v___f_822_, 3, v___f_821_);
lean_closure_set(v___f_822_, 4, v_prio_817_);
lean_closure_set(v___f_822_, 5, v___f_820_);
lean_closure_set(v___f_822_, 6, v___f_820_);
v___f_823_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__16___boxed), 3, 1);
lean_closure_set(v___f_823_, 0, v___f_822_);
v___x_824_ = lean_unsigned_to_nat(0u);
v___x_825_ = 0;
lean_inc_ref(v_a_818_);
v___x_826_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_826_, 0, v_a_818_);
v___x_827_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_827_, 0, v___x_826_);
v___x_828_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_824_, v___x_825_, v___x_827_, v___f_823_);
return v___x_828_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___boxed(lean_object* v_x_829_, lean_object* v_y_830_, lean_object* v_prio_831_, lean_object* v_a_832_, lean_object* v_a_833_){
_start:
{
lean_object* v_res_834_; 
v_res_834_ = l_Std_Async_ContextAsync_concurrently___redArg(v_x_829_, v_y_830_, v_prio_831_, v_a_832_);
lean_dec_ref(v_a_832_);
return v_res_834_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently(lean_object* v_00_u03b1_835_, lean_object* v_00_u03b2_836_, lean_object* v_x_837_, lean_object* v_y_838_, lean_object* v_prio_839_, lean_object* v_a_840_){
_start:
{
lean_object* v___f_842_; lean_object* v___f_843_; lean_object* v___f_844_; lean_object* v___f_845_; lean_object* v___x_846_; uint8_t v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; 
v___f_842_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_843_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___f_844_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__15___boxed), 9, 7);
lean_closure_set(v___f_844_, 0, v_x_837_);
lean_closure_set(v___f_844_, 1, v___f_843_);
lean_closure_set(v___f_844_, 2, v_y_838_);
lean_closure_set(v___f_844_, 3, v___f_843_);
lean_closure_set(v___f_844_, 4, v_prio_839_);
lean_closure_set(v___f_844_, 5, v___f_842_);
lean_closure_set(v___f_844_, 6, v___f_842_);
v___f_845_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__16___boxed), 3, 1);
lean_closure_set(v___f_845_, 0, v___f_844_);
v___x_846_ = lean_unsigned_to_nat(0u);
v___x_847_ = 0;
lean_inc_ref(v_a_840_);
v___x_848_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_848_, 0, v_a_840_);
v___x_849_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_849_, 0, v___x_848_);
v___x_850_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_846_, v___x_847_, v___x_849_, v___f_845_);
return v___x_850_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___boxed(lean_object* v_00_u03b1_851_, lean_object* v_00_u03b2_852_, lean_object* v_x_853_, lean_object* v_y_854_, lean_object* v_prio_855_, lean_object* v_a_856_, lean_object* v_a_857_){
_start:
{
lean_object* v_res_858_; 
v_res_858_ = l_Std_Async_ContextAsync_concurrently(v_00_u03b1_851_, v_00_u03b2_852_, v_x_853_, v_y_854_, v_prio_855_, v_a_856_);
lean_dec_ref(v_a_856_);
return v_res_858_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__0(lean_object* v_x_859_){
_start:
{
lean_object* v_fst_860_; 
v_fst_860_ = lean_ctor_get(v_x_859_, 0);
lean_inc(v_fst_860_);
return v_fst_860_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__0___boxed(lean_object* v_x_861_){
_start:
{
lean_object* v_res_862_; 
v_res_862_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__0(v_x_861_);
lean_dec_ref(v_x_861_);
return v_res_862_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__1(lean_object* v___y_863_, lean_object* v___y_864_){
_start:
{
lean_object* v___x_866_; 
v___x_866_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_866_, 0, v___y_863_);
return v___x_866_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__1___boxed(lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_){
_start:
{
lean_object* v_res_870_; 
v_res_870_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__1(v___y_867_, v___y_868_);
lean_dec_ref(v___y_868_);
return v_res_870_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__6(lean_object* v_ctxAsync_871_, lean_object* v_a_872_, lean_object* v___f_873_){
_start:
{
lean_object* v___x_875_; uint8_t v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; 
v___x_875_ = lean_unsigned_to_nat(0u);
v___x_876_ = 0;
v___x_877_ = lean_apply_2(v_ctxAsync_871_, v_a_872_, lean_box(0));
v___x_878_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_875_, v___x_876_, v___x_877_, v___f_873_);
return v___x_878_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__6___boxed(lean_object* v_ctxAsync_879_, lean_object* v_a_880_, lean_object* v___f_881_, lean_object* v___y_882_){
_start:
{
lean_object* v_res_883_; 
v_res_883_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__6(v_ctxAsync_879_, v_a_880_, v___f_881_);
return v_res_883_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__2(lean_object* v_a_884_, lean_object* v___x_885_, lean_object* v_a_x3f_886_){
_start:
{
lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; 
v___x_888_ = l_Std_CancellationContext_cancel(v_a_884_, v___x_885_);
v___x_889_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_889_, 0, v___x_888_);
v___x_890_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_890_, 0, v___x_889_);
return v___x_890_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__2___boxed(lean_object* v_a_891_, lean_object* v___x_892_, lean_object* v_a_x3f_893_, lean_object* v___y_894_){
_start:
{
lean_object* v_res_895_; 
v_res_895_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__2(v_a_891_, v___x_892_, v_a_x3f_893_);
lean_dec(v_a_x3f_893_);
return v_res_895_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__4(lean_object* v_ctxAsync_896_, lean_object* v___f_897_, lean_object* v___f_898_, lean_object* v_prio_899_, lean_object* v___f_900_, lean_object* v_x_901_){
_start:
{
if (lean_ptr_tag(v_x_901_) == 0)
{
lean_object* v_a_903_; lean_object* v___x_905_; uint8_t v_isShared_906_; uint8_t v_isSharedCheck_911_; 
lean_dec_ref(v___f_900_);
lean_dec(v_prio_899_);
lean_dec(v___f_898_);
lean_dec_ref(v___f_897_);
lean_dec_ref(v_ctxAsync_896_);
v_a_903_ = lean_ctor_get(v_x_901_, 0);
v_isSharedCheck_911_ = !lean_is_exclusive(v_x_901_);
if (v_isSharedCheck_911_ == 0)
{
v___x_905_ = v_x_901_;
v_isShared_906_ = v_isSharedCheck_911_;
goto v_resetjp_904_;
}
else
{
lean_inc(v_a_903_);
lean_dec(v_x_901_);
v___x_905_ = lean_box(0);
v_isShared_906_ = v_isSharedCheck_911_;
goto v_resetjp_904_;
}
v_resetjp_904_:
{
lean_object* v___x_908_; 
if (v_isShared_906_ == 0)
{
v___x_908_ = v___x_905_;
goto v_reusejp_907_;
}
else
{
lean_object* v_reuseFailAlloc_910_; 
v_reuseFailAlloc_910_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_910_, 0, v_a_903_);
v___x_908_ = v_reuseFailAlloc_910_;
goto v_reusejp_907_;
}
v_reusejp_907_:
{
lean_object* v___x_909_; 
v___x_909_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_909_, 0, v___x_908_);
return v___x_909_;
}
}
}
else
{
lean_object* v_a_912_; lean_object* v___x_914_; uint8_t v_isShared_915_; uint8_t v_isSharedCheck_929_; 
v_a_912_ = lean_ctor_get(v_x_901_, 0);
v_isSharedCheck_929_ = !lean_is_exclusive(v_x_901_);
if (v_isSharedCheck_929_ == 0)
{
v___x_914_ = v_x_901_;
v_isShared_915_ = v_isSharedCheck_929_;
goto v_resetjp_913_;
}
else
{
lean_inc(v_a_912_);
lean_dec(v_x_901_);
v___x_914_ = lean_box(0);
v_isShared_915_ = v_isSharedCheck_929_;
goto v_resetjp_913_;
}
v_resetjp_913_:
{
lean_object* v___f_916_; lean_object* v___x_917_; lean_object* v___f_918_; lean_object* v___f_919_; lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; uint8_t v___x_923_; lean_object* v___x_924_; lean_object* v___x_926_; 
lean_inc(v_a_912_);
v___f_916_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__6___boxed), 4, 3);
lean_closure_set(v___f_916_, 0, v_ctxAsync_896_);
lean_closure_set(v___f_916_, 1, v_a_912_);
lean_closure_set(v___f_916_, 2, v___f_897_);
v___x_917_ = lean_box(2);
v___f_918_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_918_, 0, v_a_912_);
lean_closure_set(v___f_918_, 1, v___x_917_);
v___f_919_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__5___boxed), 4, 3);
lean_closure_set(v___f_919_, 0, v___f_898_);
lean_closure_set(v___f_919_, 1, v___f_916_);
lean_closure_set(v___f_919_, 2, v___f_918_);
v___x_920_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_920_, 0, lean_box(0));
lean_closure_set(v___x_920_, 1, v___f_919_);
v___x_921_ = lean_io_as_task(v___x_920_, v_prio_899_);
v___x_922_ = lean_unsigned_to_nat(0u);
v___x_923_ = 1;
v___x_924_ = lean_task_bind(v___x_921_, v___f_900_, v___x_922_, v___x_923_);
if (v_isShared_915_ == 0)
{
lean_ctor_set(v___x_914_, 0, v___x_924_);
v___x_926_ = v___x_914_;
goto v_reusejp_925_;
}
else
{
lean_object* v_reuseFailAlloc_928_; 
v_reuseFailAlloc_928_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_928_, 0, v___x_924_);
v___x_926_ = v_reuseFailAlloc_928_;
goto v_reusejp_925_;
}
v_reusejp_925_:
{
lean_object* v___x_927_; 
v___x_927_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_927_, 0, v___x_926_);
return v___x_927_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__4___boxed(lean_object* v_ctxAsync_930_, lean_object* v___f_931_, lean_object* v___f_932_, lean_object* v_prio_933_, lean_object* v___f_934_, lean_object* v_x_935_, lean_object* v___y_936_){
_start:
{
lean_object* v_res_937_; 
v_res_937_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__4(v_ctxAsync_930_, v___f_931_, v___f_932_, v_prio_933_, v___f_934_, v_x_935_);
return v_res_937_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__3(lean_object* v___f_938_, lean_object* v___f_939_, lean_object* v_prio_940_, lean_object* v___f_941_, lean_object* v_a_942_, lean_object* v_ctxAsync_943_, lean_object* v___y_944_){
_start:
{
lean_object* v___f_946_; lean_object* v___x_947_; uint8_t v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; 
v___f_946_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__4___boxed), 7, 5);
lean_closure_set(v___f_946_, 0, v_ctxAsync_943_);
lean_closure_set(v___f_946_, 1, v___f_938_);
lean_closure_set(v___f_946_, 2, v___f_939_);
lean_closure_set(v___f_946_, 3, v_prio_940_);
lean_closure_set(v___f_946_, 4, v___f_941_);
v___x_947_ = lean_unsigned_to_nat(0u);
v___x_948_ = 0;
v___x_949_ = l_Std_CancellationContext_fork(v_a_942_);
v___x_950_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_950_, 0, v___x_949_);
v___x_951_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_951_, 0, v___x_950_);
v___x_952_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_947_, v___x_948_, v___x_951_, v___f_946_);
return v___x_952_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__3___boxed(lean_object* v___f_953_, lean_object* v___f_954_, lean_object* v_prio_955_, lean_object* v___f_956_, lean_object* v_a_957_, lean_object* v_ctxAsync_958_, lean_object* v___y_959_, lean_object* v___y_960_){
_start:
{
lean_object* v_res_961_; 
v_res_961_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__3(v___f_953_, v___f_954_, v_prio_955_, v___f_956_, v_a_957_, v_ctxAsync_958_, v___y_959_);
lean_dec_ref(v___y_959_);
return v_res_961_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__5(lean_object* v_a_962_, lean_object* v___x_963_, lean_object* v_a_x3f_964_){
_start:
{
lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; 
v___x_966_ = l_Std_CancellationContext_cancel(v_a_962_, v___x_963_);
v___x_967_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_967_, 0, v___x_966_);
v___x_968_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_968_, 0, v___x_967_);
return v___x_968_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__5___boxed(lean_object* v_a_969_, lean_object* v___x_970_, lean_object* v_a_x3f_971_, lean_object* v___y_972_){
_start:
{
lean_object* v_res_973_; 
v_res_973_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__5(v_a_969_, v___x_970_, v_a_x3f_971_);
lean_dec(v_a_x3f_971_);
return v_res_973_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__7(lean_object* v_a_974_, lean_object* v___f_975_, lean_object* v___x_976_, lean_object* v___f_977_, lean_object* v_a_978_, lean_object* v_x_979_){
_start:
{
if (lean_ptr_tag(v_x_979_) == 0)
{
lean_object* v_a_981_; lean_object* v___x_983_; uint8_t v_isShared_984_; uint8_t v_isSharedCheck_989_; 
lean_dec_ref(v___f_977_);
lean_dec_ref(v___x_976_);
lean_dec_ref(v___f_975_);
lean_dec_ref(v_a_974_);
v_a_981_ = lean_ctor_get(v_x_979_, 0);
v_isSharedCheck_989_ = !lean_is_exclusive(v_x_979_);
if (v_isSharedCheck_989_ == 0)
{
v___x_983_ = v_x_979_;
v_isShared_984_ = v_isSharedCheck_989_;
goto v_resetjp_982_;
}
else
{
lean_inc(v_a_981_);
lean_dec(v_x_979_);
v___x_983_ = lean_box(0);
v_isShared_984_ = v_isSharedCheck_989_;
goto v_resetjp_982_;
}
v_resetjp_982_:
{
lean_object* v___x_986_; 
if (v_isShared_984_ == 0)
{
v___x_986_ = v___x_983_;
goto v_reusejp_985_;
}
else
{
lean_object* v_reuseFailAlloc_988_; 
v_reuseFailAlloc_988_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_988_, 0, v_a_981_);
v___x_986_ = v_reuseFailAlloc_988_;
goto v_reusejp_985_;
}
v_reusejp_985_:
{
lean_object* v___x_987_; 
v___x_987_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_987_, 0, v___x_986_);
return v___x_987_;
}
}
}
else
{
lean_object* v_a_990_; lean_object* v___x_991_; lean_object* v___f_992_; lean_object* v___x_993_; lean_object* v___x_994_; uint8_t v___x_995_; size_t v_sz_996_; size_t v___x_997_; lean_object* v___x_4658__overap_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___y_1002_; 
v_a_990_ = lean_ctor_get(v_x_979_, 0);
lean_inc(v_a_990_);
lean_dec_ref_known(v_x_979_, 1);
v___x_991_ = lean_box(2);
v___f_992_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__5___boxed), 4, 2);
lean_closure_set(v___f_992_, 0, v_a_974_);
lean_closure_set(v___f_992_, 1, v___x_991_);
v___x_993_ = lean_alloc_closure((void*)(l_Except_map), 5, 4);
lean_closure_set(v___x_993_, 0, lean_box(0));
lean_closure_set(v___x_993_, 1, lean_box(0));
lean_closure_set(v___x_993_, 2, lean_box(0));
lean_closure_set(v___x_993_, 3, v___f_975_);
v___x_994_ = lean_unsigned_to_nat(0u);
v___x_995_ = 0;
v_sz_996_ = lean_array_size(v_a_990_);
v___x_997_ = ((size_t)0ULL);
v___x_4658__overap_998_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_976_, v___f_977_, v_sz_996_, v___x_997_, v_a_990_);
lean_inc_ref(v_a_978_);
v___x_999_ = lean_apply_1(v___x_4658__overap_998_, v_a_978_);
v___x_1000_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___x_999_, v___f_992_, v___x_994_, v___x_995_);
if (lean_ptr_tag(v___x_1000_) == 0)
{
lean_object* v_a_1004_; 
lean_dec_ref(v___x_993_);
v_a_1004_ = lean_ctor_get(v___x_1000_, 0);
lean_inc(v_a_1004_);
lean_dec_ref_known(v___x_1000_, 1);
if (lean_obj_tag(v_a_1004_) == 0)
{
lean_object* v_a_1005_; lean_object* v___x_1007_; uint8_t v_isShared_1008_; uint8_t v_isSharedCheck_1012_; 
v_a_1005_ = lean_ctor_get(v_a_1004_, 0);
v_isSharedCheck_1012_ = !lean_is_exclusive(v_a_1004_);
if (v_isSharedCheck_1012_ == 0)
{
v___x_1007_ = v_a_1004_;
v_isShared_1008_ = v_isSharedCheck_1012_;
goto v_resetjp_1006_;
}
else
{
lean_inc(v_a_1005_);
lean_dec(v_a_1004_);
v___x_1007_ = lean_box(0);
v_isShared_1008_ = v_isSharedCheck_1012_;
goto v_resetjp_1006_;
}
v_resetjp_1006_:
{
lean_object* v___x_1010_; 
if (v_isShared_1008_ == 0)
{
v___x_1010_ = v___x_1007_;
goto v_reusejp_1009_;
}
else
{
lean_object* v_reuseFailAlloc_1011_; 
v_reuseFailAlloc_1011_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1011_, 0, v_a_1005_);
v___x_1010_ = v_reuseFailAlloc_1011_;
goto v_reusejp_1009_;
}
v_reusejp_1009_:
{
v___y_1002_ = v___x_1010_;
goto v___jp_1001_;
}
}
}
else
{
lean_object* v_a_1013_; lean_object* v___x_1015_; uint8_t v_isShared_1016_; uint8_t v_isSharedCheck_1021_; 
v_a_1013_ = lean_ctor_get(v_a_1004_, 0);
v_isSharedCheck_1021_ = !lean_is_exclusive(v_a_1004_);
if (v_isSharedCheck_1021_ == 0)
{
v___x_1015_ = v_a_1004_;
v_isShared_1016_ = v_isSharedCheck_1021_;
goto v_resetjp_1014_;
}
else
{
lean_inc(v_a_1013_);
lean_dec(v_a_1004_);
v___x_1015_ = lean_box(0);
v_isShared_1016_ = v_isSharedCheck_1021_;
goto v_resetjp_1014_;
}
v_resetjp_1014_:
{
lean_object* v_fst_1017_; lean_object* v___x_1019_; 
v_fst_1017_ = lean_ctor_get(v_a_1013_, 0);
lean_inc(v_fst_1017_);
lean_dec(v_a_1013_);
if (v_isShared_1016_ == 0)
{
lean_ctor_set(v___x_1015_, 0, v_fst_1017_);
v___x_1019_ = v___x_1015_;
goto v_reusejp_1018_;
}
else
{
lean_object* v_reuseFailAlloc_1020_; 
v_reuseFailAlloc_1020_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1020_, 0, v_fst_1017_);
v___x_1019_ = v_reuseFailAlloc_1020_;
goto v_reusejp_1018_;
}
v_reusejp_1018_:
{
v___y_1002_ = v___x_1019_;
goto v___jp_1001_;
}
}
}
}
else
{
lean_object* v_a_1022_; lean_object* v___x_1024_; uint8_t v_isShared_1025_; uint8_t v_isSharedCheck_1030_; 
v_a_1022_ = lean_ctor_get(v___x_1000_, 0);
v_isSharedCheck_1030_ = !lean_is_exclusive(v___x_1000_);
if (v_isSharedCheck_1030_ == 0)
{
v___x_1024_ = v___x_1000_;
v_isShared_1025_ = v_isSharedCheck_1030_;
goto v_resetjp_1023_;
}
else
{
lean_inc(v_a_1022_);
lean_dec(v___x_1000_);
v___x_1024_ = lean_box(0);
v_isShared_1025_ = v_isSharedCheck_1030_;
goto v_resetjp_1023_;
}
v_resetjp_1023_:
{
lean_object* v___x_1026_; lean_object* v___x_1028_; 
v___x_1026_ = lean_task_map(v___x_993_, v_a_1022_, v___x_994_, v___x_995_);
if (v_isShared_1025_ == 0)
{
lean_ctor_set(v___x_1024_, 0, v___x_1026_);
v___x_1028_ = v___x_1024_;
goto v_reusejp_1027_;
}
else
{
lean_object* v_reuseFailAlloc_1029_; 
v_reuseFailAlloc_1029_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1029_, 0, v___x_1026_);
v___x_1028_ = v_reuseFailAlloc_1029_;
goto v_reusejp_1027_;
}
v_reusejp_1027_:
{
return v___x_1028_;
}
}
}
v___jp_1001_:
{
lean_object* v___x_1003_; 
v___x_1003_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1003_, 0, v___y_1002_);
return v___x_1003_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__7___boxed(lean_object* v_a_1031_, lean_object* v___f_1032_, lean_object* v___x_1033_, lean_object* v___f_1034_, lean_object* v_a_1035_, lean_object* v_x_1036_, lean_object* v___y_1037_){
_start:
{
lean_object* v_res_1038_; 
v_res_1038_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__7(v_a_1031_, v___f_1032_, v___x_1033_, v___f_1034_, v_a_1035_, v_x_1036_);
lean_dec_ref(v_a_1035_);
return v_res_1038_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__8(lean_object* v___f_1039_, lean_object* v_prio_1040_, lean_object* v___f_1041_, lean_object* v___f_1042_, lean_object* v___x_1043_, lean_object* v___f_1044_, lean_object* v_a_1045_, lean_object* v_xs_1046_, lean_object* v_x_1047_){
_start:
{
if (lean_ptr_tag(v_x_1047_) == 0)
{
lean_object* v_a_1049_; lean_object* v___x_1051_; uint8_t v_isShared_1052_; uint8_t v_isSharedCheck_1057_; 
lean_dec_ref(v_xs_1046_);
lean_dec_ref(v___f_1044_);
lean_dec_ref(v___x_1043_);
lean_dec_ref(v___f_1042_);
lean_dec_ref(v___f_1041_);
lean_dec(v_prio_1040_);
lean_dec(v___f_1039_);
v_a_1049_ = lean_ctor_get(v_x_1047_, 0);
v_isSharedCheck_1057_ = !lean_is_exclusive(v_x_1047_);
if (v_isSharedCheck_1057_ == 0)
{
v___x_1051_ = v_x_1047_;
v_isShared_1052_ = v_isSharedCheck_1057_;
goto v_resetjp_1050_;
}
else
{
lean_inc(v_a_1049_);
lean_dec(v_x_1047_);
v___x_1051_ = lean_box(0);
v_isShared_1052_ = v_isSharedCheck_1057_;
goto v_resetjp_1050_;
}
v_resetjp_1050_:
{
lean_object* v___x_1054_; 
if (v_isShared_1052_ == 0)
{
v___x_1054_ = v___x_1051_;
goto v_reusejp_1053_;
}
else
{
lean_object* v_reuseFailAlloc_1056_; 
v_reuseFailAlloc_1056_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1056_, 0, v_a_1049_);
v___x_1054_ = v_reuseFailAlloc_1056_;
goto v_reusejp_1053_;
}
v_reusejp_1053_:
{
lean_object* v___x_1055_; 
v___x_1055_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1055_, 0, v___x_1054_);
return v___x_1055_;
}
}
}
else
{
lean_object* v_a_1058_; lean_object* v___f_1059_; lean_object* v___f_1060_; lean_object* v___f_1061_; lean_object* v___x_1062_; uint8_t v___x_1063_; size_t v_sz_1064_; size_t v___x_1065_; lean_object* v___x_4693__overap_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; 
v_a_1058_ = lean_ctor_get(v_x_1047_, 0);
lean_inc_n(v_a_1058_, 3);
lean_dec_ref_known(v_x_1047_, 1);
v___f_1059_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_1059_, 0, v_a_1058_);
v___f_1060_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__3___boxed), 8, 5);
lean_closure_set(v___f_1060_, 0, v___f_1059_);
lean_closure_set(v___f_1060_, 1, v___f_1039_);
lean_closure_set(v___f_1060_, 2, v_prio_1040_);
lean_closure_set(v___f_1060_, 3, v___f_1041_);
lean_closure_set(v___f_1060_, 4, v_a_1058_);
lean_inc_ref_n(v_a_1045_, 2);
lean_inc_ref(v___x_1043_);
v___f_1061_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__7___boxed), 7, 5);
lean_closure_set(v___f_1061_, 0, v_a_1058_);
lean_closure_set(v___f_1061_, 1, v___f_1042_);
lean_closure_set(v___f_1061_, 2, v___x_1043_);
lean_closure_set(v___f_1061_, 3, v___f_1044_);
lean_closure_set(v___f_1061_, 4, v_a_1045_);
v___x_1062_ = lean_unsigned_to_nat(0u);
v___x_1063_ = 0;
v_sz_1064_ = lean_array_size(v_xs_1046_);
v___x_1065_ = ((size_t)0ULL);
v___x_4693__overap_1066_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1043_, v___f_1060_, v_sz_1064_, v___x_1065_, v_xs_1046_);
v___x_1067_ = lean_apply_2(v___x_4693__overap_1066_, v_a_1045_, lean_box(0));
v___x_1068_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1062_, v___x_1063_, v___x_1067_, v___f_1061_);
return v___x_1068_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__8___boxed(lean_object* v___f_1069_, lean_object* v_prio_1070_, lean_object* v___f_1071_, lean_object* v___f_1072_, lean_object* v___x_1073_, lean_object* v___f_1074_, lean_object* v_a_1075_, lean_object* v_xs_1076_, lean_object* v_x_1077_, lean_object* v___y_1078_){
_start:
{
lean_object* v_res_1079_; 
v_res_1079_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__8(v___f_1069_, v_prio_1070_, v___f_1071_, v___f_1072_, v___x_1073_, v___f_1074_, v_a_1075_, v_xs_1076_, v_x_1077_);
lean_dec_ref(v_a_1075_);
return v_res_1079_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__9(lean_object* v___f_1080_, lean_object* v_x_1081_){
_start:
{
if (lean_ptr_tag(v_x_1081_) == 0)
{
lean_object* v_a_1083_; lean_object* v___x_1085_; uint8_t v_isShared_1086_; uint8_t v_isSharedCheck_1091_; 
lean_dec_ref(v___f_1080_);
v_a_1083_ = lean_ctor_get(v_x_1081_, 0);
v_isSharedCheck_1091_ = !lean_is_exclusive(v_x_1081_);
if (v_isSharedCheck_1091_ == 0)
{
v___x_1085_ = v_x_1081_;
v_isShared_1086_ = v_isSharedCheck_1091_;
goto v_resetjp_1084_;
}
else
{
lean_inc(v_a_1083_);
lean_dec(v_x_1081_);
v___x_1085_ = lean_box(0);
v_isShared_1086_ = v_isSharedCheck_1091_;
goto v_resetjp_1084_;
}
v_resetjp_1084_:
{
lean_object* v___x_1088_; 
if (v_isShared_1086_ == 0)
{
v___x_1088_ = v___x_1085_;
goto v_reusejp_1087_;
}
else
{
lean_object* v_reuseFailAlloc_1090_; 
v_reuseFailAlloc_1090_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1090_, 0, v_a_1083_);
v___x_1088_ = v_reuseFailAlloc_1090_;
goto v_reusejp_1087_;
}
v_reusejp_1087_:
{
lean_object* v___x_1089_; 
v___x_1089_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1089_, 0, v___x_1088_);
return v___x_1089_;
}
}
}
else
{
lean_object* v_a_1092_; lean_object* v___x_1094_; uint8_t v_isShared_1095_; uint8_t v_isSharedCheck_1104_; 
v_a_1092_ = lean_ctor_get(v_x_1081_, 0);
v_isSharedCheck_1104_ = !lean_is_exclusive(v_x_1081_);
if (v_isSharedCheck_1104_ == 0)
{
v___x_1094_ = v_x_1081_;
v_isShared_1095_ = v_isSharedCheck_1104_;
goto v_resetjp_1093_;
}
else
{
lean_inc(v_a_1092_);
lean_dec(v_x_1081_);
v___x_1094_ = lean_box(0);
v_isShared_1095_ = v_isSharedCheck_1104_;
goto v_resetjp_1093_;
}
v_resetjp_1093_:
{
lean_object* v___x_1096_; uint8_t v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1100_; 
v___x_1096_ = lean_unsigned_to_nat(0u);
v___x_1097_ = 0;
v___x_1098_ = l_Std_CancellationContext_fork(v_a_1092_);
if (v_isShared_1095_ == 0)
{
lean_ctor_set(v___x_1094_, 0, v___x_1098_);
v___x_1100_ = v___x_1094_;
goto v_reusejp_1099_;
}
else
{
lean_object* v_reuseFailAlloc_1103_; 
v_reuseFailAlloc_1103_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1103_, 0, v___x_1098_);
v___x_1100_ = v_reuseFailAlloc_1103_;
goto v_reusejp_1099_;
}
v_reusejp_1099_:
{
lean_object* v___x_1101_; lean_object* v___x_1102_; 
v___x_1101_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1101_, 0, v___x_1100_);
v___x_1102_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1096_, v___x_1097_, v___x_1101_, v___f_1080_);
return v___x_1102_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__9___boxed(lean_object* v___f_1105_, lean_object* v_x_1106_, lean_object* v___y_1107_){
_start:
{
lean_object* v_res_1108_; 
v_res_1108_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__9(v___f_1105_, v_x_1106_);
return v_res_1108_;
}
}
static lean_object* _init_l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__2(void){
_start:
{
lean_object* v___x_1111_; 
v___x_1111_ = l_Std_Async_EAsync_instMonad___redArg();
return v___x_1111_;
}
}
static lean_object* _init_l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__3(void){
_start:
{
lean_object* v___x_1112_; lean_object* v___x_1113_; 
v___x_1112_ = lean_obj_once(&l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__2, &l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__2_once, _init_l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__2);
v___x_1113_ = l_ReaderT_instMonad___redArg(v___x_1112_);
return v___x_1113_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg(lean_object* v_xs_1114_, lean_object* v_prio_1115_, lean_object* v_a_1116_){
_start:
{
lean_object* v___f_1118_; lean_object* v___f_1119_; lean_object* v___f_1120_; lean_object* v___f_1121_; lean_object* v___x_1122_; lean_object* v___f_1123_; lean_object* v___f_1124_; lean_object* v___x_1125_; uint8_t v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; 
v___f_1118_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__0));
v___f_1119_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__1));
v___f_1120_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_1121_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___x_1122_ = lean_obj_once(&l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__3, &l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__3_once, _init_l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__3);
lean_inc_ref_n(v_a_1116_, 2);
v___f_1123_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__8___boxed), 10, 8);
lean_closure_set(v___f_1123_, 0, v___f_1121_);
lean_closure_set(v___f_1123_, 1, v_prio_1115_);
lean_closure_set(v___f_1123_, 2, v___f_1120_);
lean_closure_set(v___f_1123_, 3, v___f_1118_);
lean_closure_set(v___f_1123_, 4, v___x_1122_);
lean_closure_set(v___f_1123_, 5, v___f_1119_);
lean_closure_set(v___f_1123_, 6, v_a_1116_);
lean_closure_set(v___f_1123_, 7, v_xs_1114_);
v___f_1124_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__9___boxed), 3, 1);
lean_closure_set(v___f_1124_, 0, v___f_1123_);
v___x_1125_ = lean_unsigned_to_nat(0u);
v___x_1126_ = 0;
v___x_1127_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1127_, 0, v_a_1116_);
v___x_1128_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1128_, 0, v___x_1127_);
v___x_1129_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1125_, v___x_1126_, v___x_1128_, v___f_1124_);
return v___x_1129_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___boxed(lean_object* v_xs_1130_, lean_object* v_prio_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_){
_start:
{
lean_object* v_res_1134_; 
v_res_1134_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg(v_xs_1130_, v_prio_1131_, v_a_1132_);
lean_dec_ref(v_a_1132_);
return v_res_1134_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll(lean_object* v_00_u03b1_1135_, lean_object* v_xs_1136_, lean_object* v_prio_1137_, lean_object* v_a_1138_){
_start:
{
lean_object* v___f_1140_; lean_object* v___f_1141_; lean_object* v___f_1142_; lean_object* v___f_1143_; lean_object* v___x_1144_; lean_object* v___f_1145_; lean_object* v___f_1146_; lean_object* v___x_1147_; uint8_t v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; 
v___f_1140_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__0));
v___f_1141_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__1));
v___f_1142_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_1143_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___x_1144_ = lean_obj_once(&l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__3, &l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__3_once, _init_l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__3);
lean_inc_ref_n(v_a_1138_, 2);
v___f_1145_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__8___boxed), 10, 8);
lean_closure_set(v___f_1145_, 0, v___f_1143_);
lean_closure_set(v___f_1145_, 1, v_prio_1137_);
lean_closure_set(v___f_1145_, 2, v___f_1142_);
lean_closure_set(v___f_1145_, 3, v___f_1140_);
lean_closure_set(v___f_1145_, 4, v___x_1144_);
lean_closure_set(v___f_1145_, 5, v___f_1141_);
lean_closure_set(v___f_1145_, 6, v_a_1138_);
lean_closure_set(v___f_1145_, 7, v_xs_1136_);
v___f_1146_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__9___boxed), 3, 1);
lean_closure_set(v___f_1146_, 0, v___f_1145_);
v___x_1147_ = lean_unsigned_to_nat(0u);
v___x_1148_ = 0;
v___x_1149_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1149_, 0, v_a_1138_);
v___x_1150_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1150_, 0, v___x_1149_);
v___x_1151_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1147_, v___x_1148_, v___x_1150_, v___f_1146_);
return v___x_1151_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___boxed(lean_object* v_00_u03b1_1152_, lean_object* v_xs_1153_, lean_object* v_prio_1154_, lean_object* v_a_1155_, lean_object* v_a_1156_){
_start:
{
lean_object* v_res_1157_; 
v_res_1157_ = l_Std_Async_ContextAsync_concurrentlyAll(v_00_u03b1_1152_, v_xs_1153_, v_prio_1154_, v_a_1155_);
lean_dec_ref(v_a_1155_);
return v_res_1157_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg___lam__1(lean_object* v_action_1158_, lean_object* v_a_1159_){
_start:
{
lean_object* v___x_1161_; 
v___x_1161_ = lean_apply_2(v_action_1158_, v_a_1159_, lean_box(0));
return v___x_1161_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg___lam__1___boxed(lean_object* v_action_1162_, lean_object* v_a_1163_, lean_object* v___y_1164_){
_start:
{
lean_object* v_res_1165_; 
v_res_1165_ = l_Std_Async_ContextAsync_background___redArg___lam__1(v_action_1162_, v_a_1163_);
return v_res_1165_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg___lam__3(lean_object* v_action_1170_, lean_object* v___f_1171_, lean_object* v_prio_1172_, lean_object* v_x_1173_){
_start:
{
if (lean_ptr_tag(v_x_1173_) == 0)
{
lean_object* v_a_1175_; lean_object* v___x_1177_; uint8_t v_isShared_1178_; uint8_t v_isSharedCheck_1183_; 
lean_dec(v_prio_1172_);
lean_dec(v___f_1171_);
lean_dec_ref(v_action_1170_);
v_a_1175_ = lean_ctor_get(v_x_1173_, 0);
v_isSharedCheck_1183_ = !lean_is_exclusive(v_x_1173_);
if (v_isSharedCheck_1183_ == 0)
{
v___x_1177_ = v_x_1173_;
v_isShared_1178_ = v_isSharedCheck_1183_;
goto v_resetjp_1176_;
}
else
{
lean_inc(v_a_1175_);
lean_dec(v_x_1173_);
v___x_1177_ = lean_box(0);
v_isShared_1178_ = v_isSharedCheck_1183_;
goto v_resetjp_1176_;
}
v_resetjp_1176_:
{
lean_object* v___x_1180_; 
if (v_isShared_1178_ == 0)
{
v___x_1180_ = v___x_1177_;
goto v_reusejp_1179_;
}
else
{
lean_object* v_reuseFailAlloc_1182_; 
v_reuseFailAlloc_1182_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1182_, 0, v_a_1175_);
v___x_1180_ = v_reuseFailAlloc_1182_;
goto v_reusejp_1179_;
}
v_reusejp_1179_:
{
lean_object* v___x_1181_; 
v___x_1181_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1181_, 0, v___x_1180_);
return v___x_1181_;
}
}
}
else
{
lean_object* v_a_1184_; lean_object* v___f_1185_; lean_object* v___x_1186_; lean_object* v___f_1187_; lean_object* v___f_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; 
v_a_1184_ = lean_ctor_get(v_x_1173_, 0);
lean_inc_n(v_a_1184_, 2);
lean_dec_ref_known(v_x_1173_, 1);
v___f_1185_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_background___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_1185_, 0, v_action_1170_);
lean_closure_set(v___f_1185_, 1, v_a_1184_);
v___x_1186_ = lean_box(2);
v___f_1187_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_1187_, 0, v_a_1184_);
lean_closure_set(v___f_1187_, 1, v___x_1186_);
v___f_1188_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__5___boxed), 4, 3);
lean_closure_set(v___f_1188_, 0, v___f_1171_);
lean_closure_set(v___f_1188_, 1, v___f_1185_);
lean_closure_set(v___f_1188_, 2, v___f_1187_);
v___x_1189_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1189_, 0, lean_box(0));
lean_closure_set(v___x_1189_, 1, v___f_1188_);
v___x_1190_ = lean_io_as_task(v___x_1189_, v_prio_1172_);
lean_dec_ref(v___x_1190_);
v___x_1191_ = ((lean_object*)(l_Std_Async_ContextAsync_background___redArg___lam__3___closed__1));
return v___x_1191_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg___lam__3___boxed(lean_object* v_action_1192_, lean_object* v___f_1193_, lean_object* v_prio_1194_, lean_object* v_x_1195_, lean_object* v___y_1196_){
_start:
{
lean_object* v_res_1197_; 
v_res_1197_ = l_Std_Async_ContextAsync_background___redArg___lam__3(v_action_1192_, v___f_1193_, v_prio_1194_, v_x_1195_);
return v_res_1197_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg___lam__0(lean_object* v___f_1198_, lean_object* v_x_1199_){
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
lean_object* v_a_1210_; lean_object* v___x_1212_; uint8_t v_isShared_1213_; uint8_t v_isSharedCheck_1222_; 
v_a_1210_ = lean_ctor_get(v_x_1199_, 0);
v_isSharedCheck_1222_ = !lean_is_exclusive(v_x_1199_);
if (v_isSharedCheck_1222_ == 0)
{
v___x_1212_ = v_x_1199_;
v_isShared_1213_ = v_isSharedCheck_1222_;
goto v_resetjp_1211_;
}
else
{
lean_inc(v_a_1210_);
lean_dec(v_x_1199_);
v___x_1212_ = lean_box(0);
v_isShared_1213_ = v_isSharedCheck_1222_;
goto v_resetjp_1211_;
}
v_resetjp_1211_:
{
lean_object* v___x_1214_; uint8_t v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1218_; 
v___x_1214_ = lean_unsigned_to_nat(0u);
v___x_1215_ = 0;
v___x_1216_ = l_Std_CancellationContext_fork(v_a_1210_);
if (v_isShared_1213_ == 0)
{
lean_ctor_set(v___x_1212_, 0, v___x_1216_);
v___x_1218_ = v___x_1212_;
goto v_reusejp_1217_;
}
else
{
lean_object* v_reuseFailAlloc_1221_; 
v_reuseFailAlloc_1221_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1221_, 0, v___x_1216_);
v___x_1218_ = v_reuseFailAlloc_1221_;
goto v_reusejp_1217_;
}
v_reusejp_1217_:
{
lean_object* v___x_1219_; lean_object* v___x_1220_; 
v___x_1219_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1219_, 0, v___x_1218_);
v___x_1220_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1214_, v___x_1215_, v___x_1219_, v___f_1198_);
return v___x_1220_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg___lam__0___boxed(lean_object* v___f_1223_, lean_object* v_x_1224_, lean_object* v___y_1225_){
_start:
{
lean_object* v_res_1226_; 
v_res_1226_ = l_Std_Async_ContextAsync_background___redArg___lam__0(v___f_1223_, v_x_1224_);
return v_res_1226_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg(lean_object* v_action_1227_, lean_object* v_prio_1228_, lean_object* v_a_1229_){
_start:
{
lean_object* v___f_1231_; lean_object* v___f_1232_; lean_object* v___f_1233_; lean_object* v___x_1234_; uint8_t v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; 
v___f_1231_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___f_1232_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_background___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_1232_, 0, v_action_1227_);
lean_closure_set(v___f_1232_, 1, v___f_1231_);
lean_closure_set(v___f_1232_, 2, v_prio_1228_);
v___f_1233_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_background___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1233_, 0, v___f_1232_);
v___x_1234_ = lean_unsigned_to_nat(0u);
v___x_1235_ = 0;
lean_inc_ref(v_a_1229_);
v___x_1236_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1236_, 0, v_a_1229_);
v___x_1237_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1237_, 0, v___x_1236_);
v___x_1238_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1234_, v___x_1235_, v___x_1237_, v___f_1233_);
return v___x_1238_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg___boxed(lean_object* v_action_1239_, lean_object* v_prio_1240_, lean_object* v_a_1241_, lean_object* v_a_1242_){
_start:
{
lean_object* v_res_1243_; 
v_res_1243_ = l_Std_Async_ContextAsync_background___redArg(v_action_1239_, v_prio_1240_, v_a_1241_);
lean_dec_ref(v_a_1241_);
return v_res_1243_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background(lean_object* v_00_u03b1_1244_, lean_object* v_action_1245_, lean_object* v_prio_1246_, lean_object* v_a_1247_){
_start:
{
lean_object* v___f_1249_; lean_object* v___f_1250_; lean_object* v___f_1251_; lean_object* v___x_1252_; uint8_t v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; 
v___f_1249_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___f_1250_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_background___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_1250_, 0, v_action_1245_);
lean_closure_set(v___f_1250_, 1, v___f_1249_);
lean_closure_set(v___f_1250_, 2, v_prio_1246_);
v___f_1251_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_background___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1251_, 0, v___f_1250_);
v___x_1252_ = lean_unsigned_to_nat(0u);
v___x_1253_ = 0;
lean_inc_ref(v_a_1247_);
v___x_1254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1254_, 0, v_a_1247_);
v___x_1255_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1255_, 0, v___x_1254_);
v___x_1256_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1252_, v___x_1253_, v___x_1255_, v___f_1251_);
return v___x_1256_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___boxed(lean_object* v_00_u03b1_1257_, lean_object* v_action_1258_, lean_object* v_prio_1259_, lean_object* v_a_1260_, lean_object* v_a_1261_){
_start:
{
lean_object* v_res_1262_; 
v_res_1262_ = l_Std_Async_ContextAsync_background(v_00_u03b1_1257_, v_action_1258_, v_prio_1259_, v_a_1260_);
lean_dec_ref(v_a_1260_);
return v_res_1262_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_disown___redArg___lam__1(lean_object* v_action_1263_, lean_object* v_prio_1264_, lean_object* v_x_1265_){
_start:
{
if (lean_ptr_tag(v_x_1265_) == 0)
{
lean_object* v_a_1267_; lean_object* v___x_1269_; uint8_t v_isShared_1270_; uint8_t v_isSharedCheck_1275_; 
lean_dec(v_prio_1264_);
lean_dec_ref(v_action_1263_);
v_a_1267_ = lean_ctor_get(v_x_1265_, 0);
v_isSharedCheck_1275_ = !lean_is_exclusive(v_x_1265_);
if (v_isSharedCheck_1275_ == 0)
{
v___x_1269_ = v_x_1265_;
v_isShared_1270_ = v_isSharedCheck_1275_;
goto v_resetjp_1268_;
}
else
{
lean_inc(v_a_1267_);
lean_dec(v_x_1265_);
v___x_1269_ = lean_box(0);
v_isShared_1270_ = v_isSharedCheck_1275_;
goto v_resetjp_1268_;
}
v_resetjp_1268_:
{
lean_object* v___x_1272_; 
if (v_isShared_1270_ == 0)
{
v___x_1272_ = v___x_1269_;
goto v_reusejp_1271_;
}
else
{
lean_object* v_reuseFailAlloc_1274_; 
v_reuseFailAlloc_1274_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1274_, 0, v_a_1267_);
v___x_1272_ = v_reuseFailAlloc_1274_;
goto v_reusejp_1271_;
}
v_reusejp_1271_:
{
lean_object* v___x_1273_; 
v___x_1273_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1273_, 0, v___x_1272_);
return v___x_1273_;
}
}
}
else
{
lean_object* v_a_1276_; lean_object* v___f_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; 
v_a_1276_ = lean_ctor_get(v_x_1265_, 0);
lean_inc(v_a_1276_);
lean_dec_ref_known(v_x_1265_, 1);
v___f_1277_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_background___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_1277_, 0, v_action_1263_);
lean_closure_set(v___f_1277_, 1, v_a_1276_);
v___x_1278_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1278_, 0, lean_box(0));
lean_closure_set(v___x_1278_, 1, v___f_1277_);
v___x_1279_ = lean_io_as_task(v___x_1278_, v_prio_1264_);
lean_dec_ref(v___x_1279_);
v___x_1280_ = ((lean_object*)(l_Std_Async_ContextAsync_background___redArg___lam__3___closed__1));
return v___x_1280_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_disown___redArg___lam__1___boxed(lean_object* v_action_1281_, lean_object* v_prio_1282_, lean_object* v_x_1283_, lean_object* v___y_1284_){
_start:
{
lean_object* v_res_1285_; 
v_res_1285_ = l_Std_Async_ContextAsync_disown___redArg___lam__1(v_action_1281_, v_prio_1282_, v_x_1283_);
return v_res_1285_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_disown___redArg(lean_object* v_action_1286_, lean_object* v_prio_1287_){
_start:
{
lean_object* v___f_1289_; lean_object* v___x_1290_; uint8_t v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; 
v___f_1289_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_disown___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1289_, 0, v_action_1286_);
lean_closure_set(v___f_1289_, 1, v_prio_1287_);
v___x_1290_ = lean_unsigned_to_nat(0u);
v___x_1291_ = 0;
v___x_1292_ = l_Std_CancellationContext_new();
v___x_1293_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1293_, 0, v___x_1292_);
v___x_1294_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1294_, 0, v___x_1293_);
v___x_1295_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1290_, v___x_1291_, v___x_1294_, v___f_1289_);
return v___x_1295_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_disown___redArg___boxed(lean_object* v_action_1296_, lean_object* v_prio_1297_, lean_object* v_a_1298_){
_start:
{
lean_object* v_res_1299_; 
v_res_1299_ = l_Std_Async_ContextAsync_disown___redArg(v_action_1296_, v_prio_1297_);
return v_res_1299_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_disown(lean_object* v_00_u03b1_1300_, lean_object* v_action_1301_, lean_object* v_prio_1302_, lean_object* v_a_1303_){
_start:
{
lean_object* v___f_1305_; lean_object* v___x_1306_; uint8_t v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; 
v___f_1305_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_disown___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1305_, 0, v_action_1301_);
lean_closure_set(v___f_1305_, 1, v_prio_1302_);
v___x_1306_ = lean_unsigned_to_nat(0u);
v___x_1307_ = 0;
v___x_1308_ = l_Std_CancellationContext_new();
v___x_1309_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1309_, 0, v___x_1308_);
v___x_1310_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1310_, 0, v___x_1309_);
v___x_1311_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1306_, v___x_1307_, v___x_1310_, v___f_1305_);
return v___x_1311_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_disown___boxed(lean_object* v_00_u03b1_1312_, lean_object* v_action_1313_, lean_object* v_prio_1314_, lean_object* v_a_1315_, lean_object* v_a_1316_){
_start:
{
lean_object* v_res_1317_; 
v_res_1317_ = l_Std_Async_ContextAsync_disown(v_00_u03b1_1312_, v_action_1313_, v_prio_1314_, v_a_1315_);
lean_dec_ref(v_a_1315_);
return v_res_1317_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__2(lean_object* v_x_1318_){
_start:
{
if (lean_ptr_tag(v_x_1318_) == 0)
{
lean_object* v_a_1320_; lean_object* v___x_1322_; uint8_t v_isShared_1323_; uint8_t v_isSharedCheck_1328_; 
v_a_1320_ = lean_ctor_get(v_x_1318_, 0);
v_isSharedCheck_1328_ = !lean_is_exclusive(v_x_1318_);
if (v_isSharedCheck_1328_ == 0)
{
v___x_1322_ = v_x_1318_;
v_isShared_1323_ = v_isSharedCheck_1328_;
goto v_resetjp_1321_;
}
else
{
lean_inc(v_a_1320_);
lean_dec(v_x_1318_);
v___x_1322_ = lean_box(0);
v_isShared_1323_ = v_isSharedCheck_1328_;
goto v_resetjp_1321_;
}
v_resetjp_1321_:
{
lean_object* v___x_1325_; 
if (v_isShared_1323_ == 0)
{
v___x_1325_ = v___x_1322_;
goto v_reusejp_1324_;
}
else
{
lean_object* v_reuseFailAlloc_1327_; 
v_reuseFailAlloc_1327_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1327_, 0, v_a_1320_);
v___x_1325_ = v_reuseFailAlloc_1327_;
goto v_reusejp_1324_;
}
v_reusejp_1324_:
{
lean_object* v___x_1326_; 
v___x_1326_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1326_, 0, v___x_1325_);
return v___x_1326_;
}
}
}
else
{
lean_object* v_a_1329_; lean_object* v___x_1330_; 
v_a_1329_ = lean_ctor_get(v_x_1318_, 0);
lean_inc(v_a_1329_);
lean_dec_ref_known(v_x_1318_, 1);
v___x_1330_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1330_, 0, v_a_1329_);
return v___x_1330_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__2___boxed(lean_object* v_x_1331_, lean_object* v___y_1332_){
_start:
{
lean_object* v_res_1333_; 
v_res_1333_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__2(v_x_1331_);
return v_res_1333_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__0(lean_object* v_a_1334_){
_start:
{
lean_object* v___x_1335_; 
v___x_1335_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1335_, 0, v_a_1334_);
return v___x_1335_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__1(lean_object* v_a_1336_, lean_object* v___f_1337_, lean_object* v___f_1338_, lean_object* v_____r_1339_, lean_object* v___y_1340_){
_start:
{
lean_object* v___x_1342_; uint8_t v___x_1343_; lean_object* v___x_1344_; uint8_t v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; 
v___x_1342_ = lean_unsigned_to_nat(0u);
v___x_1343_ = 0;
v___x_1344_ = l_IO_Promise_result_x21___redArg(v_a_1336_);
v___x_1345_ = 1;
v___x_1346_ = lean_task_map(v___f_1337_, v___x_1344_, v___x_1342_, v___x_1345_);
v___x_1347_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1347_, 0, v___x_1346_);
v___x_1348_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1342_, v___x_1343_, v___x_1347_, v___f_1338_);
return v___x_1348_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__1___boxed(lean_object* v_a_1349_, lean_object* v___f_1350_, lean_object* v___f_1351_, lean_object* v_____r_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_){
_start:
{
lean_object* v_res_1355_; 
v_res_1355_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__1(v_a_1349_, v___f_1350_, v___f_1351_, v_____r_1352_, v___y_1353_);
lean_dec_ref(v___y_1353_);
lean_dec(v_a_1349_);
return v_res_1355_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__3(lean_object* v___f_1356_, lean_object* v_a_1357_, lean_object* v_x_1358_){
_start:
{
if (lean_ptr_tag(v_x_1358_) == 0)
{
lean_object* v_a_1360_; lean_object* v___x_1362_; uint8_t v_isShared_1363_; uint8_t v_isSharedCheck_1368_; 
lean_dec_ref(v___f_1356_);
v_a_1360_ = lean_ctor_get(v_x_1358_, 0);
v_isSharedCheck_1368_ = !lean_is_exclusive(v_x_1358_);
if (v_isSharedCheck_1368_ == 0)
{
v___x_1362_ = v_x_1358_;
v_isShared_1363_ = v_isSharedCheck_1368_;
goto v_resetjp_1361_;
}
else
{
lean_inc(v_a_1360_);
lean_dec(v_x_1358_);
v___x_1362_ = lean_box(0);
v_isShared_1363_ = v_isSharedCheck_1368_;
goto v_resetjp_1361_;
}
v_resetjp_1361_:
{
lean_object* v___x_1365_; 
if (v_isShared_1363_ == 0)
{
v___x_1365_ = v___x_1362_;
goto v_reusejp_1364_;
}
else
{
lean_object* v_reuseFailAlloc_1367_; 
v_reuseFailAlloc_1367_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1367_, 0, v_a_1360_);
v___x_1365_ = v_reuseFailAlloc_1367_;
goto v_reusejp_1364_;
}
v_reusejp_1364_:
{
lean_object* v___x_1366_; 
v___x_1366_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1366_, 0, v___x_1365_);
return v___x_1366_;
}
}
}
else
{
lean_object* v_a_1369_; lean_object* v___x_1370_; 
v_a_1369_ = lean_ctor_get(v_x_1358_, 0);
lean_inc(v_a_1369_);
lean_dec_ref_known(v_x_1358_, 1);
lean_inc_ref(v_a_1357_);
v___x_1370_ = lean_apply_3(v___f_1356_, v_a_1369_, v_a_1357_, lean_box(0));
return v___x_1370_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__3___boxed(lean_object* v___f_1371_, lean_object* v_a_1372_, lean_object* v_x_1373_, lean_object* v___y_1374_){
_start:
{
lean_object* v_res_1375_; 
v_res_1375_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__3(v___f_1371_, v_a_1372_, v_x_1373_);
lean_dec_ref(v_a_1372_);
return v_res_1375_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__4(lean_object* v___f_1383_, lean_object* v_a_1384_, lean_object* v___f_1385_, lean_object* v_x_1386_){
_start:
{
if (lean_ptr_tag(v_x_1386_) == 0)
{
lean_object* v_a_1388_; lean_object* v___x_1390_; uint8_t v_isShared_1391_; uint8_t v_isSharedCheck_1396_; 
lean_dec_ref(v___f_1385_);
lean_dec_ref(v___f_1383_);
v_a_1388_ = lean_ctor_get(v_x_1386_, 0);
v_isSharedCheck_1396_ = !lean_is_exclusive(v_x_1386_);
if (v_isSharedCheck_1396_ == 0)
{
v___x_1390_ = v_x_1386_;
v_isShared_1391_ = v_isSharedCheck_1396_;
goto v_resetjp_1389_;
}
else
{
lean_inc(v_a_1388_);
lean_dec(v_x_1386_);
v___x_1390_ = lean_box(0);
v_isShared_1391_ = v_isSharedCheck_1396_;
goto v_resetjp_1389_;
}
v_resetjp_1389_:
{
lean_object* v___x_1393_; 
if (v_isShared_1391_ == 0)
{
v___x_1393_ = v___x_1390_;
goto v_reusejp_1392_;
}
else
{
lean_object* v_reuseFailAlloc_1395_; 
v_reuseFailAlloc_1395_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1395_, 0, v_a_1388_);
v___x_1393_ = v_reuseFailAlloc_1395_;
goto v_reusejp_1392_;
}
v_reusejp_1392_:
{
lean_object* v___x_1394_; 
v___x_1394_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1394_, 0, v___x_1393_);
return v___x_1394_;
}
}
}
else
{
lean_object* v_a_1397_; uint8_t v___x_1398_; 
v_a_1397_ = lean_ctor_get(v_x_1386_, 0);
lean_inc(v_a_1397_);
lean_dec_ref_known(v_x_1386_, 1);
v___x_1398_ = lean_unbox(v_a_1397_);
lean_dec(v_a_1397_);
if (v___x_1398_ == 0)
{
lean_object* v___x_1399_; lean_object* v___x_1400_; 
lean_dec_ref(v___f_1385_);
v___x_1399_ = lean_box(0);
lean_inc_ref(v_a_1384_);
v___x_1400_ = lean_apply_3(v___f_1383_, v___x_1399_, v_a_1384_, lean_box(0));
return v___x_1400_;
}
else
{
lean_object* v___x_1401_; uint8_t v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; 
lean_dec_ref(v___f_1383_);
v___x_1401_ = lean_unsigned_to_nat(0u);
v___x_1402_ = 0;
v___x_1403_ = ((lean_object*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__4___closed__3));
v___x_1404_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1401_, v___x_1402_, v___x_1403_, v___f_1385_);
return v___x_1404_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__4___boxed(lean_object* v___f_1405_, lean_object* v_a_1406_, lean_object* v___f_1407_, lean_object* v_x_1408_, lean_object* v___y_1409_){
_start:
{
lean_object* v_res_1410_; 
v_res_1410_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__4(v___f_1405_, v_a_1406_, v___f_1407_, v_x_1408_);
lean_dec_ref(v_a_1406_);
return v_res_1410_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__5(lean_object* v_a_1411_, lean_object* v_x_1412_){
_start:
{
if (lean_ptr_tag(v_x_1412_) == 0)
{
lean_object* v_a_1414_; lean_object* v___x_1416_; uint8_t v_isShared_1417_; uint8_t v_isSharedCheck_1422_; 
v_a_1414_ = lean_ctor_get(v_x_1412_, 0);
v_isSharedCheck_1422_ = !lean_is_exclusive(v_x_1412_);
if (v_isSharedCheck_1422_ == 0)
{
v___x_1416_ = v_x_1412_;
v_isShared_1417_ = v_isSharedCheck_1422_;
goto v_resetjp_1415_;
}
else
{
lean_inc(v_a_1414_);
lean_dec(v_x_1412_);
v___x_1416_ = lean_box(0);
v_isShared_1417_ = v_isSharedCheck_1422_;
goto v_resetjp_1415_;
}
v_resetjp_1415_:
{
lean_object* v___x_1419_; 
if (v_isShared_1417_ == 0)
{
v___x_1419_ = v___x_1416_;
goto v_reusejp_1418_;
}
else
{
lean_object* v_reuseFailAlloc_1421_; 
v_reuseFailAlloc_1421_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1421_, 0, v_a_1414_);
v___x_1419_ = v_reuseFailAlloc_1421_;
goto v_reusejp_1418_;
}
v_reusejp_1418_:
{
lean_object* v___x_1420_; 
v___x_1420_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1420_, 0, v___x_1419_);
return v___x_1420_;
}
}
}
else
{
lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; 
v___x_1423_ = lean_io_promise_resolve(v_x_1412_, v_a_1411_);
v___x_1424_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1424_, 0, v___x_1423_);
v___x_1425_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1425_, 0, v___x_1424_);
return v___x_1425_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__5___boxed(lean_object* v_a_1426_, lean_object* v_x_1427_, lean_object* v___y_1428_){
_start:
{
lean_object* v_res_1429_; 
v_res_1429_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__5(v_a_1426_, v_x_1427_);
lean_dec(v_a_1426_);
return v_res_1429_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__6(lean_object* v_a_1430_, lean_object* v_x_1431_){
_start:
{
if (lean_ptr_tag(v_x_1431_) == 0)
{
lean_object* v_a_1433_; lean_object* v___x_1435_; uint8_t v_isShared_1436_; uint8_t v_isSharedCheck_1442_; 
v_a_1433_ = lean_ctor_get(v_x_1431_, 0);
v_isSharedCheck_1442_ = !lean_is_exclusive(v_x_1431_);
if (v_isSharedCheck_1442_ == 0)
{
v___x_1435_ = v_x_1431_;
v_isShared_1436_ = v_isSharedCheck_1442_;
goto v_resetjp_1434_;
}
else
{
lean_inc(v_a_1433_);
lean_dec(v_x_1431_);
v___x_1435_ = lean_box(0);
v_isShared_1436_ = v_isSharedCheck_1442_;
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
lean_object* v_reuseFailAlloc_1441_; 
v_reuseFailAlloc_1441_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1441_, 0, v_a_1433_);
v___x_1438_ = v_reuseFailAlloc_1441_;
goto v_reusejp_1437_;
}
v_reusejp_1437_:
{
lean_object* v___x_1439_; lean_object* v___x_1440_; 
v___x_1439_ = lean_io_promise_resolve(v___x_1438_, v_a_1430_);
v___x_1440_ = ((lean_object*)(l_Std_Async_ContextAsync_background___redArg___lam__3___closed__1));
return v___x_1440_;
}
}
}
else
{
lean_object* v___x_1443_; 
v___x_1443_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1443_, 0, v_x_1431_);
return v___x_1443_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__6___boxed(lean_object* v_a_1444_, lean_object* v_x_1445_, lean_object* v___y_1446_){
_start:
{
lean_object* v_res_1447_; 
v_res_1447_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__6(v_a_1444_, v_x_1445_);
lean_dec(v_a_1444_);
return v_res_1447_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__7(lean_object* v_a_1448_, lean_object* v___f_1449_, lean_object* v___f_1450_){
_start:
{
lean_object* v___x_1452_; uint8_t v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; 
v___x_1452_ = lean_unsigned_to_nat(0u);
v___x_1453_ = 0;
v___x_1454_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1454_, 0, v_a_1448_);
v___x_1455_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1452_, v___x_1453_, v___x_1454_, v___f_1449_);
v___x_1456_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1452_, v___x_1453_, v___x_1455_, v___f_1450_);
return v___x_1456_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__7___boxed(lean_object* v_a_1457_, lean_object* v___f_1458_, lean_object* v___f_1459_, lean_object* v___y_1460_){
_start:
{
lean_object* v_res_1461_; 
v_res_1461_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__7(v_a_1457_, v___f_1458_, v___f_1459_);
return v_res_1461_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__8(lean_object* v___f_1462_, lean_object* v___f_1463_, lean_object* v_prio_1464_, lean_object* v_x_1465_){
_start:
{
if (lean_ptr_tag(v_x_1465_) == 0)
{
lean_object* v_a_1467_; lean_object* v___x_1469_; uint8_t v_isShared_1470_; uint8_t v_isSharedCheck_1475_; 
lean_dec(v_prio_1464_);
lean_dec_ref(v___f_1463_);
lean_dec_ref(v___f_1462_);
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
lean_object* v_a_1476_; lean_object* v___f_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; 
v_a_1476_ = lean_ctor_get(v_x_1465_, 0);
lean_inc(v_a_1476_);
lean_dec_ref_known(v_x_1465_, 1);
v___f_1477_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__7___boxed), 4, 3);
lean_closure_set(v___f_1477_, 0, v_a_1476_);
lean_closure_set(v___f_1477_, 1, v___f_1462_);
lean_closure_set(v___f_1477_, 2, v___f_1463_);
v___x_1478_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1478_, 0, lean_box(0));
lean_closure_set(v___x_1478_, 1, v___f_1477_);
v___x_1479_ = lean_io_as_task(v___x_1478_, v_prio_1464_);
lean_dec_ref(v___x_1479_);
v___x_1480_ = ((lean_object*)(l_Std_Async_ContextAsync_background___redArg___lam__3___closed__1));
return v___x_1480_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__8___boxed(lean_object* v___f_1481_, lean_object* v___f_1482_, lean_object* v_prio_1483_, lean_object* v_x_1484_, lean_object* v___y_1485_){
_start:
{
lean_object* v_res_1486_; 
v_res_1486_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__8(v___f_1481_, v___f_1482_, v_prio_1483_, v_x_1484_);
return v_res_1486_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__9(lean_object* v_x_1487_, lean_object* v_a_1488_){
_start:
{
lean_object* v___x_1490_; 
v___x_1490_ = lean_apply_2(v_x_1487_, v_a_1488_, lean_box(0));
return v___x_1490_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__9___boxed(lean_object* v_x_1491_, lean_object* v_a_1492_, lean_object* v___y_1493_){
_start:
{
lean_object* v_res_1494_; 
v_res_1494_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__9(v_x_1491_, v_a_1492_);
return v_res_1494_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__10(lean_object* v_x_1495_, lean_object* v_prio_1496_, lean_object* v___f_1497_, lean_object* v___f_1498_, lean_object* v_x_1499_){
_start:
{
if (lean_ptr_tag(v_x_1499_) == 0)
{
lean_object* v_a_1501_; lean_object* v___x_1503_; uint8_t v_isShared_1504_; uint8_t v_isSharedCheck_1509_; 
lean_dec_ref(v___f_1498_);
lean_dec_ref(v___f_1497_);
lean_dec(v_prio_1496_);
lean_dec_ref(v_x_1495_);
v_a_1501_ = lean_ctor_get(v_x_1499_, 0);
v_isSharedCheck_1509_ = !lean_is_exclusive(v_x_1499_);
if (v_isSharedCheck_1509_ == 0)
{
v___x_1503_ = v_x_1499_;
v_isShared_1504_ = v_isSharedCheck_1509_;
goto v_resetjp_1502_;
}
else
{
lean_inc(v_a_1501_);
lean_dec(v_x_1499_);
v___x_1503_ = lean_box(0);
v_isShared_1504_ = v_isSharedCheck_1509_;
goto v_resetjp_1502_;
}
v_resetjp_1502_:
{
lean_object* v___x_1506_; 
if (v_isShared_1504_ == 0)
{
v___x_1506_ = v___x_1503_;
goto v_reusejp_1505_;
}
else
{
lean_object* v_reuseFailAlloc_1508_; 
v_reuseFailAlloc_1508_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1508_, 0, v_a_1501_);
v___x_1506_ = v_reuseFailAlloc_1508_;
goto v_reusejp_1505_;
}
v_reusejp_1505_:
{
lean_object* v___x_1507_; 
v___x_1507_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1507_, 0, v___x_1506_);
return v___x_1507_;
}
}
}
else
{
lean_object* v_a_1510_; lean_object* v___x_1512_; uint8_t v_isShared_1513_; uint8_t v_isSharedCheck_1526_; 
v_a_1510_ = lean_ctor_get(v_x_1499_, 0);
v_isSharedCheck_1526_ = !lean_is_exclusive(v_x_1499_);
if (v_isSharedCheck_1526_ == 0)
{
v___x_1512_ = v_x_1499_;
v_isShared_1513_ = v_isSharedCheck_1526_;
goto v_resetjp_1511_;
}
else
{
lean_inc(v_a_1510_);
lean_dec(v_x_1499_);
v___x_1512_ = lean_box(0);
v_isShared_1513_ = v_isSharedCheck_1526_;
goto v_resetjp_1511_;
}
v_resetjp_1511_:
{
lean_object* v___f_1514_; lean_object* v___x_1515_; uint8_t v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; uint8_t v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1522_; 
v___f_1514_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__9___boxed), 3, 2);
lean_closure_set(v___f_1514_, 0, v_x_1495_);
lean_closure_set(v___f_1514_, 1, v_a_1510_);
v___x_1515_ = lean_unsigned_to_nat(0u);
v___x_1516_ = 0;
v___x_1517_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1517_, 0, lean_box(0));
lean_closure_set(v___x_1517_, 1, v___f_1514_);
v___x_1518_ = lean_io_as_task(v___x_1517_, v_prio_1496_);
v___x_1519_ = 1;
v___x_1520_ = lean_task_bind(v___x_1518_, v___f_1497_, v___x_1515_, v___x_1519_);
if (v_isShared_1513_ == 0)
{
lean_ctor_set(v___x_1512_, 0, v___x_1520_);
v___x_1522_ = v___x_1512_;
goto v_reusejp_1521_;
}
else
{
lean_object* v_reuseFailAlloc_1525_; 
v_reuseFailAlloc_1525_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1525_, 0, v___x_1520_);
v___x_1522_ = v_reuseFailAlloc_1525_;
goto v_reusejp_1521_;
}
v_reusejp_1521_:
{
lean_object* v___x_1523_; lean_object* v___x_1524_; 
v___x_1523_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1523_, 0, v___x_1522_);
v___x_1524_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1515_, v___x_1516_, v___x_1523_, v___f_1498_);
return v___x_1524_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__10___boxed(lean_object* v_x_1527_, lean_object* v_prio_1528_, lean_object* v___f_1529_, lean_object* v___f_1530_, lean_object* v_x_1531_, lean_object* v___y_1532_){
_start:
{
lean_object* v_res_1533_; 
v_res_1533_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__10(v_x_1527_, v_prio_1528_, v___f_1529_, v___f_1530_, v_x_1531_);
return v_res_1533_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__11(lean_object* v_a_1534_, lean_object* v___f_1535_, lean_object* v_x_1536_){
_start:
{
if (lean_ptr_tag(v_x_1536_) == 0)
{
lean_object* v___x_1538_; 
lean_dec_ref(v___f_1535_);
lean_dec_ref(v_a_1534_);
v___x_1538_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1538_, 0, v_x_1536_);
return v___x_1538_;
}
else
{
lean_object* v___x_1540_; uint8_t v_isShared_1541_; uint8_t v_isSharedCheck_1550_; 
v_isSharedCheck_1550_ = !lean_is_exclusive(v_x_1536_);
if (v_isSharedCheck_1550_ == 0)
{
lean_object* v_unused_1551_; 
v_unused_1551_ = lean_ctor_get(v_x_1536_, 0);
lean_dec(v_unused_1551_);
v___x_1540_ = v_x_1536_;
v_isShared_1541_ = v_isSharedCheck_1550_;
goto v_resetjp_1539_;
}
else
{
lean_dec(v_x_1536_);
v___x_1540_ = lean_box(0);
v_isShared_1541_ = v_isSharedCheck_1550_;
goto v_resetjp_1539_;
}
v_resetjp_1539_:
{
lean_object* v___x_1542_; uint8_t v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1546_; 
v___x_1542_ = lean_unsigned_to_nat(0u);
v___x_1543_ = 0;
v___x_1544_ = l_Std_CancellationContext_fork(v_a_1534_);
if (v_isShared_1541_ == 0)
{
lean_ctor_set(v___x_1540_, 0, v___x_1544_);
v___x_1546_ = v___x_1540_;
goto v_reusejp_1545_;
}
else
{
lean_object* v_reuseFailAlloc_1549_; 
v_reuseFailAlloc_1549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1549_, 0, v___x_1544_);
v___x_1546_ = v_reuseFailAlloc_1549_;
goto v_reusejp_1545_;
}
v_reusejp_1545_:
{
lean_object* v___x_1547_; lean_object* v___x_1548_; 
v___x_1547_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1547_, 0, v___x_1546_);
v___x_1548_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1542_, v___x_1543_, v___x_1547_, v___f_1535_);
return v___x_1548_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__11___boxed(lean_object* v_a_1552_, lean_object* v___f_1553_, lean_object* v_x_1554_, lean_object* v___y_1555_){
_start:
{
lean_object* v_res_1556_; 
v_res_1556_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__11(v_a_1552_, v___f_1553_, v_x_1554_);
return v_res_1556_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__12(lean_object* v_prio_1557_, lean_object* v___f_1558_, lean_object* v___f_1559_, lean_object* v_a_1560_, lean_object* v_a_1561_, lean_object* v_x_1562_, lean_object* v___y_1563_){
_start:
{
lean_object* v___f_1565_; lean_object* v___f_1566_; uint8_t v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; 
v___f_1565_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__10___boxed), 6, 4);
lean_closure_set(v___f_1565_, 0, v_x_1562_);
lean_closure_set(v___f_1565_, 1, v_prio_1557_);
lean_closure_set(v___f_1565_, 2, v___f_1558_);
lean_closure_set(v___f_1565_, 3, v___f_1559_);
v___f_1566_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__11___boxed), 4, 2);
lean_closure_set(v___f_1566_, 0, v_a_1560_);
lean_closure_set(v___f_1566_, 1, v___f_1565_);
v___x_1567_ = 0;
v___x_1568_ = lean_unsigned_to_nat(0u);
v___x_1569_ = lean_box(v___x_1567_);
v___x_1570_ = lean_st_ref_swap(v_a_1561_, v___x_1569_);
lean_dec(v___x_1570_);
v___x_1571_ = ((lean_object*)(l_Std_Async_ContextAsync_background___redArg___lam__3___closed__1));
v___x_1572_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1568_, v___x_1567_, v___x_1571_, v___f_1566_);
return v___x_1572_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__12___boxed(lean_object* v_prio_1573_, lean_object* v___f_1574_, lean_object* v___f_1575_, lean_object* v_a_1576_, lean_object* v_a_1577_, lean_object* v_x_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_){
_start:
{
lean_object* v_res_1581_; 
v_res_1581_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__12(v_prio_1573_, v___f_1574_, v___f_1575_, v_a_1576_, v_a_1577_, v_x_1578_, v___y_1579_);
lean_dec_ref(v___y_1579_);
lean_dec(v_a_1577_);
return v_res_1581_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__13(lean_object* v_a_1582_, lean_object* v___f_1583_, lean_object* v_a_1584_){
_start:
{
lean_object* v___x_1586_; uint8_t v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; 
v___x_1586_ = lean_unsigned_to_nat(0u);
v___x_1587_ = 0;
v___x_1588_ = lean_st_ref_get(v_a_1582_);
v___x_1589_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1589_, 0, v___x_1588_);
v___x_1590_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1590_, 0, v___x_1589_);
v___x_1591_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1586_, v___x_1587_, v___x_1590_, v___f_1583_);
return v___x_1591_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__13___boxed(lean_object* v_a_1592_, lean_object* v___f_1593_, lean_object* v_a_1594_, lean_object* v___y_1595_){
_start:
{
lean_object* v_res_1596_; 
v_res_1596_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__13(v_a_1592_, v___f_1593_, v_a_1594_);
lean_dec(v_a_1592_);
return v_res_1596_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__15(lean_object* v_prio_1597_, lean_object* v___f_1598_, lean_object* v___f_1599_, lean_object* v_a_1600_, lean_object* v___f_1601_, lean_object* v___f_1602_, lean_object* v_inst_1603_, lean_object* v_xs_1604_, lean_object* v_a_1605_, lean_object* v_x_1606_){
_start:
{
if (lean_ptr_tag(v_x_1606_) == 0)
{
lean_object* v_a_1608_; lean_object* v___x_1610_; uint8_t v_isShared_1611_; uint8_t v_isSharedCheck_1616_; 
lean_dec(v_xs_1604_);
lean_dec_ref(v_inst_1603_);
lean_dec(v___f_1602_);
lean_dec_ref(v___f_1601_);
lean_dec_ref(v_a_1600_);
lean_dec_ref(v___f_1599_);
lean_dec_ref(v___f_1598_);
lean_dec(v_prio_1597_);
v_a_1608_ = lean_ctor_get(v_x_1606_, 0);
v_isSharedCheck_1616_ = !lean_is_exclusive(v_x_1606_);
if (v_isSharedCheck_1616_ == 0)
{
v___x_1610_ = v_x_1606_;
v_isShared_1611_ = v_isSharedCheck_1616_;
goto v_resetjp_1609_;
}
else
{
lean_inc(v_a_1608_);
lean_dec(v_x_1606_);
v___x_1610_ = lean_box(0);
v_isShared_1611_ = v_isSharedCheck_1616_;
goto v_resetjp_1609_;
}
v_resetjp_1609_:
{
lean_object* v___x_1613_; 
if (v_isShared_1611_ == 0)
{
v___x_1613_ = v___x_1610_;
goto v_reusejp_1612_;
}
else
{
lean_object* v_reuseFailAlloc_1615_; 
v_reuseFailAlloc_1615_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1615_, 0, v_a_1608_);
v___x_1613_ = v_reuseFailAlloc_1615_;
goto v_reusejp_1612_;
}
v_reusejp_1612_:
{
lean_object* v___x_1614_; 
v___x_1614_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1614_, 0, v___x_1613_);
return v___x_1614_;
}
}
}
else
{
lean_object* v_a_1617_; lean_object* v___f_1618_; lean_object* v___f_1619_; lean_object* v___x_1620_; lean_object* v___f_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; uint8_t v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___y_1629_; 
v_a_1617_ = lean_ctor_get(v_x_1606_, 0);
lean_inc_n(v_a_1617_, 2);
lean_dec_ref_known(v_x_1606_, 1);
lean_inc_ref(v_a_1600_);
v___f_1618_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__12___boxed), 8, 5);
lean_closure_set(v___f_1618_, 0, v_prio_1597_);
lean_closure_set(v___f_1618_, 1, v___f_1598_);
lean_closure_set(v___f_1618_, 2, v___f_1599_);
lean_closure_set(v___f_1618_, 3, v_a_1600_);
lean_closure_set(v___f_1618_, 4, v_a_1617_);
v___f_1619_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__13___boxed), 4, 2);
lean_closure_set(v___f_1619_, 0, v_a_1617_);
lean_closure_set(v___f_1619_, 1, v___f_1601_);
v___x_1620_ = lean_box(2);
v___f_1621_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_1621_, 0, v_a_1600_);
lean_closure_set(v___f_1621_, 1, v___x_1620_);
v___x_1622_ = lean_alloc_closure((void*)(l_Except_map), 5, 4);
lean_closure_set(v___x_1622_, 0, lean_box(0));
lean_closure_set(v___x_1622_, 1, lean_box(0));
lean_closure_set(v___x_1622_, 2, lean_box(0));
lean_closure_set(v___x_1622_, 3, v___f_1602_);
v___x_1623_ = lean_unsigned_to_nat(0u);
v___x_1624_ = 0;
lean_inc_ref(v_a_1605_);
v___x_1625_ = lean_apply_3(v_inst_1603_, v_xs_1604_, v___f_1618_, v_a_1605_);
v___x_1626_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_bind___boxed), 6, 5);
lean_closure_set(v___x_1626_, 0, lean_box(0));
lean_closure_set(v___x_1626_, 1, lean_box(0));
lean_closure_set(v___x_1626_, 2, lean_box(0));
lean_closure_set(v___x_1626_, 3, v___x_1625_);
lean_closure_set(v___x_1626_, 4, v___f_1619_);
v___x_1627_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___x_1626_, v___f_1621_, v___x_1623_, v___x_1624_);
if (lean_ptr_tag(v___x_1627_) == 0)
{
lean_object* v_a_1631_; 
lean_dec_ref(v___x_1622_);
v_a_1631_ = lean_ctor_get(v___x_1627_, 0);
lean_inc(v_a_1631_);
lean_dec_ref_known(v___x_1627_, 1);
if (lean_obj_tag(v_a_1631_) == 0)
{
lean_object* v_a_1632_; lean_object* v___x_1634_; uint8_t v_isShared_1635_; uint8_t v_isSharedCheck_1639_; 
v_a_1632_ = lean_ctor_get(v_a_1631_, 0);
v_isSharedCheck_1639_ = !lean_is_exclusive(v_a_1631_);
if (v_isSharedCheck_1639_ == 0)
{
v___x_1634_ = v_a_1631_;
v_isShared_1635_ = v_isSharedCheck_1639_;
goto v_resetjp_1633_;
}
else
{
lean_inc(v_a_1632_);
lean_dec(v_a_1631_);
v___x_1634_ = lean_box(0);
v_isShared_1635_ = v_isSharedCheck_1639_;
goto v_resetjp_1633_;
}
v_resetjp_1633_:
{
lean_object* v___x_1637_; 
if (v_isShared_1635_ == 0)
{
v___x_1637_ = v___x_1634_;
goto v_reusejp_1636_;
}
else
{
lean_object* v_reuseFailAlloc_1638_; 
v_reuseFailAlloc_1638_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1638_, 0, v_a_1632_);
v___x_1637_ = v_reuseFailAlloc_1638_;
goto v_reusejp_1636_;
}
v_reusejp_1636_:
{
v___y_1629_ = v___x_1637_;
goto v___jp_1628_;
}
}
}
else
{
lean_object* v_a_1640_; lean_object* v___x_1642_; uint8_t v_isShared_1643_; uint8_t v_isSharedCheck_1648_; 
v_a_1640_ = lean_ctor_get(v_a_1631_, 0);
v_isSharedCheck_1648_ = !lean_is_exclusive(v_a_1631_);
if (v_isSharedCheck_1648_ == 0)
{
v___x_1642_ = v_a_1631_;
v_isShared_1643_ = v_isSharedCheck_1648_;
goto v_resetjp_1641_;
}
else
{
lean_inc(v_a_1640_);
lean_dec(v_a_1631_);
v___x_1642_ = lean_box(0);
v_isShared_1643_ = v_isSharedCheck_1648_;
goto v_resetjp_1641_;
}
v_resetjp_1641_:
{
lean_object* v_fst_1644_; lean_object* v___x_1646_; 
v_fst_1644_ = lean_ctor_get(v_a_1640_, 0);
lean_inc(v_fst_1644_);
lean_dec(v_a_1640_);
if (v_isShared_1643_ == 0)
{
lean_ctor_set(v___x_1642_, 0, v_fst_1644_);
v___x_1646_ = v___x_1642_;
goto v_reusejp_1645_;
}
else
{
lean_object* v_reuseFailAlloc_1647_; 
v_reuseFailAlloc_1647_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1647_, 0, v_fst_1644_);
v___x_1646_ = v_reuseFailAlloc_1647_;
goto v_reusejp_1645_;
}
v_reusejp_1645_:
{
v___y_1629_ = v___x_1646_;
goto v___jp_1628_;
}
}
}
}
else
{
lean_object* v_a_1649_; lean_object* v___x_1651_; uint8_t v_isShared_1652_; uint8_t v_isSharedCheck_1657_; 
v_a_1649_ = lean_ctor_get(v___x_1627_, 0);
v_isSharedCheck_1657_ = !lean_is_exclusive(v___x_1627_);
if (v_isSharedCheck_1657_ == 0)
{
v___x_1651_ = v___x_1627_;
v_isShared_1652_ = v_isSharedCheck_1657_;
goto v_resetjp_1650_;
}
else
{
lean_inc(v_a_1649_);
lean_dec(v___x_1627_);
v___x_1651_ = lean_box(0);
v_isShared_1652_ = v_isSharedCheck_1657_;
goto v_resetjp_1650_;
}
v_resetjp_1650_:
{
lean_object* v___x_1653_; lean_object* v___x_1655_; 
v___x_1653_ = lean_task_map(v___x_1622_, v_a_1649_, v___x_1623_, v___x_1624_);
if (v_isShared_1652_ == 0)
{
lean_ctor_set(v___x_1651_, 0, v___x_1653_);
v___x_1655_ = v___x_1651_;
goto v_reusejp_1654_;
}
else
{
lean_object* v_reuseFailAlloc_1656_; 
v_reuseFailAlloc_1656_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1656_, 0, v___x_1653_);
v___x_1655_ = v_reuseFailAlloc_1656_;
goto v_reusejp_1654_;
}
v_reusejp_1654_:
{
return v___x_1655_;
}
}
}
v___jp_1628_:
{
lean_object* v___x_1630_; 
v___x_1630_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1630_, 0, v___y_1629_);
return v___x_1630_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__15___boxed(lean_object* v_prio_1658_, lean_object* v___f_1659_, lean_object* v___f_1660_, lean_object* v_a_1661_, lean_object* v___f_1662_, lean_object* v___f_1663_, lean_object* v_inst_1664_, lean_object* v_xs_1665_, lean_object* v_a_1666_, lean_object* v_x_1667_, lean_object* v___y_1668_){
_start:
{
lean_object* v_res_1669_; 
v_res_1669_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__15(v_prio_1658_, v___f_1659_, v___f_1660_, v_a_1661_, v___f_1662_, v___f_1663_, v_inst_1664_, v_xs_1665_, v_a_1666_, v_x_1667_);
lean_dec_ref(v_a_1666_);
return v_res_1669_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__14(lean_object* v___f_1670_, lean_object* v___f_1671_, lean_object* v_a_1672_, lean_object* v_prio_1673_, lean_object* v___f_1674_, lean_object* v_a_1675_, lean_object* v___f_1676_, lean_object* v_inst_1677_, lean_object* v_xs_1678_, lean_object* v_x_1679_){
_start:
{
if (lean_ptr_tag(v_x_1679_) == 0)
{
lean_object* v_a_1681_; lean_object* v___x_1683_; uint8_t v_isShared_1684_; uint8_t v_isSharedCheck_1689_; 
lean_dec(v_xs_1678_);
lean_dec_ref(v_inst_1677_);
lean_dec(v___f_1676_);
lean_dec_ref(v_a_1675_);
lean_dec_ref(v___f_1674_);
lean_dec(v_prio_1673_);
lean_dec_ref(v___f_1671_);
lean_dec_ref(v___f_1670_);
v_a_1681_ = lean_ctor_get(v_x_1679_, 0);
v_isSharedCheck_1689_ = !lean_is_exclusive(v_x_1679_);
if (v_isSharedCheck_1689_ == 0)
{
v___x_1683_ = v_x_1679_;
v_isShared_1684_ = v_isSharedCheck_1689_;
goto v_resetjp_1682_;
}
else
{
lean_inc(v_a_1681_);
lean_dec(v_x_1679_);
v___x_1683_ = lean_box(0);
v_isShared_1684_ = v_isSharedCheck_1689_;
goto v_resetjp_1682_;
}
v_resetjp_1682_:
{
lean_object* v___x_1686_; 
if (v_isShared_1684_ == 0)
{
v___x_1686_ = v___x_1683_;
goto v_reusejp_1685_;
}
else
{
lean_object* v_reuseFailAlloc_1688_; 
v_reuseFailAlloc_1688_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1688_, 0, v_a_1681_);
v___x_1686_ = v_reuseFailAlloc_1688_;
goto v_reusejp_1685_;
}
v_reusejp_1685_:
{
lean_object* v___x_1687_; 
v___x_1687_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1687_, 0, v___x_1686_);
return v___x_1687_;
}
}
}
else
{
lean_object* v_a_1690_; lean_object* v___x_1692_; uint8_t v_isShared_1693_; uint8_t v_isSharedCheck_1711_; 
v_a_1690_ = lean_ctor_get(v_x_1679_, 0);
v_isSharedCheck_1711_ = !lean_is_exclusive(v_x_1679_);
if (v_isSharedCheck_1711_ == 0)
{
v___x_1692_ = v_x_1679_;
v_isShared_1693_ = v_isSharedCheck_1711_;
goto v_resetjp_1691_;
}
else
{
lean_inc(v_a_1690_);
lean_dec(v_x_1679_);
v___x_1692_ = lean_box(0);
v_isShared_1693_ = v_isSharedCheck_1711_;
goto v_resetjp_1691_;
}
v_resetjp_1691_:
{
lean_object* v___f_1694_; lean_object* v___f_1695_; lean_object* v___f_1696_; lean_object* v___f_1697_; lean_object* v___f_1698_; lean_object* v___f_1699_; lean_object* v___f_1700_; uint8_t v___x_1701_; lean_object* v___x_1702_; uint8_t v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1707_; 
lean_inc_n(v_a_1690_, 2);
v___f_1694_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__1___boxed), 6, 3);
lean_closure_set(v___f_1694_, 0, v_a_1690_);
lean_closure_set(v___f_1694_, 1, v___f_1670_);
lean_closure_set(v___f_1694_, 2, v___f_1671_);
lean_inc_ref_n(v_a_1672_, 3);
lean_inc_ref(v___f_1694_);
v___f_1695_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__3___boxed), 4, 2);
lean_closure_set(v___f_1695_, 0, v___f_1694_);
lean_closure_set(v___f_1695_, 1, v_a_1672_);
v___f_1696_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__4___boxed), 5, 3);
lean_closure_set(v___f_1696_, 0, v___f_1694_);
lean_closure_set(v___f_1696_, 1, v_a_1672_);
lean_closure_set(v___f_1696_, 2, v___f_1695_);
v___f_1697_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__5___boxed), 3, 1);
lean_closure_set(v___f_1697_, 0, v_a_1690_);
v___f_1698_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__6___boxed), 3, 1);
lean_closure_set(v___f_1698_, 0, v_a_1690_);
lean_inc(v_prio_1673_);
v___f_1699_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__8___boxed), 5, 3);
lean_closure_set(v___f_1699_, 0, v___f_1697_);
lean_closure_set(v___f_1699_, 1, v___f_1698_);
lean_closure_set(v___f_1699_, 2, v_prio_1673_);
v___f_1700_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__15___boxed), 11, 9);
lean_closure_set(v___f_1700_, 0, v_prio_1673_);
lean_closure_set(v___f_1700_, 1, v___f_1674_);
lean_closure_set(v___f_1700_, 2, v___f_1699_);
lean_closure_set(v___f_1700_, 3, v_a_1675_);
lean_closure_set(v___f_1700_, 4, v___f_1696_);
lean_closure_set(v___f_1700_, 5, v___f_1676_);
lean_closure_set(v___f_1700_, 6, v_inst_1677_);
lean_closure_set(v___f_1700_, 7, v_xs_1678_);
lean_closure_set(v___f_1700_, 8, v_a_1672_);
v___x_1701_ = 1;
v___x_1702_ = lean_unsigned_to_nat(0u);
v___x_1703_ = 0;
v___x_1704_ = lean_box(v___x_1701_);
v___x_1705_ = lean_st_mk_ref(v___x_1704_);
if (v_isShared_1693_ == 0)
{
lean_ctor_set(v___x_1692_, 0, v___x_1705_);
v___x_1707_ = v___x_1692_;
goto v_reusejp_1706_;
}
else
{
lean_object* v_reuseFailAlloc_1710_; 
v_reuseFailAlloc_1710_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1710_, 0, v___x_1705_);
v___x_1707_ = v_reuseFailAlloc_1710_;
goto v_reusejp_1706_;
}
v_reusejp_1706_:
{
lean_object* v___x_1708_; lean_object* v___x_1709_; 
v___x_1708_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1708_, 0, v___x_1707_);
v___x_1709_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1702_, v___x_1703_, v___x_1708_, v___f_1700_);
return v___x_1709_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__14___boxed(lean_object* v___f_1712_, lean_object* v___f_1713_, lean_object* v_a_1714_, lean_object* v_prio_1715_, lean_object* v___f_1716_, lean_object* v_a_1717_, lean_object* v___f_1718_, lean_object* v_inst_1719_, lean_object* v_xs_1720_, lean_object* v_x_1721_, lean_object* v___y_1722_){
_start:
{
lean_object* v_res_1723_; 
v_res_1723_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__14(v___f_1712_, v___f_1713_, v_a_1714_, v_prio_1715_, v___f_1716_, v_a_1717_, v___f_1718_, v_inst_1719_, v_xs_1720_, v_x_1721_);
lean_dec_ref(v_a_1714_);
return v_res_1723_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__16(lean_object* v___f_1724_, lean_object* v___f_1725_, lean_object* v_a_1726_, lean_object* v_prio_1727_, lean_object* v___f_1728_, lean_object* v___f_1729_, lean_object* v_inst_1730_, lean_object* v_xs_1731_, lean_object* v_x_1732_){
_start:
{
if (lean_ptr_tag(v_x_1732_) == 0)
{
lean_object* v_a_1734_; lean_object* v___x_1736_; uint8_t v_isShared_1737_; uint8_t v_isSharedCheck_1742_; 
lean_dec(v_xs_1731_);
lean_dec_ref(v_inst_1730_);
lean_dec(v___f_1729_);
lean_dec_ref(v___f_1728_);
lean_dec(v_prio_1727_);
lean_dec_ref(v___f_1725_);
lean_dec_ref(v___f_1724_);
v_a_1734_ = lean_ctor_get(v_x_1732_, 0);
v_isSharedCheck_1742_ = !lean_is_exclusive(v_x_1732_);
if (v_isSharedCheck_1742_ == 0)
{
v___x_1736_ = v_x_1732_;
v_isShared_1737_ = v_isSharedCheck_1742_;
goto v_resetjp_1735_;
}
else
{
lean_inc(v_a_1734_);
lean_dec(v_x_1732_);
v___x_1736_ = lean_box(0);
v_isShared_1737_ = v_isSharedCheck_1742_;
goto v_resetjp_1735_;
}
v_resetjp_1735_:
{
lean_object* v___x_1739_; 
if (v_isShared_1737_ == 0)
{
v___x_1739_ = v___x_1736_;
goto v_reusejp_1738_;
}
else
{
lean_object* v_reuseFailAlloc_1741_; 
v_reuseFailAlloc_1741_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1741_, 0, v_a_1734_);
v___x_1739_ = v_reuseFailAlloc_1741_;
goto v_reusejp_1738_;
}
v_reusejp_1738_:
{
lean_object* v___x_1740_; 
v___x_1740_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1740_, 0, v___x_1739_);
return v___x_1740_;
}
}
}
else
{
lean_object* v_a_1743_; lean_object* v___x_1745_; uint8_t v_isShared_1746_; uint8_t v_isSharedCheck_1756_; 
v_a_1743_ = lean_ctor_get(v_x_1732_, 0);
v_isSharedCheck_1756_ = !lean_is_exclusive(v_x_1732_);
if (v_isSharedCheck_1756_ == 0)
{
v___x_1745_ = v_x_1732_;
v_isShared_1746_ = v_isSharedCheck_1756_;
goto v_resetjp_1744_;
}
else
{
lean_inc(v_a_1743_);
lean_dec(v_x_1732_);
v___x_1745_ = lean_box(0);
v_isShared_1746_ = v_isSharedCheck_1756_;
goto v_resetjp_1744_;
}
v_resetjp_1744_:
{
lean_object* v___f_1747_; lean_object* v___x_1748_; uint8_t v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1752_; 
lean_inc_ref(v_a_1726_);
v___f_1747_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__14___boxed), 11, 9);
lean_closure_set(v___f_1747_, 0, v___f_1724_);
lean_closure_set(v___f_1747_, 1, v___f_1725_);
lean_closure_set(v___f_1747_, 2, v_a_1726_);
lean_closure_set(v___f_1747_, 3, v_prio_1727_);
lean_closure_set(v___f_1747_, 4, v___f_1728_);
lean_closure_set(v___f_1747_, 5, v_a_1743_);
lean_closure_set(v___f_1747_, 6, v___f_1729_);
lean_closure_set(v___f_1747_, 7, v_inst_1730_);
lean_closure_set(v___f_1747_, 8, v_xs_1731_);
v___x_1748_ = lean_unsigned_to_nat(0u);
v___x_1749_ = 0;
v___x_1750_ = lean_io_promise_new();
if (v_isShared_1746_ == 0)
{
lean_ctor_set(v___x_1745_, 0, v___x_1750_);
v___x_1752_ = v___x_1745_;
goto v_reusejp_1751_;
}
else
{
lean_object* v_reuseFailAlloc_1755_; 
v_reuseFailAlloc_1755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1755_, 0, v___x_1750_);
v___x_1752_ = v_reuseFailAlloc_1755_;
goto v_reusejp_1751_;
}
v_reusejp_1751_:
{
lean_object* v___x_1753_; lean_object* v___x_1754_; 
v___x_1753_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1753_, 0, v___x_1752_);
v___x_1754_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1748_, v___x_1749_, v___x_1753_, v___f_1747_);
return v___x_1754_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__16___boxed(lean_object* v___f_1757_, lean_object* v___f_1758_, lean_object* v_a_1759_, lean_object* v_prio_1760_, lean_object* v___f_1761_, lean_object* v___f_1762_, lean_object* v_inst_1763_, lean_object* v_xs_1764_, lean_object* v_x_1765_, lean_object* v___y_1766_){
_start:
{
lean_object* v_res_1767_; 
v_res_1767_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__16(v___f_1757_, v___f_1758_, v_a_1759_, v_prio_1760_, v___f_1761_, v___f_1762_, v_inst_1763_, v_xs_1764_, v_x_1765_);
lean_dec_ref(v_a_1759_);
return v_res_1767_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__17(lean_object* v___f_1768_, lean_object* v_x_1769_){
_start:
{
if (lean_ptr_tag(v_x_1769_) == 0)
{
lean_object* v_a_1771_; lean_object* v___x_1773_; uint8_t v_isShared_1774_; uint8_t v_isSharedCheck_1779_; 
lean_dec_ref(v___f_1768_);
v_a_1771_ = lean_ctor_get(v_x_1769_, 0);
v_isSharedCheck_1779_ = !lean_is_exclusive(v_x_1769_);
if (v_isSharedCheck_1779_ == 0)
{
v___x_1773_ = v_x_1769_;
v_isShared_1774_ = v_isSharedCheck_1779_;
goto v_resetjp_1772_;
}
else
{
lean_inc(v_a_1771_);
lean_dec(v_x_1769_);
v___x_1773_ = lean_box(0);
v_isShared_1774_ = v_isSharedCheck_1779_;
goto v_resetjp_1772_;
}
v_resetjp_1772_:
{
lean_object* v___x_1776_; 
if (v_isShared_1774_ == 0)
{
v___x_1776_ = v___x_1773_;
goto v_reusejp_1775_;
}
else
{
lean_object* v_reuseFailAlloc_1778_; 
v_reuseFailAlloc_1778_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1778_, 0, v_a_1771_);
v___x_1776_ = v_reuseFailAlloc_1778_;
goto v_reusejp_1775_;
}
v_reusejp_1775_:
{
lean_object* v___x_1777_; 
v___x_1777_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1777_, 0, v___x_1776_);
return v___x_1777_;
}
}
}
else
{
lean_object* v_a_1780_; lean_object* v___x_1782_; uint8_t v_isShared_1783_; uint8_t v_isSharedCheck_1792_; 
v_a_1780_ = lean_ctor_get(v_x_1769_, 0);
v_isSharedCheck_1792_ = !lean_is_exclusive(v_x_1769_);
if (v_isSharedCheck_1792_ == 0)
{
v___x_1782_ = v_x_1769_;
v_isShared_1783_ = v_isSharedCheck_1792_;
goto v_resetjp_1781_;
}
else
{
lean_inc(v_a_1780_);
lean_dec(v_x_1769_);
v___x_1782_ = lean_box(0);
v_isShared_1783_ = v_isSharedCheck_1792_;
goto v_resetjp_1781_;
}
v_resetjp_1781_:
{
lean_object* v___x_1784_; uint8_t v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1788_; 
v___x_1784_ = lean_unsigned_to_nat(0u);
v___x_1785_ = 0;
v___x_1786_ = l_Std_CancellationContext_fork(v_a_1780_);
if (v_isShared_1783_ == 0)
{
lean_ctor_set(v___x_1782_, 0, v___x_1786_);
v___x_1788_ = v___x_1782_;
goto v_reusejp_1787_;
}
else
{
lean_object* v_reuseFailAlloc_1791_; 
v_reuseFailAlloc_1791_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1791_, 0, v___x_1786_);
v___x_1788_ = v_reuseFailAlloc_1791_;
goto v_reusejp_1787_;
}
v_reusejp_1787_:
{
lean_object* v___x_1789_; lean_object* v___x_1790_; 
v___x_1789_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1789_, 0, v___x_1788_);
v___x_1790_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1784_, v___x_1785_, v___x_1789_, v___f_1768_);
return v___x_1790_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__17___boxed(lean_object* v___f_1793_, lean_object* v_x_1794_, lean_object* v___y_1795_){
_start:
{
lean_object* v_res_1796_; 
v_res_1796_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__17(v___f_1793_, v_x_1794_);
return v_res_1796_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg(lean_object* v_inst_1799_, lean_object* v_xs_1800_, lean_object* v_prio_1801_, lean_object* v_a_1802_){
_start:
{
lean_object* v___f_1804_; lean_object* v___f_1805_; lean_object* v___f_1806_; lean_object* v___f_1807_; lean_object* v___f_1808_; lean_object* v___f_1809_; lean_object* v___x_1810_; uint8_t v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; 
v___f_1804_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_1805_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___f_1806_ = ((lean_object*)(l_Std_Async_ContextAsync_raceAll___redArg___closed__0));
v___f_1807_ = ((lean_object*)(l_Std_Async_ContextAsync_raceAll___redArg___closed__1));
lean_inc_ref_n(v_a_1802_, 2);
v___f_1808_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__16___boxed), 10, 8);
lean_closure_set(v___f_1808_, 0, v___f_1807_);
lean_closure_set(v___f_1808_, 1, v___f_1806_);
lean_closure_set(v___f_1808_, 2, v_a_1802_);
lean_closure_set(v___f_1808_, 3, v_prio_1801_);
lean_closure_set(v___f_1808_, 4, v___f_1804_);
lean_closure_set(v___f_1808_, 5, v___f_1805_);
lean_closure_set(v___f_1808_, 6, v_inst_1799_);
lean_closure_set(v___f_1808_, 7, v_xs_1800_);
v___f_1809_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__17___boxed), 3, 1);
lean_closure_set(v___f_1809_, 0, v___f_1808_);
v___x_1810_ = lean_unsigned_to_nat(0u);
v___x_1811_ = 0;
v___x_1812_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1812_, 0, v_a_1802_);
v___x_1813_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1813_, 0, v___x_1812_);
v___x_1814_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1810_, v___x_1811_, v___x_1813_, v___f_1809_);
return v___x_1814_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___boxed(lean_object* v_inst_1815_, lean_object* v_xs_1816_, lean_object* v_prio_1817_, lean_object* v_a_1818_, lean_object* v_a_1819_){
_start:
{
lean_object* v_res_1820_; 
v_res_1820_ = l_Std_Async_ContextAsync_raceAll___redArg(v_inst_1815_, v_xs_1816_, v_prio_1817_, v_a_1818_);
lean_dec_ref(v_a_1818_);
return v_res_1820_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll(lean_object* v_c_1821_, lean_object* v_00_u03b1_1822_, lean_object* v_inst_1823_, lean_object* v_xs_1824_, lean_object* v_prio_1825_, lean_object* v_a_1826_){
_start:
{
lean_object* v___x_1828_; 
v___x_1828_ = l_Std_Async_ContextAsync_raceAll___redArg(v_inst_1823_, v_xs_1824_, v_prio_1825_, v_a_1826_);
return v___x_1828_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___boxed(lean_object* v_c_1829_, lean_object* v_00_u03b1_1830_, lean_object* v_inst_1831_, lean_object* v_xs_1832_, lean_object* v_prio_1833_, lean_object* v_a_1834_, lean_object* v_a_1835_){
_start:
{
lean_object* v_res_1836_; 
v_res_1836_ = l_Std_Async_ContextAsync_raceAll(v_c_1829_, v_00_u03b1_1830_, v_inst_1831_, v_xs_1832_, v_prio_1833_, v_a_1834_);
lean_dec_ref(v_a_1834_);
return v_res_1836_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg___lam__3(lean_object* v___f_1837_, lean_object* v___x_1838_, lean_object* v___f_1839_){
_start:
{
lean_object* v___x_1841_; lean_object* v___x_1842_; uint8_t v___x_1843_; lean_object* v___x_1844_; lean_object* v___y_1846_; 
v___x_1841_ = lean_alloc_closure((void*)(l_Except_map), 5, 4);
lean_closure_set(v___x_1841_, 0, lean_box(0));
lean_closure_set(v___x_1841_, 1, lean_box(0));
lean_closure_set(v___x_1841_, 2, lean_box(0));
lean_closure_set(v___x_1841_, 3, v___f_1837_);
v___x_1842_ = lean_unsigned_to_nat(0u);
v___x_1843_ = 0;
v___x_1844_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___x_1838_, v___f_1839_, v___x_1842_, v___x_1843_);
if (lean_ptr_tag(v___x_1844_) == 0)
{
lean_object* v_a_1848_; 
lean_dec_ref(v___x_1841_);
v_a_1848_ = lean_ctor_get(v___x_1844_, 0);
lean_inc(v_a_1848_);
lean_dec_ref_known(v___x_1844_, 1);
if (lean_obj_tag(v_a_1848_) == 0)
{
lean_object* v_a_1849_; lean_object* v___x_1851_; uint8_t v_isShared_1852_; uint8_t v_isSharedCheck_1856_; 
v_a_1849_ = lean_ctor_get(v_a_1848_, 0);
v_isSharedCheck_1856_ = !lean_is_exclusive(v_a_1848_);
if (v_isSharedCheck_1856_ == 0)
{
v___x_1851_ = v_a_1848_;
v_isShared_1852_ = v_isSharedCheck_1856_;
goto v_resetjp_1850_;
}
else
{
lean_inc(v_a_1849_);
lean_dec(v_a_1848_);
v___x_1851_ = lean_box(0);
v_isShared_1852_ = v_isSharedCheck_1856_;
goto v_resetjp_1850_;
}
v_resetjp_1850_:
{
lean_object* v___x_1854_; 
if (v_isShared_1852_ == 0)
{
v___x_1854_ = v___x_1851_;
goto v_reusejp_1853_;
}
else
{
lean_object* v_reuseFailAlloc_1855_; 
v_reuseFailAlloc_1855_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1855_, 0, v_a_1849_);
v___x_1854_ = v_reuseFailAlloc_1855_;
goto v_reusejp_1853_;
}
v_reusejp_1853_:
{
v___y_1846_ = v___x_1854_;
goto v___jp_1845_;
}
}
}
else
{
lean_object* v_a_1857_; lean_object* v___x_1859_; uint8_t v_isShared_1860_; uint8_t v_isSharedCheck_1865_; 
v_a_1857_ = lean_ctor_get(v_a_1848_, 0);
v_isSharedCheck_1865_ = !lean_is_exclusive(v_a_1848_);
if (v_isSharedCheck_1865_ == 0)
{
v___x_1859_ = v_a_1848_;
v_isShared_1860_ = v_isSharedCheck_1865_;
goto v_resetjp_1858_;
}
else
{
lean_inc(v_a_1857_);
lean_dec(v_a_1848_);
v___x_1859_ = lean_box(0);
v_isShared_1860_ = v_isSharedCheck_1865_;
goto v_resetjp_1858_;
}
v_resetjp_1858_:
{
lean_object* v_fst_1861_; lean_object* v___x_1863_; 
v_fst_1861_ = lean_ctor_get(v_a_1857_, 0);
lean_inc(v_fst_1861_);
lean_dec(v_a_1857_);
if (v_isShared_1860_ == 0)
{
lean_ctor_set(v___x_1859_, 0, v_fst_1861_);
v___x_1863_ = v___x_1859_;
goto v_reusejp_1862_;
}
else
{
lean_object* v_reuseFailAlloc_1864_; 
v_reuseFailAlloc_1864_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1864_, 0, v_fst_1861_);
v___x_1863_ = v_reuseFailAlloc_1864_;
goto v_reusejp_1862_;
}
v_reusejp_1862_:
{
v___y_1846_ = v___x_1863_;
goto v___jp_1845_;
}
}
}
}
else
{
lean_object* v_a_1866_; lean_object* v___x_1868_; uint8_t v_isShared_1869_; uint8_t v_isSharedCheck_1874_; 
v_a_1866_ = lean_ctor_get(v___x_1844_, 0);
v_isSharedCheck_1874_ = !lean_is_exclusive(v___x_1844_);
if (v_isSharedCheck_1874_ == 0)
{
v___x_1868_ = v___x_1844_;
v_isShared_1869_ = v_isSharedCheck_1874_;
goto v_resetjp_1867_;
}
else
{
lean_inc(v_a_1866_);
lean_dec(v___x_1844_);
v___x_1868_ = lean_box(0);
v_isShared_1869_ = v_isSharedCheck_1874_;
goto v_resetjp_1867_;
}
v_resetjp_1867_:
{
lean_object* v___x_1870_; lean_object* v___x_1872_; 
v___x_1870_ = lean_task_map(v___x_1841_, v_a_1866_, v___x_1842_, v___x_1843_);
if (v_isShared_1869_ == 0)
{
lean_ctor_set(v___x_1868_, 0, v___x_1870_);
v___x_1872_ = v___x_1868_;
goto v_reusejp_1871_;
}
else
{
lean_object* v_reuseFailAlloc_1873_; 
v_reuseFailAlloc_1873_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1873_, 0, v___x_1870_);
v___x_1872_ = v_reuseFailAlloc_1873_;
goto v_reusejp_1871_;
}
v_reusejp_1871_:
{
return v___x_1872_;
}
}
}
v___jp_1845_:
{
lean_object* v___x_1847_; 
v___x_1847_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1847_, 0, v___y_1846_);
return v___x_1847_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg___lam__3___boxed(lean_object* v___f_1875_, lean_object* v___x_1876_, lean_object* v___f_1877_, lean_object* v___y_1878_){
_start:
{
lean_object* v_res_1879_; 
v_res_1879_ = l_Std_Async_ContextAsync_async___redArg___lam__3(v___f_1875_, v___x_1876_, v___f_1877_);
return v_res_1879_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg___lam__0(lean_object* v_x_1880_, lean_object* v___f_1881_, lean_object* v_prio_1882_, lean_object* v___f_1883_, lean_object* v_x_1884_){
_start:
{
if (lean_ptr_tag(v_x_1884_) == 0)
{
lean_object* v_a_1886_; lean_object* v___x_1888_; uint8_t v_isShared_1889_; uint8_t v_isSharedCheck_1894_; 
lean_dec_ref(v___f_1883_);
lean_dec(v_prio_1882_);
lean_dec(v___f_1881_);
lean_dec_ref(v_x_1880_);
v_a_1886_ = lean_ctor_get(v_x_1884_, 0);
v_isSharedCheck_1894_ = !lean_is_exclusive(v_x_1884_);
if (v_isSharedCheck_1894_ == 0)
{
v___x_1888_ = v_x_1884_;
v_isShared_1889_ = v_isSharedCheck_1894_;
goto v_resetjp_1887_;
}
else
{
lean_inc(v_a_1886_);
lean_dec(v_x_1884_);
v___x_1888_ = lean_box(0);
v_isShared_1889_ = v_isSharedCheck_1894_;
goto v_resetjp_1887_;
}
v_resetjp_1887_:
{
lean_object* v___x_1891_; 
if (v_isShared_1889_ == 0)
{
v___x_1891_ = v___x_1888_;
goto v_reusejp_1890_;
}
else
{
lean_object* v_reuseFailAlloc_1893_; 
v_reuseFailAlloc_1893_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1893_, 0, v_a_1886_);
v___x_1891_ = v_reuseFailAlloc_1893_;
goto v_reusejp_1890_;
}
v_reusejp_1890_:
{
lean_object* v___x_1892_; 
v___x_1892_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1892_, 0, v___x_1891_);
return v___x_1892_;
}
}
}
else
{
lean_object* v_a_1895_; lean_object* v___x_1897_; uint8_t v_isShared_1898_; uint8_t v_isSharedCheck_1912_; 
v_a_1895_ = lean_ctor_get(v_x_1884_, 0);
v_isSharedCheck_1912_ = !lean_is_exclusive(v_x_1884_);
if (v_isSharedCheck_1912_ == 0)
{
v___x_1897_ = v_x_1884_;
v_isShared_1898_ = v_isSharedCheck_1912_;
goto v_resetjp_1896_;
}
else
{
lean_inc(v_a_1895_);
lean_dec(v_x_1884_);
v___x_1897_ = lean_box(0);
v_isShared_1898_ = v_isSharedCheck_1912_;
goto v_resetjp_1896_;
}
v_resetjp_1896_:
{
lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___f_1901_; lean_object* v___f_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; uint8_t v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1909_; 
lean_inc(v_a_1895_);
v___x_1899_ = lean_apply_1(v_x_1880_, v_a_1895_);
v___x_1900_ = lean_box(2);
v___f_1901_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_run___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1901_, 0, v_a_1895_);
lean_closure_set(v___f_1901_, 1, v___x_1900_);
v___f_1902_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_async___redArg___lam__3___boxed), 4, 3);
lean_closure_set(v___f_1902_, 0, v___f_1881_);
lean_closure_set(v___f_1902_, 1, v___x_1899_);
lean_closure_set(v___f_1902_, 2, v___f_1901_);
v___x_1903_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1903_, 0, lean_box(0));
lean_closure_set(v___x_1903_, 1, v___f_1902_);
v___x_1904_ = lean_io_as_task(v___x_1903_, v_prio_1882_);
v___x_1905_ = lean_unsigned_to_nat(0u);
v___x_1906_ = 1;
v___x_1907_ = lean_task_bind(v___x_1904_, v___f_1883_, v___x_1905_, v___x_1906_);
if (v_isShared_1898_ == 0)
{
lean_ctor_set(v___x_1897_, 0, v___x_1907_);
v___x_1909_ = v___x_1897_;
goto v_reusejp_1908_;
}
else
{
lean_object* v_reuseFailAlloc_1911_; 
v_reuseFailAlloc_1911_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1911_, 0, v___x_1907_);
v___x_1909_ = v_reuseFailAlloc_1911_;
goto v_reusejp_1908_;
}
v_reusejp_1908_:
{
lean_object* v___x_1910_; 
v___x_1910_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1910_, 0, v___x_1909_);
return v___x_1910_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg___lam__0___boxed(lean_object* v_x_1913_, lean_object* v___f_1914_, lean_object* v_prio_1915_, lean_object* v___f_1916_, lean_object* v_x_1917_, lean_object* v___y_1918_){
_start:
{
lean_object* v_res_1919_; 
v_res_1919_ = l_Std_Async_ContextAsync_async___redArg___lam__0(v_x_1913_, v___f_1914_, v_prio_1915_, v___f_1916_, v_x_1917_);
return v_res_1919_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg(lean_object* v_x_1920_, lean_object* v_prio_1921_, lean_object* v_ctx_1922_){
_start:
{
lean_object* v___f_1924_; lean_object* v___f_1925_; lean_object* v___f_1926_; lean_object* v___x_1927_; uint8_t v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; 
v___f_1924_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___f_1925_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_1926_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_async___redArg___lam__0___boxed), 6, 4);
lean_closure_set(v___f_1926_, 0, v_x_1920_);
lean_closure_set(v___f_1926_, 1, v___f_1924_);
lean_closure_set(v___f_1926_, 2, v_prio_1921_);
lean_closure_set(v___f_1926_, 3, v___f_1925_);
v___x_1927_ = lean_unsigned_to_nat(0u);
v___x_1928_ = 0;
lean_inc_ref(v_ctx_1922_);
v___x_1929_ = l_Std_CancellationContext_fork(v_ctx_1922_);
v___x_1930_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1930_, 0, v___x_1929_);
v___x_1931_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1931_, 0, v___x_1930_);
v___x_1932_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1927_, v___x_1928_, v___x_1931_, v___f_1926_);
return v___x_1932_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg___boxed(lean_object* v_x_1933_, lean_object* v_prio_1934_, lean_object* v_ctx_1935_, lean_object* v_a_1936_){
_start:
{
lean_object* v_res_1937_; 
v_res_1937_ = l_Std_Async_ContextAsync_async___redArg(v_x_1933_, v_prio_1934_, v_ctx_1935_);
lean_dec_ref(v_ctx_1935_);
return v_res_1937_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async(lean_object* v_00_u03b1_1938_, lean_object* v_x_1939_, lean_object* v_prio_1940_, lean_object* v_ctx_1941_){
_start:
{
lean_object* v___f_1943_; lean_object* v___f_1944_; lean_object* v___f_1945_; lean_object* v___x_1946_; uint8_t v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; 
v___f_1943_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___f_1944_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_1945_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_async___redArg___lam__0___boxed), 6, 4);
lean_closure_set(v___f_1945_, 0, v_x_1939_);
lean_closure_set(v___f_1945_, 1, v___f_1943_);
lean_closure_set(v___f_1945_, 2, v_prio_1940_);
lean_closure_set(v___f_1945_, 3, v___f_1944_);
v___x_1946_ = lean_unsigned_to_nat(0u);
v___x_1947_ = 0;
lean_inc_ref(v_ctx_1941_);
v___x_1948_ = l_Std_CancellationContext_fork(v_ctx_1941_);
v___x_1949_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1949_, 0, v___x_1948_);
v___x_1950_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1950_, 0, v___x_1949_);
v___x_1951_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1946_, v___x_1947_, v___x_1950_, v___f_1945_);
return v___x_1951_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___boxed(lean_object* v_00_u03b1_1952_, lean_object* v_x_1953_, lean_object* v_prio_1954_, lean_object* v_ctx_1955_, lean_object* v_a_1956_){
_start:
{
lean_object* v_res_1957_; 
v_res_1957_ = l_Std_Async_ContextAsync_async(v_00_u03b1_1952_, v_x_1953_, v_prio_1954_, v_ctx_1955_);
lean_dec_ref(v_ctx_1955_);
return v_res_1957_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadAsyncAsyncTask___lam__5(lean_object* v___f_1958_, lean_object* v___f_1959_, lean_object* v_00_u03b1_1960_, lean_object* v_x_1961_, lean_object* v_prio_1962_, lean_object* v___y_1963_){
_start:
{
lean_object* v___f_1965_; lean_object* v___x_1966_; uint8_t v___x_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; 
v___f_1965_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_async___redArg___lam__0___boxed), 6, 4);
lean_closure_set(v___f_1965_, 0, v_x_1961_);
lean_closure_set(v___f_1965_, 1, v___f_1958_);
lean_closure_set(v___f_1965_, 2, v_prio_1962_);
lean_closure_set(v___f_1965_, 3, v___f_1959_);
v___x_1966_ = lean_unsigned_to_nat(0u);
v___x_1967_ = 0;
lean_inc_ref(v___y_1963_);
v___x_1968_ = l_Std_CancellationContext_fork(v___y_1963_);
v___x_1969_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1969_, 0, v___x_1968_);
v___x_1970_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1970_, 0, v___x_1969_);
v___x_1971_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1966_, v___x_1967_, v___x_1970_, v___f_1965_);
return v___x_1971_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadAsyncAsyncTask___lam__5___boxed(lean_object* v___f_1972_, lean_object* v___f_1973_, lean_object* v_00_u03b1_1974_, lean_object* v_x_1975_, lean_object* v_prio_1976_, lean_object* v___y_1977_, lean_object* v___y_1978_){
_start:
{
lean_object* v_res_1979_; 
v_res_1979_ = l_Std_Async_ContextAsync_instMonadAsyncAsyncTask___lam__5(v___f_1972_, v___f_1973_, v_00_u03b1_1974_, v_x_1975_, v_prio_1976_, v___y_1977_);
lean_dec_ref(v___y_1977_);
return v_res_1979_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instFunctor___lam__0(lean_object* v_00_u03b1_1984_, lean_object* v_00_u03b2_1985_, lean_object* v_f_1986_, lean_object* v_x_1987_, lean_object* v_ctx_1988_){
_start:
{
lean_object* v___x_1990_; lean_object* v___x_1991_; uint8_t v___x_1992_; lean_object* v___x_1993_; lean_object* v___y_1995_; 
lean_inc(v_f_1986_);
v___x_1990_ = lean_alloc_closure((void*)(l_Except_map), 5, 4);
lean_closure_set(v___x_1990_, 0, lean_box(0));
lean_closure_set(v___x_1990_, 1, lean_box(0));
lean_closure_set(v___x_1990_, 2, lean_box(0));
lean_closure_set(v___x_1990_, 3, v_f_1986_);
v___x_1991_ = lean_unsigned_to_nat(0u);
v___x_1992_ = 0;
v___x_1993_ = lean_apply_2(v_x_1987_, v_ctx_1988_, lean_box(0));
if (lean_ptr_tag(v___x_1993_) == 0)
{
lean_object* v_a_1997_; 
lean_dec_ref(v___x_1990_);
v_a_1997_ = lean_ctor_get(v___x_1993_, 0);
lean_inc(v_a_1997_);
lean_dec_ref_known(v___x_1993_, 1);
if (lean_obj_tag(v_a_1997_) == 0)
{
lean_object* v_a_1998_; lean_object* v___x_2000_; uint8_t v_isShared_2001_; uint8_t v_isSharedCheck_2005_; 
lean_dec(v_f_1986_);
v_a_1998_ = lean_ctor_get(v_a_1997_, 0);
v_isSharedCheck_2005_ = !lean_is_exclusive(v_a_1997_);
if (v_isSharedCheck_2005_ == 0)
{
v___x_2000_ = v_a_1997_;
v_isShared_2001_ = v_isSharedCheck_2005_;
goto v_resetjp_1999_;
}
else
{
lean_inc(v_a_1998_);
lean_dec(v_a_1997_);
v___x_2000_ = lean_box(0);
v_isShared_2001_ = v_isSharedCheck_2005_;
goto v_resetjp_1999_;
}
v_resetjp_1999_:
{
lean_object* v___x_2003_; 
if (v_isShared_2001_ == 0)
{
v___x_2003_ = v___x_2000_;
goto v_reusejp_2002_;
}
else
{
lean_object* v_reuseFailAlloc_2004_; 
v_reuseFailAlloc_2004_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2004_, 0, v_a_1998_);
v___x_2003_ = v_reuseFailAlloc_2004_;
goto v_reusejp_2002_;
}
v_reusejp_2002_:
{
v___y_1995_ = v___x_2003_;
goto v___jp_1994_;
}
}
}
else
{
lean_object* v_a_2006_; lean_object* v___x_2008_; uint8_t v_isShared_2009_; uint8_t v_isSharedCheck_2014_; 
v_a_2006_ = lean_ctor_get(v_a_1997_, 0);
v_isSharedCheck_2014_ = !lean_is_exclusive(v_a_1997_);
if (v_isSharedCheck_2014_ == 0)
{
v___x_2008_ = v_a_1997_;
v_isShared_2009_ = v_isSharedCheck_2014_;
goto v_resetjp_2007_;
}
else
{
lean_inc(v_a_2006_);
lean_dec(v_a_1997_);
v___x_2008_ = lean_box(0);
v_isShared_2009_ = v_isSharedCheck_2014_;
goto v_resetjp_2007_;
}
v_resetjp_2007_:
{
lean_object* v___x_2010_; lean_object* v___x_2012_; 
v___x_2010_ = lean_apply_1(v_f_1986_, v_a_2006_);
if (v_isShared_2009_ == 0)
{
lean_ctor_set(v___x_2008_, 0, v___x_2010_);
v___x_2012_ = v___x_2008_;
goto v_reusejp_2011_;
}
else
{
lean_object* v_reuseFailAlloc_2013_; 
v_reuseFailAlloc_2013_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2013_, 0, v___x_2010_);
v___x_2012_ = v_reuseFailAlloc_2013_;
goto v_reusejp_2011_;
}
v_reusejp_2011_:
{
v___y_1995_ = v___x_2012_;
goto v___jp_1994_;
}
}
}
}
else
{
lean_object* v_a_2015_; lean_object* v___x_2017_; uint8_t v_isShared_2018_; uint8_t v_isSharedCheck_2023_; 
lean_dec(v_f_1986_);
v_a_2015_ = lean_ctor_get(v___x_1993_, 0);
v_isSharedCheck_2023_ = !lean_is_exclusive(v___x_1993_);
if (v_isSharedCheck_2023_ == 0)
{
v___x_2017_ = v___x_1993_;
v_isShared_2018_ = v_isSharedCheck_2023_;
goto v_resetjp_2016_;
}
else
{
lean_inc(v_a_2015_);
lean_dec(v___x_1993_);
v___x_2017_ = lean_box(0);
v_isShared_2018_ = v_isSharedCheck_2023_;
goto v_resetjp_2016_;
}
v_resetjp_2016_:
{
lean_object* v___x_2019_; lean_object* v___x_2021_; 
v___x_2019_ = lean_task_map(v___x_1990_, v_a_2015_, v___x_1991_, v___x_1992_);
if (v_isShared_2018_ == 0)
{
lean_ctor_set(v___x_2017_, 0, v___x_2019_);
v___x_2021_ = v___x_2017_;
goto v_reusejp_2020_;
}
else
{
lean_object* v_reuseFailAlloc_2022_; 
v_reuseFailAlloc_2022_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2022_, 0, v___x_2019_);
v___x_2021_ = v_reuseFailAlloc_2022_;
goto v_reusejp_2020_;
}
v_reusejp_2020_:
{
return v___x_2021_;
}
}
}
v___jp_1994_:
{
lean_object* v___x_1996_; 
v___x_1996_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1996_, 0, v___y_1995_);
return v___x_1996_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instFunctor___lam__0___boxed(lean_object* v_00_u03b1_2024_, lean_object* v_00_u03b2_2025_, lean_object* v_f_2026_, lean_object* v_x_2027_, lean_object* v_ctx_2028_, lean_object* v___y_2029_){
_start:
{
lean_object* v_res_2030_; 
v_res_2030_ = l_Std_Async_ContextAsync_instFunctor___lam__0(v_00_u03b1_2024_, v_00_u03b2_2025_, v_f_2026_, v_x_2027_, v_ctx_2028_);
return v_res_2030_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instFunctor___lam__1(lean_object* v___f_2031_, lean_object* v_00_u03b1_2032_, lean_object* v_00_u03b2_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_){
_start:
{
lean_object* v___x_2038_; lean_object* v___x_2039_; 
v___x_2038_ = lean_alloc_closure((void*)(l_Function_const___boxed), 4, 3);
lean_closure_set(v___x_2038_, 0, lean_box(0));
lean_closure_set(v___x_2038_, 1, lean_box(0));
lean_closure_set(v___x_2038_, 2, v___y_2034_);
lean_inc_ref(v___y_2036_);
v___x_2039_ = lean_apply_6(v___f_2031_, lean_box(0), lean_box(0), v___x_2038_, v___y_2035_, v___y_2036_, lean_box(0));
return v___x_2039_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instFunctor___lam__1___boxed(lean_object* v___f_2040_, lean_object* v_00_u03b1_2041_, lean_object* v_00_u03b2_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_){
_start:
{
lean_object* v_res_2047_; 
v_res_2047_ = l_Std_Async_ContextAsync_instFunctor___lam__1(v___f_2040_, v_00_u03b1_2041_, v_00_u03b2_2042_, v___y_2043_, v___y_2044_, v___y_2045_);
lean_dec_ref(v___y_2045_);
return v_res_2047_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__0(lean_object* v_00_u03b1_2055_, lean_object* v_a_2056_, lean_object* v_x_2057_){
_start:
{
lean_object* v___x_2059_; lean_object* v___x_2060_; 
v___x_2059_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2059_, 0, v_a_2056_);
v___x_2060_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2060_, 0, v___x_2059_);
return v___x_2060_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__0___boxed(lean_object* v_00_u03b1_2061_, lean_object* v_a_2062_, lean_object* v_x_2063_, lean_object* v___y_2064_){
_start:
{
lean_object* v_res_2065_; 
v_res_2065_ = l_Std_Async_ContextAsync_instMonad___lam__0(v_00_u03b1_2061_, v_a_2062_, v_x_2063_);
lean_dec_ref(v_x_2063_);
return v_res_2065_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__1(lean_object* v_f_2066_, lean_object* v_ctx_2067_, lean_object* v_x_2068_){
_start:
{
if (lean_ptr_tag(v_x_2068_) == 0)
{
lean_object* v_a_2070_; lean_object* v___x_2072_; uint8_t v_isShared_2073_; uint8_t v_isSharedCheck_2078_; 
lean_dec_ref(v_ctx_2067_);
lean_dec_ref(v_f_2066_);
v_a_2070_ = lean_ctor_get(v_x_2068_, 0);
v_isSharedCheck_2078_ = !lean_is_exclusive(v_x_2068_);
if (v_isSharedCheck_2078_ == 0)
{
v___x_2072_ = v_x_2068_;
v_isShared_2073_ = v_isSharedCheck_2078_;
goto v_resetjp_2071_;
}
else
{
lean_inc(v_a_2070_);
lean_dec(v_x_2068_);
v___x_2072_ = lean_box(0);
v_isShared_2073_ = v_isSharedCheck_2078_;
goto v_resetjp_2071_;
}
v_resetjp_2071_:
{
lean_object* v___x_2075_; 
if (v_isShared_2073_ == 0)
{
v___x_2075_ = v___x_2072_;
goto v_reusejp_2074_;
}
else
{
lean_object* v_reuseFailAlloc_2077_; 
v_reuseFailAlloc_2077_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2077_, 0, v_a_2070_);
v___x_2075_ = v_reuseFailAlloc_2077_;
goto v_reusejp_2074_;
}
v_reusejp_2074_:
{
lean_object* v___x_2076_; 
v___x_2076_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2076_, 0, v___x_2075_);
return v___x_2076_;
}
}
}
else
{
lean_object* v_a_2079_; lean_object* v___x_2080_; 
v_a_2079_ = lean_ctor_get(v_x_2068_, 0);
lean_inc(v_a_2079_);
lean_dec_ref_known(v_x_2068_, 1);
v___x_2080_ = lean_apply_3(v_f_2066_, v_a_2079_, v_ctx_2067_, lean_box(0));
return v___x_2080_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__1___boxed(lean_object* v_f_2081_, lean_object* v_ctx_2082_, lean_object* v_x_2083_, lean_object* v___y_2084_){
_start:
{
lean_object* v_res_2085_; 
v_res_2085_ = l_Std_Async_ContextAsync_instMonad___lam__1(v_f_2081_, v_ctx_2082_, v_x_2083_);
return v_res_2085_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__2(lean_object* v_00_u03b1_2086_, lean_object* v_00_u03b2_2087_, lean_object* v_x_2088_, lean_object* v_f_2089_, lean_object* v_ctx_2090_){
_start:
{
lean_object* v___f_2092_; lean_object* v___x_2093_; uint8_t v___x_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; 
lean_inc_ref(v_ctx_2090_);
v___f_2092_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instMonad___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2092_, 0, v_f_2089_);
lean_closure_set(v___f_2092_, 1, v_ctx_2090_);
v___x_2093_ = lean_unsigned_to_nat(0u);
v___x_2094_ = 0;
v___x_2095_ = lean_apply_2(v_x_2088_, v_ctx_2090_, lean_box(0));
v___x_2096_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2093_, v___x_2094_, v___x_2095_, v___f_2092_);
return v___x_2096_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__2___boxed(lean_object* v_00_u03b1_2097_, lean_object* v_00_u03b2_2098_, lean_object* v_x_2099_, lean_object* v_f_2100_, lean_object* v_ctx_2101_, lean_object* v___y_2102_){
_start:
{
lean_object* v_res_2103_; 
v_res_2103_ = l_Std_Async_ContextAsync_instMonad___lam__2(v_00_u03b1_2097_, v_00_u03b2_2098_, v_x_2099_, v_f_2100_, v_ctx_2101_);
return v_res_2103_;
}
}
static lean_object* _init_l_Std_Async_ContextAsync_instMonad(void){
_start:
{
lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v_toApplicative_2108_; lean_object* v_toSeq_2109_; lean_object* v_toSeqLeft_2110_; lean_object* v_toSeqRight_2111_; lean_object* v___f_2112_; lean_object* v___f_2113_; lean_object* v___f_2114_; lean_object* v___f_2115_; lean_object* v___f_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; 
v___x_2106_ = ((lean_object*)(l_Std_Async_ContextAsync_instFunctor));
v___x_2107_ = lean_obj_once(&l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__2, &l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__2_once, _init_l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__2);
v_toApplicative_2108_ = lean_ctor_get(v___x_2107_, 0);
v_toSeq_2109_ = lean_ctor_get(v_toApplicative_2108_, 2);
v_toSeqLeft_2110_ = lean_ctor_get(v_toApplicative_2108_, 3);
v_toSeqRight_2111_ = lean_ctor_get(v_toApplicative_2108_, 4);
v___f_2112_ = ((lean_object*)(l_Std_Async_ContextAsync_instMonad___closed__0));
v___f_2113_ = ((lean_object*)(l_Std_Async_ContextAsync_instMonad___closed__1));
lean_inc(v_toSeqRight_2111_);
v___f_2114_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2114_, 0, v_toSeqRight_2111_);
lean_inc(v_toSeqLeft_2110_);
v___f_2115_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2115_, 0, v_toSeqLeft_2110_);
lean_inc(v_toSeq_2109_);
v___f_2116_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2116_, 0, v_toSeq_2109_);
v___x_2117_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2117_, 0, v___x_2106_);
lean_ctor_set(v___x_2117_, 1, v___f_2112_);
lean_ctor_set(v___x_2117_, 2, v___f_2116_);
lean_ctor_set(v___x_2117_, 3, v___f_2115_);
lean_ctor_set(v___x_2117_, 4, v___f_2114_);
v___x_2118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2118_, 0, v___x_2117_);
lean_ctor_set(v___x_2118_, 1, v___f_2113_);
return v___x_2118_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadLiftIO___lam__0(lean_object* v_00_u03b1_2119_, lean_object* v_x_2120_, lean_object* v_x_2121_){
_start:
{
lean_object* v_val_2124_; lean_object* v___x_2126_; 
v___x_2126_ = lean_apply_1(v_x_2120_, lean_box(0));
if (lean_ptr_tag(v___x_2126_) == 0)
{
lean_object* v_a_2127_; lean_object* v___x_2129_; uint8_t v_isShared_2130_; uint8_t v_isSharedCheck_2134_; 
v_a_2127_ = lean_ctor_get(v___x_2126_, 0);
v_isSharedCheck_2134_ = !lean_is_exclusive(v___x_2126_);
if (v_isSharedCheck_2134_ == 0)
{
v___x_2129_ = v___x_2126_;
v_isShared_2130_ = v_isSharedCheck_2134_;
goto v_resetjp_2128_;
}
else
{
lean_inc(v_a_2127_);
lean_dec(v___x_2126_);
v___x_2129_ = lean_box(0);
v_isShared_2130_ = v_isSharedCheck_2134_;
goto v_resetjp_2128_;
}
v_resetjp_2128_:
{
lean_object* v___x_2132_; 
if (v_isShared_2130_ == 0)
{
lean_ctor_set_tag(v___x_2129_, 1);
v___x_2132_ = v___x_2129_;
goto v_reusejp_2131_;
}
else
{
lean_object* v_reuseFailAlloc_2133_; 
v_reuseFailAlloc_2133_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2133_, 0, v_a_2127_);
v___x_2132_ = v_reuseFailAlloc_2133_;
goto v_reusejp_2131_;
}
v_reusejp_2131_:
{
v_val_2124_ = v___x_2132_;
goto v___jp_2123_;
}
}
}
else
{
lean_object* v_a_2135_; lean_object* v___x_2137_; uint8_t v_isShared_2138_; uint8_t v_isSharedCheck_2142_; 
v_a_2135_ = lean_ctor_get(v___x_2126_, 0);
v_isSharedCheck_2142_ = !lean_is_exclusive(v___x_2126_);
if (v_isSharedCheck_2142_ == 0)
{
v___x_2137_ = v___x_2126_;
v_isShared_2138_ = v_isSharedCheck_2142_;
goto v_resetjp_2136_;
}
else
{
lean_inc(v_a_2135_);
lean_dec(v___x_2126_);
v___x_2137_ = lean_box(0);
v_isShared_2138_ = v_isSharedCheck_2142_;
goto v_resetjp_2136_;
}
v_resetjp_2136_:
{
lean_object* v___x_2140_; 
if (v_isShared_2138_ == 0)
{
lean_ctor_set_tag(v___x_2137_, 0);
v___x_2140_ = v___x_2137_;
goto v_reusejp_2139_;
}
else
{
lean_object* v_reuseFailAlloc_2141_; 
v_reuseFailAlloc_2141_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2141_, 0, v_a_2135_);
v___x_2140_ = v_reuseFailAlloc_2141_;
goto v_reusejp_2139_;
}
v_reusejp_2139_:
{
v_val_2124_ = v___x_2140_;
goto v___jp_2123_;
}
}
}
v___jp_2123_:
{
lean_object* v___x_2125_; 
v___x_2125_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2125_, 0, v_val_2124_);
return v___x_2125_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadLiftIO___lam__0___boxed(lean_object* v_00_u03b1_2143_, lean_object* v_x_2144_, lean_object* v_x_2145_, lean_object* v___y_2146_){
_start:
{
lean_object* v_res_2147_; 
v_res_2147_ = l_Std_Async_ContextAsync_instMonadLiftIO___lam__0(v_00_u03b1_2143_, v_x_2144_, v_x_2145_);
lean_dec_ref(v_x_2145_);
return v_res_2147_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadLiftBaseIO___lam__0(lean_object* v_00_u03b1_2150_, lean_object* v_x_2151_, lean_object* v_x_2152_){
_start:
{
lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; 
v___x_2154_ = lean_apply_1(v_x_2151_, lean_box(0));
v___x_2155_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2155_, 0, v___x_2154_);
v___x_2156_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2156_, 0, v___x_2155_);
return v___x_2156_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadLiftBaseIO___lam__0___boxed(lean_object* v_00_u03b1_2157_, lean_object* v_x_2158_, lean_object* v_x_2159_, lean_object* v___y_2160_){
_start:
{
lean_object* v_res_2161_; 
v_res_2161_ = l_Std_Async_ContextAsync_instMonadLiftBaseIO___lam__0(v_00_u03b1_2157_, v_x_2158_, v_x_2159_);
lean_dec_ref(v_x_2159_);
return v_res_2161_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__0(lean_object* v_00_u03b1_2164_, lean_object* v_e_2165_, lean_object* v_x_2166_){
_start:
{
lean_object* v___x_2168_; lean_object* v___x_2169_; 
v___x_2168_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2168_, 0, v_e_2165_);
v___x_2169_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2169_, 0, v___x_2168_);
return v___x_2169_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__0___boxed(lean_object* v_00_u03b1_2170_, lean_object* v_e_2171_, lean_object* v_x_2172_, lean_object* v___y_2173_){
_start:
{
lean_object* v_res_2174_; 
v_res_2174_ = l_Std_Async_ContextAsync_instMonadExceptError___lam__0(v_00_u03b1_2170_, v_e_2171_, v_x_2172_);
lean_dec_ref(v_x_2172_);
return v_res_2174_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__1(lean_object* v_h_2175_, lean_object* v_ctx_2176_, lean_object* v_x_2177_){
_start:
{
if (lean_ptr_tag(v_x_2177_) == 0)
{
lean_object* v_a_2179_; lean_object* v___x_2180_; 
v_a_2179_ = lean_ctor_get(v_x_2177_, 0);
lean_inc(v_a_2179_);
lean_dec_ref_known(v_x_2177_, 1);
v___x_2180_ = lean_apply_3(v_h_2175_, v_a_2179_, v_ctx_2176_, lean_box(0));
return v___x_2180_;
}
else
{
lean_object* v___x_2181_; 
lean_dec_ref(v_ctx_2176_);
lean_dec_ref(v_h_2175_);
v___x_2181_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2181_, 0, v_x_2177_);
return v___x_2181_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__1___boxed(lean_object* v_h_2182_, lean_object* v_ctx_2183_, lean_object* v_x_2184_, lean_object* v___y_2185_){
_start:
{
lean_object* v_res_2186_; 
v_res_2186_ = l_Std_Async_ContextAsync_instMonadExceptError___lam__1(v_h_2182_, v_ctx_2183_, v_x_2184_);
return v_res_2186_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__2(lean_object* v_00_u03b1_2187_, lean_object* v_x_2188_, lean_object* v_h_2189_, lean_object* v_ctx_2190_){
_start:
{
lean_object* v___f_2192_; lean_object* v___x_2193_; uint8_t v___x_2194_; lean_object* v___x_2195_; lean_object* v___x_2196_; 
lean_inc_ref(v_ctx_2190_);
v___f_2192_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instMonadExceptError___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2192_, 0, v_h_2189_);
lean_closure_set(v___f_2192_, 1, v_ctx_2190_);
v___x_2193_ = lean_unsigned_to_nat(0u);
v___x_2194_ = 0;
v___x_2195_ = lean_apply_2(v_x_2188_, v_ctx_2190_, lean_box(0));
v___x_2196_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2193_, v___x_2194_, v___x_2195_, v___f_2192_);
return v___x_2196_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__2___boxed(lean_object* v_00_u03b1_2197_, lean_object* v_x_2198_, lean_object* v_h_2199_, lean_object* v_ctx_2200_, lean_object* v___y_2201_){
_start:
{
lean_object* v_res_2202_; 
v_res_2202_ = l_Std_Async_ContextAsync_instMonadExceptError___lam__2(v_00_u03b1_2197_, v_x_2198_, v_h_2199_, v_ctx_2200_);
return v_res_2202_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadFinally___lam__0(lean_object* v_f_2209_, lean_object* v_ctx_2210_, lean_object* v_opt_2211_){
_start:
{
lean_object* v___x_2213_; 
v___x_2213_ = lean_apply_3(v_f_2209_, v_opt_2211_, v_ctx_2210_, lean_box(0));
return v___x_2213_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadFinally___lam__0___boxed(lean_object* v_f_2214_, lean_object* v_ctx_2215_, lean_object* v_opt_2216_, lean_object* v___y_2217_){
_start:
{
lean_object* v_res_2218_; 
v_res_2218_ = l_Std_Async_ContextAsync_instMonadFinally___lam__0(v_f_2214_, v_ctx_2215_, v_opt_2216_);
return v_res_2218_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadFinally___lam__1(lean_object* v_00_u03b1_2219_, lean_object* v_00_u03b2_2220_, lean_object* v_x_2221_, lean_object* v_f_2222_, lean_object* v_ctx_2223_){
_start:
{
lean_object* v___f_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; uint8_t v___x_2228_; lean_object* v___x_2229_; 
lean_inc_ref(v_ctx_2223_);
v___f_2225_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instMonadFinally___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2225_, 0, v_f_2222_);
lean_closure_set(v___f_2225_, 1, v_ctx_2223_);
v___x_2226_ = lean_apply_1(v_x_2221_, v_ctx_2223_);
v___x_2227_ = lean_unsigned_to_nat(0u);
v___x_2228_ = 0;
v___x_2229_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___x_2226_, v___f_2225_, v___x_2227_, v___x_2228_);
return v___x_2229_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadFinally___lam__1___boxed(lean_object* v_00_u03b1_2230_, lean_object* v_00_u03b2_2231_, lean_object* v_x_2232_, lean_object* v_f_2233_, lean_object* v_ctx_2234_, lean_object* v___y_2235_){
_start:
{
lean_object* v_res_2236_; 
v_res_2236_ = l_Std_Async_ContextAsync_instMonadFinally___lam__1(v_00_u03b1_2230_, v_00_u03b2_2231_, v_x_2232_, v_f_2233_, v_ctx_2234_);
return v_res_2236_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited___redArg___lam__0(lean_object* v_x_2246_){
_start:
{
lean_object* v___x_2248_; 
v___x_2248_ = ((lean_object*)(l_Std_Async_ContextAsync_instInhabited___redArg___lam__0___closed__3));
return v___x_2248_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited___redArg___lam__0___boxed(lean_object* v_x_2249_, lean_object* v___y_2250_){
_start:
{
lean_object* v_res_2251_; 
v_res_2251_ = l_Std_Async_ContextAsync_instInhabited___redArg___lam__0(v_x_2249_);
lean_dec_ref(v_x_2249_);
return v_res_2251_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited___redArg(){
_start:
{
lean_object* v___f_2254_; 
v___f_2254_ = ((lean_object*)(l_Std_Async_ContextAsync_instInhabited___redArg___closed__0));
return v___f_2254_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited___redArg___boxed(lean_object* v___dummy_2255_){
_start:
{
lean_object* v_res_2256_; 
v_res_2256_ = l_Std_Async_ContextAsync_instInhabited___redArg();
return v_res_2256_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited(lean_object* v_00_u03b1_2257_, lean_object* v_inst_2258_){
_start:
{
lean_object* v___f_2259_; 
v___f_2259_ = ((lean_object*)(l_Std_Async_ContextAsync_instInhabited___redArg___closed__0));
return v___f_2259_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited___boxed(lean_object* v_00_u03b1_2260_, lean_object* v_inst_2261_){
_start:
{
lean_object* v_res_2262_; 
v_res_2262_ = l_Std_Async_ContextAsync_instInhabited(v_00_u03b1_2260_, v_inst_2261_);
lean_dec(v_inst_2261_);
return v_res_2262_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadAwaitAsyncTask___lam__0(lean_object* v_00_u03b1_2263_, lean_object* v_t_2264_, lean_object* v_x_2265_){
_start:
{
lean_object* v___x_2267_; 
v___x_2267_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2267_, 0, v_t_2264_);
return v___x_2267_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadAwaitAsyncTask___lam__0___boxed(lean_object* v_00_u03b1_2268_, lean_object* v_t_2269_, lean_object* v_x_2270_, lean_object* v___y_2271_){
_start:
{
lean_object* v_res_2272_; 
v_res_2272_ = l_Std_Async_ContextAsync_instMonadAwaitAsyncTask___lam__0(v_00_u03b1_2268_, v_t_2269_, v_x_2270_);
lean_dec_ref(v_x_2270_);
return v_res_2272_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___redArg___lam__0(lean_object* v_f_2275_, lean_object* v_ctx_2276_, lean_object* v_u_2277_, lean_object* v_b_2278_){
_start:
{
lean_object* v___x_2280_; 
lean_inc_ref(v_ctx_2276_);
v___x_2280_ = lean_apply_4(v_f_2275_, v_u_2277_, v_b_2278_, v_ctx_2276_, lean_box(0));
return v___x_2280_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___redArg___lam__0___boxed(lean_object* v_f_2281_, lean_object* v_ctx_2282_, lean_object* v_u_2283_, lean_object* v_b_2284_, lean_object* v___y_2285_){
_start:
{
lean_object* v_res_2286_; 
v_res_2286_ = l_Std_Async_ContextAsync_forIn___redArg___lam__0(v_f_2281_, v_ctx_2282_, v_u_2283_, v_b_2284_);
lean_dec_ref(v_ctx_2282_);
return v_res_2286_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___redArg___lam__1(lean_object* v___x_2287_, lean_object* v_x_2288_){
_start:
{
lean_object* v___x_2289_; lean_object* v___x_2290_; 
v___x_2289_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2289_, 0, v___x_2287_);
lean_ctor_set(v___x_2289_, 1, v___x_2287_);
v___x_2290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2290_, 0, v___x_2289_);
return v___x_2290_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___redArg(lean_object* v_init_2293_, lean_object* v_f_2294_, lean_object* v_prio_2295_, lean_object* v_ctx_2296_){
_start:
{
lean_object* v___f_2298_; lean_object* v___x_2299_; lean_object* v___f_2300_; lean_object* v___x_2301_; 
lean_inc_ref(v_ctx_2296_);
v___f_2298_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_forIn___redArg___lam__0___boxed), 5, 2);
lean_closure_set(v___f_2298_, 0, v_f_2294_);
lean_closure_set(v___f_2298_, 1, v_ctx_2296_);
v___x_2299_ = lean_box(0);
v___f_2300_ = ((lean_object*)(l_Std_Async_ContextAsync_forIn___redArg___closed__0));
v___x_2301_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2300_, v___f_2298_, v_prio_2295_, v___x_2299_, v_init_2293_);
return v___x_2301_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___redArg___boxed(lean_object* v_init_2302_, lean_object* v_f_2303_, lean_object* v_prio_2304_, lean_object* v_ctx_2305_, lean_object* v_a_2306_){
_start:
{
lean_object* v_res_2307_; 
v_res_2307_ = l_Std_Async_ContextAsync_forIn___redArg(v_init_2302_, v_f_2303_, v_prio_2304_, v_ctx_2305_);
lean_dec_ref(v_ctx_2305_);
return v_res_2307_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn(lean_object* v_00_u03b2_2308_, lean_object* v_init_2309_, lean_object* v_f_2310_, lean_object* v_prio_2311_, lean_object* v_ctx_2312_){
_start:
{
lean_object* v___f_2314_; lean_object* v___x_2315_; lean_object* v___f_2316_; lean_object* v___x_2317_; 
lean_inc_ref(v_ctx_2312_);
v___f_2314_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_forIn___redArg___lam__0___boxed), 5, 2);
lean_closure_set(v___f_2314_, 0, v_f_2310_);
lean_closure_set(v___f_2314_, 1, v_ctx_2312_);
v___x_2315_ = lean_box(0);
v___f_2316_ = ((lean_object*)(l_Std_Async_ContextAsync_forIn___redArg___closed__0));
v___x_2317_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2316_, v___f_2314_, v_prio_2311_, v___x_2315_, v_init_2309_);
return v___x_2317_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___boxed(lean_object* v_00_u03b2_2318_, lean_object* v_init_2319_, lean_object* v_f_2320_, lean_object* v_prio_2321_, lean_object* v_ctx_2322_, lean_object* v_a_2323_){
_start:
{
lean_object* v_res_2324_; 
v_res_2324_ = l_Std_Async_ContextAsync_forIn(v_00_u03b2_2318_, v_init_2319_, v_f_2320_, v_prio_2321_, v_ctx_2322_);
lean_dec_ref(v_ctx_2322_);
return v_res_2324_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInLoopUnit___lam__0(lean_object* v_f_2325_, lean_object* v___y_2326_, lean_object* v_u_2327_, lean_object* v_b_2328_){
_start:
{
lean_object* v___x_2330_; 
lean_inc_ref(v___y_2326_);
v___x_2330_ = lean_apply_4(v_f_2325_, v_u_2327_, v_b_2328_, v___y_2326_, lean_box(0));
return v___x_2330_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInLoopUnit___lam__0___boxed(lean_object* v_f_2331_, lean_object* v___y_2332_, lean_object* v_u_2333_, lean_object* v_b_2334_, lean_object* v___y_2335_){
_start:
{
lean_object* v_res_2336_; 
v_res_2336_ = l_Std_Async_ContextAsync_instForInLoopUnit___lam__0(v_f_2331_, v___y_2332_, v_u_2333_, v_b_2334_);
lean_dec_ref(v___y_2332_);
return v_res_2336_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInLoopUnit___lam__2(lean_object* v_00_u03b2_2337_, lean_object* v_x_2338_, lean_object* v_init_2339_, lean_object* v_f_2340_, lean_object* v___y_2341_){
_start:
{
lean_object* v___f_2343_; lean_object* v___x_2344_; lean_object* v___x_2345_; lean_object* v___f_2346_; lean_object* v___x_2347_; 
lean_inc_ref(v___y_2341_);
v___f_2343_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInLoopUnit___lam__0___boxed), 5, 2);
lean_closure_set(v___f_2343_, 0, v_f_2340_);
lean_closure_set(v___f_2343_, 1, v___y_2341_);
v___x_2344_ = lean_unsigned_to_nat(0u);
v___x_2345_ = lean_box(0);
v___f_2346_ = ((lean_object*)(l_Std_Async_ContextAsync_forIn___redArg___closed__0));
v___x_2347_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2346_, v___f_2343_, v___x_2344_, v___x_2345_, v_init_2339_);
return v___x_2347_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInLoopUnit___lam__2___boxed(lean_object* v_00_u03b2_2348_, lean_object* v_x_2349_, lean_object* v_init_2350_, lean_object* v_f_2351_, lean_object* v___y_2352_, lean_object* v___y_2353_){
_start:
{
lean_object* v_res_2354_; 
v_res_2354_ = l_Std_Async_ContextAsync_instForInLoopUnit___lam__2(v_00_u03b2_2348_, v_x_2349_, v_init_2350_, v_f_2351_, v___y_2352_);
lean_dec_ref(v___y_2352_);
return v_res_2354_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___lam__0(lean_object* v_x_2357_){
_start:
{
if (!lean_is_scalar(v_x_2357_))
{
lean_object* v_head_2359_; lean_object* v_tail_2360_; lean_object* v___x_2362_; uint8_t v_isShared_2363_; uint8_t v_isSharedCheck_2368_; 
v_head_2359_ = lean_ctor_get(v_x_2357_, 0);
v_tail_2360_ = lean_ctor_get(v_x_2357_, 1);
v_isSharedCheck_2368_ = !lean_is_exclusive(v_x_2357_);
if (v_isSharedCheck_2368_ == 0)
{
v___x_2362_ = v_x_2357_;
v_isShared_2363_ = v_isSharedCheck_2368_;
goto v_resetjp_2361_;
}
else
{
lean_inc(v_tail_2360_);
lean_inc(v_head_2359_);
lean_dec(v_x_2357_);
v___x_2362_ = lean_box(0);
v_isShared_2363_ = v_isSharedCheck_2368_;
goto v_resetjp_2361_;
}
v_resetjp_2361_:
{
lean_object* v___x_2365_; 
if (v_isShared_2363_ == 0)
{
lean_ctor_set_tag(v___x_2362_, 0);
v___x_2365_ = v___x_2362_;
goto v_reusejp_2364_;
}
else
{
lean_object* v_reuseFailAlloc_2367_; 
v_reuseFailAlloc_2367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2367_, 0, v_head_2359_);
lean_ctor_set(v_reuseFailAlloc_2367_, 1, v_tail_2360_);
v___x_2365_ = v_reuseFailAlloc_2367_;
goto v_reusejp_2364_;
}
v_reusejp_2364_:
{
lean_object* v___x_2366_; 
v___x_2366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2366_, 0, v___x_2365_);
return v___x_2366_;
}
}
}
else
{
lean_object* v___x_2358_; 
v___x_2358_ = lean_box(0);
return v___x_2358_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___lam__1(lean_object* v_f_2369_, lean_object* v_ctx_2370_, lean_object* v_a_2371_, lean_object* v_b_2372_){
_start:
{
lean_object* v___x_2374_; 
v___x_2374_ = lean_apply_4(v_f_2369_, v_a_2371_, v_b_2372_, v_ctx_2370_, lean_box(0));
return v___x_2374_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___lam__1___boxed(lean_object* v_f_2375_, lean_object* v_ctx_2376_, lean_object* v_a_2377_, lean_object* v_b_2378_, lean_object* v___y_2379_){
_start:
{
lean_object* v_res_2380_; 
v_res_2380_ = l_Std_Async_ContextAsync_instForInList___redArg___lam__1(v_f_2375_, v_ctx_2376_, v_a_2377_, v_b_2378_);
return v_res_2380_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___lam__2(lean_object* v___f_2381_, lean_object* v_00_u03b2_2382_, lean_object* v_xs_2383_, lean_object* v_init_2384_, lean_object* v_f_2385_, lean_object* v_ctx_2386_){
_start:
{
lean_object* v___f_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; 
v___f_2388_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInList___redArg___lam__1___boxed), 5, 2);
lean_closure_set(v___f_2388_, 0, v_f_2385_);
lean_closure_set(v___f_2388_, 1, v_ctx_2386_);
v___x_2389_ = lean_unsigned_to_nat(0u);
v___x_2390_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2381_, v___f_2388_, v___x_2389_, v_xs_2383_, v_init_2384_);
return v___x_2390_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___lam__2___boxed(lean_object* v___f_2391_, lean_object* v_00_u03b2_2392_, lean_object* v_xs_2393_, lean_object* v_init_2394_, lean_object* v_f_2395_, lean_object* v_ctx_2396_, lean_object* v___y_2397_){
_start:
{
lean_object* v_res_2398_; 
v_res_2398_ = l_Std_Async_ContextAsync_instForInList___redArg___lam__2(v___f_2391_, v_00_u03b2_2392_, v_xs_2393_, v_init_2394_, v_f_2395_, v_ctx_2396_);
return v_res_2398_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg(){
_start:
{
lean_object* v___f_2403_; 
v___f_2403_ = ((lean_object*)(l_Std_Async_ContextAsync_instForInList___redArg___closed__1));
return v___f_2403_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___boxed(lean_object* v___dummy_2404_){
_start:
{
lean_object* v_res_2405_; 
v_res_2405_ = l_Std_Async_ContextAsync_instForInList___redArg();
return v_res_2405_;
}
}
static lean_object* _init_l_Std_Async_ContextAsync_instForInList___closed__0(void){
_start:
{
lean_object* v___x_2406_; 
v___x_2406_ = l_Std_Async_ContextAsync_instForInList___redArg();
return v___x_2406_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList(lean_object* v_00_u03b1_2407_){
_start:
{
lean_object* v___x_2408_; 
v___x_2408_ = lean_obj_once(&l_Std_Async_ContextAsync_instForInList___closed__0, &l_Std_Async_ContextAsync_instForInList___closed__0_once, _init_l_Std_Async_ContextAsync_instForInList___closed__0);
return v___x_2408_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg___lam__1(lean_object* v_xs_2409_, lean_object* v_i_2410_){
_start:
{
lean_object* v___x_2411_; uint8_t v___x_2412_; 
v___x_2411_ = lean_array_get_size(v_xs_2409_);
v___x_2412_ = lean_nat_dec_lt(v_i_2410_, v___x_2411_);
if (v___x_2412_ == 0)
{
lean_object* v___x_2413_; 
v___x_2413_ = lean_box(0);
return v___x_2413_;
}
else
{
lean_object* v___x_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; 
v___x_2414_ = lean_array_fget_borrowed(v_xs_2409_, v_i_2410_);
v___x_2415_ = lean_unsigned_to_nat(1u);
v___x_2416_ = lean_nat_add(v_i_2410_, v___x_2415_);
lean_inc(v___x_2414_);
v___x_2417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2417_, 0, v___x_2414_);
lean_ctor_set(v___x_2417_, 1, v___x_2416_);
v___x_2418_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2418_, 0, v___x_2417_);
return v___x_2418_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg___lam__1___boxed(lean_object* v_xs_2419_, lean_object* v_i_2420_){
_start:
{
lean_object* v_res_2421_; 
v_res_2421_ = l_Std_Async_ContextAsync_instForInArray___redArg___lam__1(v_xs_2419_, v_i_2420_);
lean_dec(v_i_2420_);
lean_dec_ref(v_xs_2419_);
return v_res_2421_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg___lam__0(lean_object* v_00_u03b2_2422_, lean_object* v_xs_2423_, lean_object* v_init_2424_, lean_object* v_f_2425_, lean_object* v_ctx_2426_){
_start:
{
lean_object* v___f_2428_; lean_object* v___f_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; 
v___f_2428_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInList___redArg___lam__1___boxed), 5, 2);
lean_closure_set(v___f_2428_, 0, v_f_2425_);
lean_closure_set(v___f_2428_, 1, v_ctx_2426_);
v___f_2429_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInArray___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2429_, 0, v_xs_2423_);
v___x_2430_ = lean_unsigned_to_nat(0u);
v___x_2431_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2429_, v___f_2428_, v___x_2430_, v___x_2430_, v_init_2424_);
return v___x_2431_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg___lam__0___boxed(lean_object* v_00_u03b2_2432_, lean_object* v_xs_2433_, lean_object* v_init_2434_, lean_object* v_f_2435_, lean_object* v_ctx_2436_, lean_object* v___y_2437_){
_start:
{
lean_object* v_res_2438_; 
v_res_2438_ = l_Std_Async_ContextAsync_instForInArray___redArg___lam__0(v_00_u03b2_2432_, v_xs_2433_, v_init_2434_, v_f_2435_, v_ctx_2436_);
return v_res_2438_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg(){
_start:
{
lean_object* v___f_2441_; 
v___f_2441_ = ((lean_object*)(l_Std_Async_ContextAsync_instForInArray___redArg___closed__0));
return v___f_2441_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg___boxed(lean_object* v___dummy_2442_){
_start:
{
lean_object* v_res_2443_; 
v_res_2443_ = l_Std_Async_ContextAsync_instForInArray___redArg();
return v_res_2443_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray(lean_object* v_00_u03b1_2444_){
_start:
{
lean_object* v___f_2445_; 
v___f_2445_ = ((lean_object*)(l_Std_Async_ContextAsync_instForInArray___redArg___closed__0));
return v___f_2445_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__0(lean_object* v_f_2446_, lean_object* v_ctx_2447_, lean_object* v_a_2448_, lean_object* v_b_2449_){
_start:
{
lean_object* v___x_2451_; 
v___x_2451_ = lean_apply_4(v_f_2446_, v_a_2448_, v_b_2449_, v_ctx_2447_, lean_box(0));
return v___x_2451_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__0___boxed(lean_object* v_f_2452_, lean_object* v_ctx_2453_, lean_object* v_a_2454_, lean_object* v_b_2455_, lean_object* v___y_2456_){
_start:
{
lean_object* v_res_2457_; 
v_res_2457_ = l_Std_Async_ContextAsync_instForInRangeNat___lam__0(v_f_2452_, v_ctx_2453_, v_a_2454_, v_b_2455_);
return v_res_2457_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__1(lean_object* v_stop_2458_, lean_object* v_step_2459_, lean_object* v_i_2460_){
_start:
{
uint8_t v___x_2461_; 
v___x_2461_ = lean_nat_dec_lt(v_i_2460_, v_stop_2458_);
if (v___x_2461_ == 0)
{
lean_object* v___x_2462_; 
lean_dec(v_i_2460_);
v___x_2462_ = lean_box(0);
return v___x_2462_;
}
else
{
lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; 
v___x_2463_ = lean_nat_add(v_i_2460_, v_step_2459_);
v___x_2464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2464_, 0, v_i_2460_);
lean_ctor_set(v___x_2464_, 1, v___x_2463_);
v___x_2465_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2465_, 0, v___x_2464_);
return v___x_2465_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__1___boxed(lean_object* v_stop_2466_, lean_object* v_step_2467_, lean_object* v_i_2468_){
_start:
{
lean_object* v_res_2469_; 
v_res_2469_ = l_Std_Async_ContextAsync_instForInRangeNat___lam__1(v_stop_2466_, v_step_2467_, v_i_2468_);
lean_dec(v_step_2467_);
lean_dec(v_stop_2466_);
return v_res_2469_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__2(lean_object* v_00_u03b2_2470_, lean_object* v_r_2471_, lean_object* v_init_2472_, lean_object* v_f_2473_, lean_object* v_ctx_2474_){
_start:
{
lean_object* v_start_2476_; lean_object* v_stop_2477_; lean_object* v_step_2478_; lean_object* v___f_2479_; lean_object* v___f_2480_; lean_object* v___x_2481_; lean_object* v___x_2482_; 
v_start_2476_ = lean_ctor_get(v_r_2471_, 0);
lean_inc(v_start_2476_);
v_stop_2477_ = lean_ctor_get(v_r_2471_, 1);
lean_inc(v_stop_2477_);
v_step_2478_ = lean_ctor_get(v_r_2471_, 2);
lean_inc(v_step_2478_);
lean_dec_ref(v_r_2471_);
v___f_2479_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInRangeNat___lam__0___boxed), 5, 2);
lean_closure_set(v___f_2479_, 0, v_f_2473_);
lean_closure_set(v___f_2479_, 1, v_ctx_2474_);
v___f_2480_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInRangeNat___lam__1___boxed), 3, 2);
lean_closure_set(v___f_2480_, 0, v_stop_2477_);
lean_closure_set(v___f_2480_, 1, v_step_2478_);
v___x_2481_ = lean_unsigned_to_nat(0u);
v___x_2482_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2480_, v___f_2479_, v___x_2481_, v_start_2476_, v_init_2472_);
return v___x_2482_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__2___boxed(lean_object* v_00_u03b2_2483_, lean_object* v_r_2484_, lean_object* v_init_2485_, lean_object* v_f_2486_, lean_object* v_ctx_2487_, lean_object* v___y_2488_){
_start:
{
lean_object* v_res_2489_; 
v_res_2489_ = l_Std_Async_ContextAsync_instForInRangeNat___lam__2(v_00_u03b2_2483_, v_r_2484_, v_init_2485_, v_f_2486_, v_ctx_2487_);
return v_res_2489_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRcoNat___lam__1(lean_object* v_upper_2492_, lean_object* v_i_2493_){
_start:
{
uint8_t v___x_2494_; 
v___x_2494_ = lean_nat_dec_lt(v_i_2493_, v_upper_2492_);
if (v___x_2494_ == 0)
{
lean_object* v___x_2495_; 
lean_dec(v_i_2493_);
v___x_2495_ = lean_box(0);
return v___x_2495_;
}
else
{
lean_object* v___x_2496_; lean_object* v___x_2497_; lean_object* v___x_2498_; lean_object* v___x_2499_; 
v___x_2496_ = lean_unsigned_to_nat(1u);
v___x_2497_ = lean_nat_add(v_i_2493_, v___x_2496_);
v___x_2498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2498_, 0, v_i_2493_);
lean_ctor_set(v___x_2498_, 1, v___x_2497_);
v___x_2499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2499_, 0, v___x_2498_);
return v___x_2499_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRcoNat___lam__1___boxed(lean_object* v_upper_2500_, lean_object* v_i_2501_){
_start:
{
lean_object* v_res_2502_; 
v_res_2502_ = l_Std_Async_ContextAsync_instForInRcoNat___lam__1(v_upper_2500_, v_i_2501_);
lean_dec(v_upper_2500_);
return v_res_2502_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRcoNat___lam__0(lean_object* v_00_u03b2_2503_, lean_object* v_r_2504_, lean_object* v_init_2505_, lean_object* v_f_2506_, lean_object* v_ctx_2507_){
_start:
{
lean_object* v_lower_2509_; lean_object* v_upper_2510_; lean_object* v___f_2511_; lean_object* v___f_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; 
v_lower_2509_ = lean_ctor_get(v_r_2504_, 0);
lean_inc(v_lower_2509_);
v_upper_2510_ = lean_ctor_get(v_r_2504_, 1);
lean_inc(v_upper_2510_);
lean_dec_ref(v_r_2504_);
v___f_2511_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInRangeNat___lam__0___boxed), 5, 2);
lean_closure_set(v___f_2511_, 0, v_f_2506_);
lean_closure_set(v___f_2511_, 1, v_ctx_2507_);
v___f_2512_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInRcoNat___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2512_, 0, v_upper_2510_);
v___x_2513_ = lean_unsigned_to_nat(0u);
v___x_2514_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2512_, v___f_2511_, v___x_2513_, v_lower_2509_, v_init_2505_);
return v___x_2514_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRcoNat___lam__0___boxed(lean_object* v_00_u03b2_2515_, lean_object* v_r_2516_, lean_object* v_init_2517_, lean_object* v_f_2518_, lean_object* v_ctx_2519_, lean_object* v___y_2520_){
_start:
{
lean_object* v_res_2521_; 
v_res_2521_ = l_Std_Async_ContextAsync_instForInRcoNat___lam__0(v_00_u03b2_2515_, v_r_2516_, v_init_2517_, v_f_2518_, v_ctx_2519_);
return v_res_2521_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRioNat___lam__1(lean_object* v_r_2524_, lean_object* v_i_2525_){
_start:
{
uint8_t v___x_2526_; 
v___x_2526_ = lean_nat_dec_lt(v_i_2525_, v_r_2524_);
if (v___x_2526_ == 0)
{
lean_object* v___x_2527_; 
lean_dec(v_i_2525_);
v___x_2527_ = lean_box(0);
return v___x_2527_;
}
else
{
lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; 
v___x_2528_ = lean_unsigned_to_nat(1u);
v___x_2529_ = lean_nat_add(v_i_2525_, v___x_2528_);
v___x_2530_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2530_, 0, v_i_2525_);
lean_ctor_set(v___x_2530_, 1, v___x_2529_);
v___x_2531_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2531_, 0, v___x_2530_);
return v___x_2531_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRioNat___lam__1___boxed(lean_object* v_r_2532_, lean_object* v_i_2533_){
_start:
{
lean_object* v_res_2534_; 
v_res_2534_ = l_Std_Async_ContextAsync_instForInRioNat___lam__1(v_r_2532_, v_i_2533_);
lean_dec(v_r_2532_);
return v_res_2534_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRioNat___lam__0(lean_object* v_00_u03b2_2535_, lean_object* v_r_2536_, lean_object* v_init_2537_, lean_object* v_f_2538_, lean_object* v_ctx_2539_){
_start:
{
lean_object* v___f_2541_; lean_object* v___f_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; 
v___f_2541_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInRangeNat___lam__0___boxed), 5, 2);
lean_closure_set(v___f_2541_, 0, v_f_2538_);
lean_closure_set(v___f_2541_, 1, v_ctx_2539_);
v___f_2542_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInRioNat___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2542_, 0, v_r_2536_);
v___x_2543_ = lean_unsigned_to_nat(0u);
v___x_2544_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2542_, v___f_2541_, v___x_2543_, v___x_2543_, v_init_2537_);
return v___x_2544_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRioNat___lam__0___boxed(lean_object* v_00_u03b2_2545_, lean_object* v_r_2546_, lean_object* v_init_2547_, lean_object* v_f_2548_, lean_object* v_ctx_2549_, lean_object* v___y_2550_){
_start:
{
lean_object* v_res_2551_; 
v_res_2551_ = l_Std_Async_ContextAsync_instForInRioNat___lam__0(v_00_u03b2_2545_, v_r_2546_, v_init_2547_, v_f_2548_, v_ctx_2549_);
return v_res_2551_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__3(lean_object* v_a_2554_, lean_object* v_x_2555_){
_start:
{
if (lean_ptr_tag(v_x_2555_) == 0)
{
lean_object* v_a_2557_; lean_object* v___x_2559_; uint8_t v_isShared_2560_; uint8_t v_isSharedCheck_2565_; 
lean_dec_ref(v_a_2554_);
v_a_2557_ = lean_ctor_get(v_x_2555_, 0);
v_isSharedCheck_2565_ = !lean_is_exclusive(v_x_2555_);
if (v_isSharedCheck_2565_ == 0)
{
v___x_2559_ = v_x_2555_;
v_isShared_2560_ = v_isSharedCheck_2565_;
goto v_resetjp_2558_;
}
else
{
lean_inc(v_a_2557_);
lean_dec(v_x_2555_);
v___x_2559_ = lean_box(0);
v_isShared_2560_ = v_isSharedCheck_2565_;
goto v_resetjp_2558_;
}
v_resetjp_2558_:
{
lean_object* v___x_2562_; 
if (v_isShared_2560_ == 0)
{
v___x_2562_ = v___x_2559_;
goto v_reusejp_2561_;
}
else
{
lean_object* v_reuseFailAlloc_2564_; 
v_reuseFailAlloc_2564_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2564_, 0, v_a_2557_);
v___x_2562_ = v_reuseFailAlloc_2564_;
goto v_reusejp_2561_;
}
v_reusejp_2561_:
{
lean_object* v___x_2563_; 
v___x_2563_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2563_, 0, v___x_2562_);
return v___x_2563_;
}
}
}
else
{
lean_object* v___x_2566_; 
lean_dec_ref_known(v_x_2555_, 1);
v___x_2566_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2566_, 0, v_a_2554_);
return v___x_2566_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__3___boxed(lean_object* v_a_2567_, lean_object* v_x_2568_, lean_object* v___y_2569_){
_start:
{
lean_object* v_res_2570_; 
v_res_2570_ = l_Std_Async_ContextAsync_race___redArg___lam__3(v_a_2567_, v_x_2568_);
return v_res_2570_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__0(lean_object* v_a_2571_, lean_object* v___x_2572_, lean_object* v___f_2573_, lean_object* v_x_2574_){
_start:
{
if (lean_ptr_tag(v_x_2574_) == 0)
{
lean_object* v_a_2576_; lean_object* v___x_2578_; uint8_t v_isShared_2579_; uint8_t v_isSharedCheck_2584_; 
lean_dec_ref(v___f_2573_);
lean_dec(v___x_2572_);
lean_dec_ref(v_a_2571_);
v_a_2576_ = lean_ctor_get(v_x_2574_, 0);
v_isSharedCheck_2584_ = !lean_is_exclusive(v_x_2574_);
if (v_isSharedCheck_2584_ == 0)
{
v___x_2578_ = v_x_2574_;
v_isShared_2579_ = v_isSharedCheck_2584_;
goto v_resetjp_2577_;
}
else
{
lean_inc(v_a_2576_);
lean_dec(v_x_2574_);
v___x_2578_ = lean_box(0);
v_isShared_2579_ = v_isSharedCheck_2584_;
goto v_resetjp_2577_;
}
v_resetjp_2577_:
{
lean_object* v___x_2581_; 
if (v_isShared_2579_ == 0)
{
v___x_2581_ = v___x_2578_;
goto v_reusejp_2580_;
}
else
{
lean_object* v_reuseFailAlloc_2583_; 
v_reuseFailAlloc_2583_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2583_, 0, v_a_2576_);
v___x_2581_ = v_reuseFailAlloc_2583_;
goto v_reusejp_2580_;
}
v_reusejp_2580_:
{
lean_object* v___x_2582_; 
v___x_2582_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2582_, 0, v___x_2581_);
return v___x_2582_;
}
}
}
else
{
lean_object* v___x_2586_; uint8_t v_isShared_2587_; uint8_t v_isSharedCheck_2596_; 
v_isSharedCheck_2596_ = !lean_is_exclusive(v_x_2574_);
if (v_isSharedCheck_2596_ == 0)
{
lean_object* v_unused_2597_; 
v_unused_2597_ = lean_ctor_get(v_x_2574_, 0);
lean_dec(v_unused_2597_);
v___x_2586_ = v_x_2574_;
v_isShared_2587_ = v_isSharedCheck_2596_;
goto v_resetjp_2585_;
}
else
{
lean_dec(v_x_2574_);
v___x_2586_ = lean_box(0);
v_isShared_2587_ = v_isSharedCheck_2596_;
goto v_resetjp_2585_;
}
v_resetjp_2585_:
{
lean_object* v___x_2588_; uint8_t v___x_2589_; lean_object* v___x_2590_; lean_object* v___x_2592_; 
v___x_2588_ = lean_unsigned_to_nat(0u);
v___x_2589_ = 0;
v___x_2590_ = l_Std_CancellationContext_cancel(v_a_2571_, v___x_2572_);
if (v_isShared_2587_ == 0)
{
lean_ctor_set(v___x_2586_, 0, v___x_2590_);
v___x_2592_ = v___x_2586_;
goto v_reusejp_2591_;
}
else
{
lean_object* v_reuseFailAlloc_2595_; 
v_reuseFailAlloc_2595_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2595_, 0, v___x_2590_);
v___x_2592_ = v_reuseFailAlloc_2595_;
goto v_reusejp_2591_;
}
v_reusejp_2591_:
{
lean_object* v___x_2593_; lean_object* v___x_2594_; 
v___x_2593_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2593_, 0, v___x_2592_);
v___x_2594_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2588_, v___x_2589_, v___x_2593_, v___f_2573_);
return v___x_2594_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__0___boxed(lean_object* v_a_2598_, lean_object* v___x_2599_, lean_object* v___f_2600_, lean_object* v_x_2601_, lean_object* v___y_2602_){
_start:
{
lean_object* v_res_2603_; 
v_res_2603_ = l_Std_Async_ContextAsync_race___redArg___lam__0(v_a_2598_, v___x_2599_, v___f_2600_, v_x_2601_);
return v_res_2603_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__1(lean_object* v_a_2604_, lean_object* v_a_2605_, lean_object* v_x_2606_){
_start:
{
if (lean_ptr_tag(v_x_2606_) == 0)
{
lean_object* v_a_2608_; lean_object* v___x_2610_; uint8_t v_isShared_2611_; uint8_t v_isSharedCheck_2616_; 
lean_dec_ref(v_a_2605_);
lean_dec_ref(v_a_2604_);
v_a_2608_ = lean_ctor_get(v_x_2606_, 0);
v_isSharedCheck_2616_ = !lean_is_exclusive(v_x_2606_);
if (v_isSharedCheck_2616_ == 0)
{
v___x_2610_ = v_x_2606_;
v_isShared_2611_ = v_isSharedCheck_2616_;
goto v_resetjp_2609_;
}
else
{
lean_inc(v_a_2608_);
lean_dec(v_x_2606_);
v___x_2610_ = lean_box(0);
v_isShared_2611_ = v_isSharedCheck_2616_;
goto v_resetjp_2609_;
}
v_resetjp_2609_:
{
lean_object* v___x_2613_; 
if (v_isShared_2611_ == 0)
{
v___x_2613_ = v___x_2610_;
goto v_reusejp_2612_;
}
else
{
lean_object* v_reuseFailAlloc_2615_; 
v_reuseFailAlloc_2615_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2615_, 0, v_a_2608_);
v___x_2613_ = v_reuseFailAlloc_2615_;
goto v_reusejp_2612_;
}
v_reusejp_2612_:
{
lean_object* v___x_2614_; 
v___x_2614_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2614_, 0, v___x_2613_);
return v___x_2614_;
}
}
}
else
{
lean_object* v_a_2617_; lean_object* v___x_2619_; uint8_t v_isShared_2620_; uint8_t v_isSharedCheck_2632_; 
v_a_2617_ = lean_ctor_get(v_x_2606_, 0);
v_isSharedCheck_2632_ = !lean_is_exclusive(v_x_2606_);
if (v_isSharedCheck_2632_ == 0)
{
v___x_2619_ = v_x_2606_;
v_isShared_2620_ = v_isSharedCheck_2632_;
goto v_resetjp_2618_;
}
else
{
lean_inc(v_a_2617_);
lean_dec(v_x_2606_);
v___x_2619_ = lean_box(0);
v_isShared_2620_ = v_isSharedCheck_2632_;
goto v_resetjp_2618_;
}
v_resetjp_2618_:
{
lean_object* v___f_2621_; lean_object* v___x_2622_; lean_object* v___f_2623_; lean_object* v___x_2624_; uint8_t v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2628_; 
v___f_2621_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_2621_, 0, v_a_2617_);
v___x_2622_ = lean_box(2);
v___f_2623_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_2623_, 0, v_a_2604_);
lean_closure_set(v___f_2623_, 1, v___x_2622_);
lean_closure_set(v___f_2623_, 2, v___f_2621_);
v___x_2624_ = lean_unsigned_to_nat(0u);
v___x_2625_ = 0;
v___x_2626_ = l_Std_CancellationContext_cancel(v_a_2605_, v___x_2622_);
if (v_isShared_2620_ == 0)
{
lean_ctor_set(v___x_2619_, 0, v___x_2626_);
v___x_2628_ = v___x_2619_;
goto v_reusejp_2627_;
}
else
{
lean_object* v_reuseFailAlloc_2631_; 
v_reuseFailAlloc_2631_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2631_, 0, v___x_2626_);
v___x_2628_ = v_reuseFailAlloc_2631_;
goto v_reusejp_2627_;
}
v_reusejp_2627_:
{
lean_object* v___x_2629_; lean_object* v___x_2630_; 
v___x_2629_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2629_, 0, v___x_2628_);
v___x_2630_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2624_, v___x_2625_, v___x_2629_, v___f_2623_);
return v___x_2630_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__1___boxed(lean_object* v_a_2633_, lean_object* v_a_2634_, lean_object* v_x_2635_, lean_object* v___y_2636_){
_start:
{
lean_object* v_res_2637_; 
v_res_2637_ = l_Std_Async_ContextAsync_race___redArg___lam__1(v_a_2633_, v_a_2634_, v_x_2635_);
return v_res_2637_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__2(lean_object* v_a_2638_, lean_object* v_a_2639_, lean_object* v_result_2640_){
_start:
{
lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; 
v___x_2642_ = lean_io_promise_resolve(v_result_2640_, v_a_2638_);
v___x_2643_ = lean_box(2);
v___x_2644_ = l_Std_CancellationContext_cancel(v_a_2639_, v___x_2643_);
return v___x_2644_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__2___boxed(lean_object* v_a_2645_, lean_object* v_a_2646_, lean_object* v_result_2647_, lean_object* v___y_2648_){
_start:
{
lean_object* v_res_2649_; 
v_res_2649_ = l_Std_Async_ContextAsync_race___redArg___lam__2(v_a_2645_, v_a_2646_, v_result_2647_);
lean_dec(v_a_2645_);
return v_res_2649_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__5(lean_object* v_a_2650_, lean_object* v___f_2651_, lean_object* v___f_2652_, lean_object* v_x_2653_){
_start:
{
if (lean_ptr_tag(v_x_2653_) == 0)
{
lean_object* v_a_2655_; lean_object* v___x_2657_; uint8_t v_isShared_2658_; uint8_t v_isSharedCheck_2663_; 
lean_dec_ref(v___f_2652_);
lean_dec_ref(v___f_2651_);
v_a_2655_ = lean_ctor_get(v_x_2653_, 0);
v_isSharedCheck_2663_ = !lean_is_exclusive(v_x_2653_);
if (v_isSharedCheck_2663_ == 0)
{
v___x_2657_ = v_x_2653_;
v_isShared_2658_ = v_isSharedCheck_2663_;
goto v_resetjp_2656_;
}
else
{
lean_inc(v_a_2655_);
lean_dec(v_x_2653_);
v___x_2657_ = lean_box(0);
v_isShared_2658_ = v_isSharedCheck_2663_;
goto v_resetjp_2656_;
}
v_resetjp_2656_:
{
lean_object* v___x_2660_; 
if (v_isShared_2658_ == 0)
{
v___x_2660_ = v___x_2657_;
goto v_reusejp_2659_;
}
else
{
lean_object* v_reuseFailAlloc_2662_; 
v_reuseFailAlloc_2662_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2662_, 0, v_a_2655_);
v___x_2660_ = v_reuseFailAlloc_2662_;
goto v_reusejp_2659_;
}
v_reusejp_2659_:
{
lean_object* v___x_2661_; 
v___x_2661_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2661_, 0, v___x_2660_);
return v___x_2661_;
}
}
}
else
{
lean_object* v___x_2664_; uint8_t v___x_2665_; lean_object* v___x_2666_; uint8_t v___x_2667_; lean_object* v___x_2668_; lean_object* v___x_2669_; lean_object* v___x_2670_; 
lean_dec_ref_known(v_x_2653_, 1);
v___x_2664_ = lean_unsigned_to_nat(0u);
v___x_2665_ = 0;
v___x_2666_ = l_IO_Promise_result_x21___redArg(v_a_2650_);
v___x_2667_ = 1;
v___x_2668_ = lean_task_map(v___f_2651_, v___x_2666_, v___x_2664_, v___x_2667_);
v___x_2669_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2669_, 0, v___x_2668_);
v___x_2670_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2664_, v___x_2665_, v___x_2669_, v___f_2652_);
return v___x_2670_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__5___boxed(lean_object* v_a_2671_, lean_object* v___f_2672_, lean_object* v___f_2673_, lean_object* v_x_2674_, lean_object* v___y_2675_){
_start:
{
lean_object* v_res_2676_; 
v_res_2676_ = l_Std_Async_ContextAsync_race___redArg___lam__5(v_a_2671_, v___f_2672_, v___f_2673_, v_x_2674_);
lean_dec(v_a_2671_);
return v_res_2676_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__4(lean_object* v_a_2677_, lean_object* v___f_2678_, lean_object* v___x_2679_, uint8_t v___x_2680_, lean_object* v___f_2681_, lean_object* v_x_2682_){
_start:
{
if (lean_ptr_tag(v_x_2682_) == 0)
{
lean_object* v_a_2684_; lean_object* v___x_2686_; uint8_t v_isShared_2687_; uint8_t v_isSharedCheck_2692_; 
lean_dec_ref(v___f_2681_);
lean_dec(v___x_2679_);
lean_dec_ref(v___f_2678_);
lean_dec_ref(v_a_2677_);
v_a_2684_ = lean_ctor_get(v_x_2682_, 0);
v_isSharedCheck_2692_ = !lean_is_exclusive(v_x_2682_);
if (v_isSharedCheck_2692_ == 0)
{
v___x_2686_ = v_x_2682_;
v_isShared_2687_ = v_isSharedCheck_2692_;
goto v_resetjp_2685_;
}
else
{
lean_inc(v_a_2684_);
lean_dec(v_x_2682_);
v___x_2686_ = lean_box(0);
v_isShared_2687_ = v_isSharedCheck_2692_;
goto v_resetjp_2685_;
}
v_resetjp_2685_:
{
lean_object* v___x_2689_; 
if (v_isShared_2687_ == 0)
{
v___x_2689_ = v___x_2686_;
goto v_reusejp_2688_;
}
else
{
lean_object* v_reuseFailAlloc_2691_; 
v_reuseFailAlloc_2691_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2691_, 0, v_a_2684_);
v___x_2689_ = v_reuseFailAlloc_2691_;
goto v_reusejp_2688_;
}
v_reusejp_2688_:
{
lean_object* v___x_2690_; 
v___x_2690_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2690_, 0, v___x_2689_);
return v___x_2690_;
}
}
}
else
{
lean_object* v___x_2694_; uint8_t v_isShared_2695_; uint8_t v_isSharedCheck_2702_; 
v_isSharedCheck_2702_ = !lean_is_exclusive(v_x_2682_);
if (v_isSharedCheck_2702_ == 0)
{
lean_object* v_unused_2703_; 
v_unused_2703_ = lean_ctor_get(v_x_2682_, 0);
lean_dec(v_unused_2703_);
v___x_2694_ = v_x_2682_;
v_isShared_2695_ = v_isSharedCheck_2702_;
goto v_resetjp_2693_;
}
else
{
lean_dec(v_x_2682_);
v___x_2694_ = lean_box(0);
v_isShared_2695_ = v_isSharedCheck_2702_;
goto v_resetjp_2693_;
}
v_resetjp_2693_:
{
lean_object* v___x_2696_; lean_object* v___x_2698_; 
lean_inc(v___x_2679_);
v___x_2696_ = l_BaseIO_chainTask___redArg(v_a_2677_, v___f_2678_, v___x_2679_, v___x_2680_);
if (v_isShared_2695_ == 0)
{
lean_ctor_set(v___x_2694_, 0, v___x_2696_);
v___x_2698_ = v___x_2694_;
goto v_reusejp_2697_;
}
else
{
lean_object* v_reuseFailAlloc_2701_; 
v_reuseFailAlloc_2701_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2701_, 0, v___x_2696_);
v___x_2698_ = v_reuseFailAlloc_2701_;
goto v_reusejp_2697_;
}
v_reusejp_2697_:
{
lean_object* v___x_2699_; lean_object* v___x_2700_; 
v___x_2699_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2699_, 0, v___x_2698_);
v___x_2700_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2679_, v___x_2680_, v___x_2699_, v___f_2681_);
return v___x_2700_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__4___boxed(lean_object* v_a_2704_, lean_object* v___f_2705_, lean_object* v___x_2706_, lean_object* v___x_2707_, lean_object* v___f_2708_, lean_object* v_x_2709_, lean_object* v___y_2710_){
_start:
{
uint8_t v___x_4086__boxed_2711_; lean_object* v_res_2712_; 
v___x_4086__boxed_2711_ = lean_unbox(v___x_2707_);
v_res_2712_ = l_Std_Async_ContextAsync_race___redArg___lam__4(v_a_2704_, v___f_2705_, v___x_2706_, v___x_4086__boxed_2711_, v___f_2708_, v_x_2709_);
return v_res_2712_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__6(lean_object* v_a_2713_, lean_object* v_a_2714_, lean_object* v___f_2715_, lean_object* v___f_2716_, lean_object* v_a_2717_, lean_object* v_a_2718_, lean_object* v_x_2719_){
_start:
{
if (lean_ptr_tag(v_x_2719_) == 0)
{
lean_object* v_a_2721_; lean_object* v___x_2723_; uint8_t v_isShared_2724_; uint8_t v_isSharedCheck_2729_; 
lean_dec_ref(v_a_2718_);
lean_dec_ref(v_a_2717_);
lean_dec_ref(v___f_2716_);
lean_dec_ref(v___f_2715_);
lean_dec_ref(v_a_2714_);
lean_dec_ref(v_a_2713_);
v_a_2721_ = lean_ctor_get(v_x_2719_, 0);
v_isSharedCheck_2729_ = !lean_is_exclusive(v_x_2719_);
if (v_isSharedCheck_2729_ == 0)
{
v___x_2723_ = v_x_2719_;
v_isShared_2724_ = v_isSharedCheck_2729_;
goto v_resetjp_2722_;
}
else
{
lean_inc(v_a_2721_);
lean_dec(v_x_2719_);
v___x_2723_ = lean_box(0);
v_isShared_2724_ = v_isSharedCheck_2729_;
goto v_resetjp_2722_;
}
v_resetjp_2722_:
{
lean_object* v___x_2726_; 
if (v_isShared_2724_ == 0)
{
v___x_2726_ = v___x_2723_;
goto v_reusejp_2725_;
}
else
{
lean_object* v_reuseFailAlloc_2728_; 
v_reuseFailAlloc_2728_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2728_, 0, v_a_2721_);
v___x_2726_ = v_reuseFailAlloc_2728_;
goto v_reusejp_2725_;
}
v_reusejp_2725_:
{
lean_object* v___x_2727_; 
v___x_2727_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2727_, 0, v___x_2726_);
return v___x_2727_;
}
}
}
else
{
lean_object* v_a_2730_; lean_object* v___x_2732_; uint8_t v_isShared_2733_; uint8_t v_isSharedCheck_2747_; 
v_a_2730_ = lean_ctor_get(v_x_2719_, 0);
v_isSharedCheck_2747_ = !lean_is_exclusive(v_x_2719_);
if (v_isSharedCheck_2747_ == 0)
{
v___x_2732_ = v_x_2719_;
v_isShared_2733_ = v_isSharedCheck_2747_;
goto v_resetjp_2731_;
}
else
{
lean_inc(v_a_2730_);
lean_dec(v_x_2719_);
v___x_2732_ = lean_box(0);
v_isShared_2733_ = v_isSharedCheck_2747_;
goto v_resetjp_2731_;
}
v_resetjp_2731_:
{
lean_object* v___f_2734_; lean_object* v___f_2735_; lean_object* v___f_2736_; lean_object* v___x_2737_; uint8_t v___x_2738_; lean_object* v___x_2739_; lean_object* v___f_2740_; lean_object* v___x_2741_; lean_object* v___x_2743_; 
lean_inc_n(v_a_2730_, 2);
v___f_2734_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_2734_, 0, v_a_2730_);
lean_closure_set(v___f_2734_, 1, v_a_2713_);
v___f_2735_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_2735_, 0, v_a_2730_);
lean_closure_set(v___f_2735_, 1, v_a_2714_);
v___f_2736_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__5___boxed), 5, 3);
lean_closure_set(v___f_2736_, 0, v_a_2730_);
lean_closure_set(v___f_2736_, 1, v___f_2715_);
lean_closure_set(v___f_2736_, 2, v___f_2716_);
v___x_2737_ = lean_unsigned_to_nat(0u);
v___x_2738_ = 0;
v___x_2739_ = lean_box(v___x_2738_);
v___f_2740_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__4___boxed), 7, 5);
lean_closure_set(v___f_2740_, 0, v_a_2717_);
lean_closure_set(v___f_2740_, 1, v___f_2735_);
lean_closure_set(v___f_2740_, 2, v___x_2737_);
lean_closure_set(v___f_2740_, 3, v___x_2739_);
lean_closure_set(v___f_2740_, 4, v___f_2736_);
v___x_2741_ = l_BaseIO_chainTask___redArg(v_a_2718_, v___f_2734_, v___x_2737_, v___x_2738_);
if (v_isShared_2733_ == 0)
{
lean_ctor_set(v___x_2732_, 0, v___x_2741_);
v___x_2743_ = v___x_2732_;
goto v_reusejp_2742_;
}
else
{
lean_object* v_reuseFailAlloc_2746_; 
v_reuseFailAlloc_2746_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2746_, 0, v___x_2741_);
v___x_2743_ = v_reuseFailAlloc_2746_;
goto v_reusejp_2742_;
}
v_reusejp_2742_:
{
lean_object* v___x_2744_; lean_object* v___x_2745_; 
v___x_2744_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2744_, 0, v___x_2743_);
v___x_2745_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2737_, v___x_2738_, v___x_2744_, v___f_2740_);
return v___x_2745_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__6___boxed(lean_object* v_a_2748_, lean_object* v_a_2749_, lean_object* v___f_2750_, lean_object* v___f_2751_, lean_object* v_a_2752_, lean_object* v_a_2753_, lean_object* v_x_2754_, lean_object* v___y_2755_){
_start:
{
lean_object* v_res_2756_; 
v_res_2756_ = l_Std_Async_ContextAsync_race___redArg___lam__6(v_a_2748_, v_a_2749_, v___f_2750_, v___f_2751_, v_a_2752_, v_a_2753_, v_x_2754_);
return v_res_2756_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__7(lean_object* v_a_2757_, lean_object* v_a_2758_, lean_object* v___f_2759_, lean_object* v___f_2760_, lean_object* v_a_2761_, lean_object* v_x_2762_){
_start:
{
if (lean_ptr_tag(v_x_2762_) == 0)
{
lean_object* v_a_2764_; lean_object* v___x_2766_; uint8_t v_isShared_2767_; uint8_t v_isSharedCheck_2772_; 
lean_dec_ref(v_a_2761_);
lean_dec_ref(v___f_2760_);
lean_dec_ref(v___f_2759_);
lean_dec_ref(v_a_2758_);
lean_dec_ref(v_a_2757_);
v_a_2764_ = lean_ctor_get(v_x_2762_, 0);
v_isSharedCheck_2772_ = !lean_is_exclusive(v_x_2762_);
if (v_isSharedCheck_2772_ == 0)
{
v___x_2766_ = v_x_2762_;
v_isShared_2767_ = v_isSharedCheck_2772_;
goto v_resetjp_2765_;
}
else
{
lean_inc(v_a_2764_);
lean_dec(v_x_2762_);
v___x_2766_ = lean_box(0);
v_isShared_2767_ = v_isSharedCheck_2772_;
goto v_resetjp_2765_;
}
v_resetjp_2765_:
{
lean_object* v___x_2769_; 
if (v_isShared_2767_ == 0)
{
v___x_2769_ = v___x_2766_;
goto v_reusejp_2768_;
}
else
{
lean_object* v_reuseFailAlloc_2771_; 
v_reuseFailAlloc_2771_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2771_, 0, v_a_2764_);
v___x_2769_ = v_reuseFailAlloc_2771_;
goto v_reusejp_2768_;
}
v_reusejp_2768_:
{
lean_object* v___x_2770_; 
v___x_2770_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2770_, 0, v___x_2769_);
return v___x_2770_;
}
}
}
else
{
lean_object* v_a_2773_; lean_object* v___x_2775_; uint8_t v_isShared_2776_; uint8_t v_isSharedCheck_2786_; 
v_a_2773_ = lean_ctor_get(v_x_2762_, 0);
v_isSharedCheck_2786_ = !lean_is_exclusive(v_x_2762_);
if (v_isSharedCheck_2786_ == 0)
{
v___x_2775_ = v_x_2762_;
v_isShared_2776_ = v_isSharedCheck_2786_;
goto v_resetjp_2774_;
}
else
{
lean_inc(v_a_2773_);
lean_dec(v_x_2762_);
v___x_2775_ = lean_box(0);
v_isShared_2776_ = v_isSharedCheck_2786_;
goto v_resetjp_2774_;
}
v_resetjp_2774_:
{
lean_object* v___f_2777_; lean_object* v___x_2778_; uint8_t v___x_2779_; lean_object* v___x_2780_; lean_object* v___x_2782_; 
v___f_2777_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__6___boxed), 8, 6);
lean_closure_set(v___f_2777_, 0, v_a_2757_);
lean_closure_set(v___f_2777_, 1, v_a_2758_);
lean_closure_set(v___f_2777_, 2, v___f_2759_);
lean_closure_set(v___f_2777_, 3, v___f_2760_);
lean_closure_set(v___f_2777_, 4, v_a_2773_);
lean_closure_set(v___f_2777_, 5, v_a_2761_);
v___x_2778_ = lean_unsigned_to_nat(0u);
v___x_2779_ = 0;
v___x_2780_ = lean_io_promise_new();
if (v_isShared_2776_ == 0)
{
lean_ctor_set(v___x_2775_, 0, v___x_2780_);
v___x_2782_ = v___x_2775_;
goto v_reusejp_2781_;
}
else
{
lean_object* v_reuseFailAlloc_2785_; 
v_reuseFailAlloc_2785_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2785_, 0, v___x_2780_);
v___x_2782_ = v_reuseFailAlloc_2785_;
goto v_reusejp_2781_;
}
v_reusejp_2781_:
{
lean_object* v___x_2783_; lean_object* v___x_2784_; 
v___x_2783_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2783_, 0, v___x_2782_);
v___x_2784_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2778_, v___x_2779_, v___x_2783_, v___f_2777_);
return v___x_2784_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__7___boxed(lean_object* v_a_2787_, lean_object* v_a_2788_, lean_object* v___f_2789_, lean_object* v___f_2790_, lean_object* v_a_2791_, lean_object* v_x_2792_, lean_object* v___y_2793_){
_start:
{
lean_object* v_res_2794_; 
v_res_2794_ = l_Std_Async_ContextAsync_race___redArg___lam__7(v_a_2787_, v_a_2788_, v___f_2789_, v___f_2790_, v_a_2791_, v_x_2792_);
return v_res_2794_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__8(lean_object* v_a_2795_, lean_object* v_a_2796_, lean_object* v___f_2797_, lean_object* v___f_2798_, lean_object* v_y_2799_, lean_object* v_prio_2800_, lean_object* v___f_2801_, lean_object* v_x_2802_){
_start:
{
if (lean_ptr_tag(v_x_2802_) == 0)
{
lean_object* v_a_2804_; lean_object* v___x_2806_; uint8_t v_isShared_2807_; uint8_t v_isSharedCheck_2812_; 
lean_dec_ref(v___f_2801_);
lean_dec(v_prio_2800_);
lean_dec_ref(v_y_2799_);
lean_dec_ref(v___f_2798_);
lean_dec_ref(v___f_2797_);
lean_dec_ref(v_a_2796_);
lean_dec_ref(v_a_2795_);
v_a_2804_ = lean_ctor_get(v_x_2802_, 0);
v_isSharedCheck_2812_ = !lean_is_exclusive(v_x_2802_);
if (v_isSharedCheck_2812_ == 0)
{
v___x_2806_ = v_x_2802_;
v_isShared_2807_ = v_isSharedCheck_2812_;
goto v_resetjp_2805_;
}
else
{
lean_inc(v_a_2804_);
lean_dec(v_x_2802_);
v___x_2806_ = lean_box(0);
v_isShared_2807_ = v_isSharedCheck_2812_;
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
lean_object* v_reuseFailAlloc_2811_; 
v_reuseFailAlloc_2811_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2811_, 0, v_a_2804_);
v___x_2809_ = v_reuseFailAlloc_2811_;
goto v_reusejp_2808_;
}
v_reusejp_2808_:
{
lean_object* v___x_2810_; 
v___x_2810_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2810_, 0, v___x_2809_);
return v___x_2810_;
}
}
}
else
{
lean_object* v_a_2813_; lean_object* v___x_2815_; uint8_t v_isShared_2816_; uint8_t v_isSharedCheck_2830_; 
v_a_2813_ = lean_ctor_get(v_x_2802_, 0);
v_isSharedCheck_2830_ = !lean_is_exclusive(v_x_2802_);
if (v_isSharedCheck_2830_ == 0)
{
v___x_2815_ = v_x_2802_;
v_isShared_2816_ = v_isSharedCheck_2830_;
goto v_resetjp_2814_;
}
else
{
lean_inc(v_a_2813_);
lean_dec(v_x_2802_);
v___x_2815_ = lean_box(0);
v_isShared_2816_ = v_isSharedCheck_2830_;
goto v_resetjp_2814_;
}
v_resetjp_2814_:
{
lean_object* v___f_2817_; lean_object* v___x_2818_; lean_object* v___x_2819_; uint8_t v___x_2820_; lean_object* v___x_2821_; lean_object* v___x_2822_; uint8_t v___x_2823_; lean_object* v___x_2824_; lean_object* v___x_2826_; 
lean_inc_ref(v_a_2795_);
v___f_2817_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__7___boxed), 7, 5);
lean_closure_set(v___f_2817_, 0, v_a_2795_);
lean_closure_set(v___f_2817_, 1, v_a_2796_);
lean_closure_set(v___f_2817_, 2, v___f_2797_);
lean_closure_set(v___f_2817_, 3, v___f_2798_);
lean_closure_set(v___f_2817_, 4, v_a_2813_);
v___x_2818_ = lean_apply_1(v_y_2799_, v_a_2795_);
v___x_2819_ = lean_unsigned_to_nat(0u);
v___x_2820_ = 0;
v___x_2821_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_2821_, 0, lean_box(0));
lean_closure_set(v___x_2821_, 1, v___x_2818_);
v___x_2822_ = lean_io_as_task(v___x_2821_, v_prio_2800_);
v___x_2823_ = 1;
v___x_2824_ = lean_task_bind(v___x_2822_, v___f_2801_, v___x_2819_, v___x_2823_);
if (v_isShared_2816_ == 0)
{
lean_ctor_set(v___x_2815_, 0, v___x_2824_);
v___x_2826_ = v___x_2815_;
goto v_reusejp_2825_;
}
else
{
lean_object* v_reuseFailAlloc_2829_; 
v_reuseFailAlloc_2829_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2829_, 0, v___x_2824_);
v___x_2826_ = v_reuseFailAlloc_2829_;
goto v_reusejp_2825_;
}
v_reusejp_2825_:
{
lean_object* v___x_2827_; lean_object* v___x_2828_; 
v___x_2827_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2827_, 0, v___x_2826_);
v___x_2828_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2819_, v___x_2820_, v___x_2827_, v___f_2817_);
return v___x_2828_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__8___boxed(lean_object* v_a_2831_, lean_object* v_a_2832_, lean_object* v___f_2833_, lean_object* v___f_2834_, lean_object* v_y_2835_, lean_object* v_prio_2836_, lean_object* v___f_2837_, lean_object* v_x_2838_, lean_object* v___y_2839_){
_start:
{
lean_object* v_res_2840_; 
v_res_2840_ = l_Std_Async_ContextAsync_race___redArg___lam__8(v_a_2831_, v_a_2832_, v___f_2833_, v___f_2834_, v_y_2835_, v_prio_2836_, v___f_2837_, v_x_2838_);
return v_res_2840_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__9(lean_object* v_a_2841_, lean_object* v___f_2842_, lean_object* v_y_2843_, lean_object* v_prio_2844_, lean_object* v___f_2845_, lean_object* v_x_2846_, lean_object* v___f_2847_, lean_object* v_x_2848_){
_start:
{
if (lean_ptr_tag(v_x_2848_) == 0)
{
lean_object* v_a_2850_; lean_object* v___x_2852_; uint8_t v_isShared_2853_; uint8_t v_isSharedCheck_2858_; 
lean_dec_ref(v___f_2847_);
lean_dec_ref(v_x_2846_);
lean_dec_ref(v___f_2845_);
lean_dec(v_prio_2844_);
lean_dec_ref(v_y_2843_);
lean_dec_ref(v___f_2842_);
lean_dec_ref(v_a_2841_);
v_a_2850_ = lean_ctor_get(v_x_2848_, 0);
v_isSharedCheck_2858_ = !lean_is_exclusive(v_x_2848_);
if (v_isSharedCheck_2858_ == 0)
{
v___x_2852_ = v_x_2848_;
v_isShared_2853_ = v_isSharedCheck_2858_;
goto v_resetjp_2851_;
}
else
{
lean_inc(v_a_2850_);
lean_dec(v_x_2848_);
v___x_2852_ = lean_box(0);
v_isShared_2853_ = v_isSharedCheck_2858_;
goto v_resetjp_2851_;
}
v_resetjp_2851_:
{
lean_object* v___x_2855_; 
if (v_isShared_2853_ == 0)
{
v___x_2855_ = v___x_2852_;
goto v_reusejp_2854_;
}
else
{
lean_object* v_reuseFailAlloc_2857_; 
v_reuseFailAlloc_2857_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2857_, 0, v_a_2850_);
v___x_2855_ = v_reuseFailAlloc_2857_;
goto v_reusejp_2854_;
}
v_reusejp_2854_:
{
lean_object* v___x_2856_; 
v___x_2856_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2856_, 0, v___x_2855_);
return v___x_2856_;
}
}
}
else
{
lean_object* v_a_2859_; lean_object* v___x_2861_; uint8_t v_isShared_2862_; uint8_t v_isSharedCheck_2877_; 
v_a_2859_ = lean_ctor_get(v_x_2848_, 0);
v_isSharedCheck_2877_ = !lean_is_exclusive(v_x_2848_);
if (v_isSharedCheck_2877_ == 0)
{
v___x_2861_ = v_x_2848_;
v_isShared_2862_ = v_isSharedCheck_2877_;
goto v_resetjp_2860_;
}
else
{
lean_inc(v_a_2859_);
lean_dec(v_x_2848_);
v___x_2861_ = lean_box(0);
v_isShared_2862_ = v_isSharedCheck_2877_;
goto v_resetjp_2860_;
}
v_resetjp_2860_:
{
lean_object* v___f_2863_; lean_object* v___f_2864_; lean_object* v___x_2865_; lean_object* v___x_2866_; uint8_t v___x_2867_; lean_object* v___x_2868_; lean_object* v___x_2869_; uint8_t v___x_2870_; lean_object* v___x_2871_; lean_object* v___x_2873_; 
lean_inc_ref_n(v_a_2841_, 2);
lean_inc(v_a_2859_);
v___f_2863_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2863_, 0, v_a_2859_);
lean_closure_set(v___f_2863_, 1, v_a_2841_);
lean_inc(v_prio_2844_);
v___f_2864_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__8___boxed), 9, 7);
lean_closure_set(v___f_2864_, 0, v_a_2859_);
lean_closure_set(v___f_2864_, 1, v_a_2841_);
lean_closure_set(v___f_2864_, 2, v___f_2842_);
lean_closure_set(v___f_2864_, 3, v___f_2863_);
lean_closure_set(v___f_2864_, 4, v_y_2843_);
lean_closure_set(v___f_2864_, 5, v_prio_2844_);
lean_closure_set(v___f_2864_, 6, v___f_2845_);
v___x_2865_ = lean_apply_1(v_x_2846_, v_a_2841_);
v___x_2866_ = lean_unsigned_to_nat(0u);
v___x_2867_ = 0;
v___x_2868_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_2868_, 0, lean_box(0));
lean_closure_set(v___x_2868_, 1, v___x_2865_);
v___x_2869_ = lean_io_as_task(v___x_2868_, v_prio_2844_);
v___x_2870_ = 1;
v___x_2871_ = lean_task_bind(v___x_2869_, v___f_2847_, v___x_2866_, v___x_2870_);
if (v_isShared_2862_ == 0)
{
lean_ctor_set(v___x_2861_, 0, v___x_2871_);
v___x_2873_ = v___x_2861_;
goto v_reusejp_2872_;
}
else
{
lean_object* v_reuseFailAlloc_2876_; 
v_reuseFailAlloc_2876_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2876_, 0, v___x_2871_);
v___x_2873_ = v_reuseFailAlloc_2876_;
goto v_reusejp_2872_;
}
v_reusejp_2872_:
{
lean_object* v___x_2874_; lean_object* v___x_2875_; 
v___x_2874_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2874_, 0, v___x_2873_);
v___x_2875_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2866_, v___x_2867_, v___x_2874_, v___f_2864_);
return v___x_2875_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__9___boxed(lean_object* v_a_2878_, lean_object* v___f_2879_, lean_object* v_y_2880_, lean_object* v_prio_2881_, lean_object* v___f_2882_, lean_object* v_x_2883_, lean_object* v___f_2884_, lean_object* v_x_2885_, lean_object* v___y_2886_){
_start:
{
lean_object* v_res_2887_; 
v_res_2887_ = l_Std_Async_ContextAsync_race___redArg___lam__9(v_a_2878_, v___f_2879_, v_y_2880_, v_prio_2881_, v___f_2882_, v_x_2883_, v___f_2884_, v_x_2885_);
return v_res_2887_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__10(lean_object* v___f_2888_, lean_object* v_y_2889_, lean_object* v_prio_2890_, lean_object* v___f_2891_, lean_object* v_x_2892_, lean_object* v___f_2893_, lean_object* v_a_2894_, lean_object* v_x_2895_){
_start:
{
if (lean_ptr_tag(v_x_2895_) == 0)
{
lean_object* v_a_2897_; lean_object* v___x_2899_; uint8_t v_isShared_2900_; uint8_t v_isSharedCheck_2905_; 
lean_dec_ref(v_a_2894_);
lean_dec_ref(v___f_2893_);
lean_dec_ref(v_x_2892_);
lean_dec_ref(v___f_2891_);
lean_dec(v_prio_2890_);
lean_dec_ref(v_y_2889_);
lean_dec_ref(v___f_2888_);
v_a_2897_ = lean_ctor_get(v_x_2895_, 0);
v_isSharedCheck_2905_ = !lean_is_exclusive(v_x_2895_);
if (v_isSharedCheck_2905_ == 0)
{
v___x_2899_ = v_x_2895_;
v_isShared_2900_ = v_isSharedCheck_2905_;
goto v_resetjp_2898_;
}
else
{
lean_inc(v_a_2897_);
lean_dec(v_x_2895_);
v___x_2899_ = lean_box(0);
v_isShared_2900_ = v_isSharedCheck_2905_;
goto v_resetjp_2898_;
}
v_resetjp_2898_:
{
lean_object* v___x_2902_; 
if (v_isShared_2900_ == 0)
{
v___x_2902_ = v___x_2899_;
goto v_reusejp_2901_;
}
else
{
lean_object* v_reuseFailAlloc_2904_; 
v_reuseFailAlloc_2904_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2904_, 0, v_a_2897_);
v___x_2902_ = v_reuseFailAlloc_2904_;
goto v_reusejp_2901_;
}
v_reusejp_2901_:
{
lean_object* v___x_2903_; 
v___x_2903_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2903_, 0, v___x_2902_);
return v___x_2903_;
}
}
}
else
{
lean_object* v_a_2906_; lean_object* v___x_2908_; uint8_t v_isShared_2909_; uint8_t v_isSharedCheck_2919_; 
v_a_2906_ = lean_ctor_get(v_x_2895_, 0);
v_isSharedCheck_2919_ = !lean_is_exclusive(v_x_2895_);
if (v_isSharedCheck_2919_ == 0)
{
v___x_2908_ = v_x_2895_;
v_isShared_2909_ = v_isSharedCheck_2919_;
goto v_resetjp_2907_;
}
else
{
lean_inc(v_a_2906_);
lean_dec(v_x_2895_);
v___x_2908_ = lean_box(0);
v_isShared_2909_ = v_isSharedCheck_2919_;
goto v_resetjp_2907_;
}
v_resetjp_2907_:
{
lean_object* v___f_2910_; lean_object* v___x_2911_; uint8_t v___x_2912_; lean_object* v___x_2913_; lean_object* v___x_2915_; 
v___f_2910_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__9___boxed), 9, 7);
lean_closure_set(v___f_2910_, 0, v_a_2906_);
lean_closure_set(v___f_2910_, 1, v___f_2888_);
lean_closure_set(v___f_2910_, 2, v_y_2889_);
lean_closure_set(v___f_2910_, 3, v_prio_2890_);
lean_closure_set(v___f_2910_, 4, v___f_2891_);
lean_closure_set(v___f_2910_, 5, v_x_2892_);
lean_closure_set(v___f_2910_, 6, v___f_2893_);
v___x_2911_ = lean_unsigned_to_nat(0u);
v___x_2912_ = 0;
v___x_2913_ = l_Std_CancellationContext_fork(v_a_2894_);
if (v_isShared_2909_ == 0)
{
lean_ctor_set(v___x_2908_, 0, v___x_2913_);
v___x_2915_ = v___x_2908_;
goto v_reusejp_2914_;
}
else
{
lean_object* v_reuseFailAlloc_2918_; 
v_reuseFailAlloc_2918_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2918_, 0, v___x_2913_);
v___x_2915_ = v_reuseFailAlloc_2918_;
goto v_reusejp_2914_;
}
v_reusejp_2914_:
{
lean_object* v___x_2916_; lean_object* v___x_2917_; 
v___x_2916_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2916_, 0, v___x_2915_);
v___x_2917_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2911_, v___x_2912_, v___x_2916_, v___f_2910_);
return v___x_2917_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__10___boxed(lean_object* v___f_2920_, lean_object* v_y_2921_, lean_object* v_prio_2922_, lean_object* v___f_2923_, lean_object* v_x_2924_, lean_object* v___f_2925_, lean_object* v_a_2926_, lean_object* v_x_2927_, lean_object* v___y_2928_){
_start:
{
lean_object* v_res_2929_; 
v_res_2929_ = l_Std_Async_ContextAsync_race___redArg___lam__10(v___f_2920_, v_y_2921_, v_prio_2922_, v___f_2923_, v_x_2924_, v___f_2925_, v_a_2926_, v_x_2927_);
return v_res_2929_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__11(lean_object* v___f_2930_, lean_object* v_y_2931_, lean_object* v_prio_2932_, lean_object* v___f_2933_, lean_object* v_x_2934_, lean_object* v___f_2935_, lean_object* v_x_2936_){
_start:
{
if (lean_ptr_tag(v_x_2936_) == 0)
{
lean_object* v_a_2938_; lean_object* v___x_2940_; uint8_t v_isShared_2941_; uint8_t v_isSharedCheck_2946_; 
lean_dec_ref(v___f_2935_);
lean_dec_ref(v_x_2934_);
lean_dec_ref(v___f_2933_);
lean_dec(v_prio_2932_);
lean_dec_ref(v_y_2931_);
lean_dec_ref(v___f_2930_);
v_a_2938_ = lean_ctor_get(v_x_2936_, 0);
v_isSharedCheck_2946_ = !lean_is_exclusive(v_x_2936_);
if (v_isSharedCheck_2946_ == 0)
{
v___x_2940_ = v_x_2936_;
v_isShared_2941_ = v_isSharedCheck_2946_;
goto v_resetjp_2939_;
}
else
{
lean_inc(v_a_2938_);
lean_dec(v_x_2936_);
v___x_2940_ = lean_box(0);
v_isShared_2941_ = v_isSharedCheck_2946_;
goto v_resetjp_2939_;
}
v_resetjp_2939_:
{
lean_object* v___x_2943_; 
if (v_isShared_2941_ == 0)
{
v___x_2943_ = v___x_2940_;
goto v_reusejp_2942_;
}
else
{
lean_object* v_reuseFailAlloc_2945_; 
v_reuseFailAlloc_2945_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2945_, 0, v_a_2938_);
v___x_2943_ = v_reuseFailAlloc_2945_;
goto v_reusejp_2942_;
}
v_reusejp_2942_:
{
lean_object* v___x_2944_; 
v___x_2944_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2944_, 0, v___x_2943_);
return v___x_2944_;
}
}
}
else
{
lean_object* v_a_2947_; lean_object* v___x_2949_; uint8_t v_isShared_2950_; uint8_t v_isSharedCheck_2960_; 
v_a_2947_ = lean_ctor_get(v_x_2936_, 0);
v_isSharedCheck_2960_ = !lean_is_exclusive(v_x_2936_);
if (v_isSharedCheck_2960_ == 0)
{
v___x_2949_ = v_x_2936_;
v_isShared_2950_ = v_isSharedCheck_2960_;
goto v_resetjp_2948_;
}
else
{
lean_inc(v_a_2947_);
lean_dec(v_x_2936_);
v___x_2949_ = lean_box(0);
v_isShared_2950_ = v_isSharedCheck_2960_;
goto v_resetjp_2948_;
}
v_resetjp_2948_:
{
lean_object* v___f_2951_; lean_object* v___x_2952_; uint8_t v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2956_; 
lean_inc(v_a_2947_);
v___f_2951_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__10___boxed), 9, 7);
lean_closure_set(v___f_2951_, 0, v___f_2930_);
lean_closure_set(v___f_2951_, 1, v_y_2931_);
lean_closure_set(v___f_2951_, 2, v_prio_2932_);
lean_closure_set(v___f_2951_, 3, v___f_2933_);
lean_closure_set(v___f_2951_, 4, v_x_2934_);
lean_closure_set(v___f_2951_, 5, v___f_2935_);
lean_closure_set(v___f_2951_, 6, v_a_2947_);
v___x_2952_ = lean_unsigned_to_nat(0u);
v___x_2953_ = 0;
v___x_2954_ = l_Std_CancellationContext_fork(v_a_2947_);
if (v_isShared_2950_ == 0)
{
lean_ctor_set(v___x_2949_, 0, v___x_2954_);
v___x_2956_ = v___x_2949_;
goto v_reusejp_2955_;
}
else
{
lean_object* v_reuseFailAlloc_2959_; 
v_reuseFailAlloc_2959_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2959_, 0, v___x_2954_);
v___x_2956_ = v_reuseFailAlloc_2959_;
goto v_reusejp_2955_;
}
v_reusejp_2955_:
{
lean_object* v___x_2957_; lean_object* v___x_2958_; 
v___x_2957_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2957_, 0, v___x_2956_);
v___x_2958_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2952_, v___x_2953_, v___x_2957_, v___f_2951_);
return v___x_2958_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__11___boxed(lean_object* v___f_2961_, lean_object* v_y_2962_, lean_object* v_prio_2963_, lean_object* v___f_2964_, lean_object* v_x_2965_, lean_object* v___f_2966_, lean_object* v_x_2967_, lean_object* v___y_2968_){
_start:
{
lean_object* v_res_2969_; 
v_res_2969_ = l_Std_Async_ContextAsync_race___redArg___lam__11(v___f_2961_, v_y_2962_, v_prio_2963_, v___f_2964_, v_x_2965_, v___f_2966_, v_x_2967_);
return v_res_2969_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg(lean_object* v_x_2970_, lean_object* v_y_2971_, lean_object* v_prio_2972_, lean_object* v_a_2973_){
_start:
{
lean_object* v___f_2975_; lean_object* v___f_2976_; lean_object* v___f_2977_; lean_object* v___x_2978_; uint8_t v___x_2979_; lean_object* v___x_2980_; lean_object* v___x_2981_; lean_object* v___x_2982_; 
v___f_2975_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_2976_ = ((lean_object*)(l_Std_Async_ContextAsync_raceAll___redArg___closed__1));
v___f_2977_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__11___boxed), 8, 6);
lean_closure_set(v___f_2977_, 0, v___f_2976_);
lean_closure_set(v___f_2977_, 1, v_y_2971_);
lean_closure_set(v___f_2977_, 2, v_prio_2972_);
lean_closure_set(v___f_2977_, 3, v___f_2975_);
lean_closure_set(v___f_2977_, 4, v_x_2970_);
lean_closure_set(v___f_2977_, 5, v___f_2975_);
v___x_2978_ = lean_unsigned_to_nat(0u);
v___x_2979_ = 0;
lean_inc_ref(v_a_2973_);
v___x_2980_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2980_, 0, v_a_2973_);
v___x_2981_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2981_, 0, v___x_2980_);
v___x_2982_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2978_, v___x_2979_, v___x_2981_, v___f_2977_);
return v___x_2982_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___boxed(lean_object* v_x_2983_, lean_object* v_y_2984_, lean_object* v_prio_2985_, lean_object* v_a_2986_, lean_object* v_a_2987_){
_start:
{
lean_object* v_res_2988_; 
v_res_2988_ = l_Std_Async_ContextAsync_race___redArg(v_x_2983_, v_y_2984_, v_prio_2985_, v_a_2986_);
lean_dec_ref(v_a_2986_);
return v_res_2988_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race(lean_object* v_00_u03b1_2989_, lean_object* v_inst_2990_, lean_object* v_x_2991_, lean_object* v_y_2992_, lean_object* v_prio_2993_, lean_object* v_a_2994_){
_start:
{
lean_object* v___f_2996_; lean_object* v___f_2997_; lean_object* v___f_2998_; lean_object* v___x_2999_; uint8_t v___x_3000_; lean_object* v___x_3001_; lean_object* v___x_3002_; lean_object* v___x_3003_; 
v___f_2996_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_2997_ = ((lean_object*)(l_Std_Async_ContextAsync_raceAll___redArg___closed__1));
v___f_2998_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__11___boxed), 8, 6);
lean_closure_set(v___f_2998_, 0, v___f_2997_);
lean_closure_set(v___f_2998_, 1, v_y_2992_);
lean_closure_set(v___f_2998_, 2, v_prio_2993_);
lean_closure_set(v___f_2998_, 3, v___f_2996_);
lean_closure_set(v___f_2998_, 4, v_x_2991_);
lean_closure_set(v___f_2998_, 5, v___f_2996_);
v___x_2999_ = lean_unsigned_to_nat(0u);
v___x_3000_ = 0;
lean_inc_ref(v_a_2994_);
v___x_3001_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3001_, 0, v_a_2994_);
v___x_3002_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3002_, 0, v___x_3001_);
v___x_3003_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2999_, v___x_3000_, v___x_3002_, v___f_2998_);
return v___x_3003_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___boxed(lean_object* v_00_u03b1_3004_, lean_object* v_inst_3005_, lean_object* v_x_3006_, lean_object* v_y_3007_, lean_object* v_prio_3008_, lean_object* v_a_3009_, lean_object* v_a_3010_){
_start:
{
lean_object* v_res_3011_; 
v_res_3011_ = l_Std_Async_ContextAsync_race(v_00_u03b1_3004_, v_inst_3005_, v_x_3006_, v_y_3007_, v_prio_3008_, v_a_3009_);
lean_dec_ref(v_a_3009_);
lean_dec(v_inst_3005_);
return v_res_3011_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Selector_cancelled(lean_object* v_a_3012_){
_start:
{
lean_object* v___f_3014_; lean_object* v___x_3015_; uint8_t v___x_3016_; lean_object* v___x_3017_; lean_object* v___x_3018_; lean_object* v___x_3019_; 
v___f_3014_ = ((lean_object*)(l_Std_Async_ContextAsync_doneSelector___closed__0));
v___x_3015_ = lean_unsigned_to_nat(0u);
v___x_3016_ = 0;
lean_inc_ref(v_a_3012_);
v___x_3017_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3017_, 0, v_a_3012_);
v___x_3018_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3018_, 0, v___x_3017_);
v___x_3019_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3015_, v___x_3016_, v___x_3018_, v___f_3014_);
return v___x_3019_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Selector_cancelled___boxed(lean_object* v_a_3020_, lean_object* v_a_3021_){
_start:
{
lean_object* v_res_3022_; 
v_res_3022_ = l_Std_Async_Selector_cancelled(v_a_3020_);
lean_dec_ref(v_a_3020_);
return v_res_3022_;
}
}
lean_object* runtime_initialize_Std_Internal_UV(uint8_t builtin);
lean_object* runtime_initialize_Std_Async_Timer(uint8_t builtin);
lean_object* runtime_initialize_Std_Sync_CancellationContext(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Async_ContextAsync(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Internal_UV(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Async_Timer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Sync_CancellationContext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Std_Async_ContextAsync_instMonad = _init_l_Std_Async_ContextAsync_instMonad();
lean_mark_persistent(l_Std_Async_ContextAsync_instMonad);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Async_ContextAsync(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Internal_UV(uint8_t builtin);
lean_object* initialize_Std_Async_Timer(uint8_t builtin);
lean_object* initialize_Std_Sync_CancellationContext(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Async_ContextAsync(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Internal_UV(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Async_Timer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Sync_CancellationContext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Async_ContextAsync(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Async_ContextAsync(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Async_ContextAsync(builtin);
}
#ifdef __cplusplus
}
#endif
