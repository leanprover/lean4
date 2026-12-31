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
lean_object* l_Except_map___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Std_CancellationToken_wait(lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Std_Async_ContextAsync_raceAll___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__0___boxed(lean_object*);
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
static const lean_closure_object l_Std_Async_ContextAsync_raceAll___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_raceAll___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
v___x_52_ = lean_alloc_closure((void*)(l_Except_map___boxed), 5, 4);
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
lean_object* v_a_334_; lean_object* v___x_336_; uint8_t v_isShared_337_; uint8_t v_isSharedCheck_353_; 
v_a_334_ = lean_ctor_get(v_x_323_, 0);
v_isSharedCheck_353_ = !lean_is_exclusive(v_x_323_);
if (v_isSharedCheck_353_ == 0)
{
v___x_336_ = v_x_323_;
v_isShared_337_ = v_isSharedCheck_353_;
goto v_resetjp_335_;
}
else
{
lean_inc(v_a_334_);
lean_dec(v_x_323_);
v___x_336_ = lean_box(0);
v_isShared_337_ = v_isSharedCheck_353_;
goto v_resetjp_335_;
}
v_resetjp_335_:
{
lean_object* v_token_338_; lean_object* v___x_339_; uint8_t v___x_340_; lean_object* v_val_342_; lean_object* v___y_345_; uint8_t v___y_346_; 
v_token_338_ = lean_ctor_get(v_a_334_, 1);
lean_inc_ref(v_token_338_);
lean_dec(v_a_334_);
v___x_339_ = lean_unsigned_to_nat(0u);
v___x_340_ = 0;
{
struct lean_results_1 _res = l_Std_CancellationToken_wait(v_token_338_);
v___y_345_ = _res.v0;
v___y_346_ = _res.v1;
}
if (v___y_346_ == 0)
{
lean_object* v___x_348_; 
if (v_isShared_337_ == 0)
{
lean_ctor_set(v___x_336_, 0, v___y_345_);
v___x_348_ = v___x_336_;
goto v_reusejp_347_;
}
else
{
lean_object* v_reuseFailAlloc_349_; 
v_reuseFailAlloc_349_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_349_, 0, v___y_345_);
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
lean_object* v___x_351_; 
if (v_isShared_337_ == 0)
{
lean_ctor_set_tag(v___x_336_, 0);
lean_ctor_set(v___x_336_, 0, v___y_345_);
v___x_351_ = v___x_336_;
goto v_reusejp_350_;
}
else
{
lean_object* v_reuseFailAlloc_352_; 
v_reuseFailAlloc_352_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_352_, 0, v___y_345_);
v___x_351_ = v_reuseFailAlloc_352_;
goto v_reusejp_350_;
}
v_reusejp_350_:
{
v_val_342_ = v___x_351_;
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
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_awaitCancellation___lam__1___boxed(lean_object* v___f_354_, lean_object* v_x_355_, lean_object* v___y_356_){
_start:
{
lean_object* v_res_357_; 
v_res_357_ = l_Std_Async_ContextAsync_awaitCancellation___lam__1(v___f_354_, v_x_355_);
return v_res_357_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_awaitCancellation(lean_object* v_a_361_){
_start:
{
lean_object* v___f_363_; lean_object* v___x_364_; uint8_t v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; 
v___f_363_ = ((lean_object*)(l_Std_Async_ContextAsync_awaitCancellation___closed__1));
v___x_364_ = lean_unsigned_to_nat(0u);
v___x_365_ = 0;
lean_inc_ref(v_a_361_);
v___x_366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_366_, 0, v_a_361_);
v___x_367_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_367_, 0, v___x_366_);
v___x_368_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_364_, v___x_365_, v___x_367_, v___f_363_);
return v___x_368_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_awaitCancellation___boxed(lean_object* v_a_369_, lean_object* v_a_370_){
_start:
{
lean_object* v_res_371_; 
v_res_371_ = l_Std_Async_ContextAsync_awaitCancellation(v_a_369_);
lean_dec_ref(v_a_369_);
return v_res_371_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__0(lean_object* v_x_372_){
_start:
{
if (lean_ptr_tag(v_x_372_) == 0)
{
lean_object* v_a_373_; lean_object* v___x_374_; 
v_a_373_ = lean_ctor_get(v_x_372_, 0);
lean_inc(v_a_373_);
lean_dec_ref_known(v_x_372_, 1);
v___x_374_ = lean_task_pure(v_a_373_);
return v___x_374_;
}
else
{
lean_object* v_a_375_; 
v_a_375_ = lean_ctor_get(v_x_372_, 0);
lean_inc_ref(v_a_375_);
lean_dec_ref_known(v_x_372_, 1);
return v_a_375_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__4(lean_object* v_x_376_, lean_object* v_x_377_){
_start:
{
if (lean_ptr_tag(v_x_377_) == 0)
{
lean_object* v_a_379_; lean_object* v___x_381_; uint8_t v_isShared_382_; uint8_t v_isSharedCheck_387_; 
lean_dec_ref(v_x_376_);
v_a_379_ = lean_ctor_get(v_x_377_, 0);
v_isSharedCheck_387_ = !lean_is_exclusive(v_x_377_);
if (v_isSharedCheck_387_ == 0)
{
v___x_381_ = v_x_377_;
v_isShared_382_ = v_isSharedCheck_387_;
goto v_resetjp_380_;
}
else
{
lean_inc(v_a_379_);
lean_dec(v_x_377_);
v___x_381_ = lean_box(0);
v_isShared_382_ = v_isSharedCheck_387_;
goto v_resetjp_380_;
}
v_resetjp_380_:
{
lean_object* v___x_384_; 
if (v_isShared_382_ == 0)
{
v___x_384_ = v___x_381_;
goto v_reusejp_383_;
}
else
{
lean_object* v_reuseFailAlloc_386_; 
v_reuseFailAlloc_386_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_386_, 0, v_a_379_);
v___x_384_ = v_reuseFailAlloc_386_;
goto v_reusejp_383_;
}
v_reusejp_383_:
{
lean_object* v___x_385_; 
v___x_385_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_385_, 0, v___x_384_);
return v___x_385_;
}
}
}
else
{
lean_object* v___x_388_; 
lean_dec_ref_known(v_x_377_, 1);
v___x_388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_388_, 0, v_x_376_);
return v___x_388_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__4___boxed(lean_object* v_x_389_, lean_object* v_x_390_, lean_object* v___y_391_){
_start:
{
lean_object* v_res_392_; 
v_res_392_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__4(v_x_389_, v_x_390_);
return v_res_392_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__1(lean_object* v_a_393_, lean_object* v_x_394_){
_start:
{
if (lean_ptr_tag(v_x_394_) == 0)
{
lean_object* v___f_396_; lean_object* v___x_397_; lean_object* v___x_398_; uint8_t v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; 
v___f_396_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__4___boxed), 3, 1);
lean_closure_set(v___f_396_, 0, v_x_394_);
v___x_397_ = lean_box(2);
v___x_398_ = lean_unsigned_to_nat(0u);
v___x_399_ = 0;
v___x_400_ = l_Std_CancellationContext_cancel(v_a_393_, v___x_397_);
v___x_401_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_401_, 0, v___x_400_);
v___x_402_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_402_, 0, v___x_401_);
v___x_403_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_398_, v___x_399_, v___x_402_, v___f_396_);
return v___x_403_;
}
else
{
lean_object* v___x_404_; 
lean_dec_ref(v_a_393_);
v___x_404_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_404_, 0, v_x_394_);
return v___x_404_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__1___boxed(lean_object* v_a_405_, lean_object* v_x_406_, lean_object* v___y_407_){
_start:
{
lean_object* v_res_408_; 
v_res_408_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__1(v_a_405_, v_x_406_);
return v_res_408_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__2(lean_object* v_x_409_, lean_object* v_a_410_, lean_object* v___f_411_){
_start:
{
lean_object* v___x_413_; uint8_t v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; 
v___x_413_ = lean_unsigned_to_nat(0u);
v___x_414_ = 0;
v___x_415_ = lean_apply_2(v_x_409_, v_a_410_, lean_box(0));
v___x_416_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_413_, v___x_414_, v___x_415_, v___f_411_);
return v___x_416_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__2___boxed(lean_object* v_x_417_, lean_object* v_a_418_, lean_object* v___f_419_, lean_object* v___y_420_){
_start:
{
lean_object* v_res_421_; 
v_res_421_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__2(v_x_417_, v_a_418_, v___f_419_);
return v_res_421_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__5(lean_object* v___f_422_, lean_object* v___f_423_, lean_object* v___f_424_){
_start:
{
lean_object* v___x_426_; lean_object* v___x_427_; uint8_t v___x_428_; lean_object* v___x_429_; lean_object* v___y_431_; 
v___x_426_ = lean_alloc_closure((void*)(l_Except_map___boxed), 5, 4);
lean_closure_set(v___x_426_, 0, lean_box(0));
lean_closure_set(v___x_426_, 1, lean_box(0));
lean_closure_set(v___x_426_, 2, lean_box(0));
lean_closure_set(v___x_426_, 3, v___f_422_);
v___x_427_ = lean_unsigned_to_nat(0u);
v___x_428_ = 0;
v___x_429_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___f_423_, v___f_424_, v___x_427_, v___x_428_);
if (lean_ptr_tag(v___x_429_) == 0)
{
lean_object* v_a_433_; 
lean_dec_ref(v___x_426_);
v_a_433_ = lean_ctor_get(v___x_429_, 0);
lean_inc(v_a_433_);
lean_dec_ref_known(v___x_429_, 1);
if (lean_obj_tag(v_a_433_) == 0)
{
lean_object* v_a_434_; lean_object* v___x_436_; uint8_t v_isShared_437_; uint8_t v_isSharedCheck_441_; 
v_a_434_ = lean_ctor_get(v_a_433_, 0);
v_isSharedCheck_441_ = !lean_is_exclusive(v_a_433_);
if (v_isSharedCheck_441_ == 0)
{
v___x_436_ = v_a_433_;
v_isShared_437_ = v_isSharedCheck_441_;
goto v_resetjp_435_;
}
else
{
lean_inc(v_a_434_);
lean_dec(v_a_433_);
v___x_436_ = lean_box(0);
v_isShared_437_ = v_isSharedCheck_441_;
goto v_resetjp_435_;
}
v_resetjp_435_:
{
lean_object* v___x_439_; 
if (v_isShared_437_ == 0)
{
v___x_439_ = v___x_436_;
goto v_reusejp_438_;
}
else
{
lean_object* v_reuseFailAlloc_440_; 
v_reuseFailAlloc_440_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_440_, 0, v_a_434_);
v___x_439_ = v_reuseFailAlloc_440_;
goto v_reusejp_438_;
}
v_reusejp_438_:
{
v___y_431_ = v___x_439_;
goto v___jp_430_;
}
}
}
else
{
lean_object* v_a_442_; lean_object* v___x_444_; uint8_t v_isShared_445_; uint8_t v_isSharedCheck_450_; 
v_a_442_ = lean_ctor_get(v_a_433_, 0);
v_isSharedCheck_450_ = !lean_is_exclusive(v_a_433_);
if (v_isSharedCheck_450_ == 0)
{
v___x_444_ = v_a_433_;
v_isShared_445_ = v_isSharedCheck_450_;
goto v_resetjp_443_;
}
else
{
lean_inc(v_a_442_);
lean_dec(v_a_433_);
v___x_444_ = lean_box(0);
v_isShared_445_ = v_isSharedCheck_450_;
goto v_resetjp_443_;
}
v_resetjp_443_:
{
lean_object* v_fst_446_; lean_object* v___x_448_; 
v_fst_446_ = lean_ctor_get(v_a_442_, 0);
lean_inc(v_fst_446_);
lean_dec(v_a_442_);
if (v_isShared_445_ == 0)
{
lean_ctor_set(v___x_444_, 0, v_fst_446_);
v___x_448_ = v___x_444_;
goto v_reusejp_447_;
}
else
{
lean_object* v_reuseFailAlloc_449_; 
v_reuseFailAlloc_449_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_449_, 0, v_fst_446_);
v___x_448_ = v_reuseFailAlloc_449_;
goto v_reusejp_447_;
}
v_reusejp_447_:
{
v___y_431_ = v___x_448_;
goto v___jp_430_;
}
}
}
}
else
{
lean_object* v_a_451_; lean_object* v___x_453_; uint8_t v_isShared_454_; uint8_t v_isSharedCheck_459_; 
v_a_451_ = lean_ctor_get(v___x_429_, 0);
v_isSharedCheck_459_ = !lean_is_exclusive(v___x_429_);
if (v_isSharedCheck_459_ == 0)
{
v___x_453_ = v___x_429_;
v_isShared_454_ = v_isSharedCheck_459_;
goto v_resetjp_452_;
}
else
{
lean_inc(v_a_451_);
lean_dec(v___x_429_);
v___x_453_ = lean_box(0);
v_isShared_454_ = v_isSharedCheck_459_;
goto v_resetjp_452_;
}
v_resetjp_452_:
{
lean_object* v___x_455_; lean_object* v___x_457_; 
v___x_455_ = lean_task_map(v___x_426_, v_a_451_, v___x_427_, v___x_428_);
if (v_isShared_454_ == 0)
{
lean_ctor_set(v___x_453_, 0, v___x_455_);
v___x_457_ = v___x_453_;
goto v_reusejp_456_;
}
else
{
lean_object* v_reuseFailAlloc_458_; 
v_reuseFailAlloc_458_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_458_, 0, v___x_455_);
v___x_457_ = v_reuseFailAlloc_458_;
goto v_reusejp_456_;
}
v_reusejp_456_:
{
return v___x_457_;
}
}
}
v___jp_430_:
{
lean_object* v___x_432_; 
v___x_432_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_432_, 0, v___y_431_);
return v___x_432_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__5___boxed(lean_object* v___f_460_, lean_object* v___f_461_, lean_object* v___f_462_, lean_object* v___y_463_){
_start:
{
lean_object* v_res_464_; 
v_res_464_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__5(v___f_460_, v___f_461_, v___f_462_);
return v_res_464_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__6(lean_object* v_a_465_, lean_object* v___x_466_, lean_object* v_x_467_){
_start:
{
if (lean_ptr_tag(v_x_467_) == 0)
{
lean_object* v___f_469_; lean_object* v___x_470_; uint8_t v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; 
v___f_469_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__4___boxed), 3, 1);
lean_closure_set(v___f_469_, 0, v_x_467_);
v___x_470_ = lean_unsigned_to_nat(0u);
v___x_471_ = 0;
v___x_472_ = l_Std_CancellationContext_cancel(v_a_465_, v___x_466_);
v___x_473_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_473_, 0, v___x_472_);
v___x_474_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_474_, 0, v___x_473_);
v___x_475_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_470_, v___x_471_, v___x_474_, v___f_469_);
return v___x_475_;
}
else
{
lean_object* v___x_476_; 
lean_dec(v___x_466_);
lean_dec_ref(v_a_465_);
v___x_476_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_476_, 0, v_x_467_);
return v___x_476_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__6___boxed(lean_object* v_a_477_, lean_object* v___x_478_, lean_object* v_x_479_, lean_object* v___y_480_){
_start:
{
lean_object* v_res_481_; 
v_res_481_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__6(v_a_477_, v___x_478_, v_x_479_);
return v_res_481_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__3(lean_object* v_y_482_, lean_object* v_a_483_, lean_object* v___f_484_){
_start:
{
lean_object* v___x_486_; uint8_t v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; 
v___x_486_ = lean_unsigned_to_nat(0u);
v___x_487_ = 0;
v___x_488_ = lean_apply_2(v_y_482_, v_a_483_, lean_box(0));
v___x_489_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_486_, v___x_487_, v___x_488_, v___f_484_);
return v___x_489_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__3___boxed(lean_object* v_y_490_, lean_object* v_a_491_, lean_object* v___f_492_, lean_object* v___y_493_){
_start:
{
lean_object* v_res_494_; 
v_res_494_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__3(v_y_490_, v_a_491_, v___f_492_);
return v_res_494_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__9(lean_object* v_a_495_, lean_object* v_x_496_){
_start:
{
if (lean_ptr_tag(v_x_496_) == 0)
{
lean_object* v_a_498_; lean_object* v___x_500_; uint8_t v_isShared_501_; uint8_t v_isSharedCheck_506_; 
lean_dec(v_a_495_);
v_a_498_ = lean_ctor_get(v_x_496_, 0);
v_isSharedCheck_506_ = !lean_is_exclusive(v_x_496_);
if (v_isSharedCheck_506_ == 0)
{
v___x_500_ = v_x_496_;
v_isShared_501_ = v_isSharedCheck_506_;
goto v_resetjp_499_;
}
else
{
lean_inc(v_a_498_);
lean_dec(v_x_496_);
v___x_500_ = lean_box(0);
v_isShared_501_ = v_isSharedCheck_506_;
goto v_resetjp_499_;
}
v_resetjp_499_:
{
lean_object* v___x_503_; 
if (v_isShared_501_ == 0)
{
v___x_503_ = v___x_500_;
goto v_reusejp_502_;
}
else
{
lean_object* v_reuseFailAlloc_505_; 
v_reuseFailAlloc_505_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_505_, 0, v_a_498_);
v___x_503_ = v_reuseFailAlloc_505_;
goto v_reusejp_502_;
}
v_reusejp_502_:
{
lean_object* v___x_504_; 
v___x_504_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_504_, 0, v___x_503_);
return v___x_504_;
}
}
}
else
{
lean_object* v_a_507_; lean_object* v___x_509_; uint8_t v_isShared_510_; uint8_t v_isSharedCheck_516_; 
v_a_507_ = lean_ctor_get(v_x_496_, 0);
v_isSharedCheck_516_ = !lean_is_exclusive(v_x_496_);
if (v_isSharedCheck_516_ == 0)
{
v___x_509_ = v_x_496_;
v_isShared_510_ = v_isSharedCheck_516_;
goto v_resetjp_508_;
}
else
{
lean_inc(v_a_507_);
lean_dec(v_x_496_);
v___x_509_ = lean_box(0);
v_isShared_510_ = v_isSharedCheck_516_;
goto v_resetjp_508_;
}
v_resetjp_508_:
{
lean_object* v___x_511_; lean_object* v___x_513_; 
v___x_511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_511_, 0, v_a_495_);
lean_ctor_set(v___x_511_, 1, v_a_507_);
if (v_isShared_510_ == 0)
{
lean_ctor_set(v___x_509_, 0, v___x_511_);
v___x_513_ = v___x_509_;
goto v_reusejp_512_;
}
else
{
lean_object* v_reuseFailAlloc_515_; 
v_reuseFailAlloc_515_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_515_, 0, v___x_511_);
v___x_513_ = v_reuseFailAlloc_515_;
goto v_reusejp_512_;
}
v_reusejp_512_:
{
lean_object* v___x_514_; 
v___x_514_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_514_, 0, v___x_513_);
return v___x_514_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__9___boxed(lean_object* v_a_517_, lean_object* v_x_518_, lean_object* v___y_519_){
_start:
{
lean_object* v_res_520_; 
v_res_520_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__9(v_a_517_, v_x_518_);
return v_res_520_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__7(lean_object* v_a_521_, lean_object* v_x_522_){
_start:
{
if (lean_ptr_tag(v_x_522_) == 0)
{
lean_object* v_a_524_; lean_object* v___x_526_; uint8_t v_isShared_527_; uint8_t v_isSharedCheck_532_; 
lean_dec_ref(v_a_521_);
v_a_524_ = lean_ctor_get(v_x_522_, 0);
v_isSharedCheck_532_ = !lean_is_exclusive(v_x_522_);
if (v_isSharedCheck_532_ == 0)
{
v___x_526_ = v_x_522_;
v_isShared_527_ = v_isSharedCheck_532_;
goto v_resetjp_525_;
}
else
{
lean_inc(v_a_524_);
lean_dec(v_x_522_);
v___x_526_ = lean_box(0);
v_isShared_527_ = v_isSharedCheck_532_;
goto v_resetjp_525_;
}
v_resetjp_525_:
{
lean_object* v___x_529_; 
if (v_isShared_527_ == 0)
{
v___x_529_ = v___x_526_;
goto v_reusejp_528_;
}
else
{
lean_object* v_reuseFailAlloc_531_; 
v_reuseFailAlloc_531_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_531_, 0, v_a_524_);
v___x_529_ = v_reuseFailAlloc_531_;
goto v_reusejp_528_;
}
v_reusejp_528_:
{
lean_object* v___x_530_; 
v___x_530_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_530_, 0, v___x_529_);
return v___x_530_;
}
}
}
else
{
lean_object* v_a_533_; lean_object* v___f_534_; lean_object* v___x_535_; uint8_t v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; 
v_a_533_ = lean_ctor_get(v_x_522_, 0);
lean_inc(v_a_533_);
lean_dec_ref_known(v_x_522_, 1);
v___f_534_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__9___boxed), 3, 1);
lean_closure_set(v___f_534_, 0, v_a_533_);
v___x_535_ = lean_unsigned_to_nat(0u);
v___x_536_ = 0;
v___x_537_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_537_, 0, v_a_521_);
v___x_538_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_535_, v___x_536_, v___x_537_, v___f_534_);
return v___x_538_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__7___boxed(lean_object* v_a_539_, lean_object* v_x_540_, lean_object* v___y_541_){
_start:
{
lean_object* v_res_542_; 
v_res_542_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__7(v_a_539_, v_x_540_);
return v_res_542_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__8(lean_object* v_a_543_, lean_object* v_x_544_){
_start:
{
if (lean_ptr_tag(v_x_544_) == 0)
{
lean_object* v_a_546_; lean_object* v___x_548_; uint8_t v_isShared_549_; uint8_t v_isSharedCheck_554_; 
lean_dec_ref(v_a_543_);
v_a_546_ = lean_ctor_get(v_x_544_, 0);
v_isSharedCheck_554_ = !lean_is_exclusive(v_x_544_);
if (v_isSharedCheck_554_ == 0)
{
v___x_548_ = v_x_544_;
v_isShared_549_ = v_isSharedCheck_554_;
goto v_resetjp_547_;
}
else
{
lean_inc(v_a_546_);
lean_dec(v_x_544_);
v___x_548_ = lean_box(0);
v_isShared_549_ = v_isSharedCheck_554_;
goto v_resetjp_547_;
}
v_resetjp_547_:
{
lean_object* v___x_551_; 
if (v_isShared_549_ == 0)
{
v___x_551_ = v___x_548_;
goto v_reusejp_550_;
}
else
{
lean_object* v_reuseFailAlloc_553_; 
v_reuseFailAlloc_553_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_553_, 0, v_a_546_);
v___x_551_ = v_reuseFailAlloc_553_;
goto v_reusejp_550_;
}
v_reusejp_550_:
{
lean_object* v___x_552_; 
v___x_552_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_552_, 0, v___x_551_);
return v___x_552_;
}
}
}
else
{
lean_object* v_a_555_; lean_object* v___f_556_; lean_object* v___x_557_; uint8_t v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; 
v_a_555_ = lean_ctor_get(v_x_544_, 0);
lean_inc(v_a_555_);
lean_dec_ref_known(v_x_544_, 1);
v___f_556_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__7___boxed), 3, 1);
lean_closure_set(v___f_556_, 0, v_a_555_);
v___x_557_ = lean_unsigned_to_nat(0u);
v___x_558_ = 0;
v___x_559_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_559_, 0, v_a_543_);
v___x_560_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_557_, v___x_558_, v___x_559_, v___f_556_);
return v___x_560_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__8___boxed(lean_object* v_a_561_, lean_object* v_x_562_, lean_object* v___y_563_){
_start:
{
lean_object* v_res_564_; 
v_res_564_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__8(v_a_561_, v_x_562_);
return v_res_564_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__10(lean_object* v___f_565_, lean_object* v_prio_566_, lean_object* v___f_567_, lean_object* v_x_568_){
_start:
{
if (lean_ptr_tag(v_x_568_) == 0)
{
lean_object* v_a_570_; lean_object* v___x_572_; uint8_t v_isShared_573_; uint8_t v_isSharedCheck_578_; 
lean_dec_ref(v___f_567_);
lean_dec(v_prio_566_);
lean_dec_ref(v___f_565_);
v_a_570_ = lean_ctor_get(v_x_568_, 0);
v_isSharedCheck_578_ = !lean_is_exclusive(v_x_568_);
if (v_isSharedCheck_578_ == 0)
{
v___x_572_ = v_x_568_;
v_isShared_573_ = v_isSharedCheck_578_;
goto v_resetjp_571_;
}
else
{
lean_inc(v_a_570_);
lean_dec(v_x_568_);
v___x_572_ = lean_box(0);
v_isShared_573_ = v_isSharedCheck_578_;
goto v_resetjp_571_;
}
v_resetjp_571_:
{
lean_object* v___x_575_; 
if (v_isShared_573_ == 0)
{
v___x_575_ = v___x_572_;
goto v_reusejp_574_;
}
else
{
lean_object* v_reuseFailAlloc_577_; 
v_reuseFailAlloc_577_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_577_, 0, v_a_570_);
v___x_575_ = v_reuseFailAlloc_577_;
goto v_reusejp_574_;
}
v_reusejp_574_:
{
lean_object* v___x_576_; 
v___x_576_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_576_, 0, v___x_575_);
return v___x_576_;
}
}
}
else
{
lean_object* v_a_579_; lean_object* v___x_581_; uint8_t v_isShared_582_; uint8_t v_isSharedCheck_595_; 
v_a_579_ = lean_ctor_get(v_x_568_, 0);
v_isSharedCheck_595_ = !lean_is_exclusive(v_x_568_);
if (v_isSharedCheck_595_ == 0)
{
v___x_581_ = v_x_568_;
v_isShared_582_ = v_isSharedCheck_595_;
goto v_resetjp_580_;
}
else
{
lean_inc(v_a_579_);
lean_dec(v_x_568_);
v___x_581_ = lean_box(0);
v_isShared_582_ = v_isSharedCheck_595_;
goto v_resetjp_580_;
}
v_resetjp_580_:
{
lean_object* v___f_583_; lean_object* v___x_584_; uint8_t v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; uint8_t v___x_588_; lean_object* v___x_589_; lean_object* v___x_591_; 
v___f_583_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__8___boxed), 3, 1);
lean_closure_set(v___f_583_, 0, v_a_579_);
v___x_584_ = lean_unsigned_to_nat(0u);
v___x_585_ = 0;
v___x_586_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_586_, 0, lean_box(0));
lean_closure_set(v___x_586_, 1, v___f_565_);
v___x_587_ = lean_io_as_task(v___x_586_, v_prio_566_);
v___x_588_ = 1;
v___x_589_ = lean_task_bind(v___x_587_, v___f_567_, v___x_584_, v___x_588_);
if (v_isShared_582_ == 0)
{
lean_ctor_set(v___x_581_, 0, v___x_589_);
v___x_591_ = v___x_581_;
goto v_reusejp_590_;
}
else
{
lean_object* v_reuseFailAlloc_594_; 
v_reuseFailAlloc_594_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_594_, 0, v___x_589_);
v___x_591_ = v_reuseFailAlloc_594_;
goto v_reusejp_590_;
}
v_reusejp_590_:
{
lean_object* v___x_592_; lean_object* v___x_593_; 
v___x_592_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_592_, 0, v___x_591_);
v___x_593_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_584_, v___x_585_, v___x_592_, v___f_583_);
return v___x_593_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__10___boxed(lean_object* v___f_596_, lean_object* v_prio_597_, lean_object* v___f_598_, lean_object* v_x_599_, lean_object* v___y_600_){
_start:
{
lean_object* v_res_601_; 
v_res_601_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__10(v___f_596_, v_prio_597_, v___f_598_, v_x_599_);
return v_res_601_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__11(lean_object* v_x_602_, lean_object* v_x_603_){
_start:
{
if (lean_ptr_tag(v_x_603_) == 0)
{
lean_object* v_a_605_; lean_object* v___x_607_; uint8_t v_isShared_608_; uint8_t v_isSharedCheck_613_; 
lean_dec_ref(v_x_602_);
v_a_605_ = lean_ctor_get(v_x_603_, 0);
v_isSharedCheck_613_ = !lean_is_exclusive(v_x_603_);
if (v_isSharedCheck_613_ == 0)
{
v___x_607_ = v_x_603_;
v_isShared_608_ = v_isSharedCheck_613_;
goto v_resetjp_606_;
}
else
{
lean_inc(v_a_605_);
lean_dec(v_x_603_);
v___x_607_ = lean_box(0);
v_isShared_608_ = v_isSharedCheck_613_;
goto v_resetjp_606_;
}
v_resetjp_606_:
{
lean_object* v___x_610_; 
if (v_isShared_608_ == 0)
{
v___x_610_ = v___x_607_;
goto v_reusejp_609_;
}
else
{
lean_object* v_reuseFailAlloc_612_; 
v_reuseFailAlloc_612_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_612_, 0, v_a_605_);
v___x_610_ = v_reuseFailAlloc_612_;
goto v_reusejp_609_;
}
v_reusejp_609_:
{
lean_object* v___x_611_; 
v___x_611_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_611_, 0, v___x_610_);
return v___x_611_;
}
}
}
else
{
lean_object* v___x_614_; 
lean_dec_ref_known(v_x_603_, 1);
v___x_614_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_614_, 0, v_x_602_);
return v___x_614_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__11___boxed(lean_object* v_x_615_, lean_object* v_x_616_, lean_object* v___y_617_){
_start:
{
lean_object* v_res_618_; 
v_res_618_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__11(v_x_615_, v_x_616_);
return v_res_618_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__12(lean_object* v_a_619_, lean_object* v___x_620_, lean_object* v_x_621_){
_start:
{
if (lean_ptr_tag(v_x_621_) == 0)
{
lean_object* v___x_623_; 
lean_dec(v___x_620_);
lean_dec_ref(v_a_619_);
v___x_623_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_623_, 0, v_x_621_);
return v___x_623_;
}
else
{
lean_object* v___f_624_; lean_object* v___x_625_; uint8_t v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; 
v___f_624_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__11___boxed), 3, 1);
lean_closure_set(v___f_624_, 0, v_x_621_);
v___x_625_ = lean_unsigned_to_nat(0u);
v___x_626_ = 0;
v___x_627_ = l_Std_CancellationContext_cancel(v_a_619_, v___x_620_);
v___x_628_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_628_, 0, v___x_627_);
v___x_629_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_629_, 0, v___x_628_);
v___x_630_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_625_, v___x_626_, v___x_629_, v___f_624_);
return v___x_630_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__12___boxed(lean_object* v_a_631_, lean_object* v___x_632_, lean_object* v_x_633_, lean_object* v___y_634_){
_start:
{
lean_object* v_res_635_; 
v_res_635_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__12(v_a_631_, v___x_632_, v_x_633_);
return v_res_635_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__13(lean_object* v_a_636_, lean_object* v___f_637_, lean_object* v___f_638_, lean_object* v_a_639_, lean_object* v_y_640_, lean_object* v___f_641_, lean_object* v_prio_642_, lean_object* v___f_643_, lean_object* v___f_644_, lean_object* v_x_645_){
_start:
{
if (lean_ptr_tag(v_x_645_) == 0)
{
lean_object* v_a_647_; lean_object* v___x_649_; uint8_t v_isShared_650_; uint8_t v_isSharedCheck_655_; 
lean_dec_ref(v___f_644_);
lean_dec_ref(v___f_643_);
lean_dec(v_prio_642_);
lean_dec(v___f_641_);
lean_dec_ref(v_y_640_);
lean_dec_ref(v_a_639_);
lean_dec_ref(v___f_638_);
lean_dec(v___f_637_);
lean_dec_ref(v_a_636_);
v_a_647_ = lean_ctor_get(v_x_645_, 0);
v_isSharedCheck_655_ = !lean_is_exclusive(v_x_645_);
if (v_isSharedCheck_655_ == 0)
{
v___x_649_ = v_x_645_;
v_isShared_650_ = v_isSharedCheck_655_;
goto v_resetjp_648_;
}
else
{
lean_inc(v_a_647_);
lean_dec(v_x_645_);
v___x_649_ = lean_box(0);
v_isShared_650_ = v_isSharedCheck_655_;
goto v_resetjp_648_;
}
v_resetjp_648_:
{
lean_object* v___x_652_; 
if (v_isShared_650_ == 0)
{
v___x_652_ = v___x_649_;
goto v_reusejp_651_;
}
else
{
lean_object* v_reuseFailAlloc_654_; 
v_reuseFailAlloc_654_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_654_, 0, v_a_647_);
v___x_652_ = v_reuseFailAlloc_654_;
goto v_reusejp_651_;
}
v_reusejp_651_:
{
lean_object* v___x_653_; 
v___x_653_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_653_, 0, v___x_652_);
return v___x_653_;
}
}
}
else
{
lean_object* v_a_656_; lean_object* v___x_658_; uint8_t v_isShared_659_; uint8_t v_isSharedCheck_681_; 
v_a_656_ = lean_ctor_get(v_x_645_, 0);
v_isSharedCheck_681_ = !lean_is_exclusive(v_x_645_);
if (v_isSharedCheck_681_ == 0)
{
v___x_658_ = v_x_645_;
v_isShared_659_ = v_isSharedCheck_681_;
goto v_resetjp_657_;
}
else
{
lean_inc(v_a_656_);
lean_dec(v_x_645_);
v___x_658_ = lean_box(0);
v_isShared_659_ = v_isSharedCheck_681_;
goto v_resetjp_657_;
}
v_resetjp_657_:
{
lean_object* v___x_660_; lean_object* v___f_661_; lean_object* v___f_662_; lean_object* v___f_663_; lean_object* v___f_664_; lean_object* v___f_665_; lean_object* v___f_666_; lean_object* v___f_667_; lean_object* v___f_668_; lean_object* v___x_669_; uint8_t v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; uint8_t v___x_673_; lean_object* v___x_674_; lean_object* v___x_676_; 
v___x_660_ = lean_box(2);
v___f_661_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_run___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_661_, 0, v_a_636_);
lean_closure_set(v___f_661_, 1, v___x_660_);
v___f_662_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__5___boxed), 4, 3);
lean_closure_set(v___f_662_, 0, v___f_637_);
lean_closure_set(v___f_662_, 1, v___f_638_);
lean_closure_set(v___f_662_, 2, v___f_661_);
lean_inc_ref(v_a_639_);
v___f_663_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__6___boxed), 4, 2);
lean_closure_set(v___f_663_, 0, v_a_639_);
lean_closure_set(v___f_663_, 1, v___x_660_);
lean_inc(v_a_656_);
v___f_664_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__3___boxed), 4, 3);
lean_closure_set(v___f_664_, 0, v_y_640_);
lean_closure_set(v___f_664_, 1, v_a_656_);
lean_closure_set(v___f_664_, 2, v___f_663_);
v___f_665_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_run___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_665_, 0, v_a_656_);
lean_closure_set(v___f_665_, 1, v___x_660_);
v___f_666_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__5___boxed), 4, 3);
lean_closure_set(v___f_666_, 0, v___f_641_);
lean_closure_set(v___f_666_, 1, v___f_664_);
lean_closure_set(v___f_666_, 2, v___f_665_);
lean_inc(v_prio_642_);
v___f_667_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__10___boxed), 5, 3);
lean_closure_set(v___f_667_, 0, v___f_666_);
lean_closure_set(v___f_667_, 1, v_prio_642_);
lean_closure_set(v___f_667_, 2, v___f_643_);
v___f_668_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__12___boxed), 4, 2);
lean_closure_set(v___f_668_, 0, v_a_639_);
lean_closure_set(v___f_668_, 1, v___x_660_);
v___x_669_ = lean_unsigned_to_nat(0u);
v___x_670_ = 0;
v___x_671_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_671_, 0, lean_box(0));
lean_closure_set(v___x_671_, 1, v___f_662_);
v___x_672_ = lean_io_as_task(v___x_671_, v_prio_642_);
v___x_673_ = 1;
v___x_674_ = lean_task_bind(v___x_672_, v___f_644_, v___x_669_, v___x_673_);
if (v_isShared_659_ == 0)
{
lean_ctor_set(v___x_658_, 0, v___x_674_);
v___x_676_ = v___x_658_;
goto v_reusejp_675_;
}
else
{
lean_object* v_reuseFailAlloc_680_; 
v_reuseFailAlloc_680_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_680_, 0, v___x_674_);
v___x_676_ = v_reuseFailAlloc_680_;
goto v_reusejp_675_;
}
v_reusejp_675_:
{
lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; 
v___x_677_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_677_, 0, v___x_676_);
v___x_678_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_669_, v___x_670_, v___x_677_, v___f_667_);
v___x_679_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_669_, v___x_670_, v___x_678_, v___f_668_);
return v___x_679_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__13___boxed(lean_object* v_a_682_, lean_object* v___f_683_, lean_object* v___f_684_, lean_object* v_a_685_, lean_object* v_y_686_, lean_object* v___f_687_, lean_object* v_prio_688_, lean_object* v___f_689_, lean_object* v___f_690_, lean_object* v_x_691_, lean_object* v___y_692_){
_start:
{
lean_object* v_res_693_; 
v_res_693_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__13(v_a_682_, v___f_683_, v___f_684_, v_a_685_, v_y_686_, v___f_687_, v_prio_688_, v___f_689_, v___f_690_, v_x_691_);
return v_res_693_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__14(lean_object* v_x_694_, lean_object* v___f_695_, lean_object* v___f_696_, lean_object* v_a_697_, lean_object* v_y_698_, lean_object* v___f_699_, lean_object* v_prio_700_, lean_object* v___f_701_, lean_object* v___f_702_, lean_object* v_x_703_){
_start:
{
if (lean_ptr_tag(v_x_703_) == 0)
{
lean_object* v_a_705_; lean_object* v___x_707_; uint8_t v_isShared_708_; uint8_t v_isSharedCheck_713_; 
lean_dec_ref(v___f_702_);
lean_dec_ref(v___f_701_);
lean_dec(v_prio_700_);
lean_dec(v___f_699_);
lean_dec_ref(v_y_698_);
lean_dec_ref(v_a_697_);
lean_dec(v___f_696_);
lean_dec_ref(v___f_695_);
lean_dec_ref(v_x_694_);
v_a_705_ = lean_ctor_get(v_x_703_, 0);
v_isSharedCheck_713_ = !lean_is_exclusive(v_x_703_);
if (v_isSharedCheck_713_ == 0)
{
v___x_707_ = v_x_703_;
v_isShared_708_ = v_isSharedCheck_713_;
goto v_resetjp_706_;
}
else
{
lean_inc(v_a_705_);
lean_dec(v_x_703_);
v___x_707_ = lean_box(0);
v_isShared_708_ = v_isSharedCheck_713_;
goto v_resetjp_706_;
}
v_resetjp_706_:
{
lean_object* v___x_710_; 
if (v_isShared_708_ == 0)
{
v___x_710_ = v___x_707_;
goto v_reusejp_709_;
}
else
{
lean_object* v_reuseFailAlloc_712_; 
v_reuseFailAlloc_712_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_712_, 0, v_a_705_);
v___x_710_ = v_reuseFailAlloc_712_;
goto v_reusejp_709_;
}
v_reusejp_709_:
{
lean_object* v___x_711_; 
v___x_711_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_711_, 0, v___x_710_);
return v___x_711_;
}
}
}
else
{
lean_object* v_a_714_; lean_object* v___x_716_; uint8_t v_isShared_717_; uint8_t v_isSharedCheck_728_; 
v_a_714_ = lean_ctor_get(v_x_703_, 0);
v_isSharedCheck_728_ = !lean_is_exclusive(v_x_703_);
if (v_isSharedCheck_728_ == 0)
{
v___x_716_ = v_x_703_;
v_isShared_717_ = v_isSharedCheck_728_;
goto v_resetjp_715_;
}
else
{
lean_inc(v_a_714_);
lean_dec(v_x_703_);
v___x_716_ = lean_box(0);
v_isShared_717_ = v_isSharedCheck_728_;
goto v_resetjp_715_;
}
v_resetjp_715_:
{
lean_object* v___f_718_; lean_object* v___f_719_; lean_object* v___x_720_; uint8_t v___x_721_; lean_object* v___x_722_; lean_object* v___x_724_; 
lean_inc(v_a_714_);
v___f_718_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__2___boxed), 4, 3);
lean_closure_set(v___f_718_, 0, v_x_694_);
lean_closure_set(v___f_718_, 1, v_a_714_);
lean_closure_set(v___f_718_, 2, v___f_695_);
lean_inc_ref(v_a_697_);
v___f_719_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__13___boxed), 11, 9);
lean_closure_set(v___f_719_, 0, v_a_714_);
lean_closure_set(v___f_719_, 1, v___f_696_);
lean_closure_set(v___f_719_, 2, v___f_718_);
lean_closure_set(v___f_719_, 3, v_a_697_);
lean_closure_set(v___f_719_, 4, v_y_698_);
lean_closure_set(v___f_719_, 5, v___f_699_);
lean_closure_set(v___f_719_, 6, v_prio_700_);
lean_closure_set(v___f_719_, 7, v___f_701_);
lean_closure_set(v___f_719_, 8, v___f_702_);
v___x_720_ = lean_unsigned_to_nat(0u);
v___x_721_ = 0;
v___x_722_ = l_Std_CancellationContext_fork(v_a_697_);
if (v_isShared_717_ == 0)
{
lean_ctor_set(v___x_716_, 0, v___x_722_);
v___x_724_ = v___x_716_;
goto v_reusejp_723_;
}
else
{
lean_object* v_reuseFailAlloc_727_; 
v_reuseFailAlloc_727_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_727_, 0, v___x_722_);
v___x_724_ = v_reuseFailAlloc_727_;
goto v_reusejp_723_;
}
v_reusejp_723_:
{
lean_object* v___x_725_; lean_object* v___x_726_; 
v___x_725_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_725_, 0, v___x_724_);
v___x_726_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_720_, v___x_721_, v___x_725_, v___f_719_);
return v___x_726_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__14___boxed(lean_object* v_x_729_, lean_object* v___f_730_, lean_object* v___f_731_, lean_object* v_a_732_, lean_object* v_y_733_, lean_object* v___f_734_, lean_object* v_prio_735_, lean_object* v___f_736_, lean_object* v___f_737_, lean_object* v_x_738_, lean_object* v___y_739_){
_start:
{
lean_object* v_res_740_; 
v_res_740_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__14(v_x_729_, v___f_730_, v___f_731_, v_a_732_, v_y_733_, v___f_734_, v_prio_735_, v___f_736_, v___f_737_, v_x_738_);
return v_res_740_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__15(lean_object* v_x_741_, lean_object* v___f_742_, lean_object* v_y_743_, lean_object* v___f_744_, lean_object* v_prio_745_, lean_object* v___f_746_, lean_object* v___f_747_, lean_object* v_x_748_){
_start:
{
if (lean_ptr_tag(v_x_748_) == 0)
{
lean_object* v_a_750_; lean_object* v___x_752_; uint8_t v_isShared_753_; uint8_t v_isSharedCheck_758_; 
lean_dec_ref(v___f_747_);
lean_dec_ref(v___f_746_);
lean_dec(v_prio_745_);
lean_dec(v___f_744_);
lean_dec_ref(v_y_743_);
lean_dec(v___f_742_);
lean_dec_ref(v_x_741_);
v_a_750_ = lean_ctor_get(v_x_748_, 0);
v_isSharedCheck_758_ = !lean_is_exclusive(v_x_748_);
if (v_isSharedCheck_758_ == 0)
{
v___x_752_ = v_x_748_;
v_isShared_753_ = v_isSharedCheck_758_;
goto v_resetjp_751_;
}
else
{
lean_inc(v_a_750_);
lean_dec(v_x_748_);
v___x_752_ = lean_box(0);
v_isShared_753_ = v_isSharedCheck_758_;
goto v_resetjp_751_;
}
v_resetjp_751_:
{
lean_object* v___x_755_; 
if (v_isShared_753_ == 0)
{
v___x_755_ = v___x_752_;
goto v_reusejp_754_;
}
else
{
lean_object* v_reuseFailAlloc_757_; 
v_reuseFailAlloc_757_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_757_, 0, v_a_750_);
v___x_755_ = v_reuseFailAlloc_757_;
goto v_reusejp_754_;
}
v_reusejp_754_:
{
lean_object* v___x_756_; 
v___x_756_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_756_, 0, v___x_755_);
return v___x_756_;
}
}
}
else
{
lean_object* v_a_759_; lean_object* v___x_761_; uint8_t v_isShared_762_; uint8_t v_isSharedCheck_773_; 
v_a_759_ = lean_ctor_get(v_x_748_, 0);
v_isSharedCheck_773_ = !lean_is_exclusive(v_x_748_);
if (v_isSharedCheck_773_ == 0)
{
v___x_761_ = v_x_748_;
v_isShared_762_ = v_isSharedCheck_773_;
goto v_resetjp_760_;
}
else
{
lean_inc(v_a_759_);
lean_dec(v_x_748_);
v___x_761_ = lean_box(0);
v_isShared_762_ = v_isSharedCheck_773_;
goto v_resetjp_760_;
}
v_resetjp_760_:
{
lean_object* v___f_763_; lean_object* v___f_764_; lean_object* v___x_765_; uint8_t v___x_766_; lean_object* v___x_767_; lean_object* v___x_769_; 
lean_inc_n(v_a_759_, 2);
v___f_763_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_763_, 0, v_a_759_);
v___f_764_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__14___boxed), 11, 9);
lean_closure_set(v___f_764_, 0, v_x_741_);
lean_closure_set(v___f_764_, 1, v___f_763_);
lean_closure_set(v___f_764_, 2, v___f_742_);
lean_closure_set(v___f_764_, 3, v_a_759_);
lean_closure_set(v___f_764_, 4, v_y_743_);
lean_closure_set(v___f_764_, 5, v___f_744_);
lean_closure_set(v___f_764_, 6, v_prio_745_);
lean_closure_set(v___f_764_, 7, v___f_746_);
lean_closure_set(v___f_764_, 8, v___f_747_);
v___x_765_ = lean_unsigned_to_nat(0u);
v___x_766_ = 0;
v___x_767_ = l_Std_CancellationContext_fork(v_a_759_);
if (v_isShared_762_ == 0)
{
lean_ctor_set(v___x_761_, 0, v___x_767_);
v___x_769_ = v___x_761_;
goto v_reusejp_768_;
}
else
{
lean_object* v_reuseFailAlloc_772_; 
v_reuseFailAlloc_772_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_772_, 0, v___x_767_);
v___x_769_ = v_reuseFailAlloc_772_;
goto v_reusejp_768_;
}
v_reusejp_768_:
{
lean_object* v___x_770_; lean_object* v___x_771_; 
v___x_770_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_770_, 0, v___x_769_);
v___x_771_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_765_, v___x_766_, v___x_770_, v___f_764_);
return v___x_771_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__15___boxed(lean_object* v_x_774_, lean_object* v___f_775_, lean_object* v_y_776_, lean_object* v___f_777_, lean_object* v_prio_778_, lean_object* v___f_779_, lean_object* v___f_780_, lean_object* v_x_781_, lean_object* v___y_782_){
_start:
{
lean_object* v_res_783_; 
v_res_783_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__15(v_x_774_, v___f_775_, v_y_776_, v___f_777_, v_prio_778_, v___f_779_, v___f_780_, v_x_781_);
return v_res_783_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__16(lean_object* v___f_784_, lean_object* v_x_785_){
_start:
{
if (lean_ptr_tag(v_x_785_) == 0)
{
lean_object* v_a_787_; lean_object* v___x_789_; uint8_t v_isShared_790_; uint8_t v_isSharedCheck_795_; 
lean_dec_ref(v___f_784_);
v_a_787_ = lean_ctor_get(v_x_785_, 0);
v_isSharedCheck_795_ = !lean_is_exclusive(v_x_785_);
if (v_isSharedCheck_795_ == 0)
{
v___x_789_ = v_x_785_;
v_isShared_790_ = v_isSharedCheck_795_;
goto v_resetjp_788_;
}
else
{
lean_inc(v_a_787_);
lean_dec(v_x_785_);
v___x_789_ = lean_box(0);
v_isShared_790_ = v_isSharedCheck_795_;
goto v_resetjp_788_;
}
v_resetjp_788_:
{
lean_object* v___x_792_; 
if (v_isShared_790_ == 0)
{
v___x_792_ = v___x_789_;
goto v_reusejp_791_;
}
else
{
lean_object* v_reuseFailAlloc_794_; 
v_reuseFailAlloc_794_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_794_, 0, v_a_787_);
v___x_792_ = v_reuseFailAlloc_794_;
goto v_reusejp_791_;
}
v_reusejp_791_:
{
lean_object* v___x_793_; 
v___x_793_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_793_, 0, v___x_792_);
return v___x_793_;
}
}
}
else
{
lean_object* v_a_796_; lean_object* v___x_798_; uint8_t v_isShared_799_; uint8_t v_isSharedCheck_808_; 
v_a_796_ = lean_ctor_get(v_x_785_, 0);
v_isSharedCheck_808_ = !lean_is_exclusive(v_x_785_);
if (v_isSharedCheck_808_ == 0)
{
v___x_798_ = v_x_785_;
v_isShared_799_ = v_isSharedCheck_808_;
goto v_resetjp_797_;
}
else
{
lean_inc(v_a_796_);
lean_dec(v_x_785_);
v___x_798_ = lean_box(0);
v_isShared_799_ = v_isSharedCheck_808_;
goto v_resetjp_797_;
}
v_resetjp_797_:
{
lean_object* v___x_800_; uint8_t v___x_801_; lean_object* v___x_802_; lean_object* v___x_804_; 
v___x_800_ = lean_unsigned_to_nat(0u);
v___x_801_ = 0;
v___x_802_ = l_Std_CancellationContext_fork(v_a_796_);
if (v_isShared_799_ == 0)
{
lean_ctor_set(v___x_798_, 0, v___x_802_);
v___x_804_ = v___x_798_;
goto v_reusejp_803_;
}
else
{
lean_object* v_reuseFailAlloc_807_; 
v_reuseFailAlloc_807_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_807_, 0, v___x_802_);
v___x_804_ = v_reuseFailAlloc_807_;
goto v_reusejp_803_;
}
v_reusejp_803_:
{
lean_object* v___x_805_; lean_object* v___x_806_; 
v___x_805_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_805_, 0, v___x_804_);
v___x_806_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_800_, v___x_801_, v___x_805_, v___f_784_);
return v___x_806_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__16___boxed(lean_object* v___f_809_, lean_object* v_x_810_, lean_object* v___y_811_){
_start:
{
lean_object* v_res_812_; 
v_res_812_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__16(v___f_809_, v_x_810_);
return v_res_812_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg(lean_object* v_x_814_, lean_object* v_y_815_, lean_object* v_prio_816_, lean_object* v_a_817_){
_start:
{
lean_object* v___f_819_; lean_object* v___f_820_; lean_object* v___f_821_; lean_object* v___f_822_; lean_object* v___x_823_; uint8_t v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; 
v___f_819_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_820_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___f_821_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__15___boxed), 9, 7);
lean_closure_set(v___f_821_, 0, v_x_814_);
lean_closure_set(v___f_821_, 1, v___f_820_);
lean_closure_set(v___f_821_, 2, v_y_815_);
lean_closure_set(v___f_821_, 3, v___f_820_);
lean_closure_set(v___f_821_, 4, v_prio_816_);
lean_closure_set(v___f_821_, 5, v___f_819_);
lean_closure_set(v___f_821_, 6, v___f_819_);
v___f_822_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__16___boxed), 3, 1);
lean_closure_set(v___f_822_, 0, v___f_821_);
v___x_823_ = lean_unsigned_to_nat(0u);
v___x_824_ = 0;
lean_inc_ref(v_a_817_);
v___x_825_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_825_, 0, v_a_817_);
v___x_826_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_826_, 0, v___x_825_);
v___x_827_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_823_, v___x_824_, v___x_826_, v___f_822_);
return v___x_827_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___boxed(lean_object* v_x_828_, lean_object* v_y_829_, lean_object* v_prio_830_, lean_object* v_a_831_, lean_object* v_a_832_){
_start:
{
lean_object* v_res_833_; 
v_res_833_ = l_Std_Async_ContextAsync_concurrently___redArg(v_x_828_, v_y_829_, v_prio_830_, v_a_831_);
lean_dec_ref(v_a_831_);
return v_res_833_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently(lean_object* v_00_u03b1_834_, lean_object* v_00_u03b2_835_, lean_object* v_x_836_, lean_object* v_y_837_, lean_object* v_prio_838_, lean_object* v_a_839_){
_start:
{
lean_object* v___f_841_; lean_object* v___f_842_; lean_object* v___f_843_; lean_object* v___f_844_; lean_object* v___x_845_; uint8_t v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; 
v___f_841_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_842_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___f_843_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__15___boxed), 9, 7);
lean_closure_set(v___f_843_, 0, v_x_836_);
lean_closure_set(v___f_843_, 1, v___f_842_);
lean_closure_set(v___f_843_, 2, v_y_837_);
lean_closure_set(v___f_843_, 3, v___f_842_);
lean_closure_set(v___f_843_, 4, v_prio_838_);
lean_closure_set(v___f_843_, 5, v___f_841_);
lean_closure_set(v___f_843_, 6, v___f_841_);
v___f_844_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__16___boxed), 3, 1);
lean_closure_set(v___f_844_, 0, v___f_843_);
v___x_845_ = lean_unsigned_to_nat(0u);
v___x_846_ = 0;
lean_inc_ref(v_a_839_);
v___x_847_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_847_, 0, v_a_839_);
v___x_848_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_848_, 0, v___x_847_);
v___x_849_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_845_, v___x_846_, v___x_848_, v___f_844_);
return v___x_849_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___boxed(lean_object* v_00_u03b1_850_, lean_object* v_00_u03b2_851_, lean_object* v_x_852_, lean_object* v_y_853_, lean_object* v_prio_854_, lean_object* v_a_855_, lean_object* v_a_856_){
_start:
{
lean_object* v_res_857_; 
v_res_857_ = l_Std_Async_ContextAsync_concurrently(v_00_u03b1_850_, v_00_u03b2_851_, v_x_852_, v_y_853_, v_prio_854_, v_a_855_);
lean_dec_ref(v_a_855_);
return v_res_857_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__0(lean_object* v_x_858_){
_start:
{
lean_object* v_fst_859_; 
v_fst_859_ = lean_ctor_get(v_x_858_, 0);
lean_inc(v_fst_859_);
return v_fst_859_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__0___boxed(lean_object* v_x_860_){
_start:
{
lean_object* v_res_861_; 
v_res_861_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__0(v_x_860_);
lean_dec_ref(v_x_860_);
return v_res_861_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__1(lean_object* v___y_862_, lean_object* v___y_863_){
_start:
{
lean_object* v___x_865_; 
v___x_865_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_865_, 0, v___y_862_);
return v___x_865_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__1___boxed(lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_){
_start:
{
lean_object* v_res_869_; 
v_res_869_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__1(v___y_866_, v___y_867_);
lean_dec_ref(v___y_867_);
return v_res_869_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__6(lean_object* v_ctxAsync_870_, lean_object* v_a_871_, lean_object* v___f_872_){
_start:
{
lean_object* v___x_874_; uint8_t v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; 
v___x_874_ = lean_unsigned_to_nat(0u);
v___x_875_ = 0;
v___x_876_ = lean_apply_2(v_ctxAsync_870_, v_a_871_, lean_box(0));
v___x_877_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_874_, v___x_875_, v___x_876_, v___f_872_);
return v___x_877_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__6___boxed(lean_object* v_ctxAsync_878_, lean_object* v_a_879_, lean_object* v___f_880_, lean_object* v___y_881_){
_start:
{
lean_object* v_res_882_; 
v_res_882_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__6(v_ctxAsync_878_, v_a_879_, v___f_880_);
return v_res_882_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__2(lean_object* v_a_883_, lean_object* v___x_884_, lean_object* v_a_x3f_885_){
_start:
{
lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; 
v___x_887_ = l_Std_CancellationContext_cancel(v_a_883_, v___x_884_);
v___x_888_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_888_, 0, v___x_887_);
v___x_889_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_889_, 0, v___x_888_);
return v___x_889_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__2___boxed(lean_object* v_a_890_, lean_object* v___x_891_, lean_object* v_a_x3f_892_, lean_object* v___y_893_){
_start:
{
lean_object* v_res_894_; 
v_res_894_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__2(v_a_890_, v___x_891_, v_a_x3f_892_);
lean_dec(v_a_x3f_892_);
return v_res_894_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__4(lean_object* v_ctxAsync_895_, lean_object* v___f_896_, lean_object* v___f_897_, lean_object* v_prio_898_, lean_object* v___f_899_, lean_object* v_x_900_){
_start:
{
if (lean_ptr_tag(v_x_900_) == 0)
{
lean_object* v_a_902_; lean_object* v___x_904_; uint8_t v_isShared_905_; uint8_t v_isSharedCheck_910_; 
lean_dec_ref(v___f_899_);
lean_dec(v_prio_898_);
lean_dec(v___f_897_);
lean_dec_ref(v___f_896_);
lean_dec_ref(v_ctxAsync_895_);
v_a_902_ = lean_ctor_get(v_x_900_, 0);
v_isSharedCheck_910_ = !lean_is_exclusive(v_x_900_);
if (v_isSharedCheck_910_ == 0)
{
v___x_904_ = v_x_900_;
v_isShared_905_ = v_isSharedCheck_910_;
goto v_resetjp_903_;
}
else
{
lean_inc(v_a_902_);
lean_dec(v_x_900_);
v___x_904_ = lean_box(0);
v_isShared_905_ = v_isSharedCheck_910_;
goto v_resetjp_903_;
}
v_resetjp_903_:
{
lean_object* v___x_907_; 
if (v_isShared_905_ == 0)
{
v___x_907_ = v___x_904_;
goto v_reusejp_906_;
}
else
{
lean_object* v_reuseFailAlloc_909_; 
v_reuseFailAlloc_909_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_909_, 0, v_a_902_);
v___x_907_ = v_reuseFailAlloc_909_;
goto v_reusejp_906_;
}
v_reusejp_906_:
{
lean_object* v___x_908_; 
v___x_908_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_908_, 0, v___x_907_);
return v___x_908_;
}
}
}
else
{
lean_object* v_a_911_; lean_object* v___x_913_; uint8_t v_isShared_914_; uint8_t v_isSharedCheck_928_; 
v_a_911_ = lean_ctor_get(v_x_900_, 0);
v_isSharedCheck_928_ = !lean_is_exclusive(v_x_900_);
if (v_isSharedCheck_928_ == 0)
{
v___x_913_ = v_x_900_;
v_isShared_914_ = v_isSharedCheck_928_;
goto v_resetjp_912_;
}
else
{
lean_inc(v_a_911_);
lean_dec(v_x_900_);
v___x_913_ = lean_box(0);
v_isShared_914_ = v_isSharedCheck_928_;
goto v_resetjp_912_;
}
v_resetjp_912_:
{
lean_object* v___f_915_; lean_object* v___x_916_; lean_object* v___f_917_; lean_object* v___f_918_; lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; uint8_t v___x_922_; lean_object* v___x_923_; lean_object* v___x_925_; 
lean_inc(v_a_911_);
v___f_915_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__6___boxed), 4, 3);
lean_closure_set(v___f_915_, 0, v_ctxAsync_895_);
lean_closure_set(v___f_915_, 1, v_a_911_);
lean_closure_set(v___f_915_, 2, v___f_896_);
v___x_916_ = lean_box(2);
v___f_917_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_917_, 0, v_a_911_);
lean_closure_set(v___f_917_, 1, v___x_916_);
v___f_918_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__5___boxed), 4, 3);
lean_closure_set(v___f_918_, 0, v___f_897_);
lean_closure_set(v___f_918_, 1, v___f_915_);
lean_closure_set(v___f_918_, 2, v___f_917_);
v___x_919_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_919_, 0, lean_box(0));
lean_closure_set(v___x_919_, 1, v___f_918_);
v___x_920_ = lean_io_as_task(v___x_919_, v_prio_898_);
v___x_921_ = lean_unsigned_to_nat(0u);
v___x_922_ = 1;
v___x_923_ = lean_task_bind(v___x_920_, v___f_899_, v___x_921_, v___x_922_);
if (v_isShared_914_ == 0)
{
lean_ctor_set(v___x_913_, 0, v___x_923_);
v___x_925_ = v___x_913_;
goto v_reusejp_924_;
}
else
{
lean_object* v_reuseFailAlloc_927_; 
v_reuseFailAlloc_927_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_927_, 0, v___x_923_);
v___x_925_ = v_reuseFailAlloc_927_;
goto v_reusejp_924_;
}
v_reusejp_924_:
{
lean_object* v___x_926_; 
v___x_926_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_926_, 0, v___x_925_);
return v___x_926_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__4___boxed(lean_object* v_ctxAsync_929_, lean_object* v___f_930_, lean_object* v___f_931_, lean_object* v_prio_932_, lean_object* v___f_933_, lean_object* v_x_934_, lean_object* v___y_935_){
_start:
{
lean_object* v_res_936_; 
v_res_936_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__4(v_ctxAsync_929_, v___f_930_, v___f_931_, v_prio_932_, v___f_933_, v_x_934_);
return v_res_936_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__3(lean_object* v___f_937_, lean_object* v___f_938_, lean_object* v_prio_939_, lean_object* v___f_940_, lean_object* v_a_941_, lean_object* v_ctxAsync_942_, lean_object* v___y_943_){
_start:
{
lean_object* v___f_945_; lean_object* v___x_946_; uint8_t v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; 
v___f_945_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__4___boxed), 7, 5);
lean_closure_set(v___f_945_, 0, v_ctxAsync_942_);
lean_closure_set(v___f_945_, 1, v___f_937_);
lean_closure_set(v___f_945_, 2, v___f_938_);
lean_closure_set(v___f_945_, 3, v_prio_939_);
lean_closure_set(v___f_945_, 4, v___f_940_);
v___x_946_ = lean_unsigned_to_nat(0u);
v___x_947_ = 0;
v___x_948_ = l_Std_CancellationContext_fork(v_a_941_);
v___x_949_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_949_, 0, v___x_948_);
v___x_950_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_950_, 0, v___x_949_);
v___x_951_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_946_, v___x_947_, v___x_950_, v___f_945_);
return v___x_951_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__3___boxed(lean_object* v___f_952_, lean_object* v___f_953_, lean_object* v_prio_954_, lean_object* v___f_955_, lean_object* v_a_956_, lean_object* v_ctxAsync_957_, lean_object* v___y_958_, lean_object* v___y_959_){
_start:
{
lean_object* v_res_960_; 
v_res_960_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__3(v___f_952_, v___f_953_, v_prio_954_, v___f_955_, v_a_956_, v_ctxAsync_957_, v___y_958_);
lean_dec_ref(v___y_958_);
return v_res_960_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__5(lean_object* v_a_961_, lean_object* v___x_962_, lean_object* v_a_x3f_963_){
_start:
{
lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; 
v___x_965_ = l_Std_CancellationContext_cancel(v_a_961_, v___x_962_);
v___x_966_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_966_, 0, v___x_965_);
v___x_967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_967_, 0, v___x_966_);
return v___x_967_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__5___boxed(lean_object* v_a_968_, lean_object* v___x_969_, lean_object* v_a_x3f_970_, lean_object* v___y_971_){
_start:
{
lean_object* v_res_972_; 
v_res_972_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__5(v_a_968_, v___x_969_, v_a_x3f_970_);
lean_dec(v_a_x3f_970_);
return v_res_972_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__7(lean_object* v_a_973_, lean_object* v___f_974_, lean_object* v___x_975_, lean_object* v___f_976_, lean_object* v_a_977_, lean_object* v_x_978_){
_start:
{
if (lean_ptr_tag(v_x_978_) == 0)
{
lean_object* v_a_980_; lean_object* v___x_982_; uint8_t v_isShared_983_; uint8_t v_isSharedCheck_988_; 
lean_dec_ref(v___f_976_);
lean_dec_ref(v___x_975_);
lean_dec_ref(v___f_974_);
lean_dec_ref(v_a_973_);
v_a_980_ = lean_ctor_get(v_x_978_, 0);
v_isSharedCheck_988_ = !lean_is_exclusive(v_x_978_);
if (v_isSharedCheck_988_ == 0)
{
v___x_982_ = v_x_978_;
v_isShared_983_ = v_isSharedCheck_988_;
goto v_resetjp_981_;
}
else
{
lean_inc(v_a_980_);
lean_dec(v_x_978_);
v___x_982_ = lean_box(0);
v_isShared_983_ = v_isSharedCheck_988_;
goto v_resetjp_981_;
}
v_resetjp_981_:
{
lean_object* v___x_985_; 
if (v_isShared_983_ == 0)
{
v___x_985_ = v___x_982_;
goto v_reusejp_984_;
}
else
{
lean_object* v_reuseFailAlloc_987_; 
v_reuseFailAlloc_987_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_987_, 0, v_a_980_);
v___x_985_ = v_reuseFailAlloc_987_;
goto v_reusejp_984_;
}
v_reusejp_984_:
{
lean_object* v___x_986_; 
v___x_986_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_986_, 0, v___x_985_);
return v___x_986_;
}
}
}
else
{
lean_object* v_a_989_; lean_object* v___x_990_; lean_object* v___f_991_; lean_object* v___x_992_; lean_object* v___x_993_; uint8_t v___x_994_; size_t v_sz_995_; size_t v___x_996_; lean_object* v___x_4658__overap_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___y_1001_; 
v_a_989_ = lean_ctor_get(v_x_978_, 0);
lean_inc(v_a_989_);
lean_dec_ref_known(v_x_978_, 1);
v___x_990_ = lean_box(2);
v___f_991_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__5___boxed), 4, 2);
lean_closure_set(v___f_991_, 0, v_a_973_);
lean_closure_set(v___f_991_, 1, v___x_990_);
v___x_992_ = lean_alloc_closure((void*)(l_Except_map___boxed), 5, 4);
lean_closure_set(v___x_992_, 0, lean_box(0));
lean_closure_set(v___x_992_, 1, lean_box(0));
lean_closure_set(v___x_992_, 2, lean_box(0));
lean_closure_set(v___x_992_, 3, v___f_974_);
v___x_993_ = lean_unsigned_to_nat(0u);
v___x_994_ = 0;
v_sz_995_ = lean_array_size(v_a_989_);
v___x_996_ = ((size_t)0ULL);
v___x_4658__overap_997_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_975_, v___f_976_, v_sz_995_, v___x_996_, v_a_989_);
lean_inc_ref(v_a_977_);
v___x_998_ = lean_apply_1(v___x_4658__overap_997_, v_a_977_);
v___x_999_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___x_998_, v___f_991_, v___x_993_, v___x_994_);
if (lean_ptr_tag(v___x_999_) == 0)
{
lean_object* v_a_1003_; 
lean_dec_ref(v___x_992_);
v_a_1003_ = lean_ctor_get(v___x_999_, 0);
lean_inc(v_a_1003_);
lean_dec_ref_known(v___x_999_, 1);
if (lean_obj_tag(v_a_1003_) == 0)
{
lean_object* v_a_1004_; lean_object* v___x_1006_; uint8_t v_isShared_1007_; uint8_t v_isSharedCheck_1011_; 
v_a_1004_ = lean_ctor_get(v_a_1003_, 0);
v_isSharedCheck_1011_ = !lean_is_exclusive(v_a_1003_);
if (v_isSharedCheck_1011_ == 0)
{
v___x_1006_ = v_a_1003_;
v_isShared_1007_ = v_isSharedCheck_1011_;
goto v_resetjp_1005_;
}
else
{
lean_inc(v_a_1004_);
lean_dec(v_a_1003_);
v___x_1006_ = lean_box(0);
v_isShared_1007_ = v_isSharedCheck_1011_;
goto v_resetjp_1005_;
}
v_resetjp_1005_:
{
lean_object* v___x_1009_; 
if (v_isShared_1007_ == 0)
{
v___x_1009_ = v___x_1006_;
goto v_reusejp_1008_;
}
else
{
lean_object* v_reuseFailAlloc_1010_; 
v_reuseFailAlloc_1010_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1010_, 0, v_a_1004_);
v___x_1009_ = v_reuseFailAlloc_1010_;
goto v_reusejp_1008_;
}
v_reusejp_1008_:
{
v___y_1001_ = v___x_1009_;
goto v___jp_1000_;
}
}
}
else
{
lean_object* v_a_1012_; lean_object* v___x_1014_; uint8_t v_isShared_1015_; uint8_t v_isSharedCheck_1020_; 
v_a_1012_ = lean_ctor_get(v_a_1003_, 0);
v_isSharedCheck_1020_ = !lean_is_exclusive(v_a_1003_);
if (v_isSharedCheck_1020_ == 0)
{
v___x_1014_ = v_a_1003_;
v_isShared_1015_ = v_isSharedCheck_1020_;
goto v_resetjp_1013_;
}
else
{
lean_inc(v_a_1012_);
lean_dec(v_a_1003_);
v___x_1014_ = lean_box(0);
v_isShared_1015_ = v_isSharedCheck_1020_;
goto v_resetjp_1013_;
}
v_resetjp_1013_:
{
lean_object* v_fst_1016_; lean_object* v___x_1018_; 
v_fst_1016_ = lean_ctor_get(v_a_1012_, 0);
lean_inc(v_fst_1016_);
lean_dec(v_a_1012_);
if (v_isShared_1015_ == 0)
{
lean_ctor_set(v___x_1014_, 0, v_fst_1016_);
v___x_1018_ = v___x_1014_;
goto v_reusejp_1017_;
}
else
{
lean_object* v_reuseFailAlloc_1019_; 
v_reuseFailAlloc_1019_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1019_, 0, v_fst_1016_);
v___x_1018_ = v_reuseFailAlloc_1019_;
goto v_reusejp_1017_;
}
v_reusejp_1017_:
{
v___y_1001_ = v___x_1018_;
goto v___jp_1000_;
}
}
}
}
else
{
lean_object* v_a_1021_; lean_object* v___x_1023_; uint8_t v_isShared_1024_; uint8_t v_isSharedCheck_1029_; 
v_a_1021_ = lean_ctor_get(v___x_999_, 0);
v_isSharedCheck_1029_ = !lean_is_exclusive(v___x_999_);
if (v_isSharedCheck_1029_ == 0)
{
v___x_1023_ = v___x_999_;
v_isShared_1024_ = v_isSharedCheck_1029_;
goto v_resetjp_1022_;
}
else
{
lean_inc(v_a_1021_);
lean_dec(v___x_999_);
v___x_1023_ = lean_box(0);
v_isShared_1024_ = v_isSharedCheck_1029_;
goto v_resetjp_1022_;
}
v_resetjp_1022_:
{
lean_object* v___x_1025_; lean_object* v___x_1027_; 
v___x_1025_ = lean_task_map(v___x_992_, v_a_1021_, v___x_993_, v___x_994_);
if (v_isShared_1024_ == 0)
{
lean_ctor_set(v___x_1023_, 0, v___x_1025_);
v___x_1027_ = v___x_1023_;
goto v_reusejp_1026_;
}
else
{
lean_object* v_reuseFailAlloc_1028_; 
v_reuseFailAlloc_1028_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1028_, 0, v___x_1025_);
v___x_1027_ = v_reuseFailAlloc_1028_;
goto v_reusejp_1026_;
}
v_reusejp_1026_:
{
return v___x_1027_;
}
}
}
v___jp_1000_:
{
lean_object* v___x_1002_; 
v___x_1002_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1002_, 0, v___y_1001_);
return v___x_1002_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__7___boxed(lean_object* v_a_1030_, lean_object* v___f_1031_, lean_object* v___x_1032_, lean_object* v___f_1033_, lean_object* v_a_1034_, lean_object* v_x_1035_, lean_object* v___y_1036_){
_start:
{
lean_object* v_res_1037_; 
v_res_1037_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__7(v_a_1030_, v___f_1031_, v___x_1032_, v___f_1033_, v_a_1034_, v_x_1035_);
lean_dec_ref(v_a_1034_);
return v_res_1037_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__8(lean_object* v___f_1038_, lean_object* v_prio_1039_, lean_object* v___f_1040_, lean_object* v___f_1041_, lean_object* v___x_1042_, lean_object* v___f_1043_, lean_object* v_a_1044_, lean_object* v_xs_1045_, lean_object* v_x_1046_){
_start:
{
if (lean_ptr_tag(v_x_1046_) == 0)
{
lean_object* v_a_1048_; lean_object* v___x_1050_; uint8_t v_isShared_1051_; uint8_t v_isSharedCheck_1056_; 
lean_dec_ref(v_xs_1045_);
lean_dec_ref(v___f_1043_);
lean_dec_ref(v___x_1042_);
lean_dec_ref(v___f_1041_);
lean_dec_ref(v___f_1040_);
lean_dec(v_prio_1039_);
lean_dec(v___f_1038_);
v_a_1048_ = lean_ctor_get(v_x_1046_, 0);
v_isSharedCheck_1056_ = !lean_is_exclusive(v_x_1046_);
if (v_isSharedCheck_1056_ == 0)
{
v___x_1050_ = v_x_1046_;
v_isShared_1051_ = v_isSharedCheck_1056_;
goto v_resetjp_1049_;
}
else
{
lean_inc(v_a_1048_);
lean_dec(v_x_1046_);
v___x_1050_ = lean_box(0);
v_isShared_1051_ = v_isSharedCheck_1056_;
goto v_resetjp_1049_;
}
v_resetjp_1049_:
{
lean_object* v___x_1053_; 
if (v_isShared_1051_ == 0)
{
v___x_1053_ = v___x_1050_;
goto v_reusejp_1052_;
}
else
{
lean_object* v_reuseFailAlloc_1055_; 
v_reuseFailAlloc_1055_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1055_, 0, v_a_1048_);
v___x_1053_ = v_reuseFailAlloc_1055_;
goto v_reusejp_1052_;
}
v_reusejp_1052_:
{
lean_object* v___x_1054_; 
v___x_1054_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1054_, 0, v___x_1053_);
return v___x_1054_;
}
}
}
else
{
lean_object* v_a_1057_; lean_object* v___f_1058_; lean_object* v___f_1059_; lean_object* v___f_1060_; lean_object* v___x_1061_; uint8_t v___x_1062_; size_t v_sz_1063_; size_t v___x_1064_; lean_object* v___x_4693__overap_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; 
v_a_1057_ = lean_ctor_get(v_x_1046_, 0);
lean_inc_n(v_a_1057_, 3);
lean_dec_ref_known(v_x_1046_, 1);
v___f_1058_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_1058_, 0, v_a_1057_);
v___f_1059_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__3___boxed), 8, 5);
lean_closure_set(v___f_1059_, 0, v___f_1058_);
lean_closure_set(v___f_1059_, 1, v___f_1038_);
lean_closure_set(v___f_1059_, 2, v_prio_1039_);
lean_closure_set(v___f_1059_, 3, v___f_1040_);
lean_closure_set(v___f_1059_, 4, v_a_1057_);
lean_inc_ref_n(v_a_1044_, 2);
lean_inc_ref(v___x_1042_);
v___f_1060_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__7___boxed), 7, 5);
lean_closure_set(v___f_1060_, 0, v_a_1057_);
lean_closure_set(v___f_1060_, 1, v___f_1041_);
lean_closure_set(v___f_1060_, 2, v___x_1042_);
lean_closure_set(v___f_1060_, 3, v___f_1043_);
lean_closure_set(v___f_1060_, 4, v_a_1044_);
v___x_1061_ = lean_unsigned_to_nat(0u);
v___x_1062_ = 0;
v_sz_1063_ = lean_array_size(v_xs_1045_);
v___x_1064_ = ((size_t)0ULL);
v___x_4693__overap_1065_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1042_, v___f_1059_, v_sz_1063_, v___x_1064_, v_xs_1045_);
v___x_1066_ = lean_apply_2(v___x_4693__overap_1065_, v_a_1044_, lean_box(0));
v___x_1067_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1061_, v___x_1062_, v___x_1066_, v___f_1060_);
return v___x_1067_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__8___boxed(lean_object* v___f_1068_, lean_object* v_prio_1069_, lean_object* v___f_1070_, lean_object* v___f_1071_, lean_object* v___x_1072_, lean_object* v___f_1073_, lean_object* v_a_1074_, lean_object* v_xs_1075_, lean_object* v_x_1076_, lean_object* v___y_1077_){
_start:
{
lean_object* v_res_1078_; 
v_res_1078_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__8(v___f_1068_, v_prio_1069_, v___f_1070_, v___f_1071_, v___x_1072_, v___f_1073_, v_a_1074_, v_xs_1075_, v_x_1076_);
lean_dec_ref(v_a_1074_);
return v_res_1078_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__9(lean_object* v___f_1079_, lean_object* v_x_1080_){
_start:
{
if (lean_ptr_tag(v_x_1080_) == 0)
{
lean_object* v_a_1082_; lean_object* v___x_1084_; uint8_t v_isShared_1085_; uint8_t v_isSharedCheck_1090_; 
lean_dec_ref(v___f_1079_);
v_a_1082_ = lean_ctor_get(v_x_1080_, 0);
v_isSharedCheck_1090_ = !lean_is_exclusive(v_x_1080_);
if (v_isSharedCheck_1090_ == 0)
{
v___x_1084_ = v_x_1080_;
v_isShared_1085_ = v_isSharedCheck_1090_;
goto v_resetjp_1083_;
}
else
{
lean_inc(v_a_1082_);
lean_dec(v_x_1080_);
v___x_1084_ = lean_box(0);
v_isShared_1085_ = v_isSharedCheck_1090_;
goto v_resetjp_1083_;
}
v_resetjp_1083_:
{
lean_object* v___x_1087_; 
if (v_isShared_1085_ == 0)
{
v___x_1087_ = v___x_1084_;
goto v_reusejp_1086_;
}
else
{
lean_object* v_reuseFailAlloc_1089_; 
v_reuseFailAlloc_1089_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1089_, 0, v_a_1082_);
v___x_1087_ = v_reuseFailAlloc_1089_;
goto v_reusejp_1086_;
}
v_reusejp_1086_:
{
lean_object* v___x_1088_; 
v___x_1088_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1088_, 0, v___x_1087_);
return v___x_1088_;
}
}
}
else
{
lean_object* v_a_1091_; lean_object* v___x_1093_; uint8_t v_isShared_1094_; uint8_t v_isSharedCheck_1103_; 
v_a_1091_ = lean_ctor_get(v_x_1080_, 0);
v_isSharedCheck_1103_ = !lean_is_exclusive(v_x_1080_);
if (v_isSharedCheck_1103_ == 0)
{
v___x_1093_ = v_x_1080_;
v_isShared_1094_ = v_isSharedCheck_1103_;
goto v_resetjp_1092_;
}
else
{
lean_inc(v_a_1091_);
lean_dec(v_x_1080_);
v___x_1093_ = lean_box(0);
v_isShared_1094_ = v_isSharedCheck_1103_;
goto v_resetjp_1092_;
}
v_resetjp_1092_:
{
lean_object* v___x_1095_; uint8_t v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1099_; 
v___x_1095_ = lean_unsigned_to_nat(0u);
v___x_1096_ = 0;
v___x_1097_ = l_Std_CancellationContext_fork(v_a_1091_);
if (v_isShared_1094_ == 0)
{
lean_ctor_set(v___x_1093_, 0, v___x_1097_);
v___x_1099_ = v___x_1093_;
goto v_reusejp_1098_;
}
else
{
lean_object* v_reuseFailAlloc_1102_; 
v_reuseFailAlloc_1102_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1102_, 0, v___x_1097_);
v___x_1099_ = v_reuseFailAlloc_1102_;
goto v_reusejp_1098_;
}
v_reusejp_1098_:
{
lean_object* v___x_1100_; lean_object* v___x_1101_; 
v___x_1100_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1100_, 0, v___x_1099_);
v___x_1101_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1095_, v___x_1096_, v___x_1100_, v___f_1079_);
return v___x_1101_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__9___boxed(lean_object* v___f_1104_, lean_object* v_x_1105_, lean_object* v___y_1106_){
_start:
{
lean_object* v_res_1107_; 
v_res_1107_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__9(v___f_1104_, v_x_1105_);
return v_res_1107_;
}
}
static lean_object* _init_l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__2(void){
_start:
{
lean_object* v___x_1110_; 
v___x_1110_ = l_Std_Async_EAsync_instMonad___redArg();
return v___x_1110_;
}
}
static lean_object* _init_l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__3(void){
_start:
{
lean_object* v___x_1111_; lean_object* v___x_1112_; 
v___x_1111_ = lean_obj_once(&l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__2, &l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__2_once, _init_l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__2);
v___x_1112_ = l_ReaderT_instMonad___redArg(v___x_1111_);
return v___x_1112_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg(lean_object* v_xs_1113_, lean_object* v_prio_1114_, lean_object* v_a_1115_){
_start:
{
lean_object* v___f_1117_; lean_object* v___f_1118_; lean_object* v___f_1119_; lean_object* v___f_1120_; lean_object* v___x_1121_; lean_object* v___f_1122_; lean_object* v___f_1123_; lean_object* v___x_1124_; uint8_t v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; 
v___f_1117_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__0));
v___f_1118_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__1));
v___f_1119_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_1120_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___x_1121_ = lean_obj_once(&l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__3, &l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__3_once, _init_l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__3);
lean_inc_ref_n(v_a_1115_, 2);
v___f_1122_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__8___boxed), 10, 8);
lean_closure_set(v___f_1122_, 0, v___f_1120_);
lean_closure_set(v___f_1122_, 1, v_prio_1114_);
lean_closure_set(v___f_1122_, 2, v___f_1119_);
lean_closure_set(v___f_1122_, 3, v___f_1117_);
lean_closure_set(v___f_1122_, 4, v___x_1121_);
lean_closure_set(v___f_1122_, 5, v___f_1118_);
lean_closure_set(v___f_1122_, 6, v_a_1115_);
lean_closure_set(v___f_1122_, 7, v_xs_1113_);
v___f_1123_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__9___boxed), 3, 1);
lean_closure_set(v___f_1123_, 0, v___f_1122_);
v___x_1124_ = lean_unsigned_to_nat(0u);
v___x_1125_ = 0;
v___x_1126_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1126_, 0, v_a_1115_);
v___x_1127_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1127_, 0, v___x_1126_);
v___x_1128_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1124_, v___x_1125_, v___x_1127_, v___f_1123_);
return v___x_1128_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___boxed(lean_object* v_xs_1129_, lean_object* v_prio_1130_, lean_object* v_a_1131_, lean_object* v_a_1132_){
_start:
{
lean_object* v_res_1133_; 
v_res_1133_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg(v_xs_1129_, v_prio_1130_, v_a_1131_);
lean_dec_ref(v_a_1131_);
return v_res_1133_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll(lean_object* v_00_u03b1_1134_, lean_object* v_xs_1135_, lean_object* v_prio_1136_, lean_object* v_a_1137_){
_start:
{
lean_object* v___f_1139_; lean_object* v___f_1140_; lean_object* v___f_1141_; lean_object* v___f_1142_; lean_object* v___x_1143_; lean_object* v___f_1144_; lean_object* v___f_1145_; lean_object* v___x_1146_; uint8_t v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; 
v___f_1139_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__0));
v___f_1140_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__1));
v___f_1141_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_1142_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___x_1143_ = lean_obj_once(&l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__3, &l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__3_once, _init_l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__3);
lean_inc_ref_n(v_a_1137_, 2);
v___f_1144_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__8___boxed), 10, 8);
lean_closure_set(v___f_1144_, 0, v___f_1142_);
lean_closure_set(v___f_1144_, 1, v_prio_1136_);
lean_closure_set(v___f_1144_, 2, v___f_1141_);
lean_closure_set(v___f_1144_, 3, v___f_1139_);
lean_closure_set(v___f_1144_, 4, v___x_1143_);
lean_closure_set(v___f_1144_, 5, v___f_1140_);
lean_closure_set(v___f_1144_, 6, v_a_1137_);
lean_closure_set(v___f_1144_, 7, v_xs_1135_);
v___f_1145_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__9___boxed), 3, 1);
lean_closure_set(v___f_1145_, 0, v___f_1144_);
v___x_1146_ = lean_unsigned_to_nat(0u);
v___x_1147_ = 0;
v___x_1148_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1148_, 0, v_a_1137_);
v___x_1149_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1149_, 0, v___x_1148_);
v___x_1150_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1146_, v___x_1147_, v___x_1149_, v___f_1145_);
return v___x_1150_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___boxed(lean_object* v_00_u03b1_1151_, lean_object* v_xs_1152_, lean_object* v_prio_1153_, lean_object* v_a_1154_, lean_object* v_a_1155_){
_start:
{
lean_object* v_res_1156_; 
v_res_1156_ = l_Std_Async_ContextAsync_concurrentlyAll(v_00_u03b1_1151_, v_xs_1152_, v_prio_1153_, v_a_1154_);
lean_dec_ref(v_a_1154_);
return v_res_1156_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg___lam__1(lean_object* v_action_1157_, lean_object* v_a_1158_){
_start:
{
lean_object* v___x_1160_; 
v___x_1160_ = lean_apply_2(v_action_1157_, v_a_1158_, lean_box(0));
return v___x_1160_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg___lam__1___boxed(lean_object* v_action_1161_, lean_object* v_a_1162_, lean_object* v___y_1163_){
_start:
{
lean_object* v_res_1164_; 
v_res_1164_ = l_Std_Async_ContextAsync_background___redArg___lam__1(v_action_1161_, v_a_1162_);
return v_res_1164_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg___lam__3(lean_object* v_action_1169_, lean_object* v___f_1170_, lean_object* v_prio_1171_, lean_object* v_x_1172_){
_start:
{
if (lean_ptr_tag(v_x_1172_) == 0)
{
lean_object* v_a_1174_; lean_object* v___x_1176_; uint8_t v_isShared_1177_; uint8_t v_isSharedCheck_1182_; 
lean_dec(v_prio_1171_);
lean_dec(v___f_1170_);
lean_dec_ref(v_action_1169_);
v_a_1174_ = lean_ctor_get(v_x_1172_, 0);
v_isSharedCheck_1182_ = !lean_is_exclusive(v_x_1172_);
if (v_isSharedCheck_1182_ == 0)
{
v___x_1176_ = v_x_1172_;
v_isShared_1177_ = v_isSharedCheck_1182_;
goto v_resetjp_1175_;
}
else
{
lean_inc(v_a_1174_);
lean_dec(v_x_1172_);
v___x_1176_ = lean_box(0);
v_isShared_1177_ = v_isSharedCheck_1182_;
goto v_resetjp_1175_;
}
v_resetjp_1175_:
{
lean_object* v___x_1179_; 
if (v_isShared_1177_ == 0)
{
v___x_1179_ = v___x_1176_;
goto v_reusejp_1178_;
}
else
{
lean_object* v_reuseFailAlloc_1181_; 
v_reuseFailAlloc_1181_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1181_, 0, v_a_1174_);
v___x_1179_ = v_reuseFailAlloc_1181_;
goto v_reusejp_1178_;
}
v_reusejp_1178_:
{
lean_object* v___x_1180_; 
v___x_1180_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1180_, 0, v___x_1179_);
return v___x_1180_;
}
}
}
else
{
lean_object* v_a_1183_; lean_object* v___f_1184_; lean_object* v___x_1185_; lean_object* v___f_1186_; lean_object* v___f_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; 
v_a_1183_ = lean_ctor_get(v_x_1172_, 0);
lean_inc_n(v_a_1183_, 2);
lean_dec_ref_known(v_x_1172_, 1);
v___f_1184_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_background___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_1184_, 0, v_action_1169_);
lean_closure_set(v___f_1184_, 1, v_a_1183_);
v___x_1185_ = lean_box(2);
v___f_1186_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_1186_, 0, v_a_1183_);
lean_closure_set(v___f_1186_, 1, v___x_1185_);
v___f_1187_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__5___boxed), 4, 3);
lean_closure_set(v___f_1187_, 0, v___f_1170_);
lean_closure_set(v___f_1187_, 1, v___f_1184_);
lean_closure_set(v___f_1187_, 2, v___f_1186_);
v___x_1188_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1188_, 0, lean_box(0));
lean_closure_set(v___x_1188_, 1, v___f_1187_);
v___x_1189_ = lean_io_as_task(v___x_1188_, v_prio_1171_);
lean_dec_ref(v___x_1189_);
v___x_1190_ = ((lean_object*)(l_Std_Async_ContextAsync_background___redArg___lam__3___closed__1));
return v___x_1190_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg___lam__3___boxed(lean_object* v_action_1191_, lean_object* v___f_1192_, lean_object* v_prio_1193_, lean_object* v_x_1194_, lean_object* v___y_1195_){
_start:
{
lean_object* v_res_1196_; 
v_res_1196_ = l_Std_Async_ContextAsync_background___redArg___lam__3(v_action_1191_, v___f_1192_, v_prio_1193_, v_x_1194_);
return v_res_1196_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg___lam__0(lean_object* v___f_1197_, lean_object* v_x_1198_){
_start:
{
if (lean_ptr_tag(v_x_1198_) == 0)
{
lean_object* v_a_1200_; lean_object* v___x_1202_; uint8_t v_isShared_1203_; uint8_t v_isSharedCheck_1208_; 
lean_dec_ref(v___f_1197_);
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
lean_object* v_a_1209_; lean_object* v___x_1211_; uint8_t v_isShared_1212_; uint8_t v_isSharedCheck_1221_; 
v_a_1209_ = lean_ctor_get(v_x_1198_, 0);
v_isSharedCheck_1221_ = !lean_is_exclusive(v_x_1198_);
if (v_isSharedCheck_1221_ == 0)
{
v___x_1211_ = v_x_1198_;
v_isShared_1212_ = v_isSharedCheck_1221_;
goto v_resetjp_1210_;
}
else
{
lean_inc(v_a_1209_);
lean_dec(v_x_1198_);
v___x_1211_ = lean_box(0);
v_isShared_1212_ = v_isSharedCheck_1221_;
goto v_resetjp_1210_;
}
v_resetjp_1210_:
{
lean_object* v___x_1213_; uint8_t v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1217_; 
v___x_1213_ = lean_unsigned_to_nat(0u);
v___x_1214_ = 0;
v___x_1215_ = l_Std_CancellationContext_fork(v_a_1209_);
if (v_isShared_1212_ == 0)
{
lean_ctor_set(v___x_1211_, 0, v___x_1215_);
v___x_1217_ = v___x_1211_;
goto v_reusejp_1216_;
}
else
{
lean_object* v_reuseFailAlloc_1220_; 
v_reuseFailAlloc_1220_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1220_, 0, v___x_1215_);
v___x_1217_ = v_reuseFailAlloc_1220_;
goto v_reusejp_1216_;
}
v_reusejp_1216_:
{
lean_object* v___x_1218_; lean_object* v___x_1219_; 
v___x_1218_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1218_, 0, v___x_1217_);
v___x_1219_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1213_, v___x_1214_, v___x_1218_, v___f_1197_);
return v___x_1219_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg___lam__0___boxed(lean_object* v___f_1222_, lean_object* v_x_1223_, lean_object* v___y_1224_){
_start:
{
lean_object* v_res_1225_; 
v_res_1225_ = l_Std_Async_ContextAsync_background___redArg___lam__0(v___f_1222_, v_x_1223_);
return v_res_1225_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg(lean_object* v_action_1226_, lean_object* v_prio_1227_, lean_object* v_a_1228_){
_start:
{
lean_object* v___f_1230_; lean_object* v___f_1231_; lean_object* v___f_1232_; lean_object* v___x_1233_; uint8_t v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; 
v___f_1230_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___f_1231_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_background___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_1231_, 0, v_action_1226_);
lean_closure_set(v___f_1231_, 1, v___f_1230_);
lean_closure_set(v___f_1231_, 2, v_prio_1227_);
v___f_1232_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_background___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1232_, 0, v___f_1231_);
v___x_1233_ = lean_unsigned_to_nat(0u);
v___x_1234_ = 0;
lean_inc_ref(v_a_1228_);
v___x_1235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1235_, 0, v_a_1228_);
v___x_1236_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1236_, 0, v___x_1235_);
v___x_1237_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1233_, v___x_1234_, v___x_1236_, v___f_1232_);
return v___x_1237_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg___boxed(lean_object* v_action_1238_, lean_object* v_prio_1239_, lean_object* v_a_1240_, lean_object* v_a_1241_){
_start:
{
lean_object* v_res_1242_; 
v_res_1242_ = l_Std_Async_ContextAsync_background___redArg(v_action_1238_, v_prio_1239_, v_a_1240_);
lean_dec_ref(v_a_1240_);
return v_res_1242_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background(lean_object* v_00_u03b1_1243_, lean_object* v_action_1244_, lean_object* v_prio_1245_, lean_object* v_a_1246_){
_start:
{
lean_object* v___f_1248_; lean_object* v___f_1249_; lean_object* v___f_1250_; lean_object* v___x_1251_; uint8_t v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; 
v___f_1248_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___f_1249_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_background___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_1249_, 0, v_action_1244_);
lean_closure_set(v___f_1249_, 1, v___f_1248_);
lean_closure_set(v___f_1249_, 2, v_prio_1245_);
v___f_1250_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_background___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1250_, 0, v___f_1249_);
v___x_1251_ = lean_unsigned_to_nat(0u);
v___x_1252_ = 0;
lean_inc_ref(v_a_1246_);
v___x_1253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1253_, 0, v_a_1246_);
v___x_1254_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1254_, 0, v___x_1253_);
v___x_1255_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1251_, v___x_1252_, v___x_1254_, v___f_1250_);
return v___x_1255_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___boxed(lean_object* v_00_u03b1_1256_, lean_object* v_action_1257_, lean_object* v_prio_1258_, lean_object* v_a_1259_, lean_object* v_a_1260_){
_start:
{
lean_object* v_res_1261_; 
v_res_1261_ = l_Std_Async_ContextAsync_background(v_00_u03b1_1256_, v_action_1257_, v_prio_1258_, v_a_1259_);
lean_dec_ref(v_a_1259_);
return v_res_1261_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_disown___redArg___lam__1(lean_object* v_action_1262_, lean_object* v_prio_1263_, lean_object* v_x_1264_){
_start:
{
if (lean_ptr_tag(v_x_1264_) == 0)
{
lean_object* v_a_1266_; lean_object* v___x_1268_; uint8_t v_isShared_1269_; uint8_t v_isSharedCheck_1274_; 
lean_dec(v_prio_1263_);
lean_dec_ref(v_action_1262_);
v_a_1266_ = lean_ctor_get(v_x_1264_, 0);
v_isSharedCheck_1274_ = !lean_is_exclusive(v_x_1264_);
if (v_isSharedCheck_1274_ == 0)
{
v___x_1268_ = v_x_1264_;
v_isShared_1269_ = v_isSharedCheck_1274_;
goto v_resetjp_1267_;
}
else
{
lean_inc(v_a_1266_);
lean_dec(v_x_1264_);
v___x_1268_ = lean_box(0);
v_isShared_1269_ = v_isSharedCheck_1274_;
goto v_resetjp_1267_;
}
v_resetjp_1267_:
{
lean_object* v___x_1271_; 
if (v_isShared_1269_ == 0)
{
v___x_1271_ = v___x_1268_;
goto v_reusejp_1270_;
}
else
{
lean_object* v_reuseFailAlloc_1273_; 
v_reuseFailAlloc_1273_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1273_, 0, v_a_1266_);
v___x_1271_ = v_reuseFailAlloc_1273_;
goto v_reusejp_1270_;
}
v_reusejp_1270_:
{
lean_object* v___x_1272_; 
v___x_1272_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1272_, 0, v___x_1271_);
return v___x_1272_;
}
}
}
else
{
lean_object* v_a_1275_; lean_object* v___f_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; 
v_a_1275_ = lean_ctor_get(v_x_1264_, 0);
lean_inc(v_a_1275_);
lean_dec_ref_known(v_x_1264_, 1);
v___f_1276_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_background___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_1276_, 0, v_action_1262_);
lean_closure_set(v___f_1276_, 1, v_a_1275_);
v___x_1277_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1277_, 0, lean_box(0));
lean_closure_set(v___x_1277_, 1, v___f_1276_);
v___x_1278_ = lean_io_as_task(v___x_1277_, v_prio_1263_);
lean_dec_ref(v___x_1278_);
v___x_1279_ = ((lean_object*)(l_Std_Async_ContextAsync_background___redArg___lam__3___closed__1));
return v___x_1279_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_disown___redArg___lam__1___boxed(lean_object* v_action_1280_, lean_object* v_prio_1281_, lean_object* v_x_1282_, lean_object* v___y_1283_){
_start:
{
lean_object* v_res_1284_; 
v_res_1284_ = l_Std_Async_ContextAsync_disown___redArg___lam__1(v_action_1280_, v_prio_1281_, v_x_1282_);
return v_res_1284_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_disown___redArg(lean_object* v_action_1285_, lean_object* v_prio_1286_){
_start:
{
lean_object* v___f_1288_; lean_object* v___x_1289_; uint8_t v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; 
v___f_1288_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_disown___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1288_, 0, v_action_1285_);
lean_closure_set(v___f_1288_, 1, v_prio_1286_);
v___x_1289_ = lean_unsigned_to_nat(0u);
v___x_1290_ = 0;
v___x_1291_ = l_Std_CancellationContext_new();
v___x_1292_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1292_, 0, v___x_1291_);
v___x_1293_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1293_, 0, v___x_1292_);
v___x_1294_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1289_, v___x_1290_, v___x_1293_, v___f_1288_);
return v___x_1294_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_disown___redArg___boxed(lean_object* v_action_1295_, lean_object* v_prio_1296_, lean_object* v_a_1297_){
_start:
{
lean_object* v_res_1298_; 
v_res_1298_ = l_Std_Async_ContextAsync_disown___redArg(v_action_1295_, v_prio_1296_);
return v_res_1298_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_disown(lean_object* v_00_u03b1_1299_, lean_object* v_action_1300_, lean_object* v_prio_1301_, lean_object* v_a_1302_){
_start:
{
lean_object* v___f_1304_; lean_object* v___x_1305_; uint8_t v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; 
v___f_1304_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_disown___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1304_, 0, v_action_1300_);
lean_closure_set(v___f_1304_, 1, v_prio_1301_);
v___x_1305_ = lean_unsigned_to_nat(0u);
v___x_1306_ = 0;
v___x_1307_ = l_Std_CancellationContext_new();
v___x_1308_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1308_, 0, v___x_1307_);
v___x_1309_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1309_, 0, v___x_1308_);
v___x_1310_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1305_, v___x_1306_, v___x_1309_, v___f_1304_);
return v___x_1310_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_disown___boxed(lean_object* v_00_u03b1_1311_, lean_object* v_action_1312_, lean_object* v_prio_1313_, lean_object* v_a_1314_, lean_object* v_a_1315_){
_start:
{
lean_object* v_res_1316_; 
v_res_1316_ = l_Std_Async_ContextAsync_disown(v_00_u03b1_1311_, v_action_1312_, v_prio_1313_, v_a_1314_);
lean_dec_ref(v_a_1314_);
return v_res_1316_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__2(lean_object* v_x_1317_){
_start:
{
if (lean_ptr_tag(v_x_1317_) == 0)
{
lean_object* v_a_1319_; lean_object* v___x_1321_; uint8_t v_isShared_1322_; uint8_t v_isSharedCheck_1327_; 
v_a_1319_ = lean_ctor_get(v_x_1317_, 0);
v_isSharedCheck_1327_ = !lean_is_exclusive(v_x_1317_);
if (v_isSharedCheck_1327_ == 0)
{
v___x_1321_ = v_x_1317_;
v_isShared_1322_ = v_isSharedCheck_1327_;
goto v_resetjp_1320_;
}
else
{
lean_inc(v_a_1319_);
lean_dec(v_x_1317_);
v___x_1321_ = lean_box(0);
v_isShared_1322_ = v_isSharedCheck_1327_;
goto v_resetjp_1320_;
}
v_resetjp_1320_:
{
lean_object* v___x_1324_; 
if (v_isShared_1322_ == 0)
{
v___x_1324_ = v___x_1321_;
goto v_reusejp_1323_;
}
else
{
lean_object* v_reuseFailAlloc_1326_; 
v_reuseFailAlloc_1326_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1326_, 0, v_a_1319_);
v___x_1324_ = v_reuseFailAlloc_1326_;
goto v_reusejp_1323_;
}
v_reusejp_1323_:
{
lean_object* v___x_1325_; 
v___x_1325_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1325_, 0, v___x_1324_);
return v___x_1325_;
}
}
}
else
{
lean_object* v_a_1328_; lean_object* v___x_1329_; 
v_a_1328_ = lean_ctor_get(v_x_1317_, 0);
lean_inc(v_a_1328_);
lean_dec_ref_known(v_x_1317_, 1);
v___x_1329_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1329_, 0, v_a_1328_);
return v___x_1329_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__2___boxed(lean_object* v_x_1330_, lean_object* v___y_1331_){
_start:
{
lean_object* v_res_1332_; 
v_res_1332_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__2(v_x_1330_);
return v_res_1332_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_ContextAsync_raceAll___redArg___lam__0(lean_object* v_a_1333_){
_start:
{
uint8_t v_tag_1334_; 
v_tag_1334_ = 1;
struct lean_results_1 _res = {v_a_1333_, v_tag_1334_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__0___boxed(lean_object* v_a_1335_){
_start:
{
lean_object* v_res_1336_; 
{
struct lean_results_1 _res = l_Std_Async_ContextAsync_raceAll___redArg___lam__0(v_a_1335_);
v_res_1336_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1336_, 0, _res.v0);
}
return v_res_1336_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__1(lean_object* v_a_1337_, lean_object* v___f_1338_, lean_object* v___f_1339_, lean_object* v_____r_1340_, lean_object* v___y_1341_){
_start:
{
lean_object* v___x_1343_; uint8_t v___x_1344_; lean_object* v___x_1345_; uint8_t v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; 
v___x_1343_ = lean_unsigned_to_nat(0u);
v___x_1344_ = 0;
v___x_1345_ = l_IO_Promise_result_x21___redArg(v_a_1337_);
v___x_1346_ = 1;
v___x_1347_ = lean_task_map(v___f_1338_, v___x_1345_, v___x_1343_, v___x_1346_);
v___x_1348_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1348_, 0, v___x_1347_);
v___x_1349_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1343_, v___x_1344_, v___x_1348_, v___f_1339_);
return v___x_1349_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__1___boxed(lean_object* v_a_1350_, lean_object* v___f_1351_, lean_object* v___f_1352_, lean_object* v_____r_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_){
_start:
{
lean_object* v_res_1356_; 
v_res_1356_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__1(v_a_1350_, v___f_1351_, v___f_1352_, v_____r_1353_, v___y_1354_);
lean_dec_ref(v___y_1354_);
lean_dec(v_a_1350_);
return v_res_1356_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__3(lean_object* v___f_1357_, lean_object* v_a_1358_, lean_object* v_x_1359_){
_start:
{
if (lean_ptr_tag(v_x_1359_) == 0)
{
lean_object* v_a_1361_; lean_object* v___x_1363_; uint8_t v_isShared_1364_; uint8_t v_isSharedCheck_1369_; 
lean_dec_ref(v___f_1357_);
v_a_1361_ = lean_ctor_get(v_x_1359_, 0);
v_isSharedCheck_1369_ = !lean_is_exclusive(v_x_1359_);
if (v_isSharedCheck_1369_ == 0)
{
v___x_1363_ = v_x_1359_;
v_isShared_1364_ = v_isSharedCheck_1369_;
goto v_resetjp_1362_;
}
else
{
lean_inc(v_a_1361_);
lean_dec(v_x_1359_);
v___x_1363_ = lean_box(0);
v_isShared_1364_ = v_isSharedCheck_1369_;
goto v_resetjp_1362_;
}
v_resetjp_1362_:
{
lean_object* v___x_1366_; 
if (v_isShared_1364_ == 0)
{
v___x_1366_ = v___x_1363_;
goto v_reusejp_1365_;
}
else
{
lean_object* v_reuseFailAlloc_1368_; 
v_reuseFailAlloc_1368_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1368_, 0, v_a_1361_);
v___x_1366_ = v_reuseFailAlloc_1368_;
goto v_reusejp_1365_;
}
v_reusejp_1365_:
{
lean_object* v___x_1367_; 
v___x_1367_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1367_, 0, v___x_1366_);
return v___x_1367_;
}
}
}
else
{
lean_object* v_a_1370_; lean_object* v___x_1371_; 
v_a_1370_ = lean_ctor_get(v_x_1359_, 0);
lean_inc(v_a_1370_);
lean_dec_ref_known(v_x_1359_, 1);
lean_inc_ref(v_a_1358_);
v___x_1371_ = lean_apply_3(v___f_1357_, v_a_1370_, v_a_1358_, lean_box(0));
return v___x_1371_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__3___boxed(lean_object* v___f_1372_, lean_object* v_a_1373_, lean_object* v_x_1374_, lean_object* v___y_1375_){
_start:
{
lean_object* v_res_1376_; 
v_res_1376_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__3(v___f_1372_, v_a_1373_, v_x_1374_);
lean_dec_ref(v_a_1373_);
return v_res_1376_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__4(lean_object* v___f_1384_, lean_object* v_a_1385_, lean_object* v___f_1386_, lean_object* v_x_1387_){
_start:
{
if (lean_ptr_tag(v_x_1387_) == 0)
{
lean_object* v_a_1389_; lean_object* v___x_1391_; uint8_t v_isShared_1392_; uint8_t v_isSharedCheck_1397_; 
lean_dec_ref(v___f_1386_);
lean_dec_ref(v___f_1384_);
v_a_1389_ = lean_ctor_get(v_x_1387_, 0);
v_isSharedCheck_1397_ = !lean_is_exclusive(v_x_1387_);
if (v_isSharedCheck_1397_ == 0)
{
v___x_1391_ = v_x_1387_;
v_isShared_1392_ = v_isSharedCheck_1397_;
goto v_resetjp_1390_;
}
else
{
lean_inc(v_a_1389_);
lean_dec(v_x_1387_);
v___x_1391_ = lean_box(0);
v_isShared_1392_ = v_isSharedCheck_1397_;
goto v_resetjp_1390_;
}
v_resetjp_1390_:
{
lean_object* v___x_1394_; 
if (v_isShared_1392_ == 0)
{
v___x_1394_ = v___x_1391_;
goto v_reusejp_1393_;
}
else
{
lean_object* v_reuseFailAlloc_1396_; 
v_reuseFailAlloc_1396_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1396_, 0, v_a_1389_);
v___x_1394_ = v_reuseFailAlloc_1396_;
goto v_reusejp_1393_;
}
v_reusejp_1393_:
{
lean_object* v___x_1395_; 
v___x_1395_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1395_, 0, v___x_1394_);
return v___x_1395_;
}
}
}
else
{
lean_object* v_a_1398_; uint8_t v___x_1399_; 
v_a_1398_ = lean_ctor_get(v_x_1387_, 0);
lean_inc(v_a_1398_);
lean_dec_ref_known(v_x_1387_, 1);
v___x_1399_ = lean_unbox(v_a_1398_);
lean_dec(v_a_1398_);
if (v___x_1399_ == 0)
{
lean_object* v___x_1400_; lean_object* v___x_1401_; 
lean_dec_ref(v___f_1386_);
v___x_1400_ = lean_box(0);
lean_inc_ref(v_a_1385_);
v___x_1401_ = lean_apply_3(v___f_1384_, v___x_1400_, v_a_1385_, lean_box(0));
return v___x_1401_;
}
else
{
lean_object* v___x_1402_; uint8_t v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; 
lean_dec_ref(v___f_1384_);
v___x_1402_ = lean_unsigned_to_nat(0u);
v___x_1403_ = 0;
v___x_1404_ = ((lean_object*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__4___closed__3));
v___x_1405_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1402_, v___x_1403_, v___x_1404_, v___f_1386_);
return v___x_1405_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__4___boxed(lean_object* v___f_1406_, lean_object* v_a_1407_, lean_object* v___f_1408_, lean_object* v_x_1409_, lean_object* v___y_1410_){
_start:
{
lean_object* v_res_1411_; 
v_res_1411_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__4(v___f_1406_, v_a_1407_, v___f_1408_, v_x_1409_);
lean_dec_ref(v_a_1407_);
return v_res_1411_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__5(lean_object* v_a_1412_, lean_object* v_x_1413_){
_start:
{
if (lean_ptr_tag(v_x_1413_) == 0)
{
lean_object* v_a_1415_; lean_object* v___x_1417_; uint8_t v_isShared_1418_; uint8_t v_isSharedCheck_1423_; 
v_a_1415_ = lean_ctor_get(v_x_1413_, 0);
v_isSharedCheck_1423_ = !lean_is_exclusive(v_x_1413_);
if (v_isSharedCheck_1423_ == 0)
{
v___x_1417_ = v_x_1413_;
v_isShared_1418_ = v_isSharedCheck_1423_;
goto v_resetjp_1416_;
}
else
{
lean_inc(v_a_1415_);
lean_dec(v_x_1413_);
v___x_1417_ = lean_box(0);
v_isShared_1418_ = v_isSharedCheck_1423_;
goto v_resetjp_1416_;
}
v_resetjp_1416_:
{
lean_object* v___x_1420_; 
if (v_isShared_1418_ == 0)
{
v___x_1420_ = v___x_1417_;
goto v_reusejp_1419_;
}
else
{
lean_object* v_reuseFailAlloc_1422_; 
v_reuseFailAlloc_1422_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1422_, 0, v_a_1415_);
v___x_1420_ = v_reuseFailAlloc_1422_;
goto v_reusejp_1419_;
}
v_reusejp_1419_:
{
lean_object* v___x_1421_; 
v___x_1421_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1421_, 0, v___x_1420_);
return v___x_1421_;
}
}
}
else
{
lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; 
v___x_1424_ = lean_io_promise_resolve(v_x_1413_, v_a_1412_);
v___x_1425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1425_, 0, v___x_1424_);
v___x_1426_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1426_, 0, v___x_1425_);
return v___x_1426_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__5___boxed(lean_object* v_a_1427_, lean_object* v_x_1428_, lean_object* v___y_1429_){
_start:
{
lean_object* v_res_1430_; 
v_res_1430_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__5(v_a_1427_, v_x_1428_);
lean_dec(v_a_1427_);
return v_res_1430_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__6(lean_object* v_a_1431_, lean_object* v_x_1432_){
_start:
{
if (lean_ptr_tag(v_x_1432_) == 0)
{
lean_object* v_a_1434_; lean_object* v___x_1436_; uint8_t v_isShared_1437_; uint8_t v_isSharedCheck_1443_; 
v_a_1434_ = lean_ctor_get(v_x_1432_, 0);
v_isSharedCheck_1443_ = !lean_is_exclusive(v_x_1432_);
if (v_isSharedCheck_1443_ == 0)
{
v___x_1436_ = v_x_1432_;
v_isShared_1437_ = v_isSharedCheck_1443_;
goto v_resetjp_1435_;
}
else
{
lean_inc(v_a_1434_);
lean_dec(v_x_1432_);
v___x_1436_ = lean_box(0);
v_isShared_1437_ = v_isSharedCheck_1443_;
goto v_resetjp_1435_;
}
v_resetjp_1435_:
{
lean_object* v___x_1439_; 
if (v_isShared_1437_ == 0)
{
v___x_1439_ = v___x_1436_;
goto v_reusejp_1438_;
}
else
{
lean_object* v_reuseFailAlloc_1442_; 
v_reuseFailAlloc_1442_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1442_, 0, v_a_1434_);
v___x_1439_ = v_reuseFailAlloc_1442_;
goto v_reusejp_1438_;
}
v_reusejp_1438_:
{
lean_object* v___x_1440_; lean_object* v___x_1441_; 
v___x_1440_ = lean_io_promise_resolve(v___x_1439_, v_a_1431_);
v___x_1441_ = ((lean_object*)(l_Std_Async_ContextAsync_background___redArg___lam__3___closed__1));
return v___x_1441_;
}
}
}
else
{
lean_object* v___x_1444_; 
v___x_1444_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1444_, 0, v_x_1432_);
return v___x_1444_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__6___boxed(lean_object* v_a_1445_, lean_object* v_x_1446_, lean_object* v___y_1447_){
_start:
{
lean_object* v_res_1448_; 
v_res_1448_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__6(v_a_1445_, v_x_1446_);
lean_dec(v_a_1445_);
return v_res_1448_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__7(lean_object* v_a_1449_, lean_object* v___f_1450_, lean_object* v___f_1451_){
_start:
{
lean_object* v___x_1453_; uint8_t v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; 
v___x_1453_ = lean_unsigned_to_nat(0u);
v___x_1454_ = 0;
v___x_1455_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1455_, 0, v_a_1449_);
v___x_1456_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1453_, v___x_1454_, v___x_1455_, v___f_1450_);
v___x_1457_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1453_, v___x_1454_, v___x_1456_, v___f_1451_);
return v___x_1457_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__7___boxed(lean_object* v_a_1458_, lean_object* v___f_1459_, lean_object* v___f_1460_, lean_object* v___y_1461_){
_start:
{
lean_object* v_res_1462_; 
v_res_1462_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__7(v_a_1458_, v___f_1459_, v___f_1460_);
return v_res_1462_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__8(lean_object* v___f_1463_, lean_object* v___f_1464_, lean_object* v_prio_1465_, lean_object* v_x_1466_){
_start:
{
if (lean_ptr_tag(v_x_1466_) == 0)
{
lean_object* v_a_1468_; lean_object* v___x_1470_; uint8_t v_isShared_1471_; uint8_t v_isSharedCheck_1476_; 
lean_dec(v_prio_1465_);
lean_dec_ref(v___f_1464_);
lean_dec_ref(v___f_1463_);
v_a_1468_ = lean_ctor_get(v_x_1466_, 0);
v_isSharedCheck_1476_ = !lean_is_exclusive(v_x_1466_);
if (v_isSharedCheck_1476_ == 0)
{
v___x_1470_ = v_x_1466_;
v_isShared_1471_ = v_isSharedCheck_1476_;
goto v_resetjp_1469_;
}
else
{
lean_inc(v_a_1468_);
lean_dec(v_x_1466_);
v___x_1470_ = lean_box(0);
v_isShared_1471_ = v_isSharedCheck_1476_;
goto v_resetjp_1469_;
}
v_resetjp_1469_:
{
lean_object* v___x_1473_; 
if (v_isShared_1471_ == 0)
{
v___x_1473_ = v___x_1470_;
goto v_reusejp_1472_;
}
else
{
lean_object* v_reuseFailAlloc_1475_; 
v_reuseFailAlloc_1475_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1475_, 0, v_a_1468_);
v___x_1473_ = v_reuseFailAlloc_1475_;
goto v_reusejp_1472_;
}
v_reusejp_1472_:
{
lean_object* v___x_1474_; 
v___x_1474_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1474_, 0, v___x_1473_);
return v___x_1474_;
}
}
}
else
{
lean_object* v_a_1477_; lean_object* v___f_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; 
v_a_1477_ = lean_ctor_get(v_x_1466_, 0);
lean_inc(v_a_1477_);
lean_dec_ref_known(v_x_1466_, 1);
v___f_1478_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__7___boxed), 4, 3);
lean_closure_set(v___f_1478_, 0, v_a_1477_);
lean_closure_set(v___f_1478_, 1, v___f_1463_);
lean_closure_set(v___f_1478_, 2, v___f_1464_);
v___x_1479_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1479_, 0, lean_box(0));
lean_closure_set(v___x_1479_, 1, v___f_1478_);
v___x_1480_ = lean_io_as_task(v___x_1479_, v_prio_1465_);
lean_dec_ref(v___x_1480_);
v___x_1481_ = ((lean_object*)(l_Std_Async_ContextAsync_background___redArg___lam__3___closed__1));
return v___x_1481_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__8___boxed(lean_object* v___f_1482_, lean_object* v___f_1483_, lean_object* v_prio_1484_, lean_object* v_x_1485_, lean_object* v___y_1486_){
_start:
{
lean_object* v_res_1487_; 
v_res_1487_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__8(v___f_1482_, v___f_1483_, v_prio_1484_, v_x_1485_);
return v_res_1487_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__9(lean_object* v_x_1488_, lean_object* v_a_1489_){
_start:
{
lean_object* v___x_1491_; 
v___x_1491_ = lean_apply_2(v_x_1488_, v_a_1489_, lean_box(0));
return v___x_1491_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__9___boxed(lean_object* v_x_1492_, lean_object* v_a_1493_, lean_object* v___y_1494_){
_start:
{
lean_object* v_res_1495_; 
v_res_1495_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__9(v_x_1492_, v_a_1493_);
return v_res_1495_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__10(lean_object* v_x_1496_, lean_object* v_prio_1497_, lean_object* v___f_1498_, lean_object* v___f_1499_, lean_object* v_x_1500_){
_start:
{
if (lean_ptr_tag(v_x_1500_) == 0)
{
lean_object* v_a_1502_; lean_object* v___x_1504_; uint8_t v_isShared_1505_; uint8_t v_isSharedCheck_1510_; 
lean_dec_ref(v___f_1499_);
lean_dec_ref(v___f_1498_);
lean_dec(v_prio_1497_);
lean_dec_ref(v_x_1496_);
v_a_1502_ = lean_ctor_get(v_x_1500_, 0);
v_isSharedCheck_1510_ = !lean_is_exclusive(v_x_1500_);
if (v_isSharedCheck_1510_ == 0)
{
v___x_1504_ = v_x_1500_;
v_isShared_1505_ = v_isSharedCheck_1510_;
goto v_resetjp_1503_;
}
else
{
lean_inc(v_a_1502_);
lean_dec(v_x_1500_);
v___x_1504_ = lean_box(0);
v_isShared_1505_ = v_isSharedCheck_1510_;
goto v_resetjp_1503_;
}
v_resetjp_1503_:
{
lean_object* v___x_1507_; 
if (v_isShared_1505_ == 0)
{
v___x_1507_ = v___x_1504_;
goto v_reusejp_1506_;
}
else
{
lean_object* v_reuseFailAlloc_1509_; 
v_reuseFailAlloc_1509_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1509_, 0, v_a_1502_);
v___x_1507_ = v_reuseFailAlloc_1509_;
goto v_reusejp_1506_;
}
v_reusejp_1506_:
{
lean_object* v___x_1508_; 
v___x_1508_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1508_, 0, v___x_1507_);
return v___x_1508_;
}
}
}
else
{
lean_object* v_a_1511_; lean_object* v___x_1513_; uint8_t v_isShared_1514_; uint8_t v_isSharedCheck_1527_; 
v_a_1511_ = lean_ctor_get(v_x_1500_, 0);
v_isSharedCheck_1527_ = !lean_is_exclusive(v_x_1500_);
if (v_isSharedCheck_1527_ == 0)
{
v___x_1513_ = v_x_1500_;
v_isShared_1514_ = v_isSharedCheck_1527_;
goto v_resetjp_1512_;
}
else
{
lean_inc(v_a_1511_);
lean_dec(v_x_1500_);
v___x_1513_ = lean_box(0);
v_isShared_1514_ = v_isSharedCheck_1527_;
goto v_resetjp_1512_;
}
v_resetjp_1512_:
{
lean_object* v___f_1515_; lean_object* v___x_1516_; uint8_t v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; uint8_t v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1523_; 
v___f_1515_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__9___boxed), 3, 2);
lean_closure_set(v___f_1515_, 0, v_x_1496_);
lean_closure_set(v___f_1515_, 1, v_a_1511_);
v___x_1516_ = lean_unsigned_to_nat(0u);
v___x_1517_ = 0;
v___x_1518_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1518_, 0, lean_box(0));
lean_closure_set(v___x_1518_, 1, v___f_1515_);
v___x_1519_ = lean_io_as_task(v___x_1518_, v_prio_1497_);
v___x_1520_ = 1;
v___x_1521_ = lean_task_bind(v___x_1519_, v___f_1498_, v___x_1516_, v___x_1520_);
if (v_isShared_1514_ == 0)
{
lean_ctor_set(v___x_1513_, 0, v___x_1521_);
v___x_1523_ = v___x_1513_;
goto v_reusejp_1522_;
}
else
{
lean_object* v_reuseFailAlloc_1526_; 
v_reuseFailAlloc_1526_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1526_, 0, v___x_1521_);
v___x_1523_ = v_reuseFailAlloc_1526_;
goto v_reusejp_1522_;
}
v_reusejp_1522_:
{
lean_object* v___x_1524_; lean_object* v___x_1525_; 
v___x_1524_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1524_, 0, v___x_1523_);
v___x_1525_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1516_, v___x_1517_, v___x_1524_, v___f_1499_);
return v___x_1525_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__10___boxed(lean_object* v_x_1528_, lean_object* v_prio_1529_, lean_object* v___f_1530_, lean_object* v___f_1531_, lean_object* v_x_1532_, lean_object* v___y_1533_){
_start:
{
lean_object* v_res_1534_; 
v_res_1534_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__10(v_x_1528_, v_prio_1529_, v___f_1530_, v___f_1531_, v_x_1532_);
return v_res_1534_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__11(lean_object* v_a_1535_, lean_object* v___f_1536_, lean_object* v_x_1537_){
_start:
{
if (lean_ptr_tag(v_x_1537_) == 0)
{
lean_object* v___x_1539_; 
lean_dec_ref(v___f_1536_);
lean_dec_ref(v_a_1535_);
v___x_1539_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1539_, 0, v_x_1537_);
return v___x_1539_;
}
else
{
lean_object* v___x_1541_; uint8_t v_isShared_1542_; uint8_t v_isSharedCheck_1551_; 
v_isSharedCheck_1551_ = !lean_is_exclusive(v_x_1537_);
if (v_isSharedCheck_1551_ == 0)
{
lean_object* v_unused_1552_; 
v_unused_1552_ = lean_ctor_get(v_x_1537_, 0);
lean_dec(v_unused_1552_);
v___x_1541_ = v_x_1537_;
v_isShared_1542_ = v_isSharedCheck_1551_;
goto v_resetjp_1540_;
}
else
{
lean_dec(v_x_1537_);
v___x_1541_ = lean_box(0);
v_isShared_1542_ = v_isSharedCheck_1551_;
goto v_resetjp_1540_;
}
v_resetjp_1540_:
{
lean_object* v___x_1543_; uint8_t v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1547_; 
v___x_1543_ = lean_unsigned_to_nat(0u);
v___x_1544_ = 0;
v___x_1545_ = l_Std_CancellationContext_fork(v_a_1535_);
if (v_isShared_1542_ == 0)
{
lean_ctor_set(v___x_1541_, 0, v___x_1545_);
v___x_1547_ = v___x_1541_;
goto v_reusejp_1546_;
}
else
{
lean_object* v_reuseFailAlloc_1550_; 
v_reuseFailAlloc_1550_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1550_, 0, v___x_1545_);
v___x_1547_ = v_reuseFailAlloc_1550_;
goto v_reusejp_1546_;
}
v_reusejp_1546_:
{
lean_object* v___x_1548_; lean_object* v___x_1549_; 
v___x_1548_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1548_, 0, v___x_1547_);
v___x_1549_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1543_, v___x_1544_, v___x_1548_, v___f_1536_);
return v___x_1549_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__11___boxed(lean_object* v_a_1553_, lean_object* v___f_1554_, lean_object* v_x_1555_, lean_object* v___y_1556_){
_start:
{
lean_object* v_res_1557_; 
v_res_1557_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__11(v_a_1553_, v___f_1554_, v_x_1555_);
return v_res_1557_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__12(lean_object* v_prio_1558_, lean_object* v___f_1559_, lean_object* v___f_1560_, lean_object* v_a_1561_, lean_object* v_a_1562_, lean_object* v_x_1563_, lean_object* v___y_1564_){
_start:
{
lean_object* v___f_1566_; lean_object* v___f_1567_; uint8_t v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; 
v___f_1566_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__10___boxed), 6, 4);
lean_closure_set(v___f_1566_, 0, v_x_1563_);
lean_closure_set(v___f_1566_, 1, v_prio_1558_);
lean_closure_set(v___f_1566_, 2, v___f_1559_);
lean_closure_set(v___f_1566_, 3, v___f_1560_);
v___f_1567_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__11___boxed), 4, 2);
lean_closure_set(v___f_1567_, 0, v_a_1561_);
lean_closure_set(v___f_1567_, 1, v___f_1566_);
v___x_1568_ = 0;
v___x_1569_ = lean_unsigned_to_nat(0u);
v___x_1570_ = lean_box(v___x_1568_);
v___x_1571_ = lean_st_ref_swap(v_a_1562_, v___x_1570_);
lean_dec(v___x_1571_);
v___x_1572_ = ((lean_object*)(l_Std_Async_ContextAsync_background___redArg___lam__3___closed__1));
v___x_1573_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1569_, v___x_1568_, v___x_1572_, v___f_1567_);
return v___x_1573_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__12___boxed(lean_object* v_prio_1574_, lean_object* v___f_1575_, lean_object* v___f_1576_, lean_object* v_a_1577_, lean_object* v_a_1578_, lean_object* v_x_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_){
_start:
{
lean_object* v_res_1582_; 
v_res_1582_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__12(v_prio_1574_, v___f_1575_, v___f_1576_, v_a_1577_, v_a_1578_, v_x_1579_, v___y_1580_);
lean_dec_ref(v___y_1580_);
lean_dec(v_a_1578_);
return v_res_1582_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__13(lean_object* v_a_1583_, lean_object* v___f_1584_, lean_object* v_a_1585_){
_start:
{
lean_object* v___x_1587_; uint8_t v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; 
v___x_1587_ = lean_unsigned_to_nat(0u);
v___x_1588_ = 0;
v___x_1589_ = lean_st_ref_get(v_a_1583_);
v___x_1590_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1590_, 0, v___x_1589_);
v___x_1591_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1591_, 0, v___x_1590_);
v___x_1592_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1587_, v___x_1588_, v___x_1591_, v___f_1584_);
return v___x_1592_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__13___boxed(lean_object* v_a_1593_, lean_object* v___f_1594_, lean_object* v_a_1595_, lean_object* v___y_1596_){
_start:
{
lean_object* v_res_1597_; 
v_res_1597_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__13(v_a_1593_, v___f_1594_, v_a_1595_);
lean_dec(v_a_1593_);
return v_res_1597_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__15(lean_object* v_prio_1598_, lean_object* v___f_1599_, lean_object* v___f_1600_, lean_object* v_a_1601_, lean_object* v___f_1602_, lean_object* v___f_1603_, lean_object* v_inst_1604_, lean_object* v_xs_1605_, lean_object* v_a_1606_, lean_object* v_x_1607_){
_start:
{
if (lean_ptr_tag(v_x_1607_) == 0)
{
lean_object* v_a_1609_; lean_object* v___x_1611_; uint8_t v_isShared_1612_; uint8_t v_isSharedCheck_1617_; 
lean_dec(v_xs_1605_);
lean_dec_ref(v_inst_1604_);
lean_dec(v___f_1603_);
lean_dec_ref(v___f_1602_);
lean_dec_ref(v_a_1601_);
lean_dec_ref(v___f_1600_);
lean_dec_ref(v___f_1599_);
lean_dec(v_prio_1598_);
v_a_1609_ = lean_ctor_get(v_x_1607_, 0);
v_isSharedCheck_1617_ = !lean_is_exclusive(v_x_1607_);
if (v_isSharedCheck_1617_ == 0)
{
v___x_1611_ = v_x_1607_;
v_isShared_1612_ = v_isSharedCheck_1617_;
goto v_resetjp_1610_;
}
else
{
lean_inc(v_a_1609_);
lean_dec(v_x_1607_);
v___x_1611_ = lean_box(0);
v_isShared_1612_ = v_isSharedCheck_1617_;
goto v_resetjp_1610_;
}
v_resetjp_1610_:
{
lean_object* v___x_1614_; 
if (v_isShared_1612_ == 0)
{
v___x_1614_ = v___x_1611_;
goto v_reusejp_1613_;
}
else
{
lean_object* v_reuseFailAlloc_1616_; 
v_reuseFailAlloc_1616_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1616_, 0, v_a_1609_);
v___x_1614_ = v_reuseFailAlloc_1616_;
goto v_reusejp_1613_;
}
v_reusejp_1613_:
{
lean_object* v___x_1615_; 
v___x_1615_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1615_, 0, v___x_1614_);
return v___x_1615_;
}
}
}
else
{
lean_object* v_a_1618_; lean_object* v___f_1619_; lean_object* v___f_1620_; lean_object* v___x_1621_; lean_object* v___f_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; uint8_t v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___y_1630_; 
v_a_1618_ = lean_ctor_get(v_x_1607_, 0);
lean_inc_n(v_a_1618_, 2);
lean_dec_ref_known(v_x_1607_, 1);
lean_inc_ref(v_a_1601_);
v___f_1619_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__12___boxed), 8, 5);
lean_closure_set(v___f_1619_, 0, v_prio_1598_);
lean_closure_set(v___f_1619_, 1, v___f_1599_);
lean_closure_set(v___f_1619_, 2, v___f_1600_);
lean_closure_set(v___f_1619_, 3, v_a_1601_);
lean_closure_set(v___f_1619_, 4, v_a_1618_);
v___f_1620_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__13___boxed), 4, 2);
lean_closure_set(v___f_1620_, 0, v_a_1618_);
lean_closure_set(v___f_1620_, 1, v___f_1602_);
v___x_1621_ = lean_box(2);
v___f_1622_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_1622_, 0, v_a_1601_);
lean_closure_set(v___f_1622_, 1, v___x_1621_);
v___x_1623_ = lean_alloc_closure((void*)(l_Except_map___boxed), 5, 4);
lean_closure_set(v___x_1623_, 0, lean_box(0));
lean_closure_set(v___x_1623_, 1, lean_box(0));
lean_closure_set(v___x_1623_, 2, lean_box(0));
lean_closure_set(v___x_1623_, 3, v___f_1603_);
v___x_1624_ = lean_unsigned_to_nat(0u);
v___x_1625_ = 0;
lean_inc_ref(v_a_1606_);
v___x_1626_ = lean_apply_3(v_inst_1604_, v_xs_1605_, v___f_1619_, v_a_1606_);
v___x_1627_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_bind___boxed), 6, 5);
lean_closure_set(v___x_1627_, 0, lean_box(0));
lean_closure_set(v___x_1627_, 1, lean_box(0));
lean_closure_set(v___x_1627_, 2, lean_box(0));
lean_closure_set(v___x_1627_, 3, v___x_1626_);
lean_closure_set(v___x_1627_, 4, v___f_1620_);
v___x_1628_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___x_1627_, v___f_1622_, v___x_1624_, v___x_1625_);
if (lean_ptr_tag(v___x_1628_) == 0)
{
lean_object* v_a_1632_; 
lean_dec_ref(v___x_1623_);
v_a_1632_ = lean_ctor_get(v___x_1628_, 0);
lean_inc(v_a_1632_);
lean_dec_ref_known(v___x_1628_, 1);
if (lean_obj_tag(v_a_1632_) == 0)
{
lean_object* v_a_1633_; lean_object* v___x_1635_; uint8_t v_isShared_1636_; uint8_t v_isSharedCheck_1640_; 
v_a_1633_ = lean_ctor_get(v_a_1632_, 0);
v_isSharedCheck_1640_ = !lean_is_exclusive(v_a_1632_);
if (v_isSharedCheck_1640_ == 0)
{
v___x_1635_ = v_a_1632_;
v_isShared_1636_ = v_isSharedCheck_1640_;
goto v_resetjp_1634_;
}
else
{
lean_inc(v_a_1633_);
lean_dec(v_a_1632_);
v___x_1635_ = lean_box(0);
v_isShared_1636_ = v_isSharedCheck_1640_;
goto v_resetjp_1634_;
}
v_resetjp_1634_:
{
lean_object* v___x_1638_; 
if (v_isShared_1636_ == 0)
{
v___x_1638_ = v___x_1635_;
goto v_reusejp_1637_;
}
else
{
lean_object* v_reuseFailAlloc_1639_; 
v_reuseFailAlloc_1639_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1639_, 0, v_a_1633_);
v___x_1638_ = v_reuseFailAlloc_1639_;
goto v_reusejp_1637_;
}
v_reusejp_1637_:
{
v___y_1630_ = v___x_1638_;
goto v___jp_1629_;
}
}
}
else
{
lean_object* v_a_1641_; lean_object* v___x_1643_; uint8_t v_isShared_1644_; uint8_t v_isSharedCheck_1649_; 
v_a_1641_ = lean_ctor_get(v_a_1632_, 0);
v_isSharedCheck_1649_ = !lean_is_exclusive(v_a_1632_);
if (v_isSharedCheck_1649_ == 0)
{
v___x_1643_ = v_a_1632_;
v_isShared_1644_ = v_isSharedCheck_1649_;
goto v_resetjp_1642_;
}
else
{
lean_inc(v_a_1641_);
lean_dec(v_a_1632_);
v___x_1643_ = lean_box(0);
v_isShared_1644_ = v_isSharedCheck_1649_;
goto v_resetjp_1642_;
}
v_resetjp_1642_:
{
lean_object* v_fst_1645_; lean_object* v___x_1647_; 
v_fst_1645_ = lean_ctor_get(v_a_1641_, 0);
lean_inc(v_fst_1645_);
lean_dec(v_a_1641_);
if (v_isShared_1644_ == 0)
{
lean_ctor_set(v___x_1643_, 0, v_fst_1645_);
v___x_1647_ = v___x_1643_;
goto v_reusejp_1646_;
}
else
{
lean_object* v_reuseFailAlloc_1648_; 
v_reuseFailAlloc_1648_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1648_, 0, v_fst_1645_);
v___x_1647_ = v_reuseFailAlloc_1648_;
goto v_reusejp_1646_;
}
v_reusejp_1646_:
{
v___y_1630_ = v___x_1647_;
goto v___jp_1629_;
}
}
}
}
else
{
lean_object* v_a_1650_; lean_object* v___x_1652_; uint8_t v_isShared_1653_; uint8_t v_isSharedCheck_1658_; 
v_a_1650_ = lean_ctor_get(v___x_1628_, 0);
v_isSharedCheck_1658_ = !lean_is_exclusive(v___x_1628_);
if (v_isSharedCheck_1658_ == 0)
{
v___x_1652_ = v___x_1628_;
v_isShared_1653_ = v_isSharedCheck_1658_;
goto v_resetjp_1651_;
}
else
{
lean_inc(v_a_1650_);
lean_dec(v___x_1628_);
v___x_1652_ = lean_box(0);
v_isShared_1653_ = v_isSharedCheck_1658_;
goto v_resetjp_1651_;
}
v_resetjp_1651_:
{
lean_object* v___x_1654_; lean_object* v___x_1656_; 
v___x_1654_ = lean_task_map(v___x_1623_, v_a_1650_, v___x_1624_, v___x_1625_);
if (v_isShared_1653_ == 0)
{
lean_ctor_set(v___x_1652_, 0, v___x_1654_);
v___x_1656_ = v___x_1652_;
goto v_reusejp_1655_;
}
else
{
lean_object* v_reuseFailAlloc_1657_; 
v_reuseFailAlloc_1657_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1657_, 0, v___x_1654_);
v___x_1656_ = v_reuseFailAlloc_1657_;
goto v_reusejp_1655_;
}
v_reusejp_1655_:
{
return v___x_1656_;
}
}
}
v___jp_1629_:
{
lean_object* v___x_1631_; 
v___x_1631_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1631_, 0, v___y_1630_);
return v___x_1631_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__15___boxed(lean_object* v_prio_1659_, lean_object* v___f_1660_, lean_object* v___f_1661_, lean_object* v_a_1662_, lean_object* v___f_1663_, lean_object* v___f_1664_, lean_object* v_inst_1665_, lean_object* v_xs_1666_, lean_object* v_a_1667_, lean_object* v_x_1668_, lean_object* v___y_1669_){
_start:
{
lean_object* v_res_1670_; 
v_res_1670_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__15(v_prio_1659_, v___f_1660_, v___f_1661_, v_a_1662_, v___f_1663_, v___f_1664_, v_inst_1665_, v_xs_1666_, v_a_1667_, v_x_1668_);
lean_dec_ref(v_a_1667_);
return v_res_1670_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__14(lean_object* v___f_1671_, lean_object* v___f_1672_, lean_object* v_a_1673_, lean_object* v_prio_1674_, lean_object* v___f_1675_, lean_object* v_a_1676_, lean_object* v___f_1677_, lean_object* v_inst_1678_, lean_object* v_xs_1679_, lean_object* v_x_1680_){
_start:
{
if (lean_ptr_tag(v_x_1680_) == 0)
{
lean_object* v_a_1682_; lean_object* v___x_1684_; uint8_t v_isShared_1685_; uint8_t v_isSharedCheck_1690_; 
lean_dec(v_xs_1679_);
lean_dec_ref(v_inst_1678_);
lean_dec(v___f_1677_);
lean_dec_ref(v_a_1676_);
lean_dec_ref(v___f_1675_);
lean_dec(v_prio_1674_);
lean_dec_ref(v___f_1672_);
lean_dec_ref(v___f_1671_);
v_a_1682_ = lean_ctor_get(v_x_1680_, 0);
v_isSharedCheck_1690_ = !lean_is_exclusive(v_x_1680_);
if (v_isSharedCheck_1690_ == 0)
{
v___x_1684_ = v_x_1680_;
v_isShared_1685_ = v_isSharedCheck_1690_;
goto v_resetjp_1683_;
}
else
{
lean_inc(v_a_1682_);
lean_dec(v_x_1680_);
v___x_1684_ = lean_box(0);
v_isShared_1685_ = v_isSharedCheck_1690_;
goto v_resetjp_1683_;
}
v_resetjp_1683_:
{
lean_object* v___x_1687_; 
if (v_isShared_1685_ == 0)
{
v___x_1687_ = v___x_1684_;
goto v_reusejp_1686_;
}
else
{
lean_object* v_reuseFailAlloc_1689_; 
v_reuseFailAlloc_1689_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1689_, 0, v_a_1682_);
v___x_1687_ = v_reuseFailAlloc_1689_;
goto v_reusejp_1686_;
}
v_reusejp_1686_:
{
lean_object* v___x_1688_; 
v___x_1688_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1688_, 0, v___x_1687_);
return v___x_1688_;
}
}
}
else
{
lean_object* v_a_1691_; lean_object* v___x_1693_; uint8_t v_isShared_1694_; uint8_t v_isSharedCheck_1712_; 
v_a_1691_ = lean_ctor_get(v_x_1680_, 0);
v_isSharedCheck_1712_ = !lean_is_exclusive(v_x_1680_);
if (v_isSharedCheck_1712_ == 0)
{
v___x_1693_ = v_x_1680_;
v_isShared_1694_ = v_isSharedCheck_1712_;
goto v_resetjp_1692_;
}
else
{
lean_inc(v_a_1691_);
lean_dec(v_x_1680_);
v___x_1693_ = lean_box(0);
v_isShared_1694_ = v_isSharedCheck_1712_;
goto v_resetjp_1692_;
}
v_resetjp_1692_:
{
lean_object* v___f_1695_; lean_object* v___f_1696_; lean_object* v___f_1697_; lean_object* v___f_1698_; lean_object* v___f_1699_; lean_object* v___f_1700_; lean_object* v___f_1701_; uint8_t v___x_1702_; lean_object* v___x_1703_; uint8_t v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1708_; 
lean_inc_n(v_a_1691_, 2);
v___f_1695_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__1___boxed), 6, 3);
lean_closure_set(v___f_1695_, 0, v_a_1691_);
lean_closure_set(v___f_1695_, 1, v___f_1671_);
lean_closure_set(v___f_1695_, 2, v___f_1672_);
lean_inc_ref_n(v_a_1673_, 3);
lean_inc_ref(v___f_1695_);
v___f_1696_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__3___boxed), 4, 2);
lean_closure_set(v___f_1696_, 0, v___f_1695_);
lean_closure_set(v___f_1696_, 1, v_a_1673_);
v___f_1697_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__4___boxed), 5, 3);
lean_closure_set(v___f_1697_, 0, v___f_1695_);
lean_closure_set(v___f_1697_, 1, v_a_1673_);
lean_closure_set(v___f_1697_, 2, v___f_1696_);
v___f_1698_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__5___boxed), 3, 1);
lean_closure_set(v___f_1698_, 0, v_a_1691_);
v___f_1699_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__6___boxed), 3, 1);
lean_closure_set(v___f_1699_, 0, v_a_1691_);
lean_inc(v_prio_1674_);
v___f_1700_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__8___boxed), 5, 3);
lean_closure_set(v___f_1700_, 0, v___f_1698_);
lean_closure_set(v___f_1700_, 1, v___f_1699_);
lean_closure_set(v___f_1700_, 2, v_prio_1674_);
v___f_1701_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__15___boxed), 11, 9);
lean_closure_set(v___f_1701_, 0, v_prio_1674_);
lean_closure_set(v___f_1701_, 1, v___f_1675_);
lean_closure_set(v___f_1701_, 2, v___f_1700_);
lean_closure_set(v___f_1701_, 3, v_a_1676_);
lean_closure_set(v___f_1701_, 4, v___f_1697_);
lean_closure_set(v___f_1701_, 5, v___f_1677_);
lean_closure_set(v___f_1701_, 6, v_inst_1678_);
lean_closure_set(v___f_1701_, 7, v_xs_1679_);
lean_closure_set(v___f_1701_, 8, v_a_1673_);
v___x_1702_ = 1;
v___x_1703_ = lean_unsigned_to_nat(0u);
v___x_1704_ = 0;
v___x_1705_ = lean_box(v___x_1702_);
v___x_1706_ = lean_st_mk_ref(v___x_1705_);
if (v_isShared_1694_ == 0)
{
lean_ctor_set(v___x_1693_, 0, v___x_1706_);
v___x_1708_ = v___x_1693_;
goto v_reusejp_1707_;
}
else
{
lean_object* v_reuseFailAlloc_1711_; 
v_reuseFailAlloc_1711_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1711_, 0, v___x_1706_);
v___x_1708_ = v_reuseFailAlloc_1711_;
goto v_reusejp_1707_;
}
v_reusejp_1707_:
{
lean_object* v___x_1709_; lean_object* v___x_1710_; 
v___x_1709_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1709_, 0, v___x_1708_);
v___x_1710_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1703_, v___x_1704_, v___x_1709_, v___f_1701_);
return v___x_1710_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__14___boxed(lean_object* v___f_1713_, lean_object* v___f_1714_, lean_object* v_a_1715_, lean_object* v_prio_1716_, lean_object* v___f_1717_, lean_object* v_a_1718_, lean_object* v___f_1719_, lean_object* v_inst_1720_, lean_object* v_xs_1721_, lean_object* v_x_1722_, lean_object* v___y_1723_){
_start:
{
lean_object* v_res_1724_; 
v_res_1724_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__14(v___f_1713_, v___f_1714_, v_a_1715_, v_prio_1716_, v___f_1717_, v_a_1718_, v___f_1719_, v_inst_1720_, v_xs_1721_, v_x_1722_);
lean_dec_ref(v_a_1715_);
return v_res_1724_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__16(lean_object* v___f_1725_, lean_object* v___f_1726_, lean_object* v_a_1727_, lean_object* v_prio_1728_, lean_object* v___f_1729_, lean_object* v___f_1730_, lean_object* v_inst_1731_, lean_object* v_xs_1732_, lean_object* v_x_1733_){
_start:
{
if (lean_ptr_tag(v_x_1733_) == 0)
{
lean_object* v_a_1735_; lean_object* v___x_1737_; uint8_t v_isShared_1738_; uint8_t v_isSharedCheck_1743_; 
lean_dec(v_xs_1732_);
lean_dec_ref(v_inst_1731_);
lean_dec(v___f_1730_);
lean_dec_ref(v___f_1729_);
lean_dec(v_prio_1728_);
lean_dec_ref(v___f_1726_);
lean_dec_ref(v___f_1725_);
v_a_1735_ = lean_ctor_get(v_x_1733_, 0);
v_isSharedCheck_1743_ = !lean_is_exclusive(v_x_1733_);
if (v_isSharedCheck_1743_ == 0)
{
v___x_1737_ = v_x_1733_;
v_isShared_1738_ = v_isSharedCheck_1743_;
goto v_resetjp_1736_;
}
else
{
lean_inc(v_a_1735_);
lean_dec(v_x_1733_);
v___x_1737_ = lean_box(0);
v_isShared_1738_ = v_isSharedCheck_1743_;
goto v_resetjp_1736_;
}
v_resetjp_1736_:
{
lean_object* v___x_1740_; 
if (v_isShared_1738_ == 0)
{
v___x_1740_ = v___x_1737_;
goto v_reusejp_1739_;
}
else
{
lean_object* v_reuseFailAlloc_1742_; 
v_reuseFailAlloc_1742_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1742_, 0, v_a_1735_);
v___x_1740_ = v_reuseFailAlloc_1742_;
goto v_reusejp_1739_;
}
v_reusejp_1739_:
{
lean_object* v___x_1741_; 
v___x_1741_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1741_, 0, v___x_1740_);
return v___x_1741_;
}
}
}
else
{
lean_object* v_a_1744_; lean_object* v___x_1746_; uint8_t v_isShared_1747_; uint8_t v_isSharedCheck_1757_; 
v_a_1744_ = lean_ctor_get(v_x_1733_, 0);
v_isSharedCheck_1757_ = !lean_is_exclusive(v_x_1733_);
if (v_isSharedCheck_1757_ == 0)
{
v___x_1746_ = v_x_1733_;
v_isShared_1747_ = v_isSharedCheck_1757_;
goto v_resetjp_1745_;
}
else
{
lean_inc(v_a_1744_);
lean_dec(v_x_1733_);
v___x_1746_ = lean_box(0);
v_isShared_1747_ = v_isSharedCheck_1757_;
goto v_resetjp_1745_;
}
v_resetjp_1745_:
{
lean_object* v___f_1748_; lean_object* v___x_1749_; uint8_t v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1753_; 
lean_inc_ref(v_a_1727_);
v___f_1748_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__14___boxed), 11, 9);
lean_closure_set(v___f_1748_, 0, v___f_1725_);
lean_closure_set(v___f_1748_, 1, v___f_1726_);
lean_closure_set(v___f_1748_, 2, v_a_1727_);
lean_closure_set(v___f_1748_, 3, v_prio_1728_);
lean_closure_set(v___f_1748_, 4, v___f_1729_);
lean_closure_set(v___f_1748_, 5, v_a_1744_);
lean_closure_set(v___f_1748_, 6, v___f_1730_);
lean_closure_set(v___f_1748_, 7, v_inst_1731_);
lean_closure_set(v___f_1748_, 8, v_xs_1732_);
v___x_1749_ = lean_unsigned_to_nat(0u);
v___x_1750_ = 0;
v___x_1751_ = lean_io_promise_new();
if (v_isShared_1747_ == 0)
{
lean_ctor_set(v___x_1746_, 0, v___x_1751_);
v___x_1753_ = v___x_1746_;
goto v_reusejp_1752_;
}
else
{
lean_object* v_reuseFailAlloc_1756_; 
v_reuseFailAlloc_1756_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1756_, 0, v___x_1751_);
v___x_1753_ = v_reuseFailAlloc_1756_;
goto v_reusejp_1752_;
}
v_reusejp_1752_:
{
lean_object* v___x_1754_; lean_object* v___x_1755_; 
v___x_1754_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1754_, 0, v___x_1753_);
v___x_1755_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1749_, v___x_1750_, v___x_1754_, v___f_1748_);
return v___x_1755_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__16___boxed(lean_object* v___f_1758_, lean_object* v___f_1759_, lean_object* v_a_1760_, lean_object* v_prio_1761_, lean_object* v___f_1762_, lean_object* v___f_1763_, lean_object* v_inst_1764_, lean_object* v_xs_1765_, lean_object* v_x_1766_, lean_object* v___y_1767_){
_start:
{
lean_object* v_res_1768_; 
v_res_1768_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__16(v___f_1758_, v___f_1759_, v_a_1760_, v_prio_1761_, v___f_1762_, v___f_1763_, v_inst_1764_, v_xs_1765_, v_x_1766_);
lean_dec_ref(v_a_1760_);
return v_res_1768_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__17(lean_object* v___f_1769_, lean_object* v_x_1770_){
_start:
{
if (lean_ptr_tag(v_x_1770_) == 0)
{
lean_object* v_a_1772_; lean_object* v___x_1774_; uint8_t v_isShared_1775_; uint8_t v_isSharedCheck_1780_; 
lean_dec_ref(v___f_1769_);
v_a_1772_ = lean_ctor_get(v_x_1770_, 0);
v_isSharedCheck_1780_ = !lean_is_exclusive(v_x_1770_);
if (v_isSharedCheck_1780_ == 0)
{
v___x_1774_ = v_x_1770_;
v_isShared_1775_ = v_isSharedCheck_1780_;
goto v_resetjp_1773_;
}
else
{
lean_inc(v_a_1772_);
lean_dec(v_x_1770_);
v___x_1774_ = lean_box(0);
v_isShared_1775_ = v_isSharedCheck_1780_;
goto v_resetjp_1773_;
}
v_resetjp_1773_:
{
lean_object* v___x_1777_; 
if (v_isShared_1775_ == 0)
{
v___x_1777_ = v___x_1774_;
goto v_reusejp_1776_;
}
else
{
lean_object* v_reuseFailAlloc_1779_; 
v_reuseFailAlloc_1779_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1779_, 0, v_a_1772_);
v___x_1777_ = v_reuseFailAlloc_1779_;
goto v_reusejp_1776_;
}
v_reusejp_1776_:
{
lean_object* v___x_1778_; 
v___x_1778_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1778_, 0, v___x_1777_);
return v___x_1778_;
}
}
}
else
{
lean_object* v_a_1781_; lean_object* v___x_1783_; uint8_t v_isShared_1784_; uint8_t v_isSharedCheck_1793_; 
v_a_1781_ = lean_ctor_get(v_x_1770_, 0);
v_isSharedCheck_1793_ = !lean_is_exclusive(v_x_1770_);
if (v_isSharedCheck_1793_ == 0)
{
v___x_1783_ = v_x_1770_;
v_isShared_1784_ = v_isSharedCheck_1793_;
goto v_resetjp_1782_;
}
else
{
lean_inc(v_a_1781_);
lean_dec(v_x_1770_);
v___x_1783_ = lean_box(0);
v_isShared_1784_ = v_isSharedCheck_1793_;
goto v_resetjp_1782_;
}
v_resetjp_1782_:
{
lean_object* v___x_1785_; uint8_t v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1789_; 
v___x_1785_ = lean_unsigned_to_nat(0u);
v___x_1786_ = 0;
v___x_1787_ = l_Std_CancellationContext_fork(v_a_1781_);
if (v_isShared_1784_ == 0)
{
lean_ctor_set(v___x_1783_, 0, v___x_1787_);
v___x_1789_ = v___x_1783_;
goto v_reusejp_1788_;
}
else
{
lean_object* v_reuseFailAlloc_1792_; 
v_reuseFailAlloc_1792_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1792_, 0, v___x_1787_);
v___x_1789_ = v_reuseFailAlloc_1792_;
goto v_reusejp_1788_;
}
v_reusejp_1788_:
{
lean_object* v___x_1790_; lean_object* v___x_1791_; 
v___x_1790_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1790_, 0, v___x_1789_);
v___x_1791_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1785_, v___x_1786_, v___x_1790_, v___f_1769_);
return v___x_1791_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__17___boxed(lean_object* v___f_1794_, lean_object* v_x_1795_, lean_object* v___y_1796_){
_start:
{
lean_object* v_res_1797_; 
v_res_1797_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__17(v___f_1794_, v_x_1795_);
return v_res_1797_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg(lean_object* v_inst_1800_, lean_object* v_xs_1801_, lean_object* v_prio_1802_, lean_object* v_a_1803_){
_start:
{
lean_object* v___f_1805_; lean_object* v___f_1806_; lean_object* v___f_1807_; lean_object* v___f_1808_; lean_object* v___f_1809_; lean_object* v___f_1810_; lean_object* v___x_1811_; uint8_t v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; 
v___f_1805_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_1806_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___f_1807_ = ((lean_object*)(l_Std_Async_ContextAsync_raceAll___redArg___closed__0));
v___f_1808_ = ((lean_object*)(l_Std_Async_ContextAsync_raceAll___redArg___closed__1));
lean_inc_ref_n(v_a_1803_, 2);
v___f_1809_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__16___boxed), 10, 8);
lean_closure_set(v___f_1809_, 0, v___f_1808_);
lean_closure_set(v___f_1809_, 1, v___f_1807_);
lean_closure_set(v___f_1809_, 2, v_a_1803_);
lean_closure_set(v___f_1809_, 3, v_prio_1802_);
lean_closure_set(v___f_1809_, 4, v___f_1805_);
lean_closure_set(v___f_1809_, 5, v___f_1806_);
lean_closure_set(v___f_1809_, 6, v_inst_1800_);
lean_closure_set(v___f_1809_, 7, v_xs_1801_);
v___f_1810_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__17___boxed), 3, 1);
lean_closure_set(v___f_1810_, 0, v___f_1809_);
v___x_1811_ = lean_unsigned_to_nat(0u);
v___x_1812_ = 0;
v___x_1813_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1813_, 0, v_a_1803_);
v___x_1814_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1814_, 0, v___x_1813_);
v___x_1815_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1811_, v___x_1812_, v___x_1814_, v___f_1810_);
return v___x_1815_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___boxed(lean_object* v_inst_1816_, lean_object* v_xs_1817_, lean_object* v_prio_1818_, lean_object* v_a_1819_, lean_object* v_a_1820_){
_start:
{
lean_object* v_res_1821_; 
v_res_1821_ = l_Std_Async_ContextAsync_raceAll___redArg(v_inst_1816_, v_xs_1817_, v_prio_1818_, v_a_1819_);
lean_dec_ref(v_a_1819_);
return v_res_1821_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll(lean_object* v_c_1822_, lean_object* v_00_u03b1_1823_, lean_object* v_inst_1824_, lean_object* v_xs_1825_, lean_object* v_prio_1826_, lean_object* v_a_1827_){
_start:
{
lean_object* v___x_1829_; 
v___x_1829_ = l_Std_Async_ContextAsync_raceAll___redArg(v_inst_1824_, v_xs_1825_, v_prio_1826_, v_a_1827_);
return v___x_1829_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___boxed(lean_object* v_c_1830_, lean_object* v_00_u03b1_1831_, lean_object* v_inst_1832_, lean_object* v_xs_1833_, lean_object* v_prio_1834_, lean_object* v_a_1835_, lean_object* v_a_1836_){
_start:
{
lean_object* v_res_1837_; 
v_res_1837_ = l_Std_Async_ContextAsync_raceAll(v_c_1830_, v_00_u03b1_1831_, v_inst_1832_, v_xs_1833_, v_prio_1834_, v_a_1835_);
lean_dec_ref(v_a_1835_);
return v_res_1837_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg___lam__3(lean_object* v___f_1838_, lean_object* v___x_1839_, lean_object* v___f_1840_){
_start:
{
lean_object* v___x_1842_; lean_object* v___x_1843_; uint8_t v___x_1844_; lean_object* v___x_1845_; lean_object* v___y_1847_; 
v___x_1842_ = lean_alloc_closure((void*)(l_Except_map___boxed), 5, 4);
lean_closure_set(v___x_1842_, 0, lean_box(0));
lean_closure_set(v___x_1842_, 1, lean_box(0));
lean_closure_set(v___x_1842_, 2, lean_box(0));
lean_closure_set(v___x_1842_, 3, v___f_1838_);
v___x_1843_ = lean_unsigned_to_nat(0u);
v___x_1844_ = 0;
v___x_1845_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___x_1839_, v___f_1840_, v___x_1843_, v___x_1844_);
if (lean_ptr_tag(v___x_1845_) == 0)
{
lean_object* v_a_1849_; 
lean_dec_ref(v___x_1842_);
v_a_1849_ = lean_ctor_get(v___x_1845_, 0);
lean_inc(v_a_1849_);
lean_dec_ref_known(v___x_1845_, 1);
if (lean_obj_tag(v_a_1849_) == 0)
{
lean_object* v_a_1850_; lean_object* v___x_1852_; uint8_t v_isShared_1853_; uint8_t v_isSharedCheck_1857_; 
v_a_1850_ = lean_ctor_get(v_a_1849_, 0);
v_isSharedCheck_1857_ = !lean_is_exclusive(v_a_1849_);
if (v_isSharedCheck_1857_ == 0)
{
v___x_1852_ = v_a_1849_;
v_isShared_1853_ = v_isSharedCheck_1857_;
goto v_resetjp_1851_;
}
else
{
lean_inc(v_a_1850_);
lean_dec(v_a_1849_);
v___x_1852_ = lean_box(0);
v_isShared_1853_ = v_isSharedCheck_1857_;
goto v_resetjp_1851_;
}
v_resetjp_1851_:
{
lean_object* v___x_1855_; 
if (v_isShared_1853_ == 0)
{
v___x_1855_ = v___x_1852_;
goto v_reusejp_1854_;
}
else
{
lean_object* v_reuseFailAlloc_1856_; 
v_reuseFailAlloc_1856_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1856_, 0, v_a_1850_);
v___x_1855_ = v_reuseFailAlloc_1856_;
goto v_reusejp_1854_;
}
v_reusejp_1854_:
{
v___y_1847_ = v___x_1855_;
goto v___jp_1846_;
}
}
}
else
{
lean_object* v_a_1858_; lean_object* v___x_1860_; uint8_t v_isShared_1861_; uint8_t v_isSharedCheck_1866_; 
v_a_1858_ = lean_ctor_get(v_a_1849_, 0);
v_isSharedCheck_1866_ = !lean_is_exclusive(v_a_1849_);
if (v_isSharedCheck_1866_ == 0)
{
v___x_1860_ = v_a_1849_;
v_isShared_1861_ = v_isSharedCheck_1866_;
goto v_resetjp_1859_;
}
else
{
lean_inc(v_a_1858_);
lean_dec(v_a_1849_);
v___x_1860_ = lean_box(0);
v_isShared_1861_ = v_isSharedCheck_1866_;
goto v_resetjp_1859_;
}
v_resetjp_1859_:
{
lean_object* v_fst_1862_; lean_object* v___x_1864_; 
v_fst_1862_ = lean_ctor_get(v_a_1858_, 0);
lean_inc(v_fst_1862_);
lean_dec(v_a_1858_);
if (v_isShared_1861_ == 0)
{
lean_ctor_set(v___x_1860_, 0, v_fst_1862_);
v___x_1864_ = v___x_1860_;
goto v_reusejp_1863_;
}
else
{
lean_object* v_reuseFailAlloc_1865_; 
v_reuseFailAlloc_1865_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1865_, 0, v_fst_1862_);
v___x_1864_ = v_reuseFailAlloc_1865_;
goto v_reusejp_1863_;
}
v_reusejp_1863_:
{
v___y_1847_ = v___x_1864_;
goto v___jp_1846_;
}
}
}
}
else
{
lean_object* v_a_1867_; lean_object* v___x_1869_; uint8_t v_isShared_1870_; uint8_t v_isSharedCheck_1875_; 
v_a_1867_ = lean_ctor_get(v___x_1845_, 0);
v_isSharedCheck_1875_ = !lean_is_exclusive(v___x_1845_);
if (v_isSharedCheck_1875_ == 0)
{
v___x_1869_ = v___x_1845_;
v_isShared_1870_ = v_isSharedCheck_1875_;
goto v_resetjp_1868_;
}
else
{
lean_inc(v_a_1867_);
lean_dec(v___x_1845_);
v___x_1869_ = lean_box(0);
v_isShared_1870_ = v_isSharedCheck_1875_;
goto v_resetjp_1868_;
}
v_resetjp_1868_:
{
lean_object* v___x_1871_; lean_object* v___x_1873_; 
v___x_1871_ = lean_task_map(v___x_1842_, v_a_1867_, v___x_1843_, v___x_1844_);
if (v_isShared_1870_ == 0)
{
lean_ctor_set(v___x_1869_, 0, v___x_1871_);
v___x_1873_ = v___x_1869_;
goto v_reusejp_1872_;
}
else
{
lean_object* v_reuseFailAlloc_1874_; 
v_reuseFailAlloc_1874_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1874_, 0, v___x_1871_);
v___x_1873_ = v_reuseFailAlloc_1874_;
goto v_reusejp_1872_;
}
v_reusejp_1872_:
{
return v___x_1873_;
}
}
}
v___jp_1846_:
{
lean_object* v___x_1848_; 
v___x_1848_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1848_, 0, v___y_1847_);
return v___x_1848_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg___lam__3___boxed(lean_object* v___f_1876_, lean_object* v___x_1877_, lean_object* v___f_1878_, lean_object* v___y_1879_){
_start:
{
lean_object* v_res_1880_; 
v_res_1880_ = l_Std_Async_ContextAsync_async___redArg___lam__3(v___f_1876_, v___x_1877_, v___f_1878_);
return v_res_1880_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg___lam__0(lean_object* v_x_1881_, lean_object* v___f_1882_, lean_object* v_prio_1883_, lean_object* v___f_1884_, lean_object* v_x_1885_){
_start:
{
if (lean_ptr_tag(v_x_1885_) == 0)
{
lean_object* v_a_1887_; lean_object* v___x_1889_; uint8_t v_isShared_1890_; uint8_t v_isSharedCheck_1895_; 
lean_dec_ref(v___f_1884_);
lean_dec(v_prio_1883_);
lean_dec(v___f_1882_);
lean_dec_ref(v_x_1881_);
v_a_1887_ = lean_ctor_get(v_x_1885_, 0);
v_isSharedCheck_1895_ = !lean_is_exclusive(v_x_1885_);
if (v_isSharedCheck_1895_ == 0)
{
v___x_1889_ = v_x_1885_;
v_isShared_1890_ = v_isSharedCheck_1895_;
goto v_resetjp_1888_;
}
else
{
lean_inc(v_a_1887_);
lean_dec(v_x_1885_);
v___x_1889_ = lean_box(0);
v_isShared_1890_ = v_isSharedCheck_1895_;
goto v_resetjp_1888_;
}
v_resetjp_1888_:
{
lean_object* v___x_1892_; 
if (v_isShared_1890_ == 0)
{
v___x_1892_ = v___x_1889_;
goto v_reusejp_1891_;
}
else
{
lean_object* v_reuseFailAlloc_1894_; 
v_reuseFailAlloc_1894_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1894_, 0, v_a_1887_);
v___x_1892_ = v_reuseFailAlloc_1894_;
goto v_reusejp_1891_;
}
v_reusejp_1891_:
{
lean_object* v___x_1893_; 
v___x_1893_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1893_, 0, v___x_1892_);
return v___x_1893_;
}
}
}
else
{
lean_object* v_a_1896_; lean_object* v___x_1898_; uint8_t v_isShared_1899_; uint8_t v_isSharedCheck_1913_; 
v_a_1896_ = lean_ctor_get(v_x_1885_, 0);
v_isSharedCheck_1913_ = !lean_is_exclusive(v_x_1885_);
if (v_isSharedCheck_1913_ == 0)
{
v___x_1898_ = v_x_1885_;
v_isShared_1899_ = v_isSharedCheck_1913_;
goto v_resetjp_1897_;
}
else
{
lean_inc(v_a_1896_);
lean_dec(v_x_1885_);
v___x_1898_ = lean_box(0);
v_isShared_1899_ = v_isSharedCheck_1913_;
goto v_resetjp_1897_;
}
v_resetjp_1897_:
{
lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___f_1902_; lean_object* v___f_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; uint8_t v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1910_; 
lean_inc(v_a_1896_);
v___x_1900_ = lean_apply_1(v_x_1881_, v_a_1896_);
v___x_1901_ = lean_box(2);
v___f_1902_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_run___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1902_, 0, v_a_1896_);
lean_closure_set(v___f_1902_, 1, v___x_1901_);
v___f_1903_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_async___redArg___lam__3___boxed), 4, 3);
lean_closure_set(v___f_1903_, 0, v___f_1882_);
lean_closure_set(v___f_1903_, 1, v___x_1900_);
lean_closure_set(v___f_1903_, 2, v___f_1902_);
v___x_1904_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1904_, 0, lean_box(0));
lean_closure_set(v___x_1904_, 1, v___f_1903_);
v___x_1905_ = lean_io_as_task(v___x_1904_, v_prio_1883_);
v___x_1906_ = lean_unsigned_to_nat(0u);
v___x_1907_ = 1;
v___x_1908_ = lean_task_bind(v___x_1905_, v___f_1884_, v___x_1906_, v___x_1907_);
if (v_isShared_1899_ == 0)
{
lean_ctor_set(v___x_1898_, 0, v___x_1908_);
v___x_1910_ = v___x_1898_;
goto v_reusejp_1909_;
}
else
{
lean_object* v_reuseFailAlloc_1912_; 
v_reuseFailAlloc_1912_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1912_, 0, v___x_1908_);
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
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg___lam__0___boxed(lean_object* v_x_1914_, lean_object* v___f_1915_, lean_object* v_prio_1916_, lean_object* v___f_1917_, lean_object* v_x_1918_, lean_object* v___y_1919_){
_start:
{
lean_object* v_res_1920_; 
v_res_1920_ = l_Std_Async_ContextAsync_async___redArg___lam__0(v_x_1914_, v___f_1915_, v_prio_1916_, v___f_1917_, v_x_1918_);
return v_res_1920_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg(lean_object* v_x_1921_, lean_object* v_prio_1922_, lean_object* v_ctx_1923_){
_start:
{
lean_object* v___f_1925_; lean_object* v___f_1926_; lean_object* v___f_1927_; lean_object* v___x_1928_; uint8_t v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; 
v___f_1925_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___f_1926_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_1927_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_async___redArg___lam__0___boxed), 6, 4);
lean_closure_set(v___f_1927_, 0, v_x_1921_);
lean_closure_set(v___f_1927_, 1, v___f_1925_);
lean_closure_set(v___f_1927_, 2, v_prio_1922_);
lean_closure_set(v___f_1927_, 3, v___f_1926_);
v___x_1928_ = lean_unsigned_to_nat(0u);
v___x_1929_ = 0;
lean_inc_ref(v_ctx_1923_);
v___x_1930_ = l_Std_CancellationContext_fork(v_ctx_1923_);
v___x_1931_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1931_, 0, v___x_1930_);
v___x_1932_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1932_, 0, v___x_1931_);
v___x_1933_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1928_, v___x_1929_, v___x_1932_, v___f_1927_);
return v___x_1933_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg___boxed(lean_object* v_x_1934_, lean_object* v_prio_1935_, lean_object* v_ctx_1936_, lean_object* v_a_1937_){
_start:
{
lean_object* v_res_1938_; 
v_res_1938_ = l_Std_Async_ContextAsync_async___redArg(v_x_1934_, v_prio_1935_, v_ctx_1936_);
lean_dec_ref(v_ctx_1936_);
return v_res_1938_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async(lean_object* v_00_u03b1_1939_, lean_object* v_x_1940_, lean_object* v_prio_1941_, lean_object* v_ctx_1942_){
_start:
{
lean_object* v___f_1944_; lean_object* v___f_1945_; lean_object* v___f_1946_; lean_object* v___x_1947_; uint8_t v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; lean_object* v___x_1952_; 
v___f_1944_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___f_1945_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_1946_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_async___redArg___lam__0___boxed), 6, 4);
lean_closure_set(v___f_1946_, 0, v_x_1940_);
lean_closure_set(v___f_1946_, 1, v___f_1944_);
lean_closure_set(v___f_1946_, 2, v_prio_1941_);
lean_closure_set(v___f_1946_, 3, v___f_1945_);
v___x_1947_ = lean_unsigned_to_nat(0u);
v___x_1948_ = 0;
lean_inc_ref(v_ctx_1942_);
v___x_1949_ = l_Std_CancellationContext_fork(v_ctx_1942_);
v___x_1950_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1950_, 0, v___x_1949_);
v___x_1951_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1951_, 0, v___x_1950_);
v___x_1952_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1947_, v___x_1948_, v___x_1951_, v___f_1946_);
return v___x_1952_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___boxed(lean_object* v_00_u03b1_1953_, lean_object* v_x_1954_, lean_object* v_prio_1955_, lean_object* v_ctx_1956_, lean_object* v_a_1957_){
_start:
{
lean_object* v_res_1958_; 
v_res_1958_ = l_Std_Async_ContextAsync_async(v_00_u03b1_1953_, v_x_1954_, v_prio_1955_, v_ctx_1956_);
lean_dec_ref(v_ctx_1956_);
return v_res_1958_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadAsyncAsyncTask___lam__5(lean_object* v___f_1959_, lean_object* v___f_1960_, lean_object* v_00_u03b1_1961_, lean_object* v_x_1962_, lean_object* v_prio_1963_, lean_object* v___y_1964_){
_start:
{
lean_object* v___f_1966_; lean_object* v___x_1967_; uint8_t v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; 
v___f_1966_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_async___redArg___lam__0___boxed), 6, 4);
lean_closure_set(v___f_1966_, 0, v_x_1962_);
lean_closure_set(v___f_1966_, 1, v___f_1959_);
lean_closure_set(v___f_1966_, 2, v_prio_1963_);
lean_closure_set(v___f_1966_, 3, v___f_1960_);
v___x_1967_ = lean_unsigned_to_nat(0u);
v___x_1968_ = 0;
lean_inc_ref(v___y_1964_);
v___x_1969_ = l_Std_CancellationContext_fork(v___y_1964_);
v___x_1970_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1970_, 0, v___x_1969_);
v___x_1971_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1971_, 0, v___x_1970_);
v___x_1972_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1967_, v___x_1968_, v___x_1971_, v___f_1966_);
return v___x_1972_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadAsyncAsyncTask___lam__5___boxed(lean_object* v___f_1973_, lean_object* v___f_1974_, lean_object* v_00_u03b1_1975_, lean_object* v_x_1976_, lean_object* v_prio_1977_, lean_object* v___y_1978_, lean_object* v___y_1979_){
_start:
{
lean_object* v_res_1980_; 
v_res_1980_ = l_Std_Async_ContextAsync_instMonadAsyncAsyncTask___lam__5(v___f_1973_, v___f_1974_, v_00_u03b1_1975_, v_x_1976_, v_prio_1977_, v___y_1978_);
lean_dec_ref(v___y_1978_);
return v_res_1980_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instFunctor___lam__0(lean_object* v_00_u03b1_1985_, lean_object* v_00_u03b2_1986_, lean_object* v_f_1987_, lean_object* v_x_1988_, lean_object* v_ctx_1989_){
_start:
{
lean_object* v___x_1991_; lean_object* v___x_1992_; uint8_t v___x_1993_; lean_object* v___x_1994_; lean_object* v___y_1996_; 
lean_inc(v_f_1987_);
v___x_1991_ = lean_alloc_closure((void*)(l_Except_map___boxed), 5, 4);
lean_closure_set(v___x_1991_, 0, lean_box(0));
lean_closure_set(v___x_1991_, 1, lean_box(0));
lean_closure_set(v___x_1991_, 2, lean_box(0));
lean_closure_set(v___x_1991_, 3, v_f_1987_);
v___x_1992_ = lean_unsigned_to_nat(0u);
v___x_1993_ = 0;
v___x_1994_ = lean_apply_2(v_x_1988_, v_ctx_1989_, lean_box(0));
if (lean_ptr_tag(v___x_1994_) == 0)
{
lean_object* v_a_1998_; 
lean_dec_ref(v___x_1991_);
v_a_1998_ = lean_ctor_get(v___x_1994_, 0);
lean_inc(v_a_1998_);
lean_dec_ref_known(v___x_1994_, 1);
if (lean_obj_tag(v_a_1998_) == 0)
{
lean_object* v_a_1999_; lean_object* v___x_2001_; uint8_t v_isShared_2002_; uint8_t v_isSharedCheck_2006_; 
lean_dec(v_f_1987_);
v_a_1999_ = lean_ctor_get(v_a_1998_, 0);
v_isSharedCheck_2006_ = !lean_is_exclusive(v_a_1998_);
if (v_isSharedCheck_2006_ == 0)
{
v___x_2001_ = v_a_1998_;
v_isShared_2002_ = v_isSharedCheck_2006_;
goto v_resetjp_2000_;
}
else
{
lean_inc(v_a_1999_);
lean_dec(v_a_1998_);
v___x_2001_ = lean_box(0);
v_isShared_2002_ = v_isSharedCheck_2006_;
goto v_resetjp_2000_;
}
v_resetjp_2000_:
{
lean_object* v___x_2004_; 
if (v_isShared_2002_ == 0)
{
v___x_2004_ = v___x_2001_;
goto v_reusejp_2003_;
}
else
{
lean_object* v_reuseFailAlloc_2005_; 
v_reuseFailAlloc_2005_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2005_, 0, v_a_1999_);
v___x_2004_ = v_reuseFailAlloc_2005_;
goto v_reusejp_2003_;
}
v_reusejp_2003_:
{
v___y_1996_ = v___x_2004_;
goto v___jp_1995_;
}
}
}
else
{
lean_object* v_a_2007_; lean_object* v___x_2009_; uint8_t v_isShared_2010_; uint8_t v_isSharedCheck_2015_; 
v_a_2007_ = lean_ctor_get(v_a_1998_, 0);
v_isSharedCheck_2015_ = !lean_is_exclusive(v_a_1998_);
if (v_isSharedCheck_2015_ == 0)
{
v___x_2009_ = v_a_1998_;
v_isShared_2010_ = v_isSharedCheck_2015_;
goto v_resetjp_2008_;
}
else
{
lean_inc(v_a_2007_);
lean_dec(v_a_1998_);
v___x_2009_ = lean_box(0);
v_isShared_2010_ = v_isSharedCheck_2015_;
goto v_resetjp_2008_;
}
v_resetjp_2008_:
{
lean_object* v___x_2011_; lean_object* v___x_2013_; 
v___x_2011_ = lean_apply_1(v_f_1987_, v_a_2007_);
if (v_isShared_2010_ == 0)
{
lean_ctor_set(v___x_2009_, 0, v___x_2011_);
v___x_2013_ = v___x_2009_;
goto v_reusejp_2012_;
}
else
{
lean_object* v_reuseFailAlloc_2014_; 
v_reuseFailAlloc_2014_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2014_, 0, v___x_2011_);
v___x_2013_ = v_reuseFailAlloc_2014_;
goto v_reusejp_2012_;
}
v_reusejp_2012_:
{
v___y_1996_ = v___x_2013_;
goto v___jp_1995_;
}
}
}
}
else
{
lean_object* v_a_2016_; lean_object* v___x_2018_; uint8_t v_isShared_2019_; uint8_t v_isSharedCheck_2024_; 
lean_dec(v_f_1987_);
v_a_2016_ = lean_ctor_get(v___x_1994_, 0);
v_isSharedCheck_2024_ = !lean_is_exclusive(v___x_1994_);
if (v_isSharedCheck_2024_ == 0)
{
v___x_2018_ = v___x_1994_;
v_isShared_2019_ = v_isSharedCheck_2024_;
goto v_resetjp_2017_;
}
else
{
lean_inc(v_a_2016_);
lean_dec(v___x_1994_);
v___x_2018_ = lean_box(0);
v_isShared_2019_ = v_isSharedCheck_2024_;
goto v_resetjp_2017_;
}
v_resetjp_2017_:
{
lean_object* v___x_2020_; lean_object* v___x_2022_; 
v___x_2020_ = lean_task_map(v___x_1991_, v_a_2016_, v___x_1992_, v___x_1993_);
if (v_isShared_2019_ == 0)
{
lean_ctor_set(v___x_2018_, 0, v___x_2020_);
v___x_2022_ = v___x_2018_;
goto v_reusejp_2021_;
}
else
{
lean_object* v_reuseFailAlloc_2023_; 
v_reuseFailAlloc_2023_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2023_, 0, v___x_2020_);
v___x_2022_ = v_reuseFailAlloc_2023_;
goto v_reusejp_2021_;
}
v_reusejp_2021_:
{
return v___x_2022_;
}
}
}
v___jp_1995_:
{
lean_object* v___x_1997_; 
v___x_1997_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1997_, 0, v___y_1996_);
return v___x_1997_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instFunctor___lam__0___boxed(lean_object* v_00_u03b1_2025_, lean_object* v_00_u03b2_2026_, lean_object* v_f_2027_, lean_object* v_x_2028_, lean_object* v_ctx_2029_, lean_object* v___y_2030_){
_start:
{
lean_object* v_res_2031_; 
v_res_2031_ = l_Std_Async_ContextAsync_instFunctor___lam__0(v_00_u03b1_2025_, v_00_u03b2_2026_, v_f_2027_, v_x_2028_, v_ctx_2029_);
return v_res_2031_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instFunctor___lam__1(lean_object* v___f_2032_, lean_object* v_00_u03b1_2033_, lean_object* v_00_u03b2_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_){
_start:
{
lean_object* v___x_2039_; lean_object* v___x_2040_; 
v___x_2039_ = lean_alloc_closure((void*)(l_Function_const___boxed), 4, 3);
lean_closure_set(v___x_2039_, 0, lean_box(0));
lean_closure_set(v___x_2039_, 1, lean_box(0));
lean_closure_set(v___x_2039_, 2, v___y_2035_);
lean_inc_ref(v___y_2037_);
v___x_2040_ = lean_apply_6(v___f_2032_, lean_box(0), lean_box(0), v___x_2039_, v___y_2036_, v___y_2037_, lean_box(0));
return v___x_2040_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instFunctor___lam__1___boxed(lean_object* v___f_2041_, lean_object* v_00_u03b1_2042_, lean_object* v_00_u03b2_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_, lean_object* v___y_2047_){
_start:
{
lean_object* v_res_2048_; 
v_res_2048_ = l_Std_Async_ContextAsync_instFunctor___lam__1(v___f_2041_, v_00_u03b1_2042_, v_00_u03b2_2043_, v___y_2044_, v___y_2045_, v___y_2046_);
lean_dec_ref(v___y_2046_);
return v_res_2048_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__0(lean_object* v_00_u03b1_2056_, lean_object* v_a_2057_, lean_object* v_x_2058_){
_start:
{
lean_object* v___x_2060_; lean_object* v___x_2061_; 
v___x_2060_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2060_, 0, v_a_2057_);
v___x_2061_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2061_, 0, v___x_2060_);
return v___x_2061_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__0___boxed(lean_object* v_00_u03b1_2062_, lean_object* v_a_2063_, lean_object* v_x_2064_, lean_object* v___y_2065_){
_start:
{
lean_object* v_res_2066_; 
v_res_2066_ = l_Std_Async_ContextAsync_instMonad___lam__0(v_00_u03b1_2062_, v_a_2063_, v_x_2064_);
lean_dec_ref(v_x_2064_);
return v_res_2066_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__1(lean_object* v_f_2067_, lean_object* v_ctx_2068_, lean_object* v_x_2069_){
_start:
{
if (lean_ptr_tag(v_x_2069_) == 0)
{
lean_object* v_a_2071_; lean_object* v___x_2073_; uint8_t v_isShared_2074_; uint8_t v_isSharedCheck_2079_; 
lean_dec_ref(v_ctx_2068_);
lean_dec_ref(v_f_2067_);
v_a_2071_ = lean_ctor_get(v_x_2069_, 0);
v_isSharedCheck_2079_ = !lean_is_exclusive(v_x_2069_);
if (v_isSharedCheck_2079_ == 0)
{
v___x_2073_ = v_x_2069_;
v_isShared_2074_ = v_isSharedCheck_2079_;
goto v_resetjp_2072_;
}
else
{
lean_inc(v_a_2071_);
lean_dec(v_x_2069_);
v___x_2073_ = lean_box(0);
v_isShared_2074_ = v_isSharedCheck_2079_;
goto v_resetjp_2072_;
}
v_resetjp_2072_:
{
lean_object* v___x_2076_; 
if (v_isShared_2074_ == 0)
{
v___x_2076_ = v___x_2073_;
goto v_reusejp_2075_;
}
else
{
lean_object* v_reuseFailAlloc_2078_; 
v_reuseFailAlloc_2078_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2078_, 0, v_a_2071_);
v___x_2076_ = v_reuseFailAlloc_2078_;
goto v_reusejp_2075_;
}
v_reusejp_2075_:
{
lean_object* v___x_2077_; 
v___x_2077_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2077_, 0, v___x_2076_);
return v___x_2077_;
}
}
}
else
{
lean_object* v_a_2080_; lean_object* v___x_2081_; 
v_a_2080_ = lean_ctor_get(v_x_2069_, 0);
lean_inc(v_a_2080_);
lean_dec_ref_known(v_x_2069_, 1);
v___x_2081_ = lean_apply_3(v_f_2067_, v_a_2080_, v_ctx_2068_, lean_box(0));
return v___x_2081_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__1___boxed(lean_object* v_f_2082_, lean_object* v_ctx_2083_, lean_object* v_x_2084_, lean_object* v___y_2085_){
_start:
{
lean_object* v_res_2086_; 
v_res_2086_ = l_Std_Async_ContextAsync_instMonad___lam__1(v_f_2082_, v_ctx_2083_, v_x_2084_);
return v_res_2086_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__2(lean_object* v_00_u03b1_2087_, lean_object* v_00_u03b2_2088_, lean_object* v_x_2089_, lean_object* v_f_2090_, lean_object* v_ctx_2091_){
_start:
{
lean_object* v___f_2093_; lean_object* v___x_2094_; uint8_t v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; 
lean_inc_ref(v_ctx_2091_);
v___f_2093_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instMonad___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2093_, 0, v_f_2090_);
lean_closure_set(v___f_2093_, 1, v_ctx_2091_);
v___x_2094_ = lean_unsigned_to_nat(0u);
v___x_2095_ = 0;
v___x_2096_ = lean_apply_2(v_x_2089_, v_ctx_2091_, lean_box(0));
v___x_2097_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2094_, v___x_2095_, v___x_2096_, v___f_2093_);
return v___x_2097_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__2___boxed(lean_object* v_00_u03b1_2098_, lean_object* v_00_u03b2_2099_, lean_object* v_x_2100_, lean_object* v_f_2101_, lean_object* v_ctx_2102_, lean_object* v___y_2103_){
_start:
{
lean_object* v_res_2104_; 
v_res_2104_ = l_Std_Async_ContextAsync_instMonad___lam__2(v_00_u03b1_2098_, v_00_u03b2_2099_, v_x_2100_, v_f_2101_, v_ctx_2102_);
return v_res_2104_;
}
}
static lean_object* _init_l_Std_Async_ContextAsync_instMonad(void){
_start:
{
lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v_toApplicative_2109_; lean_object* v_toSeq_2110_; lean_object* v_toSeqLeft_2111_; lean_object* v_toSeqRight_2112_; lean_object* v___f_2113_; lean_object* v___f_2114_; lean_object* v___f_2115_; lean_object* v___f_2116_; lean_object* v___f_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; 
v___x_2107_ = ((lean_object*)(l_Std_Async_ContextAsync_instFunctor));
v___x_2108_ = lean_obj_once(&l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__2, &l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__2_once, _init_l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__2);
v_toApplicative_2109_ = lean_ctor_get(v___x_2108_, 0);
v_toSeq_2110_ = lean_ctor_get(v_toApplicative_2109_, 2);
v_toSeqLeft_2111_ = lean_ctor_get(v_toApplicative_2109_, 3);
v_toSeqRight_2112_ = lean_ctor_get(v_toApplicative_2109_, 4);
v___f_2113_ = ((lean_object*)(l_Std_Async_ContextAsync_instMonad___closed__0));
v___f_2114_ = ((lean_object*)(l_Std_Async_ContextAsync_instMonad___closed__1));
lean_inc(v_toSeqRight_2112_);
v___f_2115_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2115_, 0, v_toSeqRight_2112_);
lean_inc(v_toSeqLeft_2111_);
v___f_2116_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2116_, 0, v_toSeqLeft_2111_);
lean_inc(v_toSeq_2110_);
v___f_2117_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2117_, 0, v_toSeq_2110_);
v___x_2118_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2118_, 0, v___x_2107_);
lean_ctor_set(v___x_2118_, 1, v___f_2113_);
lean_ctor_set(v___x_2118_, 2, v___f_2117_);
lean_ctor_set(v___x_2118_, 3, v___f_2116_);
lean_ctor_set(v___x_2118_, 4, v___f_2115_);
v___x_2119_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2119_, 0, v___x_2118_);
lean_ctor_set(v___x_2119_, 1, v___f_2114_);
return v___x_2119_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadLiftIO___lam__0(lean_object* v_00_u03b1_2120_, lean_object* v_x_2121_, lean_object* v_x_2122_){
_start:
{
lean_object* v_val_2125_; lean_object* v___x_2127_; 
v___x_2127_ = lean_apply_1(v_x_2121_, lean_box(0));
if (lean_ptr_tag(v___x_2127_) == 0)
{
lean_object* v_a_2128_; lean_object* v___x_2130_; uint8_t v_isShared_2131_; uint8_t v_isSharedCheck_2135_; 
v_a_2128_ = lean_ctor_get(v___x_2127_, 0);
v_isSharedCheck_2135_ = !lean_is_exclusive(v___x_2127_);
if (v_isSharedCheck_2135_ == 0)
{
v___x_2130_ = v___x_2127_;
v_isShared_2131_ = v_isSharedCheck_2135_;
goto v_resetjp_2129_;
}
else
{
lean_inc(v_a_2128_);
lean_dec(v___x_2127_);
v___x_2130_ = lean_box(0);
v_isShared_2131_ = v_isSharedCheck_2135_;
goto v_resetjp_2129_;
}
v_resetjp_2129_:
{
lean_object* v___x_2133_; 
if (v_isShared_2131_ == 0)
{
lean_ctor_set_tag(v___x_2130_, 1);
v___x_2133_ = v___x_2130_;
goto v_reusejp_2132_;
}
else
{
lean_object* v_reuseFailAlloc_2134_; 
v_reuseFailAlloc_2134_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2134_, 0, v_a_2128_);
v___x_2133_ = v_reuseFailAlloc_2134_;
goto v_reusejp_2132_;
}
v_reusejp_2132_:
{
v_val_2125_ = v___x_2133_;
goto v___jp_2124_;
}
}
}
else
{
lean_object* v_a_2136_; lean_object* v___x_2138_; uint8_t v_isShared_2139_; uint8_t v_isSharedCheck_2143_; 
v_a_2136_ = lean_ctor_get(v___x_2127_, 0);
v_isSharedCheck_2143_ = !lean_is_exclusive(v___x_2127_);
if (v_isSharedCheck_2143_ == 0)
{
v___x_2138_ = v___x_2127_;
v_isShared_2139_ = v_isSharedCheck_2143_;
goto v_resetjp_2137_;
}
else
{
lean_inc(v_a_2136_);
lean_dec(v___x_2127_);
v___x_2138_ = lean_box(0);
v_isShared_2139_ = v_isSharedCheck_2143_;
goto v_resetjp_2137_;
}
v_resetjp_2137_:
{
lean_object* v___x_2141_; 
if (v_isShared_2139_ == 0)
{
lean_ctor_set_tag(v___x_2138_, 0);
v___x_2141_ = v___x_2138_;
goto v_reusejp_2140_;
}
else
{
lean_object* v_reuseFailAlloc_2142_; 
v_reuseFailAlloc_2142_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2142_, 0, v_a_2136_);
v___x_2141_ = v_reuseFailAlloc_2142_;
goto v_reusejp_2140_;
}
v_reusejp_2140_:
{
v_val_2125_ = v___x_2141_;
goto v___jp_2124_;
}
}
}
v___jp_2124_:
{
lean_object* v___x_2126_; 
v___x_2126_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2126_, 0, v_val_2125_);
return v___x_2126_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadLiftIO___lam__0___boxed(lean_object* v_00_u03b1_2144_, lean_object* v_x_2145_, lean_object* v_x_2146_, lean_object* v___y_2147_){
_start:
{
lean_object* v_res_2148_; 
v_res_2148_ = l_Std_Async_ContextAsync_instMonadLiftIO___lam__0(v_00_u03b1_2144_, v_x_2145_, v_x_2146_);
lean_dec_ref(v_x_2146_);
return v_res_2148_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadLiftBaseIO___lam__0(lean_object* v_00_u03b1_2151_, lean_object* v_x_2152_, lean_object* v_x_2153_){
_start:
{
lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; 
v___x_2155_ = lean_apply_1(v_x_2152_, lean_box(0));
v___x_2156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2156_, 0, v___x_2155_);
v___x_2157_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2157_, 0, v___x_2156_);
return v___x_2157_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadLiftBaseIO___lam__0___boxed(lean_object* v_00_u03b1_2158_, lean_object* v_x_2159_, lean_object* v_x_2160_, lean_object* v___y_2161_){
_start:
{
lean_object* v_res_2162_; 
v_res_2162_ = l_Std_Async_ContextAsync_instMonadLiftBaseIO___lam__0(v_00_u03b1_2158_, v_x_2159_, v_x_2160_);
lean_dec_ref(v_x_2160_);
return v_res_2162_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__0(lean_object* v_00_u03b1_2165_, lean_object* v_e_2166_, lean_object* v_x_2167_){
_start:
{
lean_object* v___x_2169_; lean_object* v___x_2170_; 
v___x_2169_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2169_, 0, v_e_2166_);
v___x_2170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2170_, 0, v___x_2169_);
return v___x_2170_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__0___boxed(lean_object* v_00_u03b1_2171_, lean_object* v_e_2172_, lean_object* v_x_2173_, lean_object* v___y_2174_){
_start:
{
lean_object* v_res_2175_; 
v_res_2175_ = l_Std_Async_ContextAsync_instMonadExceptError___lam__0(v_00_u03b1_2171_, v_e_2172_, v_x_2173_);
lean_dec_ref(v_x_2173_);
return v_res_2175_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__1(lean_object* v_h_2176_, lean_object* v_ctx_2177_, lean_object* v_x_2178_){
_start:
{
if (lean_ptr_tag(v_x_2178_) == 0)
{
lean_object* v_a_2180_; lean_object* v___x_2181_; 
v_a_2180_ = lean_ctor_get(v_x_2178_, 0);
lean_inc(v_a_2180_);
lean_dec_ref_known(v_x_2178_, 1);
v___x_2181_ = lean_apply_3(v_h_2176_, v_a_2180_, v_ctx_2177_, lean_box(0));
return v___x_2181_;
}
else
{
lean_object* v___x_2182_; 
lean_dec_ref(v_ctx_2177_);
lean_dec_ref(v_h_2176_);
v___x_2182_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2182_, 0, v_x_2178_);
return v___x_2182_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__1___boxed(lean_object* v_h_2183_, lean_object* v_ctx_2184_, lean_object* v_x_2185_, lean_object* v___y_2186_){
_start:
{
lean_object* v_res_2187_; 
v_res_2187_ = l_Std_Async_ContextAsync_instMonadExceptError___lam__1(v_h_2183_, v_ctx_2184_, v_x_2185_);
return v_res_2187_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__2(lean_object* v_00_u03b1_2188_, lean_object* v_x_2189_, lean_object* v_h_2190_, lean_object* v_ctx_2191_){
_start:
{
lean_object* v___f_2193_; lean_object* v___x_2194_; uint8_t v___x_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; 
lean_inc_ref(v_ctx_2191_);
v___f_2193_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instMonadExceptError___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2193_, 0, v_h_2190_);
lean_closure_set(v___f_2193_, 1, v_ctx_2191_);
v___x_2194_ = lean_unsigned_to_nat(0u);
v___x_2195_ = 0;
v___x_2196_ = lean_apply_2(v_x_2189_, v_ctx_2191_, lean_box(0));
v___x_2197_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2194_, v___x_2195_, v___x_2196_, v___f_2193_);
return v___x_2197_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__2___boxed(lean_object* v_00_u03b1_2198_, lean_object* v_x_2199_, lean_object* v_h_2200_, lean_object* v_ctx_2201_, lean_object* v___y_2202_){
_start:
{
lean_object* v_res_2203_; 
v_res_2203_ = l_Std_Async_ContextAsync_instMonadExceptError___lam__2(v_00_u03b1_2198_, v_x_2199_, v_h_2200_, v_ctx_2201_);
return v_res_2203_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadFinally___lam__0(lean_object* v_f_2210_, lean_object* v_ctx_2211_, lean_object* v_opt_2212_){
_start:
{
lean_object* v___x_2214_; 
v___x_2214_ = lean_apply_3(v_f_2210_, v_opt_2212_, v_ctx_2211_, lean_box(0));
return v___x_2214_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadFinally___lam__0___boxed(lean_object* v_f_2215_, lean_object* v_ctx_2216_, lean_object* v_opt_2217_, lean_object* v___y_2218_){
_start:
{
lean_object* v_res_2219_; 
v_res_2219_ = l_Std_Async_ContextAsync_instMonadFinally___lam__0(v_f_2215_, v_ctx_2216_, v_opt_2217_);
return v_res_2219_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadFinally___lam__1(lean_object* v_00_u03b1_2220_, lean_object* v_00_u03b2_2221_, lean_object* v_x_2222_, lean_object* v_f_2223_, lean_object* v_ctx_2224_){
_start:
{
lean_object* v___f_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; uint8_t v___x_2229_; lean_object* v___x_2230_; 
lean_inc_ref(v_ctx_2224_);
v___f_2226_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instMonadFinally___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2226_, 0, v_f_2223_);
lean_closure_set(v___f_2226_, 1, v_ctx_2224_);
v___x_2227_ = lean_apply_1(v_x_2222_, v_ctx_2224_);
v___x_2228_ = lean_unsigned_to_nat(0u);
v___x_2229_ = 0;
v___x_2230_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___x_2227_, v___f_2226_, v___x_2228_, v___x_2229_);
return v___x_2230_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadFinally___lam__1___boxed(lean_object* v_00_u03b1_2231_, lean_object* v_00_u03b2_2232_, lean_object* v_x_2233_, lean_object* v_f_2234_, lean_object* v_ctx_2235_, lean_object* v___y_2236_){
_start:
{
lean_object* v_res_2237_; 
v_res_2237_ = l_Std_Async_ContextAsync_instMonadFinally___lam__1(v_00_u03b1_2231_, v_00_u03b2_2232_, v_x_2233_, v_f_2234_, v_ctx_2235_);
return v_res_2237_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited___redArg___lam__0(lean_object* v_x_2247_){
_start:
{
lean_object* v___x_2249_; 
v___x_2249_ = ((lean_object*)(l_Std_Async_ContextAsync_instInhabited___redArg___lam__0___closed__3));
return v___x_2249_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited___redArg___lam__0___boxed(lean_object* v_x_2250_, lean_object* v___y_2251_){
_start:
{
lean_object* v_res_2252_; 
v_res_2252_ = l_Std_Async_ContextAsync_instInhabited___redArg___lam__0(v_x_2250_);
lean_dec_ref(v_x_2250_);
return v_res_2252_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited___redArg(){
_start:
{
lean_object* v___f_2255_; 
v___f_2255_ = ((lean_object*)(l_Std_Async_ContextAsync_instInhabited___redArg___closed__0));
return v___f_2255_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited___redArg___boxed(lean_object* v___dummy_2256_){
_start:
{
lean_object* v_res_2257_; 
v_res_2257_ = l_Std_Async_ContextAsync_instInhabited___redArg();
return v_res_2257_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited(lean_object* v_00_u03b1_2258_, lean_object* v_inst_2259_){
_start:
{
lean_object* v___f_2260_; 
v___f_2260_ = ((lean_object*)(l_Std_Async_ContextAsync_instInhabited___redArg___closed__0));
return v___f_2260_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited___boxed(lean_object* v_00_u03b1_2261_, lean_object* v_inst_2262_){
_start:
{
lean_object* v_res_2263_; 
v_res_2263_ = l_Std_Async_ContextAsync_instInhabited(v_00_u03b1_2261_, v_inst_2262_);
lean_dec(v_inst_2262_);
return v_res_2263_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadAwaitAsyncTask___lam__0(lean_object* v_00_u03b1_2264_, lean_object* v_t_2265_, lean_object* v_x_2266_){
_start:
{
lean_object* v___x_2268_; 
v___x_2268_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2268_, 0, v_t_2265_);
return v___x_2268_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadAwaitAsyncTask___lam__0___boxed(lean_object* v_00_u03b1_2269_, lean_object* v_t_2270_, lean_object* v_x_2271_, lean_object* v___y_2272_){
_start:
{
lean_object* v_res_2273_; 
v_res_2273_ = l_Std_Async_ContextAsync_instMonadAwaitAsyncTask___lam__0(v_00_u03b1_2269_, v_t_2270_, v_x_2271_);
lean_dec_ref(v_x_2271_);
return v_res_2273_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___redArg___lam__0(lean_object* v_f_2276_, lean_object* v_ctx_2277_, lean_object* v_u_2278_, lean_object* v_b_2279_){
_start:
{
lean_object* v___x_2281_; 
lean_inc_ref(v_ctx_2277_);
v___x_2281_ = lean_apply_4(v_f_2276_, v_u_2278_, v_b_2279_, v_ctx_2277_, lean_box(0));
return v___x_2281_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___redArg___lam__0___boxed(lean_object* v_f_2282_, lean_object* v_ctx_2283_, lean_object* v_u_2284_, lean_object* v_b_2285_, lean_object* v___y_2286_){
_start:
{
lean_object* v_res_2287_; 
v_res_2287_ = l_Std_Async_ContextAsync_forIn___redArg___lam__0(v_f_2282_, v_ctx_2283_, v_u_2284_, v_b_2285_);
lean_dec_ref(v_ctx_2283_);
return v_res_2287_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___redArg___lam__1(lean_object* v___x_2288_, lean_object* v_x_2289_){
_start:
{
lean_object* v___x_2290_; lean_object* v___x_2291_; 
v___x_2290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2290_, 0, v___x_2288_);
lean_ctor_set(v___x_2290_, 1, v___x_2288_);
v___x_2291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2291_, 0, v___x_2290_);
return v___x_2291_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___redArg(lean_object* v_init_2294_, lean_object* v_f_2295_, lean_object* v_prio_2296_, lean_object* v_ctx_2297_){
_start:
{
lean_object* v___f_2299_; lean_object* v___x_2300_; lean_object* v___f_2301_; lean_object* v___x_2302_; 
lean_inc_ref(v_ctx_2297_);
v___f_2299_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_forIn___redArg___lam__0___boxed), 5, 2);
lean_closure_set(v___f_2299_, 0, v_f_2295_);
lean_closure_set(v___f_2299_, 1, v_ctx_2297_);
v___x_2300_ = lean_box(0);
v___f_2301_ = ((lean_object*)(l_Std_Async_ContextAsync_forIn___redArg___closed__0));
v___x_2302_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2301_, v___f_2299_, v_prio_2296_, v___x_2300_, v_init_2294_);
return v___x_2302_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___redArg___boxed(lean_object* v_init_2303_, lean_object* v_f_2304_, lean_object* v_prio_2305_, lean_object* v_ctx_2306_, lean_object* v_a_2307_){
_start:
{
lean_object* v_res_2308_; 
v_res_2308_ = l_Std_Async_ContextAsync_forIn___redArg(v_init_2303_, v_f_2304_, v_prio_2305_, v_ctx_2306_);
lean_dec_ref(v_ctx_2306_);
return v_res_2308_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn(lean_object* v_00_u03b2_2309_, lean_object* v_init_2310_, lean_object* v_f_2311_, lean_object* v_prio_2312_, lean_object* v_ctx_2313_){
_start:
{
lean_object* v___f_2315_; lean_object* v___x_2316_; lean_object* v___f_2317_; lean_object* v___x_2318_; 
lean_inc_ref(v_ctx_2313_);
v___f_2315_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_forIn___redArg___lam__0___boxed), 5, 2);
lean_closure_set(v___f_2315_, 0, v_f_2311_);
lean_closure_set(v___f_2315_, 1, v_ctx_2313_);
v___x_2316_ = lean_box(0);
v___f_2317_ = ((lean_object*)(l_Std_Async_ContextAsync_forIn___redArg___closed__0));
v___x_2318_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2317_, v___f_2315_, v_prio_2312_, v___x_2316_, v_init_2310_);
return v___x_2318_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___boxed(lean_object* v_00_u03b2_2319_, lean_object* v_init_2320_, lean_object* v_f_2321_, lean_object* v_prio_2322_, lean_object* v_ctx_2323_, lean_object* v_a_2324_){
_start:
{
lean_object* v_res_2325_; 
v_res_2325_ = l_Std_Async_ContextAsync_forIn(v_00_u03b2_2319_, v_init_2320_, v_f_2321_, v_prio_2322_, v_ctx_2323_);
lean_dec_ref(v_ctx_2323_);
return v_res_2325_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInLoopUnit___lam__0(lean_object* v_f_2326_, lean_object* v___y_2327_, lean_object* v_u_2328_, lean_object* v_b_2329_){
_start:
{
lean_object* v___x_2331_; 
lean_inc_ref(v___y_2327_);
v___x_2331_ = lean_apply_4(v_f_2326_, v_u_2328_, v_b_2329_, v___y_2327_, lean_box(0));
return v___x_2331_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInLoopUnit___lam__0___boxed(lean_object* v_f_2332_, lean_object* v___y_2333_, lean_object* v_u_2334_, lean_object* v_b_2335_, lean_object* v___y_2336_){
_start:
{
lean_object* v_res_2337_; 
v_res_2337_ = l_Std_Async_ContextAsync_instForInLoopUnit___lam__0(v_f_2332_, v___y_2333_, v_u_2334_, v_b_2335_);
lean_dec_ref(v___y_2333_);
return v_res_2337_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInLoopUnit___lam__2(lean_object* v_00_u03b2_2338_, lean_object* v_x_2339_, lean_object* v_init_2340_, lean_object* v_f_2341_, lean_object* v___y_2342_){
_start:
{
lean_object* v___f_2344_; lean_object* v___x_2345_; lean_object* v___x_2346_; lean_object* v___f_2347_; lean_object* v___x_2348_; 
lean_inc_ref(v___y_2342_);
v___f_2344_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInLoopUnit___lam__0___boxed), 5, 2);
lean_closure_set(v___f_2344_, 0, v_f_2341_);
lean_closure_set(v___f_2344_, 1, v___y_2342_);
v___x_2345_ = lean_unsigned_to_nat(0u);
v___x_2346_ = lean_box(0);
v___f_2347_ = ((lean_object*)(l_Std_Async_ContextAsync_forIn___redArg___closed__0));
v___x_2348_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2347_, v___f_2344_, v___x_2345_, v___x_2346_, v_init_2340_);
return v___x_2348_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInLoopUnit___lam__2___boxed(lean_object* v_00_u03b2_2349_, lean_object* v_x_2350_, lean_object* v_init_2351_, lean_object* v_f_2352_, lean_object* v___y_2353_, lean_object* v___y_2354_){
_start:
{
lean_object* v_res_2355_; 
v_res_2355_ = l_Std_Async_ContextAsync_instForInLoopUnit___lam__2(v_00_u03b2_2349_, v_x_2350_, v_init_2351_, v_f_2352_, v___y_2353_);
lean_dec_ref(v___y_2353_);
return v_res_2355_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___lam__0(lean_object* v_x_2358_){
_start:
{
if (!lean_is_scalar(v_x_2358_))
{
lean_object* v_head_2360_; lean_object* v_tail_2361_; lean_object* v___x_2363_; uint8_t v_isShared_2364_; uint8_t v_isSharedCheck_2369_; 
v_head_2360_ = lean_ctor_get(v_x_2358_, 0);
v_tail_2361_ = lean_ctor_get(v_x_2358_, 1);
v_isSharedCheck_2369_ = !lean_is_exclusive(v_x_2358_);
if (v_isSharedCheck_2369_ == 0)
{
v___x_2363_ = v_x_2358_;
v_isShared_2364_ = v_isSharedCheck_2369_;
goto v_resetjp_2362_;
}
else
{
lean_inc(v_tail_2361_);
lean_inc(v_head_2360_);
lean_dec(v_x_2358_);
v___x_2363_ = lean_box(0);
v_isShared_2364_ = v_isSharedCheck_2369_;
goto v_resetjp_2362_;
}
v_resetjp_2362_:
{
lean_object* v___x_2366_; 
if (v_isShared_2364_ == 0)
{
lean_ctor_set_tag(v___x_2363_, 0);
v___x_2366_ = v___x_2363_;
goto v_reusejp_2365_;
}
else
{
lean_object* v_reuseFailAlloc_2368_; 
v_reuseFailAlloc_2368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2368_, 0, v_head_2360_);
lean_ctor_set(v_reuseFailAlloc_2368_, 1, v_tail_2361_);
v___x_2366_ = v_reuseFailAlloc_2368_;
goto v_reusejp_2365_;
}
v_reusejp_2365_:
{
lean_object* v___x_2367_; 
v___x_2367_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2367_, 0, v___x_2366_);
return v___x_2367_;
}
}
}
else
{
lean_object* v___x_2359_; 
v___x_2359_ = lean_box(0);
return v___x_2359_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___lam__1(lean_object* v_f_2370_, lean_object* v_ctx_2371_, lean_object* v_a_2372_, lean_object* v_b_2373_){
_start:
{
lean_object* v___x_2375_; 
v___x_2375_ = lean_apply_4(v_f_2370_, v_a_2372_, v_b_2373_, v_ctx_2371_, lean_box(0));
return v___x_2375_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___lam__1___boxed(lean_object* v_f_2376_, lean_object* v_ctx_2377_, lean_object* v_a_2378_, lean_object* v_b_2379_, lean_object* v___y_2380_){
_start:
{
lean_object* v_res_2381_; 
v_res_2381_ = l_Std_Async_ContextAsync_instForInList___redArg___lam__1(v_f_2376_, v_ctx_2377_, v_a_2378_, v_b_2379_);
return v_res_2381_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___lam__2(lean_object* v___f_2382_, lean_object* v_00_u03b2_2383_, lean_object* v_xs_2384_, lean_object* v_init_2385_, lean_object* v_f_2386_, lean_object* v_ctx_2387_){
_start:
{
lean_object* v___f_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; 
v___f_2389_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInList___redArg___lam__1___boxed), 5, 2);
lean_closure_set(v___f_2389_, 0, v_f_2386_);
lean_closure_set(v___f_2389_, 1, v_ctx_2387_);
v___x_2390_ = lean_unsigned_to_nat(0u);
v___x_2391_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2382_, v___f_2389_, v___x_2390_, v_xs_2384_, v_init_2385_);
return v___x_2391_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___lam__2___boxed(lean_object* v___f_2392_, lean_object* v_00_u03b2_2393_, lean_object* v_xs_2394_, lean_object* v_init_2395_, lean_object* v_f_2396_, lean_object* v_ctx_2397_, lean_object* v___y_2398_){
_start:
{
lean_object* v_res_2399_; 
v_res_2399_ = l_Std_Async_ContextAsync_instForInList___redArg___lam__2(v___f_2392_, v_00_u03b2_2393_, v_xs_2394_, v_init_2395_, v_f_2396_, v_ctx_2397_);
return v_res_2399_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg(){
_start:
{
lean_object* v___f_2404_; 
v___f_2404_ = ((lean_object*)(l_Std_Async_ContextAsync_instForInList___redArg___closed__1));
return v___f_2404_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___boxed(lean_object* v___dummy_2405_){
_start:
{
lean_object* v_res_2406_; 
v_res_2406_ = l_Std_Async_ContextAsync_instForInList___redArg();
return v_res_2406_;
}
}
static lean_object* _init_l_Std_Async_ContextAsync_instForInList___closed__0(void){
_start:
{
lean_object* v___x_2407_; 
v___x_2407_ = l_Std_Async_ContextAsync_instForInList___redArg();
return v___x_2407_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList(lean_object* v_00_u03b1_2408_){
_start:
{
lean_object* v___x_2409_; 
v___x_2409_ = lean_obj_once(&l_Std_Async_ContextAsync_instForInList___closed__0, &l_Std_Async_ContextAsync_instForInList___closed__0_once, _init_l_Std_Async_ContextAsync_instForInList___closed__0);
return v___x_2409_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg___lam__1(lean_object* v_xs_2410_, lean_object* v_i_2411_){
_start:
{
lean_object* v___x_2412_; uint8_t v___x_2413_; 
v___x_2412_ = lean_array_get_size(v_xs_2410_);
v___x_2413_ = lean_nat_dec_lt(v_i_2411_, v___x_2412_);
if (v___x_2413_ == 0)
{
lean_object* v___x_2414_; 
v___x_2414_ = lean_box(0);
return v___x_2414_;
}
else
{
lean_object* v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; lean_object* v___x_2419_; 
v___x_2415_ = lean_array_fget_borrowed(v_xs_2410_, v_i_2411_);
v___x_2416_ = lean_unsigned_to_nat(1u);
v___x_2417_ = lean_nat_add(v_i_2411_, v___x_2416_);
lean_inc(v___x_2415_);
v___x_2418_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2418_, 0, v___x_2415_);
lean_ctor_set(v___x_2418_, 1, v___x_2417_);
v___x_2419_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2419_, 0, v___x_2418_);
return v___x_2419_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg___lam__1___boxed(lean_object* v_xs_2420_, lean_object* v_i_2421_){
_start:
{
lean_object* v_res_2422_; 
v_res_2422_ = l_Std_Async_ContextAsync_instForInArray___redArg___lam__1(v_xs_2420_, v_i_2421_);
lean_dec(v_i_2421_);
lean_dec_ref(v_xs_2420_);
return v_res_2422_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg___lam__0(lean_object* v_00_u03b2_2423_, lean_object* v_xs_2424_, lean_object* v_init_2425_, lean_object* v_f_2426_, lean_object* v_ctx_2427_){
_start:
{
lean_object* v___f_2429_; lean_object* v___f_2430_; lean_object* v___x_2431_; lean_object* v___x_2432_; 
v___f_2429_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInList___redArg___lam__1___boxed), 5, 2);
lean_closure_set(v___f_2429_, 0, v_f_2426_);
lean_closure_set(v___f_2429_, 1, v_ctx_2427_);
v___f_2430_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInArray___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2430_, 0, v_xs_2424_);
v___x_2431_ = lean_unsigned_to_nat(0u);
v___x_2432_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2430_, v___f_2429_, v___x_2431_, v___x_2431_, v_init_2425_);
return v___x_2432_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg___lam__0___boxed(lean_object* v_00_u03b2_2433_, lean_object* v_xs_2434_, lean_object* v_init_2435_, lean_object* v_f_2436_, lean_object* v_ctx_2437_, lean_object* v___y_2438_){
_start:
{
lean_object* v_res_2439_; 
v_res_2439_ = l_Std_Async_ContextAsync_instForInArray___redArg___lam__0(v_00_u03b2_2433_, v_xs_2434_, v_init_2435_, v_f_2436_, v_ctx_2437_);
return v_res_2439_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg(){
_start:
{
lean_object* v___f_2442_; 
v___f_2442_ = ((lean_object*)(l_Std_Async_ContextAsync_instForInArray___redArg___closed__0));
return v___f_2442_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg___boxed(lean_object* v___dummy_2443_){
_start:
{
lean_object* v_res_2444_; 
v_res_2444_ = l_Std_Async_ContextAsync_instForInArray___redArg();
return v_res_2444_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray(lean_object* v_00_u03b1_2445_){
_start:
{
lean_object* v___f_2446_; 
v___f_2446_ = ((lean_object*)(l_Std_Async_ContextAsync_instForInArray___redArg___closed__0));
return v___f_2446_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__0(lean_object* v_f_2447_, lean_object* v_ctx_2448_, lean_object* v_a_2449_, lean_object* v_b_2450_){
_start:
{
lean_object* v___x_2452_; 
v___x_2452_ = lean_apply_4(v_f_2447_, v_a_2449_, v_b_2450_, v_ctx_2448_, lean_box(0));
return v___x_2452_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__0___boxed(lean_object* v_f_2453_, lean_object* v_ctx_2454_, lean_object* v_a_2455_, lean_object* v_b_2456_, lean_object* v___y_2457_){
_start:
{
lean_object* v_res_2458_; 
v_res_2458_ = l_Std_Async_ContextAsync_instForInRangeNat___lam__0(v_f_2453_, v_ctx_2454_, v_a_2455_, v_b_2456_);
return v_res_2458_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__1(lean_object* v_stop_2459_, lean_object* v_step_2460_, lean_object* v_i_2461_){
_start:
{
uint8_t v___x_2462_; 
v___x_2462_ = lean_nat_dec_lt(v_i_2461_, v_stop_2459_);
if (v___x_2462_ == 0)
{
lean_object* v___x_2463_; 
lean_dec(v_i_2461_);
v___x_2463_ = lean_box(0);
return v___x_2463_;
}
else
{
lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; 
v___x_2464_ = lean_nat_add(v_i_2461_, v_step_2460_);
v___x_2465_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2465_, 0, v_i_2461_);
lean_ctor_set(v___x_2465_, 1, v___x_2464_);
v___x_2466_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2466_, 0, v___x_2465_);
return v___x_2466_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__1___boxed(lean_object* v_stop_2467_, lean_object* v_step_2468_, lean_object* v_i_2469_){
_start:
{
lean_object* v_res_2470_; 
v_res_2470_ = l_Std_Async_ContextAsync_instForInRangeNat___lam__1(v_stop_2467_, v_step_2468_, v_i_2469_);
lean_dec(v_step_2468_);
lean_dec(v_stop_2467_);
return v_res_2470_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__2(lean_object* v_00_u03b2_2471_, lean_object* v_r_2472_, lean_object* v_init_2473_, lean_object* v_f_2474_, lean_object* v_ctx_2475_){
_start:
{
lean_object* v_start_2477_; lean_object* v_stop_2478_; lean_object* v_step_2479_; lean_object* v___f_2480_; lean_object* v___f_2481_; lean_object* v___x_2482_; lean_object* v___x_2483_; 
v_start_2477_ = lean_ctor_get(v_r_2472_, 0);
lean_inc(v_start_2477_);
v_stop_2478_ = lean_ctor_get(v_r_2472_, 1);
lean_inc(v_stop_2478_);
v_step_2479_ = lean_ctor_get(v_r_2472_, 2);
lean_inc(v_step_2479_);
lean_dec_ref(v_r_2472_);
v___f_2480_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInRangeNat___lam__0___boxed), 5, 2);
lean_closure_set(v___f_2480_, 0, v_f_2474_);
lean_closure_set(v___f_2480_, 1, v_ctx_2475_);
v___f_2481_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInRangeNat___lam__1___boxed), 3, 2);
lean_closure_set(v___f_2481_, 0, v_stop_2478_);
lean_closure_set(v___f_2481_, 1, v_step_2479_);
v___x_2482_ = lean_unsigned_to_nat(0u);
v___x_2483_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2481_, v___f_2480_, v___x_2482_, v_start_2477_, v_init_2473_);
return v___x_2483_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__2___boxed(lean_object* v_00_u03b2_2484_, lean_object* v_r_2485_, lean_object* v_init_2486_, lean_object* v_f_2487_, lean_object* v_ctx_2488_, lean_object* v___y_2489_){
_start:
{
lean_object* v_res_2490_; 
v_res_2490_ = l_Std_Async_ContextAsync_instForInRangeNat___lam__2(v_00_u03b2_2484_, v_r_2485_, v_init_2486_, v_f_2487_, v_ctx_2488_);
return v_res_2490_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRcoNat___lam__1(lean_object* v_upper_2493_, lean_object* v_i_2494_){
_start:
{
uint8_t v___x_2495_; 
v___x_2495_ = lean_nat_dec_lt(v_i_2494_, v_upper_2493_);
if (v___x_2495_ == 0)
{
lean_object* v___x_2496_; 
lean_dec(v_i_2494_);
v___x_2496_ = lean_box(0);
return v___x_2496_;
}
else
{
lean_object* v___x_2497_; lean_object* v___x_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; 
v___x_2497_ = lean_unsigned_to_nat(1u);
v___x_2498_ = lean_nat_add(v_i_2494_, v___x_2497_);
v___x_2499_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2499_, 0, v_i_2494_);
lean_ctor_set(v___x_2499_, 1, v___x_2498_);
v___x_2500_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2500_, 0, v___x_2499_);
return v___x_2500_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRcoNat___lam__1___boxed(lean_object* v_upper_2501_, lean_object* v_i_2502_){
_start:
{
lean_object* v_res_2503_; 
v_res_2503_ = l_Std_Async_ContextAsync_instForInRcoNat___lam__1(v_upper_2501_, v_i_2502_);
lean_dec(v_upper_2501_);
return v_res_2503_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRcoNat___lam__0(lean_object* v_00_u03b2_2504_, lean_object* v_r_2505_, lean_object* v_init_2506_, lean_object* v_f_2507_, lean_object* v_ctx_2508_){
_start:
{
lean_object* v_lower_2510_; lean_object* v_upper_2511_; lean_object* v___f_2512_; lean_object* v___f_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; 
v_lower_2510_ = lean_ctor_get(v_r_2505_, 0);
lean_inc(v_lower_2510_);
v_upper_2511_ = lean_ctor_get(v_r_2505_, 1);
lean_inc(v_upper_2511_);
lean_dec_ref(v_r_2505_);
v___f_2512_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInRangeNat___lam__0___boxed), 5, 2);
lean_closure_set(v___f_2512_, 0, v_f_2507_);
lean_closure_set(v___f_2512_, 1, v_ctx_2508_);
v___f_2513_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInRcoNat___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2513_, 0, v_upper_2511_);
v___x_2514_ = lean_unsigned_to_nat(0u);
v___x_2515_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2513_, v___f_2512_, v___x_2514_, v_lower_2510_, v_init_2506_);
return v___x_2515_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRcoNat___lam__0___boxed(lean_object* v_00_u03b2_2516_, lean_object* v_r_2517_, lean_object* v_init_2518_, lean_object* v_f_2519_, lean_object* v_ctx_2520_, lean_object* v___y_2521_){
_start:
{
lean_object* v_res_2522_; 
v_res_2522_ = l_Std_Async_ContextAsync_instForInRcoNat___lam__0(v_00_u03b2_2516_, v_r_2517_, v_init_2518_, v_f_2519_, v_ctx_2520_);
return v_res_2522_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRioNat___lam__1(lean_object* v_r_2525_, lean_object* v_i_2526_){
_start:
{
uint8_t v___x_2527_; 
v___x_2527_ = lean_nat_dec_lt(v_i_2526_, v_r_2525_);
if (v___x_2527_ == 0)
{
lean_object* v___x_2528_; 
lean_dec(v_i_2526_);
v___x_2528_ = lean_box(0);
return v___x_2528_;
}
else
{
lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; 
v___x_2529_ = lean_unsigned_to_nat(1u);
v___x_2530_ = lean_nat_add(v_i_2526_, v___x_2529_);
v___x_2531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2531_, 0, v_i_2526_);
lean_ctor_set(v___x_2531_, 1, v___x_2530_);
v___x_2532_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2532_, 0, v___x_2531_);
return v___x_2532_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRioNat___lam__1___boxed(lean_object* v_r_2533_, lean_object* v_i_2534_){
_start:
{
lean_object* v_res_2535_; 
v_res_2535_ = l_Std_Async_ContextAsync_instForInRioNat___lam__1(v_r_2533_, v_i_2534_);
lean_dec(v_r_2533_);
return v_res_2535_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRioNat___lam__0(lean_object* v_00_u03b2_2536_, lean_object* v_r_2537_, lean_object* v_init_2538_, lean_object* v_f_2539_, lean_object* v_ctx_2540_){
_start:
{
lean_object* v___f_2542_; lean_object* v___f_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; 
v___f_2542_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInRangeNat___lam__0___boxed), 5, 2);
lean_closure_set(v___f_2542_, 0, v_f_2539_);
lean_closure_set(v___f_2542_, 1, v_ctx_2540_);
v___f_2543_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInRioNat___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2543_, 0, v_r_2537_);
v___x_2544_ = lean_unsigned_to_nat(0u);
v___x_2545_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2543_, v___f_2542_, v___x_2544_, v___x_2544_, v_init_2538_);
return v___x_2545_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRioNat___lam__0___boxed(lean_object* v_00_u03b2_2546_, lean_object* v_r_2547_, lean_object* v_init_2548_, lean_object* v_f_2549_, lean_object* v_ctx_2550_, lean_object* v___y_2551_){
_start:
{
lean_object* v_res_2552_; 
v_res_2552_ = l_Std_Async_ContextAsync_instForInRioNat___lam__0(v_00_u03b2_2546_, v_r_2547_, v_init_2548_, v_f_2549_, v_ctx_2550_);
return v_res_2552_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__3(lean_object* v_a_2555_, lean_object* v_x_2556_){
_start:
{
if (lean_ptr_tag(v_x_2556_) == 0)
{
lean_object* v_a_2558_; lean_object* v___x_2560_; uint8_t v_isShared_2561_; uint8_t v_isSharedCheck_2566_; 
lean_dec_ref(v_a_2555_);
v_a_2558_ = lean_ctor_get(v_x_2556_, 0);
v_isSharedCheck_2566_ = !lean_is_exclusive(v_x_2556_);
if (v_isSharedCheck_2566_ == 0)
{
v___x_2560_ = v_x_2556_;
v_isShared_2561_ = v_isSharedCheck_2566_;
goto v_resetjp_2559_;
}
else
{
lean_inc(v_a_2558_);
lean_dec(v_x_2556_);
v___x_2560_ = lean_box(0);
v_isShared_2561_ = v_isSharedCheck_2566_;
goto v_resetjp_2559_;
}
v_resetjp_2559_:
{
lean_object* v___x_2563_; 
if (v_isShared_2561_ == 0)
{
v___x_2563_ = v___x_2560_;
goto v_reusejp_2562_;
}
else
{
lean_object* v_reuseFailAlloc_2565_; 
v_reuseFailAlloc_2565_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2565_, 0, v_a_2558_);
v___x_2563_ = v_reuseFailAlloc_2565_;
goto v_reusejp_2562_;
}
v_reusejp_2562_:
{
lean_object* v___x_2564_; 
v___x_2564_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2564_, 0, v___x_2563_);
return v___x_2564_;
}
}
}
else
{
lean_object* v___x_2567_; 
lean_dec_ref_known(v_x_2556_, 1);
v___x_2567_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2567_, 0, v_a_2555_);
return v___x_2567_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__3___boxed(lean_object* v_a_2568_, lean_object* v_x_2569_, lean_object* v___y_2570_){
_start:
{
lean_object* v_res_2571_; 
v_res_2571_ = l_Std_Async_ContextAsync_race___redArg___lam__3(v_a_2568_, v_x_2569_);
return v_res_2571_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__0(lean_object* v_a_2572_, lean_object* v___x_2573_, lean_object* v___f_2574_, lean_object* v_x_2575_){
_start:
{
if (lean_ptr_tag(v_x_2575_) == 0)
{
lean_object* v_a_2577_; lean_object* v___x_2579_; uint8_t v_isShared_2580_; uint8_t v_isSharedCheck_2585_; 
lean_dec_ref(v___f_2574_);
lean_dec(v___x_2573_);
lean_dec_ref(v_a_2572_);
v_a_2577_ = lean_ctor_get(v_x_2575_, 0);
v_isSharedCheck_2585_ = !lean_is_exclusive(v_x_2575_);
if (v_isSharedCheck_2585_ == 0)
{
v___x_2579_ = v_x_2575_;
v_isShared_2580_ = v_isSharedCheck_2585_;
goto v_resetjp_2578_;
}
else
{
lean_inc(v_a_2577_);
lean_dec(v_x_2575_);
v___x_2579_ = lean_box(0);
v_isShared_2580_ = v_isSharedCheck_2585_;
goto v_resetjp_2578_;
}
v_resetjp_2578_:
{
lean_object* v___x_2582_; 
if (v_isShared_2580_ == 0)
{
v___x_2582_ = v___x_2579_;
goto v_reusejp_2581_;
}
else
{
lean_object* v_reuseFailAlloc_2584_; 
v_reuseFailAlloc_2584_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2584_, 0, v_a_2577_);
v___x_2582_ = v_reuseFailAlloc_2584_;
goto v_reusejp_2581_;
}
v_reusejp_2581_:
{
lean_object* v___x_2583_; 
v___x_2583_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2583_, 0, v___x_2582_);
return v___x_2583_;
}
}
}
else
{
lean_object* v___x_2587_; uint8_t v_isShared_2588_; uint8_t v_isSharedCheck_2597_; 
v_isSharedCheck_2597_ = !lean_is_exclusive(v_x_2575_);
if (v_isSharedCheck_2597_ == 0)
{
lean_object* v_unused_2598_; 
v_unused_2598_ = lean_ctor_get(v_x_2575_, 0);
lean_dec(v_unused_2598_);
v___x_2587_ = v_x_2575_;
v_isShared_2588_ = v_isSharedCheck_2597_;
goto v_resetjp_2586_;
}
else
{
lean_dec(v_x_2575_);
v___x_2587_ = lean_box(0);
v_isShared_2588_ = v_isSharedCheck_2597_;
goto v_resetjp_2586_;
}
v_resetjp_2586_:
{
lean_object* v___x_2589_; uint8_t v___x_2590_; lean_object* v___x_2591_; lean_object* v___x_2593_; 
v___x_2589_ = lean_unsigned_to_nat(0u);
v___x_2590_ = 0;
v___x_2591_ = l_Std_CancellationContext_cancel(v_a_2572_, v___x_2573_);
if (v_isShared_2588_ == 0)
{
lean_ctor_set(v___x_2587_, 0, v___x_2591_);
v___x_2593_ = v___x_2587_;
goto v_reusejp_2592_;
}
else
{
lean_object* v_reuseFailAlloc_2596_; 
v_reuseFailAlloc_2596_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2596_, 0, v___x_2591_);
v___x_2593_ = v_reuseFailAlloc_2596_;
goto v_reusejp_2592_;
}
v_reusejp_2592_:
{
lean_object* v___x_2594_; lean_object* v___x_2595_; 
v___x_2594_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2594_, 0, v___x_2593_);
v___x_2595_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2589_, v___x_2590_, v___x_2594_, v___f_2574_);
return v___x_2595_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__0___boxed(lean_object* v_a_2599_, lean_object* v___x_2600_, lean_object* v___f_2601_, lean_object* v_x_2602_, lean_object* v___y_2603_){
_start:
{
lean_object* v_res_2604_; 
v_res_2604_ = l_Std_Async_ContextAsync_race___redArg___lam__0(v_a_2599_, v___x_2600_, v___f_2601_, v_x_2602_);
return v_res_2604_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__1(lean_object* v_a_2605_, lean_object* v_a_2606_, lean_object* v_x_2607_){
_start:
{
if (lean_ptr_tag(v_x_2607_) == 0)
{
lean_object* v_a_2609_; lean_object* v___x_2611_; uint8_t v_isShared_2612_; uint8_t v_isSharedCheck_2617_; 
lean_dec_ref(v_a_2606_);
lean_dec_ref(v_a_2605_);
v_a_2609_ = lean_ctor_get(v_x_2607_, 0);
v_isSharedCheck_2617_ = !lean_is_exclusive(v_x_2607_);
if (v_isSharedCheck_2617_ == 0)
{
v___x_2611_ = v_x_2607_;
v_isShared_2612_ = v_isSharedCheck_2617_;
goto v_resetjp_2610_;
}
else
{
lean_inc(v_a_2609_);
lean_dec(v_x_2607_);
v___x_2611_ = lean_box(0);
v_isShared_2612_ = v_isSharedCheck_2617_;
goto v_resetjp_2610_;
}
v_resetjp_2610_:
{
lean_object* v___x_2614_; 
if (v_isShared_2612_ == 0)
{
v___x_2614_ = v___x_2611_;
goto v_reusejp_2613_;
}
else
{
lean_object* v_reuseFailAlloc_2616_; 
v_reuseFailAlloc_2616_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2616_, 0, v_a_2609_);
v___x_2614_ = v_reuseFailAlloc_2616_;
goto v_reusejp_2613_;
}
v_reusejp_2613_:
{
lean_object* v___x_2615_; 
v___x_2615_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2615_, 0, v___x_2614_);
return v___x_2615_;
}
}
}
else
{
lean_object* v_a_2618_; lean_object* v___x_2620_; uint8_t v_isShared_2621_; uint8_t v_isSharedCheck_2633_; 
v_a_2618_ = lean_ctor_get(v_x_2607_, 0);
v_isSharedCheck_2633_ = !lean_is_exclusive(v_x_2607_);
if (v_isSharedCheck_2633_ == 0)
{
v___x_2620_ = v_x_2607_;
v_isShared_2621_ = v_isSharedCheck_2633_;
goto v_resetjp_2619_;
}
else
{
lean_inc(v_a_2618_);
lean_dec(v_x_2607_);
v___x_2620_ = lean_box(0);
v_isShared_2621_ = v_isSharedCheck_2633_;
goto v_resetjp_2619_;
}
v_resetjp_2619_:
{
lean_object* v___f_2622_; lean_object* v___x_2623_; lean_object* v___f_2624_; lean_object* v___x_2625_; uint8_t v___x_2626_; lean_object* v___x_2627_; lean_object* v___x_2629_; 
v___f_2622_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_2622_, 0, v_a_2618_);
v___x_2623_ = lean_box(2);
v___f_2624_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_2624_, 0, v_a_2605_);
lean_closure_set(v___f_2624_, 1, v___x_2623_);
lean_closure_set(v___f_2624_, 2, v___f_2622_);
v___x_2625_ = lean_unsigned_to_nat(0u);
v___x_2626_ = 0;
v___x_2627_ = l_Std_CancellationContext_cancel(v_a_2606_, v___x_2623_);
if (v_isShared_2621_ == 0)
{
lean_ctor_set(v___x_2620_, 0, v___x_2627_);
v___x_2629_ = v___x_2620_;
goto v_reusejp_2628_;
}
else
{
lean_object* v_reuseFailAlloc_2632_; 
v_reuseFailAlloc_2632_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2632_, 0, v___x_2627_);
v___x_2629_ = v_reuseFailAlloc_2632_;
goto v_reusejp_2628_;
}
v_reusejp_2628_:
{
lean_object* v___x_2630_; lean_object* v___x_2631_; 
v___x_2630_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2630_, 0, v___x_2629_);
v___x_2631_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2625_, v___x_2626_, v___x_2630_, v___f_2624_);
return v___x_2631_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__1___boxed(lean_object* v_a_2634_, lean_object* v_a_2635_, lean_object* v_x_2636_, lean_object* v___y_2637_){
_start:
{
lean_object* v_res_2638_; 
v_res_2638_ = l_Std_Async_ContextAsync_race___redArg___lam__1(v_a_2634_, v_a_2635_, v_x_2636_);
return v_res_2638_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__2(lean_object* v_a_2639_, lean_object* v_a_2640_, lean_object* v_result_2641_){
_start:
{
lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; 
v___x_2643_ = lean_io_promise_resolve(v_result_2641_, v_a_2639_);
v___x_2644_ = lean_box(2);
v___x_2645_ = l_Std_CancellationContext_cancel(v_a_2640_, v___x_2644_);
return v___x_2645_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__2___boxed(lean_object* v_a_2646_, lean_object* v_a_2647_, lean_object* v_result_2648_, lean_object* v___y_2649_){
_start:
{
lean_object* v_res_2650_; 
v_res_2650_ = l_Std_Async_ContextAsync_race___redArg___lam__2(v_a_2646_, v_a_2647_, v_result_2648_);
lean_dec(v_a_2646_);
return v_res_2650_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__5(lean_object* v_a_2651_, lean_object* v___f_2652_, lean_object* v___f_2653_, lean_object* v_x_2654_){
_start:
{
if (lean_ptr_tag(v_x_2654_) == 0)
{
lean_object* v_a_2656_; lean_object* v___x_2658_; uint8_t v_isShared_2659_; uint8_t v_isSharedCheck_2664_; 
lean_dec_ref(v___f_2653_);
lean_dec_ref(v___f_2652_);
v_a_2656_ = lean_ctor_get(v_x_2654_, 0);
v_isSharedCheck_2664_ = !lean_is_exclusive(v_x_2654_);
if (v_isSharedCheck_2664_ == 0)
{
v___x_2658_ = v_x_2654_;
v_isShared_2659_ = v_isSharedCheck_2664_;
goto v_resetjp_2657_;
}
else
{
lean_inc(v_a_2656_);
lean_dec(v_x_2654_);
v___x_2658_ = lean_box(0);
v_isShared_2659_ = v_isSharedCheck_2664_;
goto v_resetjp_2657_;
}
v_resetjp_2657_:
{
lean_object* v___x_2661_; 
if (v_isShared_2659_ == 0)
{
v___x_2661_ = v___x_2658_;
goto v_reusejp_2660_;
}
else
{
lean_object* v_reuseFailAlloc_2663_; 
v_reuseFailAlloc_2663_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2663_, 0, v_a_2656_);
v___x_2661_ = v_reuseFailAlloc_2663_;
goto v_reusejp_2660_;
}
v_reusejp_2660_:
{
lean_object* v___x_2662_; 
v___x_2662_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2662_, 0, v___x_2661_);
return v___x_2662_;
}
}
}
else
{
lean_object* v___x_2665_; uint8_t v___x_2666_; lean_object* v___x_2667_; uint8_t v___x_2668_; lean_object* v___x_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; 
lean_dec_ref_known(v_x_2654_, 1);
v___x_2665_ = lean_unsigned_to_nat(0u);
v___x_2666_ = 0;
v___x_2667_ = l_IO_Promise_result_x21___redArg(v_a_2651_);
v___x_2668_ = 1;
v___x_2669_ = lean_task_map(v___f_2652_, v___x_2667_, v___x_2665_, v___x_2668_);
v___x_2670_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2670_, 0, v___x_2669_);
v___x_2671_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2665_, v___x_2666_, v___x_2670_, v___f_2653_);
return v___x_2671_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__5___boxed(lean_object* v_a_2672_, lean_object* v___f_2673_, lean_object* v___f_2674_, lean_object* v_x_2675_, lean_object* v___y_2676_){
_start:
{
lean_object* v_res_2677_; 
v_res_2677_ = l_Std_Async_ContextAsync_race___redArg___lam__5(v_a_2672_, v___f_2673_, v___f_2674_, v_x_2675_);
lean_dec(v_a_2672_);
return v_res_2677_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__4(lean_object* v_a_2678_, lean_object* v___f_2679_, lean_object* v___x_2680_, uint8_t v___x_2681_, lean_object* v___f_2682_, lean_object* v_x_2683_){
_start:
{
if (lean_ptr_tag(v_x_2683_) == 0)
{
lean_object* v_a_2685_; lean_object* v___x_2687_; uint8_t v_isShared_2688_; uint8_t v_isSharedCheck_2693_; 
lean_dec_ref(v___f_2682_);
lean_dec(v___x_2680_);
lean_dec_ref(v___f_2679_);
lean_dec_ref(v_a_2678_);
v_a_2685_ = lean_ctor_get(v_x_2683_, 0);
v_isSharedCheck_2693_ = !lean_is_exclusive(v_x_2683_);
if (v_isSharedCheck_2693_ == 0)
{
v___x_2687_ = v_x_2683_;
v_isShared_2688_ = v_isSharedCheck_2693_;
goto v_resetjp_2686_;
}
else
{
lean_inc(v_a_2685_);
lean_dec(v_x_2683_);
v___x_2687_ = lean_box(0);
v_isShared_2688_ = v_isSharedCheck_2693_;
goto v_resetjp_2686_;
}
v_resetjp_2686_:
{
lean_object* v___x_2690_; 
if (v_isShared_2688_ == 0)
{
v___x_2690_ = v___x_2687_;
goto v_reusejp_2689_;
}
else
{
lean_object* v_reuseFailAlloc_2692_; 
v_reuseFailAlloc_2692_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2692_, 0, v_a_2685_);
v___x_2690_ = v_reuseFailAlloc_2692_;
goto v_reusejp_2689_;
}
v_reusejp_2689_:
{
lean_object* v___x_2691_; 
v___x_2691_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2691_, 0, v___x_2690_);
return v___x_2691_;
}
}
}
else
{
lean_object* v___x_2695_; uint8_t v_isShared_2696_; uint8_t v_isSharedCheck_2703_; 
v_isSharedCheck_2703_ = !lean_is_exclusive(v_x_2683_);
if (v_isSharedCheck_2703_ == 0)
{
lean_object* v_unused_2704_; 
v_unused_2704_ = lean_ctor_get(v_x_2683_, 0);
lean_dec(v_unused_2704_);
v___x_2695_ = v_x_2683_;
v_isShared_2696_ = v_isSharedCheck_2703_;
goto v_resetjp_2694_;
}
else
{
lean_dec(v_x_2683_);
v___x_2695_ = lean_box(0);
v_isShared_2696_ = v_isSharedCheck_2703_;
goto v_resetjp_2694_;
}
v_resetjp_2694_:
{
lean_object* v___x_2697_; lean_object* v___x_2699_; 
lean_inc(v___x_2680_);
v___x_2697_ = l_BaseIO_chainTask___redArg(v_a_2678_, v___f_2679_, v___x_2680_, v___x_2681_);
if (v_isShared_2696_ == 0)
{
lean_ctor_set(v___x_2695_, 0, v___x_2697_);
v___x_2699_ = v___x_2695_;
goto v_reusejp_2698_;
}
else
{
lean_object* v_reuseFailAlloc_2702_; 
v_reuseFailAlloc_2702_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2702_, 0, v___x_2697_);
v___x_2699_ = v_reuseFailAlloc_2702_;
goto v_reusejp_2698_;
}
v_reusejp_2698_:
{
lean_object* v___x_2700_; lean_object* v___x_2701_; 
v___x_2700_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2700_, 0, v___x_2699_);
v___x_2701_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2680_, v___x_2681_, v___x_2700_, v___f_2682_);
return v___x_2701_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__4___boxed(lean_object* v_a_2705_, lean_object* v___f_2706_, lean_object* v___x_2707_, lean_object* v___x_2708_, lean_object* v___f_2709_, lean_object* v_x_2710_, lean_object* v___y_2711_){
_start:
{
uint8_t v___x_4086__boxed_2712_; lean_object* v_res_2713_; 
v___x_4086__boxed_2712_ = lean_unbox(v___x_2708_);
v_res_2713_ = l_Std_Async_ContextAsync_race___redArg___lam__4(v_a_2705_, v___f_2706_, v___x_2707_, v___x_4086__boxed_2712_, v___f_2709_, v_x_2710_);
return v_res_2713_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__6(lean_object* v_a_2714_, lean_object* v_a_2715_, lean_object* v___f_2716_, lean_object* v___f_2717_, lean_object* v_a_2718_, lean_object* v_a_2719_, lean_object* v_x_2720_){
_start:
{
if (lean_ptr_tag(v_x_2720_) == 0)
{
lean_object* v_a_2722_; lean_object* v___x_2724_; uint8_t v_isShared_2725_; uint8_t v_isSharedCheck_2730_; 
lean_dec_ref(v_a_2719_);
lean_dec_ref(v_a_2718_);
lean_dec_ref(v___f_2717_);
lean_dec_ref(v___f_2716_);
lean_dec_ref(v_a_2715_);
lean_dec_ref(v_a_2714_);
v_a_2722_ = lean_ctor_get(v_x_2720_, 0);
v_isSharedCheck_2730_ = !lean_is_exclusive(v_x_2720_);
if (v_isSharedCheck_2730_ == 0)
{
v___x_2724_ = v_x_2720_;
v_isShared_2725_ = v_isSharedCheck_2730_;
goto v_resetjp_2723_;
}
else
{
lean_inc(v_a_2722_);
lean_dec(v_x_2720_);
v___x_2724_ = lean_box(0);
v_isShared_2725_ = v_isSharedCheck_2730_;
goto v_resetjp_2723_;
}
v_resetjp_2723_:
{
lean_object* v___x_2727_; 
if (v_isShared_2725_ == 0)
{
v___x_2727_ = v___x_2724_;
goto v_reusejp_2726_;
}
else
{
lean_object* v_reuseFailAlloc_2729_; 
v_reuseFailAlloc_2729_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2729_, 0, v_a_2722_);
v___x_2727_ = v_reuseFailAlloc_2729_;
goto v_reusejp_2726_;
}
v_reusejp_2726_:
{
lean_object* v___x_2728_; 
v___x_2728_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2728_, 0, v___x_2727_);
return v___x_2728_;
}
}
}
else
{
lean_object* v_a_2731_; lean_object* v___x_2733_; uint8_t v_isShared_2734_; uint8_t v_isSharedCheck_2748_; 
v_a_2731_ = lean_ctor_get(v_x_2720_, 0);
v_isSharedCheck_2748_ = !lean_is_exclusive(v_x_2720_);
if (v_isSharedCheck_2748_ == 0)
{
v___x_2733_ = v_x_2720_;
v_isShared_2734_ = v_isSharedCheck_2748_;
goto v_resetjp_2732_;
}
else
{
lean_inc(v_a_2731_);
lean_dec(v_x_2720_);
v___x_2733_ = lean_box(0);
v_isShared_2734_ = v_isSharedCheck_2748_;
goto v_resetjp_2732_;
}
v_resetjp_2732_:
{
lean_object* v___f_2735_; lean_object* v___f_2736_; lean_object* v___f_2737_; lean_object* v___x_2738_; uint8_t v___x_2739_; lean_object* v___x_2740_; lean_object* v___f_2741_; lean_object* v___x_2742_; lean_object* v___x_2744_; 
lean_inc_n(v_a_2731_, 2);
v___f_2735_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_2735_, 0, v_a_2731_);
lean_closure_set(v___f_2735_, 1, v_a_2714_);
v___f_2736_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_2736_, 0, v_a_2731_);
lean_closure_set(v___f_2736_, 1, v_a_2715_);
v___f_2737_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__5___boxed), 5, 3);
lean_closure_set(v___f_2737_, 0, v_a_2731_);
lean_closure_set(v___f_2737_, 1, v___f_2716_);
lean_closure_set(v___f_2737_, 2, v___f_2717_);
v___x_2738_ = lean_unsigned_to_nat(0u);
v___x_2739_ = 0;
v___x_2740_ = lean_box(v___x_2739_);
v___f_2741_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__4___boxed), 7, 5);
lean_closure_set(v___f_2741_, 0, v_a_2718_);
lean_closure_set(v___f_2741_, 1, v___f_2736_);
lean_closure_set(v___f_2741_, 2, v___x_2738_);
lean_closure_set(v___f_2741_, 3, v___x_2740_);
lean_closure_set(v___f_2741_, 4, v___f_2737_);
v___x_2742_ = l_BaseIO_chainTask___redArg(v_a_2719_, v___f_2735_, v___x_2738_, v___x_2739_);
if (v_isShared_2734_ == 0)
{
lean_ctor_set(v___x_2733_, 0, v___x_2742_);
v___x_2744_ = v___x_2733_;
goto v_reusejp_2743_;
}
else
{
lean_object* v_reuseFailAlloc_2747_; 
v_reuseFailAlloc_2747_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2747_, 0, v___x_2742_);
v___x_2744_ = v_reuseFailAlloc_2747_;
goto v_reusejp_2743_;
}
v_reusejp_2743_:
{
lean_object* v___x_2745_; lean_object* v___x_2746_; 
v___x_2745_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2745_, 0, v___x_2744_);
v___x_2746_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2738_, v___x_2739_, v___x_2745_, v___f_2741_);
return v___x_2746_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__6___boxed(lean_object* v_a_2749_, lean_object* v_a_2750_, lean_object* v___f_2751_, lean_object* v___f_2752_, lean_object* v_a_2753_, lean_object* v_a_2754_, lean_object* v_x_2755_, lean_object* v___y_2756_){
_start:
{
lean_object* v_res_2757_; 
v_res_2757_ = l_Std_Async_ContextAsync_race___redArg___lam__6(v_a_2749_, v_a_2750_, v___f_2751_, v___f_2752_, v_a_2753_, v_a_2754_, v_x_2755_);
return v_res_2757_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__7(lean_object* v_a_2758_, lean_object* v_a_2759_, lean_object* v___f_2760_, lean_object* v___f_2761_, lean_object* v_a_2762_, lean_object* v_x_2763_){
_start:
{
if (lean_ptr_tag(v_x_2763_) == 0)
{
lean_object* v_a_2765_; lean_object* v___x_2767_; uint8_t v_isShared_2768_; uint8_t v_isSharedCheck_2773_; 
lean_dec_ref(v_a_2762_);
lean_dec_ref(v___f_2761_);
lean_dec_ref(v___f_2760_);
lean_dec_ref(v_a_2759_);
lean_dec_ref(v_a_2758_);
v_a_2765_ = lean_ctor_get(v_x_2763_, 0);
v_isSharedCheck_2773_ = !lean_is_exclusive(v_x_2763_);
if (v_isSharedCheck_2773_ == 0)
{
v___x_2767_ = v_x_2763_;
v_isShared_2768_ = v_isSharedCheck_2773_;
goto v_resetjp_2766_;
}
else
{
lean_inc(v_a_2765_);
lean_dec(v_x_2763_);
v___x_2767_ = lean_box(0);
v_isShared_2768_ = v_isSharedCheck_2773_;
goto v_resetjp_2766_;
}
v_resetjp_2766_:
{
lean_object* v___x_2770_; 
if (v_isShared_2768_ == 0)
{
v___x_2770_ = v___x_2767_;
goto v_reusejp_2769_;
}
else
{
lean_object* v_reuseFailAlloc_2772_; 
v_reuseFailAlloc_2772_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2772_, 0, v_a_2765_);
v___x_2770_ = v_reuseFailAlloc_2772_;
goto v_reusejp_2769_;
}
v_reusejp_2769_:
{
lean_object* v___x_2771_; 
v___x_2771_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2771_, 0, v___x_2770_);
return v___x_2771_;
}
}
}
else
{
lean_object* v_a_2774_; lean_object* v___x_2776_; uint8_t v_isShared_2777_; uint8_t v_isSharedCheck_2787_; 
v_a_2774_ = lean_ctor_get(v_x_2763_, 0);
v_isSharedCheck_2787_ = !lean_is_exclusive(v_x_2763_);
if (v_isSharedCheck_2787_ == 0)
{
v___x_2776_ = v_x_2763_;
v_isShared_2777_ = v_isSharedCheck_2787_;
goto v_resetjp_2775_;
}
else
{
lean_inc(v_a_2774_);
lean_dec(v_x_2763_);
v___x_2776_ = lean_box(0);
v_isShared_2777_ = v_isSharedCheck_2787_;
goto v_resetjp_2775_;
}
v_resetjp_2775_:
{
lean_object* v___f_2778_; lean_object* v___x_2779_; uint8_t v___x_2780_; lean_object* v___x_2781_; lean_object* v___x_2783_; 
v___f_2778_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__6___boxed), 8, 6);
lean_closure_set(v___f_2778_, 0, v_a_2758_);
lean_closure_set(v___f_2778_, 1, v_a_2759_);
lean_closure_set(v___f_2778_, 2, v___f_2760_);
lean_closure_set(v___f_2778_, 3, v___f_2761_);
lean_closure_set(v___f_2778_, 4, v_a_2774_);
lean_closure_set(v___f_2778_, 5, v_a_2762_);
v___x_2779_ = lean_unsigned_to_nat(0u);
v___x_2780_ = 0;
v___x_2781_ = lean_io_promise_new();
if (v_isShared_2777_ == 0)
{
lean_ctor_set(v___x_2776_, 0, v___x_2781_);
v___x_2783_ = v___x_2776_;
goto v_reusejp_2782_;
}
else
{
lean_object* v_reuseFailAlloc_2786_; 
v_reuseFailAlloc_2786_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2786_, 0, v___x_2781_);
v___x_2783_ = v_reuseFailAlloc_2786_;
goto v_reusejp_2782_;
}
v_reusejp_2782_:
{
lean_object* v___x_2784_; lean_object* v___x_2785_; 
v___x_2784_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2784_, 0, v___x_2783_);
v___x_2785_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2779_, v___x_2780_, v___x_2784_, v___f_2778_);
return v___x_2785_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__7___boxed(lean_object* v_a_2788_, lean_object* v_a_2789_, lean_object* v___f_2790_, lean_object* v___f_2791_, lean_object* v_a_2792_, lean_object* v_x_2793_, lean_object* v___y_2794_){
_start:
{
lean_object* v_res_2795_; 
v_res_2795_ = l_Std_Async_ContextAsync_race___redArg___lam__7(v_a_2788_, v_a_2789_, v___f_2790_, v___f_2791_, v_a_2792_, v_x_2793_);
return v_res_2795_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__8(lean_object* v_a_2796_, lean_object* v_a_2797_, lean_object* v___f_2798_, lean_object* v___f_2799_, lean_object* v_y_2800_, lean_object* v_prio_2801_, lean_object* v___f_2802_, lean_object* v_x_2803_){
_start:
{
if (lean_ptr_tag(v_x_2803_) == 0)
{
lean_object* v_a_2805_; lean_object* v___x_2807_; uint8_t v_isShared_2808_; uint8_t v_isSharedCheck_2813_; 
lean_dec_ref(v___f_2802_);
lean_dec(v_prio_2801_);
lean_dec_ref(v_y_2800_);
lean_dec_ref(v___f_2799_);
lean_dec_ref(v___f_2798_);
lean_dec_ref(v_a_2797_);
lean_dec_ref(v_a_2796_);
v_a_2805_ = lean_ctor_get(v_x_2803_, 0);
v_isSharedCheck_2813_ = !lean_is_exclusive(v_x_2803_);
if (v_isSharedCheck_2813_ == 0)
{
v___x_2807_ = v_x_2803_;
v_isShared_2808_ = v_isSharedCheck_2813_;
goto v_resetjp_2806_;
}
else
{
lean_inc(v_a_2805_);
lean_dec(v_x_2803_);
v___x_2807_ = lean_box(0);
v_isShared_2808_ = v_isSharedCheck_2813_;
goto v_resetjp_2806_;
}
v_resetjp_2806_:
{
lean_object* v___x_2810_; 
if (v_isShared_2808_ == 0)
{
v___x_2810_ = v___x_2807_;
goto v_reusejp_2809_;
}
else
{
lean_object* v_reuseFailAlloc_2812_; 
v_reuseFailAlloc_2812_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2812_, 0, v_a_2805_);
v___x_2810_ = v_reuseFailAlloc_2812_;
goto v_reusejp_2809_;
}
v_reusejp_2809_:
{
lean_object* v___x_2811_; 
v___x_2811_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2811_, 0, v___x_2810_);
return v___x_2811_;
}
}
}
else
{
lean_object* v_a_2814_; lean_object* v___x_2816_; uint8_t v_isShared_2817_; uint8_t v_isSharedCheck_2831_; 
v_a_2814_ = lean_ctor_get(v_x_2803_, 0);
v_isSharedCheck_2831_ = !lean_is_exclusive(v_x_2803_);
if (v_isSharedCheck_2831_ == 0)
{
v___x_2816_ = v_x_2803_;
v_isShared_2817_ = v_isSharedCheck_2831_;
goto v_resetjp_2815_;
}
else
{
lean_inc(v_a_2814_);
lean_dec(v_x_2803_);
v___x_2816_ = lean_box(0);
v_isShared_2817_ = v_isSharedCheck_2831_;
goto v_resetjp_2815_;
}
v_resetjp_2815_:
{
lean_object* v___f_2818_; lean_object* v___x_2819_; lean_object* v___x_2820_; uint8_t v___x_2821_; lean_object* v___x_2822_; lean_object* v___x_2823_; uint8_t v___x_2824_; lean_object* v___x_2825_; lean_object* v___x_2827_; 
lean_inc_ref(v_a_2796_);
v___f_2818_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__7___boxed), 7, 5);
lean_closure_set(v___f_2818_, 0, v_a_2796_);
lean_closure_set(v___f_2818_, 1, v_a_2797_);
lean_closure_set(v___f_2818_, 2, v___f_2798_);
lean_closure_set(v___f_2818_, 3, v___f_2799_);
lean_closure_set(v___f_2818_, 4, v_a_2814_);
v___x_2819_ = lean_apply_1(v_y_2800_, v_a_2796_);
v___x_2820_ = lean_unsigned_to_nat(0u);
v___x_2821_ = 0;
v___x_2822_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_2822_, 0, lean_box(0));
lean_closure_set(v___x_2822_, 1, v___x_2819_);
v___x_2823_ = lean_io_as_task(v___x_2822_, v_prio_2801_);
v___x_2824_ = 1;
v___x_2825_ = lean_task_bind(v___x_2823_, v___f_2802_, v___x_2820_, v___x_2824_);
if (v_isShared_2817_ == 0)
{
lean_ctor_set(v___x_2816_, 0, v___x_2825_);
v___x_2827_ = v___x_2816_;
goto v_reusejp_2826_;
}
else
{
lean_object* v_reuseFailAlloc_2830_; 
v_reuseFailAlloc_2830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2830_, 0, v___x_2825_);
v___x_2827_ = v_reuseFailAlloc_2830_;
goto v_reusejp_2826_;
}
v_reusejp_2826_:
{
lean_object* v___x_2828_; lean_object* v___x_2829_; 
v___x_2828_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2828_, 0, v___x_2827_);
v___x_2829_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2820_, v___x_2821_, v___x_2828_, v___f_2818_);
return v___x_2829_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__8___boxed(lean_object* v_a_2832_, lean_object* v_a_2833_, lean_object* v___f_2834_, lean_object* v___f_2835_, lean_object* v_y_2836_, lean_object* v_prio_2837_, lean_object* v___f_2838_, lean_object* v_x_2839_, lean_object* v___y_2840_){
_start:
{
lean_object* v_res_2841_; 
v_res_2841_ = l_Std_Async_ContextAsync_race___redArg___lam__8(v_a_2832_, v_a_2833_, v___f_2834_, v___f_2835_, v_y_2836_, v_prio_2837_, v___f_2838_, v_x_2839_);
return v_res_2841_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__9(lean_object* v_a_2842_, lean_object* v___f_2843_, lean_object* v_y_2844_, lean_object* v_prio_2845_, lean_object* v___f_2846_, lean_object* v_x_2847_, lean_object* v___f_2848_, lean_object* v_x_2849_){
_start:
{
if (lean_ptr_tag(v_x_2849_) == 0)
{
lean_object* v_a_2851_; lean_object* v___x_2853_; uint8_t v_isShared_2854_; uint8_t v_isSharedCheck_2859_; 
lean_dec_ref(v___f_2848_);
lean_dec_ref(v_x_2847_);
lean_dec_ref(v___f_2846_);
lean_dec(v_prio_2845_);
lean_dec_ref(v_y_2844_);
lean_dec_ref(v___f_2843_);
lean_dec_ref(v_a_2842_);
v_a_2851_ = lean_ctor_get(v_x_2849_, 0);
v_isSharedCheck_2859_ = !lean_is_exclusive(v_x_2849_);
if (v_isSharedCheck_2859_ == 0)
{
v___x_2853_ = v_x_2849_;
v_isShared_2854_ = v_isSharedCheck_2859_;
goto v_resetjp_2852_;
}
else
{
lean_inc(v_a_2851_);
lean_dec(v_x_2849_);
v___x_2853_ = lean_box(0);
v_isShared_2854_ = v_isSharedCheck_2859_;
goto v_resetjp_2852_;
}
v_resetjp_2852_:
{
lean_object* v___x_2856_; 
if (v_isShared_2854_ == 0)
{
v___x_2856_ = v___x_2853_;
goto v_reusejp_2855_;
}
else
{
lean_object* v_reuseFailAlloc_2858_; 
v_reuseFailAlloc_2858_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2858_, 0, v_a_2851_);
v___x_2856_ = v_reuseFailAlloc_2858_;
goto v_reusejp_2855_;
}
v_reusejp_2855_:
{
lean_object* v___x_2857_; 
v___x_2857_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2857_, 0, v___x_2856_);
return v___x_2857_;
}
}
}
else
{
lean_object* v_a_2860_; lean_object* v___x_2862_; uint8_t v_isShared_2863_; uint8_t v_isSharedCheck_2878_; 
v_a_2860_ = lean_ctor_get(v_x_2849_, 0);
v_isSharedCheck_2878_ = !lean_is_exclusive(v_x_2849_);
if (v_isSharedCheck_2878_ == 0)
{
v___x_2862_ = v_x_2849_;
v_isShared_2863_ = v_isSharedCheck_2878_;
goto v_resetjp_2861_;
}
else
{
lean_inc(v_a_2860_);
lean_dec(v_x_2849_);
v___x_2862_ = lean_box(0);
v_isShared_2863_ = v_isSharedCheck_2878_;
goto v_resetjp_2861_;
}
v_resetjp_2861_:
{
lean_object* v___f_2864_; lean_object* v___f_2865_; lean_object* v___x_2866_; lean_object* v___x_2867_; uint8_t v___x_2868_; lean_object* v___x_2869_; lean_object* v___x_2870_; uint8_t v___x_2871_; lean_object* v___x_2872_; lean_object* v___x_2874_; 
lean_inc_ref_n(v_a_2842_, 2);
lean_inc(v_a_2860_);
v___f_2864_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2864_, 0, v_a_2860_);
lean_closure_set(v___f_2864_, 1, v_a_2842_);
lean_inc(v_prio_2845_);
v___f_2865_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__8___boxed), 9, 7);
lean_closure_set(v___f_2865_, 0, v_a_2860_);
lean_closure_set(v___f_2865_, 1, v_a_2842_);
lean_closure_set(v___f_2865_, 2, v___f_2843_);
lean_closure_set(v___f_2865_, 3, v___f_2864_);
lean_closure_set(v___f_2865_, 4, v_y_2844_);
lean_closure_set(v___f_2865_, 5, v_prio_2845_);
lean_closure_set(v___f_2865_, 6, v___f_2846_);
v___x_2866_ = lean_apply_1(v_x_2847_, v_a_2842_);
v___x_2867_ = lean_unsigned_to_nat(0u);
v___x_2868_ = 0;
v___x_2869_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_2869_, 0, lean_box(0));
lean_closure_set(v___x_2869_, 1, v___x_2866_);
v___x_2870_ = lean_io_as_task(v___x_2869_, v_prio_2845_);
v___x_2871_ = 1;
v___x_2872_ = lean_task_bind(v___x_2870_, v___f_2848_, v___x_2867_, v___x_2871_);
if (v_isShared_2863_ == 0)
{
lean_ctor_set(v___x_2862_, 0, v___x_2872_);
v___x_2874_ = v___x_2862_;
goto v_reusejp_2873_;
}
else
{
lean_object* v_reuseFailAlloc_2877_; 
v_reuseFailAlloc_2877_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2877_, 0, v___x_2872_);
v___x_2874_ = v_reuseFailAlloc_2877_;
goto v_reusejp_2873_;
}
v_reusejp_2873_:
{
lean_object* v___x_2875_; lean_object* v___x_2876_; 
v___x_2875_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2875_, 0, v___x_2874_);
v___x_2876_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2867_, v___x_2868_, v___x_2875_, v___f_2865_);
return v___x_2876_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__9___boxed(lean_object* v_a_2879_, lean_object* v___f_2880_, lean_object* v_y_2881_, lean_object* v_prio_2882_, lean_object* v___f_2883_, lean_object* v_x_2884_, lean_object* v___f_2885_, lean_object* v_x_2886_, lean_object* v___y_2887_){
_start:
{
lean_object* v_res_2888_; 
v_res_2888_ = l_Std_Async_ContextAsync_race___redArg___lam__9(v_a_2879_, v___f_2880_, v_y_2881_, v_prio_2882_, v___f_2883_, v_x_2884_, v___f_2885_, v_x_2886_);
return v_res_2888_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__10(lean_object* v___f_2889_, lean_object* v_y_2890_, lean_object* v_prio_2891_, lean_object* v___f_2892_, lean_object* v_x_2893_, lean_object* v___f_2894_, lean_object* v_a_2895_, lean_object* v_x_2896_){
_start:
{
if (lean_ptr_tag(v_x_2896_) == 0)
{
lean_object* v_a_2898_; lean_object* v___x_2900_; uint8_t v_isShared_2901_; uint8_t v_isSharedCheck_2906_; 
lean_dec_ref(v_a_2895_);
lean_dec_ref(v___f_2894_);
lean_dec_ref(v_x_2893_);
lean_dec_ref(v___f_2892_);
lean_dec(v_prio_2891_);
lean_dec_ref(v_y_2890_);
lean_dec_ref(v___f_2889_);
v_a_2898_ = lean_ctor_get(v_x_2896_, 0);
v_isSharedCheck_2906_ = !lean_is_exclusive(v_x_2896_);
if (v_isSharedCheck_2906_ == 0)
{
v___x_2900_ = v_x_2896_;
v_isShared_2901_ = v_isSharedCheck_2906_;
goto v_resetjp_2899_;
}
else
{
lean_inc(v_a_2898_);
lean_dec(v_x_2896_);
v___x_2900_ = lean_box(0);
v_isShared_2901_ = v_isSharedCheck_2906_;
goto v_resetjp_2899_;
}
v_resetjp_2899_:
{
lean_object* v___x_2903_; 
if (v_isShared_2901_ == 0)
{
v___x_2903_ = v___x_2900_;
goto v_reusejp_2902_;
}
else
{
lean_object* v_reuseFailAlloc_2905_; 
v_reuseFailAlloc_2905_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2905_, 0, v_a_2898_);
v___x_2903_ = v_reuseFailAlloc_2905_;
goto v_reusejp_2902_;
}
v_reusejp_2902_:
{
lean_object* v___x_2904_; 
v___x_2904_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2904_, 0, v___x_2903_);
return v___x_2904_;
}
}
}
else
{
lean_object* v_a_2907_; lean_object* v___x_2909_; uint8_t v_isShared_2910_; uint8_t v_isSharedCheck_2920_; 
v_a_2907_ = lean_ctor_get(v_x_2896_, 0);
v_isSharedCheck_2920_ = !lean_is_exclusive(v_x_2896_);
if (v_isSharedCheck_2920_ == 0)
{
v___x_2909_ = v_x_2896_;
v_isShared_2910_ = v_isSharedCheck_2920_;
goto v_resetjp_2908_;
}
else
{
lean_inc(v_a_2907_);
lean_dec(v_x_2896_);
v___x_2909_ = lean_box(0);
v_isShared_2910_ = v_isSharedCheck_2920_;
goto v_resetjp_2908_;
}
v_resetjp_2908_:
{
lean_object* v___f_2911_; lean_object* v___x_2912_; uint8_t v___x_2913_; lean_object* v___x_2914_; lean_object* v___x_2916_; 
v___f_2911_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__9___boxed), 9, 7);
lean_closure_set(v___f_2911_, 0, v_a_2907_);
lean_closure_set(v___f_2911_, 1, v___f_2889_);
lean_closure_set(v___f_2911_, 2, v_y_2890_);
lean_closure_set(v___f_2911_, 3, v_prio_2891_);
lean_closure_set(v___f_2911_, 4, v___f_2892_);
lean_closure_set(v___f_2911_, 5, v_x_2893_);
lean_closure_set(v___f_2911_, 6, v___f_2894_);
v___x_2912_ = lean_unsigned_to_nat(0u);
v___x_2913_ = 0;
v___x_2914_ = l_Std_CancellationContext_fork(v_a_2895_);
if (v_isShared_2910_ == 0)
{
lean_ctor_set(v___x_2909_, 0, v___x_2914_);
v___x_2916_ = v___x_2909_;
goto v_reusejp_2915_;
}
else
{
lean_object* v_reuseFailAlloc_2919_; 
v_reuseFailAlloc_2919_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2919_, 0, v___x_2914_);
v___x_2916_ = v_reuseFailAlloc_2919_;
goto v_reusejp_2915_;
}
v_reusejp_2915_:
{
lean_object* v___x_2917_; lean_object* v___x_2918_; 
v___x_2917_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2917_, 0, v___x_2916_);
v___x_2918_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2912_, v___x_2913_, v___x_2917_, v___f_2911_);
return v___x_2918_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__10___boxed(lean_object* v___f_2921_, lean_object* v_y_2922_, lean_object* v_prio_2923_, lean_object* v___f_2924_, lean_object* v_x_2925_, lean_object* v___f_2926_, lean_object* v_a_2927_, lean_object* v_x_2928_, lean_object* v___y_2929_){
_start:
{
lean_object* v_res_2930_; 
v_res_2930_ = l_Std_Async_ContextAsync_race___redArg___lam__10(v___f_2921_, v_y_2922_, v_prio_2923_, v___f_2924_, v_x_2925_, v___f_2926_, v_a_2927_, v_x_2928_);
return v_res_2930_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__11(lean_object* v___f_2931_, lean_object* v_y_2932_, lean_object* v_prio_2933_, lean_object* v___f_2934_, lean_object* v_x_2935_, lean_object* v___f_2936_, lean_object* v_x_2937_){
_start:
{
if (lean_ptr_tag(v_x_2937_) == 0)
{
lean_object* v_a_2939_; lean_object* v___x_2941_; uint8_t v_isShared_2942_; uint8_t v_isSharedCheck_2947_; 
lean_dec_ref(v___f_2936_);
lean_dec_ref(v_x_2935_);
lean_dec_ref(v___f_2934_);
lean_dec(v_prio_2933_);
lean_dec_ref(v_y_2932_);
lean_dec_ref(v___f_2931_);
v_a_2939_ = lean_ctor_get(v_x_2937_, 0);
v_isSharedCheck_2947_ = !lean_is_exclusive(v_x_2937_);
if (v_isSharedCheck_2947_ == 0)
{
v___x_2941_ = v_x_2937_;
v_isShared_2942_ = v_isSharedCheck_2947_;
goto v_resetjp_2940_;
}
else
{
lean_inc(v_a_2939_);
lean_dec(v_x_2937_);
v___x_2941_ = lean_box(0);
v_isShared_2942_ = v_isSharedCheck_2947_;
goto v_resetjp_2940_;
}
v_resetjp_2940_:
{
lean_object* v___x_2944_; 
if (v_isShared_2942_ == 0)
{
v___x_2944_ = v___x_2941_;
goto v_reusejp_2943_;
}
else
{
lean_object* v_reuseFailAlloc_2946_; 
v_reuseFailAlloc_2946_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2946_, 0, v_a_2939_);
v___x_2944_ = v_reuseFailAlloc_2946_;
goto v_reusejp_2943_;
}
v_reusejp_2943_:
{
lean_object* v___x_2945_; 
v___x_2945_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2945_, 0, v___x_2944_);
return v___x_2945_;
}
}
}
else
{
lean_object* v_a_2948_; lean_object* v___x_2950_; uint8_t v_isShared_2951_; uint8_t v_isSharedCheck_2961_; 
v_a_2948_ = lean_ctor_get(v_x_2937_, 0);
v_isSharedCheck_2961_ = !lean_is_exclusive(v_x_2937_);
if (v_isSharedCheck_2961_ == 0)
{
v___x_2950_ = v_x_2937_;
v_isShared_2951_ = v_isSharedCheck_2961_;
goto v_resetjp_2949_;
}
else
{
lean_inc(v_a_2948_);
lean_dec(v_x_2937_);
v___x_2950_ = lean_box(0);
v_isShared_2951_ = v_isSharedCheck_2961_;
goto v_resetjp_2949_;
}
v_resetjp_2949_:
{
lean_object* v___f_2952_; lean_object* v___x_2953_; uint8_t v___x_2954_; lean_object* v___x_2955_; lean_object* v___x_2957_; 
lean_inc(v_a_2948_);
v___f_2952_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__10___boxed), 9, 7);
lean_closure_set(v___f_2952_, 0, v___f_2931_);
lean_closure_set(v___f_2952_, 1, v_y_2932_);
lean_closure_set(v___f_2952_, 2, v_prio_2933_);
lean_closure_set(v___f_2952_, 3, v___f_2934_);
lean_closure_set(v___f_2952_, 4, v_x_2935_);
lean_closure_set(v___f_2952_, 5, v___f_2936_);
lean_closure_set(v___f_2952_, 6, v_a_2948_);
v___x_2953_ = lean_unsigned_to_nat(0u);
v___x_2954_ = 0;
v___x_2955_ = l_Std_CancellationContext_fork(v_a_2948_);
if (v_isShared_2951_ == 0)
{
lean_ctor_set(v___x_2950_, 0, v___x_2955_);
v___x_2957_ = v___x_2950_;
goto v_reusejp_2956_;
}
else
{
lean_object* v_reuseFailAlloc_2960_; 
v_reuseFailAlloc_2960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2960_, 0, v___x_2955_);
v___x_2957_ = v_reuseFailAlloc_2960_;
goto v_reusejp_2956_;
}
v_reusejp_2956_:
{
lean_object* v___x_2958_; lean_object* v___x_2959_; 
v___x_2958_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2958_, 0, v___x_2957_);
v___x_2959_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2953_, v___x_2954_, v___x_2958_, v___f_2952_);
return v___x_2959_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__11___boxed(lean_object* v___f_2962_, lean_object* v_y_2963_, lean_object* v_prio_2964_, lean_object* v___f_2965_, lean_object* v_x_2966_, lean_object* v___f_2967_, lean_object* v_x_2968_, lean_object* v___y_2969_){
_start:
{
lean_object* v_res_2970_; 
v_res_2970_ = l_Std_Async_ContextAsync_race___redArg___lam__11(v___f_2962_, v_y_2963_, v_prio_2964_, v___f_2965_, v_x_2966_, v___f_2967_, v_x_2968_);
return v_res_2970_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg(lean_object* v_x_2971_, lean_object* v_y_2972_, lean_object* v_prio_2973_, lean_object* v_a_2974_){
_start:
{
lean_object* v___f_2976_; lean_object* v___f_2977_; lean_object* v___f_2978_; lean_object* v___x_2979_; uint8_t v___x_2980_; lean_object* v___x_2981_; lean_object* v___x_2982_; lean_object* v___x_2983_; 
v___f_2976_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_2977_ = ((lean_object*)(l_Std_Async_ContextAsync_raceAll___redArg___closed__1));
v___f_2978_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__11___boxed), 8, 6);
lean_closure_set(v___f_2978_, 0, v___f_2977_);
lean_closure_set(v___f_2978_, 1, v_y_2972_);
lean_closure_set(v___f_2978_, 2, v_prio_2973_);
lean_closure_set(v___f_2978_, 3, v___f_2976_);
lean_closure_set(v___f_2978_, 4, v_x_2971_);
lean_closure_set(v___f_2978_, 5, v___f_2976_);
v___x_2979_ = lean_unsigned_to_nat(0u);
v___x_2980_ = 0;
lean_inc_ref(v_a_2974_);
v___x_2981_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2981_, 0, v_a_2974_);
v___x_2982_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2982_, 0, v___x_2981_);
v___x_2983_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2979_, v___x_2980_, v___x_2982_, v___f_2978_);
return v___x_2983_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___boxed(lean_object* v_x_2984_, lean_object* v_y_2985_, lean_object* v_prio_2986_, lean_object* v_a_2987_, lean_object* v_a_2988_){
_start:
{
lean_object* v_res_2989_; 
v_res_2989_ = l_Std_Async_ContextAsync_race___redArg(v_x_2984_, v_y_2985_, v_prio_2986_, v_a_2987_);
lean_dec_ref(v_a_2987_);
return v_res_2989_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race(lean_object* v_00_u03b1_2990_, lean_object* v_inst_2991_, lean_object* v_x_2992_, lean_object* v_y_2993_, lean_object* v_prio_2994_, lean_object* v_a_2995_){
_start:
{
lean_object* v___f_2997_; lean_object* v___f_2998_; lean_object* v___f_2999_; lean_object* v___x_3000_; uint8_t v___x_3001_; lean_object* v___x_3002_; lean_object* v___x_3003_; lean_object* v___x_3004_; 
v___f_2997_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_2998_ = ((lean_object*)(l_Std_Async_ContextAsync_raceAll___redArg___closed__1));
v___f_2999_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__11___boxed), 8, 6);
lean_closure_set(v___f_2999_, 0, v___f_2998_);
lean_closure_set(v___f_2999_, 1, v_y_2993_);
lean_closure_set(v___f_2999_, 2, v_prio_2994_);
lean_closure_set(v___f_2999_, 3, v___f_2997_);
lean_closure_set(v___f_2999_, 4, v_x_2992_);
lean_closure_set(v___f_2999_, 5, v___f_2997_);
v___x_3000_ = lean_unsigned_to_nat(0u);
v___x_3001_ = 0;
lean_inc_ref(v_a_2995_);
v___x_3002_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3002_, 0, v_a_2995_);
v___x_3003_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3003_, 0, v___x_3002_);
v___x_3004_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3000_, v___x_3001_, v___x_3003_, v___f_2999_);
return v___x_3004_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___boxed(lean_object* v_00_u03b1_3005_, lean_object* v_inst_3006_, lean_object* v_x_3007_, lean_object* v_y_3008_, lean_object* v_prio_3009_, lean_object* v_a_3010_, lean_object* v_a_3011_){
_start:
{
lean_object* v_res_3012_; 
v_res_3012_ = l_Std_Async_ContextAsync_race(v_00_u03b1_3005_, v_inst_3006_, v_x_3007_, v_y_3008_, v_prio_3009_, v_a_3010_);
lean_dec_ref(v_a_3010_);
lean_dec(v_inst_3006_);
return v_res_3012_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Selector_cancelled(lean_object* v_a_3013_){
_start:
{
lean_object* v___f_3015_; lean_object* v___x_3016_; uint8_t v___x_3017_; lean_object* v___x_3018_; lean_object* v___x_3019_; lean_object* v___x_3020_; 
v___f_3015_ = ((lean_object*)(l_Std_Async_ContextAsync_doneSelector___closed__0));
v___x_3016_ = lean_unsigned_to_nat(0u);
v___x_3017_ = 0;
lean_inc_ref(v_a_3013_);
v___x_3018_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3018_, 0, v_a_3013_);
v___x_3019_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3019_, 0, v___x_3018_);
v___x_3020_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3016_, v___x_3017_, v___x_3019_, v___f_3015_);
return v___x_3020_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Selector_cancelled___boxed(lean_object* v_a_3021_, lean_object* v_a_3022_){
_start:
{
lean_object* v_res_3023_; 
v_res_3023_ = l_Std_Async_Selector_cancelled(v_a_3021_);
lean_dec_ref(v_a_3021_);
return v_res_3023_;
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
