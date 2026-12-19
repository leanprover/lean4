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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Std_Async_EAsync_forInCursorSync___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_CancellationToken_selector(lean_object*);
lean_object* l_IO_Promise_result_x21___redArg(lean_object*);
lean_object* lean_task_pure(lean_object*);
lean_object* l_Std_Async_EAsync_instMonad___redArg();
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Function_const___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_CancellationContext_new();
lean_object* l_Std_CancellationToken_getCancellationReason(lean_object*);
lean_object* lean_io_promise_new();
lean_object* l_BaseIO_chainTask___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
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
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__13(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__13___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ContextAsync_raceAll___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_raceAll___redArg___lam__1, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ContextAsync_raceAll___redArg___closed__0 = (const lean_object*)&l_Std_Async_ContextAsync_raceAll___redArg___closed__0_value;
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
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__5(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
if (lean_obj_tag(v_x_37_) == 0)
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
if (lean_obj_tag(v___x_55_) == 0)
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
if (lean_obj_tag(v_x_127_) == 0)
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
if (lean_obj_tag(v_x_155_) == 0)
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
if (lean_obj_tag(v_x_193_) == 0)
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
if (lean_obj_tag(v_x_231_) == 0)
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
if (lean_obj_tag(v_x_269_) == 0)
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
if (lean_obj_tag(v_x_306_) == 0)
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
if (lean_obj_tag(v_x_323_) == 0)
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
if (lean_obj_tag(v___x_345_) == 0)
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
if (lean_obj_tag(v_x_373_) == 0)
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
if (lean_obj_tag(v_x_378_) == 0)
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
if (lean_obj_tag(v_x_395_) == 0)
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
if (lean_obj_tag(v___x_430_) == 0)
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
if (lean_obj_tag(v_x_468_) == 0)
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
if (lean_obj_tag(v_x_497_) == 0)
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
if (lean_obj_tag(v_x_523_) == 0)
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
if (lean_obj_tag(v_x_545_) == 0)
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
if (lean_obj_tag(v_x_569_) == 0)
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
if (lean_obj_tag(v_x_604_) == 0)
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
if (lean_obj_tag(v_x_622_) == 0)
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
if (lean_obj_tag(v_x_646_) == 0)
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
if (lean_obj_tag(v_x_704_) == 0)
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
if (lean_obj_tag(v_x_749_) == 0)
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
if (lean_obj_tag(v_x_786_) == 0)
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
if (lean_obj_tag(v_x_901_) == 0)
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
if (lean_obj_tag(v_x_979_) == 0)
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
lean_object* v_a_990_; lean_object* v___x_991_; lean_object* v___f_992_; lean_object* v___x_993_; lean_object* v___x_994_; uint8_t v___x_995_; size_t v_sz_996_; size_t v___x_997_; lean_object* v___x_5454__overap_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___y_1002_; 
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
v___x_5454__overap_998_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_976_, v___f_977_, v_sz_996_, v___x_997_, v_a_990_);
lean_inc_ref(v_a_978_);
v___x_999_ = lean_apply_1(v___x_5454__overap_998_, v_a_978_);
v___x_1000_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___x_999_, v___f_992_, v___x_994_, v___x_995_);
if (lean_obj_tag(v___x_1000_) == 0)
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
if (lean_obj_tag(v_x_1047_) == 0)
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
lean_object* v_a_1058_; lean_object* v___f_1059_; lean_object* v___f_1060_; lean_object* v___f_1061_; lean_object* v___x_1062_; uint8_t v___x_1063_; size_t v_sz_1064_; size_t v___x_1065_; lean_object* v___x_5489__overap_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; 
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
v___x_5489__overap_1066_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1043_, v___f_1060_, v_sz_1064_, v___x_1065_, v_xs_1046_);
v___x_1067_ = lean_apply_2(v___x_5489__overap_1066_, v_a_1045_, lean_box(0));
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
if (lean_obj_tag(v_x_1081_) == 0)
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
if (lean_obj_tag(v_x_1173_) == 0)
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
if (lean_obj_tag(v_x_1199_) == 0)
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
if (lean_obj_tag(v_x_1265_) == 0)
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
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__1(lean_object* v_a_1318_){
_start:
{
lean_object* v___x_1319_; 
v___x_1319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1319_, 0, v_a_1318_);
return v___x_1319_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__0(lean_object* v_a_1320_, lean_object* v_x_1321_){
_start:
{
if (lean_obj_tag(v_x_1321_) == 0)
{
lean_object* v_a_1323_; lean_object* v___x_1325_; uint8_t v_isShared_1326_; uint8_t v_isSharedCheck_1331_; 
lean_dec_ref(v_a_1320_);
v_a_1323_ = lean_ctor_get(v_x_1321_, 0);
v_isSharedCheck_1331_ = !lean_is_exclusive(v_x_1321_);
if (v_isSharedCheck_1331_ == 0)
{
v___x_1325_ = v_x_1321_;
v_isShared_1326_ = v_isSharedCheck_1331_;
goto v_resetjp_1324_;
}
else
{
lean_inc(v_a_1323_);
lean_dec(v_x_1321_);
v___x_1325_ = lean_box(0);
v_isShared_1326_ = v_isSharedCheck_1331_;
goto v_resetjp_1324_;
}
v_resetjp_1324_:
{
lean_object* v___x_1328_; 
if (v_isShared_1326_ == 0)
{
v___x_1328_ = v___x_1325_;
goto v_reusejp_1327_;
}
else
{
lean_object* v_reuseFailAlloc_1330_; 
v_reuseFailAlloc_1330_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1330_, 0, v_a_1323_);
v___x_1328_ = v_reuseFailAlloc_1330_;
goto v_reusejp_1327_;
}
v_reusejp_1327_:
{
lean_object* v___x_1329_; 
v___x_1329_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1329_, 0, v___x_1328_);
return v___x_1329_;
}
}
}
else
{
lean_object* v___x_1332_; 
lean_dec_ref_known(v_x_1321_, 1);
v___x_1332_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1332_, 0, v_a_1320_);
return v___x_1332_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__0___boxed(lean_object* v_a_1333_, lean_object* v_x_1334_, lean_object* v___y_1335_){
_start:
{
lean_object* v_res_1336_; 
v_res_1336_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__0(v_a_1333_, v_x_1334_);
return v_res_1336_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__2(lean_object* v_a_1337_, lean_object* v_x_1338_){
_start:
{
if (lean_obj_tag(v_x_1338_) == 0)
{
lean_object* v_a_1340_; lean_object* v___x_1342_; uint8_t v_isShared_1343_; uint8_t v_isSharedCheck_1348_; 
lean_dec_ref(v_a_1337_);
v_a_1340_ = lean_ctor_get(v_x_1338_, 0);
v_isSharedCheck_1348_ = !lean_is_exclusive(v_x_1338_);
if (v_isSharedCheck_1348_ == 0)
{
v___x_1342_ = v_x_1338_;
v_isShared_1343_ = v_isSharedCheck_1348_;
goto v_resetjp_1341_;
}
else
{
lean_inc(v_a_1340_);
lean_dec(v_x_1338_);
v___x_1342_ = lean_box(0);
v_isShared_1343_ = v_isSharedCheck_1348_;
goto v_resetjp_1341_;
}
v_resetjp_1341_:
{
lean_object* v___x_1345_; 
if (v_isShared_1343_ == 0)
{
v___x_1345_ = v___x_1342_;
goto v_reusejp_1344_;
}
else
{
lean_object* v_reuseFailAlloc_1347_; 
v_reuseFailAlloc_1347_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1347_, 0, v_a_1340_);
v___x_1345_ = v_reuseFailAlloc_1347_;
goto v_reusejp_1344_;
}
v_reusejp_1344_:
{
lean_object* v___x_1346_; 
v___x_1346_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1346_, 0, v___x_1345_);
return v___x_1346_;
}
}
}
else
{
lean_object* v_a_1349_; lean_object* v___x_1351_; uint8_t v_isShared_1352_; uint8_t v_isSharedCheck_1363_; 
v_a_1349_ = lean_ctor_get(v_x_1338_, 0);
v_isSharedCheck_1363_ = !lean_is_exclusive(v_x_1338_);
if (v_isSharedCheck_1363_ == 0)
{
v___x_1351_ = v_x_1338_;
v_isShared_1352_ = v_isSharedCheck_1363_;
goto v_resetjp_1350_;
}
else
{
lean_inc(v_a_1349_);
lean_dec(v_x_1338_);
v___x_1351_ = lean_box(0);
v_isShared_1352_ = v_isSharedCheck_1363_;
goto v_resetjp_1350_;
}
v_resetjp_1350_:
{
lean_object* v___f_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; uint8_t v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1359_; 
v___f_1353_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1353_, 0, v_a_1349_);
v___x_1354_ = lean_box(2);
v___x_1355_ = lean_unsigned_to_nat(0u);
v___x_1356_ = 0;
v___x_1357_ = l_Std_CancellationContext_cancel(v_a_1337_, v___x_1354_);
if (v_isShared_1352_ == 0)
{
lean_ctor_set(v___x_1351_, 0, v___x_1357_);
v___x_1359_ = v___x_1351_;
goto v_reusejp_1358_;
}
else
{
lean_object* v_reuseFailAlloc_1362_; 
v_reuseFailAlloc_1362_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1362_, 0, v___x_1357_);
v___x_1359_ = v_reuseFailAlloc_1362_;
goto v_reusejp_1358_;
}
v_reusejp_1358_:
{
lean_object* v___x_1360_; lean_object* v___x_1361_; 
v___x_1360_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1360_, 0, v___x_1359_);
v___x_1361_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1355_, v___x_1356_, v___x_1360_, v___f_1353_);
return v___x_1361_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__2___boxed(lean_object* v_a_1364_, lean_object* v_x_1365_, lean_object* v___y_1366_){
_start:
{
lean_object* v_res_1367_; 
v_res_1367_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__2(v_a_1364_, v_x_1365_);
return v_res_1367_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__3(lean_object* v_a_1368_, lean_object* v_x_1369_){
_start:
{
if (lean_obj_tag(v_x_1369_) == 0)
{
lean_object* v_a_1371_; lean_object* v___x_1373_; uint8_t v_isShared_1374_; uint8_t v_isSharedCheck_1379_; 
v_a_1371_ = lean_ctor_get(v_x_1369_, 0);
v_isSharedCheck_1379_ = !lean_is_exclusive(v_x_1369_);
if (v_isSharedCheck_1379_ == 0)
{
v___x_1373_ = v_x_1369_;
v_isShared_1374_ = v_isSharedCheck_1379_;
goto v_resetjp_1372_;
}
else
{
lean_inc(v_a_1371_);
lean_dec(v_x_1369_);
v___x_1373_ = lean_box(0);
v_isShared_1374_ = v_isSharedCheck_1379_;
goto v_resetjp_1372_;
}
v_resetjp_1372_:
{
lean_object* v___x_1376_; 
if (v_isShared_1374_ == 0)
{
v___x_1376_ = v___x_1373_;
goto v_reusejp_1375_;
}
else
{
lean_object* v_reuseFailAlloc_1378_; 
v_reuseFailAlloc_1378_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1378_, 0, v_a_1371_);
v___x_1376_ = v_reuseFailAlloc_1378_;
goto v_reusejp_1375_;
}
v_reusejp_1375_:
{
lean_object* v___x_1377_; 
v___x_1377_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1377_, 0, v___x_1376_);
return v___x_1377_;
}
}
}
else
{
lean_object* v___x_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; 
v___x_1380_ = lean_io_promise_resolve(v_x_1369_, v_a_1368_);
v___x_1381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1381_, 0, v___x_1380_);
v___x_1382_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1382_, 0, v___x_1381_);
return v___x_1382_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__3___boxed(lean_object* v_a_1383_, lean_object* v_x_1384_, lean_object* v___y_1385_){
_start:
{
lean_object* v_res_1386_; 
v_res_1386_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__3(v_a_1383_, v_x_1384_);
lean_dec(v_a_1383_);
return v_res_1386_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__4(lean_object* v_a_1387_, lean_object* v_x_1388_){
_start:
{
if (lean_obj_tag(v_x_1388_) == 0)
{
lean_object* v_a_1390_; lean_object* v___x_1392_; uint8_t v_isShared_1393_; uint8_t v_isSharedCheck_1399_; 
v_a_1390_ = lean_ctor_get(v_x_1388_, 0);
v_isSharedCheck_1399_ = !lean_is_exclusive(v_x_1388_);
if (v_isSharedCheck_1399_ == 0)
{
v___x_1392_ = v_x_1388_;
v_isShared_1393_ = v_isSharedCheck_1399_;
goto v_resetjp_1391_;
}
else
{
lean_inc(v_a_1390_);
lean_dec(v_x_1388_);
v___x_1392_ = lean_box(0);
v_isShared_1393_ = v_isSharedCheck_1399_;
goto v_resetjp_1391_;
}
v_resetjp_1391_:
{
lean_object* v___x_1395_; 
if (v_isShared_1393_ == 0)
{
v___x_1395_ = v___x_1392_;
goto v_reusejp_1394_;
}
else
{
lean_object* v_reuseFailAlloc_1398_; 
v_reuseFailAlloc_1398_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1398_, 0, v_a_1390_);
v___x_1395_ = v_reuseFailAlloc_1398_;
goto v_reusejp_1394_;
}
v_reusejp_1394_:
{
lean_object* v___x_1396_; lean_object* v___x_1397_; 
v___x_1396_ = lean_io_promise_resolve(v___x_1395_, v_a_1387_);
v___x_1397_ = ((lean_object*)(l_Std_Async_ContextAsync_background___redArg___lam__3___closed__1));
return v___x_1397_;
}
}
}
else
{
lean_object* v___x_1400_; 
v___x_1400_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1400_, 0, v_x_1388_);
return v___x_1400_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__4___boxed(lean_object* v_a_1401_, lean_object* v_x_1402_, lean_object* v___y_1403_){
_start:
{
lean_object* v_res_1404_; 
v_res_1404_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__4(v_a_1401_, v_x_1402_);
lean_dec(v_a_1401_);
return v_res_1404_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__5(lean_object* v_a_1405_, lean_object* v___f_1406_, lean_object* v___f_1407_){
_start:
{
lean_object* v___x_1409_; uint8_t v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; 
v___x_1409_ = lean_unsigned_to_nat(0u);
v___x_1410_ = 0;
v___x_1411_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1411_, 0, v_a_1405_);
v___x_1412_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1409_, v___x_1410_, v___x_1411_, v___f_1406_);
v___x_1413_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1409_, v___x_1410_, v___x_1412_, v___f_1407_);
return v___x_1413_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__5___boxed(lean_object* v_a_1414_, lean_object* v___f_1415_, lean_object* v___f_1416_, lean_object* v___y_1417_){
_start:
{
lean_object* v_res_1418_; 
v_res_1418_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__5(v_a_1414_, v___f_1415_, v___f_1416_);
return v_res_1418_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__6(lean_object* v___f_1419_, lean_object* v___f_1420_, lean_object* v_prio_1421_, lean_object* v_x_1422_){
_start:
{
if (lean_obj_tag(v_x_1422_) == 0)
{
lean_object* v_a_1424_; lean_object* v___x_1426_; uint8_t v_isShared_1427_; uint8_t v_isSharedCheck_1432_; 
lean_dec(v_prio_1421_);
lean_dec_ref(v___f_1420_);
lean_dec_ref(v___f_1419_);
v_a_1424_ = lean_ctor_get(v_x_1422_, 0);
v_isSharedCheck_1432_ = !lean_is_exclusive(v_x_1422_);
if (v_isSharedCheck_1432_ == 0)
{
v___x_1426_ = v_x_1422_;
v_isShared_1427_ = v_isSharedCheck_1432_;
goto v_resetjp_1425_;
}
else
{
lean_inc(v_a_1424_);
lean_dec(v_x_1422_);
v___x_1426_ = lean_box(0);
v_isShared_1427_ = v_isSharedCheck_1432_;
goto v_resetjp_1425_;
}
v_resetjp_1425_:
{
lean_object* v___x_1429_; 
if (v_isShared_1427_ == 0)
{
v___x_1429_ = v___x_1426_;
goto v_reusejp_1428_;
}
else
{
lean_object* v_reuseFailAlloc_1431_; 
v_reuseFailAlloc_1431_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1431_, 0, v_a_1424_);
v___x_1429_ = v_reuseFailAlloc_1431_;
goto v_reusejp_1428_;
}
v_reusejp_1428_:
{
lean_object* v___x_1430_; 
v___x_1430_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1430_, 0, v___x_1429_);
return v___x_1430_;
}
}
}
else
{
lean_object* v_a_1433_; lean_object* v___f_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; 
v_a_1433_ = lean_ctor_get(v_x_1422_, 0);
lean_inc(v_a_1433_);
lean_dec_ref_known(v_x_1422_, 1);
v___f_1434_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__5___boxed), 4, 3);
lean_closure_set(v___f_1434_, 0, v_a_1433_);
lean_closure_set(v___f_1434_, 1, v___f_1419_);
lean_closure_set(v___f_1434_, 2, v___f_1420_);
v___x_1435_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1435_, 0, lean_box(0));
lean_closure_set(v___x_1435_, 1, v___f_1434_);
v___x_1436_ = lean_io_as_task(v___x_1435_, v_prio_1421_);
lean_dec_ref(v___x_1436_);
v___x_1437_ = ((lean_object*)(l_Std_Async_ContextAsync_background___redArg___lam__3___closed__1));
return v___x_1437_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__6___boxed(lean_object* v___f_1438_, lean_object* v___f_1439_, lean_object* v_prio_1440_, lean_object* v_x_1441_, lean_object* v___y_1442_){
_start:
{
lean_object* v_res_1443_; 
v_res_1443_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__6(v___f_1438_, v___f_1439_, v_prio_1440_, v_x_1441_);
return v_res_1443_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__7(lean_object* v_x_1444_, lean_object* v_a_1445_){
_start:
{
lean_object* v___x_1447_; 
v___x_1447_ = lean_apply_2(v_x_1444_, v_a_1445_, lean_box(0));
return v___x_1447_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__7___boxed(lean_object* v_x_1448_, lean_object* v_a_1449_, lean_object* v___y_1450_){
_start:
{
lean_object* v_res_1451_; 
v_res_1451_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__7(v_x_1448_, v_a_1449_);
return v_res_1451_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__8(lean_object* v_x_1452_, lean_object* v_prio_1453_, lean_object* v___f_1454_, lean_object* v___f_1455_, lean_object* v_x_1456_){
_start:
{
if (lean_obj_tag(v_x_1456_) == 0)
{
lean_object* v_a_1458_; lean_object* v___x_1460_; uint8_t v_isShared_1461_; uint8_t v_isSharedCheck_1466_; 
lean_dec_ref(v___f_1455_);
lean_dec_ref(v___f_1454_);
lean_dec(v_prio_1453_);
lean_dec_ref(v_x_1452_);
v_a_1458_ = lean_ctor_get(v_x_1456_, 0);
v_isSharedCheck_1466_ = !lean_is_exclusive(v_x_1456_);
if (v_isSharedCheck_1466_ == 0)
{
v___x_1460_ = v_x_1456_;
v_isShared_1461_ = v_isSharedCheck_1466_;
goto v_resetjp_1459_;
}
else
{
lean_inc(v_a_1458_);
lean_dec(v_x_1456_);
v___x_1460_ = lean_box(0);
v_isShared_1461_ = v_isSharedCheck_1466_;
goto v_resetjp_1459_;
}
v_resetjp_1459_:
{
lean_object* v___x_1463_; 
if (v_isShared_1461_ == 0)
{
v___x_1463_ = v___x_1460_;
goto v_reusejp_1462_;
}
else
{
lean_object* v_reuseFailAlloc_1465_; 
v_reuseFailAlloc_1465_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1465_, 0, v_a_1458_);
v___x_1463_ = v_reuseFailAlloc_1465_;
goto v_reusejp_1462_;
}
v_reusejp_1462_:
{
lean_object* v___x_1464_; 
v___x_1464_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1464_, 0, v___x_1463_);
return v___x_1464_;
}
}
}
else
{
lean_object* v_a_1467_; lean_object* v___x_1469_; uint8_t v_isShared_1470_; uint8_t v_isSharedCheck_1483_; 
v_a_1467_ = lean_ctor_get(v_x_1456_, 0);
v_isSharedCheck_1483_ = !lean_is_exclusive(v_x_1456_);
if (v_isSharedCheck_1483_ == 0)
{
v___x_1469_ = v_x_1456_;
v_isShared_1470_ = v_isSharedCheck_1483_;
goto v_resetjp_1468_;
}
else
{
lean_inc(v_a_1467_);
lean_dec(v_x_1456_);
v___x_1469_ = lean_box(0);
v_isShared_1470_ = v_isSharedCheck_1483_;
goto v_resetjp_1468_;
}
v_resetjp_1468_:
{
lean_object* v___f_1471_; lean_object* v___x_1472_; uint8_t v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; uint8_t v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1479_; 
v___f_1471_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__7___boxed), 3, 2);
lean_closure_set(v___f_1471_, 0, v_x_1452_);
lean_closure_set(v___f_1471_, 1, v_a_1467_);
v___x_1472_ = lean_unsigned_to_nat(0u);
v___x_1473_ = 0;
v___x_1474_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1474_, 0, lean_box(0));
lean_closure_set(v___x_1474_, 1, v___f_1471_);
v___x_1475_ = lean_io_as_task(v___x_1474_, v_prio_1453_);
v___x_1476_ = 1;
v___x_1477_ = lean_task_bind(v___x_1475_, v___f_1454_, v___x_1472_, v___x_1476_);
if (v_isShared_1470_ == 0)
{
lean_ctor_set(v___x_1469_, 0, v___x_1477_);
v___x_1479_ = v___x_1469_;
goto v_reusejp_1478_;
}
else
{
lean_object* v_reuseFailAlloc_1482_; 
v_reuseFailAlloc_1482_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1482_, 0, v___x_1477_);
v___x_1479_ = v_reuseFailAlloc_1482_;
goto v_reusejp_1478_;
}
v_reusejp_1478_:
{
lean_object* v___x_1480_; lean_object* v___x_1481_; 
v___x_1480_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1480_, 0, v___x_1479_);
v___x_1481_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1472_, v___x_1473_, v___x_1480_, v___f_1455_);
return v___x_1481_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__8___boxed(lean_object* v_x_1484_, lean_object* v_prio_1485_, lean_object* v___f_1486_, lean_object* v___f_1487_, lean_object* v_x_1488_, lean_object* v___y_1489_){
_start:
{
lean_object* v_res_1490_; 
v_res_1490_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__8(v_x_1484_, v_prio_1485_, v___f_1486_, v___f_1487_, v_x_1488_);
return v_res_1490_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__9(lean_object* v_prio_1491_, lean_object* v___f_1492_, lean_object* v___f_1493_, lean_object* v_a_1494_, lean_object* v_x_1495_, lean_object* v___y_1496_){
_start:
{
lean_object* v___f_1498_; lean_object* v___x_1499_; uint8_t v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; 
v___f_1498_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__8___boxed), 6, 4);
lean_closure_set(v___f_1498_, 0, v_x_1495_);
lean_closure_set(v___f_1498_, 1, v_prio_1491_);
lean_closure_set(v___f_1498_, 2, v___f_1492_);
lean_closure_set(v___f_1498_, 3, v___f_1493_);
v___x_1499_ = lean_unsigned_to_nat(0u);
v___x_1500_ = 0;
v___x_1501_ = l_Std_CancellationContext_fork(v_a_1494_);
v___x_1502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1502_, 0, v___x_1501_);
v___x_1503_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1503_, 0, v___x_1502_);
v___x_1504_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1499_, v___x_1500_, v___x_1503_, v___f_1498_);
return v___x_1504_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__9___boxed(lean_object* v_prio_1505_, lean_object* v___f_1506_, lean_object* v___f_1507_, lean_object* v_a_1508_, lean_object* v_x_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_){
_start:
{
lean_object* v_res_1512_; 
v_res_1512_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__9(v_prio_1505_, v___f_1506_, v___f_1507_, v_a_1508_, v_x_1509_, v___y_1510_);
lean_dec_ref(v___y_1510_);
return v_res_1512_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__10(lean_object* v_a_1513_, lean_object* v___f_1514_, lean_object* v___f_1515_, lean_object* v_x_1516_){
_start:
{
if (lean_obj_tag(v_x_1516_) == 0)
{
lean_object* v_a_1518_; lean_object* v___x_1520_; uint8_t v_isShared_1521_; uint8_t v_isSharedCheck_1526_; 
lean_dec_ref(v___f_1515_);
lean_dec_ref(v___f_1514_);
v_a_1518_ = lean_ctor_get(v_x_1516_, 0);
v_isSharedCheck_1526_ = !lean_is_exclusive(v_x_1516_);
if (v_isSharedCheck_1526_ == 0)
{
v___x_1520_ = v_x_1516_;
v_isShared_1521_ = v_isSharedCheck_1526_;
goto v_resetjp_1519_;
}
else
{
lean_inc(v_a_1518_);
lean_dec(v_x_1516_);
v___x_1520_ = lean_box(0);
v_isShared_1521_ = v_isSharedCheck_1526_;
goto v_resetjp_1519_;
}
v_resetjp_1519_:
{
lean_object* v___x_1523_; 
if (v_isShared_1521_ == 0)
{
v___x_1523_ = v___x_1520_;
goto v_reusejp_1522_;
}
else
{
lean_object* v_reuseFailAlloc_1525_; 
v_reuseFailAlloc_1525_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1525_, 0, v_a_1518_);
v___x_1523_ = v_reuseFailAlloc_1525_;
goto v_reusejp_1522_;
}
v_reusejp_1522_:
{
lean_object* v___x_1524_; 
v___x_1524_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1524_, 0, v___x_1523_);
return v___x_1524_;
}
}
}
else
{
lean_object* v___x_1527_; uint8_t v___x_1528_; lean_object* v___x_1529_; uint8_t v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; 
lean_dec_ref_known(v_x_1516_, 1);
v___x_1527_ = lean_unsigned_to_nat(0u);
v___x_1528_ = 0;
v___x_1529_ = l_IO_Promise_result_x21___redArg(v_a_1513_);
v___x_1530_ = 1;
v___x_1531_ = lean_task_map(v___f_1514_, v___x_1529_, v___x_1527_, v___x_1530_);
v___x_1532_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1532_, 0, v___x_1531_);
v___x_1533_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1527_, v___x_1528_, v___x_1532_, v___f_1515_);
return v___x_1533_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__10___boxed(lean_object* v_a_1534_, lean_object* v___f_1535_, lean_object* v___f_1536_, lean_object* v_x_1537_, lean_object* v___y_1538_){
_start:
{
lean_object* v_res_1539_; 
v_res_1539_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__10(v_a_1534_, v___f_1535_, v___f_1536_, v_x_1537_);
lean_dec(v_a_1534_);
return v_res_1539_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__11(lean_object* v_prio_1540_, lean_object* v___f_1541_, lean_object* v_a_1542_, lean_object* v___f_1543_, lean_object* v___f_1544_, lean_object* v_inst_1545_, lean_object* v_xs_1546_, lean_object* v_a_1547_, lean_object* v_x_1548_){
_start:
{
if (lean_obj_tag(v_x_1548_) == 0)
{
lean_object* v_a_1550_; lean_object* v___x_1552_; uint8_t v_isShared_1553_; uint8_t v_isSharedCheck_1558_; 
lean_dec(v_xs_1546_);
lean_dec_ref(v_inst_1545_);
lean_dec_ref(v___f_1544_);
lean_dec_ref(v___f_1543_);
lean_dec_ref(v_a_1542_);
lean_dec_ref(v___f_1541_);
lean_dec(v_prio_1540_);
v_a_1550_ = lean_ctor_get(v_x_1548_, 0);
v_isSharedCheck_1558_ = !lean_is_exclusive(v_x_1548_);
if (v_isSharedCheck_1558_ == 0)
{
v___x_1552_ = v_x_1548_;
v_isShared_1553_ = v_isSharedCheck_1558_;
goto v_resetjp_1551_;
}
else
{
lean_inc(v_a_1550_);
lean_dec(v_x_1548_);
v___x_1552_ = lean_box(0);
v_isShared_1553_ = v_isSharedCheck_1558_;
goto v_resetjp_1551_;
}
v_resetjp_1551_:
{
lean_object* v___x_1555_; 
if (v_isShared_1553_ == 0)
{
v___x_1555_ = v___x_1552_;
goto v_reusejp_1554_;
}
else
{
lean_object* v_reuseFailAlloc_1557_; 
v_reuseFailAlloc_1557_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1557_, 0, v_a_1550_);
v___x_1555_ = v_reuseFailAlloc_1557_;
goto v_reusejp_1554_;
}
v_reusejp_1554_:
{
lean_object* v___x_1556_; 
v___x_1556_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1556_, 0, v___x_1555_);
return v___x_1556_;
}
}
}
else
{
lean_object* v_a_1559_; lean_object* v___f_1560_; lean_object* v___f_1561_; lean_object* v___f_1562_; lean_object* v___f_1563_; lean_object* v___f_1564_; lean_object* v___x_1565_; uint8_t v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; 
v_a_1559_ = lean_ctor_get(v_x_1548_, 0);
lean_inc_n(v_a_1559_, 3);
lean_dec_ref_known(v_x_1548_, 1);
v___f_1560_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_1560_, 0, v_a_1559_);
v___f_1561_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__4___boxed), 3, 1);
lean_closure_set(v___f_1561_, 0, v_a_1559_);
lean_inc(v_prio_1540_);
v___f_1562_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__6___boxed), 5, 3);
lean_closure_set(v___f_1562_, 0, v___f_1560_);
lean_closure_set(v___f_1562_, 1, v___f_1561_);
lean_closure_set(v___f_1562_, 2, v_prio_1540_);
v___f_1563_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__9___boxed), 7, 4);
lean_closure_set(v___f_1563_, 0, v_prio_1540_);
lean_closure_set(v___f_1563_, 1, v___f_1541_);
lean_closure_set(v___f_1563_, 2, v___f_1562_);
lean_closure_set(v___f_1563_, 3, v_a_1542_);
v___f_1564_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__10___boxed), 5, 3);
lean_closure_set(v___f_1564_, 0, v_a_1559_);
lean_closure_set(v___f_1564_, 1, v___f_1543_);
lean_closure_set(v___f_1564_, 2, v___f_1544_);
v___x_1565_ = lean_unsigned_to_nat(0u);
v___x_1566_ = 0;
lean_inc_ref(v_a_1547_);
v___x_1567_ = lean_apply_4(v_inst_1545_, v_xs_1546_, v___f_1563_, v_a_1547_, lean_box(0));
v___x_1568_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1565_, v___x_1566_, v___x_1567_, v___f_1564_);
return v___x_1568_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__11___boxed(lean_object* v_prio_1569_, lean_object* v___f_1570_, lean_object* v_a_1571_, lean_object* v___f_1572_, lean_object* v___f_1573_, lean_object* v_inst_1574_, lean_object* v_xs_1575_, lean_object* v_a_1576_, lean_object* v_x_1577_, lean_object* v___y_1578_){
_start:
{
lean_object* v_res_1579_; 
v_res_1579_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__11(v_prio_1569_, v___f_1570_, v_a_1571_, v___f_1572_, v___f_1573_, v_inst_1574_, v_xs_1575_, v_a_1576_, v_x_1577_);
lean_dec_ref(v_a_1576_);
return v_res_1579_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__12(lean_object* v_prio_1580_, lean_object* v___f_1581_, lean_object* v___f_1582_, lean_object* v_inst_1583_, lean_object* v_xs_1584_, lean_object* v_a_1585_, lean_object* v_x_1586_){
_start:
{
if (lean_obj_tag(v_x_1586_) == 0)
{
lean_object* v_a_1588_; lean_object* v___x_1590_; uint8_t v_isShared_1591_; uint8_t v_isSharedCheck_1596_; 
lean_dec(v_xs_1584_);
lean_dec_ref(v_inst_1583_);
lean_dec_ref(v___f_1582_);
lean_dec_ref(v___f_1581_);
lean_dec(v_prio_1580_);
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
lean_object* v_a_1597_; lean_object* v___x_1599_; uint8_t v_isShared_1600_; uint8_t v_isSharedCheck_1611_; 
v_a_1597_ = lean_ctor_get(v_x_1586_, 0);
v_isSharedCheck_1611_ = !lean_is_exclusive(v_x_1586_);
if (v_isSharedCheck_1611_ == 0)
{
v___x_1599_ = v_x_1586_;
v_isShared_1600_ = v_isSharedCheck_1611_;
goto v_resetjp_1598_;
}
else
{
lean_inc(v_a_1597_);
lean_dec(v_x_1586_);
v___x_1599_ = lean_box(0);
v_isShared_1600_ = v_isSharedCheck_1611_;
goto v_resetjp_1598_;
}
v_resetjp_1598_:
{
lean_object* v___f_1601_; lean_object* v___f_1602_; lean_object* v___x_1603_; uint8_t v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1607_; 
lean_inc(v_a_1597_);
v___f_1601_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__2___boxed), 3, 1);
lean_closure_set(v___f_1601_, 0, v_a_1597_);
lean_inc_ref(v_a_1585_);
v___f_1602_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__11___boxed), 10, 8);
lean_closure_set(v___f_1602_, 0, v_prio_1580_);
lean_closure_set(v___f_1602_, 1, v___f_1581_);
lean_closure_set(v___f_1602_, 2, v_a_1597_);
lean_closure_set(v___f_1602_, 3, v___f_1582_);
lean_closure_set(v___f_1602_, 4, v___f_1601_);
lean_closure_set(v___f_1602_, 5, v_inst_1583_);
lean_closure_set(v___f_1602_, 6, v_xs_1584_);
lean_closure_set(v___f_1602_, 7, v_a_1585_);
v___x_1603_ = lean_unsigned_to_nat(0u);
v___x_1604_ = 0;
v___x_1605_ = lean_io_promise_new();
if (v_isShared_1600_ == 0)
{
lean_ctor_set(v___x_1599_, 0, v___x_1605_);
v___x_1607_ = v___x_1599_;
goto v_reusejp_1606_;
}
else
{
lean_object* v_reuseFailAlloc_1610_; 
v_reuseFailAlloc_1610_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1610_, 0, v___x_1605_);
v___x_1607_ = v_reuseFailAlloc_1610_;
goto v_reusejp_1606_;
}
v_reusejp_1606_:
{
lean_object* v___x_1608_; lean_object* v___x_1609_; 
v___x_1608_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1608_, 0, v___x_1607_);
v___x_1609_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1603_, v___x_1604_, v___x_1608_, v___f_1602_);
return v___x_1609_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__12___boxed(lean_object* v_prio_1612_, lean_object* v___f_1613_, lean_object* v___f_1614_, lean_object* v_inst_1615_, lean_object* v_xs_1616_, lean_object* v_a_1617_, lean_object* v_x_1618_, lean_object* v___y_1619_){
_start:
{
lean_object* v_res_1620_; 
v_res_1620_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__12(v_prio_1612_, v___f_1613_, v___f_1614_, v_inst_1615_, v_xs_1616_, v_a_1617_, v_x_1618_);
lean_dec_ref(v_a_1617_);
return v_res_1620_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__13(lean_object* v___f_1621_, lean_object* v_x_1622_){
_start:
{
if (lean_obj_tag(v_x_1622_) == 0)
{
lean_object* v_a_1624_; lean_object* v___x_1626_; uint8_t v_isShared_1627_; uint8_t v_isSharedCheck_1632_; 
lean_dec_ref(v___f_1621_);
v_a_1624_ = lean_ctor_get(v_x_1622_, 0);
v_isSharedCheck_1632_ = !lean_is_exclusive(v_x_1622_);
if (v_isSharedCheck_1632_ == 0)
{
v___x_1626_ = v_x_1622_;
v_isShared_1627_ = v_isSharedCheck_1632_;
goto v_resetjp_1625_;
}
else
{
lean_inc(v_a_1624_);
lean_dec(v_x_1622_);
v___x_1626_ = lean_box(0);
v_isShared_1627_ = v_isSharedCheck_1632_;
goto v_resetjp_1625_;
}
v_resetjp_1625_:
{
lean_object* v___x_1629_; 
if (v_isShared_1627_ == 0)
{
v___x_1629_ = v___x_1626_;
goto v_reusejp_1628_;
}
else
{
lean_object* v_reuseFailAlloc_1631_; 
v_reuseFailAlloc_1631_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1631_, 0, v_a_1624_);
v___x_1629_ = v_reuseFailAlloc_1631_;
goto v_reusejp_1628_;
}
v_reusejp_1628_:
{
lean_object* v___x_1630_; 
v___x_1630_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1630_, 0, v___x_1629_);
return v___x_1630_;
}
}
}
else
{
lean_object* v_a_1633_; lean_object* v___x_1635_; uint8_t v_isShared_1636_; uint8_t v_isSharedCheck_1645_; 
v_a_1633_ = lean_ctor_get(v_x_1622_, 0);
v_isSharedCheck_1645_ = !lean_is_exclusive(v_x_1622_);
if (v_isSharedCheck_1645_ == 0)
{
v___x_1635_ = v_x_1622_;
v_isShared_1636_ = v_isSharedCheck_1645_;
goto v_resetjp_1634_;
}
else
{
lean_inc(v_a_1633_);
lean_dec(v_x_1622_);
v___x_1635_ = lean_box(0);
v_isShared_1636_ = v_isSharedCheck_1645_;
goto v_resetjp_1634_;
}
v_resetjp_1634_:
{
lean_object* v___x_1637_; uint8_t v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1641_; 
v___x_1637_ = lean_unsigned_to_nat(0u);
v___x_1638_ = 0;
v___x_1639_ = l_Std_CancellationContext_fork(v_a_1633_);
if (v_isShared_1636_ == 0)
{
lean_ctor_set(v___x_1635_, 0, v___x_1639_);
v___x_1641_ = v___x_1635_;
goto v_reusejp_1640_;
}
else
{
lean_object* v_reuseFailAlloc_1644_; 
v_reuseFailAlloc_1644_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1644_, 0, v___x_1639_);
v___x_1641_ = v_reuseFailAlloc_1644_;
goto v_reusejp_1640_;
}
v_reusejp_1640_:
{
lean_object* v___x_1642_; lean_object* v___x_1643_; 
v___x_1642_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1642_, 0, v___x_1641_);
v___x_1643_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1637_, v___x_1638_, v___x_1642_, v___f_1621_);
return v___x_1643_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__13___boxed(lean_object* v___f_1646_, lean_object* v_x_1647_, lean_object* v___y_1648_){
_start:
{
lean_object* v_res_1649_; 
v_res_1649_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__13(v___f_1646_, v_x_1647_);
return v_res_1649_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg(lean_object* v_inst_1651_, lean_object* v_xs_1652_, lean_object* v_prio_1653_, lean_object* v_a_1654_){
_start:
{
lean_object* v___f_1656_; lean_object* v___f_1657_; lean_object* v___f_1658_; lean_object* v___f_1659_; lean_object* v___x_1660_; uint8_t v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; 
v___f_1656_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_1657_ = ((lean_object*)(l_Std_Async_ContextAsync_raceAll___redArg___closed__0));
lean_inc_ref_n(v_a_1654_, 2);
v___f_1658_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__12___boxed), 8, 6);
lean_closure_set(v___f_1658_, 0, v_prio_1653_);
lean_closure_set(v___f_1658_, 1, v___f_1656_);
lean_closure_set(v___f_1658_, 2, v___f_1657_);
lean_closure_set(v___f_1658_, 3, v_inst_1651_);
lean_closure_set(v___f_1658_, 4, v_xs_1652_);
lean_closure_set(v___f_1658_, 5, v_a_1654_);
v___f_1659_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__13___boxed), 3, 1);
lean_closure_set(v___f_1659_, 0, v___f_1658_);
v___x_1660_ = lean_unsigned_to_nat(0u);
v___x_1661_ = 0;
v___x_1662_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1662_, 0, v_a_1654_);
v___x_1663_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1663_, 0, v___x_1662_);
v___x_1664_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1660_, v___x_1661_, v___x_1663_, v___f_1659_);
return v___x_1664_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___boxed(lean_object* v_inst_1665_, lean_object* v_xs_1666_, lean_object* v_prio_1667_, lean_object* v_a_1668_, lean_object* v_a_1669_){
_start:
{
lean_object* v_res_1670_; 
v_res_1670_ = l_Std_Async_ContextAsync_raceAll___redArg(v_inst_1665_, v_xs_1666_, v_prio_1667_, v_a_1668_);
lean_dec_ref(v_a_1668_);
return v_res_1670_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll(lean_object* v_c_1671_, lean_object* v_00_u03b1_1672_, lean_object* v_inst_1673_, lean_object* v_xs_1674_, lean_object* v_prio_1675_, lean_object* v_a_1676_){
_start:
{
lean_object* v___x_1678_; 
v___x_1678_ = l_Std_Async_ContextAsync_raceAll___redArg(v_inst_1673_, v_xs_1674_, v_prio_1675_, v_a_1676_);
return v___x_1678_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___boxed(lean_object* v_c_1679_, lean_object* v_00_u03b1_1680_, lean_object* v_inst_1681_, lean_object* v_xs_1682_, lean_object* v_prio_1683_, lean_object* v_a_1684_, lean_object* v_a_1685_){
_start:
{
lean_object* v_res_1686_; 
v_res_1686_ = l_Std_Async_ContextAsync_raceAll(v_c_1679_, v_00_u03b1_1680_, v_inst_1681_, v_xs_1682_, v_prio_1683_, v_a_1684_);
lean_dec_ref(v_a_1684_);
return v_res_1686_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg___lam__3(lean_object* v___f_1687_, lean_object* v___x_1688_, lean_object* v___f_1689_){
_start:
{
lean_object* v___x_1691_; lean_object* v___x_1692_; uint8_t v___x_1693_; lean_object* v___x_1694_; lean_object* v___y_1696_; 
v___x_1691_ = lean_alloc_closure((void*)(l_Except_map), 5, 4);
lean_closure_set(v___x_1691_, 0, lean_box(0));
lean_closure_set(v___x_1691_, 1, lean_box(0));
lean_closure_set(v___x_1691_, 2, lean_box(0));
lean_closure_set(v___x_1691_, 3, v___f_1687_);
v___x_1692_ = lean_unsigned_to_nat(0u);
v___x_1693_ = 0;
v___x_1694_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___x_1688_, v___f_1689_, v___x_1692_, v___x_1693_);
if (lean_obj_tag(v___x_1694_) == 0)
{
lean_object* v_a_1698_; 
lean_dec_ref(v___x_1691_);
v_a_1698_ = lean_ctor_get(v___x_1694_, 0);
lean_inc(v_a_1698_);
lean_dec_ref_known(v___x_1694_, 1);
if (lean_obj_tag(v_a_1698_) == 0)
{
lean_object* v_a_1699_; lean_object* v___x_1701_; uint8_t v_isShared_1702_; uint8_t v_isSharedCheck_1706_; 
v_a_1699_ = lean_ctor_get(v_a_1698_, 0);
v_isSharedCheck_1706_ = !lean_is_exclusive(v_a_1698_);
if (v_isSharedCheck_1706_ == 0)
{
v___x_1701_ = v_a_1698_;
v_isShared_1702_ = v_isSharedCheck_1706_;
goto v_resetjp_1700_;
}
else
{
lean_inc(v_a_1699_);
lean_dec(v_a_1698_);
v___x_1701_ = lean_box(0);
v_isShared_1702_ = v_isSharedCheck_1706_;
goto v_resetjp_1700_;
}
v_resetjp_1700_:
{
lean_object* v___x_1704_; 
if (v_isShared_1702_ == 0)
{
v___x_1704_ = v___x_1701_;
goto v_reusejp_1703_;
}
else
{
lean_object* v_reuseFailAlloc_1705_; 
v_reuseFailAlloc_1705_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1705_, 0, v_a_1699_);
v___x_1704_ = v_reuseFailAlloc_1705_;
goto v_reusejp_1703_;
}
v_reusejp_1703_:
{
v___y_1696_ = v___x_1704_;
goto v___jp_1695_;
}
}
}
else
{
lean_object* v_a_1707_; lean_object* v___x_1709_; uint8_t v_isShared_1710_; uint8_t v_isSharedCheck_1715_; 
v_a_1707_ = lean_ctor_get(v_a_1698_, 0);
v_isSharedCheck_1715_ = !lean_is_exclusive(v_a_1698_);
if (v_isSharedCheck_1715_ == 0)
{
v___x_1709_ = v_a_1698_;
v_isShared_1710_ = v_isSharedCheck_1715_;
goto v_resetjp_1708_;
}
else
{
lean_inc(v_a_1707_);
lean_dec(v_a_1698_);
v___x_1709_ = lean_box(0);
v_isShared_1710_ = v_isSharedCheck_1715_;
goto v_resetjp_1708_;
}
v_resetjp_1708_:
{
lean_object* v_fst_1711_; lean_object* v___x_1713_; 
v_fst_1711_ = lean_ctor_get(v_a_1707_, 0);
lean_inc(v_fst_1711_);
lean_dec(v_a_1707_);
if (v_isShared_1710_ == 0)
{
lean_ctor_set(v___x_1709_, 0, v_fst_1711_);
v___x_1713_ = v___x_1709_;
goto v_reusejp_1712_;
}
else
{
lean_object* v_reuseFailAlloc_1714_; 
v_reuseFailAlloc_1714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1714_, 0, v_fst_1711_);
v___x_1713_ = v_reuseFailAlloc_1714_;
goto v_reusejp_1712_;
}
v_reusejp_1712_:
{
v___y_1696_ = v___x_1713_;
goto v___jp_1695_;
}
}
}
}
else
{
lean_object* v_a_1716_; lean_object* v___x_1718_; uint8_t v_isShared_1719_; uint8_t v_isSharedCheck_1724_; 
v_a_1716_ = lean_ctor_get(v___x_1694_, 0);
v_isSharedCheck_1724_ = !lean_is_exclusive(v___x_1694_);
if (v_isSharedCheck_1724_ == 0)
{
v___x_1718_ = v___x_1694_;
v_isShared_1719_ = v_isSharedCheck_1724_;
goto v_resetjp_1717_;
}
else
{
lean_inc(v_a_1716_);
lean_dec(v___x_1694_);
v___x_1718_ = lean_box(0);
v_isShared_1719_ = v_isSharedCheck_1724_;
goto v_resetjp_1717_;
}
v_resetjp_1717_:
{
lean_object* v___x_1720_; lean_object* v___x_1722_; 
v___x_1720_ = lean_task_map(v___x_1691_, v_a_1716_, v___x_1692_, v___x_1693_);
if (v_isShared_1719_ == 0)
{
lean_ctor_set(v___x_1718_, 0, v___x_1720_);
v___x_1722_ = v___x_1718_;
goto v_reusejp_1721_;
}
else
{
lean_object* v_reuseFailAlloc_1723_; 
v_reuseFailAlloc_1723_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1723_, 0, v___x_1720_);
v___x_1722_ = v_reuseFailAlloc_1723_;
goto v_reusejp_1721_;
}
v_reusejp_1721_:
{
return v___x_1722_;
}
}
}
v___jp_1695_:
{
lean_object* v___x_1697_; 
v___x_1697_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1697_, 0, v___y_1696_);
return v___x_1697_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg___lam__3___boxed(lean_object* v___f_1725_, lean_object* v___x_1726_, lean_object* v___f_1727_, lean_object* v___y_1728_){
_start:
{
lean_object* v_res_1729_; 
v_res_1729_ = l_Std_Async_ContextAsync_async___redArg___lam__3(v___f_1725_, v___x_1726_, v___f_1727_);
return v_res_1729_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg___lam__0(lean_object* v_x_1730_, lean_object* v___f_1731_, lean_object* v_prio_1732_, lean_object* v___f_1733_, lean_object* v_x_1734_){
_start:
{
if (lean_obj_tag(v_x_1734_) == 0)
{
lean_object* v_a_1736_; lean_object* v___x_1738_; uint8_t v_isShared_1739_; uint8_t v_isSharedCheck_1744_; 
lean_dec_ref(v___f_1733_);
lean_dec(v_prio_1732_);
lean_dec(v___f_1731_);
lean_dec_ref(v_x_1730_);
v_a_1736_ = lean_ctor_get(v_x_1734_, 0);
v_isSharedCheck_1744_ = !lean_is_exclusive(v_x_1734_);
if (v_isSharedCheck_1744_ == 0)
{
v___x_1738_ = v_x_1734_;
v_isShared_1739_ = v_isSharedCheck_1744_;
goto v_resetjp_1737_;
}
else
{
lean_inc(v_a_1736_);
lean_dec(v_x_1734_);
v___x_1738_ = lean_box(0);
v_isShared_1739_ = v_isSharedCheck_1744_;
goto v_resetjp_1737_;
}
v_resetjp_1737_:
{
lean_object* v___x_1741_; 
if (v_isShared_1739_ == 0)
{
v___x_1741_ = v___x_1738_;
goto v_reusejp_1740_;
}
else
{
lean_object* v_reuseFailAlloc_1743_; 
v_reuseFailAlloc_1743_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1743_, 0, v_a_1736_);
v___x_1741_ = v_reuseFailAlloc_1743_;
goto v_reusejp_1740_;
}
v_reusejp_1740_:
{
lean_object* v___x_1742_; 
v___x_1742_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1742_, 0, v___x_1741_);
return v___x_1742_;
}
}
}
else
{
lean_object* v_a_1745_; lean_object* v___x_1747_; uint8_t v_isShared_1748_; uint8_t v_isSharedCheck_1762_; 
v_a_1745_ = lean_ctor_get(v_x_1734_, 0);
v_isSharedCheck_1762_ = !lean_is_exclusive(v_x_1734_);
if (v_isSharedCheck_1762_ == 0)
{
v___x_1747_ = v_x_1734_;
v_isShared_1748_ = v_isSharedCheck_1762_;
goto v_resetjp_1746_;
}
else
{
lean_inc(v_a_1745_);
lean_dec(v_x_1734_);
v___x_1747_ = lean_box(0);
v_isShared_1748_ = v_isSharedCheck_1762_;
goto v_resetjp_1746_;
}
v_resetjp_1746_:
{
lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___f_1751_; lean_object* v___f_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; lean_object* v___x_1755_; uint8_t v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1759_; 
lean_inc(v_a_1745_);
v___x_1749_ = lean_apply_1(v_x_1730_, v_a_1745_);
v___x_1750_ = lean_box(2);
v___f_1751_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_run___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1751_, 0, v_a_1745_);
lean_closure_set(v___f_1751_, 1, v___x_1750_);
v___f_1752_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_async___redArg___lam__3___boxed), 4, 3);
lean_closure_set(v___f_1752_, 0, v___f_1731_);
lean_closure_set(v___f_1752_, 1, v___x_1749_);
lean_closure_set(v___f_1752_, 2, v___f_1751_);
v___x_1753_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1753_, 0, lean_box(0));
lean_closure_set(v___x_1753_, 1, v___f_1752_);
v___x_1754_ = lean_io_as_task(v___x_1753_, v_prio_1732_);
v___x_1755_ = lean_unsigned_to_nat(0u);
v___x_1756_ = 1;
v___x_1757_ = lean_task_bind(v___x_1754_, v___f_1733_, v___x_1755_, v___x_1756_);
if (v_isShared_1748_ == 0)
{
lean_ctor_set(v___x_1747_, 0, v___x_1757_);
v___x_1759_ = v___x_1747_;
goto v_reusejp_1758_;
}
else
{
lean_object* v_reuseFailAlloc_1761_; 
v_reuseFailAlloc_1761_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1761_, 0, v___x_1757_);
v___x_1759_ = v_reuseFailAlloc_1761_;
goto v_reusejp_1758_;
}
v_reusejp_1758_:
{
lean_object* v___x_1760_; 
v___x_1760_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1760_, 0, v___x_1759_);
return v___x_1760_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg___lam__0___boxed(lean_object* v_x_1763_, lean_object* v___f_1764_, lean_object* v_prio_1765_, lean_object* v___f_1766_, lean_object* v_x_1767_, lean_object* v___y_1768_){
_start:
{
lean_object* v_res_1769_; 
v_res_1769_ = l_Std_Async_ContextAsync_async___redArg___lam__0(v_x_1763_, v___f_1764_, v_prio_1765_, v___f_1766_, v_x_1767_);
return v_res_1769_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg(lean_object* v_x_1770_, lean_object* v_prio_1771_, lean_object* v_ctx_1772_){
_start:
{
lean_object* v___f_1774_; lean_object* v___f_1775_; lean_object* v___f_1776_; lean_object* v___x_1777_; uint8_t v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; 
v___f_1774_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___f_1775_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_1776_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_async___redArg___lam__0___boxed), 6, 4);
lean_closure_set(v___f_1776_, 0, v_x_1770_);
lean_closure_set(v___f_1776_, 1, v___f_1774_);
lean_closure_set(v___f_1776_, 2, v_prio_1771_);
lean_closure_set(v___f_1776_, 3, v___f_1775_);
v___x_1777_ = lean_unsigned_to_nat(0u);
v___x_1778_ = 0;
lean_inc_ref(v_ctx_1772_);
v___x_1779_ = l_Std_CancellationContext_fork(v_ctx_1772_);
v___x_1780_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1780_, 0, v___x_1779_);
v___x_1781_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1781_, 0, v___x_1780_);
v___x_1782_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1777_, v___x_1778_, v___x_1781_, v___f_1776_);
return v___x_1782_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg___boxed(lean_object* v_x_1783_, lean_object* v_prio_1784_, lean_object* v_ctx_1785_, lean_object* v_a_1786_){
_start:
{
lean_object* v_res_1787_; 
v_res_1787_ = l_Std_Async_ContextAsync_async___redArg(v_x_1783_, v_prio_1784_, v_ctx_1785_);
lean_dec_ref(v_ctx_1785_);
return v_res_1787_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async(lean_object* v_00_u03b1_1788_, lean_object* v_x_1789_, lean_object* v_prio_1790_, lean_object* v_ctx_1791_){
_start:
{
lean_object* v___f_1793_; lean_object* v___f_1794_; lean_object* v___f_1795_; lean_object* v___x_1796_; uint8_t v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; 
v___f_1793_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___f_1794_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_1795_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_async___redArg___lam__0___boxed), 6, 4);
lean_closure_set(v___f_1795_, 0, v_x_1789_);
lean_closure_set(v___f_1795_, 1, v___f_1793_);
lean_closure_set(v___f_1795_, 2, v_prio_1790_);
lean_closure_set(v___f_1795_, 3, v___f_1794_);
v___x_1796_ = lean_unsigned_to_nat(0u);
v___x_1797_ = 0;
lean_inc_ref(v_ctx_1791_);
v___x_1798_ = l_Std_CancellationContext_fork(v_ctx_1791_);
v___x_1799_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1799_, 0, v___x_1798_);
v___x_1800_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1800_, 0, v___x_1799_);
v___x_1801_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1796_, v___x_1797_, v___x_1800_, v___f_1795_);
return v___x_1801_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___boxed(lean_object* v_00_u03b1_1802_, lean_object* v_x_1803_, lean_object* v_prio_1804_, lean_object* v_ctx_1805_, lean_object* v_a_1806_){
_start:
{
lean_object* v_res_1807_; 
v_res_1807_ = l_Std_Async_ContextAsync_async(v_00_u03b1_1802_, v_x_1803_, v_prio_1804_, v_ctx_1805_);
lean_dec_ref(v_ctx_1805_);
return v_res_1807_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadAsyncAsyncTask___lam__5(lean_object* v___f_1808_, lean_object* v___f_1809_, lean_object* v_00_u03b1_1810_, lean_object* v_x_1811_, lean_object* v_prio_1812_, lean_object* v___y_1813_){
_start:
{
lean_object* v___f_1815_; lean_object* v___x_1816_; uint8_t v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; 
v___f_1815_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_async___redArg___lam__0___boxed), 6, 4);
lean_closure_set(v___f_1815_, 0, v_x_1811_);
lean_closure_set(v___f_1815_, 1, v___f_1808_);
lean_closure_set(v___f_1815_, 2, v_prio_1812_);
lean_closure_set(v___f_1815_, 3, v___f_1809_);
v___x_1816_ = lean_unsigned_to_nat(0u);
v___x_1817_ = 0;
lean_inc_ref(v___y_1813_);
v___x_1818_ = l_Std_CancellationContext_fork(v___y_1813_);
v___x_1819_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1819_, 0, v___x_1818_);
v___x_1820_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1820_, 0, v___x_1819_);
v___x_1821_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1816_, v___x_1817_, v___x_1820_, v___f_1815_);
return v___x_1821_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadAsyncAsyncTask___lam__5___boxed(lean_object* v___f_1822_, lean_object* v___f_1823_, lean_object* v_00_u03b1_1824_, lean_object* v_x_1825_, lean_object* v_prio_1826_, lean_object* v___y_1827_, lean_object* v___y_1828_){
_start:
{
lean_object* v_res_1829_; 
v_res_1829_ = l_Std_Async_ContextAsync_instMonadAsyncAsyncTask___lam__5(v___f_1822_, v___f_1823_, v_00_u03b1_1824_, v_x_1825_, v_prio_1826_, v___y_1827_);
lean_dec_ref(v___y_1827_);
return v_res_1829_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instFunctor___lam__0(lean_object* v_00_u03b1_1834_, lean_object* v_00_u03b2_1835_, lean_object* v_f_1836_, lean_object* v_x_1837_, lean_object* v_ctx_1838_){
_start:
{
lean_object* v___x_1840_; lean_object* v___x_1841_; uint8_t v___x_1842_; lean_object* v___x_1843_; lean_object* v___y_1845_; 
lean_inc(v_f_1836_);
v___x_1840_ = lean_alloc_closure((void*)(l_Except_map), 5, 4);
lean_closure_set(v___x_1840_, 0, lean_box(0));
lean_closure_set(v___x_1840_, 1, lean_box(0));
lean_closure_set(v___x_1840_, 2, lean_box(0));
lean_closure_set(v___x_1840_, 3, v_f_1836_);
v___x_1841_ = lean_unsigned_to_nat(0u);
v___x_1842_ = 0;
v___x_1843_ = lean_apply_2(v_x_1837_, v_ctx_1838_, lean_box(0));
if (lean_obj_tag(v___x_1843_) == 0)
{
lean_object* v_a_1847_; 
lean_dec_ref(v___x_1840_);
v_a_1847_ = lean_ctor_get(v___x_1843_, 0);
lean_inc(v_a_1847_);
lean_dec_ref_known(v___x_1843_, 1);
if (lean_obj_tag(v_a_1847_) == 0)
{
lean_object* v_a_1848_; lean_object* v___x_1850_; uint8_t v_isShared_1851_; uint8_t v_isSharedCheck_1855_; 
lean_dec(v_f_1836_);
v_a_1848_ = lean_ctor_get(v_a_1847_, 0);
v_isSharedCheck_1855_ = !lean_is_exclusive(v_a_1847_);
if (v_isSharedCheck_1855_ == 0)
{
v___x_1850_ = v_a_1847_;
v_isShared_1851_ = v_isSharedCheck_1855_;
goto v_resetjp_1849_;
}
else
{
lean_inc(v_a_1848_);
lean_dec(v_a_1847_);
v___x_1850_ = lean_box(0);
v_isShared_1851_ = v_isSharedCheck_1855_;
goto v_resetjp_1849_;
}
v_resetjp_1849_:
{
lean_object* v___x_1853_; 
if (v_isShared_1851_ == 0)
{
v___x_1853_ = v___x_1850_;
goto v_reusejp_1852_;
}
else
{
lean_object* v_reuseFailAlloc_1854_; 
v_reuseFailAlloc_1854_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1854_, 0, v_a_1848_);
v___x_1853_ = v_reuseFailAlloc_1854_;
goto v_reusejp_1852_;
}
v_reusejp_1852_:
{
v___y_1845_ = v___x_1853_;
goto v___jp_1844_;
}
}
}
else
{
lean_object* v_a_1856_; lean_object* v___x_1858_; uint8_t v_isShared_1859_; uint8_t v_isSharedCheck_1864_; 
v_a_1856_ = lean_ctor_get(v_a_1847_, 0);
v_isSharedCheck_1864_ = !lean_is_exclusive(v_a_1847_);
if (v_isSharedCheck_1864_ == 0)
{
v___x_1858_ = v_a_1847_;
v_isShared_1859_ = v_isSharedCheck_1864_;
goto v_resetjp_1857_;
}
else
{
lean_inc(v_a_1856_);
lean_dec(v_a_1847_);
v___x_1858_ = lean_box(0);
v_isShared_1859_ = v_isSharedCheck_1864_;
goto v_resetjp_1857_;
}
v_resetjp_1857_:
{
lean_object* v___x_1860_; lean_object* v___x_1862_; 
v___x_1860_ = lean_apply_1(v_f_1836_, v_a_1856_);
if (v_isShared_1859_ == 0)
{
lean_ctor_set(v___x_1858_, 0, v___x_1860_);
v___x_1862_ = v___x_1858_;
goto v_reusejp_1861_;
}
else
{
lean_object* v_reuseFailAlloc_1863_; 
v_reuseFailAlloc_1863_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1863_, 0, v___x_1860_);
v___x_1862_ = v_reuseFailAlloc_1863_;
goto v_reusejp_1861_;
}
v_reusejp_1861_:
{
v___y_1845_ = v___x_1862_;
goto v___jp_1844_;
}
}
}
}
else
{
lean_object* v_a_1865_; lean_object* v___x_1867_; uint8_t v_isShared_1868_; uint8_t v_isSharedCheck_1873_; 
lean_dec(v_f_1836_);
v_a_1865_ = lean_ctor_get(v___x_1843_, 0);
v_isSharedCheck_1873_ = !lean_is_exclusive(v___x_1843_);
if (v_isSharedCheck_1873_ == 0)
{
v___x_1867_ = v___x_1843_;
v_isShared_1868_ = v_isSharedCheck_1873_;
goto v_resetjp_1866_;
}
else
{
lean_inc(v_a_1865_);
lean_dec(v___x_1843_);
v___x_1867_ = lean_box(0);
v_isShared_1868_ = v_isSharedCheck_1873_;
goto v_resetjp_1866_;
}
v_resetjp_1866_:
{
lean_object* v___x_1869_; lean_object* v___x_1871_; 
v___x_1869_ = lean_task_map(v___x_1840_, v_a_1865_, v___x_1841_, v___x_1842_);
if (v_isShared_1868_ == 0)
{
lean_ctor_set(v___x_1867_, 0, v___x_1869_);
v___x_1871_ = v___x_1867_;
goto v_reusejp_1870_;
}
else
{
lean_object* v_reuseFailAlloc_1872_; 
v_reuseFailAlloc_1872_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1872_, 0, v___x_1869_);
v___x_1871_ = v_reuseFailAlloc_1872_;
goto v_reusejp_1870_;
}
v_reusejp_1870_:
{
return v___x_1871_;
}
}
}
v___jp_1844_:
{
lean_object* v___x_1846_; 
v___x_1846_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1846_, 0, v___y_1845_);
return v___x_1846_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instFunctor___lam__0___boxed(lean_object* v_00_u03b1_1874_, lean_object* v_00_u03b2_1875_, lean_object* v_f_1876_, lean_object* v_x_1877_, lean_object* v_ctx_1878_, lean_object* v___y_1879_){
_start:
{
lean_object* v_res_1880_; 
v_res_1880_ = l_Std_Async_ContextAsync_instFunctor___lam__0(v_00_u03b1_1874_, v_00_u03b2_1875_, v_f_1876_, v_x_1877_, v_ctx_1878_);
return v_res_1880_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instFunctor___lam__1(lean_object* v___f_1881_, lean_object* v_00_u03b1_1882_, lean_object* v_00_u03b2_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_){
_start:
{
lean_object* v___x_1888_; lean_object* v___x_1889_; 
v___x_1888_ = lean_alloc_closure((void*)(l_Function_const___boxed), 4, 3);
lean_closure_set(v___x_1888_, 0, lean_box(0));
lean_closure_set(v___x_1888_, 1, lean_box(0));
lean_closure_set(v___x_1888_, 2, v___y_1884_);
lean_inc_ref(v___y_1886_);
v___x_1889_ = lean_apply_6(v___f_1881_, lean_box(0), lean_box(0), v___x_1888_, v___y_1885_, v___y_1886_, lean_box(0));
return v___x_1889_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instFunctor___lam__1___boxed(lean_object* v___f_1890_, lean_object* v_00_u03b1_1891_, lean_object* v_00_u03b2_1892_, lean_object* v___y_1893_, lean_object* v___y_1894_, lean_object* v___y_1895_, lean_object* v___y_1896_){
_start:
{
lean_object* v_res_1897_; 
v_res_1897_ = l_Std_Async_ContextAsync_instFunctor___lam__1(v___f_1890_, v_00_u03b1_1891_, v_00_u03b2_1892_, v___y_1893_, v___y_1894_, v___y_1895_);
lean_dec_ref(v___y_1895_);
return v_res_1897_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__0(lean_object* v_00_u03b1_1905_, lean_object* v_a_1906_, lean_object* v_x_1907_){
_start:
{
lean_object* v___x_1909_; lean_object* v___x_1910_; 
v___x_1909_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1909_, 0, v_a_1906_);
v___x_1910_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1910_, 0, v___x_1909_);
return v___x_1910_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__0___boxed(lean_object* v_00_u03b1_1911_, lean_object* v_a_1912_, lean_object* v_x_1913_, lean_object* v___y_1914_){
_start:
{
lean_object* v_res_1915_; 
v_res_1915_ = l_Std_Async_ContextAsync_instMonad___lam__0(v_00_u03b1_1911_, v_a_1912_, v_x_1913_);
lean_dec_ref(v_x_1913_);
return v_res_1915_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__1(lean_object* v_f_1916_, lean_object* v_ctx_1917_, lean_object* v_x_1918_){
_start:
{
if (lean_obj_tag(v_x_1918_) == 0)
{
lean_object* v_a_1920_; lean_object* v___x_1922_; uint8_t v_isShared_1923_; uint8_t v_isSharedCheck_1928_; 
lean_dec_ref(v_ctx_1917_);
lean_dec_ref(v_f_1916_);
v_a_1920_ = lean_ctor_get(v_x_1918_, 0);
v_isSharedCheck_1928_ = !lean_is_exclusive(v_x_1918_);
if (v_isSharedCheck_1928_ == 0)
{
v___x_1922_ = v_x_1918_;
v_isShared_1923_ = v_isSharedCheck_1928_;
goto v_resetjp_1921_;
}
else
{
lean_inc(v_a_1920_);
lean_dec(v_x_1918_);
v___x_1922_ = lean_box(0);
v_isShared_1923_ = v_isSharedCheck_1928_;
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
lean_object* v_reuseFailAlloc_1927_; 
v_reuseFailAlloc_1927_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1927_, 0, v_a_1920_);
v___x_1925_ = v_reuseFailAlloc_1927_;
goto v_reusejp_1924_;
}
v_reusejp_1924_:
{
lean_object* v___x_1926_; 
v___x_1926_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1926_, 0, v___x_1925_);
return v___x_1926_;
}
}
}
else
{
lean_object* v_a_1929_; lean_object* v___x_1930_; 
v_a_1929_ = lean_ctor_get(v_x_1918_, 0);
lean_inc(v_a_1929_);
lean_dec_ref_known(v_x_1918_, 1);
v___x_1930_ = lean_apply_3(v_f_1916_, v_a_1929_, v_ctx_1917_, lean_box(0));
return v___x_1930_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__1___boxed(lean_object* v_f_1931_, lean_object* v_ctx_1932_, lean_object* v_x_1933_, lean_object* v___y_1934_){
_start:
{
lean_object* v_res_1935_; 
v_res_1935_ = l_Std_Async_ContextAsync_instMonad___lam__1(v_f_1931_, v_ctx_1932_, v_x_1933_);
return v_res_1935_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__2(lean_object* v_00_u03b1_1936_, lean_object* v_00_u03b2_1937_, lean_object* v_x_1938_, lean_object* v_f_1939_, lean_object* v_ctx_1940_){
_start:
{
lean_object* v___f_1942_; lean_object* v___x_1943_; uint8_t v___x_1944_; lean_object* v___x_1945_; lean_object* v___x_1946_; 
lean_inc_ref(v_ctx_1940_);
v___f_1942_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instMonad___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1942_, 0, v_f_1939_);
lean_closure_set(v___f_1942_, 1, v_ctx_1940_);
v___x_1943_ = lean_unsigned_to_nat(0u);
v___x_1944_ = 0;
v___x_1945_ = lean_apply_2(v_x_1938_, v_ctx_1940_, lean_box(0));
v___x_1946_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1943_, v___x_1944_, v___x_1945_, v___f_1942_);
return v___x_1946_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__2___boxed(lean_object* v_00_u03b1_1947_, lean_object* v_00_u03b2_1948_, lean_object* v_x_1949_, lean_object* v_f_1950_, lean_object* v_ctx_1951_, lean_object* v___y_1952_){
_start:
{
lean_object* v_res_1953_; 
v_res_1953_ = l_Std_Async_ContextAsync_instMonad___lam__2(v_00_u03b1_1947_, v_00_u03b2_1948_, v_x_1949_, v_f_1950_, v_ctx_1951_);
return v_res_1953_;
}
}
static lean_object* _init_l_Std_Async_ContextAsync_instMonad(void){
_start:
{
lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v_toApplicative_1958_; lean_object* v_toSeq_1959_; lean_object* v_toSeqLeft_1960_; lean_object* v_toSeqRight_1961_; lean_object* v___f_1962_; lean_object* v___f_1963_; lean_object* v___f_1964_; lean_object* v___f_1965_; lean_object* v___f_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; 
v___x_1956_ = ((lean_object*)(l_Std_Async_ContextAsync_instFunctor));
v___x_1957_ = lean_obj_once(&l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__2, &l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__2_once, _init_l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__2);
v_toApplicative_1958_ = lean_ctor_get(v___x_1957_, 0);
v_toSeq_1959_ = lean_ctor_get(v_toApplicative_1958_, 2);
v_toSeqLeft_1960_ = lean_ctor_get(v_toApplicative_1958_, 3);
v_toSeqRight_1961_ = lean_ctor_get(v_toApplicative_1958_, 4);
v___f_1962_ = ((lean_object*)(l_Std_Async_ContextAsync_instMonad___closed__0));
v___f_1963_ = ((lean_object*)(l_Std_Async_ContextAsync_instMonad___closed__1));
lean_inc(v_toSeqRight_1961_);
v___f_1964_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1964_, 0, v_toSeqRight_1961_);
lean_inc(v_toSeqLeft_1960_);
v___f_1965_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1965_, 0, v_toSeqLeft_1960_);
lean_inc(v_toSeq_1959_);
v___f_1966_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1966_, 0, v_toSeq_1959_);
v___x_1967_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1967_, 0, v___x_1956_);
lean_ctor_set(v___x_1967_, 1, v___f_1962_);
lean_ctor_set(v___x_1967_, 2, v___f_1966_);
lean_ctor_set(v___x_1967_, 3, v___f_1965_);
lean_ctor_set(v___x_1967_, 4, v___f_1964_);
v___x_1968_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1968_, 0, v___x_1967_);
lean_ctor_set(v___x_1968_, 1, v___f_1963_);
return v___x_1968_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadLiftIO___lam__0(lean_object* v_00_u03b1_1969_, lean_object* v_x_1970_, lean_object* v_x_1971_){
_start:
{
lean_object* v_val_1974_; lean_object* v___x_1976_; 
v___x_1976_ = lean_apply_1(v_x_1970_, lean_box(0));
if (lean_obj_tag(v___x_1976_) == 0)
{
lean_object* v_a_1977_; lean_object* v___x_1979_; uint8_t v_isShared_1980_; uint8_t v_isSharedCheck_1984_; 
v_a_1977_ = lean_ctor_get(v___x_1976_, 0);
v_isSharedCheck_1984_ = !lean_is_exclusive(v___x_1976_);
if (v_isSharedCheck_1984_ == 0)
{
v___x_1979_ = v___x_1976_;
v_isShared_1980_ = v_isSharedCheck_1984_;
goto v_resetjp_1978_;
}
else
{
lean_inc(v_a_1977_);
lean_dec(v___x_1976_);
v___x_1979_ = lean_box(0);
v_isShared_1980_ = v_isSharedCheck_1984_;
goto v_resetjp_1978_;
}
v_resetjp_1978_:
{
lean_object* v___x_1982_; 
if (v_isShared_1980_ == 0)
{
lean_ctor_set_tag(v___x_1979_, 1);
v___x_1982_ = v___x_1979_;
goto v_reusejp_1981_;
}
else
{
lean_object* v_reuseFailAlloc_1983_; 
v_reuseFailAlloc_1983_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1983_, 0, v_a_1977_);
v___x_1982_ = v_reuseFailAlloc_1983_;
goto v_reusejp_1981_;
}
v_reusejp_1981_:
{
v_val_1974_ = v___x_1982_;
goto v___jp_1973_;
}
}
}
else
{
lean_object* v_a_1985_; lean_object* v___x_1987_; uint8_t v_isShared_1988_; uint8_t v_isSharedCheck_1992_; 
v_a_1985_ = lean_ctor_get(v___x_1976_, 0);
v_isSharedCheck_1992_ = !lean_is_exclusive(v___x_1976_);
if (v_isSharedCheck_1992_ == 0)
{
v___x_1987_ = v___x_1976_;
v_isShared_1988_ = v_isSharedCheck_1992_;
goto v_resetjp_1986_;
}
else
{
lean_inc(v_a_1985_);
lean_dec(v___x_1976_);
v___x_1987_ = lean_box(0);
v_isShared_1988_ = v_isSharedCheck_1992_;
goto v_resetjp_1986_;
}
v_resetjp_1986_:
{
lean_object* v___x_1990_; 
if (v_isShared_1988_ == 0)
{
lean_ctor_set_tag(v___x_1987_, 0);
v___x_1990_ = v___x_1987_;
goto v_reusejp_1989_;
}
else
{
lean_object* v_reuseFailAlloc_1991_; 
v_reuseFailAlloc_1991_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1991_, 0, v_a_1985_);
v___x_1990_ = v_reuseFailAlloc_1991_;
goto v_reusejp_1989_;
}
v_reusejp_1989_:
{
v_val_1974_ = v___x_1990_;
goto v___jp_1973_;
}
}
}
v___jp_1973_:
{
lean_object* v___x_1975_; 
v___x_1975_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1975_, 0, v_val_1974_);
return v___x_1975_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadLiftIO___lam__0___boxed(lean_object* v_00_u03b1_1993_, lean_object* v_x_1994_, lean_object* v_x_1995_, lean_object* v___y_1996_){
_start:
{
lean_object* v_res_1997_; 
v_res_1997_ = l_Std_Async_ContextAsync_instMonadLiftIO___lam__0(v_00_u03b1_1993_, v_x_1994_, v_x_1995_);
lean_dec_ref(v_x_1995_);
return v_res_1997_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadLiftBaseIO___lam__0(lean_object* v_00_u03b1_2000_, lean_object* v_x_2001_, lean_object* v_x_2002_){
_start:
{
lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2006_; 
v___x_2004_ = lean_apply_1(v_x_2001_, lean_box(0));
v___x_2005_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2005_, 0, v___x_2004_);
v___x_2006_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2006_, 0, v___x_2005_);
return v___x_2006_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadLiftBaseIO___lam__0___boxed(lean_object* v_00_u03b1_2007_, lean_object* v_x_2008_, lean_object* v_x_2009_, lean_object* v___y_2010_){
_start:
{
lean_object* v_res_2011_; 
v_res_2011_ = l_Std_Async_ContextAsync_instMonadLiftBaseIO___lam__0(v_00_u03b1_2007_, v_x_2008_, v_x_2009_);
lean_dec_ref(v_x_2009_);
return v_res_2011_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__0(lean_object* v_00_u03b1_2014_, lean_object* v_e_2015_, lean_object* v_x_2016_){
_start:
{
lean_object* v___x_2018_; lean_object* v___x_2019_; 
v___x_2018_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2018_, 0, v_e_2015_);
v___x_2019_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2019_, 0, v___x_2018_);
return v___x_2019_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__0___boxed(lean_object* v_00_u03b1_2020_, lean_object* v_e_2021_, lean_object* v_x_2022_, lean_object* v___y_2023_){
_start:
{
lean_object* v_res_2024_; 
v_res_2024_ = l_Std_Async_ContextAsync_instMonadExceptError___lam__0(v_00_u03b1_2020_, v_e_2021_, v_x_2022_);
lean_dec_ref(v_x_2022_);
return v_res_2024_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__1(lean_object* v_h_2025_, lean_object* v_ctx_2026_, lean_object* v_x_2027_){
_start:
{
if (lean_obj_tag(v_x_2027_) == 0)
{
lean_object* v_a_2029_; lean_object* v___x_2030_; 
v_a_2029_ = lean_ctor_get(v_x_2027_, 0);
lean_inc(v_a_2029_);
lean_dec_ref_known(v_x_2027_, 1);
v___x_2030_ = lean_apply_3(v_h_2025_, v_a_2029_, v_ctx_2026_, lean_box(0));
return v___x_2030_;
}
else
{
lean_object* v___x_2031_; 
lean_dec_ref(v_ctx_2026_);
lean_dec_ref(v_h_2025_);
v___x_2031_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2031_, 0, v_x_2027_);
return v___x_2031_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__1___boxed(lean_object* v_h_2032_, lean_object* v_ctx_2033_, lean_object* v_x_2034_, lean_object* v___y_2035_){
_start:
{
lean_object* v_res_2036_; 
v_res_2036_ = l_Std_Async_ContextAsync_instMonadExceptError___lam__1(v_h_2032_, v_ctx_2033_, v_x_2034_);
return v_res_2036_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__2(lean_object* v_00_u03b1_2037_, lean_object* v_x_2038_, lean_object* v_h_2039_, lean_object* v_ctx_2040_){
_start:
{
lean_object* v___f_2042_; lean_object* v___x_2043_; uint8_t v___x_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; 
lean_inc_ref(v_ctx_2040_);
v___f_2042_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instMonadExceptError___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2042_, 0, v_h_2039_);
lean_closure_set(v___f_2042_, 1, v_ctx_2040_);
v___x_2043_ = lean_unsigned_to_nat(0u);
v___x_2044_ = 0;
v___x_2045_ = lean_apply_2(v_x_2038_, v_ctx_2040_, lean_box(0));
v___x_2046_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2043_, v___x_2044_, v___x_2045_, v___f_2042_);
return v___x_2046_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__2___boxed(lean_object* v_00_u03b1_2047_, lean_object* v_x_2048_, lean_object* v_h_2049_, lean_object* v_ctx_2050_, lean_object* v___y_2051_){
_start:
{
lean_object* v_res_2052_; 
v_res_2052_ = l_Std_Async_ContextAsync_instMonadExceptError___lam__2(v_00_u03b1_2047_, v_x_2048_, v_h_2049_, v_ctx_2050_);
return v_res_2052_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadFinally___lam__0(lean_object* v_f_2059_, lean_object* v_ctx_2060_, lean_object* v_opt_2061_){
_start:
{
lean_object* v___x_2063_; 
v___x_2063_ = lean_apply_3(v_f_2059_, v_opt_2061_, v_ctx_2060_, lean_box(0));
return v___x_2063_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadFinally___lam__0___boxed(lean_object* v_f_2064_, lean_object* v_ctx_2065_, lean_object* v_opt_2066_, lean_object* v___y_2067_){
_start:
{
lean_object* v_res_2068_; 
v_res_2068_ = l_Std_Async_ContextAsync_instMonadFinally___lam__0(v_f_2064_, v_ctx_2065_, v_opt_2066_);
return v_res_2068_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadFinally___lam__1(lean_object* v_00_u03b1_2069_, lean_object* v_00_u03b2_2070_, lean_object* v_x_2071_, lean_object* v_f_2072_, lean_object* v_ctx_2073_){
_start:
{
lean_object* v___f_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; uint8_t v___x_2078_; lean_object* v___x_2079_; 
lean_inc_ref(v_ctx_2073_);
v___f_2075_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instMonadFinally___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2075_, 0, v_f_2072_);
lean_closure_set(v___f_2075_, 1, v_ctx_2073_);
v___x_2076_ = lean_apply_1(v_x_2071_, v_ctx_2073_);
v___x_2077_ = lean_unsigned_to_nat(0u);
v___x_2078_ = 0;
v___x_2079_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___x_2076_, v___f_2075_, v___x_2077_, v___x_2078_);
return v___x_2079_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadFinally___lam__1___boxed(lean_object* v_00_u03b1_2080_, lean_object* v_00_u03b2_2081_, lean_object* v_x_2082_, lean_object* v_f_2083_, lean_object* v_ctx_2084_, lean_object* v___y_2085_){
_start:
{
lean_object* v_res_2086_; 
v_res_2086_ = l_Std_Async_ContextAsync_instMonadFinally___lam__1(v_00_u03b1_2080_, v_00_u03b2_2081_, v_x_2082_, v_f_2083_, v_ctx_2084_);
return v_res_2086_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited___redArg___lam__0(lean_object* v_x_2096_){
_start:
{
lean_object* v___x_2098_; 
v___x_2098_ = ((lean_object*)(l_Std_Async_ContextAsync_instInhabited___redArg___lam__0___closed__3));
return v___x_2098_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited___redArg___lam__0___boxed(lean_object* v_x_2099_, lean_object* v___y_2100_){
_start:
{
lean_object* v_res_2101_; 
v_res_2101_ = l_Std_Async_ContextAsync_instInhabited___redArg___lam__0(v_x_2099_);
lean_dec_ref(v_x_2099_);
return v_res_2101_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited___redArg(){
_start:
{
lean_object* v___f_2104_; 
v___f_2104_ = ((lean_object*)(l_Std_Async_ContextAsync_instInhabited___redArg___closed__0));
return v___f_2104_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited___redArg___boxed(lean_object* v___dummy_2105_){
_start:
{
lean_object* v_res_2106_; 
v_res_2106_ = l_Std_Async_ContextAsync_instInhabited___redArg();
return v_res_2106_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited(lean_object* v_00_u03b1_2107_, lean_object* v_inst_2108_){
_start:
{
lean_object* v___f_2109_; 
v___f_2109_ = ((lean_object*)(l_Std_Async_ContextAsync_instInhabited___redArg___closed__0));
return v___f_2109_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited___boxed(lean_object* v_00_u03b1_2110_, lean_object* v_inst_2111_){
_start:
{
lean_object* v_res_2112_; 
v_res_2112_ = l_Std_Async_ContextAsync_instInhabited(v_00_u03b1_2110_, v_inst_2111_);
lean_dec(v_inst_2111_);
return v_res_2112_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadAwaitAsyncTask___lam__0(lean_object* v_00_u03b1_2113_, lean_object* v_t_2114_, lean_object* v_x_2115_){
_start:
{
lean_object* v___x_2117_; 
v___x_2117_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2117_, 0, v_t_2114_);
return v___x_2117_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadAwaitAsyncTask___lam__0___boxed(lean_object* v_00_u03b1_2118_, lean_object* v_t_2119_, lean_object* v_x_2120_, lean_object* v___y_2121_){
_start:
{
lean_object* v_res_2122_; 
v_res_2122_ = l_Std_Async_ContextAsync_instMonadAwaitAsyncTask___lam__0(v_00_u03b1_2118_, v_t_2119_, v_x_2120_);
lean_dec_ref(v_x_2120_);
return v_res_2122_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___redArg___lam__0(lean_object* v_f_2125_, lean_object* v_ctx_2126_, lean_object* v_u_2127_, lean_object* v_b_2128_){
_start:
{
lean_object* v___x_2130_; 
lean_inc_ref(v_ctx_2126_);
v___x_2130_ = lean_apply_4(v_f_2125_, v_u_2127_, v_b_2128_, v_ctx_2126_, lean_box(0));
return v___x_2130_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___redArg___lam__0___boxed(lean_object* v_f_2131_, lean_object* v_ctx_2132_, lean_object* v_u_2133_, lean_object* v_b_2134_, lean_object* v___y_2135_){
_start:
{
lean_object* v_res_2136_; 
v_res_2136_ = l_Std_Async_ContextAsync_forIn___redArg___lam__0(v_f_2131_, v_ctx_2132_, v_u_2133_, v_b_2134_);
lean_dec_ref(v_ctx_2132_);
return v_res_2136_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___redArg___lam__1(lean_object* v___x_2137_, lean_object* v_x_2138_){
_start:
{
lean_object* v___x_2139_; lean_object* v___x_2140_; 
v___x_2139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2139_, 0, v___x_2137_);
lean_ctor_set(v___x_2139_, 1, v___x_2137_);
v___x_2140_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2140_, 0, v___x_2139_);
return v___x_2140_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___redArg(lean_object* v_init_2143_, lean_object* v_f_2144_, lean_object* v_prio_2145_, lean_object* v_ctx_2146_){
_start:
{
lean_object* v___f_2148_; lean_object* v___x_2149_; lean_object* v___f_2150_; lean_object* v___x_2151_; 
lean_inc_ref(v_ctx_2146_);
v___f_2148_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_forIn___redArg___lam__0___boxed), 5, 2);
lean_closure_set(v___f_2148_, 0, v_f_2144_);
lean_closure_set(v___f_2148_, 1, v_ctx_2146_);
v___x_2149_ = lean_box(0);
v___f_2150_ = ((lean_object*)(l_Std_Async_ContextAsync_forIn___redArg___closed__0));
v___x_2151_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2150_, v___f_2148_, v_prio_2145_, v___x_2149_, v_init_2143_);
return v___x_2151_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___redArg___boxed(lean_object* v_init_2152_, lean_object* v_f_2153_, lean_object* v_prio_2154_, lean_object* v_ctx_2155_, lean_object* v_a_2156_){
_start:
{
lean_object* v_res_2157_; 
v_res_2157_ = l_Std_Async_ContextAsync_forIn___redArg(v_init_2152_, v_f_2153_, v_prio_2154_, v_ctx_2155_);
lean_dec_ref(v_ctx_2155_);
return v_res_2157_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn(lean_object* v_00_u03b2_2158_, lean_object* v_init_2159_, lean_object* v_f_2160_, lean_object* v_prio_2161_, lean_object* v_ctx_2162_){
_start:
{
lean_object* v___f_2164_; lean_object* v___x_2165_; lean_object* v___f_2166_; lean_object* v___x_2167_; 
lean_inc_ref(v_ctx_2162_);
v___f_2164_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_forIn___redArg___lam__0___boxed), 5, 2);
lean_closure_set(v___f_2164_, 0, v_f_2160_);
lean_closure_set(v___f_2164_, 1, v_ctx_2162_);
v___x_2165_ = lean_box(0);
v___f_2166_ = ((lean_object*)(l_Std_Async_ContextAsync_forIn___redArg___closed__0));
v___x_2167_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2166_, v___f_2164_, v_prio_2161_, v___x_2165_, v_init_2159_);
return v___x_2167_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___boxed(lean_object* v_00_u03b2_2168_, lean_object* v_init_2169_, lean_object* v_f_2170_, lean_object* v_prio_2171_, lean_object* v_ctx_2172_, lean_object* v_a_2173_){
_start:
{
lean_object* v_res_2174_; 
v_res_2174_ = l_Std_Async_ContextAsync_forIn(v_00_u03b2_2168_, v_init_2169_, v_f_2170_, v_prio_2171_, v_ctx_2172_);
lean_dec_ref(v_ctx_2172_);
return v_res_2174_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInLoopUnit___lam__0(lean_object* v_f_2175_, lean_object* v___y_2176_, lean_object* v_u_2177_, lean_object* v_b_2178_){
_start:
{
lean_object* v___x_2180_; 
lean_inc_ref(v___y_2176_);
v___x_2180_ = lean_apply_4(v_f_2175_, v_u_2177_, v_b_2178_, v___y_2176_, lean_box(0));
return v___x_2180_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInLoopUnit___lam__0___boxed(lean_object* v_f_2181_, lean_object* v___y_2182_, lean_object* v_u_2183_, lean_object* v_b_2184_, lean_object* v___y_2185_){
_start:
{
lean_object* v_res_2186_; 
v_res_2186_ = l_Std_Async_ContextAsync_instForInLoopUnit___lam__0(v_f_2181_, v___y_2182_, v_u_2183_, v_b_2184_);
lean_dec_ref(v___y_2182_);
return v_res_2186_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInLoopUnit___lam__2(lean_object* v_00_u03b2_2187_, lean_object* v_x_2188_, lean_object* v_init_2189_, lean_object* v_f_2190_, lean_object* v___y_2191_){
_start:
{
lean_object* v___f_2193_; lean_object* v___x_2194_; lean_object* v___x_2195_; lean_object* v___f_2196_; lean_object* v___x_2197_; 
lean_inc_ref(v___y_2191_);
v___f_2193_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInLoopUnit___lam__0___boxed), 5, 2);
lean_closure_set(v___f_2193_, 0, v_f_2190_);
lean_closure_set(v___f_2193_, 1, v___y_2191_);
v___x_2194_ = lean_unsigned_to_nat(0u);
v___x_2195_ = lean_box(0);
v___f_2196_ = ((lean_object*)(l_Std_Async_ContextAsync_forIn___redArg___closed__0));
v___x_2197_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2196_, v___f_2193_, v___x_2194_, v___x_2195_, v_init_2189_);
return v___x_2197_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInLoopUnit___lam__2___boxed(lean_object* v_00_u03b2_2198_, lean_object* v_x_2199_, lean_object* v_init_2200_, lean_object* v_f_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_){
_start:
{
lean_object* v_res_2204_; 
v_res_2204_ = l_Std_Async_ContextAsync_instForInLoopUnit___lam__2(v_00_u03b2_2198_, v_x_2199_, v_init_2200_, v_f_2201_, v___y_2202_);
lean_dec_ref(v___y_2202_);
return v_res_2204_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___lam__0(lean_object* v_x_2207_){
_start:
{
if (lean_obj_tag(v_x_2207_) == 0)
{
lean_object* v___x_2208_; 
v___x_2208_ = lean_box(0);
return v___x_2208_;
}
else
{
lean_object* v_head_2209_; lean_object* v_tail_2210_; lean_object* v___x_2212_; uint8_t v_isShared_2213_; uint8_t v_isSharedCheck_2218_; 
v_head_2209_ = lean_ctor_get(v_x_2207_, 0);
v_tail_2210_ = lean_ctor_get(v_x_2207_, 1);
v_isSharedCheck_2218_ = !lean_is_exclusive(v_x_2207_);
if (v_isSharedCheck_2218_ == 0)
{
v___x_2212_ = v_x_2207_;
v_isShared_2213_ = v_isSharedCheck_2218_;
goto v_resetjp_2211_;
}
else
{
lean_inc(v_tail_2210_);
lean_inc(v_head_2209_);
lean_dec(v_x_2207_);
v___x_2212_ = lean_box(0);
v_isShared_2213_ = v_isSharedCheck_2218_;
goto v_resetjp_2211_;
}
v_resetjp_2211_:
{
lean_object* v___x_2215_; 
if (v_isShared_2213_ == 0)
{
lean_ctor_set_tag(v___x_2212_, 0);
v___x_2215_ = v___x_2212_;
goto v_reusejp_2214_;
}
else
{
lean_object* v_reuseFailAlloc_2217_; 
v_reuseFailAlloc_2217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2217_, 0, v_head_2209_);
lean_ctor_set(v_reuseFailAlloc_2217_, 1, v_tail_2210_);
v___x_2215_ = v_reuseFailAlloc_2217_;
goto v_reusejp_2214_;
}
v_reusejp_2214_:
{
lean_object* v___x_2216_; 
v___x_2216_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2216_, 0, v___x_2215_);
return v___x_2216_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___lam__1(lean_object* v_f_2219_, lean_object* v_ctx_2220_, lean_object* v_a_2221_, lean_object* v_b_2222_){
_start:
{
lean_object* v___x_2224_; 
v___x_2224_ = lean_apply_4(v_f_2219_, v_a_2221_, v_b_2222_, v_ctx_2220_, lean_box(0));
return v___x_2224_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___lam__1___boxed(lean_object* v_f_2225_, lean_object* v_ctx_2226_, lean_object* v_a_2227_, lean_object* v_b_2228_, lean_object* v___y_2229_){
_start:
{
lean_object* v_res_2230_; 
v_res_2230_ = l_Std_Async_ContextAsync_instForInList___redArg___lam__1(v_f_2225_, v_ctx_2226_, v_a_2227_, v_b_2228_);
return v_res_2230_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___lam__2(lean_object* v___f_2231_, lean_object* v_00_u03b2_2232_, lean_object* v_xs_2233_, lean_object* v_init_2234_, lean_object* v_f_2235_, lean_object* v_ctx_2236_){
_start:
{
lean_object* v___f_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; 
v___f_2238_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInList___redArg___lam__1___boxed), 5, 2);
lean_closure_set(v___f_2238_, 0, v_f_2235_);
lean_closure_set(v___f_2238_, 1, v_ctx_2236_);
v___x_2239_ = lean_unsigned_to_nat(0u);
v___x_2240_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2231_, v___f_2238_, v___x_2239_, v_xs_2233_, v_init_2234_);
return v___x_2240_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___lam__2___boxed(lean_object* v___f_2241_, lean_object* v_00_u03b2_2242_, lean_object* v_xs_2243_, lean_object* v_init_2244_, lean_object* v_f_2245_, lean_object* v_ctx_2246_, lean_object* v___y_2247_){
_start:
{
lean_object* v_res_2248_; 
v_res_2248_ = l_Std_Async_ContextAsync_instForInList___redArg___lam__2(v___f_2241_, v_00_u03b2_2242_, v_xs_2243_, v_init_2244_, v_f_2245_, v_ctx_2246_);
return v_res_2248_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg(){
_start:
{
lean_object* v___f_2253_; 
v___f_2253_ = ((lean_object*)(l_Std_Async_ContextAsync_instForInList___redArg___closed__1));
return v___f_2253_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___boxed(lean_object* v___dummy_2254_){
_start:
{
lean_object* v_res_2255_; 
v_res_2255_ = l_Std_Async_ContextAsync_instForInList___redArg();
return v_res_2255_;
}
}
static lean_object* _init_l_Std_Async_ContextAsync_instForInList___closed__0(void){
_start:
{
lean_object* v___x_2256_; 
v___x_2256_ = l_Std_Async_ContextAsync_instForInList___redArg();
return v___x_2256_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList(lean_object* v_00_u03b1_2257_){
_start:
{
lean_object* v___x_2258_; 
v___x_2258_ = lean_obj_once(&l_Std_Async_ContextAsync_instForInList___closed__0, &l_Std_Async_ContextAsync_instForInList___closed__0_once, _init_l_Std_Async_ContextAsync_instForInList___closed__0);
return v___x_2258_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg___lam__1(lean_object* v_xs_2259_, lean_object* v_i_2260_){
_start:
{
lean_object* v___x_2261_; uint8_t v___x_2262_; 
v___x_2261_ = lean_array_get_size(v_xs_2259_);
v___x_2262_ = lean_nat_dec_lt(v_i_2260_, v___x_2261_);
if (v___x_2262_ == 0)
{
lean_object* v___x_2263_; 
v___x_2263_ = lean_box(0);
return v___x_2263_;
}
else
{
lean_object* v___x_2264_; lean_object* v___x_2265_; lean_object* v___x_2266_; lean_object* v___x_2267_; lean_object* v___x_2268_; 
v___x_2264_ = lean_array_fget_borrowed(v_xs_2259_, v_i_2260_);
v___x_2265_ = lean_unsigned_to_nat(1u);
v___x_2266_ = lean_nat_add(v_i_2260_, v___x_2265_);
lean_inc(v___x_2264_);
v___x_2267_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2267_, 0, v___x_2264_);
lean_ctor_set(v___x_2267_, 1, v___x_2266_);
v___x_2268_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2268_, 0, v___x_2267_);
return v___x_2268_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg___lam__1___boxed(lean_object* v_xs_2269_, lean_object* v_i_2270_){
_start:
{
lean_object* v_res_2271_; 
v_res_2271_ = l_Std_Async_ContextAsync_instForInArray___redArg___lam__1(v_xs_2269_, v_i_2270_);
lean_dec(v_i_2270_);
lean_dec_ref(v_xs_2269_);
return v_res_2271_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg___lam__0(lean_object* v_00_u03b2_2272_, lean_object* v_xs_2273_, lean_object* v_init_2274_, lean_object* v_f_2275_, lean_object* v_ctx_2276_){
_start:
{
lean_object* v___f_2278_; lean_object* v___f_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; 
v___f_2278_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInList___redArg___lam__1___boxed), 5, 2);
lean_closure_set(v___f_2278_, 0, v_f_2275_);
lean_closure_set(v___f_2278_, 1, v_ctx_2276_);
v___f_2279_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInArray___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2279_, 0, v_xs_2273_);
v___x_2280_ = lean_unsigned_to_nat(0u);
v___x_2281_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2279_, v___f_2278_, v___x_2280_, v___x_2280_, v_init_2274_);
return v___x_2281_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg___lam__0___boxed(lean_object* v_00_u03b2_2282_, lean_object* v_xs_2283_, lean_object* v_init_2284_, lean_object* v_f_2285_, lean_object* v_ctx_2286_, lean_object* v___y_2287_){
_start:
{
lean_object* v_res_2288_; 
v_res_2288_ = l_Std_Async_ContextAsync_instForInArray___redArg___lam__0(v_00_u03b2_2282_, v_xs_2283_, v_init_2284_, v_f_2285_, v_ctx_2286_);
return v_res_2288_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg(){
_start:
{
lean_object* v___f_2291_; 
v___f_2291_ = ((lean_object*)(l_Std_Async_ContextAsync_instForInArray___redArg___closed__0));
return v___f_2291_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg___boxed(lean_object* v___dummy_2292_){
_start:
{
lean_object* v_res_2293_; 
v_res_2293_ = l_Std_Async_ContextAsync_instForInArray___redArg();
return v_res_2293_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray(lean_object* v_00_u03b1_2294_){
_start:
{
lean_object* v___f_2295_; 
v___f_2295_ = ((lean_object*)(l_Std_Async_ContextAsync_instForInArray___redArg___closed__0));
return v___f_2295_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__0(lean_object* v_f_2296_, lean_object* v_ctx_2297_, lean_object* v_a_2298_, lean_object* v_b_2299_){
_start:
{
lean_object* v___x_2301_; 
v___x_2301_ = lean_apply_4(v_f_2296_, v_a_2298_, v_b_2299_, v_ctx_2297_, lean_box(0));
return v___x_2301_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__0___boxed(lean_object* v_f_2302_, lean_object* v_ctx_2303_, lean_object* v_a_2304_, lean_object* v_b_2305_, lean_object* v___y_2306_){
_start:
{
lean_object* v_res_2307_; 
v_res_2307_ = l_Std_Async_ContextAsync_instForInRangeNat___lam__0(v_f_2302_, v_ctx_2303_, v_a_2304_, v_b_2305_);
return v_res_2307_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__1(lean_object* v_stop_2308_, lean_object* v_step_2309_, lean_object* v_i_2310_){
_start:
{
uint8_t v___x_2311_; 
v___x_2311_ = lean_nat_dec_lt(v_i_2310_, v_stop_2308_);
if (v___x_2311_ == 0)
{
lean_object* v___x_2312_; 
lean_dec(v_i_2310_);
v___x_2312_ = lean_box(0);
return v___x_2312_;
}
else
{
lean_object* v___x_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; 
v___x_2313_ = lean_nat_add(v_i_2310_, v_step_2309_);
v___x_2314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2314_, 0, v_i_2310_);
lean_ctor_set(v___x_2314_, 1, v___x_2313_);
v___x_2315_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2315_, 0, v___x_2314_);
return v___x_2315_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__1___boxed(lean_object* v_stop_2316_, lean_object* v_step_2317_, lean_object* v_i_2318_){
_start:
{
lean_object* v_res_2319_; 
v_res_2319_ = l_Std_Async_ContextAsync_instForInRangeNat___lam__1(v_stop_2316_, v_step_2317_, v_i_2318_);
lean_dec(v_step_2317_);
lean_dec(v_stop_2316_);
return v_res_2319_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__2(lean_object* v_00_u03b2_2320_, lean_object* v_r_2321_, lean_object* v_init_2322_, lean_object* v_f_2323_, lean_object* v_ctx_2324_){
_start:
{
lean_object* v_start_2326_; lean_object* v_stop_2327_; lean_object* v_step_2328_; lean_object* v___f_2329_; lean_object* v___f_2330_; lean_object* v___x_2331_; lean_object* v___x_2332_; 
v_start_2326_ = lean_ctor_get(v_r_2321_, 0);
lean_inc(v_start_2326_);
v_stop_2327_ = lean_ctor_get(v_r_2321_, 1);
lean_inc(v_stop_2327_);
v_step_2328_ = lean_ctor_get(v_r_2321_, 2);
lean_inc(v_step_2328_);
lean_dec_ref(v_r_2321_);
v___f_2329_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInRangeNat___lam__0___boxed), 5, 2);
lean_closure_set(v___f_2329_, 0, v_f_2323_);
lean_closure_set(v___f_2329_, 1, v_ctx_2324_);
v___f_2330_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInRangeNat___lam__1___boxed), 3, 2);
lean_closure_set(v___f_2330_, 0, v_stop_2327_);
lean_closure_set(v___f_2330_, 1, v_step_2328_);
v___x_2331_ = lean_unsigned_to_nat(0u);
v___x_2332_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2330_, v___f_2329_, v___x_2331_, v_start_2326_, v_init_2322_);
return v___x_2332_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__2___boxed(lean_object* v_00_u03b2_2333_, lean_object* v_r_2334_, lean_object* v_init_2335_, lean_object* v_f_2336_, lean_object* v_ctx_2337_, lean_object* v___y_2338_){
_start:
{
lean_object* v_res_2339_; 
v_res_2339_ = l_Std_Async_ContextAsync_instForInRangeNat___lam__2(v_00_u03b2_2333_, v_r_2334_, v_init_2335_, v_f_2336_, v_ctx_2337_);
return v_res_2339_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRcoNat___lam__1(lean_object* v_upper_2342_, lean_object* v_i_2343_){
_start:
{
uint8_t v___x_2344_; 
v___x_2344_ = lean_nat_dec_lt(v_i_2343_, v_upper_2342_);
if (v___x_2344_ == 0)
{
lean_object* v___x_2345_; 
lean_dec(v_i_2343_);
v___x_2345_ = lean_box(0);
return v___x_2345_;
}
else
{
lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; 
v___x_2346_ = lean_unsigned_to_nat(1u);
v___x_2347_ = lean_nat_add(v_i_2343_, v___x_2346_);
v___x_2348_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2348_, 0, v_i_2343_);
lean_ctor_set(v___x_2348_, 1, v___x_2347_);
v___x_2349_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2349_, 0, v___x_2348_);
return v___x_2349_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRcoNat___lam__1___boxed(lean_object* v_upper_2350_, lean_object* v_i_2351_){
_start:
{
lean_object* v_res_2352_; 
v_res_2352_ = l_Std_Async_ContextAsync_instForInRcoNat___lam__1(v_upper_2350_, v_i_2351_);
lean_dec(v_upper_2350_);
return v_res_2352_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRcoNat___lam__0(lean_object* v_00_u03b2_2353_, lean_object* v_r_2354_, lean_object* v_init_2355_, lean_object* v_f_2356_, lean_object* v_ctx_2357_){
_start:
{
lean_object* v_lower_2359_; lean_object* v_upper_2360_; lean_object* v___f_2361_; lean_object* v___f_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; 
v_lower_2359_ = lean_ctor_get(v_r_2354_, 0);
lean_inc(v_lower_2359_);
v_upper_2360_ = lean_ctor_get(v_r_2354_, 1);
lean_inc(v_upper_2360_);
lean_dec_ref(v_r_2354_);
v___f_2361_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInRangeNat___lam__0___boxed), 5, 2);
lean_closure_set(v___f_2361_, 0, v_f_2356_);
lean_closure_set(v___f_2361_, 1, v_ctx_2357_);
v___f_2362_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInRcoNat___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2362_, 0, v_upper_2360_);
v___x_2363_ = lean_unsigned_to_nat(0u);
v___x_2364_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2362_, v___f_2361_, v___x_2363_, v_lower_2359_, v_init_2355_);
return v___x_2364_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRcoNat___lam__0___boxed(lean_object* v_00_u03b2_2365_, lean_object* v_r_2366_, lean_object* v_init_2367_, lean_object* v_f_2368_, lean_object* v_ctx_2369_, lean_object* v___y_2370_){
_start:
{
lean_object* v_res_2371_; 
v_res_2371_ = l_Std_Async_ContextAsync_instForInRcoNat___lam__0(v_00_u03b2_2365_, v_r_2366_, v_init_2367_, v_f_2368_, v_ctx_2369_);
return v_res_2371_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRioNat___lam__1(lean_object* v_r_2374_, lean_object* v_i_2375_){
_start:
{
uint8_t v___x_2376_; 
v___x_2376_ = lean_nat_dec_lt(v_i_2375_, v_r_2374_);
if (v___x_2376_ == 0)
{
lean_object* v___x_2377_; 
lean_dec(v_i_2375_);
v___x_2377_ = lean_box(0);
return v___x_2377_;
}
else
{
lean_object* v___x_2378_; lean_object* v___x_2379_; lean_object* v___x_2380_; lean_object* v___x_2381_; 
v___x_2378_ = lean_unsigned_to_nat(1u);
v___x_2379_ = lean_nat_add(v_i_2375_, v___x_2378_);
v___x_2380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2380_, 0, v_i_2375_);
lean_ctor_set(v___x_2380_, 1, v___x_2379_);
v___x_2381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2381_, 0, v___x_2380_);
return v___x_2381_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRioNat___lam__1___boxed(lean_object* v_r_2382_, lean_object* v_i_2383_){
_start:
{
lean_object* v_res_2384_; 
v_res_2384_ = l_Std_Async_ContextAsync_instForInRioNat___lam__1(v_r_2382_, v_i_2383_);
lean_dec(v_r_2382_);
return v_res_2384_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRioNat___lam__0(lean_object* v_00_u03b2_2385_, lean_object* v_r_2386_, lean_object* v_init_2387_, lean_object* v_f_2388_, lean_object* v_ctx_2389_){
_start:
{
lean_object* v___f_2391_; lean_object* v___f_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; 
v___f_2391_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInRangeNat___lam__0___boxed), 5, 2);
lean_closure_set(v___f_2391_, 0, v_f_2388_);
lean_closure_set(v___f_2391_, 1, v_ctx_2389_);
v___f_2392_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInRioNat___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2392_, 0, v_r_2386_);
v___x_2393_ = lean_unsigned_to_nat(0u);
v___x_2394_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2392_, v___f_2391_, v___x_2393_, v___x_2393_, v_init_2387_);
return v___x_2394_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRioNat___lam__0___boxed(lean_object* v_00_u03b2_2395_, lean_object* v_r_2396_, lean_object* v_init_2397_, lean_object* v_f_2398_, lean_object* v_ctx_2399_, lean_object* v___y_2400_){
_start:
{
lean_object* v_res_2401_; 
v_res_2401_ = l_Std_Async_ContextAsync_instForInRioNat___lam__0(v_00_u03b2_2395_, v_r_2396_, v_init_2397_, v_f_2398_, v_ctx_2399_);
return v_res_2401_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__4(lean_object* v_a_2404_, lean_object* v___x_2405_, lean_object* v___f_2406_, lean_object* v_x_2407_){
_start:
{
if (lean_obj_tag(v_x_2407_) == 0)
{
lean_object* v_a_2409_; lean_object* v___x_2411_; uint8_t v_isShared_2412_; uint8_t v_isSharedCheck_2417_; 
lean_dec_ref(v___f_2406_);
lean_dec(v___x_2405_);
lean_dec_ref(v_a_2404_);
v_a_2409_ = lean_ctor_get(v_x_2407_, 0);
v_isSharedCheck_2417_ = !lean_is_exclusive(v_x_2407_);
if (v_isSharedCheck_2417_ == 0)
{
v___x_2411_ = v_x_2407_;
v_isShared_2412_ = v_isSharedCheck_2417_;
goto v_resetjp_2410_;
}
else
{
lean_inc(v_a_2409_);
lean_dec(v_x_2407_);
v___x_2411_ = lean_box(0);
v_isShared_2412_ = v_isSharedCheck_2417_;
goto v_resetjp_2410_;
}
v_resetjp_2410_:
{
lean_object* v___x_2414_; 
if (v_isShared_2412_ == 0)
{
v___x_2414_ = v___x_2411_;
goto v_reusejp_2413_;
}
else
{
lean_object* v_reuseFailAlloc_2416_; 
v_reuseFailAlloc_2416_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2416_, 0, v_a_2409_);
v___x_2414_ = v_reuseFailAlloc_2416_;
goto v_reusejp_2413_;
}
v_reusejp_2413_:
{
lean_object* v___x_2415_; 
v___x_2415_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2415_, 0, v___x_2414_);
return v___x_2415_;
}
}
}
else
{
lean_object* v___x_2419_; uint8_t v_isShared_2420_; uint8_t v_isSharedCheck_2429_; 
v_isSharedCheck_2429_ = !lean_is_exclusive(v_x_2407_);
if (v_isSharedCheck_2429_ == 0)
{
lean_object* v_unused_2430_; 
v_unused_2430_ = lean_ctor_get(v_x_2407_, 0);
lean_dec(v_unused_2430_);
v___x_2419_ = v_x_2407_;
v_isShared_2420_ = v_isSharedCheck_2429_;
goto v_resetjp_2418_;
}
else
{
lean_dec(v_x_2407_);
v___x_2419_ = lean_box(0);
v_isShared_2420_ = v_isSharedCheck_2429_;
goto v_resetjp_2418_;
}
v_resetjp_2418_:
{
lean_object* v___x_2421_; uint8_t v___x_2422_; lean_object* v___x_2423_; lean_object* v___x_2425_; 
v___x_2421_ = lean_unsigned_to_nat(0u);
v___x_2422_ = 0;
v___x_2423_ = l_Std_CancellationContext_cancel(v_a_2404_, v___x_2405_);
if (v_isShared_2420_ == 0)
{
lean_ctor_set(v___x_2419_, 0, v___x_2423_);
v___x_2425_ = v___x_2419_;
goto v_reusejp_2424_;
}
else
{
lean_object* v_reuseFailAlloc_2428_; 
v_reuseFailAlloc_2428_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2428_, 0, v___x_2423_);
v___x_2425_ = v_reuseFailAlloc_2428_;
goto v_reusejp_2424_;
}
v_reusejp_2424_:
{
lean_object* v___x_2426_; lean_object* v___x_2427_; 
v___x_2426_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2426_, 0, v___x_2425_);
v___x_2427_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2421_, v___x_2422_, v___x_2426_, v___f_2406_);
return v___x_2427_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__4___boxed(lean_object* v_a_2431_, lean_object* v___x_2432_, lean_object* v___f_2433_, lean_object* v_x_2434_, lean_object* v___y_2435_){
_start:
{
lean_object* v_res_2436_; 
v_res_2436_ = l_Std_Async_ContextAsync_race___redArg___lam__4(v_a_2431_, v___x_2432_, v___f_2433_, v_x_2434_);
return v_res_2436_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__0(lean_object* v_a_2437_, lean_object* v_a_2438_, lean_object* v_x_2439_){
_start:
{
if (lean_obj_tag(v_x_2439_) == 0)
{
lean_object* v_a_2441_; lean_object* v___x_2443_; uint8_t v_isShared_2444_; uint8_t v_isSharedCheck_2449_; 
lean_dec_ref(v_a_2438_);
lean_dec_ref(v_a_2437_);
v_a_2441_ = lean_ctor_get(v_x_2439_, 0);
v_isSharedCheck_2449_ = !lean_is_exclusive(v_x_2439_);
if (v_isSharedCheck_2449_ == 0)
{
v___x_2443_ = v_x_2439_;
v_isShared_2444_ = v_isSharedCheck_2449_;
goto v_resetjp_2442_;
}
else
{
lean_inc(v_a_2441_);
lean_dec(v_x_2439_);
v___x_2443_ = lean_box(0);
v_isShared_2444_ = v_isSharedCheck_2449_;
goto v_resetjp_2442_;
}
v_resetjp_2442_:
{
lean_object* v___x_2446_; 
if (v_isShared_2444_ == 0)
{
v___x_2446_ = v___x_2443_;
goto v_reusejp_2445_;
}
else
{
lean_object* v_reuseFailAlloc_2448_; 
v_reuseFailAlloc_2448_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2448_, 0, v_a_2441_);
v___x_2446_ = v_reuseFailAlloc_2448_;
goto v_reusejp_2445_;
}
v_reusejp_2445_:
{
lean_object* v___x_2447_; 
v___x_2447_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2447_, 0, v___x_2446_);
return v___x_2447_;
}
}
}
else
{
lean_object* v_a_2450_; lean_object* v___x_2452_; uint8_t v_isShared_2453_; uint8_t v_isSharedCheck_2465_; 
v_a_2450_ = lean_ctor_get(v_x_2439_, 0);
v_isSharedCheck_2465_ = !lean_is_exclusive(v_x_2439_);
if (v_isSharedCheck_2465_ == 0)
{
v___x_2452_ = v_x_2439_;
v_isShared_2453_ = v_isSharedCheck_2465_;
goto v_resetjp_2451_;
}
else
{
lean_inc(v_a_2450_);
lean_dec(v_x_2439_);
v___x_2452_ = lean_box(0);
v_isShared_2453_ = v_isSharedCheck_2465_;
goto v_resetjp_2451_;
}
v_resetjp_2451_:
{
lean_object* v___f_2454_; lean_object* v___x_2455_; lean_object* v___f_2456_; lean_object* v___x_2457_; uint8_t v___x_2458_; lean_object* v___x_2459_; lean_object* v___x_2461_; 
v___f_2454_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2454_, 0, v_a_2450_);
v___x_2455_ = lean_box(2);
v___f_2456_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__4___boxed), 5, 3);
lean_closure_set(v___f_2456_, 0, v_a_2437_);
lean_closure_set(v___f_2456_, 1, v___x_2455_);
lean_closure_set(v___f_2456_, 2, v___f_2454_);
v___x_2457_ = lean_unsigned_to_nat(0u);
v___x_2458_ = 0;
v___x_2459_ = l_Std_CancellationContext_cancel(v_a_2438_, v___x_2455_);
if (v_isShared_2453_ == 0)
{
lean_ctor_set(v___x_2452_, 0, v___x_2459_);
v___x_2461_ = v___x_2452_;
goto v_reusejp_2460_;
}
else
{
lean_object* v_reuseFailAlloc_2464_; 
v_reuseFailAlloc_2464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2464_, 0, v___x_2459_);
v___x_2461_ = v_reuseFailAlloc_2464_;
goto v_reusejp_2460_;
}
v_reusejp_2460_:
{
lean_object* v___x_2462_; lean_object* v___x_2463_; 
v___x_2462_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2462_, 0, v___x_2461_);
v___x_2463_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2457_, v___x_2458_, v___x_2462_, v___f_2456_);
return v___x_2463_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__0___boxed(lean_object* v_a_2466_, lean_object* v_a_2467_, lean_object* v_x_2468_, lean_object* v___y_2469_){
_start:
{
lean_object* v_res_2470_; 
v_res_2470_ = l_Std_Async_ContextAsync_race___redArg___lam__0(v_a_2466_, v_a_2467_, v_x_2468_);
return v_res_2470_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__1(lean_object* v_a_2471_, lean_object* v_a_2472_, lean_object* v_result_2473_){
_start:
{
lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; 
v___x_2475_ = lean_io_promise_resolve(v_result_2473_, v_a_2471_);
v___x_2476_ = lean_box(2);
v___x_2477_ = l_Std_CancellationContext_cancel(v_a_2472_, v___x_2476_);
return v___x_2477_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__1___boxed(lean_object* v_a_2478_, lean_object* v_a_2479_, lean_object* v_result_2480_, lean_object* v___y_2481_){
_start:
{
lean_object* v_res_2482_; 
v_res_2482_ = l_Std_Async_ContextAsync_race___redArg___lam__1(v_a_2478_, v_a_2479_, v_result_2480_);
lean_dec(v_a_2478_);
return v_res_2482_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__5(lean_object* v_a_2483_, lean_object* v___f_2484_, lean_object* v___x_2485_, uint8_t v___x_2486_, lean_object* v___f_2487_, lean_object* v_x_2488_){
_start:
{
if (lean_obj_tag(v_x_2488_) == 0)
{
lean_object* v_a_2490_; lean_object* v___x_2492_; uint8_t v_isShared_2493_; uint8_t v_isSharedCheck_2498_; 
lean_dec_ref(v___f_2487_);
lean_dec(v___x_2485_);
lean_dec_ref(v___f_2484_);
lean_dec_ref(v_a_2483_);
v_a_2490_ = lean_ctor_get(v_x_2488_, 0);
v_isSharedCheck_2498_ = !lean_is_exclusive(v_x_2488_);
if (v_isSharedCheck_2498_ == 0)
{
v___x_2492_ = v_x_2488_;
v_isShared_2493_ = v_isSharedCheck_2498_;
goto v_resetjp_2491_;
}
else
{
lean_inc(v_a_2490_);
lean_dec(v_x_2488_);
v___x_2492_ = lean_box(0);
v_isShared_2493_ = v_isSharedCheck_2498_;
goto v_resetjp_2491_;
}
v_resetjp_2491_:
{
lean_object* v___x_2495_; 
if (v_isShared_2493_ == 0)
{
v___x_2495_ = v___x_2492_;
goto v_reusejp_2494_;
}
else
{
lean_object* v_reuseFailAlloc_2497_; 
v_reuseFailAlloc_2497_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2497_, 0, v_a_2490_);
v___x_2495_ = v_reuseFailAlloc_2497_;
goto v_reusejp_2494_;
}
v_reusejp_2494_:
{
lean_object* v___x_2496_; 
v___x_2496_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2496_, 0, v___x_2495_);
return v___x_2496_;
}
}
}
else
{
lean_object* v___x_2500_; uint8_t v_isShared_2501_; uint8_t v_isSharedCheck_2508_; 
v_isSharedCheck_2508_ = !lean_is_exclusive(v_x_2488_);
if (v_isSharedCheck_2508_ == 0)
{
lean_object* v_unused_2509_; 
v_unused_2509_ = lean_ctor_get(v_x_2488_, 0);
lean_dec(v_unused_2509_);
v___x_2500_ = v_x_2488_;
v_isShared_2501_ = v_isSharedCheck_2508_;
goto v_resetjp_2499_;
}
else
{
lean_dec(v_x_2488_);
v___x_2500_ = lean_box(0);
v_isShared_2501_ = v_isSharedCheck_2508_;
goto v_resetjp_2499_;
}
v_resetjp_2499_:
{
lean_object* v___x_2502_; lean_object* v___x_2504_; 
lean_inc(v___x_2485_);
v___x_2502_ = l_BaseIO_chainTask___redArg(v_a_2483_, v___f_2484_, v___x_2485_, v___x_2486_);
if (v_isShared_2501_ == 0)
{
lean_ctor_set(v___x_2500_, 0, v___x_2502_);
v___x_2504_ = v___x_2500_;
goto v_reusejp_2503_;
}
else
{
lean_object* v_reuseFailAlloc_2507_; 
v_reuseFailAlloc_2507_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2507_, 0, v___x_2502_);
v___x_2504_ = v_reuseFailAlloc_2507_;
goto v_reusejp_2503_;
}
v_reusejp_2503_:
{
lean_object* v___x_2505_; lean_object* v___x_2506_; 
v___x_2505_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2505_, 0, v___x_2504_);
v___x_2506_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2485_, v___x_2486_, v___x_2505_, v___f_2487_);
return v___x_2506_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__5___boxed(lean_object* v_a_2510_, lean_object* v___f_2511_, lean_object* v___x_2512_, lean_object* v___x_2513_, lean_object* v___f_2514_, lean_object* v_x_2515_, lean_object* v___y_2516_){
_start:
{
uint8_t v___x_4045__boxed_2517_; lean_object* v_res_2518_; 
v___x_4045__boxed_2517_ = lean_unbox(v___x_2513_);
v_res_2518_ = l_Std_Async_ContextAsync_race___redArg___lam__5(v_a_2510_, v___f_2511_, v___x_2512_, v___x_4045__boxed_2517_, v___f_2514_, v_x_2515_);
return v_res_2518_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__2(lean_object* v_a_2519_, lean_object* v_a_2520_, lean_object* v___f_2521_, lean_object* v___f_2522_, lean_object* v_a_2523_, lean_object* v_a_2524_, lean_object* v_x_2525_){
_start:
{
if (lean_obj_tag(v_x_2525_) == 0)
{
lean_object* v_a_2527_; lean_object* v___x_2529_; uint8_t v_isShared_2530_; uint8_t v_isSharedCheck_2535_; 
lean_dec_ref(v_a_2524_);
lean_dec_ref(v_a_2523_);
lean_dec_ref(v___f_2522_);
lean_dec_ref(v___f_2521_);
lean_dec_ref(v_a_2520_);
lean_dec_ref(v_a_2519_);
v_a_2527_ = lean_ctor_get(v_x_2525_, 0);
v_isSharedCheck_2535_ = !lean_is_exclusive(v_x_2525_);
if (v_isSharedCheck_2535_ == 0)
{
v___x_2529_ = v_x_2525_;
v_isShared_2530_ = v_isSharedCheck_2535_;
goto v_resetjp_2528_;
}
else
{
lean_inc(v_a_2527_);
lean_dec(v_x_2525_);
v___x_2529_ = lean_box(0);
v_isShared_2530_ = v_isSharedCheck_2535_;
goto v_resetjp_2528_;
}
v_resetjp_2528_:
{
lean_object* v___x_2532_; 
if (v_isShared_2530_ == 0)
{
v___x_2532_ = v___x_2529_;
goto v_reusejp_2531_;
}
else
{
lean_object* v_reuseFailAlloc_2534_; 
v_reuseFailAlloc_2534_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2534_, 0, v_a_2527_);
v___x_2532_ = v_reuseFailAlloc_2534_;
goto v_reusejp_2531_;
}
v_reusejp_2531_:
{
lean_object* v___x_2533_; 
v___x_2533_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2533_, 0, v___x_2532_);
return v___x_2533_;
}
}
}
else
{
lean_object* v_a_2536_; lean_object* v___x_2538_; uint8_t v_isShared_2539_; uint8_t v_isSharedCheck_2553_; 
v_a_2536_ = lean_ctor_get(v_x_2525_, 0);
v_isSharedCheck_2553_ = !lean_is_exclusive(v_x_2525_);
if (v_isSharedCheck_2553_ == 0)
{
v___x_2538_ = v_x_2525_;
v_isShared_2539_ = v_isSharedCheck_2553_;
goto v_resetjp_2537_;
}
else
{
lean_inc(v_a_2536_);
lean_dec(v_x_2525_);
v___x_2538_ = lean_box(0);
v_isShared_2539_ = v_isSharedCheck_2553_;
goto v_resetjp_2537_;
}
v_resetjp_2537_:
{
lean_object* v___f_2540_; lean_object* v___f_2541_; lean_object* v___f_2542_; lean_object* v___x_2543_; uint8_t v___x_2544_; lean_object* v___x_2545_; lean_object* v___f_2546_; lean_object* v___x_2547_; lean_object* v___x_2549_; 
lean_inc_n(v_a_2536_, 2);
v___f_2540_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2540_, 0, v_a_2536_);
lean_closure_set(v___f_2540_, 1, v_a_2519_);
v___f_2541_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2541_, 0, v_a_2536_);
lean_closure_set(v___f_2541_, 1, v_a_2520_);
v___f_2542_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__10___boxed), 5, 3);
lean_closure_set(v___f_2542_, 0, v_a_2536_);
lean_closure_set(v___f_2542_, 1, v___f_2521_);
lean_closure_set(v___f_2542_, 2, v___f_2522_);
v___x_2543_ = lean_unsigned_to_nat(0u);
v___x_2544_ = 0;
v___x_2545_ = lean_box(v___x_2544_);
v___f_2546_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__5___boxed), 7, 5);
lean_closure_set(v___f_2546_, 0, v_a_2523_);
lean_closure_set(v___f_2546_, 1, v___f_2541_);
lean_closure_set(v___f_2546_, 2, v___x_2543_);
lean_closure_set(v___f_2546_, 3, v___x_2545_);
lean_closure_set(v___f_2546_, 4, v___f_2542_);
v___x_2547_ = l_BaseIO_chainTask___redArg(v_a_2524_, v___f_2540_, v___x_2543_, v___x_2544_);
if (v_isShared_2539_ == 0)
{
lean_ctor_set(v___x_2538_, 0, v___x_2547_);
v___x_2549_ = v___x_2538_;
goto v_reusejp_2548_;
}
else
{
lean_object* v_reuseFailAlloc_2552_; 
v_reuseFailAlloc_2552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2552_, 0, v___x_2547_);
v___x_2549_ = v_reuseFailAlloc_2552_;
goto v_reusejp_2548_;
}
v_reusejp_2548_:
{
lean_object* v___x_2550_; lean_object* v___x_2551_; 
v___x_2550_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2550_, 0, v___x_2549_);
v___x_2551_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2543_, v___x_2544_, v___x_2550_, v___f_2546_);
return v___x_2551_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__2___boxed(lean_object* v_a_2554_, lean_object* v_a_2555_, lean_object* v___f_2556_, lean_object* v___f_2557_, lean_object* v_a_2558_, lean_object* v_a_2559_, lean_object* v_x_2560_, lean_object* v___y_2561_){
_start:
{
lean_object* v_res_2562_; 
v_res_2562_ = l_Std_Async_ContextAsync_race___redArg___lam__2(v_a_2554_, v_a_2555_, v___f_2556_, v___f_2557_, v_a_2558_, v_a_2559_, v_x_2560_);
return v_res_2562_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__3(lean_object* v_a_2563_, lean_object* v_a_2564_, lean_object* v___f_2565_, lean_object* v___f_2566_, lean_object* v_a_2567_, lean_object* v_x_2568_){
_start:
{
if (lean_obj_tag(v_x_2568_) == 0)
{
lean_object* v_a_2570_; lean_object* v___x_2572_; uint8_t v_isShared_2573_; uint8_t v_isSharedCheck_2578_; 
lean_dec_ref(v_a_2567_);
lean_dec_ref(v___f_2566_);
lean_dec_ref(v___f_2565_);
lean_dec_ref(v_a_2564_);
lean_dec_ref(v_a_2563_);
v_a_2570_ = lean_ctor_get(v_x_2568_, 0);
v_isSharedCheck_2578_ = !lean_is_exclusive(v_x_2568_);
if (v_isSharedCheck_2578_ == 0)
{
v___x_2572_ = v_x_2568_;
v_isShared_2573_ = v_isSharedCheck_2578_;
goto v_resetjp_2571_;
}
else
{
lean_inc(v_a_2570_);
lean_dec(v_x_2568_);
v___x_2572_ = lean_box(0);
v_isShared_2573_ = v_isSharedCheck_2578_;
goto v_resetjp_2571_;
}
v_resetjp_2571_:
{
lean_object* v___x_2575_; 
if (v_isShared_2573_ == 0)
{
v___x_2575_ = v___x_2572_;
goto v_reusejp_2574_;
}
else
{
lean_object* v_reuseFailAlloc_2577_; 
v_reuseFailAlloc_2577_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2577_, 0, v_a_2570_);
v___x_2575_ = v_reuseFailAlloc_2577_;
goto v_reusejp_2574_;
}
v_reusejp_2574_:
{
lean_object* v___x_2576_; 
v___x_2576_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2576_, 0, v___x_2575_);
return v___x_2576_;
}
}
}
else
{
lean_object* v_a_2579_; lean_object* v___x_2581_; uint8_t v_isShared_2582_; uint8_t v_isSharedCheck_2592_; 
v_a_2579_ = lean_ctor_get(v_x_2568_, 0);
v_isSharedCheck_2592_ = !lean_is_exclusive(v_x_2568_);
if (v_isSharedCheck_2592_ == 0)
{
v___x_2581_ = v_x_2568_;
v_isShared_2582_ = v_isSharedCheck_2592_;
goto v_resetjp_2580_;
}
else
{
lean_inc(v_a_2579_);
lean_dec(v_x_2568_);
v___x_2581_ = lean_box(0);
v_isShared_2582_ = v_isSharedCheck_2592_;
goto v_resetjp_2580_;
}
v_resetjp_2580_:
{
lean_object* v___f_2583_; lean_object* v___x_2584_; uint8_t v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2588_; 
v___f_2583_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__2___boxed), 8, 6);
lean_closure_set(v___f_2583_, 0, v_a_2563_);
lean_closure_set(v___f_2583_, 1, v_a_2564_);
lean_closure_set(v___f_2583_, 2, v___f_2565_);
lean_closure_set(v___f_2583_, 3, v___f_2566_);
lean_closure_set(v___f_2583_, 4, v_a_2579_);
lean_closure_set(v___f_2583_, 5, v_a_2567_);
v___x_2584_ = lean_unsigned_to_nat(0u);
v___x_2585_ = 0;
v___x_2586_ = lean_io_promise_new();
if (v_isShared_2582_ == 0)
{
lean_ctor_set(v___x_2581_, 0, v___x_2586_);
v___x_2588_ = v___x_2581_;
goto v_reusejp_2587_;
}
else
{
lean_object* v_reuseFailAlloc_2591_; 
v_reuseFailAlloc_2591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2591_, 0, v___x_2586_);
v___x_2588_ = v_reuseFailAlloc_2591_;
goto v_reusejp_2587_;
}
v_reusejp_2587_:
{
lean_object* v___x_2589_; lean_object* v___x_2590_; 
v___x_2589_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2589_, 0, v___x_2588_);
v___x_2590_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2584_, v___x_2585_, v___x_2589_, v___f_2583_);
return v___x_2590_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__3___boxed(lean_object* v_a_2593_, lean_object* v_a_2594_, lean_object* v___f_2595_, lean_object* v___f_2596_, lean_object* v_a_2597_, lean_object* v_x_2598_, lean_object* v___y_2599_){
_start:
{
lean_object* v_res_2600_; 
v_res_2600_ = l_Std_Async_ContextAsync_race___redArg___lam__3(v_a_2593_, v_a_2594_, v___f_2595_, v___f_2596_, v_a_2597_, v_x_2598_);
return v_res_2600_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__6(lean_object* v_a_2601_, lean_object* v_a_2602_, lean_object* v___f_2603_, lean_object* v___f_2604_, lean_object* v_y_2605_, lean_object* v_prio_2606_, lean_object* v___f_2607_, lean_object* v_x_2608_){
_start:
{
if (lean_obj_tag(v_x_2608_) == 0)
{
lean_object* v_a_2610_; lean_object* v___x_2612_; uint8_t v_isShared_2613_; uint8_t v_isSharedCheck_2618_; 
lean_dec_ref(v___f_2607_);
lean_dec(v_prio_2606_);
lean_dec_ref(v_y_2605_);
lean_dec_ref(v___f_2604_);
lean_dec_ref(v___f_2603_);
lean_dec_ref(v_a_2602_);
lean_dec_ref(v_a_2601_);
v_a_2610_ = lean_ctor_get(v_x_2608_, 0);
v_isSharedCheck_2618_ = !lean_is_exclusive(v_x_2608_);
if (v_isSharedCheck_2618_ == 0)
{
v___x_2612_ = v_x_2608_;
v_isShared_2613_ = v_isSharedCheck_2618_;
goto v_resetjp_2611_;
}
else
{
lean_inc(v_a_2610_);
lean_dec(v_x_2608_);
v___x_2612_ = lean_box(0);
v_isShared_2613_ = v_isSharedCheck_2618_;
goto v_resetjp_2611_;
}
v_resetjp_2611_:
{
lean_object* v___x_2615_; 
if (v_isShared_2613_ == 0)
{
v___x_2615_ = v___x_2612_;
goto v_reusejp_2614_;
}
else
{
lean_object* v_reuseFailAlloc_2617_; 
v_reuseFailAlloc_2617_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2617_, 0, v_a_2610_);
v___x_2615_ = v_reuseFailAlloc_2617_;
goto v_reusejp_2614_;
}
v_reusejp_2614_:
{
lean_object* v___x_2616_; 
v___x_2616_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2616_, 0, v___x_2615_);
return v___x_2616_;
}
}
}
else
{
lean_object* v_a_2619_; lean_object* v___x_2621_; uint8_t v_isShared_2622_; uint8_t v_isSharedCheck_2636_; 
v_a_2619_ = lean_ctor_get(v_x_2608_, 0);
v_isSharedCheck_2636_ = !lean_is_exclusive(v_x_2608_);
if (v_isSharedCheck_2636_ == 0)
{
v___x_2621_ = v_x_2608_;
v_isShared_2622_ = v_isSharedCheck_2636_;
goto v_resetjp_2620_;
}
else
{
lean_inc(v_a_2619_);
lean_dec(v_x_2608_);
v___x_2621_ = lean_box(0);
v_isShared_2622_ = v_isSharedCheck_2636_;
goto v_resetjp_2620_;
}
v_resetjp_2620_:
{
lean_object* v___f_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; uint8_t v___x_2626_; lean_object* v___x_2627_; lean_object* v___x_2628_; uint8_t v___x_2629_; lean_object* v___x_2630_; lean_object* v___x_2632_; 
lean_inc_ref(v_a_2601_);
v___f_2623_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__3___boxed), 7, 5);
lean_closure_set(v___f_2623_, 0, v_a_2601_);
lean_closure_set(v___f_2623_, 1, v_a_2602_);
lean_closure_set(v___f_2623_, 2, v___f_2603_);
lean_closure_set(v___f_2623_, 3, v___f_2604_);
lean_closure_set(v___f_2623_, 4, v_a_2619_);
v___x_2624_ = lean_apply_1(v_y_2605_, v_a_2601_);
v___x_2625_ = lean_unsigned_to_nat(0u);
v___x_2626_ = 0;
v___x_2627_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_2627_, 0, lean_box(0));
lean_closure_set(v___x_2627_, 1, v___x_2624_);
v___x_2628_ = lean_io_as_task(v___x_2627_, v_prio_2606_);
v___x_2629_ = 1;
v___x_2630_ = lean_task_bind(v___x_2628_, v___f_2607_, v___x_2625_, v___x_2629_);
if (v_isShared_2622_ == 0)
{
lean_ctor_set(v___x_2621_, 0, v___x_2630_);
v___x_2632_ = v___x_2621_;
goto v_reusejp_2631_;
}
else
{
lean_object* v_reuseFailAlloc_2635_; 
v_reuseFailAlloc_2635_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2635_, 0, v___x_2630_);
v___x_2632_ = v_reuseFailAlloc_2635_;
goto v_reusejp_2631_;
}
v_reusejp_2631_:
{
lean_object* v___x_2633_; lean_object* v___x_2634_; 
v___x_2633_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2633_, 0, v___x_2632_);
v___x_2634_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2625_, v___x_2626_, v___x_2633_, v___f_2623_);
return v___x_2634_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__6___boxed(lean_object* v_a_2637_, lean_object* v_a_2638_, lean_object* v___f_2639_, lean_object* v___f_2640_, lean_object* v_y_2641_, lean_object* v_prio_2642_, lean_object* v___f_2643_, lean_object* v_x_2644_, lean_object* v___y_2645_){
_start:
{
lean_object* v_res_2646_; 
v_res_2646_ = l_Std_Async_ContextAsync_race___redArg___lam__6(v_a_2637_, v_a_2638_, v___f_2639_, v___f_2640_, v_y_2641_, v_prio_2642_, v___f_2643_, v_x_2644_);
return v_res_2646_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__7(lean_object* v_a_2647_, lean_object* v___f_2648_, lean_object* v_y_2649_, lean_object* v_prio_2650_, lean_object* v___f_2651_, lean_object* v_x_2652_, lean_object* v___f_2653_, lean_object* v_x_2654_){
_start:
{
if (lean_obj_tag(v_x_2654_) == 0)
{
lean_object* v_a_2656_; lean_object* v___x_2658_; uint8_t v_isShared_2659_; uint8_t v_isSharedCheck_2664_; 
lean_dec_ref(v___f_2653_);
lean_dec_ref(v_x_2652_);
lean_dec_ref(v___f_2651_);
lean_dec(v_prio_2650_);
lean_dec_ref(v_y_2649_);
lean_dec_ref(v___f_2648_);
lean_dec_ref(v_a_2647_);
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
lean_object* v_a_2665_; lean_object* v___x_2667_; uint8_t v_isShared_2668_; uint8_t v_isSharedCheck_2683_; 
v_a_2665_ = lean_ctor_get(v_x_2654_, 0);
v_isSharedCheck_2683_ = !lean_is_exclusive(v_x_2654_);
if (v_isSharedCheck_2683_ == 0)
{
v___x_2667_ = v_x_2654_;
v_isShared_2668_ = v_isSharedCheck_2683_;
goto v_resetjp_2666_;
}
else
{
lean_inc(v_a_2665_);
lean_dec(v_x_2654_);
v___x_2667_ = lean_box(0);
v_isShared_2668_ = v_isSharedCheck_2683_;
goto v_resetjp_2666_;
}
v_resetjp_2666_:
{
lean_object* v___f_2669_; lean_object* v___f_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; uint8_t v___x_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; uint8_t v___x_2676_; lean_object* v___x_2677_; lean_object* v___x_2679_; 
lean_inc_ref_n(v_a_2647_, 2);
lean_inc(v_a_2665_);
v___f_2669_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2669_, 0, v_a_2665_);
lean_closure_set(v___f_2669_, 1, v_a_2647_);
lean_inc(v_prio_2650_);
v___f_2670_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__6___boxed), 9, 7);
lean_closure_set(v___f_2670_, 0, v_a_2665_);
lean_closure_set(v___f_2670_, 1, v_a_2647_);
lean_closure_set(v___f_2670_, 2, v___f_2648_);
lean_closure_set(v___f_2670_, 3, v___f_2669_);
lean_closure_set(v___f_2670_, 4, v_y_2649_);
lean_closure_set(v___f_2670_, 5, v_prio_2650_);
lean_closure_set(v___f_2670_, 6, v___f_2651_);
v___x_2671_ = lean_apply_1(v_x_2652_, v_a_2647_);
v___x_2672_ = lean_unsigned_to_nat(0u);
v___x_2673_ = 0;
v___x_2674_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_2674_, 0, lean_box(0));
lean_closure_set(v___x_2674_, 1, v___x_2671_);
v___x_2675_ = lean_io_as_task(v___x_2674_, v_prio_2650_);
v___x_2676_ = 1;
v___x_2677_ = lean_task_bind(v___x_2675_, v___f_2653_, v___x_2672_, v___x_2676_);
if (v_isShared_2668_ == 0)
{
lean_ctor_set(v___x_2667_, 0, v___x_2677_);
v___x_2679_ = v___x_2667_;
goto v_reusejp_2678_;
}
else
{
lean_object* v_reuseFailAlloc_2682_; 
v_reuseFailAlloc_2682_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2682_, 0, v___x_2677_);
v___x_2679_ = v_reuseFailAlloc_2682_;
goto v_reusejp_2678_;
}
v_reusejp_2678_:
{
lean_object* v___x_2680_; lean_object* v___x_2681_; 
v___x_2680_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2680_, 0, v___x_2679_);
v___x_2681_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2672_, v___x_2673_, v___x_2680_, v___f_2670_);
return v___x_2681_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__7___boxed(lean_object* v_a_2684_, lean_object* v___f_2685_, lean_object* v_y_2686_, lean_object* v_prio_2687_, lean_object* v___f_2688_, lean_object* v_x_2689_, lean_object* v___f_2690_, lean_object* v_x_2691_, lean_object* v___y_2692_){
_start:
{
lean_object* v_res_2693_; 
v_res_2693_ = l_Std_Async_ContextAsync_race___redArg___lam__7(v_a_2684_, v___f_2685_, v_y_2686_, v_prio_2687_, v___f_2688_, v_x_2689_, v___f_2690_, v_x_2691_);
return v_res_2693_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__8(lean_object* v___f_2694_, lean_object* v_y_2695_, lean_object* v_prio_2696_, lean_object* v___f_2697_, lean_object* v_x_2698_, lean_object* v___f_2699_, lean_object* v_a_2700_, lean_object* v_x_2701_){
_start:
{
if (lean_obj_tag(v_x_2701_) == 0)
{
lean_object* v_a_2703_; lean_object* v___x_2705_; uint8_t v_isShared_2706_; uint8_t v_isSharedCheck_2711_; 
lean_dec_ref(v_a_2700_);
lean_dec_ref(v___f_2699_);
lean_dec_ref(v_x_2698_);
lean_dec_ref(v___f_2697_);
lean_dec(v_prio_2696_);
lean_dec_ref(v_y_2695_);
lean_dec_ref(v___f_2694_);
v_a_2703_ = lean_ctor_get(v_x_2701_, 0);
v_isSharedCheck_2711_ = !lean_is_exclusive(v_x_2701_);
if (v_isSharedCheck_2711_ == 0)
{
v___x_2705_ = v_x_2701_;
v_isShared_2706_ = v_isSharedCheck_2711_;
goto v_resetjp_2704_;
}
else
{
lean_inc(v_a_2703_);
lean_dec(v_x_2701_);
v___x_2705_ = lean_box(0);
v_isShared_2706_ = v_isSharedCheck_2711_;
goto v_resetjp_2704_;
}
v_resetjp_2704_:
{
lean_object* v___x_2708_; 
if (v_isShared_2706_ == 0)
{
v___x_2708_ = v___x_2705_;
goto v_reusejp_2707_;
}
else
{
lean_object* v_reuseFailAlloc_2710_; 
v_reuseFailAlloc_2710_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2710_, 0, v_a_2703_);
v___x_2708_ = v_reuseFailAlloc_2710_;
goto v_reusejp_2707_;
}
v_reusejp_2707_:
{
lean_object* v___x_2709_; 
v___x_2709_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2709_, 0, v___x_2708_);
return v___x_2709_;
}
}
}
else
{
lean_object* v_a_2712_; lean_object* v___x_2714_; uint8_t v_isShared_2715_; uint8_t v_isSharedCheck_2725_; 
v_a_2712_ = lean_ctor_get(v_x_2701_, 0);
v_isSharedCheck_2725_ = !lean_is_exclusive(v_x_2701_);
if (v_isSharedCheck_2725_ == 0)
{
v___x_2714_ = v_x_2701_;
v_isShared_2715_ = v_isSharedCheck_2725_;
goto v_resetjp_2713_;
}
else
{
lean_inc(v_a_2712_);
lean_dec(v_x_2701_);
v___x_2714_ = lean_box(0);
v_isShared_2715_ = v_isSharedCheck_2725_;
goto v_resetjp_2713_;
}
v_resetjp_2713_:
{
lean_object* v___f_2716_; lean_object* v___x_2717_; uint8_t v___x_2718_; lean_object* v___x_2719_; lean_object* v___x_2721_; 
v___f_2716_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__7___boxed), 9, 7);
lean_closure_set(v___f_2716_, 0, v_a_2712_);
lean_closure_set(v___f_2716_, 1, v___f_2694_);
lean_closure_set(v___f_2716_, 2, v_y_2695_);
lean_closure_set(v___f_2716_, 3, v_prio_2696_);
lean_closure_set(v___f_2716_, 4, v___f_2697_);
lean_closure_set(v___f_2716_, 5, v_x_2698_);
lean_closure_set(v___f_2716_, 6, v___f_2699_);
v___x_2717_ = lean_unsigned_to_nat(0u);
v___x_2718_ = 0;
v___x_2719_ = l_Std_CancellationContext_fork(v_a_2700_);
if (v_isShared_2715_ == 0)
{
lean_ctor_set(v___x_2714_, 0, v___x_2719_);
v___x_2721_ = v___x_2714_;
goto v_reusejp_2720_;
}
else
{
lean_object* v_reuseFailAlloc_2724_; 
v_reuseFailAlloc_2724_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2724_, 0, v___x_2719_);
v___x_2721_ = v_reuseFailAlloc_2724_;
goto v_reusejp_2720_;
}
v_reusejp_2720_:
{
lean_object* v___x_2722_; lean_object* v___x_2723_; 
v___x_2722_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2722_, 0, v___x_2721_);
v___x_2723_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2717_, v___x_2718_, v___x_2722_, v___f_2716_);
return v___x_2723_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__8___boxed(lean_object* v___f_2726_, lean_object* v_y_2727_, lean_object* v_prio_2728_, lean_object* v___f_2729_, lean_object* v_x_2730_, lean_object* v___f_2731_, lean_object* v_a_2732_, lean_object* v_x_2733_, lean_object* v___y_2734_){
_start:
{
lean_object* v_res_2735_; 
v_res_2735_ = l_Std_Async_ContextAsync_race___redArg___lam__8(v___f_2726_, v_y_2727_, v_prio_2728_, v___f_2729_, v_x_2730_, v___f_2731_, v_a_2732_, v_x_2733_);
return v_res_2735_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__9(lean_object* v___f_2736_, lean_object* v_y_2737_, lean_object* v_prio_2738_, lean_object* v___f_2739_, lean_object* v_x_2740_, lean_object* v___f_2741_, lean_object* v_x_2742_){
_start:
{
if (lean_obj_tag(v_x_2742_) == 0)
{
lean_object* v_a_2744_; lean_object* v___x_2746_; uint8_t v_isShared_2747_; uint8_t v_isSharedCheck_2752_; 
lean_dec_ref(v___f_2741_);
lean_dec_ref(v_x_2740_);
lean_dec_ref(v___f_2739_);
lean_dec(v_prio_2738_);
lean_dec_ref(v_y_2737_);
lean_dec_ref(v___f_2736_);
v_a_2744_ = lean_ctor_get(v_x_2742_, 0);
v_isSharedCheck_2752_ = !lean_is_exclusive(v_x_2742_);
if (v_isSharedCheck_2752_ == 0)
{
v___x_2746_ = v_x_2742_;
v_isShared_2747_ = v_isSharedCheck_2752_;
goto v_resetjp_2745_;
}
else
{
lean_inc(v_a_2744_);
lean_dec(v_x_2742_);
v___x_2746_ = lean_box(0);
v_isShared_2747_ = v_isSharedCheck_2752_;
goto v_resetjp_2745_;
}
v_resetjp_2745_:
{
lean_object* v___x_2749_; 
if (v_isShared_2747_ == 0)
{
v___x_2749_ = v___x_2746_;
goto v_reusejp_2748_;
}
else
{
lean_object* v_reuseFailAlloc_2751_; 
v_reuseFailAlloc_2751_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2751_, 0, v_a_2744_);
v___x_2749_ = v_reuseFailAlloc_2751_;
goto v_reusejp_2748_;
}
v_reusejp_2748_:
{
lean_object* v___x_2750_; 
v___x_2750_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2750_, 0, v___x_2749_);
return v___x_2750_;
}
}
}
else
{
lean_object* v_a_2753_; lean_object* v___x_2755_; uint8_t v_isShared_2756_; uint8_t v_isSharedCheck_2766_; 
v_a_2753_ = lean_ctor_get(v_x_2742_, 0);
v_isSharedCheck_2766_ = !lean_is_exclusive(v_x_2742_);
if (v_isSharedCheck_2766_ == 0)
{
v___x_2755_ = v_x_2742_;
v_isShared_2756_ = v_isSharedCheck_2766_;
goto v_resetjp_2754_;
}
else
{
lean_inc(v_a_2753_);
lean_dec(v_x_2742_);
v___x_2755_ = lean_box(0);
v_isShared_2756_ = v_isSharedCheck_2766_;
goto v_resetjp_2754_;
}
v_resetjp_2754_:
{
lean_object* v___f_2757_; lean_object* v___x_2758_; uint8_t v___x_2759_; lean_object* v___x_2760_; lean_object* v___x_2762_; 
lean_inc(v_a_2753_);
v___f_2757_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__8___boxed), 9, 7);
lean_closure_set(v___f_2757_, 0, v___f_2736_);
lean_closure_set(v___f_2757_, 1, v_y_2737_);
lean_closure_set(v___f_2757_, 2, v_prio_2738_);
lean_closure_set(v___f_2757_, 3, v___f_2739_);
lean_closure_set(v___f_2757_, 4, v_x_2740_);
lean_closure_set(v___f_2757_, 5, v___f_2741_);
lean_closure_set(v___f_2757_, 6, v_a_2753_);
v___x_2758_ = lean_unsigned_to_nat(0u);
v___x_2759_ = 0;
v___x_2760_ = l_Std_CancellationContext_fork(v_a_2753_);
if (v_isShared_2756_ == 0)
{
lean_ctor_set(v___x_2755_, 0, v___x_2760_);
v___x_2762_ = v___x_2755_;
goto v_reusejp_2761_;
}
else
{
lean_object* v_reuseFailAlloc_2765_; 
v_reuseFailAlloc_2765_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2765_, 0, v___x_2760_);
v___x_2762_ = v_reuseFailAlloc_2765_;
goto v_reusejp_2761_;
}
v_reusejp_2761_:
{
lean_object* v___x_2763_; lean_object* v___x_2764_; 
v___x_2763_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2763_, 0, v___x_2762_);
v___x_2764_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2758_, v___x_2759_, v___x_2763_, v___f_2757_);
return v___x_2764_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__9___boxed(lean_object* v___f_2767_, lean_object* v_y_2768_, lean_object* v_prio_2769_, lean_object* v___f_2770_, lean_object* v_x_2771_, lean_object* v___f_2772_, lean_object* v_x_2773_, lean_object* v___y_2774_){
_start:
{
lean_object* v_res_2775_; 
v_res_2775_ = l_Std_Async_ContextAsync_race___redArg___lam__9(v___f_2767_, v_y_2768_, v_prio_2769_, v___f_2770_, v_x_2771_, v___f_2772_, v_x_2773_);
return v_res_2775_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg(lean_object* v_x_2776_, lean_object* v_y_2777_, lean_object* v_prio_2778_, lean_object* v_a_2779_){
_start:
{
lean_object* v___f_2781_; lean_object* v___f_2782_; lean_object* v___f_2783_; lean_object* v___x_2784_; uint8_t v___x_2785_; lean_object* v___x_2786_; lean_object* v___x_2787_; lean_object* v___x_2788_; 
v___f_2781_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_2782_ = ((lean_object*)(l_Std_Async_ContextAsync_raceAll___redArg___closed__0));
v___f_2783_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__9___boxed), 8, 6);
lean_closure_set(v___f_2783_, 0, v___f_2782_);
lean_closure_set(v___f_2783_, 1, v_y_2777_);
lean_closure_set(v___f_2783_, 2, v_prio_2778_);
lean_closure_set(v___f_2783_, 3, v___f_2781_);
lean_closure_set(v___f_2783_, 4, v_x_2776_);
lean_closure_set(v___f_2783_, 5, v___f_2781_);
v___x_2784_ = lean_unsigned_to_nat(0u);
v___x_2785_ = 0;
lean_inc_ref(v_a_2779_);
v___x_2786_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2786_, 0, v_a_2779_);
v___x_2787_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2787_, 0, v___x_2786_);
v___x_2788_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2784_, v___x_2785_, v___x_2787_, v___f_2783_);
return v___x_2788_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___boxed(lean_object* v_x_2789_, lean_object* v_y_2790_, lean_object* v_prio_2791_, lean_object* v_a_2792_, lean_object* v_a_2793_){
_start:
{
lean_object* v_res_2794_; 
v_res_2794_ = l_Std_Async_ContextAsync_race___redArg(v_x_2789_, v_y_2790_, v_prio_2791_, v_a_2792_);
lean_dec_ref(v_a_2792_);
return v_res_2794_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race(lean_object* v_00_u03b1_2795_, lean_object* v_inst_2796_, lean_object* v_x_2797_, lean_object* v_y_2798_, lean_object* v_prio_2799_, lean_object* v_a_2800_){
_start:
{
lean_object* v___f_2802_; lean_object* v___f_2803_; lean_object* v___f_2804_; lean_object* v___x_2805_; uint8_t v___x_2806_; lean_object* v___x_2807_; lean_object* v___x_2808_; lean_object* v___x_2809_; 
v___f_2802_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_2803_ = ((lean_object*)(l_Std_Async_ContextAsync_raceAll___redArg___closed__0));
v___f_2804_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__9___boxed), 8, 6);
lean_closure_set(v___f_2804_, 0, v___f_2803_);
lean_closure_set(v___f_2804_, 1, v_y_2798_);
lean_closure_set(v___f_2804_, 2, v_prio_2799_);
lean_closure_set(v___f_2804_, 3, v___f_2802_);
lean_closure_set(v___f_2804_, 4, v_x_2797_);
lean_closure_set(v___f_2804_, 5, v___f_2802_);
v___x_2805_ = lean_unsigned_to_nat(0u);
v___x_2806_ = 0;
lean_inc_ref(v_a_2800_);
v___x_2807_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2807_, 0, v_a_2800_);
v___x_2808_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2808_, 0, v___x_2807_);
v___x_2809_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2805_, v___x_2806_, v___x_2808_, v___f_2804_);
return v___x_2809_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___boxed(lean_object* v_00_u03b1_2810_, lean_object* v_inst_2811_, lean_object* v_x_2812_, lean_object* v_y_2813_, lean_object* v_prio_2814_, lean_object* v_a_2815_, lean_object* v_a_2816_){
_start:
{
lean_object* v_res_2817_; 
v_res_2817_ = l_Std_Async_ContextAsync_race(v_00_u03b1_2810_, v_inst_2811_, v_x_2812_, v_y_2813_, v_prio_2814_, v_a_2815_);
lean_dec_ref(v_a_2815_);
lean_dec(v_inst_2811_);
return v_res_2817_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Selector_cancelled(lean_object* v_a_2818_){
_start:
{
lean_object* v___f_2820_; lean_object* v___x_2821_; uint8_t v___x_2822_; lean_object* v___x_2823_; lean_object* v___x_2824_; lean_object* v___x_2825_; 
v___f_2820_ = ((lean_object*)(l_Std_Async_ContextAsync_doneSelector___closed__0));
v___x_2821_ = lean_unsigned_to_nat(0u);
v___x_2822_ = 0;
lean_inc_ref(v_a_2818_);
v___x_2823_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2823_, 0, v_a_2818_);
v___x_2824_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2824_, 0, v___x_2823_);
v___x_2825_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2821_, v___x_2822_, v___x_2824_, v___f_2820_);
return v___x_2825_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Selector_cancelled___boxed(lean_object* v_a_2826_, lean_object* v_a_2827_){
_start:
{
lean_object* v_res_2828_; 
v_res_2828_ = l_Std_Async_Selector_cancelled(v_a_2826_);
lean_dec_ref(v_a_2826_);
return v_res_2828_;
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
