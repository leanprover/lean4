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
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_isCancelled(lean_object* v_a_154_){
_start:
{
lean_object* v___f_156_; lean_object* v___x_157_; uint8_t v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; 
v___f_156_ = ((lean_object*)(l_Std_Async_ContextAsync_isCancelled___closed__0));
v___x_157_ = lean_unsigned_to_nat(0u);
v___x_158_ = 0;
lean_inc_ref(v_a_154_);
v___x_159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_159_, 0, v_a_154_);
v___x_160_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_160_, 0, v___x_159_);
v___x_161_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_157_, v___x_158_, v___x_160_, v___f_156_);
return v___x_161_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_isCancelled___boxed(lean_object* v_a_162_, lean_object* v_a_163_){
_start:
{
lean_object* v_res_164_; 
v_res_164_ = l_Std_Async_ContextAsync_isCancelled(v_a_162_);
lean_dec_ref(v_a_162_);
return v_res_164_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_getCancellationReason___lam__0(lean_object* v_x_165_){
_start:
{
if (lean_obj_tag(v_x_165_) == 0)
{
lean_object* v_a_167_; lean_object* v___x_169_; uint8_t v_isShared_170_; uint8_t v_isSharedCheck_175_; 
v_a_167_ = lean_ctor_get(v_x_165_, 0);
v_isSharedCheck_175_ = !lean_is_exclusive(v_x_165_);
if (v_isSharedCheck_175_ == 0)
{
v___x_169_ = v_x_165_;
v_isShared_170_ = v_isSharedCheck_175_;
goto v_resetjp_168_;
}
else
{
lean_inc(v_a_167_);
lean_dec(v_x_165_);
v___x_169_ = lean_box(0);
v_isShared_170_ = v_isSharedCheck_175_;
goto v_resetjp_168_;
}
v_resetjp_168_:
{
lean_object* v___x_172_; 
if (v_isShared_170_ == 0)
{
v___x_172_ = v___x_169_;
goto v_reusejp_171_;
}
else
{
lean_object* v_reuseFailAlloc_174_; 
v_reuseFailAlloc_174_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_174_, 0, v_a_167_);
v___x_172_ = v_reuseFailAlloc_174_;
goto v_reusejp_171_;
}
v_reusejp_171_:
{
lean_object* v___x_173_; 
v___x_173_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_173_, 0, v___x_172_);
return v___x_173_;
}
}
}
else
{
lean_object* v_a_176_; lean_object* v___x_178_; uint8_t v_isShared_179_; uint8_t v_isSharedCheck_186_; 
v_a_176_ = lean_ctor_get(v_x_165_, 0);
v_isSharedCheck_186_ = !lean_is_exclusive(v_x_165_);
if (v_isSharedCheck_186_ == 0)
{
v___x_178_ = v_x_165_;
v_isShared_179_ = v_isSharedCheck_186_;
goto v_resetjp_177_;
}
else
{
lean_inc(v_a_176_);
lean_dec(v_x_165_);
v___x_178_ = lean_box(0);
v_isShared_179_ = v_isSharedCheck_186_;
goto v_resetjp_177_;
}
v_resetjp_177_:
{
lean_object* v_token_180_; lean_object* v___x_181_; lean_object* v___x_183_; 
v_token_180_ = lean_ctor_get(v_a_176_, 1);
lean_inc_ref(v_token_180_);
lean_dec(v_a_176_);
v___x_181_ = l_Std_CancellationToken_getCancellationReason(v_token_180_);
if (v_isShared_179_ == 0)
{
lean_ctor_set(v___x_178_, 0, v___x_181_);
v___x_183_ = v___x_178_;
goto v_reusejp_182_;
}
else
{
lean_object* v_reuseFailAlloc_185_; 
v_reuseFailAlloc_185_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_185_, 0, v___x_181_);
v___x_183_ = v_reuseFailAlloc_185_;
goto v_reusejp_182_;
}
v_reusejp_182_:
{
lean_object* v___x_184_; 
v___x_184_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_184_, 0, v___x_183_);
return v___x_184_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_getCancellationReason___lam__0___boxed(lean_object* v_x_187_, lean_object* v___y_188_){
_start:
{
lean_object* v_res_189_; 
v_res_189_ = l_Std_Async_ContextAsync_getCancellationReason___lam__0(v_x_187_);
return v_res_189_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_getCancellationReason(lean_object* v_a_191_){
_start:
{
lean_object* v___f_193_; lean_object* v___x_194_; uint8_t v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; 
v___f_193_ = ((lean_object*)(l_Std_Async_ContextAsync_getCancellationReason___closed__0));
v___x_194_ = lean_unsigned_to_nat(0u);
v___x_195_ = 0;
lean_inc_ref(v_a_191_);
v___x_196_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_196_, 0, v_a_191_);
v___x_197_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_197_, 0, v___x_196_);
v___x_198_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_194_, v___x_195_, v___x_197_, v___f_193_);
return v___x_198_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_getCancellationReason___boxed(lean_object* v_a_199_, lean_object* v_a_200_){
_start:
{
lean_object* v_res_201_; 
v_res_201_ = l_Std_Async_ContextAsync_getCancellationReason(v_a_199_);
lean_dec_ref(v_a_199_);
return v_res_201_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_cancel___lam__0(lean_object* v_reason_202_, lean_object* v_x_203_){
_start:
{
if (lean_obj_tag(v_x_203_) == 0)
{
lean_object* v_a_205_; lean_object* v___x_207_; uint8_t v_isShared_208_; uint8_t v_isSharedCheck_213_; 
lean_dec(v_reason_202_);
v_a_205_ = lean_ctor_get(v_x_203_, 0);
v_isSharedCheck_213_ = !lean_is_exclusive(v_x_203_);
if (v_isSharedCheck_213_ == 0)
{
v___x_207_ = v_x_203_;
v_isShared_208_ = v_isSharedCheck_213_;
goto v_resetjp_206_;
}
else
{
lean_inc(v_a_205_);
lean_dec(v_x_203_);
v___x_207_ = lean_box(0);
v_isShared_208_ = v_isSharedCheck_213_;
goto v_resetjp_206_;
}
v_resetjp_206_:
{
lean_object* v___x_210_; 
if (v_isShared_208_ == 0)
{
v___x_210_ = v___x_207_;
goto v_reusejp_209_;
}
else
{
lean_object* v_reuseFailAlloc_212_; 
v_reuseFailAlloc_212_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_212_, 0, v_a_205_);
v___x_210_ = v_reuseFailAlloc_212_;
goto v_reusejp_209_;
}
v_reusejp_209_:
{
lean_object* v___x_211_; 
v___x_211_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_211_, 0, v___x_210_);
return v___x_211_;
}
}
}
else
{
lean_object* v_a_214_; lean_object* v___x_216_; uint8_t v_isShared_217_; uint8_t v_isSharedCheck_223_; 
v_a_214_ = lean_ctor_get(v_x_203_, 0);
v_isSharedCheck_223_ = !lean_is_exclusive(v_x_203_);
if (v_isSharedCheck_223_ == 0)
{
v___x_216_ = v_x_203_;
v_isShared_217_ = v_isSharedCheck_223_;
goto v_resetjp_215_;
}
else
{
lean_inc(v_a_214_);
lean_dec(v_x_203_);
v___x_216_ = lean_box(0);
v_isShared_217_ = v_isSharedCheck_223_;
goto v_resetjp_215_;
}
v_resetjp_215_:
{
lean_object* v___x_218_; lean_object* v___x_220_; 
v___x_218_ = l_Std_CancellationContext_cancel(v_a_214_, v_reason_202_);
if (v_isShared_217_ == 0)
{
lean_ctor_set(v___x_216_, 0, v___x_218_);
v___x_220_ = v___x_216_;
goto v_reusejp_219_;
}
else
{
lean_object* v_reuseFailAlloc_222_; 
v_reuseFailAlloc_222_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_222_, 0, v___x_218_);
v___x_220_ = v_reuseFailAlloc_222_;
goto v_reusejp_219_;
}
v_reusejp_219_:
{
lean_object* v___x_221_; 
v___x_221_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_221_, 0, v___x_220_);
return v___x_221_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_cancel___lam__0___boxed(lean_object* v_reason_224_, lean_object* v_x_225_, lean_object* v___y_226_){
_start:
{
lean_object* v_res_227_; 
v_res_227_ = l_Std_Async_ContextAsync_cancel___lam__0(v_reason_224_, v_x_225_);
return v_res_227_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_cancel(lean_object* v_reason_228_, lean_object* v_a_229_){
_start:
{
lean_object* v___f_231_; lean_object* v___x_232_; uint8_t v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; 
v___f_231_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_cancel___lam__0___boxed), 3, 1);
lean_closure_set(v___f_231_, 0, v_reason_228_);
v___x_232_ = lean_unsigned_to_nat(0u);
v___x_233_ = 0;
lean_inc_ref(v_a_229_);
v___x_234_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_234_, 0, v_a_229_);
v___x_235_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_235_, 0, v___x_234_);
v___x_236_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_232_, v___x_233_, v___x_235_, v___f_231_);
return v___x_236_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_cancel___boxed(lean_object* v_reason_237_, lean_object* v_a_238_, lean_object* v_a_239_){
_start:
{
lean_object* v_res_240_; 
v_res_240_ = l_Std_Async_ContextAsync_cancel(v_reason_237_, v_a_238_);
lean_dec_ref(v_a_238_);
return v_res_240_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_doneSelector___lam__0(lean_object* v_x_241_){
_start:
{
if (lean_obj_tag(v_x_241_) == 0)
{
lean_object* v_a_243_; lean_object* v___x_245_; uint8_t v_isShared_246_; uint8_t v_isSharedCheck_251_; 
v_a_243_ = lean_ctor_get(v_x_241_, 0);
v_isSharedCheck_251_ = !lean_is_exclusive(v_x_241_);
if (v_isSharedCheck_251_ == 0)
{
v___x_245_ = v_x_241_;
v_isShared_246_ = v_isSharedCheck_251_;
goto v_resetjp_244_;
}
else
{
lean_inc(v_a_243_);
lean_dec(v_x_241_);
v___x_245_ = lean_box(0);
v_isShared_246_ = v_isSharedCheck_251_;
goto v_resetjp_244_;
}
v_resetjp_244_:
{
lean_object* v___x_248_; 
if (v_isShared_246_ == 0)
{
v___x_248_ = v___x_245_;
goto v_reusejp_247_;
}
else
{
lean_object* v_reuseFailAlloc_250_; 
v_reuseFailAlloc_250_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_250_, 0, v_a_243_);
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
else
{
lean_object* v_a_252_; lean_object* v___x_254_; uint8_t v_isShared_255_; uint8_t v_isSharedCheck_262_; 
v_a_252_ = lean_ctor_get(v_x_241_, 0);
v_isSharedCheck_262_ = !lean_is_exclusive(v_x_241_);
if (v_isSharedCheck_262_ == 0)
{
v___x_254_ = v_x_241_;
v_isShared_255_ = v_isSharedCheck_262_;
goto v_resetjp_253_;
}
else
{
lean_inc(v_a_252_);
lean_dec(v_x_241_);
v___x_254_ = lean_box(0);
v_isShared_255_ = v_isSharedCheck_262_;
goto v_resetjp_253_;
}
v_resetjp_253_:
{
lean_object* v_token_256_; lean_object* v___x_257_; lean_object* v___x_259_; 
v_token_256_ = lean_ctor_get(v_a_252_, 1);
lean_inc_ref(v_token_256_);
lean_dec(v_a_252_);
v___x_257_ = l_Std_CancellationToken_selector(v_token_256_);
if (v_isShared_255_ == 0)
{
lean_ctor_set(v___x_254_, 0, v___x_257_);
v___x_259_ = v___x_254_;
goto v_reusejp_258_;
}
else
{
lean_object* v_reuseFailAlloc_261_; 
v_reuseFailAlloc_261_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_261_, 0, v___x_257_);
v___x_259_ = v_reuseFailAlloc_261_;
goto v_reusejp_258_;
}
v_reusejp_258_:
{
lean_object* v___x_260_; 
v___x_260_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_260_, 0, v___x_259_);
return v___x_260_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_doneSelector___lam__0___boxed(lean_object* v_x_263_, lean_object* v___y_264_){
_start:
{
lean_object* v_res_265_; 
v_res_265_ = l_Std_Async_ContextAsync_doneSelector___lam__0(v_x_263_);
return v_res_265_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_doneSelector(lean_object* v_a_267_){
_start:
{
lean_object* v___f_269_; lean_object* v___x_270_; uint8_t v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; 
v___f_269_ = ((lean_object*)(l_Std_Async_ContextAsync_doneSelector___closed__0));
v___x_270_ = lean_unsigned_to_nat(0u);
v___x_271_ = 0;
lean_inc_ref(v_a_267_);
v___x_272_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_272_, 0, v_a_267_);
v___x_273_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_273_, 0, v___x_272_);
v___x_274_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_270_, v___x_271_, v___x_273_, v___f_269_);
return v___x_274_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_doneSelector___boxed(lean_object* v_a_275_, lean_object* v_a_276_){
_start:
{
lean_object* v_res_277_; 
v_res_277_ = l_Std_Async_ContextAsync_doneSelector(v_a_275_);
lean_dec_ref(v_a_275_);
return v_res_277_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_awaitCancellation___lam__0(lean_object* v_x_278_){
_start:
{
if (lean_obj_tag(v_x_278_) == 0)
{
lean_object* v_a_280_; lean_object* v___x_282_; uint8_t v_isShared_283_; uint8_t v_isSharedCheck_288_; 
v_a_280_ = lean_ctor_get(v_x_278_, 0);
v_isSharedCheck_288_ = !lean_is_exclusive(v_x_278_);
if (v_isSharedCheck_288_ == 0)
{
v___x_282_ = v_x_278_;
v_isShared_283_ = v_isSharedCheck_288_;
goto v_resetjp_281_;
}
else
{
lean_inc(v_a_280_);
lean_dec(v_x_278_);
v___x_282_ = lean_box(0);
v_isShared_283_ = v_isSharedCheck_288_;
goto v_resetjp_281_;
}
v_resetjp_281_:
{
lean_object* v___x_285_; 
if (v_isShared_283_ == 0)
{
v___x_285_ = v___x_282_;
goto v_reusejp_284_;
}
else
{
lean_object* v_reuseFailAlloc_287_; 
v_reuseFailAlloc_287_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_287_, 0, v_a_280_);
v___x_285_ = v_reuseFailAlloc_287_;
goto v_reusejp_284_;
}
v_reusejp_284_:
{
lean_object* v___x_286_; 
v___x_286_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_286_, 0, v___x_285_);
return v___x_286_;
}
}
}
else
{
lean_object* v_a_289_; lean_object* v___x_290_; 
v_a_289_ = lean_ctor_get(v_x_278_, 0);
lean_inc(v_a_289_);
lean_dec_ref_known(v_x_278_, 1);
v___x_290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_290_, 0, v_a_289_);
return v___x_290_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_awaitCancellation___lam__0___boxed(lean_object* v_x_291_, lean_object* v___y_292_){
_start:
{
lean_object* v_res_293_; 
v_res_293_ = l_Std_Async_ContextAsync_awaitCancellation___lam__0(v_x_291_);
return v_res_293_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_awaitCancellation___lam__1(lean_object* v___f_294_, lean_object* v_x_295_){
_start:
{
if (lean_obj_tag(v_x_295_) == 0)
{
lean_object* v_a_297_; lean_object* v___x_299_; uint8_t v_isShared_300_; uint8_t v_isSharedCheck_305_; 
lean_dec_ref(v___f_294_);
v_a_297_ = lean_ctor_get(v_x_295_, 0);
v_isSharedCheck_305_ = !lean_is_exclusive(v_x_295_);
if (v_isSharedCheck_305_ == 0)
{
v___x_299_ = v_x_295_;
v_isShared_300_ = v_isSharedCheck_305_;
goto v_resetjp_298_;
}
else
{
lean_inc(v_a_297_);
lean_dec(v_x_295_);
v___x_299_ = lean_box(0);
v_isShared_300_ = v_isSharedCheck_305_;
goto v_resetjp_298_;
}
v_resetjp_298_:
{
lean_object* v___x_302_; 
if (v_isShared_300_ == 0)
{
v___x_302_ = v___x_299_;
goto v_reusejp_301_;
}
else
{
lean_object* v_reuseFailAlloc_304_; 
v_reuseFailAlloc_304_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_304_, 0, v_a_297_);
v___x_302_ = v_reuseFailAlloc_304_;
goto v_reusejp_301_;
}
v_reusejp_301_:
{
lean_object* v___x_303_; 
v___x_303_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_303_, 0, v___x_302_);
return v___x_303_;
}
}
}
else
{
lean_object* v_a_306_; lean_object* v___x_308_; uint8_t v_isShared_309_; uint8_t v_isSharedCheck_326_; 
v_a_306_ = lean_ctor_get(v_x_295_, 0);
v_isSharedCheck_326_ = !lean_is_exclusive(v_x_295_);
if (v_isSharedCheck_326_ == 0)
{
v___x_308_ = v_x_295_;
v_isShared_309_ = v_isSharedCheck_326_;
goto v_resetjp_307_;
}
else
{
lean_inc(v_a_306_);
lean_dec(v_x_295_);
v___x_308_ = lean_box(0);
v_isShared_309_ = v_isSharedCheck_326_;
goto v_resetjp_307_;
}
v_resetjp_307_:
{
lean_object* v_token_310_; lean_object* v___x_311_; uint8_t v___x_312_; lean_object* v_val_314_; lean_object* v___x_317_; 
v_token_310_ = lean_ctor_get(v_a_306_, 1);
lean_inc_ref(v_token_310_);
lean_dec(v_a_306_);
v___x_311_ = lean_unsigned_to_nat(0u);
v___x_312_ = 0;
v___x_317_ = l_Std_CancellationToken_wait(v_token_310_);
if (lean_obj_tag(v___x_317_) == 0)
{
lean_object* v_a_318_; lean_object* v___x_320_; 
v_a_318_ = lean_ctor_get(v___x_317_, 0);
lean_inc(v_a_318_);
lean_dec_ref_known(v___x_317_, 1);
if (v_isShared_309_ == 0)
{
lean_ctor_set(v___x_308_, 0, v_a_318_);
v___x_320_ = v___x_308_;
goto v_reusejp_319_;
}
else
{
lean_object* v_reuseFailAlloc_321_; 
v_reuseFailAlloc_321_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_321_, 0, v_a_318_);
v___x_320_ = v_reuseFailAlloc_321_;
goto v_reusejp_319_;
}
v_reusejp_319_:
{
v_val_314_ = v___x_320_;
goto v___jp_313_;
}
}
else
{
lean_object* v_a_322_; lean_object* v___x_324_; 
v_a_322_ = lean_ctor_get(v___x_317_, 0);
lean_inc(v_a_322_);
lean_dec_ref_known(v___x_317_, 1);
if (v_isShared_309_ == 0)
{
lean_ctor_set_tag(v___x_308_, 0);
lean_ctor_set(v___x_308_, 0, v_a_322_);
v___x_324_ = v___x_308_;
goto v_reusejp_323_;
}
else
{
lean_object* v_reuseFailAlloc_325_; 
v_reuseFailAlloc_325_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_325_, 0, v_a_322_);
v___x_324_ = v_reuseFailAlloc_325_;
goto v_reusejp_323_;
}
v_reusejp_323_:
{
v_val_314_ = v___x_324_;
goto v___jp_313_;
}
}
v___jp_313_:
{
lean_object* v___x_315_; lean_object* v___x_316_; 
v___x_315_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_315_, 0, v_val_314_);
v___x_316_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_311_, v___x_312_, v___x_315_, v___f_294_);
return v___x_316_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_awaitCancellation___lam__1___boxed(lean_object* v___f_327_, lean_object* v_x_328_, lean_object* v___y_329_){
_start:
{
lean_object* v_res_330_; 
v_res_330_ = l_Std_Async_ContextAsync_awaitCancellation___lam__1(v___f_327_, v_x_328_);
return v_res_330_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_awaitCancellation(lean_object* v_a_334_){
_start:
{
lean_object* v___f_336_; lean_object* v___x_337_; uint8_t v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; 
v___f_336_ = ((lean_object*)(l_Std_Async_ContextAsync_awaitCancellation___closed__1));
v___x_337_ = lean_unsigned_to_nat(0u);
v___x_338_ = 0;
lean_inc_ref(v_a_334_);
v___x_339_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_339_, 0, v_a_334_);
v___x_340_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_340_, 0, v___x_339_);
v___x_341_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_337_, v___x_338_, v___x_340_, v___f_336_);
return v___x_341_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_awaitCancellation___boxed(lean_object* v_a_342_, lean_object* v_a_343_){
_start:
{
lean_object* v_res_344_; 
v_res_344_ = l_Std_Async_ContextAsync_awaitCancellation(v_a_342_);
lean_dec_ref(v_a_342_);
return v_res_344_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__0(lean_object* v_x_345_){
_start:
{
if (lean_obj_tag(v_x_345_) == 0)
{
lean_object* v_a_346_; lean_object* v___x_347_; 
v_a_346_ = lean_ctor_get(v_x_345_, 0);
lean_inc(v_a_346_);
lean_dec_ref_known(v_x_345_, 1);
v___x_347_ = lean_task_pure(v_a_346_);
return v___x_347_;
}
else
{
lean_object* v_a_348_; 
v_a_348_ = lean_ctor_get(v_x_345_, 0);
lean_inc_ref(v_a_348_);
lean_dec_ref_known(v_x_345_, 1);
return v_a_348_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__4(lean_object* v_x_349_, lean_object* v_x_350_){
_start:
{
if (lean_obj_tag(v_x_350_) == 0)
{
lean_object* v_a_352_; lean_object* v___x_354_; uint8_t v_isShared_355_; uint8_t v_isSharedCheck_360_; 
lean_dec_ref(v_x_349_);
v_a_352_ = lean_ctor_get(v_x_350_, 0);
v_isSharedCheck_360_ = !lean_is_exclusive(v_x_350_);
if (v_isSharedCheck_360_ == 0)
{
v___x_354_ = v_x_350_;
v_isShared_355_ = v_isSharedCheck_360_;
goto v_resetjp_353_;
}
else
{
lean_inc(v_a_352_);
lean_dec(v_x_350_);
v___x_354_ = lean_box(0);
v_isShared_355_ = v_isSharedCheck_360_;
goto v_resetjp_353_;
}
v_resetjp_353_:
{
lean_object* v___x_357_; 
if (v_isShared_355_ == 0)
{
v___x_357_ = v___x_354_;
goto v_reusejp_356_;
}
else
{
lean_object* v_reuseFailAlloc_359_; 
v_reuseFailAlloc_359_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_359_, 0, v_a_352_);
v___x_357_ = v_reuseFailAlloc_359_;
goto v_reusejp_356_;
}
v_reusejp_356_:
{
lean_object* v___x_358_; 
v___x_358_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_358_, 0, v___x_357_);
return v___x_358_;
}
}
}
else
{
lean_object* v___x_361_; 
lean_dec_ref_known(v_x_350_, 1);
v___x_361_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_361_, 0, v_x_349_);
return v___x_361_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__4___boxed(lean_object* v_x_362_, lean_object* v_x_363_, lean_object* v___y_364_){
_start:
{
lean_object* v_res_365_; 
v_res_365_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__4(v_x_362_, v_x_363_);
return v_res_365_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__1(lean_object* v_a_366_, lean_object* v_x_367_){
_start:
{
if (lean_obj_tag(v_x_367_) == 0)
{
lean_object* v___f_369_; lean_object* v___x_370_; lean_object* v___x_371_; uint8_t v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; 
v___f_369_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__4___boxed), 3, 1);
lean_closure_set(v___f_369_, 0, v_x_367_);
v___x_370_ = lean_box(2);
v___x_371_ = lean_unsigned_to_nat(0u);
v___x_372_ = 0;
v___x_373_ = l_Std_CancellationContext_cancel(v_a_366_, v___x_370_);
v___x_374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_374_, 0, v___x_373_);
v___x_375_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_375_, 0, v___x_374_);
v___x_376_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_371_, v___x_372_, v___x_375_, v___f_369_);
return v___x_376_;
}
else
{
lean_object* v___x_377_; 
lean_dec_ref(v_a_366_);
v___x_377_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_377_, 0, v_x_367_);
return v___x_377_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__1___boxed(lean_object* v_a_378_, lean_object* v_x_379_, lean_object* v___y_380_){
_start:
{
lean_object* v_res_381_; 
v_res_381_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__1(v_a_378_, v_x_379_);
return v_res_381_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__2(lean_object* v_x_382_, lean_object* v_a_383_, lean_object* v___f_384_){
_start:
{
lean_object* v___x_386_; uint8_t v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; 
v___x_386_ = lean_unsigned_to_nat(0u);
v___x_387_ = 0;
v___x_388_ = lean_apply_2(v_x_382_, v_a_383_, lean_box(0));
v___x_389_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_386_, v___x_387_, v___x_388_, v___f_384_);
return v___x_389_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__2___boxed(lean_object* v_x_390_, lean_object* v_a_391_, lean_object* v___f_392_, lean_object* v___y_393_){
_start:
{
lean_object* v_res_394_; 
v_res_394_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__2(v_x_390_, v_a_391_, v___f_392_);
return v_res_394_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__5(lean_object* v___f_395_, lean_object* v___f_396_, lean_object* v___f_397_){
_start:
{
lean_object* v___x_399_; lean_object* v___x_400_; uint8_t v___x_401_; lean_object* v___x_402_; lean_object* v___y_404_; 
v___x_399_ = lean_alloc_closure((void*)(l_Except_map), 5, 4);
lean_closure_set(v___x_399_, 0, lean_box(0));
lean_closure_set(v___x_399_, 1, lean_box(0));
lean_closure_set(v___x_399_, 2, lean_box(0));
lean_closure_set(v___x_399_, 3, v___f_395_);
v___x_400_ = lean_unsigned_to_nat(0u);
v___x_401_ = 0;
v___x_402_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___f_396_, v___f_397_, v___x_400_, v___x_401_);
if (lean_obj_tag(v___x_402_) == 0)
{
lean_object* v_a_406_; 
lean_dec_ref(v___x_399_);
v_a_406_ = lean_ctor_get(v___x_402_, 0);
lean_inc(v_a_406_);
lean_dec_ref_known(v___x_402_, 1);
if (lean_obj_tag(v_a_406_) == 0)
{
lean_object* v_a_407_; lean_object* v___x_409_; uint8_t v_isShared_410_; uint8_t v_isSharedCheck_414_; 
v_a_407_ = lean_ctor_get(v_a_406_, 0);
v_isSharedCheck_414_ = !lean_is_exclusive(v_a_406_);
if (v_isSharedCheck_414_ == 0)
{
v___x_409_ = v_a_406_;
v_isShared_410_ = v_isSharedCheck_414_;
goto v_resetjp_408_;
}
else
{
lean_inc(v_a_407_);
lean_dec(v_a_406_);
v___x_409_ = lean_box(0);
v_isShared_410_ = v_isSharedCheck_414_;
goto v_resetjp_408_;
}
v_resetjp_408_:
{
lean_object* v___x_412_; 
if (v_isShared_410_ == 0)
{
v___x_412_ = v___x_409_;
goto v_reusejp_411_;
}
else
{
lean_object* v_reuseFailAlloc_413_; 
v_reuseFailAlloc_413_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_413_, 0, v_a_407_);
v___x_412_ = v_reuseFailAlloc_413_;
goto v_reusejp_411_;
}
v_reusejp_411_:
{
v___y_404_ = v___x_412_;
goto v___jp_403_;
}
}
}
else
{
lean_object* v_a_415_; lean_object* v___x_417_; uint8_t v_isShared_418_; uint8_t v_isSharedCheck_423_; 
v_a_415_ = lean_ctor_get(v_a_406_, 0);
v_isSharedCheck_423_ = !lean_is_exclusive(v_a_406_);
if (v_isSharedCheck_423_ == 0)
{
v___x_417_ = v_a_406_;
v_isShared_418_ = v_isSharedCheck_423_;
goto v_resetjp_416_;
}
else
{
lean_inc(v_a_415_);
lean_dec(v_a_406_);
v___x_417_ = lean_box(0);
v_isShared_418_ = v_isSharedCheck_423_;
goto v_resetjp_416_;
}
v_resetjp_416_:
{
lean_object* v_fst_419_; lean_object* v___x_421_; 
v_fst_419_ = lean_ctor_get(v_a_415_, 0);
lean_inc(v_fst_419_);
lean_dec(v_a_415_);
if (v_isShared_418_ == 0)
{
lean_ctor_set(v___x_417_, 0, v_fst_419_);
v___x_421_ = v___x_417_;
goto v_reusejp_420_;
}
else
{
lean_object* v_reuseFailAlloc_422_; 
v_reuseFailAlloc_422_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_422_, 0, v_fst_419_);
v___x_421_ = v_reuseFailAlloc_422_;
goto v_reusejp_420_;
}
v_reusejp_420_:
{
v___y_404_ = v___x_421_;
goto v___jp_403_;
}
}
}
}
else
{
lean_object* v_a_424_; lean_object* v___x_426_; uint8_t v_isShared_427_; uint8_t v_isSharedCheck_432_; 
v_a_424_ = lean_ctor_get(v___x_402_, 0);
v_isSharedCheck_432_ = !lean_is_exclusive(v___x_402_);
if (v_isSharedCheck_432_ == 0)
{
v___x_426_ = v___x_402_;
v_isShared_427_ = v_isSharedCheck_432_;
goto v_resetjp_425_;
}
else
{
lean_inc(v_a_424_);
lean_dec(v___x_402_);
v___x_426_ = lean_box(0);
v_isShared_427_ = v_isSharedCheck_432_;
goto v_resetjp_425_;
}
v_resetjp_425_:
{
lean_object* v___x_428_; lean_object* v___x_430_; 
v___x_428_ = lean_task_map(v___x_399_, v_a_424_, v___x_400_, v___x_401_);
if (v_isShared_427_ == 0)
{
lean_ctor_set(v___x_426_, 0, v___x_428_);
v___x_430_ = v___x_426_;
goto v_reusejp_429_;
}
else
{
lean_object* v_reuseFailAlloc_431_; 
v_reuseFailAlloc_431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_431_, 0, v___x_428_);
v___x_430_ = v_reuseFailAlloc_431_;
goto v_reusejp_429_;
}
v_reusejp_429_:
{
return v___x_430_;
}
}
}
v___jp_403_:
{
lean_object* v___x_405_; 
v___x_405_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_405_, 0, v___y_404_);
return v___x_405_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__5___boxed(lean_object* v___f_433_, lean_object* v___f_434_, lean_object* v___f_435_, lean_object* v___y_436_){
_start:
{
lean_object* v_res_437_; 
v_res_437_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__5(v___f_433_, v___f_434_, v___f_435_);
return v_res_437_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__6(lean_object* v_a_438_, lean_object* v___x_439_, lean_object* v_x_440_){
_start:
{
if (lean_obj_tag(v_x_440_) == 0)
{
lean_object* v___f_442_; lean_object* v___x_443_; uint8_t v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; 
v___f_442_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__4___boxed), 3, 1);
lean_closure_set(v___f_442_, 0, v_x_440_);
v___x_443_ = lean_unsigned_to_nat(0u);
v___x_444_ = 0;
v___x_445_ = l_Std_CancellationContext_cancel(v_a_438_, v___x_439_);
v___x_446_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_446_, 0, v___x_445_);
v___x_447_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_447_, 0, v___x_446_);
v___x_448_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_443_, v___x_444_, v___x_447_, v___f_442_);
return v___x_448_;
}
else
{
lean_object* v___x_449_; 
lean_dec(v___x_439_);
lean_dec_ref(v_a_438_);
v___x_449_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_449_, 0, v_x_440_);
return v___x_449_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__6___boxed(lean_object* v_a_450_, lean_object* v___x_451_, lean_object* v_x_452_, lean_object* v___y_453_){
_start:
{
lean_object* v_res_454_; 
v_res_454_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__6(v_a_450_, v___x_451_, v_x_452_);
return v_res_454_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__3(lean_object* v_y_455_, lean_object* v_a_456_, lean_object* v___f_457_){
_start:
{
lean_object* v___x_459_; uint8_t v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; 
v___x_459_ = lean_unsigned_to_nat(0u);
v___x_460_ = 0;
v___x_461_ = lean_apply_2(v_y_455_, v_a_456_, lean_box(0));
v___x_462_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_459_, v___x_460_, v___x_461_, v___f_457_);
return v___x_462_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__3___boxed(lean_object* v_y_463_, lean_object* v_a_464_, lean_object* v___f_465_, lean_object* v___y_466_){
_start:
{
lean_object* v_res_467_; 
v_res_467_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__3(v_y_463_, v_a_464_, v___f_465_);
return v_res_467_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__9(lean_object* v_a_468_, lean_object* v_x_469_){
_start:
{
if (lean_obj_tag(v_x_469_) == 0)
{
lean_object* v_a_471_; lean_object* v___x_473_; uint8_t v_isShared_474_; uint8_t v_isSharedCheck_479_; 
lean_dec(v_a_468_);
v_a_471_ = lean_ctor_get(v_x_469_, 0);
v_isSharedCheck_479_ = !lean_is_exclusive(v_x_469_);
if (v_isSharedCheck_479_ == 0)
{
v___x_473_ = v_x_469_;
v_isShared_474_ = v_isSharedCheck_479_;
goto v_resetjp_472_;
}
else
{
lean_inc(v_a_471_);
lean_dec(v_x_469_);
v___x_473_ = lean_box(0);
v_isShared_474_ = v_isSharedCheck_479_;
goto v_resetjp_472_;
}
v_resetjp_472_:
{
lean_object* v___x_476_; 
if (v_isShared_474_ == 0)
{
v___x_476_ = v___x_473_;
goto v_reusejp_475_;
}
else
{
lean_object* v_reuseFailAlloc_478_; 
v_reuseFailAlloc_478_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_478_, 0, v_a_471_);
v___x_476_ = v_reuseFailAlloc_478_;
goto v_reusejp_475_;
}
v_reusejp_475_:
{
lean_object* v___x_477_; 
v___x_477_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_477_, 0, v___x_476_);
return v___x_477_;
}
}
}
else
{
lean_object* v_a_480_; lean_object* v___x_482_; uint8_t v_isShared_483_; uint8_t v_isSharedCheck_489_; 
v_a_480_ = lean_ctor_get(v_x_469_, 0);
v_isSharedCheck_489_ = !lean_is_exclusive(v_x_469_);
if (v_isSharedCheck_489_ == 0)
{
v___x_482_ = v_x_469_;
v_isShared_483_ = v_isSharedCheck_489_;
goto v_resetjp_481_;
}
else
{
lean_inc(v_a_480_);
lean_dec(v_x_469_);
v___x_482_ = lean_box(0);
v_isShared_483_ = v_isSharedCheck_489_;
goto v_resetjp_481_;
}
v_resetjp_481_:
{
lean_object* v___x_484_; lean_object* v___x_486_; 
v___x_484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_484_, 0, v_a_468_);
lean_ctor_set(v___x_484_, 1, v_a_480_);
if (v_isShared_483_ == 0)
{
lean_ctor_set(v___x_482_, 0, v___x_484_);
v___x_486_ = v___x_482_;
goto v_reusejp_485_;
}
else
{
lean_object* v_reuseFailAlloc_488_; 
v_reuseFailAlloc_488_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_488_, 0, v___x_484_);
v___x_486_ = v_reuseFailAlloc_488_;
goto v_reusejp_485_;
}
v_reusejp_485_:
{
lean_object* v___x_487_; 
v___x_487_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_487_, 0, v___x_486_);
return v___x_487_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__9___boxed(lean_object* v_a_490_, lean_object* v_x_491_, lean_object* v___y_492_){
_start:
{
lean_object* v_res_493_; 
v_res_493_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__9(v_a_490_, v_x_491_);
return v_res_493_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__7(lean_object* v_a_494_, lean_object* v_x_495_){
_start:
{
if (lean_obj_tag(v_x_495_) == 0)
{
lean_object* v_a_497_; lean_object* v___x_499_; uint8_t v_isShared_500_; uint8_t v_isSharedCheck_505_; 
lean_dec_ref(v_a_494_);
v_a_497_ = lean_ctor_get(v_x_495_, 0);
v_isSharedCheck_505_ = !lean_is_exclusive(v_x_495_);
if (v_isSharedCheck_505_ == 0)
{
v___x_499_ = v_x_495_;
v_isShared_500_ = v_isSharedCheck_505_;
goto v_resetjp_498_;
}
else
{
lean_inc(v_a_497_);
lean_dec(v_x_495_);
v___x_499_ = lean_box(0);
v_isShared_500_ = v_isSharedCheck_505_;
goto v_resetjp_498_;
}
v_resetjp_498_:
{
lean_object* v___x_502_; 
if (v_isShared_500_ == 0)
{
v___x_502_ = v___x_499_;
goto v_reusejp_501_;
}
else
{
lean_object* v_reuseFailAlloc_504_; 
v_reuseFailAlloc_504_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_504_, 0, v_a_497_);
v___x_502_ = v_reuseFailAlloc_504_;
goto v_reusejp_501_;
}
v_reusejp_501_:
{
lean_object* v___x_503_; 
v___x_503_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_503_, 0, v___x_502_);
return v___x_503_;
}
}
}
else
{
lean_object* v_a_506_; lean_object* v___f_507_; lean_object* v___x_508_; uint8_t v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; 
v_a_506_ = lean_ctor_get(v_x_495_, 0);
lean_inc(v_a_506_);
lean_dec_ref_known(v_x_495_, 1);
v___f_507_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__9___boxed), 3, 1);
lean_closure_set(v___f_507_, 0, v_a_506_);
v___x_508_ = lean_unsigned_to_nat(0u);
v___x_509_ = 0;
v___x_510_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_510_, 0, v_a_494_);
v___x_511_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_508_, v___x_509_, v___x_510_, v___f_507_);
return v___x_511_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__7___boxed(lean_object* v_a_512_, lean_object* v_x_513_, lean_object* v___y_514_){
_start:
{
lean_object* v_res_515_; 
v_res_515_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__7(v_a_512_, v_x_513_);
return v_res_515_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__8(lean_object* v_a_516_, lean_object* v_x_517_){
_start:
{
if (lean_obj_tag(v_x_517_) == 0)
{
lean_object* v_a_519_; lean_object* v___x_521_; uint8_t v_isShared_522_; uint8_t v_isSharedCheck_527_; 
lean_dec_ref(v_a_516_);
v_a_519_ = lean_ctor_get(v_x_517_, 0);
v_isSharedCheck_527_ = !lean_is_exclusive(v_x_517_);
if (v_isSharedCheck_527_ == 0)
{
v___x_521_ = v_x_517_;
v_isShared_522_ = v_isSharedCheck_527_;
goto v_resetjp_520_;
}
else
{
lean_inc(v_a_519_);
lean_dec(v_x_517_);
v___x_521_ = lean_box(0);
v_isShared_522_ = v_isSharedCheck_527_;
goto v_resetjp_520_;
}
v_resetjp_520_:
{
lean_object* v___x_524_; 
if (v_isShared_522_ == 0)
{
v___x_524_ = v___x_521_;
goto v_reusejp_523_;
}
else
{
lean_object* v_reuseFailAlloc_526_; 
v_reuseFailAlloc_526_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_526_, 0, v_a_519_);
v___x_524_ = v_reuseFailAlloc_526_;
goto v_reusejp_523_;
}
v_reusejp_523_:
{
lean_object* v___x_525_; 
v___x_525_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_525_, 0, v___x_524_);
return v___x_525_;
}
}
}
else
{
lean_object* v_a_528_; lean_object* v___f_529_; lean_object* v___x_530_; uint8_t v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; 
v_a_528_ = lean_ctor_get(v_x_517_, 0);
lean_inc(v_a_528_);
lean_dec_ref_known(v_x_517_, 1);
v___f_529_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__7___boxed), 3, 1);
lean_closure_set(v___f_529_, 0, v_a_528_);
v___x_530_ = lean_unsigned_to_nat(0u);
v___x_531_ = 0;
v___x_532_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_532_, 0, v_a_516_);
v___x_533_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_530_, v___x_531_, v___x_532_, v___f_529_);
return v___x_533_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__8___boxed(lean_object* v_a_534_, lean_object* v_x_535_, lean_object* v___y_536_){
_start:
{
lean_object* v_res_537_; 
v_res_537_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__8(v_a_534_, v_x_535_);
return v_res_537_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__10(lean_object* v___f_538_, lean_object* v_prio_539_, lean_object* v___f_540_, lean_object* v_x_541_){
_start:
{
if (lean_obj_tag(v_x_541_) == 0)
{
lean_object* v_a_543_; lean_object* v___x_545_; uint8_t v_isShared_546_; uint8_t v_isSharedCheck_551_; 
lean_dec_ref(v___f_540_);
lean_dec(v_prio_539_);
lean_dec_ref(v___f_538_);
v_a_543_ = lean_ctor_get(v_x_541_, 0);
v_isSharedCheck_551_ = !lean_is_exclusive(v_x_541_);
if (v_isSharedCheck_551_ == 0)
{
v___x_545_ = v_x_541_;
v_isShared_546_ = v_isSharedCheck_551_;
goto v_resetjp_544_;
}
else
{
lean_inc(v_a_543_);
lean_dec(v_x_541_);
v___x_545_ = lean_box(0);
v_isShared_546_ = v_isSharedCheck_551_;
goto v_resetjp_544_;
}
v_resetjp_544_:
{
lean_object* v___x_548_; 
if (v_isShared_546_ == 0)
{
v___x_548_ = v___x_545_;
goto v_reusejp_547_;
}
else
{
lean_object* v_reuseFailAlloc_550_; 
v_reuseFailAlloc_550_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_550_, 0, v_a_543_);
v___x_548_ = v_reuseFailAlloc_550_;
goto v_reusejp_547_;
}
v_reusejp_547_:
{
lean_object* v___x_549_; 
v___x_549_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_549_, 0, v___x_548_);
return v___x_549_;
}
}
}
else
{
lean_object* v_a_552_; lean_object* v___x_554_; uint8_t v_isShared_555_; uint8_t v_isSharedCheck_568_; 
v_a_552_ = lean_ctor_get(v_x_541_, 0);
v_isSharedCheck_568_ = !lean_is_exclusive(v_x_541_);
if (v_isSharedCheck_568_ == 0)
{
v___x_554_ = v_x_541_;
v_isShared_555_ = v_isSharedCheck_568_;
goto v_resetjp_553_;
}
else
{
lean_inc(v_a_552_);
lean_dec(v_x_541_);
v___x_554_ = lean_box(0);
v_isShared_555_ = v_isSharedCheck_568_;
goto v_resetjp_553_;
}
v_resetjp_553_:
{
lean_object* v___f_556_; lean_object* v___x_557_; uint8_t v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; uint8_t v___x_561_; lean_object* v___x_562_; lean_object* v___x_564_; 
v___f_556_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__8___boxed), 3, 1);
lean_closure_set(v___f_556_, 0, v_a_552_);
v___x_557_ = lean_unsigned_to_nat(0u);
v___x_558_ = 0;
v___x_559_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_559_, 0, lean_box(0));
lean_closure_set(v___x_559_, 1, v___f_538_);
v___x_560_ = lean_io_as_task(v___x_559_, v_prio_539_);
v___x_561_ = 1;
v___x_562_ = lean_task_bind(v___x_560_, v___f_540_, v___x_557_, v___x_561_);
if (v_isShared_555_ == 0)
{
lean_ctor_set(v___x_554_, 0, v___x_562_);
v___x_564_ = v___x_554_;
goto v_reusejp_563_;
}
else
{
lean_object* v_reuseFailAlloc_567_; 
v_reuseFailAlloc_567_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_567_, 0, v___x_562_);
v___x_564_ = v_reuseFailAlloc_567_;
goto v_reusejp_563_;
}
v_reusejp_563_:
{
lean_object* v___x_565_; lean_object* v___x_566_; 
v___x_565_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_565_, 0, v___x_564_);
v___x_566_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_557_, v___x_558_, v___x_565_, v___f_556_);
return v___x_566_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__10___boxed(lean_object* v___f_569_, lean_object* v_prio_570_, lean_object* v___f_571_, lean_object* v_x_572_, lean_object* v___y_573_){
_start:
{
lean_object* v_res_574_; 
v_res_574_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__10(v___f_569_, v_prio_570_, v___f_571_, v_x_572_);
return v_res_574_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__11(lean_object* v_x_575_, lean_object* v_x_576_){
_start:
{
if (lean_obj_tag(v_x_576_) == 0)
{
lean_object* v_a_578_; lean_object* v___x_580_; uint8_t v_isShared_581_; uint8_t v_isSharedCheck_586_; 
lean_dec_ref(v_x_575_);
v_a_578_ = lean_ctor_get(v_x_576_, 0);
v_isSharedCheck_586_ = !lean_is_exclusive(v_x_576_);
if (v_isSharedCheck_586_ == 0)
{
v___x_580_ = v_x_576_;
v_isShared_581_ = v_isSharedCheck_586_;
goto v_resetjp_579_;
}
else
{
lean_inc(v_a_578_);
lean_dec(v_x_576_);
v___x_580_ = lean_box(0);
v_isShared_581_ = v_isSharedCheck_586_;
goto v_resetjp_579_;
}
v_resetjp_579_:
{
lean_object* v___x_583_; 
if (v_isShared_581_ == 0)
{
v___x_583_ = v___x_580_;
goto v_reusejp_582_;
}
else
{
lean_object* v_reuseFailAlloc_585_; 
v_reuseFailAlloc_585_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_585_, 0, v_a_578_);
v___x_583_ = v_reuseFailAlloc_585_;
goto v_reusejp_582_;
}
v_reusejp_582_:
{
lean_object* v___x_584_; 
v___x_584_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_584_, 0, v___x_583_);
return v___x_584_;
}
}
}
else
{
lean_object* v___x_587_; 
lean_dec_ref_known(v_x_576_, 1);
v___x_587_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_587_, 0, v_x_575_);
return v___x_587_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__11___boxed(lean_object* v_x_588_, lean_object* v_x_589_, lean_object* v___y_590_){
_start:
{
lean_object* v_res_591_; 
v_res_591_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__11(v_x_588_, v_x_589_);
return v_res_591_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__12(lean_object* v_a_592_, lean_object* v___x_593_, lean_object* v_x_594_){
_start:
{
if (lean_obj_tag(v_x_594_) == 0)
{
lean_object* v___x_596_; 
lean_dec(v___x_593_);
lean_dec_ref(v_a_592_);
v___x_596_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_596_, 0, v_x_594_);
return v___x_596_;
}
else
{
lean_object* v___f_597_; lean_object* v___x_598_; uint8_t v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; 
v___f_597_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__11___boxed), 3, 1);
lean_closure_set(v___f_597_, 0, v_x_594_);
v___x_598_ = lean_unsigned_to_nat(0u);
v___x_599_ = 0;
v___x_600_ = l_Std_CancellationContext_cancel(v_a_592_, v___x_593_);
v___x_601_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_601_, 0, v___x_600_);
v___x_602_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_602_, 0, v___x_601_);
v___x_603_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_598_, v___x_599_, v___x_602_, v___f_597_);
return v___x_603_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__12___boxed(lean_object* v_a_604_, lean_object* v___x_605_, lean_object* v_x_606_, lean_object* v___y_607_){
_start:
{
lean_object* v_res_608_; 
v_res_608_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__12(v_a_604_, v___x_605_, v_x_606_);
return v_res_608_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__13(lean_object* v_a_609_, lean_object* v___f_610_, lean_object* v___f_611_, lean_object* v_a_612_, lean_object* v_y_613_, lean_object* v___f_614_, lean_object* v_prio_615_, lean_object* v___f_616_, lean_object* v___f_617_, lean_object* v_x_618_){
_start:
{
if (lean_obj_tag(v_x_618_) == 0)
{
lean_object* v_a_620_; lean_object* v___x_622_; uint8_t v_isShared_623_; uint8_t v_isSharedCheck_628_; 
lean_dec_ref(v___f_617_);
lean_dec_ref(v___f_616_);
lean_dec(v_prio_615_);
lean_dec(v___f_614_);
lean_dec_ref(v_y_613_);
lean_dec_ref(v_a_612_);
lean_dec_ref(v___f_611_);
lean_dec(v___f_610_);
lean_dec_ref(v_a_609_);
v_a_620_ = lean_ctor_get(v_x_618_, 0);
v_isSharedCheck_628_ = !lean_is_exclusive(v_x_618_);
if (v_isSharedCheck_628_ == 0)
{
v___x_622_ = v_x_618_;
v_isShared_623_ = v_isSharedCheck_628_;
goto v_resetjp_621_;
}
else
{
lean_inc(v_a_620_);
lean_dec(v_x_618_);
v___x_622_ = lean_box(0);
v_isShared_623_ = v_isSharedCheck_628_;
goto v_resetjp_621_;
}
v_resetjp_621_:
{
lean_object* v___x_625_; 
if (v_isShared_623_ == 0)
{
v___x_625_ = v___x_622_;
goto v_reusejp_624_;
}
else
{
lean_object* v_reuseFailAlloc_627_; 
v_reuseFailAlloc_627_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_627_, 0, v_a_620_);
v___x_625_ = v_reuseFailAlloc_627_;
goto v_reusejp_624_;
}
v_reusejp_624_:
{
lean_object* v___x_626_; 
v___x_626_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_626_, 0, v___x_625_);
return v___x_626_;
}
}
}
else
{
lean_object* v_a_629_; lean_object* v___x_631_; uint8_t v_isShared_632_; uint8_t v_isSharedCheck_654_; 
v_a_629_ = lean_ctor_get(v_x_618_, 0);
v_isSharedCheck_654_ = !lean_is_exclusive(v_x_618_);
if (v_isSharedCheck_654_ == 0)
{
v___x_631_ = v_x_618_;
v_isShared_632_ = v_isSharedCheck_654_;
goto v_resetjp_630_;
}
else
{
lean_inc(v_a_629_);
lean_dec(v_x_618_);
v___x_631_ = lean_box(0);
v_isShared_632_ = v_isSharedCheck_654_;
goto v_resetjp_630_;
}
v_resetjp_630_:
{
lean_object* v___x_633_; lean_object* v___f_634_; lean_object* v___f_635_; lean_object* v___f_636_; lean_object* v___f_637_; lean_object* v___f_638_; lean_object* v___f_639_; lean_object* v___f_640_; lean_object* v___f_641_; lean_object* v___x_642_; uint8_t v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; uint8_t v___x_646_; lean_object* v___x_647_; lean_object* v___x_649_; 
v___x_633_ = lean_box(2);
v___f_634_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_run___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_634_, 0, v_a_609_);
lean_closure_set(v___f_634_, 1, v___x_633_);
v___f_635_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__5___boxed), 4, 3);
lean_closure_set(v___f_635_, 0, v___f_610_);
lean_closure_set(v___f_635_, 1, v___f_611_);
lean_closure_set(v___f_635_, 2, v___f_634_);
lean_inc_ref(v_a_612_);
v___f_636_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__6___boxed), 4, 2);
lean_closure_set(v___f_636_, 0, v_a_612_);
lean_closure_set(v___f_636_, 1, v___x_633_);
lean_inc(v_a_629_);
v___f_637_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__3___boxed), 4, 3);
lean_closure_set(v___f_637_, 0, v_y_613_);
lean_closure_set(v___f_637_, 1, v_a_629_);
lean_closure_set(v___f_637_, 2, v___f_636_);
v___f_638_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_run___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_638_, 0, v_a_629_);
lean_closure_set(v___f_638_, 1, v___x_633_);
v___f_639_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__5___boxed), 4, 3);
lean_closure_set(v___f_639_, 0, v___f_614_);
lean_closure_set(v___f_639_, 1, v___f_637_);
lean_closure_set(v___f_639_, 2, v___f_638_);
lean_inc(v_prio_615_);
v___f_640_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__10___boxed), 5, 3);
lean_closure_set(v___f_640_, 0, v___f_639_);
lean_closure_set(v___f_640_, 1, v_prio_615_);
lean_closure_set(v___f_640_, 2, v___f_616_);
v___f_641_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__12___boxed), 4, 2);
lean_closure_set(v___f_641_, 0, v_a_612_);
lean_closure_set(v___f_641_, 1, v___x_633_);
v___x_642_ = lean_unsigned_to_nat(0u);
v___x_643_ = 0;
v___x_644_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_644_, 0, lean_box(0));
lean_closure_set(v___x_644_, 1, v___f_635_);
v___x_645_ = lean_io_as_task(v___x_644_, v_prio_615_);
v___x_646_ = 1;
v___x_647_ = lean_task_bind(v___x_645_, v___f_617_, v___x_642_, v___x_646_);
if (v_isShared_632_ == 0)
{
lean_ctor_set(v___x_631_, 0, v___x_647_);
v___x_649_ = v___x_631_;
goto v_reusejp_648_;
}
else
{
lean_object* v_reuseFailAlloc_653_; 
v_reuseFailAlloc_653_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_653_, 0, v___x_647_);
v___x_649_ = v_reuseFailAlloc_653_;
goto v_reusejp_648_;
}
v_reusejp_648_:
{
lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; 
v___x_650_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_650_, 0, v___x_649_);
v___x_651_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_642_, v___x_643_, v___x_650_, v___f_640_);
v___x_652_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_642_, v___x_643_, v___x_651_, v___f_641_);
return v___x_652_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__13___boxed(lean_object* v_a_655_, lean_object* v___f_656_, lean_object* v___f_657_, lean_object* v_a_658_, lean_object* v_y_659_, lean_object* v___f_660_, lean_object* v_prio_661_, lean_object* v___f_662_, lean_object* v___f_663_, lean_object* v_x_664_, lean_object* v___y_665_){
_start:
{
lean_object* v_res_666_; 
v_res_666_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__13(v_a_655_, v___f_656_, v___f_657_, v_a_658_, v_y_659_, v___f_660_, v_prio_661_, v___f_662_, v___f_663_, v_x_664_);
return v_res_666_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__14(lean_object* v_x_667_, lean_object* v___f_668_, lean_object* v___f_669_, lean_object* v_a_670_, lean_object* v_y_671_, lean_object* v___f_672_, lean_object* v_prio_673_, lean_object* v___f_674_, lean_object* v___f_675_, lean_object* v_x_676_){
_start:
{
if (lean_obj_tag(v_x_676_) == 0)
{
lean_object* v_a_678_; lean_object* v___x_680_; uint8_t v_isShared_681_; uint8_t v_isSharedCheck_686_; 
lean_dec_ref(v___f_675_);
lean_dec_ref(v___f_674_);
lean_dec(v_prio_673_);
lean_dec(v___f_672_);
lean_dec_ref(v_y_671_);
lean_dec_ref(v_a_670_);
lean_dec(v___f_669_);
lean_dec_ref(v___f_668_);
lean_dec_ref(v_x_667_);
v_a_678_ = lean_ctor_get(v_x_676_, 0);
v_isSharedCheck_686_ = !lean_is_exclusive(v_x_676_);
if (v_isSharedCheck_686_ == 0)
{
v___x_680_ = v_x_676_;
v_isShared_681_ = v_isSharedCheck_686_;
goto v_resetjp_679_;
}
else
{
lean_inc(v_a_678_);
lean_dec(v_x_676_);
v___x_680_ = lean_box(0);
v_isShared_681_ = v_isSharedCheck_686_;
goto v_resetjp_679_;
}
v_resetjp_679_:
{
lean_object* v___x_683_; 
if (v_isShared_681_ == 0)
{
v___x_683_ = v___x_680_;
goto v_reusejp_682_;
}
else
{
lean_object* v_reuseFailAlloc_685_; 
v_reuseFailAlloc_685_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_685_, 0, v_a_678_);
v___x_683_ = v_reuseFailAlloc_685_;
goto v_reusejp_682_;
}
v_reusejp_682_:
{
lean_object* v___x_684_; 
v___x_684_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_684_, 0, v___x_683_);
return v___x_684_;
}
}
}
else
{
lean_object* v_a_687_; lean_object* v___x_689_; uint8_t v_isShared_690_; uint8_t v_isSharedCheck_701_; 
v_a_687_ = lean_ctor_get(v_x_676_, 0);
v_isSharedCheck_701_ = !lean_is_exclusive(v_x_676_);
if (v_isSharedCheck_701_ == 0)
{
v___x_689_ = v_x_676_;
v_isShared_690_ = v_isSharedCheck_701_;
goto v_resetjp_688_;
}
else
{
lean_inc(v_a_687_);
lean_dec(v_x_676_);
v___x_689_ = lean_box(0);
v_isShared_690_ = v_isSharedCheck_701_;
goto v_resetjp_688_;
}
v_resetjp_688_:
{
lean_object* v___f_691_; lean_object* v___f_692_; lean_object* v___x_693_; uint8_t v___x_694_; lean_object* v___x_695_; lean_object* v___x_697_; 
lean_inc(v_a_687_);
v___f_691_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__2___boxed), 4, 3);
lean_closure_set(v___f_691_, 0, v_x_667_);
lean_closure_set(v___f_691_, 1, v_a_687_);
lean_closure_set(v___f_691_, 2, v___f_668_);
lean_inc_ref(v_a_670_);
v___f_692_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__13___boxed), 11, 9);
lean_closure_set(v___f_692_, 0, v_a_687_);
lean_closure_set(v___f_692_, 1, v___f_669_);
lean_closure_set(v___f_692_, 2, v___f_691_);
lean_closure_set(v___f_692_, 3, v_a_670_);
lean_closure_set(v___f_692_, 4, v_y_671_);
lean_closure_set(v___f_692_, 5, v___f_672_);
lean_closure_set(v___f_692_, 6, v_prio_673_);
lean_closure_set(v___f_692_, 7, v___f_674_);
lean_closure_set(v___f_692_, 8, v___f_675_);
v___x_693_ = lean_unsigned_to_nat(0u);
v___x_694_ = 0;
v___x_695_ = l_Std_CancellationContext_fork(v_a_670_);
if (v_isShared_690_ == 0)
{
lean_ctor_set(v___x_689_, 0, v___x_695_);
v___x_697_ = v___x_689_;
goto v_reusejp_696_;
}
else
{
lean_object* v_reuseFailAlloc_700_; 
v_reuseFailAlloc_700_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_700_, 0, v___x_695_);
v___x_697_ = v_reuseFailAlloc_700_;
goto v_reusejp_696_;
}
v_reusejp_696_:
{
lean_object* v___x_698_; lean_object* v___x_699_; 
v___x_698_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_698_, 0, v___x_697_);
v___x_699_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_693_, v___x_694_, v___x_698_, v___f_692_);
return v___x_699_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__14___boxed(lean_object* v_x_702_, lean_object* v___f_703_, lean_object* v___f_704_, lean_object* v_a_705_, lean_object* v_y_706_, lean_object* v___f_707_, lean_object* v_prio_708_, lean_object* v___f_709_, lean_object* v___f_710_, lean_object* v_x_711_, lean_object* v___y_712_){
_start:
{
lean_object* v_res_713_; 
v_res_713_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__14(v_x_702_, v___f_703_, v___f_704_, v_a_705_, v_y_706_, v___f_707_, v_prio_708_, v___f_709_, v___f_710_, v_x_711_);
return v_res_713_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__15(lean_object* v_x_714_, lean_object* v___f_715_, lean_object* v_y_716_, lean_object* v___f_717_, lean_object* v_prio_718_, lean_object* v___f_719_, lean_object* v___f_720_, lean_object* v_x_721_){
_start:
{
if (lean_obj_tag(v_x_721_) == 0)
{
lean_object* v_a_723_; lean_object* v___x_725_; uint8_t v_isShared_726_; uint8_t v_isSharedCheck_731_; 
lean_dec_ref(v___f_720_);
lean_dec_ref(v___f_719_);
lean_dec(v_prio_718_);
lean_dec(v___f_717_);
lean_dec_ref(v_y_716_);
lean_dec(v___f_715_);
lean_dec_ref(v_x_714_);
v_a_723_ = lean_ctor_get(v_x_721_, 0);
v_isSharedCheck_731_ = !lean_is_exclusive(v_x_721_);
if (v_isSharedCheck_731_ == 0)
{
v___x_725_ = v_x_721_;
v_isShared_726_ = v_isSharedCheck_731_;
goto v_resetjp_724_;
}
else
{
lean_inc(v_a_723_);
lean_dec(v_x_721_);
v___x_725_ = lean_box(0);
v_isShared_726_ = v_isSharedCheck_731_;
goto v_resetjp_724_;
}
v_resetjp_724_:
{
lean_object* v___x_728_; 
if (v_isShared_726_ == 0)
{
v___x_728_ = v___x_725_;
goto v_reusejp_727_;
}
else
{
lean_object* v_reuseFailAlloc_730_; 
v_reuseFailAlloc_730_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_730_, 0, v_a_723_);
v___x_728_ = v_reuseFailAlloc_730_;
goto v_reusejp_727_;
}
v_reusejp_727_:
{
lean_object* v___x_729_; 
v___x_729_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_729_, 0, v___x_728_);
return v___x_729_;
}
}
}
else
{
lean_object* v_a_732_; lean_object* v___x_734_; uint8_t v_isShared_735_; uint8_t v_isSharedCheck_746_; 
v_a_732_ = lean_ctor_get(v_x_721_, 0);
v_isSharedCheck_746_ = !lean_is_exclusive(v_x_721_);
if (v_isSharedCheck_746_ == 0)
{
v___x_734_ = v_x_721_;
v_isShared_735_ = v_isSharedCheck_746_;
goto v_resetjp_733_;
}
else
{
lean_inc(v_a_732_);
lean_dec(v_x_721_);
v___x_734_ = lean_box(0);
v_isShared_735_ = v_isSharedCheck_746_;
goto v_resetjp_733_;
}
v_resetjp_733_:
{
lean_object* v___f_736_; lean_object* v___f_737_; lean_object* v___x_738_; uint8_t v___x_739_; lean_object* v___x_740_; lean_object* v___x_742_; 
lean_inc_n(v_a_732_, 2);
v___f_736_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_736_, 0, v_a_732_);
v___f_737_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__14___boxed), 11, 9);
lean_closure_set(v___f_737_, 0, v_x_714_);
lean_closure_set(v___f_737_, 1, v___f_736_);
lean_closure_set(v___f_737_, 2, v___f_715_);
lean_closure_set(v___f_737_, 3, v_a_732_);
lean_closure_set(v___f_737_, 4, v_y_716_);
lean_closure_set(v___f_737_, 5, v___f_717_);
lean_closure_set(v___f_737_, 6, v_prio_718_);
lean_closure_set(v___f_737_, 7, v___f_719_);
lean_closure_set(v___f_737_, 8, v___f_720_);
v___x_738_ = lean_unsigned_to_nat(0u);
v___x_739_ = 0;
v___x_740_ = l_Std_CancellationContext_fork(v_a_732_);
if (v_isShared_735_ == 0)
{
lean_ctor_set(v___x_734_, 0, v___x_740_);
v___x_742_ = v___x_734_;
goto v_reusejp_741_;
}
else
{
lean_object* v_reuseFailAlloc_745_; 
v_reuseFailAlloc_745_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_745_, 0, v___x_740_);
v___x_742_ = v_reuseFailAlloc_745_;
goto v_reusejp_741_;
}
v_reusejp_741_:
{
lean_object* v___x_743_; lean_object* v___x_744_; 
v___x_743_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_743_, 0, v___x_742_);
v___x_744_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_738_, v___x_739_, v___x_743_, v___f_737_);
return v___x_744_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__15___boxed(lean_object* v_x_747_, lean_object* v___f_748_, lean_object* v_y_749_, lean_object* v___f_750_, lean_object* v_prio_751_, lean_object* v___f_752_, lean_object* v___f_753_, lean_object* v_x_754_, lean_object* v___y_755_){
_start:
{
lean_object* v_res_756_; 
v_res_756_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__15(v_x_747_, v___f_748_, v_y_749_, v___f_750_, v_prio_751_, v___f_752_, v___f_753_, v_x_754_);
return v_res_756_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__16(lean_object* v___f_757_, lean_object* v_x_758_){
_start:
{
if (lean_obj_tag(v_x_758_) == 0)
{
lean_object* v_a_760_; lean_object* v___x_762_; uint8_t v_isShared_763_; uint8_t v_isSharedCheck_768_; 
lean_dec_ref(v___f_757_);
v_a_760_ = lean_ctor_get(v_x_758_, 0);
v_isSharedCheck_768_ = !lean_is_exclusive(v_x_758_);
if (v_isSharedCheck_768_ == 0)
{
v___x_762_ = v_x_758_;
v_isShared_763_ = v_isSharedCheck_768_;
goto v_resetjp_761_;
}
else
{
lean_inc(v_a_760_);
lean_dec(v_x_758_);
v___x_762_ = lean_box(0);
v_isShared_763_ = v_isSharedCheck_768_;
goto v_resetjp_761_;
}
v_resetjp_761_:
{
lean_object* v___x_765_; 
if (v_isShared_763_ == 0)
{
v___x_765_ = v___x_762_;
goto v_reusejp_764_;
}
else
{
lean_object* v_reuseFailAlloc_767_; 
v_reuseFailAlloc_767_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_767_, 0, v_a_760_);
v___x_765_ = v_reuseFailAlloc_767_;
goto v_reusejp_764_;
}
v_reusejp_764_:
{
lean_object* v___x_766_; 
v___x_766_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_766_, 0, v___x_765_);
return v___x_766_;
}
}
}
else
{
lean_object* v_a_769_; lean_object* v___x_771_; uint8_t v_isShared_772_; uint8_t v_isSharedCheck_781_; 
v_a_769_ = lean_ctor_get(v_x_758_, 0);
v_isSharedCheck_781_ = !lean_is_exclusive(v_x_758_);
if (v_isSharedCheck_781_ == 0)
{
v___x_771_ = v_x_758_;
v_isShared_772_ = v_isSharedCheck_781_;
goto v_resetjp_770_;
}
else
{
lean_inc(v_a_769_);
lean_dec(v_x_758_);
v___x_771_ = lean_box(0);
v_isShared_772_ = v_isSharedCheck_781_;
goto v_resetjp_770_;
}
v_resetjp_770_:
{
lean_object* v___x_773_; uint8_t v___x_774_; lean_object* v___x_775_; lean_object* v___x_777_; 
v___x_773_ = lean_unsigned_to_nat(0u);
v___x_774_ = 0;
v___x_775_ = l_Std_CancellationContext_fork(v_a_769_);
if (v_isShared_772_ == 0)
{
lean_ctor_set(v___x_771_, 0, v___x_775_);
v___x_777_ = v___x_771_;
goto v_reusejp_776_;
}
else
{
lean_object* v_reuseFailAlloc_780_; 
v_reuseFailAlloc_780_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_780_, 0, v___x_775_);
v___x_777_ = v_reuseFailAlloc_780_;
goto v_reusejp_776_;
}
v_reusejp_776_:
{
lean_object* v___x_778_; lean_object* v___x_779_; 
v___x_778_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_778_, 0, v___x_777_);
v___x_779_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_773_, v___x_774_, v___x_778_, v___f_757_);
return v___x_779_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___lam__16___boxed(lean_object* v___f_782_, lean_object* v_x_783_, lean_object* v___y_784_){
_start:
{
lean_object* v_res_785_; 
v_res_785_ = l_Std_Async_ContextAsync_concurrently___redArg___lam__16(v___f_782_, v_x_783_);
return v_res_785_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg(lean_object* v_x_787_, lean_object* v_y_788_, lean_object* v_prio_789_, lean_object* v_a_790_){
_start:
{
lean_object* v___f_792_; lean_object* v___f_793_; lean_object* v___f_794_; lean_object* v___f_795_; lean_object* v___x_796_; uint8_t v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; 
v___f_792_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_793_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___f_794_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__15___boxed), 9, 7);
lean_closure_set(v___f_794_, 0, v_x_787_);
lean_closure_set(v___f_794_, 1, v___f_793_);
lean_closure_set(v___f_794_, 2, v_y_788_);
lean_closure_set(v___f_794_, 3, v___f_793_);
lean_closure_set(v___f_794_, 4, v_prio_789_);
lean_closure_set(v___f_794_, 5, v___f_792_);
lean_closure_set(v___f_794_, 6, v___f_792_);
v___f_795_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__16___boxed), 3, 1);
lean_closure_set(v___f_795_, 0, v___f_794_);
v___x_796_ = lean_unsigned_to_nat(0u);
v___x_797_ = 0;
lean_inc_ref(v_a_790_);
v___x_798_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_798_, 0, v_a_790_);
v___x_799_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_799_, 0, v___x_798_);
v___x_800_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_796_, v___x_797_, v___x_799_, v___f_795_);
return v___x_800_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___redArg___boxed(lean_object* v_x_801_, lean_object* v_y_802_, lean_object* v_prio_803_, lean_object* v_a_804_, lean_object* v_a_805_){
_start:
{
lean_object* v_res_806_; 
v_res_806_ = l_Std_Async_ContextAsync_concurrently___redArg(v_x_801_, v_y_802_, v_prio_803_, v_a_804_);
lean_dec_ref(v_a_804_);
return v_res_806_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently(lean_object* v_00_u03b1_807_, lean_object* v_00_u03b2_808_, lean_object* v_x_809_, lean_object* v_y_810_, lean_object* v_prio_811_, lean_object* v_a_812_){
_start:
{
lean_object* v___f_814_; lean_object* v___f_815_; lean_object* v___f_816_; lean_object* v___f_817_; lean_object* v___x_818_; uint8_t v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; 
v___f_814_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_815_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___f_816_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__15___boxed), 9, 7);
lean_closure_set(v___f_816_, 0, v_x_809_);
lean_closure_set(v___f_816_, 1, v___f_815_);
lean_closure_set(v___f_816_, 2, v_y_810_);
lean_closure_set(v___f_816_, 3, v___f_815_);
lean_closure_set(v___f_816_, 4, v_prio_811_);
lean_closure_set(v___f_816_, 5, v___f_814_);
lean_closure_set(v___f_816_, 6, v___f_814_);
v___f_817_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__16___boxed), 3, 1);
lean_closure_set(v___f_817_, 0, v___f_816_);
v___x_818_ = lean_unsigned_to_nat(0u);
v___x_819_ = 0;
lean_inc_ref(v_a_812_);
v___x_820_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_820_, 0, v_a_812_);
v___x_821_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_821_, 0, v___x_820_);
v___x_822_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_818_, v___x_819_, v___x_821_, v___f_817_);
return v___x_822_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrently___boxed(lean_object* v_00_u03b1_823_, lean_object* v_00_u03b2_824_, lean_object* v_x_825_, lean_object* v_y_826_, lean_object* v_prio_827_, lean_object* v_a_828_, lean_object* v_a_829_){
_start:
{
lean_object* v_res_830_; 
v_res_830_ = l_Std_Async_ContextAsync_concurrently(v_00_u03b1_823_, v_00_u03b2_824_, v_x_825_, v_y_826_, v_prio_827_, v_a_828_);
lean_dec_ref(v_a_828_);
return v_res_830_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__0(lean_object* v_x_831_){
_start:
{
lean_object* v_fst_832_; 
v_fst_832_ = lean_ctor_get(v_x_831_, 0);
lean_inc(v_fst_832_);
return v_fst_832_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__0___boxed(lean_object* v_x_833_){
_start:
{
lean_object* v_res_834_; 
v_res_834_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__0(v_x_833_);
lean_dec_ref(v_x_833_);
return v_res_834_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__1(lean_object* v___y_835_, lean_object* v___y_836_){
_start:
{
lean_object* v___x_838_; 
v___x_838_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_838_, 0, v___y_835_);
return v___x_838_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__1___boxed(lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_){
_start:
{
lean_object* v_res_842_; 
v_res_842_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__1(v___y_839_, v___y_840_);
lean_dec_ref(v___y_840_);
return v_res_842_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__6(lean_object* v_ctxAsync_843_, lean_object* v_a_844_, lean_object* v___f_845_){
_start:
{
lean_object* v___x_847_; uint8_t v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; 
v___x_847_ = lean_unsigned_to_nat(0u);
v___x_848_ = 0;
v___x_849_ = lean_apply_2(v_ctxAsync_843_, v_a_844_, lean_box(0));
v___x_850_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_847_, v___x_848_, v___x_849_, v___f_845_);
return v___x_850_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__6___boxed(lean_object* v_ctxAsync_851_, lean_object* v_a_852_, lean_object* v___f_853_, lean_object* v___y_854_){
_start:
{
lean_object* v_res_855_; 
v_res_855_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__6(v_ctxAsync_851_, v_a_852_, v___f_853_);
return v_res_855_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__2(lean_object* v_a_856_, lean_object* v___x_857_, lean_object* v_a_x3f_858_){
_start:
{
lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; 
v___x_860_ = l_Std_CancellationContext_cancel(v_a_856_, v___x_857_);
v___x_861_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_861_, 0, v___x_860_);
v___x_862_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_862_, 0, v___x_861_);
return v___x_862_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__2___boxed(lean_object* v_a_863_, lean_object* v___x_864_, lean_object* v_a_x3f_865_, lean_object* v___y_866_){
_start:
{
lean_object* v_res_867_; 
v_res_867_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__2(v_a_863_, v___x_864_, v_a_x3f_865_);
lean_dec(v_a_x3f_865_);
return v_res_867_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__4(lean_object* v_ctxAsync_868_, lean_object* v___f_869_, lean_object* v___f_870_, lean_object* v_prio_871_, lean_object* v___f_872_, lean_object* v_x_873_){
_start:
{
if (lean_obj_tag(v_x_873_) == 0)
{
lean_object* v_a_875_; lean_object* v___x_877_; uint8_t v_isShared_878_; uint8_t v_isSharedCheck_883_; 
lean_dec_ref(v___f_872_);
lean_dec(v_prio_871_);
lean_dec(v___f_870_);
lean_dec_ref(v___f_869_);
lean_dec_ref(v_ctxAsync_868_);
v_a_875_ = lean_ctor_get(v_x_873_, 0);
v_isSharedCheck_883_ = !lean_is_exclusive(v_x_873_);
if (v_isSharedCheck_883_ == 0)
{
v___x_877_ = v_x_873_;
v_isShared_878_ = v_isSharedCheck_883_;
goto v_resetjp_876_;
}
else
{
lean_inc(v_a_875_);
lean_dec(v_x_873_);
v___x_877_ = lean_box(0);
v_isShared_878_ = v_isSharedCheck_883_;
goto v_resetjp_876_;
}
v_resetjp_876_:
{
lean_object* v___x_880_; 
if (v_isShared_878_ == 0)
{
v___x_880_ = v___x_877_;
goto v_reusejp_879_;
}
else
{
lean_object* v_reuseFailAlloc_882_; 
v_reuseFailAlloc_882_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_882_, 0, v_a_875_);
v___x_880_ = v_reuseFailAlloc_882_;
goto v_reusejp_879_;
}
v_reusejp_879_:
{
lean_object* v___x_881_; 
v___x_881_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_881_, 0, v___x_880_);
return v___x_881_;
}
}
}
else
{
lean_object* v_a_884_; lean_object* v___x_886_; uint8_t v_isShared_887_; uint8_t v_isSharedCheck_901_; 
v_a_884_ = lean_ctor_get(v_x_873_, 0);
v_isSharedCheck_901_ = !lean_is_exclusive(v_x_873_);
if (v_isSharedCheck_901_ == 0)
{
v___x_886_ = v_x_873_;
v_isShared_887_ = v_isSharedCheck_901_;
goto v_resetjp_885_;
}
else
{
lean_inc(v_a_884_);
lean_dec(v_x_873_);
v___x_886_ = lean_box(0);
v_isShared_887_ = v_isSharedCheck_901_;
goto v_resetjp_885_;
}
v_resetjp_885_:
{
lean_object* v___f_888_; lean_object* v___x_889_; lean_object* v___f_890_; lean_object* v___f_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; uint8_t v___x_895_; lean_object* v___x_896_; lean_object* v___x_898_; 
lean_inc(v_a_884_);
v___f_888_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__6___boxed), 4, 3);
lean_closure_set(v___f_888_, 0, v_ctxAsync_868_);
lean_closure_set(v___f_888_, 1, v_a_884_);
lean_closure_set(v___f_888_, 2, v___f_869_);
v___x_889_ = lean_box(2);
v___f_890_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_890_, 0, v_a_884_);
lean_closure_set(v___f_890_, 1, v___x_889_);
v___f_891_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__5___boxed), 4, 3);
lean_closure_set(v___f_891_, 0, v___f_870_);
lean_closure_set(v___f_891_, 1, v___f_888_);
lean_closure_set(v___f_891_, 2, v___f_890_);
v___x_892_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_892_, 0, lean_box(0));
lean_closure_set(v___x_892_, 1, v___f_891_);
v___x_893_ = lean_io_as_task(v___x_892_, v_prio_871_);
v___x_894_ = lean_unsigned_to_nat(0u);
v___x_895_ = 1;
v___x_896_ = lean_task_bind(v___x_893_, v___f_872_, v___x_894_, v___x_895_);
if (v_isShared_887_ == 0)
{
lean_ctor_set(v___x_886_, 0, v___x_896_);
v___x_898_ = v___x_886_;
goto v_reusejp_897_;
}
else
{
lean_object* v_reuseFailAlloc_900_; 
v_reuseFailAlloc_900_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_900_, 0, v___x_896_);
v___x_898_ = v_reuseFailAlloc_900_;
goto v_reusejp_897_;
}
v_reusejp_897_:
{
lean_object* v___x_899_; 
v___x_899_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_899_, 0, v___x_898_);
return v___x_899_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__4___boxed(lean_object* v_ctxAsync_902_, lean_object* v___f_903_, lean_object* v___f_904_, lean_object* v_prio_905_, lean_object* v___f_906_, lean_object* v_x_907_, lean_object* v___y_908_){
_start:
{
lean_object* v_res_909_; 
v_res_909_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__4(v_ctxAsync_902_, v___f_903_, v___f_904_, v_prio_905_, v___f_906_, v_x_907_);
return v_res_909_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__3(lean_object* v___f_910_, lean_object* v___f_911_, lean_object* v_prio_912_, lean_object* v___f_913_, lean_object* v_a_914_, lean_object* v_ctxAsync_915_, lean_object* v___y_916_){
_start:
{
lean_object* v___f_918_; lean_object* v___x_919_; uint8_t v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; 
v___f_918_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__4___boxed), 7, 5);
lean_closure_set(v___f_918_, 0, v_ctxAsync_915_);
lean_closure_set(v___f_918_, 1, v___f_910_);
lean_closure_set(v___f_918_, 2, v___f_911_);
lean_closure_set(v___f_918_, 3, v_prio_912_);
lean_closure_set(v___f_918_, 4, v___f_913_);
v___x_919_ = lean_unsigned_to_nat(0u);
v___x_920_ = 0;
v___x_921_ = l_Std_CancellationContext_fork(v_a_914_);
v___x_922_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_922_, 0, v___x_921_);
v___x_923_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_923_, 0, v___x_922_);
v___x_924_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_919_, v___x_920_, v___x_923_, v___f_918_);
return v___x_924_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__3___boxed(lean_object* v___f_925_, lean_object* v___f_926_, lean_object* v_prio_927_, lean_object* v___f_928_, lean_object* v_a_929_, lean_object* v_ctxAsync_930_, lean_object* v___y_931_, lean_object* v___y_932_){
_start:
{
lean_object* v_res_933_; 
v_res_933_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__3(v___f_925_, v___f_926_, v_prio_927_, v___f_928_, v_a_929_, v_ctxAsync_930_, v___y_931_);
lean_dec_ref(v___y_931_);
return v_res_933_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__5(lean_object* v_a_934_, lean_object* v___x_935_, lean_object* v_a_x3f_936_){
_start:
{
lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; 
v___x_938_ = l_Std_CancellationContext_cancel(v_a_934_, v___x_935_);
v___x_939_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_939_, 0, v___x_938_);
v___x_940_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_940_, 0, v___x_939_);
return v___x_940_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__5___boxed(lean_object* v_a_941_, lean_object* v___x_942_, lean_object* v_a_x3f_943_, lean_object* v___y_944_){
_start:
{
lean_object* v_res_945_; 
v_res_945_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__5(v_a_941_, v___x_942_, v_a_x3f_943_);
lean_dec(v_a_x3f_943_);
return v_res_945_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__7(lean_object* v_a_946_, lean_object* v___f_947_, lean_object* v___x_948_, lean_object* v___f_949_, lean_object* v_a_950_, lean_object* v_x_951_){
_start:
{
if (lean_obj_tag(v_x_951_) == 0)
{
lean_object* v_a_953_; lean_object* v___x_955_; uint8_t v_isShared_956_; uint8_t v_isSharedCheck_961_; 
lean_dec_ref(v___f_949_);
lean_dec_ref(v___x_948_);
lean_dec_ref(v___f_947_);
lean_dec_ref(v_a_946_);
v_a_953_ = lean_ctor_get(v_x_951_, 0);
v_isSharedCheck_961_ = !lean_is_exclusive(v_x_951_);
if (v_isSharedCheck_961_ == 0)
{
v___x_955_ = v_x_951_;
v_isShared_956_ = v_isSharedCheck_961_;
goto v_resetjp_954_;
}
else
{
lean_inc(v_a_953_);
lean_dec(v_x_951_);
v___x_955_ = lean_box(0);
v_isShared_956_ = v_isSharedCheck_961_;
goto v_resetjp_954_;
}
v_resetjp_954_:
{
lean_object* v___x_958_; 
if (v_isShared_956_ == 0)
{
v___x_958_ = v___x_955_;
goto v_reusejp_957_;
}
else
{
lean_object* v_reuseFailAlloc_960_; 
v_reuseFailAlloc_960_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_960_, 0, v_a_953_);
v___x_958_ = v_reuseFailAlloc_960_;
goto v_reusejp_957_;
}
v_reusejp_957_:
{
lean_object* v___x_959_; 
v___x_959_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_959_, 0, v___x_958_);
return v___x_959_;
}
}
}
else
{
lean_object* v_a_962_; lean_object* v___x_963_; lean_object* v___f_964_; lean_object* v___x_965_; lean_object* v___x_966_; uint8_t v___x_967_; size_t v_sz_968_; size_t v___x_969_; lean_object* v___x_5454__overap_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___y_974_; 
v_a_962_ = lean_ctor_get(v_x_951_, 0);
lean_inc(v_a_962_);
lean_dec_ref_known(v_x_951_, 1);
v___x_963_ = lean_box(2);
v___f_964_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__5___boxed), 4, 2);
lean_closure_set(v___f_964_, 0, v_a_946_);
lean_closure_set(v___f_964_, 1, v___x_963_);
v___x_965_ = lean_alloc_closure((void*)(l_Except_map), 5, 4);
lean_closure_set(v___x_965_, 0, lean_box(0));
lean_closure_set(v___x_965_, 1, lean_box(0));
lean_closure_set(v___x_965_, 2, lean_box(0));
lean_closure_set(v___x_965_, 3, v___f_947_);
v___x_966_ = lean_unsigned_to_nat(0u);
v___x_967_ = 0;
v_sz_968_ = lean_array_size(v_a_962_);
v___x_969_ = ((size_t)0ULL);
v___x_5454__overap_970_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_948_, v___f_949_, v_sz_968_, v___x_969_, v_a_962_);
lean_inc_ref(v_a_950_);
v___x_971_ = lean_apply_1(v___x_5454__overap_970_, v_a_950_);
v___x_972_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___x_971_, v___f_964_, v___x_966_, v___x_967_);
if (lean_obj_tag(v___x_972_) == 0)
{
lean_object* v_a_976_; 
lean_dec_ref(v___x_965_);
v_a_976_ = lean_ctor_get(v___x_972_, 0);
lean_inc(v_a_976_);
lean_dec_ref_known(v___x_972_, 1);
if (lean_obj_tag(v_a_976_) == 0)
{
lean_object* v_a_977_; lean_object* v___x_979_; uint8_t v_isShared_980_; uint8_t v_isSharedCheck_984_; 
v_a_977_ = lean_ctor_get(v_a_976_, 0);
v_isSharedCheck_984_ = !lean_is_exclusive(v_a_976_);
if (v_isSharedCheck_984_ == 0)
{
v___x_979_ = v_a_976_;
v_isShared_980_ = v_isSharedCheck_984_;
goto v_resetjp_978_;
}
else
{
lean_inc(v_a_977_);
lean_dec(v_a_976_);
v___x_979_ = lean_box(0);
v_isShared_980_ = v_isSharedCheck_984_;
goto v_resetjp_978_;
}
v_resetjp_978_:
{
lean_object* v___x_982_; 
if (v_isShared_980_ == 0)
{
v___x_982_ = v___x_979_;
goto v_reusejp_981_;
}
else
{
lean_object* v_reuseFailAlloc_983_; 
v_reuseFailAlloc_983_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_983_, 0, v_a_977_);
v___x_982_ = v_reuseFailAlloc_983_;
goto v_reusejp_981_;
}
v_reusejp_981_:
{
v___y_974_ = v___x_982_;
goto v___jp_973_;
}
}
}
else
{
lean_object* v_a_985_; lean_object* v___x_987_; uint8_t v_isShared_988_; uint8_t v_isSharedCheck_993_; 
v_a_985_ = lean_ctor_get(v_a_976_, 0);
v_isSharedCheck_993_ = !lean_is_exclusive(v_a_976_);
if (v_isSharedCheck_993_ == 0)
{
v___x_987_ = v_a_976_;
v_isShared_988_ = v_isSharedCheck_993_;
goto v_resetjp_986_;
}
else
{
lean_inc(v_a_985_);
lean_dec(v_a_976_);
v___x_987_ = lean_box(0);
v_isShared_988_ = v_isSharedCheck_993_;
goto v_resetjp_986_;
}
v_resetjp_986_:
{
lean_object* v_fst_989_; lean_object* v___x_991_; 
v_fst_989_ = lean_ctor_get(v_a_985_, 0);
lean_inc(v_fst_989_);
lean_dec(v_a_985_);
if (v_isShared_988_ == 0)
{
lean_ctor_set(v___x_987_, 0, v_fst_989_);
v___x_991_ = v___x_987_;
goto v_reusejp_990_;
}
else
{
lean_object* v_reuseFailAlloc_992_; 
v_reuseFailAlloc_992_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_992_, 0, v_fst_989_);
v___x_991_ = v_reuseFailAlloc_992_;
goto v_reusejp_990_;
}
v_reusejp_990_:
{
v___y_974_ = v___x_991_;
goto v___jp_973_;
}
}
}
}
else
{
lean_object* v_a_994_; lean_object* v___x_996_; uint8_t v_isShared_997_; uint8_t v_isSharedCheck_1002_; 
v_a_994_ = lean_ctor_get(v___x_972_, 0);
v_isSharedCheck_1002_ = !lean_is_exclusive(v___x_972_);
if (v_isSharedCheck_1002_ == 0)
{
v___x_996_ = v___x_972_;
v_isShared_997_ = v_isSharedCheck_1002_;
goto v_resetjp_995_;
}
else
{
lean_inc(v_a_994_);
lean_dec(v___x_972_);
v___x_996_ = lean_box(0);
v_isShared_997_ = v_isSharedCheck_1002_;
goto v_resetjp_995_;
}
v_resetjp_995_:
{
lean_object* v___x_998_; lean_object* v___x_1000_; 
v___x_998_ = lean_task_map(v___x_965_, v_a_994_, v___x_966_, v___x_967_);
if (v_isShared_997_ == 0)
{
lean_ctor_set(v___x_996_, 0, v___x_998_);
v___x_1000_ = v___x_996_;
goto v_reusejp_999_;
}
else
{
lean_object* v_reuseFailAlloc_1001_; 
v_reuseFailAlloc_1001_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1001_, 0, v___x_998_);
v___x_1000_ = v_reuseFailAlloc_1001_;
goto v_reusejp_999_;
}
v_reusejp_999_:
{
return v___x_1000_;
}
}
}
v___jp_973_:
{
lean_object* v___x_975_; 
v___x_975_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_975_, 0, v___y_974_);
return v___x_975_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__7___boxed(lean_object* v_a_1003_, lean_object* v___f_1004_, lean_object* v___x_1005_, lean_object* v___f_1006_, lean_object* v_a_1007_, lean_object* v_x_1008_, lean_object* v___y_1009_){
_start:
{
lean_object* v_res_1010_; 
v_res_1010_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__7(v_a_1003_, v___f_1004_, v___x_1005_, v___f_1006_, v_a_1007_, v_x_1008_);
lean_dec_ref(v_a_1007_);
return v_res_1010_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__8(lean_object* v___f_1011_, lean_object* v_prio_1012_, lean_object* v___f_1013_, lean_object* v___f_1014_, lean_object* v___x_1015_, lean_object* v___f_1016_, lean_object* v_a_1017_, lean_object* v_xs_1018_, lean_object* v_x_1019_){
_start:
{
if (lean_obj_tag(v_x_1019_) == 0)
{
lean_object* v_a_1021_; lean_object* v___x_1023_; uint8_t v_isShared_1024_; uint8_t v_isSharedCheck_1029_; 
lean_dec_ref(v_xs_1018_);
lean_dec_ref(v___f_1016_);
lean_dec_ref(v___x_1015_);
lean_dec_ref(v___f_1014_);
lean_dec_ref(v___f_1013_);
lean_dec(v_prio_1012_);
lean_dec(v___f_1011_);
v_a_1021_ = lean_ctor_get(v_x_1019_, 0);
v_isSharedCheck_1029_ = !lean_is_exclusive(v_x_1019_);
if (v_isSharedCheck_1029_ == 0)
{
v___x_1023_ = v_x_1019_;
v_isShared_1024_ = v_isSharedCheck_1029_;
goto v_resetjp_1022_;
}
else
{
lean_inc(v_a_1021_);
lean_dec(v_x_1019_);
v___x_1023_ = lean_box(0);
v_isShared_1024_ = v_isSharedCheck_1029_;
goto v_resetjp_1022_;
}
v_resetjp_1022_:
{
lean_object* v___x_1026_; 
if (v_isShared_1024_ == 0)
{
v___x_1026_ = v___x_1023_;
goto v_reusejp_1025_;
}
else
{
lean_object* v_reuseFailAlloc_1028_; 
v_reuseFailAlloc_1028_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1028_, 0, v_a_1021_);
v___x_1026_ = v_reuseFailAlloc_1028_;
goto v_reusejp_1025_;
}
v_reusejp_1025_:
{
lean_object* v___x_1027_; 
v___x_1027_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1027_, 0, v___x_1026_);
return v___x_1027_;
}
}
}
else
{
lean_object* v_a_1030_; lean_object* v___f_1031_; lean_object* v___f_1032_; lean_object* v___f_1033_; lean_object* v___x_1034_; uint8_t v___x_1035_; size_t v_sz_1036_; size_t v___x_1037_; lean_object* v___x_5489__overap_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; 
v_a_1030_ = lean_ctor_get(v_x_1019_, 0);
lean_inc_n(v_a_1030_, 3);
lean_dec_ref_known(v_x_1019_, 1);
v___f_1031_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_1031_, 0, v_a_1030_);
v___f_1032_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__3___boxed), 8, 5);
lean_closure_set(v___f_1032_, 0, v___f_1031_);
lean_closure_set(v___f_1032_, 1, v___f_1011_);
lean_closure_set(v___f_1032_, 2, v_prio_1012_);
lean_closure_set(v___f_1032_, 3, v___f_1013_);
lean_closure_set(v___f_1032_, 4, v_a_1030_);
lean_inc_ref_n(v_a_1017_, 2);
lean_inc_ref(v___x_1015_);
v___f_1033_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__7___boxed), 7, 5);
lean_closure_set(v___f_1033_, 0, v_a_1030_);
lean_closure_set(v___f_1033_, 1, v___f_1014_);
lean_closure_set(v___f_1033_, 2, v___x_1015_);
lean_closure_set(v___f_1033_, 3, v___f_1016_);
lean_closure_set(v___f_1033_, 4, v_a_1017_);
v___x_1034_ = lean_unsigned_to_nat(0u);
v___x_1035_ = 0;
v_sz_1036_ = lean_array_size(v_xs_1018_);
v___x_1037_ = ((size_t)0ULL);
v___x_5489__overap_1038_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1015_, v___f_1032_, v_sz_1036_, v___x_1037_, v_xs_1018_);
v___x_1039_ = lean_apply_2(v___x_5489__overap_1038_, v_a_1017_, lean_box(0));
v___x_1040_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1034_, v___x_1035_, v___x_1039_, v___f_1033_);
return v___x_1040_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__8___boxed(lean_object* v___f_1041_, lean_object* v_prio_1042_, lean_object* v___f_1043_, lean_object* v___f_1044_, lean_object* v___x_1045_, lean_object* v___f_1046_, lean_object* v_a_1047_, lean_object* v_xs_1048_, lean_object* v_x_1049_, lean_object* v___y_1050_){
_start:
{
lean_object* v_res_1051_; 
v_res_1051_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__8(v___f_1041_, v_prio_1042_, v___f_1043_, v___f_1044_, v___x_1045_, v___f_1046_, v_a_1047_, v_xs_1048_, v_x_1049_);
lean_dec_ref(v_a_1047_);
return v_res_1051_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__9(lean_object* v___f_1052_, lean_object* v_x_1053_){
_start:
{
if (lean_obj_tag(v_x_1053_) == 0)
{
lean_object* v_a_1055_; lean_object* v___x_1057_; uint8_t v_isShared_1058_; uint8_t v_isSharedCheck_1063_; 
lean_dec_ref(v___f_1052_);
v_a_1055_ = lean_ctor_get(v_x_1053_, 0);
v_isSharedCheck_1063_ = !lean_is_exclusive(v_x_1053_);
if (v_isSharedCheck_1063_ == 0)
{
v___x_1057_ = v_x_1053_;
v_isShared_1058_ = v_isSharedCheck_1063_;
goto v_resetjp_1056_;
}
else
{
lean_inc(v_a_1055_);
lean_dec(v_x_1053_);
v___x_1057_ = lean_box(0);
v_isShared_1058_ = v_isSharedCheck_1063_;
goto v_resetjp_1056_;
}
v_resetjp_1056_:
{
lean_object* v___x_1060_; 
if (v_isShared_1058_ == 0)
{
v___x_1060_ = v___x_1057_;
goto v_reusejp_1059_;
}
else
{
lean_object* v_reuseFailAlloc_1062_; 
v_reuseFailAlloc_1062_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1062_, 0, v_a_1055_);
v___x_1060_ = v_reuseFailAlloc_1062_;
goto v_reusejp_1059_;
}
v_reusejp_1059_:
{
lean_object* v___x_1061_; 
v___x_1061_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1061_, 0, v___x_1060_);
return v___x_1061_;
}
}
}
else
{
lean_object* v_a_1064_; lean_object* v___x_1066_; uint8_t v_isShared_1067_; uint8_t v_isSharedCheck_1076_; 
v_a_1064_ = lean_ctor_get(v_x_1053_, 0);
v_isSharedCheck_1076_ = !lean_is_exclusive(v_x_1053_);
if (v_isSharedCheck_1076_ == 0)
{
v___x_1066_ = v_x_1053_;
v_isShared_1067_ = v_isSharedCheck_1076_;
goto v_resetjp_1065_;
}
else
{
lean_inc(v_a_1064_);
lean_dec(v_x_1053_);
v___x_1066_ = lean_box(0);
v_isShared_1067_ = v_isSharedCheck_1076_;
goto v_resetjp_1065_;
}
v_resetjp_1065_:
{
lean_object* v___x_1068_; uint8_t v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1072_; 
v___x_1068_ = lean_unsigned_to_nat(0u);
v___x_1069_ = 0;
v___x_1070_ = l_Std_CancellationContext_fork(v_a_1064_);
if (v_isShared_1067_ == 0)
{
lean_ctor_set(v___x_1066_, 0, v___x_1070_);
v___x_1072_ = v___x_1066_;
goto v_reusejp_1071_;
}
else
{
lean_object* v_reuseFailAlloc_1075_; 
v_reuseFailAlloc_1075_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1075_, 0, v___x_1070_);
v___x_1072_ = v_reuseFailAlloc_1075_;
goto v_reusejp_1071_;
}
v_reusejp_1071_:
{
lean_object* v___x_1073_; lean_object* v___x_1074_; 
v___x_1073_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1073_, 0, v___x_1072_);
v___x_1074_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1068_, v___x_1069_, v___x_1073_, v___f_1052_);
return v___x_1074_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__9___boxed(lean_object* v___f_1077_, lean_object* v_x_1078_, lean_object* v___y_1079_){
_start:
{
lean_object* v_res_1080_; 
v_res_1080_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__9(v___f_1077_, v_x_1078_);
return v_res_1080_;
}
}
static lean_object* _init_l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__2(void){
_start:
{
lean_object* v___x_1083_; 
v___x_1083_ = l_Std_Async_EAsync_instMonad___redArg();
return v___x_1083_;
}
}
static lean_object* _init_l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__3(void){
_start:
{
lean_object* v___x_1084_; lean_object* v___x_1085_; 
v___x_1084_ = lean_obj_once(&l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__2, &l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__2_once, _init_l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__2);
v___x_1085_ = l_ReaderT_instMonad___redArg(v___x_1084_);
return v___x_1085_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg(lean_object* v_xs_1086_, lean_object* v_prio_1087_, lean_object* v_a_1088_){
_start:
{
lean_object* v___f_1090_; lean_object* v___f_1091_; lean_object* v___f_1092_; lean_object* v___f_1093_; lean_object* v___x_1094_; lean_object* v___f_1095_; lean_object* v___f_1096_; lean_object* v___x_1097_; uint8_t v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; 
v___f_1090_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__0));
v___f_1091_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__1));
v___f_1092_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_1093_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___x_1094_ = lean_obj_once(&l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__3, &l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__3_once, _init_l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__3);
lean_inc_ref_n(v_a_1088_, 2);
v___f_1095_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__8___boxed), 10, 8);
lean_closure_set(v___f_1095_, 0, v___f_1093_);
lean_closure_set(v___f_1095_, 1, v_prio_1087_);
lean_closure_set(v___f_1095_, 2, v___f_1092_);
lean_closure_set(v___f_1095_, 3, v___f_1090_);
lean_closure_set(v___f_1095_, 4, v___x_1094_);
lean_closure_set(v___f_1095_, 5, v___f_1091_);
lean_closure_set(v___f_1095_, 6, v_a_1088_);
lean_closure_set(v___f_1095_, 7, v_xs_1086_);
v___f_1096_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__9___boxed), 3, 1);
lean_closure_set(v___f_1096_, 0, v___f_1095_);
v___x_1097_ = lean_unsigned_to_nat(0u);
v___x_1098_ = 0;
v___x_1099_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1099_, 0, v_a_1088_);
v___x_1100_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1100_, 0, v___x_1099_);
v___x_1101_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1097_, v___x_1098_, v___x_1100_, v___f_1096_);
return v___x_1101_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___redArg___boxed(lean_object* v_xs_1102_, lean_object* v_prio_1103_, lean_object* v_a_1104_, lean_object* v_a_1105_){
_start:
{
lean_object* v_res_1106_; 
v_res_1106_ = l_Std_Async_ContextAsync_concurrentlyAll___redArg(v_xs_1102_, v_prio_1103_, v_a_1104_);
lean_dec_ref(v_a_1104_);
return v_res_1106_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll(lean_object* v_00_u03b1_1107_, lean_object* v_xs_1108_, lean_object* v_prio_1109_, lean_object* v_a_1110_){
_start:
{
lean_object* v___f_1112_; lean_object* v___f_1113_; lean_object* v___f_1114_; lean_object* v___f_1115_; lean_object* v___x_1116_; lean_object* v___f_1117_; lean_object* v___f_1118_; lean_object* v___x_1119_; uint8_t v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; 
v___f_1112_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__0));
v___f_1113_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__1));
v___f_1114_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_1115_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___x_1116_ = lean_obj_once(&l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__3, &l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__3_once, _init_l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__3);
lean_inc_ref_n(v_a_1110_, 2);
v___f_1117_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__8___boxed), 10, 8);
lean_closure_set(v___f_1117_, 0, v___f_1115_);
lean_closure_set(v___f_1117_, 1, v_prio_1109_);
lean_closure_set(v___f_1117_, 2, v___f_1114_);
lean_closure_set(v___f_1117_, 3, v___f_1112_);
lean_closure_set(v___f_1117_, 4, v___x_1116_);
lean_closure_set(v___f_1117_, 5, v___f_1113_);
lean_closure_set(v___f_1117_, 6, v_a_1110_);
lean_closure_set(v___f_1117_, 7, v_xs_1108_);
v___f_1118_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__9___boxed), 3, 1);
lean_closure_set(v___f_1118_, 0, v___f_1117_);
v___x_1119_ = lean_unsigned_to_nat(0u);
v___x_1120_ = 0;
v___x_1121_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1121_, 0, v_a_1110_);
v___x_1122_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1122_, 0, v___x_1121_);
v___x_1123_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1119_, v___x_1120_, v___x_1122_, v___f_1118_);
return v___x_1123_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_concurrentlyAll___boxed(lean_object* v_00_u03b1_1124_, lean_object* v_xs_1125_, lean_object* v_prio_1126_, lean_object* v_a_1127_, lean_object* v_a_1128_){
_start:
{
lean_object* v_res_1129_; 
v_res_1129_ = l_Std_Async_ContextAsync_concurrentlyAll(v_00_u03b1_1124_, v_xs_1125_, v_prio_1126_, v_a_1127_);
lean_dec_ref(v_a_1127_);
return v_res_1129_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg___lam__1(lean_object* v_action_1130_, lean_object* v_a_1131_){
_start:
{
lean_object* v___x_1133_; 
v___x_1133_ = lean_apply_2(v_action_1130_, v_a_1131_, lean_box(0));
return v___x_1133_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg___lam__1___boxed(lean_object* v_action_1134_, lean_object* v_a_1135_, lean_object* v___y_1136_){
_start:
{
lean_object* v_res_1137_; 
v_res_1137_ = l_Std_Async_ContextAsync_background___redArg___lam__1(v_action_1134_, v_a_1135_);
return v_res_1137_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg___lam__3(lean_object* v_action_1142_, lean_object* v___f_1143_, lean_object* v_prio_1144_, lean_object* v_x_1145_){
_start:
{
if (lean_obj_tag(v_x_1145_) == 0)
{
lean_object* v_a_1147_; lean_object* v___x_1149_; uint8_t v_isShared_1150_; uint8_t v_isSharedCheck_1155_; 
lean_dec(v_prio_1144_);
lean_dec(v___f_1143_);
lean_dec_ref(v_action_1142_);
v_a_1147_ = lean_ctor_get(v_x_1145_, 0);
v_isSharedCheck_1155_ = !lean_is_exclusive(v_x_1145_);
if (v_isSharedCheck_1155_ == 0)
{
v___x_1149_ = v_x_1145_;
v_isShared_1150_ = v_isSharedCheck_1155_;
goto v_resetjp_1148_;
}
else
{
lean_inc(v_a_1147_);
lean_dec(v_x_1145_);
v___x_1149_ = lean_box(0);
v_isShared_1150_ = v_isSharedCheck_1155_;
goto v_resetjp_1148_;
}
v_resetjp_1148_:
{
lean_object* v___x_1152_; 
if (v_isShared_1150_ == 0)
{
v___x_1152_ = v___x_1149_;
goto v_reusejp_1151_;
}
else
{
lean_object* v_reuseFailAlloc_1154_; 
v_reuseFailAlloc_1154_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1154_, 0, v_a_1147_);
v___x_1152_ = v_reuseFailAlloc_1154_;
goto v_reusejp_1151_;
}
v_reusejp_1151_:
{
lean_object* v___x_1153_; 
v___x_1153_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1153_, 0, v___x_1152_);
return v___x_1153_;
}
}
}
else
{
lean_object* v_a_1156_; lean_object* v___f_1157_; lean_object* v___x_1158_; lean_object* v___f_1159_; lean_object* v___f_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; 
v_a_1156_ = lean_ctor_get(v_x_1145_, 0);
lean_inc_n(v_a_1156_, 2);
lean_dec_ref_known(v_x_1145_, 1);
v___f_1157_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_background___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_1157_, 0, v_action_1142_);
lean_closure_set(v___f_1157_, 1, v_a_1156_);
v___x_1158_ = lean_box(2);
v___f_1159_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrentlyAll___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_1159_, 0, v_a_1156_);
lean_closure_set(v___f_1159_, 1, v___x_1158_);
v___f_1160_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_concurrently___redArg___lam__5___boxed), 4, 3);
lean_closure_set(v___f_1160_, 0, v___f_1143_);
lean_closure_set(v___f_1160_, 1, v___f_1157_);
lean_closure_set(v___f_1160_, 2, v___f_1159_);
v___x_1161_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1161_, 0, lean_box(0));
lean_closure_set(v___x_1161_, 1, v___f_1160_);
v___x_1162_ = lean_io_as_task(v___x_1161_, v_prio_1144_);
lean_dec_ref(v___x_1162_);
v___x_1163_ = ((lean_object*)(l_Std_Async_ContextAsync_background___redArg___lam__3___closed__1));
return v___x_1163_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg___lam__3___boxed(lean_object* v_action_1164_, lean_object* v___f_1165_, lean_object* v_prio_1166_, lean_object* v_x_1167_, lean_object* v___y_1168_){
_start:
{
lean_object* v_res_1169_; 
v_res_1169_ = l_Std_Async_ContextAsync_background___redArg___lam__3(v_action_1164_, v___f_1165_, v_prio_1166_, v_x_1167_);
return v_res_1169_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg___lam__0(lean_object* v___f_1170_, lean_object* v_x_1171_){
_start:
{
if (lean_obj_tag(v_x_1171_) == 0)
{
lean_object* v_a_1173_; lean_object* v___x_1175_; uint8_t v_isShared_1176_; uint8_t v_isSharedCheck_1181_; 
lean_dec_ref(v___f_1170_);
v_a_1173_ = lean_ctor_get(v_x_1171_, 0);
v_isSharedCheck_1181_ = !lean_is_exclusive(v_x_1171_);
if (v_isSharedCheck_1181_ == 0)
{
v___x_1175_ = v_x_1171_;
v_isShared_1176_ = v_isSharedCheck_1181_;
goto v_resetjp_1174_;
}
else
{
lean_inc(v_a_1173_);
lean_dec(v_x_1171_);
v___x_1175_ = lean_box(0);
v_isShared_1176_ = v_isSharedCheck_1181_;
goto v_resetjp_1174_;
}
v_resetjp_1174_:
{
lean_object* v___x_1178_; 
if (v_isShared_1176_ == 0)
{
v___x_1178_ = v___x_1175_;
goto v_reusejp_1177_;
}
else
{
lean_object* v_reuseFailAlloc_1180_; 
v_reuseFailAlloc_1180_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1180_, 0, v_a_1173_);
v___x_1178_ = v_reuseFailAlloc_1180_;
goto v_reusejp_1177_;
}
v_reusejp_1177_:
{
lean_object* v___x_1179_; 
v___x_1179_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1179_, 0, v___x_1178_);
return v___x_1179_;
}
}
}
else
{
lean_object* v_a_1182_; lean_object* v___x_1184_; uint8_t v_isShared_1185_; uint8_t v_isSharedCheck_1194_; 
v_a_1182_ = lean_ctor_get(v_x_1171_, 0);
v_isSharedCheck_1194_ = !lean_is_exclusive(v_x_1171_);
if (v_isSharedCheck_1194_ == 0)
{
v___x_1184_ = v_x_1171_;
v_isShared_1185_ = v_isSharedCheck_1194_;
goto v_resetjp_1183_;
}
else
{
lean_inc(v_a_1182_);
lean_dec(v_x_1171_);
v___x_1184_ = lean_box(0);
v_isShared_1185_ = v_isSharedCheck_1194_;
goto v_resetjp_1183_;
}
v_resetjp_1183_:
{
lean_object* v___x_1186_; uint8_t v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1190_; 
v___x_1186_ = lean_unsigned_to_nat(0u);
v___x_1187_ = 0;
v___x_1188_ = l_Std_CancellationContext_fork(v_a_1182_);
if (v_isShared_1185_ == 0)
{
lean_ctor_set(v___x_1184_, 0, v___x_1188_);
v___x_1190_ = v___x_1184_;
goto v_reusejp_1189_;
}
else
{
lean_object* v_reuseFailAlloc_1193_; 
v_reuseFailAlloc_1193_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1193_, 0, v___x_1188_);
v___x_1190_ = v_reuseFailAlloc_1193_;
goto v_reusejp_1189_;
}
v_reusejp_1189_:
{
lean_object* v___x_1191_; lean_object* v___x_1192_; 
v___x_1191_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1191_, 0, v___x_1190_);
v___x_1192_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1186_, v___x_1187_, v___x_1191_, v___f_1170_);
return v___x_1192_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg___lam__0___boxed(lean_object* v___f_1195_, lean_object* v_x_1196_, lean_object* v___y_1197_){
_start:
{
lean_object* v_res_1198_; 
v_res_1198_ = l_Std_Async_ContextAsync_background___redArg___lam__0(v___f_1195_, v_x_1196_);
return v_res_1198_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg(lean_object* v_action_1199_, lean_object* v_prio_1200_, lean_object* v_a_1201_){
_start:
{
lean_object* v___f_1203_; lean_object* v___f_1204_; lean_object* v___f_1205_; lean_object* v___x_1206_; uint8_t v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; 
v___f_1203_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___f_1204_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_background___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_1204_, 0, v_action_1199_);
lean_closure_set(v___f_1204_, 1, v___f_1203_);
lean_closure_set(v___f_1204_, 2, v_prio_1200_);
v___f_1205_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_background___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1205_, 0, v___f_1204_);
v___x_1206_ = lean_unsigned_to_nat(0u);
v___x_1207_ = 0;
lean_inc_ref(v_a_1201_);
v___x_1208_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1208_, 0, v_a_1201_);
v___x_1209_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1209_, 0, v___x_1208_);
v___x_1210_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1206_, v___x_1207_, v___x_1209_, v___f_1205_);
return v___x_1210_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___redArg___boxed(lean_object* v_action_1211_, lean_object* v_prio_1212_, lean_object* v_a_1213_, lean_object* v_a_1214_){
_start:
{
lean_object* v_res_1215_; 
v_res_1215_ = l_Std_Async_ContextAsync_background___redArg(v_action_1211_, v_prio_1212_, v_a_1213_);
lean_dec_ref(v_a_1213_);
return v_res_1215_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background(lean_object* v_00_u03b1_1216_, lean_object* v_action_1217_, lean_object* v_prio_1218_, lean_object* v_a_1219_){
_start:
{
lean_object* v___f_1221_; lean_object* v___f_1222_; lean_object* v___f_1223_; lean_object* v___x_1224_; uint8_t v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; 
v___f_1221_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___f_1222_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_background___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_1222_, 0, v_action_1217_);
lean_closure_set(v___f_1222_, 1, v___f_1221_);
lean_closure_set(v___f_1222_, 2, v_prio_1218_);
v___f_1223_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_background___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1223_, 0, v___f_1222_);
v___x_1224_ = lean_unsigned_to_nat(0u);
v___x_1225_ = 0;
lean_inc_ref(v_a_1219_);
v___x_1226_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1226_, 0, v_a_1219_);
v___x_1227_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1227_, 0, v___x_1226_);
v___x_1228_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1224_, v___x_1225_, v___x_1227_, v___f_1223_);
return v___x_1228_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_background___boxed(lean_object* v_00_u03b1_1229_, lean_object* v_action_1230_, lean_object* v_prio_1231_, lean_object* v_a_1232_, lean_object* v_a_1233_){
_start:
{
lean_object* v_res_1234_; 
v_res_1234_ = l_Std_Async_ContextAsync_background(v_00_u03b1_1229_, v_action_1230_, v_prio_1231_, v_a_1232_);
lean_dec_ref(v_a_1232_);
return v_res_1234_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_disown___redArg___lam__1(lean_object* v_action_1235_, lean_object* v_prio_1236_, lean_object* v_x_1237_){
_start:
{
if (lean_obj_tag(v_x_1237_) == 0)
{
lean_object* v_a_1239_; lean_object* v___x_1241_; uint8_t v_isShared_1242_; uint8_t v_isSharedCheck_1247_; 
lean_dec(v_prio_1236_);
lean_dec_ref(v_action_1235_);
v_a_1239_ = lean_ctor_get(v_x_1237_, 0);
v_isSharedCheck_1247_ = !lean_is_exclusive(v_x_1237_);
if (v_isSharedCheck_1247_ == 0)
{
v___x_1241_ = v_x_1237_;
v_isShared_1242_ = v_isSharedCheck_1247_;
goto v_resetjp_1240_;
}
else
{
lean_inc(v_a_1239_);
lean_dec(v_x_1237_);
v___x_1241_ = lean_box(0);
v_isShared_1242_ = v_isSharedCheck_1247_;
goto v_resetjp_1240_;
}
v_resetjp_1240_:
{
lean_object* v___x_1244_; 
if (v_isShared_1242_ == 0)
{
v___x_1244_ = v___x_1241_;
goto v_reusejp_1243_;
}
else
{
lean_object* v_reuseFailAlloc_1246_; 
v_reuseFailAlloc_1246_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1246_, 0, v_a_1239_);
v___x_1244_ = v_reuseFailAlloc_1246_;
goto v_reusejp_1243_;
}
v_reusejp_1243_:
{
lean_object* v___x_1245_; 
v___x_1245_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1245_, 0, v___x_1244_);
return v___x_1245_;
}
}
}
else
{
lean_object* v_a_1248_; lean_object* v___f_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; 
v_a_1248_ = lean_ctor_get(v_x_1237_, 0);
lean_inc(v_a_1248_);
lean_dec_ref_known(v_x_1237_, 1);
v___f_1249_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_background___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_1249_, 0, v_action_1235_);
lean_closure_set(v___f_1249_, 1, v_a_1248_);
v___x_1250_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1250_, 0, lean_box(0));
lean_closure_set(v___x_1250_, 1, v___f_1249_);
v___x_1251_ = lean_io_as_task(v___x_1250_, v_prio_1236_);
lean_dec_ref(v___x_1251_);
v___x_1252_ = ((lean_object*)(l_Std_Async_ContextAsync_background___redArg___lam__3___closed__1));
return v___x_1252_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_disown___redArg___lam__1___boxed(lean_object* v_action_1253_, lean_object* v_prio_1254_, lean_object* v_x_1255_, lean_object* v___y_1256_){
_start:
{
lean_object* v_res_1257_; 
v_res_1257_ = l_Std_Async_ContextAsync_disown___redArg___lam__1(v_action_1253_, v_prio_1254_, v_x_1255_);
return v_res_1257_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_disown___redArg(lean_object* v_action_1258_, lean_object* v_prio_1259_){
_start:
{
lean_object* v___f_1261_; lean_object* v___x_1262_; uint8_t v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; 
v___f_1261_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_disown___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1261_, 0, v_action_1258_);
lean_closure_set(v___f_1261_, 1, v_prio_1259_);
v___x_1262_ = lean_unsigned_to_nat(0u);
v___x_1263_ = 0;
v___x_1264_ = l_Std_CancellationContext_new();
v___x_1265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1265_, 0, v___x_1264_);
v___x_1266_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1266_, 0, v___x_1265_);
v___x_1267_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1262_, v___x_1263_, v___x_1266_, v___f_1261_);
return v___x_1267_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_disown___redArg___boxed(lean_object* v_action_1268_, lean_object* v_prio_1269_, lean_object* v_a_1270_){
_start:
{
lean_object* v_res_1271_; 
v_res_1271_ = l_Std_Async_ContextAsync_disown___redArg(v_action_1268_, v_prio_1269_);
return v_res_1271_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_disown(lean_object* v_00_u03b1_1272_, lean_object* v_action_1273_, lean_object* v_prio_1274_, lean_object* v_a_1275_){
_start:
{
lean_object* v___f_1277_; lean_object* v___x_1278_; uint8_t v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; 
v___f_1277_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_disown___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1277_, 0, v_action_1273_);
lean_closure_set(v___f_1277_, 1, v_prio_1274_);
v___x_1278_ = lean_unsigned_to_nat(0u);
v___x_1279_ = 0;
v___x_1280_ = l_Std_CancellationContext_new();
v___x_1281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1281_, 0, v___x_1280_);
v___x_1282_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1282_, 0, v___x_1281_);
v___x_1283_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1278_, v___x_1279_, v___x_1282_, v___f_1277_);
return v___x_1283_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_disown___boxed(lean_object* v_00_u03b1_1284_, lean_object* v_action_1285_, lean_object* v_prio_1286_, lean_object* v_a_1287_, lean_object* v_a_1288_){
_start:
{
lean_object* v_res_1289_; 
v_res_1289_ = l_Std_Async_ContextAsync_disown(v_00_u03b1_1284_, v_action_1285_, v_prio_1286_, v_a_1287_);
lean_dec_ref(v_a_1287_);
return v_res_1289_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__1(lean_object* v_a_1290_){
_start:
{
lean_object* v___x_1291_; 
v___x_1291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1291_, 0, v_a_1290_);
return v___x_1291_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__0(lean_object* v_a_1292_, lean_object* v_x_1293_){
_start:
{
if (lean_obj_tag(v_x_1293_) == 0)
{
lean_object* v_a_1295_; lean_object* v___x_1297_; uint8_t v_isShared_1298_; uint8_t v_isSharedCheck_1303_; 
lean_dec_ref(v_a_1292_);
v_a_1295_ = lean_ctor_get(v_x_1293_, 0);
v_isSharedCheck_1303_ = !lean_is_exclusive(v_x_1293_);
if (v_isSharedCheck_1303_ == 0)
{
v___x_1297_ = v_x_1293_;
v_isShared_1298_ = v_isSharedCheck_1303_;
goto v_resetjp_1296_;
}
else
{
lean_inc(v_a_1295_);
lean_dec(v_x_1293_);
v___x_1297_ = lean_box(0);
v_isShared_1298_ = v_isSharedCheck_1303_;
goto v_resetjp_1296_;
}
v_resetjp_1296_:
{
lean_object* v___x_1300_; 
if (v_isShared_1298_ == 0)
{
v___x_1300_ = v___x_1297_;
goto v_reusejp_1299_;
}
else
{
lean_object* v_reuseFailAlloc_1302_; 
v_reuseFailAlloc_1302_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1302_, 0, v_a_1295_);
v___x_1300_ = v_reuseFailAlloc_1302_;
goto v_reusejp_1299_;
}
v_reusejp_1299_:
{
lean_object* v___x_1301_; 
v___x_1301_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1301_, 0, v___x_1300_);
return v___x_1301_;
}
}
}
else
{
lean_object* v___x_1304_; 
lean_dec_ref_known(v_x_1293_, 1);
v___x_1304_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1304_, 0, v_a_1292_);
return v___x_1304_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__0___boxed(lean_object* v_a_1305_, lean_object* v_x_1306_, lean_object* v___y_1307_){
_start:
{
lean_object* v_res_1308_; 
v_res_1308_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__0(v_a_1305_, v_x_1306_);
return v_res_1308_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__2(lean_object* v_a_1309_, lean_object* v_x_1310_){
_start:
{
if (lean_obj_tag(v_x_1310_) == 0)
{
lean_object* v_a_1312_; lean_object* v___x_1314_; uint8_t v_isShared_1315_; uint8_t v_isSharedCheck_1320_; 
lean_dec_ref(v_a_1309_);
v_a_1312_ = lean_ctor_get(v_x_1310_, 0);
v_isSharedCheck_1320_ = !lean_is_exclusive(v_x_1310_);
if (v_isSharedCheck_1320_ == 0)
{
v___x_1314_ = v_x_1310_;
v_isShared_1315_ = v_isSharedCheck_1320_;
goto v_resetjp_1313_;
}
else
{
lean_inc(v_a_1312_);
lean_dec(v_x_1310_);
v___x_1314_ = lean_box(0);
v_isShared_1315_ = v_isSharedCheck_1320_;
goto v_resetjp_1313_;
}
v_resetjp_1313_:
{
lean_object* v___x_1317_; 
if (v_isShared_1315_ == 0)
{
v___x_1317_ = v___x_1314_;
goto v_reusejp_1316_;
}
else
{
lean_object* v_reuseFailAlloc_1319_; 
v_reuseFailAlloc_1319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1319_, 0, v_a_1312_);
v___x_1317_ = v_reuseFailAlloc_1319_;
goto v_reusejp_1316_;
}
v_reusejp_1316_:
{
lean_object* v___x_1318_; 
v___x_1318_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1318_, 0, v___x_1317_);
return v___x_1318_;
}
}
}
else
{
lean_object* v_a_1321_; lean_object* v___x_1323_; uint8_t v_isShared_1324_; uint8_t v_isSharedCheck_1335_; 
v_a_1321_ = lean_ctor_get(v_x_1310_, 0);
v_isSharedCheck_1335_ = !lean_is_exclusive(v_x_1310_);
if (v_isSharedCheck_1335_ == 0)
{
v___x_1323_ = v_x_1310_;
v_isShared_1324_ = v_isSharedCheck_1335_;
goto v_resetjp_1322_;
}
else
{
lean_inc(v_a_1321_);
lean_dec(v_x_1310_);
v___x_1323_ = lean_box(0);
v_isShared_1324_ = v_isSharedCheck_1335_;
goto v_resetjp_1322_;
}
v_resetjp_1322_:
{
lean_object* v___f_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; uint8_t v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1331_; 
v___f_1325_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1325_, 0, v_a_1321_);
v___x_1326_ = lean_box(2);
v___x_1327_ = lean_unsigned_to_nat(0u);
v___x_1328_ = 0;
v___x_1329_ = l_Std_CancellationContext_cancel(v_a_1309_, v___x_1326_);
if (v_isShared_1324_ == 0)
{
lean_ctor_set(v___x_1323_, 0, v___x_1329_);
v___x_1331_ = v___x_1323_;
goto v_reusejp_1330_;
}
else
{
lean_object* v_reuseFailAlloc_1334_; 
v_reuseFailAlloc_1334_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1334_, 0, v___x_1329_);
v___x_1331_ = v_reuseFailAlloc_1334_;
goto v_reusejp_1330_;
}
v_reusejp_1330_:
{
lean_object* v___x_1332_; lean_object* v___x_1333_; 
v___x_1332_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1332_, 0, v___x_1331_);
v___x_1333_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1327_, v___x_1328_, v___x_1332_, v___f_1325_);
return v___x_1333_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__2___boxed(lean_object* v_a_1336_, lean_object* v_x_1337_, lean_object* v___y_1338_){
_start:
{
lean_object* v_res_1339_; 
v_res_1339_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__2(v_a_1336_, v_x_1337_);
return v_res_1339_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__3(lean_object* v_a_1340_, lean_object* v_x_1341_){
_start:
{
if (lean_obj_tag(v_x_1341_) == 0)
{
lean_object* v_a_1343_; lean_object* v___x_1345_; uint8_t v_isShared_1346_; uint8_t v_isSharedCheck_1351_; 
v_a_1343_ = lean_ctor_get(v_x_1341_, 0);
v_isSharedCheck_1351_ = !lean_is_exclusive(v_x_1341_);
if (v_isSharedCheck_1351_ == 0)
{
v___x_1345_ = v_x_1341_;
v_isShared_1346_ = v_isSharedCheck_1351_;
goto v_resetjp_1344_;
}
else
{
lean_inc(v_a_1343_);
lean_dec(v_x_1341_);
v___x_1345_ = lean_box(0);
v_isShared_1346_ = v_isSharedCheck_1351_;
goto v_resetjp_1344_;
}
v_resetjp_1344_:
{
lean_object* v___x_1348_; 
if (v_isShared_1346_ == 0)
{
v___x_1348_ = v___x_1345_;
goto v_reusejp_1347_;
}
else
{
lean_object* v_reuseFailAlloc_1350_; 
v_reuseFailAlloc_1350_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1350_, 0, v_a_1343_);
v___x_1348_ = v_reuseFailAlloc_1350_;
goto v_reusejp_1347_;
}
v_reusejp_1347_:
{
lean_object* v___x_1349_; 
v___x_1349_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1349_, 0, v___x_1348_);
return v___x_1349_;
}
}
}
else
{
lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; 
v___x_1352_ = lean_io_promise_resolve(v_x_1341_, v_a_1340_);
v___x_1353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1353_, 0, v___x_1352_);
v___x_1354_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1354_, 0, v___x_1353_);
return v___x_1354_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__3___boxed(lean_object* v_a_1355_, lean_object* v_x_1356_, lean_object* v___y_1357_){
_start:
{
lean_object* v_res_1358_; 
v_res_1358_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__3(v_a_1355_, v_x_1356_);
lean_dec(v_a_1355_);
return v_res_1358_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__4(lean_object* v_a_1359_, lean_object* v_x_1360_){
_start:
{
if (lean_obj_tag(v_x_1360_) == 0)
{
lean_object* v_a_1362_; lean_object* v___x_1364_; uint8_t v_isShared_1365_; uint8_t v_isSharedCheck_1371_; 
v_a_1362_ = lean_ctor_get(v_x_1360_, 0);
v_isSharedCheck_1371_ = !lean_is_exclusive(v_x_1360_);
if (v_isSharedCheck_1371_ == 0)
{
v___x_1364_ = v_x_1360_;
v_isShared_1365_ = v_isSharedCheck_1371_;
goto v_resetjp_1363_;
}
else
{
lean_inc(v_a_1362_);
lean_dec(v_x_1360_);
v___x_1364_ = lean_box(0);
v_isShared_1365_ = v_isSharedCheck_1371_;
goto v_resetjp_1363_;
}
v_resetjp_1363_:
{
lean_object* v___x_1367_; 
if (v_isShared_1365_ == 0)
{
v___x_1367_ = v___x_1364_;
goto v_reusejp_1366_;
}
else
{
lean_object* v_reuseFailAlloc_1370_; 
v_reuseFailAlloc_1370_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1370_, 0, v_a_1362_);
v___x_1367_ = v_reuseFailAlloc_1370_;
goto v_reusejp_1366_;
}
v_reusejp_1366_:
{
lean_object* v___x_1368_; lean_object* v___x_1369_; 
v___x_1368_ = lean_io_promise_resolve(v___x_1367_, v_a_1359_);
v___x_1369_ = ((lean_object*)(l_Std_Async_ContextAsync_background___redArg___lam__3___closed__1));
return v___x_1369_;
}
}
}
else
{
lean_object* v___x_1372_; 
v___x_1372_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1372_, 0, v_x_1360_);
return v___x_1372_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__4___boxed(lean_object* v_a_1373_, lean_object* v_x_1374_, lean_object* v___y_1375_){
_start:
{
lean_object* v_res_1376_; 
v_res_1376_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__4(v_a_1373_, v_x_1374_);
lean_dec(v_a_1373_);
return v_res_1376_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__5(lean_object* v_a_1377_, lean_object* v___f_1378_, lean_object* v___f_1379_){
_start:
{
lean_object* v___x_1381_; uint8_t v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; 
v___x_1381_ = lean_unsigned_to_nat(0u);
v___x_1382_ = 0;
v___x_1383_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1383_, 0, v_a_1377_);
v___x_1384_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1381_, v___x_1382_, v___x_1383_, v___f_1378_);
v___x_1385_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1381_, v___x_1382_, v___x_1384_, v___f_1379_);
return v___x_1385_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__5___boxed(lean_object* v_a_1386_, lean_object* v___f_1387_, lean_object* v___f_1388_, lean_object* v___y_1389_){
_start:
{
lean_object* v_res_1390_; 
v_res_1390_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__5(v_a_1386_, v___f_1387_, v___f_1388_);
return v_res_1390_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__6(lean_object* v___f_1391_, lean_object* v___f_1392_, lean_object* v_prio_1393_, lean_object* v_x_1394_){
_start:
{
if (lean_obj_tag(v_x_1394_) == 0)
{
lean_object* v_a_1396_; lean_object* v___x_1398_; uint8_t v_isShared_1399_; uint8_t v_isSharedCheck_1404_; 
lean_dec(v_prio_1393_);
lean_dec_ref(v___f_1392_);
lean_dec_ref(v___f_1391_);
v_a_1396_ = lean_ctor_get(v_x_1394_, 0);
v_isSharedCheck_1404_ = !lean_is_exclusive(v_x_1394_);
if (v_isSharedCheck_1404_ == 0)
{
v___x_1398_ = v_x_1394_;
v_isShared_1399_ = v_isSharedCheck_1404_;
goto v_resetjp_1397_;
}
else
{
lean_inc(v_a_1396_);
lean_dec(v_x_1394_);
v___x_1398_ = lean_box(0);
v_isShared_1399_ = v_isSharedCheck_1404_;
goto v_resetjp_1397_;
}
v_resetjp_1397_:
{
lean_object* v___x_1401_; 
if (v_isShared_1399_ == 0)
{
v___x_1401_ = v___x_1398_;
goto v_reusejp_1400_;
}
else
{
lean_object* v_reuseFailAlloc_1403_; 
v_reuseFailAlloc_1403_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1403_, 0, v_a_1396_);
v___x_1401_ = v_reuseFailAlloc_1403_;
goto v_reusejp_1400_;
}
v_reusejp_1400_:
{
lean_object* v___x_1402_; 
v___x_1402_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1402_, 0, v___x_1401_);
return v___x_1402_;
}
}
}
else
{
lean_object* v_a_1405_; lean_object* v___f_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; 
v_a_1405_ = lean_ctor_get(v_x_1394_, 0);
lean_inc(v_a_1405_);
lean_dec_ref_known(v_x_1394_, 1);
v___f_1406_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__5___boxed), 4, 3);
lean_closure_set(v___f_1406_, 0, v_a_1405_);
lean_closure_set(v___f_1406_, 1, v___f_1391_);
lean_closure_set(v___f_1406_, 2, v___f_1392_);
v___x_1407_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1407_, 0, lean_box(0));
lean_closure_set(v___x_1407_, 1, v___f_1406_);
v___x_1408_ = lean_io_as_task(v___x_1407_, v_prio_1393_);
lean_dec_ref(v___x_1408_);
v___x_1409_ = ((lean_object*)(l_Std_Async_ContextAsync_background___redArg___lam__3___closed__1));
return v___x_1409_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__6___boxed(lean_object* v___f_1410_, lean_object* v___f_1411_, lean_object* v_prio_1412_, lean_object* v_x_1413_, lean_object* v___y_1414_){
_start:
{
lean_object* v_res_1415_; 
v_res_1415_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__6(v___f_1410_, v___f_1411_, v_prio_1412_, v_x_1413_);
return v_res_1415_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__7(lean_object* v_x_1416_, lean_object* v_a_1417_){
_start:
{
lean_object* v___x_1419_; 
v___x_1419_ = lean_apply_2(v_x_1416_, v_a_1417_, lean_box(0));
return v___x_1419_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__7___boxed(lean_object* v_x_1420_, lean_object* v_a_1421_, lean_object* v___y_1422_){
_start:
{
lean_object* v_res_1423_; 
v_res_1423_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__7(v_x_1420_, v_a_1421_);
return v_res_1423_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__8(lean_object* v_x_1424_, lean_object* v_prio_1425_, lean_object* v___f_1426_, lean_object* v___f_1427_, lean_object* v_x_1428_){
_start:
{
if (lean_obj_tag(v_x_1428_) == 0)
{
lean_object* v_a_1430_; lean_object* v___x_1432_; uint8_t v_isShared_1433_; uint8_t v_isSharedCheck_1438_; 
lean_dec_ref(v___f_1427_);
lean_dec_ref(v___f_1426_);
lean_dec(v_prio_1425_);
lean_dec_ref(v_x_1424_);
v_a_1430_ = lean_ctor_get(v_x_1428_, 0);
v_isSharedCheck_1438_ = !lean_is_exclusive(v_x_1428_);
if (v_isSharedCheck_1438_ == 0)
{
v___x_1432_ = v_x_1428_;
v_isShared_1433_ = v_isSharedCheck_1438_;
goto v_resetjp_1431_;
}
else
{
lean_inc(v_a_1430_);
lean_dec(v_x_1428_);
v___x_1432_ = lean_box(0);
v_isShared_1433_ = v_isSharedCheck_1438_;
goto v_resetjp_1431_;
}
v_resetjp_1431_:
{
lean_object* v___x_1435_; 
if (v_isShared_1433_ == 0)
{
v___x_1435_ = v___x_1432_;
goto v_reusejp_1434_;
}
else
{
lean_object* v_reuseFailAlloc_1437_; 
v_reuseFailAlloc_1437_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1437_, 0, v_a_1430_);
v___x_1435_ = v_reuseFailAlloc_1437_;
goto v_reusejp_1434_;
}
v_reusejp_1434_:
{
lean_object* v___x_1436_; 
v___x_1436_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1436_, 0, v___x_1435_);
return v___x_1436_;
}
}
}
else
{
lean_object* v_a_1439_; lean_object* v___x_1441_; uint8_t v_isShared_1442_; uint8_t v_isSharedCheck_1455_; 
v_a_1439_ = lean_ctor_get(v_x_1428_, 0);
v_isSharedCheck_1455_ = !lean_is_exclusive(v_x_1428_);
if (v_isSharedCheck_1455_ == 0)
{
v___x_1441_ = v_x_1428_;
v_isShared_1442_ = v_isSharedCheck_1455_;
goto v_resetjp_1440_;
}
else
{
lean_inc(v_a_1439_);
lean_dec(v_x_1428_);
v___x_1441_ = lean_box(0);
v_isShared_1442_ = v_isSharedCheck_1455_;
goto v_resetjp_1440_;
}
v_resetjp_1440_:
{
lean_object* v___f_1443_; lean_object* v___x_1444_; uint8_t v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; uint8_t v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1451_; 
v___f_1443_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__7___boxed), 3, 2);
lean_closure_set(v___f_1443_, 0, v_x_1424_);
lean_closure_set(v___f_1443_, 1, v_a_1439_);
v___x_1444_ = lean_unsigned_to_nat(0u);
v___x_1445_ = 0;
v___x_1446_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1446_, 0, lean_box(0));
lean_closure_set(v___x_1446_, 1, v___f_1443_);
v___x_1447_ = lean_io_as_task(v___x_1446_, v_prio_1425_);
v___x_1448_ = 1;
v___x_1449_ = lean_task_bind(v___x_1447_, v___f_1426_, v___x_1444_, v___x_1448_);
if (v_isShared_1442_ == 0)
{
lean_ctor_set(v___x_1441_, 0, v___x_1449_);
v___x_1451_ = v___x_1441_;
goto v_reusejp_1450_;
}
else
{
lean_object* v_reuseFailAlloc_1454_; 
v_reuseFailAlloc_1454_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1454_, 0, v___x_1449_);
v___x_1451_ = v_reuseFailAlloc_1454_;
goto v_reusejp_1450_;
}
v_reusejp_1450_:
{
lean_object* v___x_1452_; lean_object* v___x_1453_; 
v___x_1452_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1452_, 0, v___x_1451_);
v___x_1453_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1444_, v___x_1445_, v___x_1452_, v___f_1427_);
return v___x_1453_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__8___boxed(lean_object* v_x_1456_, lean_object* v_prio_1457_, lean_object* v___f_1458_, lean_object* v___f_1459_, lean_object* v_x_1460_, lean_object* v___y_1461_){
_start:
{
lean_object* v_res_1462_; 
v_res_1462_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__8(v_x_1456_, v_prio_1457_, v___f_1458_, v___f_1459_, v_x_1460_);
return v_res_1462_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__9(lean_object* v_prio_1463_, lean_object* v___f_1464_, lean_object* v___f_1465_, lean_object* v_a_1466_, lean_object* v_x_1467_, lean_object* v___y_1468_){
_start:
{
lean_object* v___f_1470_; lean_object* v___x_1471_; uint8_t v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; 
v___f_1470_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__8___boxed), 6, 4);
lean_closure_set(v___f_1470_, 0, v_x_1467_);
lean_closure_set(v___f_1470_, 1, v_prio_1463_);
lean_closure_set(v___f_1470_, 2, v___f_1464_);
lean_closure_set(v___f_1470_, 3, v___f_1465_);
v___x_1471_ = lean_unsigned_to_nat(0u);
v___x_1472_ = 0;
v___x_1473_ = l_Std_CancellationContext_fork(v_a_1466_);
v___x_1474_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1474_, 0, v___x_1473_);
v___x_1475_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1475_, 0, v___x_1474_);
v___x_1476_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1471_, v___x_1472_, v___x_1475_, v___f_1470_);
return v___x_1476_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__9___boxed(lean_object* v_prio_1477_, lean_object* v___f_1478_, lean_object* v___f_1479_, lean_object* v_a_1480_, lean_object* v_x_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_){
_start:
{
lean_object* v_res_1484_; 
v_res_1484_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__9(v_prio_1477_, v___f_1478_, v___f_1479_, v_a_1480_, v_x_1481_, v___y_1482_);
lean_dec_ref(v___y_1482_);
return v_res_1484_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__10(lean_object* v_a_1485_, lean_object* v___f_1486_, lean_object* v___f_1487_, lean_object* v_x_1488_){
_start:
{
if (lean_obj_tag(v_x_1488_) == 0)
{
lean_object* v_a_1490_; lean_object* v___x_1492_; uint8_t v_isShared_1493_; uint8_t v_isSharedCheck_1498_; 
lean_dec_ref(v___f_1487_);
lean_dec_ref(v___f_1486_);
v_a_1490_ = lean_ctor_get(v_x_1488_, 0);
v_isSharedCheck_1498_ = !lean_is_exclusive(v_x_1488_);
if (v_isSharedCheck_1498_ == 0)
{
v___x_1492_ = v_x_1488_;
v_isShared_1493_ = v_isSharedCheck_1498_;
goto v_resetjp_1491_;
}
else
{
lean_inc(v_a_1490_);
lean_dec(v_x_1488_);
v___x_1492_ = lean_box(0);
v_isShared_1493_ = v_isSharedCheck_1498_;
goto v_resetjp_1491_;
}
v_resetjp_1491_:
{
lean_object* v___x_1495_; 
if (v_isShared_1493_ == 0)
{
v___x_1495_ = v___x_1492_;
goto v_reusejp_1494_;
}
else
{
lean_object* v_reuseFailAlloc_1497_; 
v_reuseFailAlloc_1497_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1497_, 0, v_a_1490_);
v___x_1495_ = v_reuseFailAlloc_1497_;
goto v_reusejp_1494_;
}
v_reusejp_1494_:
{
lean_object* v___x_1496_; 
v___x_1496_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1496_, 0, v___x_1495_);
return v___x_1496_;
}
}
}
else
{
lean_object* v___x_1499_; uint8_t v___x_1500_; lean_object* v___x_1501_; uint8_t v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; 
lean_dec_ref_known(v_x_1488_, 1);
v___x_1499_ = lean_unsigned_to_nat(0u);
v___x_1500_ = 0;
v___x_1501_ = l_IO_Promise_result_x21___redArg(v_a_1485_);
v___x_1502_ = 1;
v___x_1503_ = lean_task_map(v___f_1486_, v___x_1501_, v___x_1499_, v___x_1502_);
v___x_1504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1504_, 0, v___x_1503_);
v___x_1505_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1499_, v___x_1500_, v___x_1504_, v___f_1487_);
return v___x_1505_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__10___boxed(lean_object* v_a_1506_, lean_object* v___f_1507_, lean_object* v___f_1508_, lean_object* v_x_1509_, lean_object* v___y_1510_){
_start:
{
lean_object* v_res_1511_; 
v_res_1511_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__10(v_a_1506_, v___f_1507_, v___f_1508_, v_x_1509_);
lean_dec(v_a_1506_);
return v_res_1511_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__11(lean_object* v_prio_1512_, lean_object* v___f_1513_, lean_object* v_a_1514_, lean_object* v___f_1515_, lean_object* v___f_1516_, lean_object* v_inst_1517_, lean_object* v_xs_1518_, lean_object* v_a_1519_, lean_object* v_x_1520_){
_start:
{
if (lean_obj_tag(v_x_1520_) == 0)
{
lean_object* v_a_1522_; lean_object* v___x_1524_; uint8_t v_isShared_1525_; uint8_t v_isSharedCheck_1530_; 
lean_dec(v_xs_1518_);
lean_dec_ref(v_inst_1517_);
lean_dec_ref(v___f_1516_);
lean_dec_ref(v___f_1515_);
lean_dec_ref(v_a_1514_);
lean_dec_ref(v___f_1513_);
lean_dec(v_prio_1512_);
v_a_1522_ = lean_ctor_get(v_x_1520_, 0);
v_isSharedCheck_1530_ = !lean_is_exclusive(v_x_1520_);
if (v_isSharedCheck_1530_ == 0)
{
v___x_1524_ = v_x_1520_;
v_isShared_1525_ = v_isSharedCheck_1530_;
goto v_resetjp_1523_;
}
else
{
lean_inc(v_a_1522_);
lean_dec(v_x_1520_);
v___x_1524_ = lean_box(0);
v_isShared_1525_ = v_isSharedCheck_1530_;
goto v_resetjp_1523_;
}
v_resetjp_1523_:
{
lean_object* v___x_1527_; 
if (v_isShared_1525_ == 0)
{
v___x_1527_ = v___x_1524_;
goto v_reusejp_1526_;
}
else
{
lean_object* v_reuseFailAlloc_1529_; 
v_reuseFailAlloc_1529_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1529_, 0, v_a_1522_);
v___x_1527_ = v_reuseFailAlloc_1529_;
goto v_reusejp_1526_;
}
v_reusejp_1526_:
{
lean_object* v___x_1528_; 
v___x_1528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1528_, 0, v___x_1527_);
return v___x_1528_;
}
}
}
else
{
lean_object* v_a_1531_; lean_object* v___f_1532_; lean_object* v___f_1533_; lean_object* v___f_1534_; lean_object* v___f_1535_; lean_object* v___f_1536_; lean_object* v___x_1537_; uint8_t v___x_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; 
v_a_1531_ = lean_ctor_get(v_x_1520_, 0);
lean_inc_n(v_a_1531_, 3);
lean_dec_ref_known(v_x_1520_, 1);
v___f_1532_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_1532_, 0, v_a_1531_);
v___f_1533_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__4___boxed), 3, 1);
lean_closure_set(v___f_1533_, 0, v_a_1531_);
lean_inc(v_prio_1512_);
v___f_1534_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__6___boxed), 5, 3);
lean_closure_set(v___f_1534_, 0, v___f_1532_);
lean_closure_set(v___f_1534_, 1, v___f_1533_);
lean_closure_set(v___f_1534_, 2, v_prio_1512_);
v___f_1535_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__9___boxed), 7, 4);
lean_closure_set(v___f_1535_, 0, v_prio_1512_);
lean_closure_set(v___f_1535_, 1, v___f_1513_);
lean_closure_set(v___f_1535_, 2, v___f_1534_);
lean_closure_set(v___f_1535_, 3, v_a_1514_);
v___f_1536_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__10___boxed), 5, 3);
lean_closure_set(v___f_1536_, 0, v_a_1531_);
lean_closure_set(v___f_1536_, 1, v___f_1515_);
lean_closure_set(v___f_1536_, 2, v___f_1516_);
v___x_1537_ = lean_unsigned_to_nat(0u);
v___x_1538_ = 0;
lean_inc_ref(v_a_1519_);
v___x_1539_ = lean_apply_4(v_inst_1517_, v_xs_1518_, v___f_1535_, v_a_1519_, lean_box(0));
v___x_1540_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1537_, v___x_1538_, v___x_1539_, v___f_1536_);
return v___x_1540_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__11___boxed(lean_object* v_prio_1541_, lean_object* v___f_1542_, lean_object* v_a_1543_, lean_object* v___f_1544_, lean_object* v___f_1545_, lean_object* v_inst_1546_, lean_object* v_xs_1547_, lean_object* v_a_1548_, lean_object* v_x_1549_, lean_object* v___y_1550_){
_start:
{
lean_object* v_res_1551_; 
v_res_1551_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__11(v_prio_1541_, v___f_1542_, v_a_1543_, v___f_1544_, v___f_1545_, v_inst_1546_, v_xs_1547_, v_a_1548_, v_x_1549_);
lean_dec_ref(v_a_1548_);
return v_res_1551_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__12(lean_object* v_prio_1552_, lean_object* v___f_1553_, lean_object* v___f_1554_, lean_object* v_inst_1555_, lean_object* v_xs_1556_, lean_object* v_a_1557_, lean_object* v_x_1558_){
_start:
{
if (lean_obj_tag(v_x_1558_) == 0)
{
lean_object* v_a_1560_; lean_object* v___x_1562_; uint8_t v_isShared_1563_; uint8_t v_isSharedCheck_1568_; 
lean_dec(v_xs_1556_);
lean_dec_ref(v_inst_1555_);
lean_dec_ref(v___f_1554_);
lean_dec_ref(v___f_1553_);
lean_dec(v_prio_1552_);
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
lean_object* v_a_1569_; lean_object* v___x_1571_; uint8_t v_isShared_1572_; uint8_t v_isSharedCheck_1583_; 
v_a_1569_ = lean_ctor_get(v_x_1558_, 0);
v_isSharedCheck_1583_ = !lean_is_exclusive(v_x_1558_);
if (v_isSharedCheck_1583_ == 0)
{
v___x_1571_ = v_x_1558_;
v_isShared_1572_ = v_isSharedCheck_1583_;
goto v_resetjp_1570_;
}
else
{
lean_inc(v_a_1569_);
lean_dec(v_x_1558_);
v___x_1571_ = lean_box(0);
v_isShared_1572_ = v_isSharedCheck_1583_;
goto v_resetjp_1570_;
}
v_resetjp_1570_:
{
lean_object* v___f_1573_; lean_object* v___f_1574_; lean_object* v___x_1575_; uint8_t v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1579_; 
lean_inc(v_a_1569_);
v___f_1573_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__2___boxed), 3, 1);
lean_closure_set(v___f_1573_, 0, v_a_1569_);
lean_inc_ref(v_a_1557_);
v___f_1574_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__11___boxed), 10, 8);
lean_closure_set(v___f_1574_, 0, v_prio_1552_);
lean_closure_set(v___f_1574_, 1, v___f_1553_);
lean_closure_set(v___f_1574_, 2, v_a_1569_);
lean_closure_set(v___f_1574_, 3, v___f_1554_);
lean_closure_set(v___f_1574_, 4, v___f_1573_);
lean_closure_set(v___f_1574_, 5, v_inst_1555_);
lean_closure_set(v___f_1574_, 6, v_xs_1556_);
lean_closure_set(v___f_1574_, 7, v_a_1557_);
v___x_1575_ = lean_unsigned_to_nat(0u);
v___x_1576_ = 0;
v___x_1577_ = lean_io_promise_new();
if (v_isShared_1572_ == 0)
{
lean_ctor_set(v___x_1571_, 0, v___x_1577_);
v___x_1579_ = v___x_1571_;
goto v_reusejp_1578_;
}
else
{
lean_object* v_reuseFailAlloc_1582_; 
v_reuseFailAlloc_1582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1582_, 0, v___x_1577_);
v___x_1579_ = v_reuseFailAlloc_1582_;
goto v_reusejp_1578_;
}
v_reusejp_1578_:
{
lean_object* v___x_1580_; lean_object* v___x_1581_; 
v___x_1580_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1580_, 0, v___x_1579_);
v___x_1581_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1575_, v___x_1576_, v___x_1580_, v___f_1574_);
return v___x_1581_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__12___boxed(lean_object* v_prio_1584_, lean_object* v___f_1585_, lean_object* v___f_1586_, lean_object* v_inst_1587_, lean_object* v_xs_1588_, lean_object* v_a_1589_, lean_object* v_x_1590_, lean_object* v___y_1591_){
_start:
{
lean_object* v_res_1592_; 
v_res_1592_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__12(v_prio_1584_, v___f_1585_, v___f_1586_, v_inst_1587_, v_xs_1588_, v_a_1589_, v_x_1590_);
lean_dec_ref(v_a_1589_);
return v_res_1592_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__13(lean_object* v___f_1593_, lean_object* v_x_1594_){
_start:
{
if (lean_obj_tag(v_x_1594_) == 0)
{
lean_object* v_a_1596_; lean_object* v___x_1598_; uint8_t v_isShared_1599_; uint8_t v_isSharedCheck_1604_; 
lean_dec_ref(v___f_1593_);
v_a_1596_ = lean_ctor_get(v_x_1594_, 0);
v_isSharedCheck_1604_ = !lean_is_exclusive(v_x_1594_);
if (v_isSharedCheck_1604_ == 0)
{
v___x_1598_ = v_x_1594_;
v_isShared_1599_ = v_isSharedCheck_1604_;
goto v_resetjp_1597_;
}
else
{
lean_inc(v_a_1596_);
lean_dec(v_x_1594_);
v___x_1598_ = lean_box(0);
v_isShared_1599_ = v_isSharedCheck_1604_;
goto v_resetjp_1597_;
}
v_resetjp_1597_:
{
lean_object* v___x_1601_; 
if (v_isShared_1599_ == 0)
{
v___x_1601_ = v___x_1598_;
goto v_reusejp_1600_;
}
else
{
lean_object* v_reuseFailAlloc_1603_; 
v_reuseFailAlloc_1603_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1603_, 0, v_a_1596_);
v___x_1601_ = v_reuseFailAlloc_1603_;
goto v_reusejp_1600_;
}
v_reusejp_1600_:
{
lean_object* v___x_1602_; 
v___x_1602_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1602_, 0, v___x_1601_);
return v___x_1602_;
}
}
}
else
{
lean_object* v_a_1605_; lean_object* v___x_1607_; uint8_t v_isShared_1608_; uint8_t v_isSharedCheck_1617_; 
v_a_1605_ = lean_ctor_get(v_x_1594_, 0);
v_isSharedCheck_1617_ = !lean_is_exclusive(v_x_1594_);
if (v_isSharedCheck_1617_ == 0)
{
v___x_1607_ = v_x_1594_;
v_isShared_1608_ = v_isSharedCheck_1617_;
goto v_resetjp_1606_;
}
else
{
lean_inc(v_a_1605_);
lean_dec(v_x_1594_);
v___x_1607_ = lean_box(0);
v_isShared_1608_ = v_isSharedCheck_1617_;
goto v_resetjp_1606_;
}
v_resetjp_1606_:
{
lean_object* v___x_1609_; uint8_t v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1613_; 
v___x_1609_ = lean_unsigned_to_nat(0u);
v___x_1610_ = 0;
v___x_1611_ = l_Std_CancellationContext_fork(v_a_1605_);
if (v_isShared_1608_ == 0)
{
lean_ctor_set(v___x_1607_, 0, v___x_1611_);
v___x_1613_ = v___x_1607_;
goto v_reusejp_1612_;
}
else
{
lean_object* v_reuseFailAlloc_1616_; 
v_reuseFailAlloc_1616_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1616_, 0, v___x_1611_);
v___x_1613_ = v_reuseFailAlloc_1616_;
goto v_reusejp_1612_;
}
v_reusejp_1612_:
{
lean_object* v___x_1614_; lean_object* v___x_1615_; 
v___x_1614_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1614_, 0, v___x_1613_);
v___x_1615_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1609_, v___x_1610_, v___x_1614_, v___f_1593_);
return v___x_1615_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___lam__13___boxed(lean_object* v___f_1618_, lean_object* v_x_1619_, lean_object* v___y_1620_){
_start:
{
lean_object* v_res_1621_; 
v_res_1621_ = l_Std_Async_ContextAsync_raceAll___redArg___lam__13(v___f_1618_, v_x_1619_);
return v_res_1621_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg(lean_object* v_inst_1623_, lean_object* v_xs_1624_, lean_object* v_prio_1625_, lean_object* v_a_1626_){
_start:
{
lean_object* v___f_1628_; lean_object* v___f_1629_; lean_object* v___f_1630_; lean_object* v___f_1631_; lean_object* v___x_1632_; uint8_t v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; 
v___f_1628_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_1629_ = ((lean_object*)(l_Std_Async_ContextAsync_raceAll___redArg___closed__0));
lean_inc_ref_n(v_a_1626_, 2);
v___f_1630_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__12___boxed), 8, 6);
lean_closure_set(v___f_1630_, 0, v_prio_1625_);
lean_closure_set(v___f_1630_, 1, v___f_1628_);
lean_closure_set(v___f_1630_, 2, v___f_1629_);
lean_closure_set(v___f_1630_, 3, v_inst_1623_);
lean_closure_set(v___f_1630_, 4, v_xs_1624_);
lean_closure_set(v___f_1630_, 5, v_a_1626_);
v___f_1631_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__13___boxed), 3, 1);
lean_closure_set(v___f_1631_, 0, v___f_1630_);
v___x_1632_ = lean_unsigned_to_nat(0u);
v___x_1633_ = 0;
v___x_1634_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1634_, 0, v_a_1626_);
v___x_1635_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1635_, 0, v___x_1634_);
v___x_1636_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1632_, v___x_1633_, v___x_1635_, v___f_1631_);
return v___x_1636_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___redArg___boxed(lean_object* v_inst_1637_, lean_object* v_xs_1638_, lean_object* v_prio_1639_, lean_object* v_a_1640_, lean_object* v_a_1641_){
_start:
{
lean_object* v_res_1642_; 
v_res_1642_ = l_Std_Async_ContextAsync_raceAll___redArg(v_inst_1637_, v_xs_1638_, v_prio_1639_, v_a_1640_);
lean_dec_ref(v_a_1640_);
return v_res_1642_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll(lean_object* v_c_1643_, lean_object* v_00_u03b1_1644_, lean_object* v_inst_1645_, lean_object* v_xs_1646_, lean_object* v_prio_1647_, lean_object* v_a_1648_){
_start:
{
lean_object* v___x_1650_; 
v___x_1650_ = l_Std_Async_ContextAsync_raceAll___redArg(v_inst_1645_, v_xs_1646_, v_prio_1647_, v_a_1648_);
return v___x_1650_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_raceAll___boxed(lean_object* v_c_1651_, lean_object* v_00_u03b1_1652_, lean_object* v_inst_1653_, lean_object* v_xs_1654_, lean_object* v_prio_1655_, lean_object* v_a_1656_, lean_object* v_a_1657_){
_start:
{
lean_object* v_res_1658_; 
v_res_1658_ = l_Std_Async_ContextAsync_raceAll(v_c_1651_, v_00_u03b1_1652_, v_inst_1653_, v_xs_1654_, v_prio_1655_, v_a_1656_);
lean_dec_ref(v_a_1656_);
return v_res_1658_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg___lam__3(lean_object* v___f_1659_, lean_object* v___x_1660_, lean_object* v___f_1661_){
_start:
{
lean_object* v___x_1663_; lean_object* v___x_1664_; uint8_t v___x_1665_; lean_object* v___x_1666_; lean_object* v___y_1668_; 
v___x_1663_ = lean_alloc_closure((void*)(l_Except_map), 5, 4);
lean_closure_set(v___x_1663_, 0, lean_box(0));
lean_closure_set(v___x_1663_, 1, lean_box(0));
lean_closure_set(v___x_1663_, 2, lean_box(0));
lean_closure_set(v___x_1663_, 3, v___f_1659_);
v___x_1664_ = lean_unsigned_to_nat(0u);
v___x_1665_ = 0;
v___x_1666_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___x_1660_, v___f_1661_, v___x_1664_, v___x_1665_);
if (lean_obj_tag(v___x_1666_) == 0)
{
lean_object* v_a_1670_; 
lean_dec_ref(v___x_1663_);
v_a_1670_ = lean_ctor_get(v___x_1666_, 0);
lean_inc(v_a_1670_);
lean_dec_ref_known(v___x_1666_, 1);
if (lean_obj_tag(v_a_1670_) == 0)
{
lean_object* v_a_1671_; lean_object* v___x_1673_; uint8_t v_isShared_1674_; uint8_t v_isSharedCheck_1678_; 
v_a_1671_ = lean_ctor_get(v_a_1670_, 0);
v_isSharedCheck_1678_ = !lean_is_exclusive(v_a_1670_);
if (v_isSharedCheck_1678_ == 0)
{
v___x_1673_ = v_a_1670_;
v_isShared_1674_ = v_isSharedCheck_1678_;
goto v_resetjp_1672_;
}
else
{
lean_inc(v_a_1671_);
lean_dec(v_a_1670_);
v___x_1673_ = lean_box(0);
v_isShared_1674_ = v_isSharedCheck_1678_;
goto v_resetjp_1672_;
}
v_resetjp_1672_:
{
lean_object* v___x_1676_; 
if (v_isShared_1674_ == 0)
{
v___x_1676_ = v___x_1673_;
goto v_reusejp_1675_;
}
else
{
lean_object* v_reuseFailAlloc_1677_; 
v_reuseFailAlloc_1677_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1677_, 0, v_a_1671_);
v___x_1676_ = v_reuseFailAlloc_1677_;
goto v_reusejp_1675_;
}
v_reusejp_1675_:
{
v___y_1668_ = v___x_1676_;
goto v___jp_1667_;
}
}
}
else
{
lean_object* v_a_1679_; lean_object* v___x_1681_; uint8_t v_isShared_1682_; uint8_t v_isSharedCheck_1687_; 
v_a_1679_ = lean_ctor_get(v_a_1670_, 0);
v_isSharedCheck_1687_ = !lean_is_exclusive(v_a_1670_);
if (v_isSharedCheck_1687_ == 0)
{
v___x_1681_ = v_a_1670_;
v_isShared_1682_ = v_isSharedCheck_1687_;
goto v_resetjp_1680_;
}
else
{
lean_inc(v_a_1679_);
lean_dec(v_a_1670_);
v___x_1681_ = lean_box(0);
v_isShared_1682_ = v_isSharedCheck_1687_;
goto v_resetjp_1680_;
}
v_resetjp_1680_:
{
lean_object* v_fst_1683_; lean_object* v___x_1685_; 
v_fst_1683_ = lean_ctor_get(v_a_1679_, 0);
lean_inc(v_fst_1683_);
lean_dec(v_a_1679_);
if (v_isShared_1682_ == 0)
{
lean_ctor_set(v___x_1681_, 0, v_fst_1683_);
v___x_1685_ = v___x_1681_;
goto v_reusejp_1684_;
}
else
{
lean_object* v_reuseFailAlloc_1686_; 
v_reuseFailAlloc_1686_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1686_, 0, v_fst_1683_);
v___x_1685_ = v_reuseFailAlloc_1686_;
goto v_reusejp_1684_;
}
v_reusejp_1684_:
{
v___y_1668_ = v___x_1685_;
goto v___jp_1667_;
}
}
}
}
else
{
lean_object* v_a_1688_; lean_object* v___x_1690_; uint8_t v_isShared_1691_; uint8_t v_isSharedCheck_1696_; 
v_a_1688_ = lean_ctor_get(v___x_1666_, 0);
v_isSharedCheck_1696_ = !lean_is_exclusive(v___x_1666_);
if (v_isSharedCheck_1696_ == 0)
{
v___x_1690_ = v___x_1666_;
v_isShared_1691_ = v_isSharedCheck_1696_;
goto v_resetjp_1689_;
}
else
{
lean_inc(v_a_1688_);
lean_dec(v___x_1666_);
v___x_1690_ = lean_box(0);
v_isShared_1691_ = v_isSharedCheck_1696_;
goto v_resetjp_1689_;
}
v_resetjp_1689_:
{
lean_object* v___x_1692_; lean_object* v___x_1694_; 
v___x_1692_ = lean_task_map(v___x_1663_, v_a_1688_, v___x_1664_, v___x_1665_);
if (v_isShared_1691_ == 0)
{
lean_ctor_set(v___x_1690_, 0, v___x_1692_);
v___x_1694_ = v___x_1690_;
goto v_reusejp_1693_;
}
else
{
lean_object* v_reuseFailAlloc_1695_; 
v_reuseFailAlloc_1695_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1695_, 0, v___x_1692_);
v___x_1694_ = v_reuseFailAlloc_1695_;
goto v_reusejp_1693_;
}
v_reusejp_1693_:
{
return v___x_1694_;
}
}
}
v___jp_1667_:
{
lean_object* v___x_1669_; 
v___x_1669_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1669_, 0, v___y_1668_);
return v___x_1669_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg___lam__3___boxed(lean_object* v___f_1697_, lean_object* v___x_1698_, lean_object* v___f_1699_, lean_object* v___y_1700_){
_start:
{
lean_object* v_res_1701_; 
v_res_1701_ = l_Std_Async_ContextAsync_async___redArg___lam__3(v___f_1697_, v___x_1698_, v___f_1699_);
return v_res_1701_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg___lam__0(lean_object* v_x_1702_, lean_object* v___f_1703_, lean_object* v_prio_1704_, lean_object* v___f_1705_, lean_object* v_x_1706_){
_start:
{
if (lean_obj_tag(v_x_1706_) == 0)
{
lean_object* v_a_1708_; lean_object* v___x_1710_; uint8_t v_isShared_1711_; uint8_t v_isSharedCheck_1716_; 
lean_dec_ref(v___f_1705_);
lean_dec(v_prio_1704_);
lean_dec(v___f_1703_);
lean_dec_ref(v_x_1702_);
v_a_1708_ = lean_ctor_get(v_x_1706_, 0);
v_isSharedCheck_1716_ = !lean_is_exclusive(v_x_1706_);
if (v_isSharedCheck_1716_ == 0)
{
v___x_1710_ = v_x_1706_;
v_isShared_1711_ = v_isSharedCheck_1716_;
goto v_resetjp_1709_;
}
else
{
lean_inc(v_a_1708_);
lean_dec(v_x_1706_);
v___x_1710_ = lean_box(0);
v_isShared_1711_ = v_isSharedCheck_1716_;
goto v_resetjp_1709_;
}
v_resetjp_1709_:
{
lean_object* v___x_1713_; 
if (v_isShared_1711_ == 0)
{
v___x_1713_ = v___x_1710_;
goto v_reusejp_1712_;
}
else
{
lean_object* v_reuseFailAlloc_1715_; 
v_reuseFailAlloc_1715_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1715_, 0, v_a_1708_);
v___x_1713_ = v_reuseFailAlloc_1715_;
goto v_reusejp_1712_;
}
v_reusejp_1712_:
{
lean_object* v___x_1714_; 
v___x_1714_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1714_, 0, v___x_1713_);
return v___x_1714_;
}
}
}
else
{
lean_object* v_a_1717_; lean_object* v___x_1719_; uint8_t v_isShared_1720_; uint8_t v_isSharedCheck_1734_; 
v_a_1717_ = lean_ctor_get(v_x_1706_, 0);
v_isSharedCheck_1734_ = !lean_is_exclusive(v_x_1706_);
if (v_isSharedCheck_1734_ == 0)
{
v___x_1719_ = v_x_1706_;
v_isShared_1720_ = v_isSharedCheck_1734_;
goto v_resetjp_1718_;
}
else
{
lean_inc(v_a_1717_);
lean_dec(v_x_1706_);
v___x_1719_ = lean_box(0);
v_isShared_1720_ = v_isSharedCheck_1734_;
goto v_resetjp_1718_;
}
v_resetjp_1718_:
{
lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___f_1723_; lean_object* v___f_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; uint8_t v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1731_; 
lean_inc(v_a_1717_);
v___x_1721_ = lean_apply_1(v_x_1702_, v_a_1717_);
v___x_1722_ = lean_box(2);
v___f_1723_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_run___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1723_, 0, v_a_1717_);
lean_closure_set(v___f_1723_, 1, v___x_1722_);
v___f_1724_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_async___redArg___lam__3___boxed), 4, 3);
lean_closure_set(v___f_1724_, 0, v___f_1703_);
lean_closure_set(v___f_1724_, 1, v___x_1721_);
lean_closure_set(v___f_1724_, 2, v___f_1723_);
v___x_1725_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1725_, 0, lean_box(0));
lean_closure_set(v___x_1725_, 1, v___f_1724_);
v___x_1726_ = lean_io_as_task(v___x_1725_, v_prio_1704_);
v___x_1727_ = lean_unsigned_to_nat(0u);
v___x_1728_ = 1;
v___x_1729_ = lean_task_bind(v___x_1726_, v___f_1705_, v___x_1727_, v___x_1728_);
if (v_isShared_1720_ == 0)
{
lean_ctor_set(v___x_1719_, 0, v___x_1729_);
v___x_1731_ = v___x_1719_;
goto v_reusejp_1730_;
}
else
{
lean_object* v_reuseFailAlloc_1733_; 
v_reuseFailAlloc_1733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1733_, 0, v___x_1729_);
v___x_1731_ = v_reuseFailAlloc_1733_;
goto v_reusejp_1730_;
}
v_reusejp_1730_:
{
lean_object* v___x_1732_; 
v___x_1732_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1732_, 0, v___x_1731_);
return v___x_1732_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg___lam__0___boxed(lean_object* v_x_1735_, lean_object* v___f_1736_, lean_object* v_prio_1737_, lean_object* v___f_1738_, lean_object* v_x_1739_, lean_object* v___y_1740_){
_start:
{
lean_object* v_res_1741_; 
v_res_1741_ = l_Std_Async_ContextAsync_async___redArg___lam__0(v_x_1735_, v___f_1736_, v_prio_1737_, v___f_1738_, v_x_1739_);
return v_res_1741_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg(lean_object* v_x_1742_, lean_object* v_prio_1743_, lean_object* v_ctx_1744_){
_start:
{
lean_object* v___f_1746_; lean_object* v___f_1747_; lean_object* v___f_1748_; lean_object* v___x_1749_; uint8_t v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; 
v___f_1746_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___f_1747_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_1748_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_async___redArg___lam__0___boxed), 6, 4);
lean_closure_set(v___f_1748_, 0, v_x_1742_);
lean_closure_set(v___f_1748_, 1, v___f_1746_);
lean_closure_set(v___f_1748_, 2, v_prio_1743_);
lean_closure_set(v___f_1748_, 3, v___f_1747_);
v___x_1749_ = lean_unsigned_to_nat(0u);
v___x_1750_ = 0;
lean_inc_ref(v_ctx_1744_);
v___x_1751_ = l_Std_CancellationContext_fork(v_ctx_1744_);
v___x_1752_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1752_, 0, v___x_1751_);
v___x_1753_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1753_, 0, v___x_1752_);
v___x_1754_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1749_, v___x_1750_, v___x_1753_, v___f_1748_);
return v___x_1754_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___redArg___boxed(lean_object* v_x_1755_, lean_object* v_prio_1756_, lean_object* v_ctx_1757_, lean_object* v_a_1758_){
_start:
{
lean_object* v_res_1759_; 
v_res_1759_ = l_Std_Async_ContextAsync_async___redArg(v_x_1755_, v_prio_1756_, v_ctx_1757_);
lean_dec_ref(v_ctx_1757_);
return v_res_1759_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async(lean_object* v_00_u03b1_1760_, lean_object* v_x_1761_, lean_object* v_prio_1762_, lean_object* v_ctx_1763_){
_start:
{
lean_object* v___f_1765_; lean_object* v___f_1766_; lean_object* v___f_1767_; lean_object* v___x_1768_; uint8_t v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; 
v___f_1765_ = ((lean_object*)(l_Std_Async_ContextAsync_run___redArg___closed__0));
v___f_1766_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_1767_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_async___redArg___lam__0___boxed), 6, 4);
lean_closure_set(v___f_1767_, 0, v_x_1761_);
lean_closure_set(v___f_1767_, 1, v___f_1765_);
lean_closure_set(v___f_1767_, 2, v_prio_1762_);
lean_closure_set(v___f_1767_, 3, v___f_1766_);
v___x_1768_ = lean_unsigned_to_nat(0u);
v___x_1769_ = 0;
lean_inc_ref(v_ctx_1763_);
v___x_1770_ = l_Std_CancellationContext_fork(v_ctx_1763_);
v___x_1771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1771_, 0, v___x_1770_);
v___x_1772_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1772_, 0, v___x_1771_);
v___x_1773_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1768_, v___x_1769_, v___x_1772_, v___f_1767_);
return v___x_1773_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_async___boxed(lean_object* v_00_u03b1_1774_, lean_object* v_x_1775_, lean_object* v_prio_1776_, lean_object* v_ctx_1777_, lean_object* v_a_1778_){
_start:
{
lean_object* v_res_1779_; 
v_res_1779_ = l_Std_Async_ContextAsync_async(v_00_u03b1_1774_, v_x_1775_, v_prio_1776_, v_ctx_1777_);
lean_dec_ref(v_ctx_1777_);
return v_res_1779_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadAsyncAsyncTask___lam__5(lean_object* v___f_1780_, lean_object* v___f_1781_, lean_object* v_00_u03b1_1782_, lean_object* v_x_1783_, lean_object* v_prio_1784_, lean_object* v___y_1785_){
_start:
{
lean_object* v___f_1787_; lean_object* v___x_1788_; uint8_t v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; 
v___f_1787_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_async___redArg___lam__0___boxed), 6, 4);
lean_closure_set(v___f_1787_, 0, v_x_1783_);
lean_closure_set(v___f_1787_, 1, v___f_1780_);
lean_closure_set(v___f_1787_, 2, v_prio_1784_);
lean_closure_set(v___f_1787_, 3, v___f_1781_);
v___x_1788_ = lean_unsigned_to_nat(0u);
v___x_1789_ = 0;
lean_inc_ref(v___y_1785_);
v___x_1790_ = l_Std_CancellationContext_fork(v___y_1785_);
v___x_1791_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1791_, 0, v___x_1790_);
v___x_1792_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1792_, 0, v___x_1791_);
v___x_1793_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1788_, v___x_1789_, v___x_1792_, v___f_1787_);
return v___x_1793_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadAsyncAsyncTask___lam__5___boxed(lean_object* v___f_1794_, lean_object* v___f_1795_, lean_object* v_00_u03b1_1796_, lean_object* v_x_1797_, lean_object* v_prio_1798_, lean_object* v___y_1799_, lean_object* v___y_1800_){
_start:
{
lean_object* v_res_1801_; 
v_res_1801_ = l_Std_Async_ContextAsync_instMonadAsyncAsyncTask___lam__5(v___f_1794_, v___f_1795_, v_00_u03b1_1796_, v_x_1797_, v_prio_1798_, v___y_1799_);
lean_dec_ref(v___y_1799_);
return v_res_1801_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instFunctor___lam__0(lean_object* v_00_u03b1_1806_, lean_object* v_00_u03b2_1807_, lean_object* v_f_1808_, lean_object* v_x_1809_, lean_object* v_ctx_1810_){
_start:
{
lean_object* v___x_1812_; lean_object* v___x_1813_; uint8_t v___x_1814_; lean_object* v___x_1815_; lean_object* v___y_1817_; 
lean_inc(v_f_1808_);
v___x_1812_ = lean_alloc_closure((void*)(l_Except_map), 5, 4);
lean_closure_set(v___x_1812_, 0, lean_box(0));
lean_closure_set(v___x_1812_, 1, lean_box(0));
lean_closure_set(v___x_1812_, 2, lean_box(0));
lean_closure_set(v___x_1812_, 3, v_f_1808_);
v___x_1813_ = lean_unsigned_to_nat(0u);
v___x_1814_ = 0;
v___x_1815_ = lean_apply_2(v_x_1809_, v_ctx_1810_, lean_box(0));
if (lean_obj_tag(v___x_1815_) == 0)
{
lean_object* v_a_1819_; 
lean_dec_ref(v___x_1812_);
v_a_1819_ = lean_ctor_get(v___x_1815_, 0);
lean_inc(v_a_1819_);
lean_dec_ref_known(v___x_1815_, 1);
if (lean_obj_tag(v_a_1819_) == 0)
{
lean_object* v_a_1820_; lean_object* v___x_1822_; uint8_t v_isShared_1823_; uint8_t v_isSharedCheck_1827_; 
lean_dec(v_f_1808_);
v_a_1820_ = lean_ctor_get(v_a_1819_, 0);
v_isSharedCheck_1827_ = !lean_is_exclusive(v_a_1819_);
if (v_isSharedCheck_1827_ == 0)
{
v___x_1822_ = v_a_1819_;
v_isShared_1823_ = v_isSharedCheck_1827_;
goto v_resetjp_1821_;
}
else
{
lean_inc(v_a_1820_);
lean_dec(v_a_1819_);
v___x_1822_ = lean_box(0);
v_isShared_1823_ = v_isSharedCheck_1827_;
goto v_resetjp_1821_;
}
v_resetjp_1821_:
{
lean_object* v___x_1825_; 
if (v_isShared_1823_ == 0)
{
v___x_1825_ = v___x_1822_;
goto v_reusejp_1824_;
}
else
{
lean_object* v_reuseFailAlloc_1826_; 
v_reuseFailAlloc_1826_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1826_, 0, v_a_1820_);
v___x_1825_ = v_reuseFailAlloc_1826_;
goto v_reusejp_1824_;
}
v_reusejp_1824_:
{
v___y_1817_ = v___x_1825_;
goto v___jp_1816_;
}
}
}
else
{
lean_object* v_a_1828_; lean_object* v___x_1830_; uint8_t v_isShared_1831_; uint8_t v_isSharedCheck_1836_; 
v_a_1828_ = lean_ctor_get(v_a_1819_, 0);
v_isSharedCheck_1836_ = !lean_is_exclusive(v_a_1819_);
if (v_isSharedCheck_1836_ == 0)
{
v___x_1830_ = v_a_1819_;
v_isShared_1831_ = v_isSharedCheck_1836_;
goto v_resetjp_1829_;
}
else
{
lean_inc(v_a_1828_);
lean_dec(v_a_1819_);
v___x_1830_ = lean_box(0);
v_isShared_1831_ = v_isSharedCheck_1836_;
goto v_resetjp_1829_;
}
v_resetjp_1829_:
{
lean_object* v___x_1832_; lean_object* v___x_1834_; 
v___x_1832_ = lean_apply_1(v_f_1808_, v_a_1828_);
if (v_isShared_1831_ == 0)
{
lean_ctor_set(v___x_1830_, 0, v___x_1832_);
v___x_1834_ = v___x_1830_;
goto v_reusejp_1833_;
}
else
{
lean_object* v_reuseFailAlloc_1835_; 
v_reuseFailAlloc_1835_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1835_, 0, v___x_1832_);
v___x_1834_ = v_reuseFailAlloc_1835_;
goto v_reusejp_1833_;
}
v_reusejp_1833_:
{
v___y_1817_ = v___x_1834_;
goto v___jp_1816_;
}
}
}
}
else
{
lean_object* v_a_1837_; lean_object* v___x_1839_; uint8_t v_isShared_1840_; uint8_t v_isSharedCheck_1845_; 
lean_dec(v_f_1808_);
v_a_1837_ = lean_ctor_get(v___x_1815_, 0);
v_isSharedCheck_1845_ = !lean_is_exclusive(v___x_1815_);
if (v_isSharedCheck_1845_ == 0)
{
v___x_1839_ = v___x_1815_;
v_isShared_1840_ = v_isSharedCheck_1845_;
goto v_resetjp_1838_;
}
else
{
lean_inc(v_a_1837_);
lean_dec(v___x_1815_);
v___x_1839_ = lean_box(0);
v_isShared_1840_ = v_isSharedCheck_1845_;
goto v_resetjp_1838_;
}
v_resetjp_1838_:
{
lean_object* v___x_1841_; lean_object* v___x_1843_; 
v___x_1841_ = lean_task_map(v___x_1812_, v_a_1837_, v___x_1813_, v___x_1814_);
if (v_isShared_1840_ == 0)
{
lean_ctor_set(v___x_1839_, 0, v___x_1841_);
v___x_1843_ = v___x_1839_;
goto v_reusejp_1842_;
}
else
{
lean_object* v_reuseFailAlloc_1844_; 
v_reuseFailAlloc_1844_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1844_, 0, v___x_1841_);
v___x_1843_ = v_reuseFailAlloc_1844_;
goto v_reusejp_1842_;
}
v_reusejp_1842_:
{
return v___x_1843_;
}
}
}
v___jp_1816_:
{
lean_object* v___x_1818_; 
v___x_1818_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1818_, 0, v___y_1817_);
return v___x_1818_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instFunctor___lam__0___boxed(lean_object* v_00_u03b1_1846_, lean_object* v_00_u03b2_1847_, lean_object* v_f_1848_, lean_object* v_x_1849_, lean_object* v_ctx_1850_, lean_object* v___y_1851_){
_start:
{
lean_object* v_res_1852_; 
v_res_1852_ = l_Std_Async_ContextAsync_instFunctor___lam__0(v_00_u03b1_1846_, v_00_u03b2_1847_, v_f_1848_, v_x_1849_, v_ctx_1850_);
return v_res_1852_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instFunctor___lam__1(lean_object* v___f_1853_, lean_object* v_00_u03b1_1854_, lean_object* v_00_u03b2_1855_, lean_object* v___y_1856_, lean_object* v___y_1857_, lean_object* v___y_1858_){
_start:
{
lean_object* v___x_1860_; lean_object* v___x_1861_; 
v___x_1860_ = lean_alloc_closure((void*)(l_Function_const___boxed), 4, 3);
lean_closure_set(v___x_1860_, 0, lean_box(0));
lean_closure_set(v___x_1860_, 1, lean_box(0));
lean_closure_set(v___x_1860_, 2, v___y_1856_);
lean_inc_ref(v___y_1858_);
v___x_1861_ = lean_apply_6(v___f_1853_, lean_box(0), lean_box(0), v___x_1860_, v___y_1857_, v___y_1858_, lean_box(0));
return v___x_1861_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instFunctor___lam__1___boxed(lean_object* v___f_1862_, lean_object* v_00_u03b1_1863_, lean_object* v_00_u03b2_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_){
_start:
{
lean_object* v_res_1869_; 
v_res_1869_ = l_Std_Async_ContextAsync_instFunctor___lam__1(v___f_1862_, v_00_u03b1_1863_, v_00_u03b2_1864_, v___y_1865_, v___y_1866_, v___y_1867_);
lean_dec_ref(v___y_1867_);
return v_res_1869_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__0(lean_object* v_00_u03b1_1877_, lean_object* v_a_1878_, lean_object* v_x_1879_){
_start:
{
lean_object* v___x_1881_; lean_object* v___x_1882_; 
v___x_1881_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1881_, 0, v_a_1878_);
v___x_1882_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1882_, 0, v___x_1881_);
return v___x_1882_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__0___boxed(lean_object* v_00_u03b1_1883_, lean_object* v_a_1884_, lean_object* v_x_1885_, lean_object* v___y_1886_){
_start:
{
lean_object* v_res_1887_; 
v_res_1887_ = l_Std_Async_ContextAsync_instMonad___lam__0(v_00_u03b1_1883_, v_a_1884_, v_x_1885_);
lean_dec_ref(v_x_1885_);
return v_res_1887_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__1(lean_object* v_f_1888_, lean_object* v_ctx_1889_, lean_object* v_x_1890_){
_start:
{
if (lean_obj_tag(v_x_1890_) == 0)
{
lean_object* v_a_1892_; lean_object* v___x_1894_; uint8_t v_isShared_1895_; uint8_t v_isSharedCheck_1900_; 
lean_dec_ref(v_ctx_1889_);
lean_dec_ref(v_f_1888_);
v_a_1892_ = lean_ctor_get(v_x_1890_, 0);
v_isSharedCheck_1900_ = !lean_is_exclusive(v_x_1890_);
if (v_isSharedCheck_1900_ == 0)
{
v___x_1894_ = v_x_1890_;
v_isShared_1895_ = v_isSharedCheck_1900_;
goto v_resetjp_1893_;
}
else
{
lean_inc(v_a_1892_);
lean_dec(v_x_1890_);
v___x_1894_ = lean_box(0);
v_isShared_1895_ = v_isSharedCheck_1900_;
goto v_resetjp_1893_;
}
v_resetjp_1893_:
{
lean_object* v___x_1897_; 
if (v_isShared_1895_ == 0)
{
v___x_1897_ = v___x_1894_;
goto v_reusejp_1896_;
}
else
{
lean_object* v_reuseFailAlloc_1899_; 
v_reuseFailAlloc_1899_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1899_, 0, v_a_1892_);
v___x_1897_ = v_reuseFailAlloc_1899_;
goto v_reusejp_1896_;
}
v_reusejp_1896_:
{
lean_object* v___x_1898_; 
v___x_1898_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1898_, 0, v___x_1897_);
return v___x_1898_;
}
}
}
else
{
lean_object* v_a_1901_; lean_object* v___x_1902_; 
v_a_1901_ = lean_ctor_get(v_x_1890_, 0);
lean_inc(v_a_1901_);
lean_dec_ref_known(v_x_1890_, 1);
v___x_1902_ = lean_apply_3(v_f_1888_, v_a_1901_, v_ctx_1889_, lean_box(0));
return v___x_1902_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__1___boxed(lean_object* v_f_1903_, lean_object* v_ctx_1904_, lean_object* v_x_1905_, lean_object* v___y_1906_){
_start:
{
lean_object* v_res_1907_; 
v_res_1907_ = l_Std_Async_ContextAsync_instMonad___lam__1(v_f_1903_, v_ctx_1904_, v_x_1905_);
return v_res_1907_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__2(lean_object* v_00_u03b1_1908_, lean_object* v_00_u03b2_1909_, lean_object* v_x_1910_, lean_object* v_f_1911_, lean_object* v_ctx_1912_){
_start:
{
lean_object* v___f_1914_; lean_object* v___x_1915_; uint8_t v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; 
lean_inc_ref(v_ctx_1912_);
v___f_1914_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instMonad___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1914_, 0, v_f_1911_);
lean_closure_set(v___f_1914_, 1, v_ctx_1912_);
v___x_1915_ = lean_unsigned_to_nat(0u);
v___x_1916_ = 0;
v___x_1917_ = lean_apply_2(v_x_1910_, v_ctx_1912_, lean_box(0));
v___x_1918_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1915_, v___x_1916_, v___x_1917_, v___f_1914_);
return v___x_1918_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonad___lam__2___boxed(lean_object* v_00_u03b1_1919_, lean_object* v_00_u03b2_1920_, lean_object* v_x_1921_, lean_object* v_f_1922_, lean_object* v_ctx_1923_, lean_object* v___y_1924_){
_start:
{
lean_object* v_res_1925_; 
v_res_1925_ = l_Std_Async_ContextAsync_instMonad___lam__2(v_00_u03b1_1919_, v_00_u03b2_1920_, v_x_1921_, v_f_1922_, v_ctx_1923_);
return v_res_1925_;
}
}
static lean_object* _init_l_Std_Async_ContextAsync_instMonad(void){
_start:
{
lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v_toApplicative_1930_; lean_object* v_toSeq_1931_; lean_object* v_toSeqLeft_1932_; lean_object* v_toSeqRight_1933_; lean_object* v___f_1934_; lean_object* v___f_1935_; lean_object* v___f_1936_; lean_object* v___f_1937_; lean_object* v___f_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; 
v___x_1928_ = ((lean_object*)(l_Std_Async_ContextAsync_instFunctor));
v___x_1929_ = lean_obj_once(&l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__2, &l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__2_once, _init_l_Std_Async_ContextAsync_concurrentlyAll___redArg___closed__2);
v_toApplicative_1930_ = lean_ctor_get(v___x_1929_, 0);
v_toSeq_1931_ = lean_ctor_get(v_toApplicative_1930_, 2);
v_toSeqLeft_1932_ = lean_ctor_get(v_toApplicative_1930_, 3);
v_toSeqRight_1933_ = lean_ctor_get(v_toApplicative_1930_, 4);
v___f_1934_ = ((lean_object*)(l_Std_Async_ContextAsync_instMonad___closed__0));
v___f_1935_ = ((lean_object*)(l_Std_Async_ContextAsync_instMonad___closed__1));
lean_inc(v_toSeqRight_1933_);
v___f_1936_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1936_, 0, v_toSeqRight_1933_);
lean_inc(v_toSeqLeft_1932_);
v___f_1937_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1937_, 0, v_toSeqLeft_1932_);
lean_inc(v_toSeq_1931_);
v___f_1938_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1938_, 0, v_toSeq_1931_);
v___x_1939_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1939_, 0, v___x_1928_);
lean_ctor_set(v___x_1939_, 1, v___f_1934_);
lean_ctor_set(v___x_1939_, 2, v___f_1938_);
lean_ctor_set(v___x_1939_, 3, v___f_1937_);
lean_ctor_set(v___x_1939_, 4, v___f_1936_);
v___x_1940_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1940_, 0, v___x_1939_);
lean_ctor_set(v___x_1940_, 1, v___f_1935_);
return v___x_1940_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadLiftIO___lam__0(lean_object* v_00_u03b1_1941_, lean_object* v_x_1942_, lean_object* v_x_1943_){
_start:
{
lean_object* v_val_1946_; lean_object* v___x_1948_; 
v___x_1948_ = lean_apply_1(v_x_1942_, lean_box(0));
if (lean_obj_tag(v___x_1948_) == 0)
{
lean_object* v_a_1949_; lean_object* v___x_1951_; uint8_t v_isShared_1952_; uint8_t v_isSharedCheck_1956_; 
v_a_1949_ = lean_ctor_get(v___x_1948_, 0);
v_isSharedCheck_1956_ = !lean_is_exclusive(v___x_1948_);
if (v_isSharedCheck_1956_ == 0)
{
v___x_1951_ = v___x_1948_;
v_isShared_1952_ = v_isSharedCheck_1956_;
goto v_resetjp_1950_;
}
else
{
lean_inc(v_a_1949_);
lean_dec(v___x_1948_);
v___x_1951_ = lean_box(0);
v_isShared_1952_ = v_isSharedCheck_1956_;
goto v_resetjp_1950_;
}
v_resetjp_1950_:
{
lean_object* v___x_1954_; 
if (v_isShared_1952_ == 0)
{
lean_ctor_set_tag(v___x_1951_, 1);
v___x_1954_ = v___x_1951_;
goto v_reusejp_1953_;
}
else
{
lean_object* v_reuseFailAlloc_1955_; 
v_reuseFailAlloc_1955_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1955_, 0, v_a_1949_);
v___x_1954_ = v_reuseFailAlloc_1955_;
goto v_reusejp_1953_;
}
v_reusejp_1953_:
{
v_val_1946_ = v___x_1954_;
goto v___jp_1945_;
}
}
}
else
{
lean_object* v_a_1957_; lean_object* v___x_1959_; uint8_t v_isShared_1960_; uint8_t v_isSharedCheck_1964_; 
v_a_1957_ = lean_ctor_get(v___x_1948_, 0);
v_isSharedCheck_1964_ = !lean_is_exclusive(v___x_1948_);
if (v_isSharedCheck_1964_ == 0)
{
v___x_1959_ = v___x_1948_;
v_isShared_1960_ = v_isSharedCheck_1964_;
goto v_resetjp_1958_;
}
else
{
lean_inc(v_a_1957_);
lean_dec(v___x_1948_);
v___x_1959_ = lean_box(0);
v_isShared_1960_ = v_isSharedCheck_1964_;
goto v_resetjp_1958_;
}
v_resetjp_1958_:
{
lean_object* v___x_1962_; 
if (v_isShared_1960_ == 0)
{
lean_ctor_set_tag(v___x_1959_, 0);
v___x_1962_ = v___x_1959_;
goto v_reusejp_1961_;
}
else
{
lean_object* v_reuseFailAlloc_1963_; 
v_reuseFailAlloc_1963_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1963_, 0, v_a_1957_);
v___x_1962_ = v_reuseFailAlloc_1963_;
goto v_reusejp_1961_;
}
v_reusejp_1961_:
{
v_val_1946_ = v___x_1962_;
goto v___jp_1945_;
}
}
}
v___jp_1945_:
{
lean_object* v___x_1947_; 
v___x_1947_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1947_, 0, v_val_1946_);
return v___x_1947_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadLiftIO___lam__0___boxed(lean_object* v_00_u03b1_1965_, lean_object* v_x_1966_, lean_object* v_x_1967_, lean_object* v___y_1968_){
_start:
{
lean_object* v_res_1969_; 
v_res_1969_ = l_Std_Async_ContextAsync_instMonadLiftIO___lam__0(v_00_u03b1_1965_, v_x_1966_, v_x_1967_);
lean_dec_ref(v_x_1967_);
return v_res_1969_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadLiftBaseIO___lam__0(lean_object* v_00_u03b1_1972_, lean_object* v_x_1973_, lean_object* v_x_1974_){
_start:
{
lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; 
v___x_1976_ = lean_apply_1(v_x_1973_, lean_box(0));
v___x_1977_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1977_, 0, v___x_1976_);
v___x_1978_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1978_, 0, v___x_1977_);
return v___x_1978_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadLiftBaseIO___lam__0___boxed(lean_object* v_00_u03b1_1979_, lean_object* v_x_1980_, lean_object* v_x_1981_, lean_object* v___y_1982_){
_start:
{
lean_object* v_res_1983_; 
v_res_1983_ = l_Std_Async_ContextAsync_instMonadLiftBaseIO___lam__0(v_00_u03b1_1979_, v_x_1980_, v_x_1981_);
lean_dec_ref(v_x_1981_);
return v_res_1983_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__0(lean_object* v_00_u03b1_1986_, lean_object* v_e_1987_, lean_object* v_x_1988_){
_start:
{
lean_object* v___x_1990_; lean_object* v___x_1991_; 
v___x_1990_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1990_, 0, v_e_1987_);
v___x_1991_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1991_, 0, v___x_1990_);
return v___x_1991_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__0___boxed(lean_object* v_00_u03b1_1992_, lean_object* v_e_1993_, lean_object* v_x_1994_, lean_object* v___y_1995_){
_start:
{
lean_object* v_res_1996_; 
v_res_1996_ = l_Std_Async_ContextAsync_instMonadExceptError___lam__0(v_00_u03b1_1992_, v_e_1993_, v_x_1994_);
lean_dec_ref(v_x_1994_);
return v_res_1996_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__1(lean_object* v_h_1997_, lean_object* v_ctx_1998_, lean_object* v_x_1999_){
_start:
{
if (lean_obj_tag(v_x_1999_) == 0)
{
lean_object* v_a_2001_; lean_object* v___x_2002_; 
v_a_2001_ = lean_ctor_get(v_x_1999_, 0);
lean_inc(v_a_2001_);
lean_dec_ref_known(v_x_1999_, 1);
v___x_2002_ = lean_apply_3(v_h_1997_, v_a_2001_, v_ctx_1998_, lean_box(0));
return v___x_2002_;
}
else
{
lean_object* v___x_2003_; 
lean_dec_ref(v_ctx_1998_);
lean_dec_ref(v_h_1997_);
v___x_2003_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2003_, 0, v_x_1999_);
return v___x_2003_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__1___boxed(lean_object* v_h_2004_, lean_object* v_ctx_2005_, lean_object* v_x_2006_, lean_object* v___y_2007_){
_start:
{
lean_object* v_res_2008_; 
v_res_2008_ = l_Std_Async_ContextAsync_instMonadExceptError___lam__1(v_h_2004_, v_ctx_2005_, v_x_2006_);
return v_res_2008_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__2(lean_object* v_00_u03b1_2009_, lean_object* v_x_2010_, lean_object* v_h_2011_, lean_object* v_ctx_2012_){
_start:
{
lean_object* v___f_2014_; lean_object* v___x_2015_; uint8_t v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; 
lean_inc_ref(v_ctx_2012_);
v___f_2014_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instMonadExceptError___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2014_, 0, v_h_2011_);
lean_closure_set(v___f_2014_, 1, v_ctx_2012_);
v___x_2015_ = lean_unsigned_to_nat(0u);
v___x_2016_ = 0;
v___x_2017_ = lean_apply_2(v_x_2010_, v_ctx_2012_, lean_box(0));
v___x_2018_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2015_, v___x_2016_, v___x_2017_, v___f_2014_);
return v___x_2018_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadExceptError___lam__2___boxed(lean_object* v_00_u03b1_2019_, lean_object* v_x_2020_, lean_object* v_h_2021_, lean_object* v_ctx_2022_, lean_object* v___y_2023_){
_start:
{
lean_object* v_res_2024_; 
v_res_2024_ = l_Std_Async_ContextAsync_instMonadExceptError___lam__2(v_00_u03b1_2019_, v_x_2020_, v_h_2021_, v_ctx_2022_);
return v_res_2024_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadFinally___lam__0(lean_object* v_f_2031_, lean_object* v_ctx_2032_, lean_object* v_opt_2033_){
_start:
{
lean_object* v___x_2035_; 
v___x_2035_ = lean_apply_3(v_f_2031_, v_opt_2033_, v_ctx_2032_, lean_box(0));
return v___x_2035_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadFinally___lam__0___boxed(lean_object* v_f_2036_, lean_object* v_ctx_2037_, lean_object* v_opt_2038_, lean_object* v___y_2039_){
_start:
{
lean_object* v_res_2040_; 
v_res_2040_ = l_Std_Async_ContextAsync_instMonadFinally___lam__0(v_f_2036_, v_ctx_2037_, v_opt_2038_);
return v_res_2040_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadFinally___lam__1(lean_object* v_00_u03b1_2041_, lean_object* v_00_u03b2_2042_, lean_object* v_x_2043_, lean_object* v_f_2044_, lean_object* v_ctx_2045_){
_start:
{
lean_object* v___f_2047_; lean_object* v___x_2048_; lean_object* v___x_2049_; uint8_t v___x_2050_; lean_object* v___x_2051_; 
lean_inc_ref(v_ctx_2045_);
v___f_2047_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instMonadFinally___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2047_, 0, v_f_2044_);
lean_closure_set(v___f_2047_, 1, v_ctx_2045_);
v___x_2048_ = lean_apply_1(v_x_2043_, v_ctx_2045_);
v___x_2049_ = lean_unsigned_to_nat(0u);
v___x_2050_ = 0;
v___x_2051_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___x_2048_, v___f_2047_, v___x_2049_, v___x_2050_);
return v___x_2051_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadFinally___lam__1___boxed(lean_object* v_00_u03b1_2052_, lean_object* v_00_u03b2_2053_, lean_object* v_x_2054_, lean_object* v_f_2055_, lean_object* v_ctx_2056_, lean_object* v___y_2057_){
_start:
{
lean_object* v_res_2058_; 
v_res_2058_ = l_Std_Async_ContextAsync_instMonadFinally___lam__1(v_00_u03b1_2052_, v_00_u03b2_2053_, v_x_2054_, v_f_2055_, v_ctx_2056_);
return v_res_2058_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited___redArg___lam__0(lean_object* v_x_2068_){
_start:
{
lean_object* v___x_2070_; 
v___x_2070_ = ((lean_object*)(l_Std_Async_ContextAsync_instInhabited___redArg___lam__0___closed__3));
return v___x_2070_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited___redArg___lam__0___boxed(lean_object* v_x_2071_, lean_object* v___y_2072_){
_start:
{
lean_object* v_res_2073_; 
v_res_2073_ = l_Std_Async_ContextAsync_instInhabited___redArg___lam__0(v_x_2071_);
lean_dec_ref(v_x_2071_);
return v_res_2073_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited___redArg(){
_start:
{
lean_object* v___f_2076_; 
v___f_2076_ = ((lean_object*)(l_Std_Async_ContextAsync_instInhabited___redArg___closed__0));
return v___f_2076_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited___redArg___boxed(lean_object* v___dummy_2077_){
_start:
{
lean_object* v_res_2078_; 
v_res_2078_ = l_Std_Async_ContextAsync_instInhabited___redArg();
return v_res_2078_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited(lean_object* v_00_u03b1_2079_, lean_object* v_inst_2080_){
_start:
{
lean_object* v___f_2081_; 
v___f_2081_ = ((lean_object*)(l_Std_Async_ContextAsync_instInhabited___redArg___closed__0));
return v___f_2081_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instInhabited___boxed(lean_object* v_00_u03b1_2082_, lean_object* v_inst_2083_){
_start:
{
lean_object* v_res_2084_; 
v_res_2084_ = l_Std_Async_ContextAsync_instInhabited(v_00_u03b1_2082_, v_inst_2083_);
lean_dec(v_inst_2083_);
return v_res_2084_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadAwaitAsyncTask___lam__0(lean_object* v_00_u03b1_2085_, lean_object* v_t_2086_, lean_object* v_x_2087_){
_start:
{
lean_object* v___x_2089_; 
v___x_2089_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2089_, 0, v_t_2086_);
return v___x_2089_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instMonadAwaitAsyncTask___lam__0___boxed(lean_object* v_00_u03b1_2090_, lean_object* v_t_2091_, lean_object* v_x_2092_, lean_object* v___y_2093_){
_start:
{
lean_object* v_res_2094_; 
v_res_2094_ = l_Std_Async_ContextAsync_instMonadAwaitAsyncTask___lam__0(v_00_u03b1_2090_, v_t_2091_, v_x_2092_);
lean_dec_ref(v_x_2092_);
return v_res_2094_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___redArg___lam__0(lean_object* v_f_2097_, lean_object* v_ctx_2098_, lean_object* v_u_2099_, lean_object* v_b_2100_){
_start:
{
lean_object* v___x_2102_; 
lean_inc_ref(v_ctx_2098_);
v___x_2102_ = lean_apply_4(v_f_2097_, v_u_2099_, v_b_2100_, v_ctx_2098_, lean_box(0));
return v___x_2102_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___redArg___lam__0___boxed(lean_object* v_f_2103_, lean_object* v_ctx_2104_, lean_object* v_u_2105_, lean_object* v_b_2106_, lean_object* v___y_2107_){
_start:
{
lean_object* v_res_2108_; 
v_res_2108_ = l_Std_Async_ContextAsync_forIn___redArg___lam__0(v_f_2103_, v_ctx_2104_, v_u_2105_, v_b_2106_);
lean_dec_ref(v_ctx_2104_);
return v_res_2108_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___redArg___lam__1(lean_object* v___x_2109_, lean_object* v_x_2110_){
_start:
{
lean_object* v___x_2111_; lean_object* v___x_2112_; 
v___x_2111_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2111_, 0, v___x_2109_);
lean_ctor_set(v___x_2111_, 1, v___x_2109_);
v___x_2112_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2112_, 0, v___x_2111_);
return v___x_2112_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___redArg(lean_object* v_init_2115_, lean_object* v_f_2116_, lean_object* v_prio_2117_, lean_object* v_ctx_2118_){
_start:
{
lean_object* v___f_2120_; lean_object* v___x_2121_; lean_object* v___f_2122_; lean_object* v___x_2123_; 
lean_inc_ref(v_ctx_2118_);
v___f_2120_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_forIn___redArg___lam__0___boxed), 5, 2);
lean_closure_set(v___f_2120_, 0, v_f_2116_);
lean_closure_set(v___f_2120_, 1, v_ctx_2118_);
v___x_2121_ = lean_box(0);
v___f_2122_ = ((lean_object*)(l_Std_Async_ContextAsync_forIn___redArg___closed__0));
v___x_2123_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2122_, v___f_2120_, v_prio_2117_, v___x_2121_, v_init_2115_);
return v___x_2123_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___redArg___boxed(lean_object* v_init_2124_, lean_object* v_f_2125_, lean_object* v_prio_2126_, lean_object* v_ctx_2127_, lean_object* v_a_2128_){
_start:
{
lean_object* v_res_2129_; 
v_res_2129_ = l_Std_Async_ContextAsync_forIn___redArg(v_init_2124_, v_f_2125_, v_prio_2126_, v_ctx_2127_);
lean_dec_ref(v_ctx_2127_);
return v_res_2129_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn(lean_object* v_00_u03b2_2130_, lean_object* v_init_2131_, lean_object* v_f_2132_, lean_object* v_prio_2133_, lean_object* v_ctx_2134_){
_start:
{
lean_object* v___f_2136_; lean_object* v___x_2137_; lean_object* v___f_2138_; lean_object* v___x_2139_; 
lean_inc_ref(v_ctx_2134_);
v___f_2136_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_forIn___redArg___lam__0___boxed), 5, 2);
lean_closure_set(v___f_2136_, 0, v_f_2132_);
lean_closure_set(v___f_2136_, 1, v_ctx_2134_);
v___x_2137_ = lean_box(0);
v___f_2138_ = ((lean_object*)(l_Std_Async_ContextAsync_forIn___redArg___closed__0));
v___x_2139_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2138_, v___f_2136_, v_prio_2133_, v___x_2137_, v_init_2131_);
return v___x_2139_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_forIn___boxed(lean_object* v_00_u03b2_2140_, lean_object* v_init_2141_, lean_object* v_f_2142_, lean_object* v_prio_2143_, lean_object* v_ctx_2144_, lean_object* v_a_2145_){
_start:
{
lean_object* v_res_2146_; 
v_res_2146_ = l_Std_Async_ContextAsync_forIn(v_00_u03b2_2140_, v_init_2141_, v_f_2142_, v_prio_2143_, v_ctx_2144_);
lean_dec_ref(v_ctx_2144_);
return v_res_2146_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInLoopUnit___lam__0(lean_object* v_f_2147_, lean_object* v___y_2148_, lean_object* v_u_2149_, lean_object* v_b_2150_){
_start:
{
lean_object* v___x_2152_; 
lean_inc_ref(v___y_2148_);
v___x_2152_ = lean_apply_4(v_f_2147_, v_u_2149_, v_b_2150_, v___y_2148_, lean_box(0));
return v___x_2152_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInLoopUnit___lam__0___boxed(lean_object* v_f_2153_, lean_object* v___y_2154_, lean_object* v_u_2155_, lean_object* v_b_2156_, lean_object* v___y_2157_){
_start:
{
lean_object* v_res_2158_; 
v_res_2158_ = l_Std_Async_ContextAsync_instForInLoopUnit___lam__0(v_f_2153_, v___y_2154_, v_u_2155_, v_b_2156_);
lean_dec_ref(v___y_2154_);
return v_res_2158_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInLoopUnit___lam__2(lean_object* v_00_u03b2_2159_, lean_object* v_x_2160_, lean_object* v_init_2161_, lean_object* v_f_2162_, lean_object* v___y_2163_){
_start:
{
lean_object* v___f_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___f_2168_; lean_object* v___x_2169_; 
lean_inc_ref(v___y_2163_);
v___f_2165_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInLoopUnit___lam__0___boxed), 5, 2);
lean_closure_set(v___f_2165_, 0, v_f_2162_);
lean_closure_set(v___f_2165_, 1, v___y_2163_);
v___x_2166_ = lean_unsigned_to_nat(0u);
v___x_2167_ = lean_box(0);
v___f_2168_ = ((lean_object*)(l_Std_Async_ContextAsync_forIn___redArg___closed__0));
v___x_2169_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2168_, v___f_2165_, v___x_2166_, v___x_2167_, v_init_2161_);
return v___x_2169_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInLoopUnit___lam__2___boxed(lean_object* v_00_u03b2_2170_, lean_object* v_x_2171_, lean_object* v_init_2172_, lean_object* v_f_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_){
_start:
{
lean_object* v_res_2176_; 
v_res_2176_ = l_Std_Async_ContextAsync_instForInLoopUnit___lam__2(v_00_u03b2_2170_, v_x_2171_, v_init_2172_, v_f_2173_, v___y_2174_);
lean_dec_ref(v___y_2174_);
return v_res_2176_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___lam__0(lean_object* v_x_2179_){
_start:
{
if (lean_obj_tag(v_x_2179_) == 0)
{
lean_object* v___x_2180_; 
v___x_2180_ = lean_box(0);
return v___x_2180_;
}
else
{
lean_object* v_head_2181_; lean_object* v_tail_2182_; lean_object* v___x_2184_; uint8_t v_isShared_2185_; uint8_t v_isSharedCheck_2190_; 
v_head_2181_ = lean_ctor_get(v_x_2179_, 0);
v_tail_2182_ = lean_ctor_get(v_x_2179_, 1);
v_isSharedCheck_2190_ = !lean_is_exclusive(v_x_2179_);
if (v_isSharedCheck_2190_ == 0)
{
v___x_2184_ = v_x_2179_;
v_isShared_2185_ = v_isSharedCheck_2190_;
goto v_resetjp_2183_;
}
else
{
lean_inc(v_tail_2182_);
lean_inc(v_head_2181_);
lean_dec(v_x_2179_);
v___x_2184_ = lean_box(0);
v_isShared_2185_ = v_isSharedCheck_2190_;
goto v_resetjp_2183_;
}
v_resetjp_2183_:
{
lean_object* v___x_2187_; 
if (v_isShared_2185_ == 0)
{
lean_ctor_set_tag(v___x_2184_, 0);
v___x_2187_ = v___x_2184_;
goto v_reusejp_2186_;
}
else
{
lean_object* v_reuseFailAlloc_2189_; 
v_reuseFailAlloc_2189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2189_, 0, v_head_2181_);
lean_ctor_set(v_reuseFailAlloc_2189_, 1, v_tail_2182_);
v___x_2187_ = v_reuseFailAlloc_2189_;
goto v_reusejp_2186_;
}
v_reusejp_2186_:
{
lean_object* v___x_2188_; 
v___x_2188_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2188_, 0, v___x_2187_);
return v___x_2188_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___lam__1(lean_object* v_f_2191_, lean_object* v_ctx_2192_, lean_object* v_a_2193_, lean_object* v_b_2194_){
_start:
{
lean_object* v___x_2196_; 
v___x_2196_ = lean_apply_4(v_f_2191_, v_a_2193_, v_b_2194_, v_ctx_2192_, lean_box(0));
return v___x_2196_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___lam__1___boxed(lean_object* v_f_2197_, lean_object* v_ctx_2198_, lean_object* v_a_2199_, lean_object* v_b_2200_, lean_object* v___y_2201_){
_start:
{
lean_object* v_res_2202_; 
v_res_2202_ = l_Std_Async_ContextAsync_instForInList___redArg___lam__1(v_f_2197_, v_ctx_2198_, v_a_2199_, v_b_2200_);
return v_res_2202_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___lam__2(lean_object* v___f_2203_, lean_object* v_00_u03b2_2204_, lean_object* v_xs_2205_, lean_object* v_init_2206_, lean_object* v_f_2207_, lean_object* v_ctx_2208_){
_start:
{
lean_object* v___f_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; 
v___f_2210_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInList___redArg___lam__1___boxed), 5, 2);
lean_closure_set(v___f_2210_, 0, v_f_2207_);
lean_closure_set(v___f_2210_, 1, v_ctx_2208_);
v___x_2211_ = lean_unsigned_to_nat(0u);
v___x_2212_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2203_, v___f_2210_, v___x_2211_, v_xs_2205_, v_init_2206_);
return v___x_2212_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___lam__2___boxed(lean_object* v___f_2213_, lean_object* v_00_u03b2_2214_, lean_object* v_xs_2215_, lean_object* v_init_2216_, lean_object* v_f_2217_, lean_object* v_ctx_2218_, lean_object* v___y_2219_){
_start:
{
lean_object* v_res_2220_; 
v_res_2220_ = l_Std_Async_ContextAsync_instForInList___redArg___lam__2(v___f_2213_, v_00_u03b2_2214_, v_xs_2215_, v_init_2216_, v_f_2217_, v_ctx_2218_);
return v_res_2220_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg(){
_start:
{
lean_object* v___f_2225_; 
v___f_2225_ = ((lean_object*)(l_Std_Async_ContextAsync_instForInList___redArg___closed__1));
return v___f_2225_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList___redArg___boxed(lean_object* v___dummy_2226_){
_start:
{
lean_object* v_res_2227_; 
v_res_2227_ = l_Std_Async_ContextAsync_instForInList___redArg();
return v_res_2227_;
}
}
static lean_object* _init_l_Std_Async_ContextAsync_instForInList___closed__0(void){
_start:
{
lean_object* v___x_2228_; 
v___x_2228_ = l_Std_Async_ContextAsync_instForInList___redArg();
return v___x_2228_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInList(lean_object* v_00_u03b1_2229_){
_start:
{
lean_object* v___x_2230_; 
v___x_2230_ = lean_obj_once(&l_Std_Async_ContextAsync_instForInList___closed__0, &l_Std_Async_ContextAsync_instForInList___closed__0_once, _init_l_Std_Async_ContextAsync_instForInList___closed__0);
return v___x_2230_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg___lam__1(lean_object* v_xs_2231_, lean_object* v_i_2232_){
_start:
{
lean_object* v___x_2233_; uint8_t v___x_2234_; 
v___x_2233_ = lean_array_get_size(v_xs_2231_);
v___x_2234_ = lean_nat_dec_lt(v_i_2232_, v___x_2233_);
if (v___x_2234_ == 0)
{
lean_object* v___x_2235_; 
v___x_2235_ = lean_box(0);
return v___x_2235_;
}
else
{
lean_object* v___x_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; 
v___x_2236_ = lean_array_fget_borrowed(v_xs_2231_, v_i_2232_);
v___x_2237_ = lean_unsigned_to_nat(1u);
v___x_2238_ = lean_nat_add(v_i_2232_, v___x_2237_);
lean_inc(v___x_2236_);
v___x_2239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2239_, 0, v___x_2236_);
lean_ctor_set(v___x_2239_, 1, v___x_2238_);
v___x_2240_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2240_, 0, v___x_2239_);
return v___x_2240_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg___lam__1___boxed(lean_object* v_xs_2241_, lean_object* v_i_2242_){
_start:
{
lean_object* v_res_2243_; 
v_res_2243_ = l_Std_Async_ContextAsync_instForInArray___redArg___lam__1(v_xs_2241_, v_i_2242_);
lean_dec(v_i_2242_);
lean_dec_ref(v_xs_2241_);
return v_res_2243_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg___lam__0(lean_object* v_00_u03b2_2244_, lean_object* v_xs_2245_, lean_object* v_init_2246_, lean_object* v_f_2247_, lean_object* v_ctx_2248_){
_start:
{
lean_object* v___f_2250_; lean_object* v___f_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; 
v___f_2250_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInList___redArg___lam__1___boxed), 5, 2);
lean_closure_set(v___f_2250_, 0, v_f_2247_);
lean_closure_set(v___f_2250_, 1, v_ctx_2248_);
v___f_2251_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInArray___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2251_, 0, v_xs_2245_);
v___x_2252_ = lean_unsigned_to_nat(0u);
v___x_2253_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2251_, v___f_2250_, v___x_2252_, v___x_2252_, v_init_2246_);
return v___x_2253_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg___lam__0___boxed(lean_object* v_00_u03b2_2254_, lean_object* v_xs_2255_, lean_object* v_init_2256_, lean_object* v_f_2257_, lean_object* v_ctx_2258_, lean_object* v___y_2259_){
_start:
{
lean_object* v_res_2260_; 
v_res_2260_ = l_Std_Async_ContextAsync_instForInArray___redArg___lam__0(v_00_u03b2_2254_, v_xs_2255_, v_init_2256_, v_f_2257_, v_ctx_2258_);
return v_res_2260_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg(){
_start:
{
lean_object* v___f_2263_; 
v___f_2263_ = ((lean_object*)(l_Std_Async_ContextAsync_instForInArray___redArg___closed__0));
return v___f_2263_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray___redArg___boxed(lean_object* v___dummy_2264_){
_start:
{
lean_object* v_res_2265_; 
v_res_2265_ = l_Std_Async_ContextAsync_instForInArray___redArg();
return v_res_2265_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInArray(lean_object* v_00_u03b1_2266_){
_start:
{
lean_object* v___f_2267_; 
v___f_2267_ = ((lean_object*)(l_Std_Async_ContextAsync_instForInArray___redArg___closed__0));
return v___f_2267_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__0(lean_object* v_f_2268_, lean_object* v_ctx_2269_, lean_object* v_a_2270_, lean_object* v_b_2271_){
_start:
{
lean_object* v___x_2273_; 
v___x_2273_ = lean_apply_4(v_f_2268_, v_a_2270_, v_b_2271_, v_ctx_2269_, lean_box(0));
return v___x_2273_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__0___boxed(lean_object* v_f_2274_, lean_object* v_ctx_2275_, lean_object* v_a_2276_, lean_object* v_b_2277_, lean_object* v___y_2278_){
_start:
{
lean_object* v_res_2279_; 
v_res_2279_ = l_Std_Async_ContextAsync_instForInRangeNat___lam__0(v_f_2274_, v_ctx_2275_, v_a_2276_, v_b_2277_);
return v_res_2279_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__1(lean_object* v_stop_2280_, lean_object* v_step_2281_, lean_object* v_i_2282_){
_start:
{
uint8_t v___x_2283_; 
v___x_2283_ = lean_nat_dec_lt(v_i_2282_, v_stop_2280_);
if (v___x_2283_ == 0)
{
lean_object* v___x_2284_; 
lean_dec(v_i_2282_);
v___x_2284_ = lean_box(0);
return v___x_2284_;
}
else
{
lean_object* v___x_2285_; lean_object* v___x_2286_; lean_object* v___x_2287_; 
v___x_2285_ = lean_nat_add(v_i_2282_, v_step_2281_);
v___x_2286_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2286_, 0, v_i_2282_);
lean_ctor_set(v___x_2286_, 1, v___x_2285_);
v___x_2287_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2287_, 0, v___x_2286_);
return v___x_2287_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__1___boxed(lean_object* v_stop_2288_, lean_object* v_step_2289_, lean_object* v_i_2290_){
_start:
{
lean_object* v_res_2291_; 
v_res_2291_ = l_Std_Async_ContextAsync_instForInRangeNat___lam__1(v_stop_2288_, v_step_2289_, v_i_2290_);
lean_dec(v_step_2289_);
lean_dec(v_stop_2288_);
return v_res_2291_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__2(lean_object* v_00_u03b2_2292_, lean_object* v_r_2293_, lean_object* v_init_2294_, lean_object* v_f_2295_, lean_object* v_ctx_2296_){
_start:
{
lean_object* v_start_2298_; lean_object* v_stop_2299_; lean_object* v_step_2300_; lean_object* v___f_2301_; lean_object* v___f_2302_; lean_object* v___x_2303_; lean_object* v___x_2304_; 
v_start_2298_ = lean_ctor_get(v_r_2293_, 0);
lean_inc(v_start_2298_);
v_stop_2299_ = lean_ctor_get(v_r_2293_, 1);
lean_inc(v_stop_2299_);
v_step_2300_ = lean_ctor_get(v_r_2293_, 2);
lean_inc(v_step_2300_);
lean_dec_ref(v_r_2293_);
v___f_2301_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInRangeNat___lam__0___boxed), 5, 2);
lean_closure_set(v___f_2301_, 0, v_f_2295_);
lean_closure_set(v___f_2301_, 1, v_ctx_2296_);
v___f_2302_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInRangeNat___lam__1___boxed), 3, 2);
lean_closure_set(v___f_2302_, 0, v_stop_2299_);
lean_closure_set(v___f_2302_, 1, v_step_2300_);
v___x_2303_ = lean_unsigned_to_nat(0u);
v___x_2304_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2302_, v___f_2301_, v___x_2303_, v_start_2298_, v_init_2294_);
return v___x_2304_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRangeNat___lam__2___boxed(lean_object* v_00_u03b2_2305_, lean_object* v_r_2306_, lean_object* v_init_2307_, lean_object* v_f_2308_, lean_object* v_ctx_2309_, lean_object* v___y_2310_){
_start:
{
lean_object* v_res_2311_; 
v_res_2311_ = l_Std_Async_ContextAsync_instForInRangeNat___lam__2(v_00_u03b2_2305_, v_r_2306_, v_init_2307_, v_f_2308_, v_ctx_2309_);
return v_res_2311_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRcoNat___lam__1(lean_object* v_upper_2314_, lean_object* v_i_2315_){
_start:
{
uint8_t v___x_2316_; 
v___x_2316_ = lean_nat_dec_lt(v_i_2315_, v_upper_2314_);
if (v___x_2316_ == 0)
{
lean_object* v___x_2317_; 
lean_dec(v_i_2315_);
v___x_2317_ = lean_box(0);
return v___x_2317_;
}
else
{
lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; 
v___x_2318_ = lean_unsigned_to_nat(1u);
v___x_2319_ = lean_nat_add(v_i_2315_, v___x_2318_);
v___x_2320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2320_, 0, v_i_2315_);
lean_ctor_set(v___x_2320_, 1, v___x_2319_);
v___x_2321_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2321_, 0, v___x_2320_);
return v___x_2321_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRcoNat___lam__1___boxed(lean_object* v_upper_2322_, lean_object* v_i_2323_){
_start:
{
lean_object* v_res_2324_; 
v_res_2324_ = l_Std_Async_ContextAsync_instForInRcoNat___lam__1(v_upper_2322_, v_i_2323_);
lean_dec(v_upper_2322_);
return v_res_2324_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRcoNat___lam__0(lean_object* v_00_u03b2_2325_, lean_object* v_r_2326_, lean_object* v_init_2327_, lean_object* v_f_2328_, lean_object* v_ctx_2329_){
_start:
{
lean_object* v_lower_2331_; lean_object* v_upper_2332_; lean_object* v___f_2333_; lean_object* v___f_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; 
v_lower_2331_ = lean_ctor_get(v_r_2326_, 0);
lean_inc(v_lower_2331_);
v_upper_2332_ = lean_ctor_get(v_r_2326_, 1);
lean_inc(v_upper_2332_);
lean_dec_ref(v_r_2326_);
v___f_2333_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInRangeNat___lam__0___boxed), 5, 2);
lean_closure_set(v___f_2333_, 0, v_f_2328_);
lean_closure_set(v___f_2333_, 1, v_ctx_2329_);
v___f_2334_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInRcoNat___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2334_, 0, v_upper_2332_);
v___x_2335_ = lean_unsigned_to_nat(0u);
v___x_2336_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2334_, v___f_2333_, v___x_2335_, v_lower_2331_, v_init_2327_);
return v___x_2336_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRcoNat___lam__0___boxed(lean_object* v_00_u03b2_2337_, lean_object* v_r_2338_, lean_object* v_init_2339_, lean_object* v_f_2340_, lean_object* v_ctx_2341_, lean_object* v___y_2342_){
_start:
{
lean_object* v_res_2343_; 
v_res_2343_ = l_Std_Async_ContextAsync_instForInRcoNat___lam__0(v_00_u03b2_2337_, v_r_2338_, v_init_2339_, v_f_2340_, v_ctx_2341_);
return v_res_2343_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRioNat___lam__1(lean_object* v_r_2346_, lean_object* v_i_2347_){
_start:
{
uint8_t v___x_2348_; 
v___x_2348_ = lean_nat_dec_lt(v_i_2347_, v_r_2346_);
if (v___x_2348_ == 0)
{
lean_object* v___x_2349_; 
lean_dec(v_i_2347_);
v___x_2349_ = lean_box(0);
return v___x_2349_;
}
else
{
lean_object* v___x_2350_; lean_object* v___x_2351_; lean_object* v___x_2352_; lean_object* v___x_2353_; 
v___x_2350_ = lean_unsigned_to_nat(1u);
v___x_2351_ = lean_nat_add(v_i_2347_, v___x_2350_);
v___x_2352_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2352_, 0, v_i_2347_);
lean_ctor_set(v___x_2352_, 1, v___x_2351_);
v___x_2353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2353_, 0, v___x_2352_);
return v___x_2353_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRioNat___lam__1___boxed(lean_object* v_r_2354_, lean_object* v_i_2355_){
_start:
{
lean_object* v_res_2356_; 
v_res_2356_ = l_Std_Async_ContextAsync_instForInRioNat___lam__1(v_r_2354_, v_i_2355_);
lean_dec(v_r_2354_);
return v_res_2356_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRioNat___lam__0(lean_object* v_00_u03b2_2357_, lean_object* v_r_2358_, lean_object* v_init_2359_, lean_object* v_f_2360_, lean_object* v_ctx_2361_){
_start:
{
lean_object* v___f_2363_; lean_object* v___f_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; 
v___f_2363_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInRangeNat___lam__0___boxed), 5, 2);
lean_closure_set(v___f_2363_, 0, v_f_2360_);
lean_closure_set(v___f_2363_, 1, v_ctx_2361_);
v___f_2364_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_instForInRioNat___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2364_, 0, v_r_2358_);
v___x_2365_ = lean_unsigned_to_nat(0u);
v___x_2366_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_2364_, v___f_2363_, v___x_2365_, v___x_2365_, v_init_2359_);
return v___x_2366_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_instForInRioNat___lam__0___boxed(lean_object* v_00_u03b2_2367_, lean_object* v_r_2368_, lean_object* v_init_2369_, lean_object* v_f_2370_, lean_object* v_ctx_2371_, lean_object* v___y_2372_){
_start:
{
lean_object* v_res_2373_; 
v_res_2373_ = l_Std_Async_ContextAsync_instForInRioNat___lam__0(v_00_u03b2_2367_, v_r_2368_, v_init_2369_, v_f_2370_, v_ctx_2371_);
return v_res_2373_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__4(lean_object* v_a_2376_, lean_object* v___x_2377_, lean_object* v___f_2378_, lean_object* v_x_2379_){
_start:
{
if (lean_obj_tag(v_x_2379_) == 0)
{
lean_object* v_a_2381_; lean_object* v___x_2383_; uint8_t v_isShared_2384_; uint8_t v_isSharedCheck_2389_; 
lean_dec_ref(v___f_2378_);
lean_dec(v___x_2377_);
lean_dec_ref(v_a_2376_);
v_a_2381_ = lean_ctor_get(v_x_2379_, 0);
v_isSharedCheck_2389_ = !lean_is_exclusive(v_x_2379_);
if (v_isSharedCheck_2389_ == 0)
{
v___x_2383_ = v_x_2379_;
v_isShared_2384_ = v_isSharedCheck_2389_;
goto v_resetjp_2382_;
}
else
{
lean_inc(v_a_2381_);
lean_dec(v_x_2379_);
v___x_2383_ = lean_box(0);
v_isShared_2384_ = v_isSharedCheck_2389_;
goto v_resetjp_2382_;
}
v_resetjp_2382_:
{
lean_object* v___x_2386_; 
if (v_isShared_2384_ == 0)
{
v___x_2386_ = v___x_2383_;
goto v_reusejp_2385_;
}
else
{
lean_object* v_reuseFailAlloc_2388_; 
v_reuseFailAlloc_2388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2388_, 0, v_a_2381_);
v___x_2386_ = v_reuseFailAlloc_2388_;
goto v_reusejp_2385_;
}
v_reusejp_2385_:
{
lean_object* v___x_2387_; 
v___x_2387_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2387_, 0, v___x_2386_);
return v___x_2387_;
}
}
}
else
{
lean_object* v___x_2391_; uint8_t v_isShared_2392_; uint8_t v_isSharedCheck_2401_; 
v_isSharedCheck_2401_ = !lean_is_exclusive(v_x_2379_);
if (v_isSharedCheck_2401_ == 0)
{
lean_object* v_unused_2402_; 
v_unused_2402_ = lean_ctor_get(v_x_2379_, 0);
lean_dec(v_unused_2402_);
v___x_2391_ = v_x_2379_;
v_isShared_2392_ = v_isSharedCheck_2401_;
goto v_resetjp_2390_;
}
else
{
lean_dec(v_x_2379_);
v___x_2391_ = lean_box(0);
v_isShared_2392_ = v_isSharedCheck_2401_;
goto v_resetjp_2390_;
}
v_resetjp_2390_:
{
lean_object* v___x_2393_; uint8_t v___x_2394_; lean_object* v___x_2395_; lean_object* v___x_2397_; 
v___x_2393_ = lean_unsigned_to_nat(0u);
v___x_2394_ = 0;
v___x_2395_ = l_Std_CancellationContext_cancel(v_a_2376_, v___x_2377_);
if (v_isShared_2392_ == 0)
{
lean_ctor_set(v___x_2391_, 0, v___x_2395_);
v___x_2397_ = v___x_2391_;
goto v_reusejp_2396_;
}
else
{
lean_object* v_reuseFailAlloc_2400_; 
v_reuseFailAlloc_2400_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2400_, 0, v___x_2395_);
v___x_2397_ = v_reuseFailAlloc_2400_;
goto v_reusejp_2396_;
}
v_reusejp_2396_:
{
lean_object* v___x_2398_; lean_object* v___x_2399_; 
v___x_2398_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2398_, 0, v___x_2397_);
v___x_2399_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2393_, v___x_2394_, v___x_2398_, v___f_2378_);
return v___x_2399_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__4___boxed(lean_object* v_a_2403_, lean_object* v___x_2404_, lean_object* v___f_2405_, lean_object* v_x_2406_, lean_object* v___y_2407_){
_start:
{
lean_object* v_res_2408_; 
v_res_2408_ = l_Std_Async_ContextAsync_race___redArg___lam__4(v_a_2403_, v___x_2404_, v___f_2405_, v_x_2406_);
return v_res_2408_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__0(lean_object* v_a_2409_, lean_object* v_a_2410_, lean_object* v_x_2411_){
_start:
{
if (lean_obj_tag(v_x_2411_) == 0)
{
lean_object* v_a_2413_; lean_object* v___x_2415_; uint8_t v_isShared_2416_; uint8_t v_isSharedCheck_2421_; 
lean_dec_ref(v_a_2410_);
lean_dec_ref(v_a_2409_);
v_a_2413_ = lean_ctor_get(v_x_2411_, 0);
v_isSharedCheck_2421_ = !lean_is_exclusive(v_x_2411_);
if (v_isSharedCheck_2421_ == 0)
{
v___x_2415_ = v_x_2411_;
v_isShared_2416_ = v_isSharedCheck_2421_;
goto v_resetjp_2414_;
}
else
{
lean_inc(v_a_2413_);
lean_dec(v_x_2411_);
v___x_2415_ = lean_box(0);
v_isShared_2416_ = v_isSharedCheck_2421_;
goto v_resetjp_2414_;
}
v_resetjp_2414_:
{
lean_object* v___x_2418_; 
if (v_isShared_2416_ == 0)
{
v___x_2418_ = v___x_2415_;
goto v_reusejp_2417_;
}
else
{
lean_object* v_reuseFailAlloc_2420_; 
v_reuseFailAlloc_2420_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2420_, 0, v_a_2413_);
v___x_2418_ = v_reuseFailAlloc_2420_;
goto v_reusejp_2417_;
}
v_reusejp_2417_:
{
lean_object* v___x_2419_; 
v___x_2419_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2419_, 0, v___x_2418_);
return v___x_2419_;
}
}
}
else
{
lean_object* v_a_2422_; lean_object* v___x_2424_; uint8_t v_isShared_2425_; uint8_t v_isSharedCheck_2437_; 
v_a_2422_ = lean_ctor_get(v_x_2411_, 0);
v_isSharedCheck_2437_ = !lean_is_exclusive(v_x_2411_);
if (v_isSharedCheck_2437_ == 0)
{
v___x_2424_ = v_x_2411_;
v_isShared_2425_ = v_isSharedCheck_2437_;
goto v_resetjp_2423_;
}
else
{
lean_inc(v_a_2422_);
lean_dec(v_x_2411_);
v___x_2424_ = lean_box(0);
v_isShared_2425_ = v_isSharedCheck_2437_;
goto v_resetjp_2423_;
}
v_resetjp_2423_:
{
lean_object* v___f_2426_; lean_object* v___x_2427_; lean_object* v___f_2428_; lean_object* v___x_2429_; uint8_t v___x_2430_; lean_object* v___x_2431_; lean_object* v___x_2433_; 
v___f_2426_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2426_, 0, v_a_2422_);
v___x_2427_ = lean_box(2);
v___f_2428_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__4___boxed), 5, 3);
lean_closure_set(v___f_2428_, 0, v_a_2409_);
lean_closure_set(v___f_2428_, 1, v___x_2427_);
lean_closure_set(v___f_2428_, 2, v___f_2426_);
v___x_2429_ = lean_unsigned_to_nat(0u);
v___x_2430_ = 0;
v___x_2431_ = l_Std_CancellationContext_cancel(v_a_2410_, v___x_2427_);
if (v_isShared_2425_ == 0)
{
lean_ctor_set(v___x_2424_, 0, v___x_2431_);
v___x_2433_ = v___x_2424_;
goto v_reusejp_2432_;
}
else
{
lean_object* v_reuseFailAlloc_2436_; 
v_reuseFailAlloc_2436_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2436_, 0, v___x_2431_);
v___x_2433_ = v_reuseFailAlloc_2436_;
goto v_reusejp_2432_;
}
v_reusejp_2432_:
{
lean_object* v___x_2434_; lean_object* v___x_2435_; 
v___x_2434_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2434_, 0, v___x_2433_);
v___x_2435_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2429_, v___x_2430_, v___x_2434_, v___f_2428_);
return v___x_2435_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__0___boxed(lean_object* v_a_2438_, lean_object* v_a_2439_, lean_object* v_x_2440_, lean_object* v___y_2441_){
_start:
{
lean_object* v_res_2442_; 
v_res_2442_ = l_Std_Async_ContextAsync_race___redArg___lam__0(v_a_2438_, v_a_2439_, v_x_2440_);
return v_res_2442_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__1(lean_object* v_a_2443_, lean_object* v_a_2444_, lean_object* v_result_2445_){
_start:
{
lean_object* v___x_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; 
v___x_2447_ = lean_io_promise_resolve(v_result_2445_, v_a_2443_);
v___x_2448_ = lean_box(2);
v___x_2449_ = l_Std_CancellationContext_cancel(v_a_2444_, v___x_2448_);
return v___x_2449_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__1___boxed(lean_object* v_a_2450_, lean_object* v_a_2451_, lean_object* v_result_2452_, lean_object* v___y_2453_){
_start:
{
lean_object* v_res_2454_; 
v_res_2454_ = l_Std_Async_ContextAsync_race___redArg___lam__1(v_a_2450_, v_a_2451_, v_result_2452_);
lean_dec(v_a_2450_);
return v_res_2454_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__5(lean_object* v_a_2455_, lean_object* v___f_2456_, lean_object* v___x_2457_, uint8_t v___x_2458_, lean_object* v___f_2459_, lean_object* v_x_2460_){
_start:
{
if (lean_obj_tag(v_x_2460_) == 0)
{
lean_object* v_a_2462_; lean_object* v___x_2464_; uint8_t v_isShared_2465_; uint8_t v_isSharedCheck_2470_; 
lean_dec_ref(v___f_2459_);
lean_dec(v___x_2457_);
lean_dec_ref(v___f_2456_);
lean_dec_ref(v_a_2455_);
v_a_2462_ = lean_ctor_get(v_x_2460_, 0);
v_isSharedCheck_2470_ = !lean_is_exclusive(v_x_2460_);
if (v_isSharedCheck_2470_ == 0)
{
v___x_2464_ = v_x_2460_;
v_isShared_2465_ = v_isSharedCheck_2470_;
goto v_resetjp_2463_;
}
else
{
lean_inc(v_a_2462_);
lean_dec(v_x_2460_);
v___x_2464_ = lean_box(0);
v_isShared_2465_ = v_isSharedCheck_2470_;
goto v_resetjp_2463_;
}
v_resetjp_2463_:
{
lean_object* v___x_2467_; 
if (v_isShared_2465_ == 0)
{
v___x_2467_ = v___x_2464_;
goto v_reusejp_2466_;
}
else
{
lean_object* v_reuseFailAlloc_2469_; 
v_reuseFailAlloc_2469_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2469_, 0, v_a_2462_);
v___x_2467_ = v_reuseFailAlloc_2469_;
goto v_reusejp_2466_;
}
v_reusejp_2466_:
{
lean_object* v___x_2468_; 
v___x_2468_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2468_, 0, v___x_2467_);
return v___x_2468_;
}
}
}
else
{
lean_object* v___x_2472_; uint8_t v_isShared_2473_; uint8_t v_isSharedCheck_2480_; 
v_isSharedCheck_2480_ = !lean_is_exclusive(v_x_2460_);
if (v_isSharedCheck_2480_ == 0)
{
lean_object* v_unused_2481_; 
v_unused_2481_ = lean_ctor_get(v_x_2460_, 0);
lean_dec(v_unused_2481_);
v___x_2472_ = v_x_2460_;
v_isShared_2473_ = v_isSharedCheck_2480_;
goto v_resetjp_2471_;
}
else
{
lean_dec(v_x_2460_);
v___x_2472_ = lean_box(0);
v_isShared_2473_ = v_isSharedCheck_2480_;
goto v_resetjp_2471_;
}
v_resetjp_2471_:
{
lean_object* v___x_2474_; lean_object* v___x_2476_; 
lean_inc(v___x_2457_);
v___x_2474_ = l_BaseIO_chainTask___redArg(v_a_2455_, v___f_2456_, v___x_2457_, v___x_2458_);
if (v_isShared_2473_ == 0)
{
lean_ctor_set(v___x_2472_, 0, v___x_2474_);
v___x_2476_ = v___x_2472_;
goto v_reusejp_2475_;
}
else
{
lean_object* v_reuseFailAlloc_2479_; 
v_reuseFailAlloc_2479_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2479_, 0, v___x_2474_);
v___x_2476_ = v_reuseFailAlloc_2479_;
goto v_reusejp_2475_;
}
v_reusejp_2475_:
{
lean_object* v___x_2477_; lean_object* v___x_2478_; 
v___x_2477_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2477_, 0, v___x_2476_);
v___x_2478_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2457_, v___x_2458_, v___x_2477_, v___f_2459_);
return v___x_2478_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__5___boxed(lean_object* v_a_2482_, lean_object* v___f_2483_, lean_object* v___x_2484_, lean_object* v___x_2485_, lean_object* v___f_2486_, lean_object* v_x_2487_, lean_object* v___y_2488_){
_start:
{
uint8_t v___x_4045__boxed_2489_; lean_object* v_res_2490_; 
v___x_4045__boxed_2489_ = lean_unbox(v___x_2485_);
v_res_2490_ = l_Std_Async_ContextAsync_race___redArg___lam__5(v_a_2482_, v___f_2483_, v___x_2484_, v___x_4045__boxed_2489_, v___f_2486_, v_x_2487_);
return v_res_2490_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__2(lean_object* v_a_2491_, lean_object* v_a_2492_, lean_object* v___f_2493_, lean_object* v___f_2494_, lean_object* v_a_2495_, lean_object* v_a_2496_, lean_object* v_x_2497_){
_start:
{
if (lean_obj_tag(v_x_2497_) == 0)
{
lean_object* v_a_2499_; lean_object* v___x_2501_; uint8_t v_isShared_2502_; uint8_t v_isSharedCheck_2507_; 
lean_dec_ref(v_a_2496_);
lean_dec_ref(v_a_2495_);
lean_dec_ref(v___f_2494_);
lean_dec_ref(v___f_2493_);
lean_dec_ref(v_a_2492_);
lean_dec_ref(v_a_2491_);
v_a_2499_ = lean_ctor_get(v_x_2497_, 0);
v_isSharedCheck_2507_ = !lean_is_exclusive(v_x_2497_);
if (v_isSharedCheck_2507_ == 0)
{
v___x_2501_ = v_x_2497_;
v_isShared_2502_ = v_isSharedCheck_2507_;
goto v_resetjp_2500_;
}
else
{
lean_inc(v_a_2499_);
lean_dec(v_x_2497_);
v___x_2501_ = lean_box(0);
v_isShared_2502_ = v_isSharedCheck_2507_;
goto v_resetjp_2500_;
}
v_resetjp_2500_:
{
lean_object* v___x_2504_; 
if (v_isShared_2502_ == 0)
{
v___x_2504_ = v___x_2501_;
goto v_reusejp_2503_;
}
else
{
lean_object* v_reuseFailAlloc_2506_; 
v_reuseFailAlloc_2506_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2506_, 0, v_a_2499_);
v___x_2504_ = v_reuseFailAlloc_2506_;
goto v_reusejp_2503_;
}
v_reusejp_2503_:
{
lean_object* v___x_2505_; 
v___x_2505_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2505_, 0, v___x_2504_);
return v___x_2505_;
}
}
}
else
{
lean_object* v_a_2508_; lean_object* v___x_2510_; uint8_t v_isShared_2511_; uint8_t v_isSharedCheck_2525_; 
v_a_2508_ = lean_ctor_get(v_x_2497_, 0);
v_isSharedCheck_2525_ = !lean_is_exclusive(v_x_2497_);
if (v_isSharedCheck_2525_ == 0)
{
v___x_2510_ = v_x_2497_;
v_isShared_2511_ = v_isSharedCheck_2525_;
goto v_resetjp_2509_;
}
else
{
lean_inc(v_a_2508_);
lean_dec(v_x_2497_);
v___x_2510_ = lean_box(0);
v_isShared_2511_ = v_isSharedCheck_2525_;
goto v_resetjp_2509_;
}
v_resetjp_2509_:
{
lean_object* v___f_2512_; lean_object* v___f_2513_; lean_object* v___f_2514_; lean_object* v___x_2515_; uint8_t v___x_2516_; lean_object* v___x_2517_; lean_object* v___f_2518_; lean_object* v___x_2519_; lean_object* v___x_2521_; 
lean_inc_n(v_a_2508_, 2);
v___f_2512_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2512_, 0, v_a_2508_);
lean_closure_set(v___f_2512_, 1, v_a_2491_);
v___f_2513_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2513_, 0, v_a_2508_);
lean_closure_set(v___f_2513_, 1, v_a_2492_);
v___f_2514_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_raceAll___redArg___lam__10___boxed), 5, 3);
lean_closure_set(v___f_2514_, 0, v_a_2508_);
lean_closure_set(v___f_2514_, 1, v___f_2493_);
lean_closure_set(v___f_2514_, 2, v___f_2494_);
v___x_2515_ = lean_unsigned_to_nat(0u);
v___x_2516_ = 0;
v___x_2517_ = lean_box(v___x_2516_);
v___f_2518_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__5___boxed), 7, 5);
lean_closure_set(v___f_2518_, 0, v_a_2495_);
lean_closure_set(v___f_2518_, 1, v___f_2513_);
lean_closure_set(v___f_2518_, 2, v___x_2515_);
lean_closure_set(v___f_2518_, 3, v___x_2517_);
lean_closure_set(v___f_2518_, 4, v___f_2514_);
v___x_2519_ = l_BaseIO_chainTask___redArg(v_a_2496_, v___f_2512_, v___x_2515_, v___x_2516_);
if (v_isShared_2511_ == 0)
{
lean_ctor_set(v___x_2510_, 0, v___x_2519_);
v___x_2521_ = v___x_2510_;
goto v_reusejp_2520_;
}
else
{
lean_object* v_reuseFailAlloc_2524_; 
v_reuseFailAlloc_2524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2524_, 0, v___x_2519_);
v___x_2521_ = v_reuseFailAlloc_2524_;
goto v_reusejp_2520_;
}
v_reusejp_2520_:
{
lean_object* v___x_2522_; lean_object* v___x_2523_; 
v___x_2522_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2522_, 0, v___x_2521_);
v___x_2523_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2515_, v___x_2516_, v___x_2522_, v___f_2518_);
return v___x_2523_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__2___boxed(lean_object* v_a_2526_, lean_object* v_a_2527_, lean_object* v___f_2528_, lean_object* v___f_2529_, lean_object* v_a_2530_, lean_object* v_a_2531_, lean_object* v_x_2532_, lean_object* v___y_2533_){
_start:
{
lean_object* v_res_2534_; 
v_res_2534_ = l_Std_Async_ContextAsync_race___redArg___lam__2(v_a_2526_, v_a_2527_, v___f_2528_, v___f_2529_, v_a_2530_, v_a_2531_, v_x_2532_);
return v_res_2534_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__3(lean_object* v_a_2535_, lean_object* v_a_2536_, lean_object* v___f_2537_, lean_object* v___f_2538_, lean_object* v_a_2539_, lean_object* v_x_2540_){
_start:
{
if (lean_obj_tag(v_x_2540_) == 0)
{
lean_object* v_a_2542_; lean_object* v___x_2544_; uint8_t v_isShared_2545_; uint8_t v_isSharedCheck_2550_; 
lean_dec_ref(v_a_2539_);
lean_dec_ref(v___f_2538_);
lean_dec_ref(v___f_2537_);
lean_dec_ref(v_a_2536_);
lean_dec_ref(v_a_2535_);
v_a_2542_ = lean_ctor_get(v_x_2540_, 0);
v_isSharedCheck_2550_ = !lean_is_exclusive(v_x_2540_);
if (v_isSharedCheck_2550_ == 0)
{
v___x_2544_ = v_x_2540_;
v_isShared_2545_ = v_isSharedCheck_2550_;
goto v_resetjp_2543_;
}
else
{
lean_inc(v_a_2542_);
lean_dec(v_x_2540_);
v___x_2544_ = lean_box(0);
v_isShared_2545_ = v_isSharedCheck_2550_;
goto v_resetjp_2543_;
}
v_resetjp_2543_:
{
lean_object* v___x_2547_; 
if (v_isShared_2545_ == 0)
{
v___x_2547_ = v___x_2544_;
goto v_reusejp_2546_;
}
else
{
lean_object* v_reuseFailAlloc_2549_; 
v_reuseFailAlloc_2549_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2549_, 0, v_a_2542_);
v___x_2547_ = v_reuseFailAlloc_2549_;
goto v_reusejp_2546_;
}
v_reusejp_2546_:
{
lean_object* v___x_2548_; 
v___x_2548_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2548_, 0, v___x_2547_);
return v___x_2548_;
}
}
}
else
{
lean_object* v_a_2551_; lean_object* v___x_2553_; uint8_t v_isShared_2554_; uint8_t v_isSharedCheck_2564_; 
v_a_2551_ = lean_ctor_get(v_x_2540_, 0);
v_isSharedCheck_2564_ = !lean_is_exclusive(v_x_2540_);
if (v_isSharedCheck_2564_ == 0)
{
v___x_2553_ = v_x_2540_;
v_isShared_2554_ = v_isSharedCheck_2564_;
goto v_resetjp_2552_;
}
else
{
lean_inc(v_a_2551_);
lean_dec(v_x_2540_);
v___x_2553_ = lean_box(0);
v_isShared_2554_ = v_isSharedCheck_2564_;
goto v_resetjp_2552_;
}
v_resetjp_2552_:
{
lean_object* v___f_2555_; lean_object* v___x_2556_; uint8_t v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2560_; 
v___f_2555_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__2___boxed), 8, 6);
lean_closure_set(v___f_2555_, 0, v_a_2535_);
lean_closure_set(v___f_2555_, 1, v_a_2536_);
lean_closure_set(v___f_2555_, 2, v___f_2537_);
lean_closure_set(v___f_2555_, 3, v___f_2538_);
lean_closure_set(v___f_2555_, 4, v_a_2551_);
lean_closure_set(v___f_2555_, 5, v_a_2539_);
v___x_2556_ = lean_unsigned_to_nat(0u);
v___x_2557_ = 0;
v___x_2558_ = lean_io_promise_new();
if (v_isShared_2554_ == 0)
{
lean_ctor_set(v___x_2553_, 0, v___x_2558_);
v___x_2560_ = v___x_2553_;
goto v_reusejp_2559_;
}
else
{
lean_object* v_reuseFailAlloc_2563_; 
v_reuseFailAlloc_2563_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2563_, 0, v___x_2558_);
v___x_2560_ = v_reuseFailAlloc_2563_;
goto v_reusejp_2559_;
}
v_reusejp_2559_:
{
lean_object* v___x_2561_; lean_object* v___x_2562_; 
v___x_2561_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2561_, 0, v___x_2560_);
v___x_2562_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2556_, v___x_2557_, v___x_2561_, v___f_2555_);
return v___x_2562_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__3___boxed(lean_object* v_a_2565_, lean_object* v_a_2566_, lean_object* v___f_2567_, lean_object* v___f_2568_, lean_object* v_a_2569_, lean_object* v_x_2570_, lean_object* v___y_2571_){
_start:
{
lean_object* v_res_2572_; 
v_res_2572_ = l_Std_Async_ContextAsync_race___redArg___lam__3(v_a_2565_, v_a_2566_, v___f_2567_, v___f_2568_, v_a_2569_, v_x_2570_);
return v_res_2572_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__6(lean_object* v_a_2573_, lean_object* v_a_2574_, lean_object* v___f_2575_, lean_object* v___f_2576_, lean_object* v_y_2577_, lean_object* v_prio_2578_, lean_object* v___f_2579_, lean_object* v_x_2580_){
_start:
{
if (lean_obj_tag(v_x_2580_) == 0)
{
lean_object* v_a_2582_; lean_object* v___x_2584_; uint8_t v_isShared_2585_; uint8_t v_isSharedCheck_2590_; 
lean_dec_ref(v___f_2579_);
lean_dec(v_prio_2578_);
lean_dec_ref(v_y_2577_);
lean_dec_ref(v___f_2576_);
lean_dec_ref(v___f_2575_);
lean_dec_ref(v_a_2574_);
lean_dec_ref(v_a_2573_);
v_a_2582_ = lean_ctor_get(v_x_2580_, 0);
v_isSharedCheck_2590_ = !lean_is_exclusive(v_x_2580_);
if (v_isSharedCheck_2590_ == 0)
{
v___x_2584_ = v_x_2580_;
v_isShared_2585_ = v_isSharedCheck_2590_;
goto v_resetjp_2583_;
}
else
{
lean_inc(v_a_2582_);
lean_dec(v_x_2580_);
v___x_2584_ = lean_box(0);
v_isShared_2585_ = v_isSharedCheck_2590_;
goto v_resetjp_2583_;
}
v_resetjp_2583_:
{
lean_object* v___x_2587_; 
if (v_isShared_2585_ == 0)
{
v___x_2587_ = v___x_2584_;
goto v_reusejp_2586_;
}
else
{
lean_object* v_reuseFailAlloc_2589_; 
v_reuseFailAlloc_2589_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2589_, 0, v_a_2582_);
v___x_2587_ = v_reuseFailAlloc_2589_;
goto v_reusejp_2586_;
}
v_reusejp_2586_:
{
lean_object* v___x_2588_; 
v___x_2588_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2588_, 0, v___x_2587_);
return v___x_2588_;
}
}
}
else
{
lean_object* v_a_2591_; lean_object* v___x_2593_; uint8_t v_isShared_2594_; uint8_t v_isSharedCheck_2608_; 
v_a_2591_ = lean_ctor_get(v_x_2580_, 0);
v_isSharedCheck_2608_ = !lean_is_exclusive(v_x_2580_);
if (v_isSharedCheck_2608_ == 0)
{
v___x_2593_ = v_x_2580_;
v_isShared_2594_ = v_isSharedCheck_2608_;
goto v_resetjp_2592_;
}
else
{
lean_inc(v_a_2591_);
lean_dec(v_x_2580_);
v___x_2593_ = lean_box(0);
v_isShared_2594_ = v_isSharedCheck_2608_;
goto v_resetjp_2592_;
}
v_resetjp_2592_:
{
lean_object* v___f_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; uint8_t v___x_2598_; lean_object* v___x_2599_; lean_object* v___x_2600_; uint8_t v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2604_; 
lean_inc_ref(v_a_2573_);
v___f_2595_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__3___boxed), 7, 5);
lean_closure_set(v___f_2595_, 0, v_a_2573_);
lean_closure_set(v___f_2595_, 1, v_a_2574_);
lean_closure_set(v___f_2595_, 2, v___f_2575_);
lean_closure_set(v___f_2595_, 3, v___f_2576_);
lean_closure_set(v___f_2595_, 4, v_a_2591_);
v___x_2596_ = lean_apply_1(v_y_2577_, v_a_2573_);
v___x_2597_ = lean_unsigned_to_nat(0u);
v___x_2598_ = 0;
v___x_2599_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_2599_, 0, lean_box(0));
lean_closure_set(v___x_2599_, 1, v___x_2596_);
v___x_2600_ = lean_io_as_task(v___x_2599_, v_prio_2578_);
v___x_2601_ = 1;
v___x_2602_ = lean_task_bind(v___x_2600_, v___f_2579_, v___x_2597_, v___x_2601_);
if (v_isShared_2594_ == 0)
{
lean_ctor_set(v___x_2593_, 0, v___x_2602_);
v___x_2604_ = v___x_2593_;
goto v_reusejp_2603_;
}
else
{
lean_object* v_reuseFailAlloc_2607_; 
v_reuseFailAlloc_2607_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2607_, 0, v___x_2602_);
v___x_2604_ = v_reuseFailAlloc_2607_;
goto v_reusejp_2603_;
}
v_reusejp_2603_:
{
lean_object* v___x_2605_; lean_object* v___x_2606_; 
v___x_2605_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2605_, 0, v___x_2604_);
v___x_2606_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2597_, v___x_2598_, v___x_2605_, v___f_2595_);
return v___x_2606_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__6___boxed(lean_object* v_a_2609_, lean_object* v_a_2610_, lean_object* v___f_2611_, lean_object* v___f_2612_, lean_object* v_y_2613_, lean_object* v_prio_2614_, lean_object* v___f_2615_, lean_object* v_x_2616_, lean_object* v___y_2617_){
_start:
{
lean_object* v_res_2618_; 
v_res_2618_ = l_Std_Async_ContextAsync_race___redArg___lam__6(v_a_2609_, v_a_2610_, v___f_2611_, v___f_2612_, v_y_2613_, v_prio_2614_, v___f_2615_, v_x_2616_);
return v_res_2618_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__7(lean_object* v_a_2619_, lean_object* v___f_2620_, lean_object* v_y_2621_, lean_object* v_prio_2622_, lean_object* v___f_2623_, lean_object* v_x_2624_, lean_object* v___f_2625_, lean_object* v_x_2626_){
_start:
{
if (lean_obj_tag(v_x_2626_) == 0)
{
lean_object* v_a_2628_; lean_object* v___x_2630_; uint8_t v_isShared_2631_; uint8_t v_isSharedCheck_2636_; 
lean_dec_ref(v___f_2625_);
lean_dec_ref(v_x_2624_);
lean_dec_ref(v___f_2623_);
lean_dec(v_prio_2622_);
lean_dec_ref(v_y_2621_);
lean_dec_ref(v___f_2620_);
lean_dec_ref(v_a_2619_);
v_a_2628_ = lean_ctor_get(v_x_2626_, 0);
v_isSharedCheck_2636_ = !lean_is_exclusive(v_x_2626_);
if (v_isSharedCheck_2636_ == 0)
{
v___x_2630_ = v_x_2626_;
v_isShared_2631_ = v_isSharedCheck_2636_;
goto v_resetjp_2629_;
}
else
{
lean_inc(v_a_2628_);
lean_dec(v_x_2626_);
v___x_2630_ = lean_box(0);
v_isShared_2631_ = v_isSharedCheck_2636_;
goto v_resetjp_2629_;
}
v_resetjp_2629_:
{
lean_object* v___x_2633_; 
if (v_isShared_2631_ == 0)
{
v___x_2633_ = v___x_2630_;
goto v_reusejp_2632_;
}
else
{
lean_object* v_reuseFailAlloc_2635_; 
v_reuseFailAlloc_2635_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2635_, 0, v_a_2628_);
v___x_2633_ = v_reuseFailAlloc_2635_;
goto v_reusejp_2632_;
}
v_reusejp_2632_:
{
lean_object* v___x_2634_; 
v___x_2634_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2634_, 0, v___x_2633_);
return v___x_2634_;
}
}
}
else
{
lean_object* v_a_2637_; lean_object* v___x_2639_; uint8_t v_isShared_2640_; uint8_t v_isSharedCheck_2655_; 
v_a_2637_ = lean_ctor_get(v_x_2626_, 0);
v_isSharedCheck_2655_ = !lean_is_exclusive(v_x_2626_);
if (v_isSharedCheck_2655_ == 0)
{
v___x_2639_ = v_x_2626_;
v_isShared_2640_ = v_isSharedCheck_2655_;
goto v_resetjp_2638_;
}
else
{
lean_inc(v_a_2637_);
lean_dec(v_x_2626_);
v___x_2639_ = lean_box(0);
v_isShared_2640_ = v_isSharedCheck_2655_;
goto v_resetjp_2638_;
}
v_resetjp_2638_:
{
lean_object* v___f_2641_; lean_object* v___f_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; uint8_t v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; uint8_t v___x_2648_; lean_object* v___x_2649_; lean_object* v___x_2651_; 
lean_inc_ref_n(v_a_2619_, 2);
lean_inc(v_a_2637_);
v___f_2641_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2641_, 0, v_a_2637_);
lean_closure_set(v___f_2641_, 1, v_a_2619_);
lean_inc(v_prio_2622_);
v___f_2642_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__6___boxed), 9, 7);
lean_closure_set(v___f_2642_, 0, v_a_2637_);
lean_closure_set(v___f_2642_, 1, v_a_2619_);
lean_closure_set(v___f_2642_, 2, v___f_2620_);
lean_closure_set(v___f_2642_, 3, v___f_2641_);
lean_closure_set(v___f_2642_, 4, v_y_2621_);
lean_closure_set(v___f_2642_, 5, v_prio_2622_);
lean_closure_set(v___f_2642_, 6, v___f_2623_);
v___x_2643_ = lean_apply_1(v_x_2624_, v_a_2619_);
v___x_2644_ = lean_unsigned_to_nat(0u);
v___x_2645_ = 0;
v___x_2646_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_2646_, 0, lean_box(0));
lean_closure_set(v___x_2646_, 1, v___x_2643_);
v___x_2647_ = lean_io_as_task(v___x_2646_, v_prio_2622_);
v___x_2648_ = 1;
v___x_2649_ = lean_task_bind(v___x_2647_, v___f_2625_, v___x_2644_, v___x_2648_);
if (v_isShared_2640_ == 0)
{
lean_ctor_set(v___x_2639_, 0, v___x_2649_);
v___x_2651_ = v___x_2639_;
goto v_reusejp_2650_;
}
else
{
lean_object* v_reuseFailAlloc_2654_; 
v_reuseFailAlloc_2654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2654_, 0, v___x_2649_);
v___x_2651_ = v_reuseFailAlloc_2654_;
goto v_reusejp_2650_;
}
v_reusejp_2650_:
{
lean_object* v___x_2652_; lean_object* v___x_2653_; 
v___x_2652_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2652_, 0, v___x_2651_);
v___x_2653_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2644_, v___x_2645_, v___x_2652_, v___f_2642_);
return v___x_2653_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__7___boxed(lean_object* v_a_2656_, lean_object* v___f_2657_, lean_object* v_y_2658_, lean_object* v_prio_2659_, lean_object* v___f_2660_, lean_object* v_x_2661_, lean_object* v___f_2662_, lean_object* v_x_2663_, lean_object* v___y_2664_){
_start:
{
lean_object* v_res_2665_; 
v_res_2665_ = l_Std_Async_ContextAsync_race___redArg___lam__7(v_a_2656_, v___f_2657_, v_y_2658_, v_prio_2659_, v___f_2660_, v_x_2661_, v___f_2662_, v_x_2663_);
return v_res_2665_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__8(lean_object* v___f_2666_, lean_object* v_y_2667_, lean_object* v_prio_2668_, lean_object* v___f_2669_, lean_object* v_x_2670_, lean_object* v___f_2671_, lean_object* v_a_2672_, lean_object* v_x_2673_){
_start:
{
if (lean_obj_tag(v_x_2673_) == 0)
{
lean_object* v_a_2675_; lean_object* v___x_2677_; uint8_t v_isShared_2678_; uint8_t v_isSharedCheck_2683_; 
lean_dec_ref(v_a_2672_);
lean_dec_ref(v___f_2671_);
lean_dec_ref(v_x_2670_);
lean_dec_ref(v___f_2669_);
lean_dec(v_prio_2668_);
lean_dec_ref(v_y_2667_);
lean_dec_ref(v___f_2666_);
v_a_2675_ = lean_ctor_get(v_x_2673_, 0);
v_isSharedCheck_2683_ = !lean_is_exclusive(v_x_2673_);
if (v_isSharedCheck_2683_ == 0)
{
v___x_2677_ = v_x_2673_;
v_isShared_2678_ = v_isSharedCheck_2683_;
goto v_resetjp_2676_;
}
else
{
lean_inc(v_a_2675_);
lean_dec(v_x_2673_);
v___x_2677_ = lean_box(0);
v_isShared_2678_ = v_isSharedCheck_2683_;
goto v_resetjp_2676_;
}
v_resetjp_2676_:
{
lean_object* v___x_2680_; 
if (v_isShared_2678_ == 0)
{
v___x_2680_ = v___x_2677_;
goto v_reusejp_2679_;
}
else
{
lean_object* v_reuseFailAlloc_2682_; 
v_reuseFailAlloc_2682_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2682_, 0, v_a_2675_);
v___x_2680_ = v_reuseFailAlloc_2682_;
goto v_reusejp_2679_;
}
v_reusejp_2679_:
{
lean_object* v___x_2681_; 
v___x_2681_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2681_, 0, v___x_2680_);
return v___x_2681_;
}
}
}
else
{
lean_object* v_a_2684_; lean_object* v___x_2686_; uint8_t v_isShared_2687_; uint8_t v_isSharedCheck_2697_; 
v_a_2684_ = lean_ctor_get(v_x_2673_, 0);
v_isSharedCheck_2697_ = !lean_is_exclusive(v_x_2673_);
if (v_isSharedCheck_2697_ == 0)
{
v___x_2686_ = v_x_2673_;
v_isShared_2687_ = v_isSharedCheck_2697_;
goto v_resetjp_2685_;
}
else
{
lean_inc(v_a_2684_);
lean_dec(v_x_2673_);
v___x_2686_ = lean_box(0);
v_isShared_2687_ = v_isSharedCheck_2697_;
goto v_resetjp_2685_;
}
v_resetjp_2685_:
{
lean_object* v___f_2688_; lean_object* v___x_2689_; uint8_t v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2693_; 
v___f_2688_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__7___boxed), 9, 7);
lean_closure_set(v___f_2688_, 0, v_a_2684_);
lean_closure_set(v___f_2688_, 1, v___f_2666_);
lean_closure_set(v___f_2688_, 2, v_y_2667_);
lean_closure_set(v___f_2688_, 3, v_prio_2668_);
lean_closure_set(v___f_2688_, 4, v___f_2669_);
lean_closure_set(v___f_2688_, 5, v_x_2670_);
lean_closure_set(v___f_2688_, 6, v___f_2671_);
v___x_2689_ = lean_unsigned_to_nat(0u);
v___x_2690_ = 0;
v___x_2691_ = l_Std_CancellationContext_fork(v_a_2672_);
if (v_isShared_2687_ == 0)
{
lean_ctor_set(v___x_2686_, 0, v___x_2691_);
v___x_2693_ = v___x_2686_;
goto v_reusejp_2692_;
}
else
{
lean_object* v_reuseFailAlloc_2696_; 
v_reuseFailAlloc_2696_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2696_, 0, v___x_2691_);
v___x_2693_ = v_reuseFailAlloc_2696_;
goto v_reusejp_2692_;
}
v_reusejp_2692_:
{
lean_object* v___x_2694_; lean_object* v___x_2695_; 
v___x_2694_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2694_, 0, v___x_2693_);
v___x_2695_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2689_, v___x_2690_, v___x_2694_, v___f_2688_);
return v___x_2695_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__8___boxed(lean_object* v___f_2698_, lean_object* v_y_2699_, lean_object* v_prio_2700_, lean_object* v___f_2701_, lean_object* v_x_2702_, lean_object* v___f_2703_, lean_object* v_a_2704_, lean_object* v_x_2705_, lean_object* v___y_2706_){
_start:
{
lean_object* v_res_2707_; 
v_res_2707_ = l_Std_Async_ContextAsync_race___redArg___lam__8(v___f_2698_, v_y_2699_, v_prio_2700_, v___f_2701_, v_x_2702_, v___f_2703_, v_a_2704_, v_x_2705_);
return v_res_2707_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__9(lean_object* v___f_2708_, lean_object* v_y_2709_, lean_object* v_prio_2710_, lean_object* v___f_2711_, lean_object* v_x_2712_, lean_object* v___f_2713_, lean_object* v_x_2714_){
_start:
{
if (lean_obj_tag(v_x_2714_) == 0)
{
lean_object* v_a_2716_; lean_object* v___x_2718_; uint8_t v_isShared_2719_; uint8_t v_isSharedCheck_2724_; 
lean_dec_ref(v___f_2713_);
lean_dec_ref(v_x_2712_);
lean_dec_ref(v___f_2711_);
lean_dec(v_prio_2710_);
lean_dec_ref(v_y_2709_);
lean_dec_ref(v___f_2708_);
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
lean_object* v_a_2725_; lean_object* v___x_2727_; uint8_t v_isShared_2728_; uint8_t v_isSharedCheck_2738_; 
v_a_2725_ = lean_ctor_get(v_x_2714_, 0);
v_isSharedCheck_2738_ = !lean_is_exclusive(v_x_2714_);
if (v_isSharedCheck_2738_ == 0)
{
v___x_2727_ = v_x_2714_;
v_isShared_2728_ = v_isSharedCheck_2738_;
goto v_resetjp_2726_;
}
else
{
lean_inc(v_a_2725_);
lean_dec(v_x_2714_);
v___x_2727_ = lean_box(0);
v_isShared_2728_ = v_isSharedCheck_2738_;
goto v_resetjp_2726_;
}
v_resetjp_2726_:
{
lean_object* v___f_2729_; lean_object* v___x_2730_; uint8_t v___x_2731_; lean_object* v___x_2732_; lean_object* v___x_2734_; 
lean_inc(v_a_2725_);
v___f_2729_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__8___boxed), 9, 7);
lean_closure_set(v___f_2729_, 0, v___f_2708_);
lean_closure_set(v___f_2729_, 1, v_y_2709_);
lean_closure_set(v___f_2729_, 2, v_prio_2710_);
lean_closure_set(v___f_2729_, 3, v___f_2711_);
lean_closure_set(v___f_2729_, 4, v_x_2712_);
lean_closure_set(v___f_2729_, 5, v___f_2713_);
lean_closure_set(v___f_2729_, 6, v_a_2725_);
v___x_2730_ = lean_unsigned_to_nat(0u);
v___x_2731_ = 0;
v___x_2732_ = l_Std_CancellationContext_fork(v_a_2725_);
if (v_isShared_2728_ == 0)
{
lean_ctor_set(v___x_2727_, 0, v___x_2732_);
v___x_2734_ = v___x_2727_;
goto v_reusejp_2733_;
}
else
{
lean_object* v_reuseFailAlloc_2737_; 
v_reuseFailAlloc_2737_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2737_, 0, v___x_2732_);
v___x_2734_ = v_reuseFailAlloc_2737_;
goto v_reusejp_2733_;
}
v_reusejp_2733_:
{
lean_object* v___x_2735_; lean_object* v___x_2736_; 
v___x_2735_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2735_, 0, v___x_2734_);
v___x_2736_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2730_, v___x_2731_, v___x_2735_, v___f_2729_);
return v___x_2736_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___lam__9___boxed(lean_object* v___f_2739_, lean_object* v_y_2740_, lean_object* v_prio_2741_, lean_object* v___f_2742_, lean_object* v_x_2743_, lean_object* v___f_2744_, lean_object* v_x_2745_, lean_object* v___y_2746_){
_start:
{
lean_object* v_res_2747_; 
v_res_2747_ = l_Std_Async_ContextAsync_race___redArg___lam__9(v___f_2739_, v_y_2740_, v_prio_2741_, v___f_2742_, v_x_2743_, v___f_2744_, v_x_2745_);
return v_res_2747_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg(lean_object* v_x_2748_, lean_object* v_y_2749_, lean_object* v_prio_2750_, lean_object* v_a_2751_){
_start:
{
lean_object* v___f_2753_; lean_object* v___f_2754_; lean_object* v___f_2755_; lean_object* v___x_2756_; uint8_t v___x_2757_; lean_object* v___x_2758_; lean_object* v___x_2759_; lean_object* v___x_2760_; 
v___f_2753_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_2754_ = ((lean_object*)(l_Std_Async_ContextAsync_raceAll___redArg___closed__0));
v___f_2755_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__9___boxed), 8, 6);
lean_closure_set(v___f_2755_, 0, v___f_2754_);
lean_closure_set(v___f_2755_, 1, v_y_2749_);
lean_closure_set(v___f_2755_, 2, v_prio_2750_);
lean_closure_set(v___f_2755_, 3, v___f_2753_);
lean_closure_set(v___f_2755_, 4, v_x_2748_);
lean_closure_set(v___f_2755_, 5, v___f_2753_);
v___x_2756_ = lean_unsigned_to_nat(0u);
v___x_2757_ = 0;
lean_inc_ref(v_a_2751_);
v___x_2758_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2758_, 0, v_a_2751_);
v___x_2759_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2759_, 0, v___x_2758_);
v___x_2760_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2756_, v___x_2757_, v___x_2759_, v___f_2755_);
return v___x_2760_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___redArg___boxed(lean_object* v_x_2761_, lean_object* v_y_2762_, lean_object* v_prio_2763_, lean_object* v_a_2764_, lean_object* v_a_2765_){
_start:
{
lean_object* v_res_2766_; 
v_res_2766_ = l_Std_Async_ContextAsync_race___redArg(v_x_2761_, v_y_2762_, v_prio_2763_, v_a_2764_);
lean_dec_ref(v_a_2764_);
return v_res_2766_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race(lean_object* v_00_u03b1_2767_, lean_object* v_inst_2768_, lean_object* v_x_2769_, lean_object* v_y_2770_, lean_object* v_prio_2771_, lean_object* v_a_2772_){
_start:
{
lean_object* v___f_2774_; lean_object* v___f_2775_; lean_object* v___f_2776_; lean_object* v___x_2777_; uint8_t v___x_2778_; lean_object* v___x_2779_; lean_object* v___x_2780_; lean_object* v___x_2781_; 
v___f_2774_ = ((lean_object*)(l_Std_Async_ContextAsync_concurrently___redArg___closed__0));
v___f_2775_ = ((lean_object*)(l_Std_Async_ContextAsync_raceAll___redArg___closed__0));
v___f_2776_ = lean_alloc_closure((void*)(l_Std_Async_ContextAsync_race___redArg___lam__9___boxed), 8, 6);
lean_closure_set(v___f_2776_, 0, v___f_2775_);
lean_closure_set(v___f_2776_, 1, v_y_2770_);
lean_closure_set(v___f_2776_, 2, v_prio_2771_);
lean_closure_set(v___f_2776_, 3, v___f_2774_);
lean_closure_set(v___f_2776_, 4, v_x_2769_);
lean_closure_set(v___f_2776_, 5, v___f_2774_);
v___x_2777_ = lean_unsigned_to_nat(0u);
v___x_2778_ = 0;
lean_inc_ref(v_a_2772_);
v___x_2779_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2779_, 0, v_a_2772_);
v___x_2780_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2780_, 0, v___x_2779_);
v___x_2781_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2777_, v___x_2778_, v___x_2780_, v___f_2776_);
return v___x_2781_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ContextAsync_race___boxed(lean_object* v_00_u03b1_2782_, lean_object* v_inst_2783_, lean_object* v_x_2784_, lean_object* v_y_2785_, lean_object* v_prio_2786_, lean_object* v_a_2787_, lean_object* v_a_2788_){
_start:
{
lean_object* v_res_2789_; 
v_res_2789_ = l_Std_Async_ContextAsync_race(v_00_u03b1_2782_, v_inst_2783_, v_x_2784_, v_y_2785_, v_prio_2786_, v_a_2787_);
lean_dec_ref(v_a_2787_);
lean_dec(v_inst_2783_);
return v_res_2789_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Selector_cancelled(lean_object* v_a_2790_){
_start:
{
lean_object* v___f_2792_; lean_object* v___x_2793_; uint8_t v___x_2794_; lean_object* v___x_2795_; lean_object* v___x_2796_; lean_object* v___x_2797_; 
v___f_2792_ = ((lean_object*)(l_Std_Async_ContextAsync_doneSelector___closed__0));
v___x_2793_ = lean_unsigned_to_nat(0u);
v___x_2794_ = 0;
lean_inc_ref(v_a_2790_);
v___x_2795_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2795_, 0, v_a_2790_);
v___x_2796_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2796_, 0, v___x_2795_);
v___x_2797_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2793_, v___x_2794_, v___x_2796_, v___f_2792_);
return v___x_2797_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Selector_cancelled___boxed(lean_object* v_a_2798_, lean_object* v_a_2799_){
_start:
{
lean_object* v_res_2800_; 
v_res_2800_ = l_Std_Async_Selector_cancelled(v_a_2798_);
lean_dec_ref(v_a_2798_);
return v_res_2800_;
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
