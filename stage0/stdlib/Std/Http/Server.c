// Lean compiler output
// Module: Std.Http.Server
// Imports: public import Std.Async public import Std.Async.TCP public import Std.Sync.CancellationToken public import Std.Sync.Semaphore public import Std.Http.Server.Config public import Std.Http.Server.Handler public import Std.Http.Server.Connection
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
lean_object* l_Std_Semaphore_release(lean_object*);
lean_object* l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Except_map___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_task_map(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_IO_Error_isCanceled(lean_object*);
lean_object* l_Std_CancellationContext_cancel(lean_object*, lean_object*);
lean_object* lean_uv_tcp_nodelay(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Std_CancellationToken_cancel(lean_object*, lean_object*);
uint8_t l_Std_CancellationToken_isCancelled(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
extern lean_object* l_Std_Async_ContextAsync_instMonad;
lean_object* l_Std_Async_ContextAsync_instMonadLiftBaseIO___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadLiftT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_instMonadLiftTOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Async_ContextAsync_instMonadFinally___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_bind___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Mutex_atomically___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Http_Server_serveConnection___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Async_BaseAsync_toRawBaseIO___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_as_task(lean_object*, lean_object*);
lean_object* l_Std_CancellationContext_fork(lean_object*);
extern lean_object* l_Std_Http_Extensions_empty;
lean_object* l_Std_Http_Extensions_compareName___boxed(lean_object*, lean_object*);
lean_object* l___private_Init_Dynamic_0__Dynamic_typeNameImpl(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_uv_tcp_getpeername(lean_object*);
lean_object* l_Std_Async_TCP_Socket_Server_acceptSelector(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Std_Async_Selectable_one___redArg(lean_object*);
lean_object* l_IO_Promise_result_x21___redArg(lean_object*);
lean_object* l_Std_Semaphore_acquire(lean_object*);
lean_object* l_Std_Async_EAsync_forInCursorSync___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Std_CancellationContext_new();
lean_object* l_Std_Mutex_new___redArg(lean_object*);
lean_object* l_Std_CancellationToken_new();
lean_object* l_Std_Semaphore_new(lean_object*);
lean_object* lean_uv_tcp_getsockname(lean_object*);
lean_object* lean_uv_tcp_listen(lean_object*, uint32_t);
lean_object* lean_uv_tcp_bind(lean_object*, lean_object*);
lean_object* l_Std_CancellationToken_selector(lean_object*);
extern lean_object* l_Std_Http_instTransportClient;
extern lean_object* l_Std_Http_Server_instImpl_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8_;
lean_object* lean_uv_tcp_new();
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Std_CancellationToken_wait(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Http_Server_new(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_new___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_shutdown(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_shutdown___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_waitShutdown___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_waitShutdown___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Server_waitShutdown___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Server_waitShutdown___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Server_waitShutdown___closed__0 = (const lean_object*)&l_Std_Http_Server_waitShutdown___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_Server_waitShutdown(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_waitShutdown___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_waitShutdownSelector(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_shutdownAndWait___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_shutdownAndWait___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_shutdownAndWait(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_shutdownAndWait___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__0___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__0___closed__0_value)}};
static const lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__0___closed__1 = (const lean_object*)&l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__8(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__0 = (const lean_object*)&l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__0_value;
static const lean_closure_object l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__1 = (const lean_object*)&l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__1_value;
static const lean_closure_object l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__5___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__2 = (const lean_object*)&l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__2_value;
static const lean_closure_object l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_instMonadLiftBaseIO___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__3 = (const lean_object*)&l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__3_value;
static const lean_closure_object l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftT___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__4 = (const lean_object*)&l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__4_value;
static const lean_closure_object l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__4_value),((lean_object*)&l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__3_value)} };
static const lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__5 = (const lean_object*)&l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__5_value;
static const lean_closure_object l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ContextAsync_instMonadFinally___lam__1___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__6 = (const lean_object*)&l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__6_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Http_Server_serve___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__1___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_Server_serve___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Http_Server_serve___redArg___lam__2___closed__0 = (const lean_object*)&l_Std_Http_Server_serve___redArg___lam__2___closed__0_value;
static const lean_ctor_object l_Std_Http_Server_serve___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Server_serve___redArg___lam__2___closed__0_value)}};
static const lean_object* l_Std_Http_Server_serve___redArg___lam__2___closed__1 = (const lean_object*)&l_Std_Http_Server_serve___redArg___lam__2___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__2(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__3(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__3___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__7(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__7___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__4(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__12(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__11(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__14(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__14___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__15(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__16(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__17(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__17___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__18(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__19(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__19___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__20(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Std_Http_Server_serve___redArg___lam__22___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Server_serve___redArg___lam__22___closed__0;
static lean_once_cell_t l_Std_Http_Server_serve___redArg___lam__22___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Server_serve___redArg___lam__22___closed__1;
static const lean_closure_object l_Std_Http_Server_serve___redArg___lam__22___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Extensions_compareName___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Server_serve___redArg___lam__22___closed__2 = (const lean_object*)&l_Std_Http_Server_serve___redArg___lam__22___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__22(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__22___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__21(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__21___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__23(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__24(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__24___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__25(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__27(uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__26(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__26___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__28(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__28___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__29(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__29___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Server_serve___redArg___lam__30___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Server_serve___redArg___lam__10, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Std_Http_Server_serve___redArg___lam__30___closed__0 = (const lean_object*)&l_Std_Http_Server_serve___redArg___lam__30___closed__0_value;
static const lean_closure_object l_Std_Http_Server_serve___redArg___lam__30___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Server_serve___redArg___lam__6___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Std_Http_Server_serve___redArg___lam__30___closed__1 = (const lean_object*)&l_Std_Http_Server_serve___redArg___lam__30___closed__1_value;
static const lean_closure_object l_Std_Http_Server_serve___redArg___lam__30___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Server_serve___redArg___lam__8___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Std_Http_Server_serve___redArg___lam__30___closed__2 = (const lean_object*)&l_Std_Http_Server_serve___redArg___lam__30___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__30(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__30___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__31(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__31___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__32(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__32___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__33(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__33___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__34(lean_object*, lean_object*, uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__34___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__35(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint32_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__35___boxed(lean_object**);
static const lean_closure_object l_Std_Http_Server_serve___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Server_serve___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Server_serve___redArg___closed__0 = (const lean_object*)&l_Std_Http_Server_serve___redArg___closed__0_value;
static const lean_closure_object l_Std_Http_Server_serve___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Server_serve___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Server_serve___redArg___closed__1 = (const lean_object*)&l_Std_Http_Server_serve___redArg___closed__1_value;
static const lean_closure_object l_Std_Http_Server_serve___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Server_serve___redArg___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Server_serve___redArg___closed__2 = (const lean_object*)&l_Std_Http_Server_serve___redArg___closed__2_value;
static const lean_closure_object l_Std_Http_Server_serve___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Server_serve___redArg___lam__3___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Server_serve___redArg___closed__3 = (const lean_object*)&l_Std_Http_Server_serve___redArg___closed__3_value;
static const lean_closure_object l_Std_Http_Server_serve___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Server_serve___redArg___lam__7___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Server_serve___redArg___closed__4 = (const lean_object*)&l_Std_Http_Server_serve___redArg___closed__4_value;
static const lean_closure_object l_Std_Http_Server_serve___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Server_serve___redArg___lam__4___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Server_serve___redArg___closed__5 = (const lean_object*)&l_Std_Http_Server_serve___redArg___closed__5_value;
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Http_Server_new(lean_object* v_config_1_, lean_object* v_localAddr_2_){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; lean_object* v_connectionLimit_8_; lean_object* v_maxConnections_12_; uint8_t v___x_13_; 
v___x_4_ = l_Std_CancellationContext_new();
v___x_5_ = lean_unsigned_to_nat(0u);
v___x_6_ = l_Std_Mutex_new___redArg(v___x_5_);
v_maxConnections_12_ = lean_ctor_get(v_config_1_, 0);
v___x_13_ = lean_nat_dec_eq(v_maxConnections_12_, v___x_5_);
if (v___x_13_ == 0)
{
lean_object* v___x_14_; lean_object* v___x_15_; 
lean_inc(v_maxConnections_12_);
v___x_14_ = l_Std_Semaphore_new(v_maxConnections_12_);
v___x_15_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_15_, 0, v___x_14_);
v_connectionLimit_8_ = v___x_15_;
goto v___jp_7_;
}
else
{
lean_object* v___x_16_; 
v___x_16_ = lean_box(0);
v_connectionLimit_8_ = v___x_16_;
goto v___jp_7_;
}
v___jp_7_:
{
lean_object* v___x_9_; lean_object* v___x_10_; uint8_t v_tag_11_; 
v___x_9_ = l_Std_CancellationToken_new();
v___x_10_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_10_, 0, v___x_4_);
lean_ctor_set(v___x_10_, 1, v___x_6_);
lean_ctor_set(v___x_10_, 2, v_connectionLimit_8_);
lean_ctor_set(v___x_10_, 3, v___x_9_);
lean_ctor_set(v___x_10_, 4, v_config_1_);
lean_ctor_set(v___x_10_, 5, v_localAddr_2_);
v_tag_11_ = 0;
struct lean_results_1 _res = {v___x_10_, v_tag_11_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_new___boxed(lean_object* v_config_17_, lean_object* v_localAddr_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Std_Http_Server_new(v_config_17_, v_localAddr_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
return v_res_20_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_shutdown(lean_object* v_s_21_){
_start:
{
lean_object* v_context_23_; lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; 
v_context_23_ = lean_ctor_get(v_s_21_, 0);
lean_inc_ref(v_context_23_);
lean_dec_ref(v_s_21_);
v___x_24_ = lean_box(1);
v___x_25_ = l_Std_CancellationContext_cancel(v_context_23_, v___x_24_);
v___x_26_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_26_, 0, v___x_25_);
v___x_27_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_27_, 0, v___x_26_);
return v___x_27_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_shutdown___boxed(lean_object* v_s_28_, lean_object* v_a_29_){
_start:
{
lean_object* v_res_30_; 
v_res_30_ = l_Std_Http_Server_shutdown(v_s_28_);
return v_res_30_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_waitShutdown___lam__0(lean_object* v_x_31_){
_start:
{
if (lean_ptr_tag(v_x_31_) == 0)
{
lean_object* v_a_33_; lean_object* v___x_35_; uint8_t v_isShared_36_; uint8_t v_isSharedCheck_41_; 
v_a_33_ = lean_ctor_get(v_x_31_, 0);
v_isSharedCheck_41_ = !lean_is_exclusive(v_x_31_);
if (v_isSharedCheck_41_ == 0)
{
v___x_35_ = v_x_31_;
v_isShared_36_ = v_isSharedCheck_41_;
goto v_resetjp_34_;
}
else
{
lean_inc(v_a_33_);
lean_dec(v_x_31_);
v___x_35_ = lean_box(0);
v_isShared_36_ = v_isSharedCheck_41_;
goto v_resetjp_34_;
}
v_resetjp_34_:
{
lean_object* v___x_38_; 
if (v_isShared_36_ == 0)
{
v___x_38_ = v___x_35_;
goto v_reusejp_37_;
}
else
{
lean_object* v_reuseFailAlloc_40_; 
v_reuseFailAlloc_40_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_40_, 0, v_a_33_);
v___x_38_ = v_reuseFailAlloc_40_;
goto v_reusejp_37_;
}
v_reusejp_37_:
{
lean_object* v___x_39_; 
v___x_39_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_39_, 0, v___x_38_);
return v___x_39_;
}
}
}
else
{
lean_object* v_a_42_; lean_object* v___x_43_; 
v_a_42_ = lean_ctor_get(v_x_31_, 0);
lean_inc(v_a_42_);
lean_dec_ref_known(v_x_31_, 1);
v___x_43_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_43_, 0, v_a_42_);
return v___x_43_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_waitShutdown___lam__0___boxed(lean_object* v_x_44_, lean_object* v___y_45_){
_start:
{
lean_object* v_res_46_; 
v_res_46_ = l_Std_Http_Server_waitShutdown___lam__0(v_x_44_);
return v_res_46_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_waitShutdown(lean_object* v_s_48_){
_start:
{
lean_object* v_shutdownDone_50_; lean_object* v___f_51_; lean_object* v___x_52_; uint8_t v___x_53_; lean_object* v_val_55_; lean_object* v___y_58_; uint8_t v___y_59_; 
v_shutdownDone_50_ = lean_ctor_get(v_s_48_, 3);
lean_inc_ref(v_shutdownDone_50_);
lean_dec_ref(v_s_48_);
v___f_51_ = ((lean_object*)(l_Std_Http_Server_waitShutdown___closed__0));
v___x_52_ = lean_unsigned_to_nat(0u);
v___x_53_ = 0;
{
struct lean_results_1 _res = l_Std_CancellationToken_wait(v_shutdownDone_50_);
v___y_58_ = _res.v0;
v___y_59_ = _res.v1;
}
if (v___y_59_ == 0)
{
lean_object* v___x_60_; 
v___x_60_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_60_, 0, v___y_58_);
v_val_55_ = v___x_60_;
goto v___jp_54_;
}
else
{
lean_object* v___x_61_; 
v___x_61_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_61_, 0, v___y_58_);
v_val_55_ = v___x_61_;
goto v___jp_54_;
}
v___jp_54_:
{
lean_object* v___x_56_; lean_object* v___x_57_; 
v___x_56_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_56_, 0, v_val_55_);
v___x_57_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_52_, v___x_53_, v___x_56_, v___f_51_);
return v___x_57_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_waitShutdown___boxed(lean_object* v_s_62_, lean_object* v_a_63_){
_start:
{
lean_object* v_res_64_; 
v_res_64_ = l_Std_Http_Server_waitShutdown(v_s_62_);
return v_res_64_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_waitShutdownSelector(lean_object* v_s_65_){
_start:
{
lean_object* v_shutdownDone_66_; lean_object* v___x_67_; 
v_shutdownDone_66_ = lean_ctor_get(v_s_65_, 3);
lean_inc_ref(v_shutdownDone_66_);
lean_dec_ref(v_s_65_);
v___x_67_ = l_Std_CancellationToken_selector(v_shutdownDone_66_);
return v___x_67_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_shutdownAndWait___lam__1(lean_object* v___f_68_, lean_object* v_shutdownDone_69_, lean_object* v_x_70_){
_start:
{
if (lean_ptr_tag(v_x_70_) == 0)
{
lean_object* v___x_72_; 
lean_dec_ref(v_shutdownDone_69_);
lean_dec_ref(v___f_68_);
v___x_72_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_72_, 0, v_x_70_);
return v___x_72_;
}
else
{
lean_object* v___x_74_; uint8_t v_isShared_75_; uint8_t v_isSharedCheck_90_; 
v_isSharedCheck_90_ = !lean_is_exclusive(v_x_70_);
if (v_isSharedCheck_90_ == 0)
{
lean_object* v_unused_91_; 
v_unused_91_ = lean_ctor_get(v_x_70_, 0);
lean_dec(v_unused_91_);
v___x_74_ = v_x_70_;
v_isShared_75_ = v_isSharedCheck_90_;
goto v_resetjp_73_;
}
else
{
lean_dec(v_x_70_);
v___x_74_ = lean_box(0);
v_isShared_75_ = v_isSharedCheck_90_;
goto v_resetjp_73_;
}
v_resetjp_73_:
{
lean_object* v___x_76_; uint8_t v___x_77_; lean_object* v_val_79_; lean_object* v___y_82_; uint8_t v___y_83_; 
v___x_76_ = lean_unsigned_to_nat(0u);
v___x_77_ = 0;
{
struct lean_results_1 _res = l_Std_CancellationToken_wait(v_shutdownDone_69_);
v___y_82_ = _res.v0;
v___y_83_ = _res.v1;
}
if (v___y_83_ == 0)
{
lean_object* v___x_85_; 
if (v_isShared_75_ == 0)
{
lean_ctor_set(v___x_74_, 0, v___y_82_);
v___x_85_ = v___x_74_;
goto v_reusejp_84_;
}
else
{
lean_object* v_reuseFailAlloc_86_; 
v_reuseFailAlloc_86_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_86_, 0, v___y_82_);
v___x_85_ = v_reuseFailAlloc_86_;
goto v_reusejp_84_;
}
v_reusejp_84_:
{
v_val_79_ = v___x_85_;
goto v___jp_78_;
}
}
else
{
lean_object* v___x_88_; 
if (v_isShared_75_ == 0)
{
lean_ctor_set_tag(v___x_74_, 0);
lean_ctor_set(v___x_74_, 0, v___y_82_);
v___x_88_ = v___x_74_;
goto v_reusejp_87_;
}
else
{
lean_object* v_reuseFailAlloc_89_; 
v_reuseFailAlloc_89_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_89_, 0, v___y_82_);
v___x_88_ = v_reuseFailAlloc_89_;
goto v_reusejp_87_;
}
v_reusejp_87_:
{
v_val_79_ = v___x_88_;
goto v___jp_78_;
}
}
v___jp_78_:
{
lean_object* v___x_80_; lean_object* v___x_81_; 
v___x_80_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_80_, 0, v_val_79_);
v___x_81_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_76_, v___x_77_, v___x_80_, v___f_68_);
return v___x_81_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_shutdownAndWait___lam__1___boxed(lean_object* v___f_92_, lean_object* v_shutdownDone_93_, lean_object* v_x_94_, lean_object* v___y_95_){
_start:
{
lean_object* v_res_96_; 
v_res_96_ = l_Std_Http_Server_shutdownAndWait___lam__1(v___f_92_, v_shutdownDone_93_, v_x_94_);
return v_res_96_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_shutdownAndWait(lean_object* v_s_97_){
_start:
{
lean_object* v_context_99_; lean_object* v_shutdownDone_100_; lean_object* v___f_101_; lean_object* v___f_102_; lean_object* v___x_103_; lean_object* v___x_104_; uint8_t v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; 
v_context_99_ = lean_ctor_get(v_s_97_, 0);
lean_inc_ref(v_context_99_);
v_shutdownDone_100_ = lean_ctor_get(v_s_97_, 3);
lean_inc_ref(v_shutdownDone_100_);
lean_dec_ref(v_s_97_);
v___f_101_ = ((lean_object*)(l_Std_Http_Server_waitShutdown___closed__0));
v___f_102_ = lean_alloc_closure((void*)(l_Std_Http_Server_shutdownAndWait___lam__1___boxed), 4, 2);
lean_closure_set(v___f_102_, 0, v___f_101_);
lean_closure_set(v___f_102_, 1, v_shutdownDone_100_);
v___x_103_ = lean_box(1);
v___x_104_ = lean_unsigned_to_nat(0u);
v___x_105_ = 0;
v___x_106_ = l_Std_CancellationContext_cancel(v_context_99_, v___x_103_);
v___x_107_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_107_, 0, v___x_106_);
v___x_108_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_108_, 0, v___x_107_);
v___x_109_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_104_, v___x_105_, v___x_108_, v___f_102_);
return v___x_109_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_shutdownAndWait___boxed(lean_object* v_s_110_, lean_object* v_a_111_){
_start:
{
lean_object* v_res_112_; 
v_res_112_ = l_Std_Http_Server_shutdownAndWait(v_s_110_);
return v_res_112_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__0(lean_object* v___y_117_, lean_object* v___y_118_){
_start:
{
lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; 
v___x_120_ = lean_st_ref_take(v___y_117_);
v___x_121_ = lean_unsigned_to_nat(1u);
v___x_122_ = lean_nat_add(v___x_120_, v___x_121_);
lean_dec(v___x_120_);
v___x_123_ = lean_st_ref_put(v___y_117_, v___x_122_);
v___x_124_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__0___closed__1));
return v___x_124_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__0___boxed(lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_){
_start:
{
lean_object* v_res_128_; 
v_res_128_ = l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__0(v___y_125_, v___y_126_);
lean_dec_ref(v___y_126_);
lean_dec(v___y_125_);
return v_res_128_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__1(lean_object* v_x_129_){
_start:
{
lean_object* v_fst_130_; 
v_fst_130_ = lean_ctor_get(v_x_129_, 0);
lean_inc(v_fst_130_);
return v_fst_130_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__1___boxed(lean_object* v_x_131_){
_start:
{
lean_object* v_res_132_; 
v_res_132_ = l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__1(v_x_131_);
lean_dec_ref(v_x_131_);
return v_res_132_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__2(lean_object* v_a_133_, lean_object* v_shutdownDone_134_, lean_object* v_x_135_){
_start:
{
if (lean_ptr_tag(v_x_135_) == 0)
{
lean_object* v_a_139_; lean_object* v___x_141_; uint8_t v_isShared_142_; uint8_t v_isSharedCheck_147_; 
lean_dec_ref(v_shutdownDone_134_);
v_a_139_ = lean_ctor_get(v_x_135_, 0);
v_isSharedCheck_147_ = !lean_is_exclusive(v_x_135_);
if (v_isSharedCheck_147_ == 0)
{
v___x_141_ = v_x_135_;
v_isShared_142_ = v_isSharedCheck_147_;
goto v_resetjp_140_;
}
else
{
lean_inc(v_a_139_);
lean_dec(v_x_135_);
v___x_141_ = lean_box(0);
v_isShared_142_ = v_isSharedCheck_147_;
goto v_resetjp_140_;
}
v_resetjp_140_:
{
lean_object* v___x_144_; 
if (v_isShared_142_ == 0)
{
v___x_144_ = v___x_141_;
goto v_reusejp_143_;
}
else
{
lean_object* v_reuseFailAlloc_146_; 
v_reuseFailAlloc_146_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_146_, 0, v_a_139_);
v___x_144_ = v_reuseFailAlloc_146_;
goto v_reusejp_143_;
}
v_reusejp_143_:
{
lean_object* v___x_145_; 
v___x_145_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_145_, 0, v___x_144_);
return v___x_145_;
}
}
}
else
{
lean_object* v_a_148_; lean_object* v___x_150_; uint8_t v_isShared_151_; uint8_t v_isSharedCheck_161_; 
v_a_148_ = lean_ctor_get(v_x_135_, 0);
v_isSharedCheck_161_ = !lean_is_exclusive(v_x_135_);
if (v_isSharedCheck_161_ == 0)
{
v___x_150_ = v_x_135_;
v_isShared_151_ = v_isSharedCheck_161_;
goto v_resetjp_149_;
}
else
{
lean_inc(v_a_148_);
lean_dec(v_x_135_);
v___x_150_ = lean_box(0);
v_isShared_151_ = v_isSharedCheck_161_;
goto v_resetjp_149_;
}
v_resetjp_149_:
{
lean_object* v___x_152_; uint8_t v___x_153_; 
v___x_152_ = lean_unsigned_to_nat(0u);
v___x_153_ = lean_nat_dec_eq(v_a_133_, v___x_152_);
if (v___x_153_ == 0)
{
lean_del_object(v___x_150_);
lean_dec(v_a_148_);
lean_dec_ref(v_shutdownDone_134_);
goto v___jp_137_;
}
else
{
uint8_t v___x_154_; 
v___x_154_ = lean_unbox(v_a_148_);
lean_dec(v_a_148_);
if (v___x_154_ == 0)
{
lean_del_object(v___x_150_);
lean_dec_ref(v_shutdownDone_134_);
goto v___jp_137_;
}
else
{
lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_158_; 
v___x_155_ = lean_box(1);
v___x_156_ = l_Std_CancellationToken_cancel(v_shutdownDone_134_, v___x_155_);
if (v_isShared_151_ == 0)
{
lean_ctor_set(v___x_150_, 0, v___x_156_);
v___x_158_ = v___x_150_;
goto v_reusejp_157_;
}
else
{
lean_object* v_reuseFailAlloc_160_; 
v_reuseFailAlloc_160_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_160_, 0, v___x_156_);
v___x_158_ = v_reuseFailAlloc_160_;
goto v_reusejp_157_;
}
v_reusejp_157_:
{
lean_object* v___x_159_; 
v___x_159_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_159_, 0, v___x_158_);
return v___x_159_;
}
}
}
}
}
v___jp_137_:
{
lean_object* v___x_138_; 
v___x_138_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__0___closed__1));
return v___x_138_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__2___boxed(lean_object* v_a_162_, lean_object* v_shutdownDone_163_, lean_object* v_x_164_, lean_object* v___y_165_){
_start:
{
lean_object* v_res_166_; 
v_res_166_ = l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__2(v_a_162_, v_shutdownDone_163_, v_x_164_);
lean_dec(v_a_162_);
return v_res_166_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__3(lean_object* v_context_167_, lean_object* v_shutdownDone_168_, lean_object* v_x_169_){
_start:
{
if (lean_ptr_tag(v_x_169_) == 0)
{
lean_object* v_a_171_; lean_object* v___x_173_; uint8_t v_isShared_174_; uint8_t v_isSharedCheck_179_; 
lean_dec_ref(v_shutdownDone_168_);
lean_dec_ref(v_context_167_);
v_a_171_ = lean_ctor_get(v_x_169_, 0);
v_isSharedCheck_179_ = !lean_is_exclusive(v_x_169_);
if (v_isSharedCheck_179_ == 0)
{
v___x_173_ = v_x_169_;
v_isShared_174_ = v_isSharedCheck_179_;
goto v_resetjp_172_;
}
else
{
lean_inc(v_a_171_);
lean_dec(v_x_169_);
v___x_173_ = lean_box(0);
v_isShared_174_ = v_isSharedCheck_179_;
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
lean_object* v_reuseFailAlloc_178_; 
v_reuseFailAlloc_178_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_178_, 0, v_a_171_);
v___x_176_ = v_reuseFailAlloc_178_;
goto v_reusejp_175_;
}
v_reusejp_175_:
{
lean_object* v___x_177_; 
v___x_177_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_177_, 0, v___x_176_);
return v___x_177_;
}
}
}
else
{
lean_object* v_a_180_; lean_object* v___x_182_; uint8_t v_isShared_183_; uint8_t v_isSharedCheck_195_; 
v_a_180_ = lean_ctor_get(v_x_169_, 0);
v_isSharedCheck_195_ = !lean_is_exclusive(v_x_169_);
if (v_isSharedCheck_195_ == 0)
{
v___x_182_ = v_x_169_;
v_isShared_183_ = v_isSharedCheck_195_;
goto v_resetjp_181_;
}
else
{
lean_inc(v_a_180_);
lean_dec(v_x_169_);
v___x_182_ = lean_box(0);
v_isShared_183_ = v_isSharedCheck_195_;
goto v_resetjp_181_;
}
v_resetjp_181_:
{
lean_object* v_token_184_; lean_object* v___f_185_; lean_object* v___x_186_; uint8_t v___x_187_; uint8_t v___x_188_; lean_object* v___x_189_; lean_object* v___x_191_; 
v_token_184_ = lean_ctor_get(v_context_167_, 1);
lean_inc_ref(v_token_184_);
lean_dec_ref(v_context_167_);
v___f_185_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_185_, 0, v_a_180_);
lean_closure_set(v___f_185_, 1, v_shutdownDone_168_);
v___x_186_ = lean_unsigned_to_nat(0u);
v___x_187_ = 0;
v___x_188_ = l_Std_CancellationToken_isCancelled(v_token_184_);
v___x_189_ = lean_box(v___x_188_);
if (v_isShared_183_ == 0)
{
lean_ctor_set(v___x_182_, 0, v___x_189_);
v___x_191_ = v___x_182_;
goto v_reusejp_190_;
}
else
{
lean_object* v_reuseFailAlloc_194_; 
v_reuseFailAlloc_194_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_194_, 0, v___x_189_);
v___x_191_ = v_reuseFailAlloc_194_;
goto v_reusejp_190_;
}
v_reusejp_190_:
{
lean_object* v___x_192_; lean_object* v___x_193_; 
v___x_192_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_192_, 0, v___x_191_);
v___x_193_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_186_, v___x_187_, v___x_192_, v___f_185_);
return v___x_193_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__3___boxed(lean_object* v_context_196_, lean_object* v_shutdownDone_197_, lean_object* v_x_198_, lean_object* v___y_199_){
_start:
{
lean_object* v_res_200_; 
v_res_200_ = l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__3(v_context_196_, v_shutdownDone_197_, v_x_198_);
return v_res_200_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__4(lean_object* v___f_201_, lean_object* v_____r_202_, lean_object* v___y_203_, lean_object* v___y_204_){
_start:
{
lean_object* v___x_206_; uint8_t v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; 
v___x_206_ = lean_unsigned_to_nat(0u);
v___x_207_ = 0;
v___x_208_ = lean_st_ref_get(v___y_203_);
v___x_209_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_209_, 0, v___x_208_);
v___x_210_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_210_, 0, v___x_209_);
v___x_211_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_206_, v___x_207_, v___x_210_, v___f_201_);
return v___x_211_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__4___boxed(lean_object* v___f_212_, lean_object* v_____r_213_, lean_object* v___y_214_, lean_object* v___y_215_, lean_object* v___y_216_){
_start:
{
lean_object* v_res_217_; 
v_res_217_ = l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__4(v___f_212_, v_____r_213_, v___y_214_, v___y_215_);
lean_dec_ref(v___y_215_);
lean_dec(v___y_214_);
return v_res_217_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__5(lean_object* v___y_218_, lean_object* v___y_219_){
_start:
{
lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; 
v___x_221_ = lean_st_ref_take(v___y_218_);
v___x_222_ = lean_unsigned_to_nat(1u);
v___x_223_ = lean_nat_sub(v___x_221_, v___x_222_);
lean_dec(v___x_221_);
v___x_224_ = lean_st_ref_put(v___y_218_, v___x_223_);
v___x_225_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__0___closed__1));
return v___x_225_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__5___boxed(lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_){
_start:
{
lean_object* v_res_229_; 
v_res_229_ = l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__5(v___y_226_, v___y_227_);
lean_dec_ref(v___y_227_);
lean_dec(v___y_226_);
return v_res_229_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__6(lean_object* v___x_230_, lean_object* v___f_231_, lean_object* v___f_232_, lean_object* v___f_233_, lean_object* v___f_234_, lean_object* v_activeConnections_235_, lean_object* v_____r_236_, lean_object* v___y_237_){
_start:
{
lean_object* v___x_239_; lean_object* v___x_1817__overap_240_; lean_object* v___x_241_; 
lean_inc_ref(v___x_230_);
v___x_239_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_239_, 0, lean_box(0));
lean_closure_set(v___x_239_, 1, lean_box(0));
lean_closure_set(v___x_239_, 2, v___x_230_);
lean_closure_set(v___x_239_, 3, lean_box(0));
lean_closure_set(v___x_239_, 4, lean_box(0));
lean_closure_set(v___x_239_, 5, v___f_231_);
lean_closure_set(v___x_239_, 6, v___f_232_);
v___x_1817__overap_240_ = l_Std_Mutex_atomically___redArg(v___x_230_, v___f_233_, v___f_234_, v_activeConnections_235_, v___x_239_);
lean_inc_ref(v___y_237_);
v___x_241_ = lean_apply_2(v___x_1817__overap_240_, v___y_237_, lean_box(0));
return v___x_241_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__6___boxed(lean_object* v___x_242_, lean_object* v___f_243_, lean_object* v___f_244_, lean_object* v___f_245_, lean_object* v___f_246_, lean_object* v_activeConnections_247_, lean_object* v_____r_248_, lean_object* v___y_249_, lean_object* v___y_250_){
_start:
{
lean_object* v_res_251_; 
v_res_251_ = l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__6(v___x_242_, v___f_243_, v___f_244_, v___f_245_, v___f_246_, v_activeConnections_247_, v_____r_248_, v___y_249_);
lean_dec_ref(v___y_249_);
return v_res_251_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__7(lean_object* v___f_252_, lean_object* v_a_253_, lean_object* v_x_254_){
_start:
{
if (lean_ptr_tag(v_x_254_) == 0)
{
lean_object* v___x_256_; 
lean_dec_ref(v___f_252_);
v___x_256_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_256_, 0, v_x_254_);
return v___x_256_;
}
else
{
lean_object* v_a_257_; lean_object* v___x_258_; 
v_a_257_ = lean_ctor_get(v_x_254_, 0);
lean_inc(v_a_257_);
lean_dec_ref_known(v_x_254_, 1);
lean_inc_ref(v_a_253_);
v___x_258_ = lean_apply_3(v___f_252_, v_a_257_, v_a_253_, lean_box(0));
return v___x_258_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__7___boxed(lean_object* v___f_259_, lean_object* v_a_260_, lean_object* v_x_261_, lean_object* v___y_262_){
_start:
{
lean_object* v_res_263_; 
v_res_263_ = l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__7(v___f_259_, v_a_260_, v_x_261_);
lean_dec_ref(v_a_260_);
return v_res_263_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__8(uint8_t v_releaseConnectionPermit_264_, lean_object* v___f_265_, lean_object* v_a_266_, lean_object* v_connectionLimit_267_, lean_object* v___f_268_, lean_object* v_opt_269_){
_start:
{
if (v_releaseConnectionPermit_264_ == 0)
{
lean_object* v___x_271_; lean_object* v___x_272_; 
lean_dec_ref(v___f_268_);
lean_dec(v_connectionLimit_267_);
v___x_271_ = lean_box(0);
lean_inc_ref(v_a_266_);
v___x_272_ = lean_apply_3(v___f_265_, v___x_271_, v_a_266_, lean_box(0));
return v___x_272_;
}
else
{
if (lean_obj_tag(v_connectionLimit_267_) == 1)
{
lean_object* v_val_273_; lean_object* v___x_275_; uint8_t v_isShared_276_; uint8_t v_isSharedCheck_285_; 
lean_dec_ref(v___f_265_);
v_val_273_ = lean_ctor_get(v_connectionLimit_267_, 0);
v_isSharedCheck_285_ = !lean_is_exclusive(v_connectionLimit_267_);
if (v_isSharedCheck_285_ == 0)
{
v___x_275_ = v_connectionLimit_267_;
v_isShared_276_ = v_isSharedCheck_285_;
goto v_resetjp_274_;
}
else
{
lean_inc(v_val_273_);
lean_dec(v_connectionLimit_267_);
v___x_275_ = lean_box(0);
v_isShared_276_ = v_isSharedCheck_285_;
goto v_resetjp_274_;
}
v_resetjp_274_:
{
lean_object* v___x_277_; uint8_t v___x_278_; lean_object* v___x_279_; lean_object* v___x_281_; 
v___x_277_ = lean_unsigned_to_nat(0u);
v___x_278_ = 0;
v___x_279_ = l_Std_Semaphore_release(v_val_273_);
if (v_isShared_276_ == 0)
{
lean_ctor_set(v___x_275_, 0, v___x_279_);
v___x_281_ = v___x_275_;
goto v_reusejp_280_;
}
else
{
lean_object* v_reuseFailAlloc_284_; 
v_reuseFailAlloc_284_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_284_, 0, v___x_279_);
v___x_281_ = v_reuseFailAlloc_284_;
goto v_reusejp_280_;
}
v_reusejp_280_:
{
lean_object* v___x_282_; lean_object* v___x_283_; 
v___x_282_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_282_, 0, v___x_281_);
v___x_283_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_277_, v___x_278_, v___x_282_, v___f_268_);
return v___x_283_;
}
}
}
else
{
lean_object* v___x_286_; lean_object* v___x_287_; 
lean_dec_ref(v___f_268_);
lean_dec(v_connectionLimit_267_);
v___x_286_ = lean_box(0);
lean_inc_ref(v_a_266_);
v___x_287_ = lean_apply_3(v___f_265_, v___x_286_, v_a_266_, lean_box(0));
return v___x_287_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__8___boxed(lean_object* v_releaseConnectionPermit_288_, lean_object* v___f_289_, lean_object* v_a_290_, lean_object* v_connectionLimit_291_, lean_object* v___f_292_, lean_object* v_opt_293_, lean_object* v___y_294_){
_start:
{
uint8_t v_releaseConnectionPermit_boxed_295_; lean_object* v_res_296_; 
v_releaseConnectionPermit_boxed_295_ = lean_unbox(v_releaseConnectionPermit_288_);
v_res_296_ = l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__8(v_releaseConnectionPermit_boxed_295_, v___f_289_, v_a_290_, v_connectionLimit_291_, v___f_292_, v_opt_293_);
lean_dec(v_opt_293_);
lean_dec_ref(v_a_290_);
return v_res_296_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__9(lean_object* v___f_297_, lean_object* v_action_298_, lean_object* v_a_299_, lean_object* v___f_300_, lean_object* v_x_301_){
_start:
{
if (lean_ptr_tag(v_x_301_) == 0)
{
lean_object* v_a_303_; lean_object* v___x_305_; uint8_t v_isShared_306_; uint8_t v_isSharedCheck_311_; 
lean_dec_ref(v___f_300_);
lean_dec_ref(v_action_298_);
lean_dec(v___f_297_);
v_a_303_ = lean_ctor_get(v_x_301_, 0);
v_isSharedCheck_311_ = !lean_is_exclusive(v_x_301_);
if (v_isSharedCheck_311_ == 0)
{
v___x_305_ = v_x_301_;
v_isShared_306_ = v_isSharedCheck_311_;
goto v_resetjp_304_;
}
else
{
lean_inc(v_a_303_);
lean_dec(v_x_301_);
v___x_305_ = lean_box(0);
v_isShared_306_ = v_isSharedCheck_311_;
goto v_resetjp_304_;
}
v_resetjp_304_:
{
lean_object* v___x_308_; 
if (v_isShared_306_ == 0)
{
v___x_308_ = v___x_305_;
goto v_reusejp_307_;
}
else
{
lean_object* v_reuseFailAlloc_310_; 
v_reuseFailAlloc_310_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_310_, 0, v_a_303_);
v___x_308_ = v_reuseFailAlloc_310_;
goto v_reusejp_307_;
}
v_reusejp_307_:
{
lean_object* v___x_309_; 
v___x_309_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_309_, 0, v___x_308_);
return v___x_309_;
}
}
}
else
{
lean_object* v___x_312_; lean_object* v___x_313_; uint8_t v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___y_318_; 
lean_dec_ref_known(v_x_301_, 1);
v___x_312_ = lean_alloc_closure((void*)(l_Except_map___boxed), 5, 4);
lean_closure_set(v___x_312_, 0, lean_box(0));
lean_closure_set(v___x_312_, 1, lean_box(0));
lean_closure_set(v___x_312_, 2, lean_box(0));
lean_closure_set(v___x_312_, 3, v___f_297_);
v___x_313_ = lean_unsigned_to_nat(0u);
v___x_314_ = 0;
lean_inc_ref(v_a_299_);
v___x_315_ = lean_apply_1(v_action_298_, v_a_299_);
v___x_316_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___x_315_, v___f_300_, v___x_313_, v___x_314_);
if (lean_ptr_tag(v___x_316_) == 0)
{
lean_object* v_a_320_; 
lean_dec_ref(v___x_312_);
v_a_320_ = lean_ctor_get(v___x_316_, 0);
lean_inc(v_a_320_);
lean_dec_ref_known(v___x_316_, 1);
if (lean_obj_tag(v_a_320_) == 0)
{
lean_object* v_a_321_; lean_object* v___x_323_; uint8_t v_isShared_324_; uint8_t v_isSharedCheck_328_; 
v_a_321_ = lean_ctor_get(v_a_320_, 0);
v_isSharedCheck_328_ = !lean_is_exclusive(v_a_320_);
if (v_isSharedCheck_328_ == 0)
{
v___x_323_ = v_a_320_;
v_isShared_324_ = v_isSharedCheck_328_;
goto v_resetjp_322_;
}
else
{
lean_inc(v_a_321_);
lean_dec(v_a_320_);
v___x_323_ = lean_box(0);
v_isShared_324_ = v_isSharedCheck_328_;
goto v_resetjp_322_;
}
v_resetjp_322_:
{
lean_object* v___x_326_; 
if (v_isShared_324_ == 0)
{
v___x_326_ = v___x_323_;
goto v_reusejp_325_;
}
else
{
lean_object* v_reuseFailAlloc_327_; 
v_reuseFailAlloc_327_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_327_, 0, v_a_321_);
v___x_326_ = v_reuseFailAlloc_327_;
goto v_reusejp_325_;
}
v_reusejp_325_:
{
v___y_318_ = v___x_326_;
goto v___jp_317_;
}
}
}
else
{
lean_object* v_a_329_; lean_object* v___x_331_; uint8_t v_isShared_332_; uint8_t v_isSharedCheck_337_; 
v_a_329_ = lean_ctor_get(v_a_320_, 0);
v_isSharedCheck_337_ = !lean_is_exclusive(v_a_320_);
if (v_isSharedCheck_337_ == 0)
{
v___x_331_ = v_a_320_;
v_isShared_332_ = v_isSharedCheck_337_;
goto v_resetjp_330_;
}
else
{
lean_inc(v_a_329_);
lean_dec(v_a_320_);
v___x_331_ = lean_box(0);
v_isShared_332_ = v_isSharedCheck_337_;
goto v_resetjp_330_;
}
v_resetjp_330_:
{
lean_object* v_fst_333_; lean_object* v___x_335_; 
v_fst_333_ = lean_ctor_get(v_a_329_, 0);
lean_inc(v_fst_333_);
lean_dec(v_a_329_);
if (v_isShared_332_ == 0)
{
lean_ctor_set(v___x_331_, 0, v_fst_333_);
v___x_335_ = v___x_331_;
goto v_reusejp_334_;
}
else
{
lean_object* v_reuseFailAlloc_336_; 
v_reuseFailAlloc_336_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_336_, 0, v_fst_333_);
v___x_335_ = v_reuseFailAlloc_336_;
goto v_reusejp_334_;
}
v_reusejp_334_:
{
v___y_318_ = v___x_335_;
goto v___jp_317_;
}
}
}
}
else
{
lean_object* v_a_338_; lean_object* v___x_340_; uint8_t v_isShared_341_; uint8_t v_isSharedCheck_346_; 
v_a_338_ = lean_ctor_get(v___x_316_, 0);
v_isSharedCheck_346_ = !lean_is_exclusive(v___x_316_);
if (v_isSharedCheck_346_ == 0)
{
v___x_340_ = v___x_316_;
v_isShared_341_ = v_isSharedCheck_346_;
goto v_resetjp_339_;
}
else
{
lean_inc(v_a_338_);
lean_dec(v___x_316_);
v___x_340_ = lean_box(0);
v_isShared_341_ = v_isSharedCheck_346_;
goto v_resetjp_339_;
}
v_resetjp_339_:
{
lean_object* v___x_342_; lean_object* v___x_344_; 
v___x_342_ = lean_task_map(v___x_312_, v_a_338_, v___x_313_, v___x_314_);
if (v_isShared_341_ == 0)
{
lean_ctor_set(v___x_340_, 0, v___x_342_);
v___x_344_ = v___x_340_;
goto v_reusejp_343_;
}
else
{
lean_object* v_reuseFailAlloc_345_; 
v_reuseFailAlloc_345_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_345_, 0, v___x_342_);
v___x_344_ = v_reuseFailAlloc_345_;
goto v_reusejp_343_;
}
v_reusejp_343_:
{
return v___x_344_;
}
}
}
v___jp_317_:
{
lean_object* v___x_319_; 
v___x_319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_319_, 0, v___y_318_);
return v___x_319_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__9___boxed(lean_object* v___f_347_, lean_object* v_action_348_, lean_object* v_a_349_, lean_object* v___f_350_, lean_object* v_x_351_, lean_object* v___y_352_){
_start:
{
lean_object* v_res_353_; 
v_res_353_ = l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__9(v___f_347_, v_action_348_, v_a_349_, v___f_350_, v_x_351_);
lean_dec_ref(v_a_349_);
return v_res_353_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg(lean_object* v_s_363_, uint8_t v_releaseConnectionPermit_364_, lean_object* v_action_365_, lean_object* v_a_366_){
_start:
{
lean_object* v___x_368_; lean_object* v_context_369_; lean_object* v_activeConnections_370_; lean_object* v_connectionLimit_371_; lean_object* v_shutdownDone_372_; lean_object* v___f_373_; lean_object* v___f_374_; lean_object* v___f_375_; lean_object* v___f_376_; lean_object* v___f_377_; lean_object* v___f_378_; lean_object* v___f_379_; lean_object* v___f_380_; lean_object* v___f_381_; lean_object* v___x_382_; lean_object* v___f_383_; lean_object* v___f_384_; lean_object* v___x_385_; uint8_t v___x_386_; lean_object* v___x_1570__overap_387_; lean_object* v___x_388_; lean_object* v___x_389_; 
v___x_368_ = l_Std_Async_ContextAsync_instMonad;
v_context_369_ = lean_ctor_get(v_s_363_, 0);
lean_inc_ref(v_context_369_);
v_activeConnections_370_ = lean_ctor_get(v_s_363_, 1);
lean_inc_ref_n(v_activeConnections_370_, 2);
v_connectionLimit_371_ = lean_ctor_get(v_s_363_, 2);
lean_inc(v_connectionLimit_371_);
v_shutdownDone_372_ = lean_ctor_get(v_s_363_, 3);
lean_inc_ref(v_shutdownDone_372_);
lean_dec_ref(v_s_363_);
v___f_373_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__0));
v___f_374_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__1));
v___f_375_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__3___boxed), 4, 2);
lean_closure_set(v___f_375_, 0, v_context_369_);
lean_closure_set(v___f_375_, 1, v_shutdownDone_372_);
v___f_376_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__4___boxed), 5, 1);
lean_closure_set(v___f_376_, 0, v___f_375_);
v___f_377_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__2));
v___f_378_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__5));
v___f_379_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__6));
v___f_380_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__6___boxed), 9, 6);
lean_closure_set(v___f_380_, 0, v___x_368_);
lean_closure_set(v___f_380_, 1, v___f_377_);
lean_closure_set(v___f_380_, 2, v___f_376_);
lean_closure_set(v___f_380_, 3, v___f_378_);
lean_closure_set(v___f_380_, 4, v___f_379_);
lean_closure_set(v___f_380_, 5, v_activeConnections_370_);
lean_inc_ref_n(v_a_366_, 4);
lean_inc_ref(v___f_380_);
v___f_381_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__7___boxed), 4, 2);
lean_closure_set(v___f_381_, 0, v___f_380_);
lean_closure_set(v___f_381_, 1, v_a_366_);
v___x_382_ = lean_box(v_releaseConnectionPermit_364_);
v___f_383_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__8___boxed), 7, 5);
lean_closure_set(v___f_383_, 0, v___x_382_);
lean_closure_set(v___f_383_, 1, v___f_380_);
lean_closure_set(v___f_383_, 2, v_a_366_);
lean_closure_set(v___f_383_, 3, v_connectionLimit_371_);
lean_closure_set(v___f_383_, 4, v___f_381_);
v___f_384_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__9___boxed), 6, 4);
lean_closure_set(v___f_384_, 0, v___f_374_);
lean_closure_set(v___f_384_, 1, v_action_365_);
lean_closure_set(v___f_384_, 2, v_a_366_);
lean_closure_set(v___f_384_, 3, v___f_383_);
v___x_385_ = lean_unsigned_to_nat(0u);
v___x_386_ = 0;
v___x_1570__overap_387_ = l_Std_Mutex_atomically___redArg(v___x_368_, v___f_378_, v___f_379_, v_activeConnections_370_, v___f_373_);
v___x_388_ = lean_apply_2(v___x_1570__overap_387_, v_a_366_, lean_box(0));
v___x_389_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_385_, v___x_386_, v___x_388_, v___f_384_);
return v___x_389_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___boxed(lean_object* v_s_390_, lean_object* v_releaseConnectionPermit_391_, lean_object* v_action_392_, lean_object* v_a_393_, lean_object* v_a_394_){
_start:
{
uint8_t v_releaseConnectionPermit_boxed_395_; lean_object* v_res_396_; 
v_releaseConnectionPermit_boxed_395_ = lean_unbox(v_releaseConnectionPermit_391_);
v_res_396_ = l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg(v_s_390_, v_releaseConnectionPermit_boxed_395_, v_action_392_, v_a_393_);
lean_dec_ref(v_a_393_);
return v_res_396_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation(lean_object* v_00_u03b1_397_, lean_object* v_s_398_, uint8_t v_releaseConnectionPermit_399_, lean_object* v_action_400_, lean_object* v_a_401_){
_start:
{
lean_object* v___x_403_; lean_object* v_context_404_; lean_object* v_activeConnections_405_; lean_object* v_connectionLimit_406_; lean_object* v_shutdownDone_407_; lean_object* v___f_408_; lean_object* v___f_409_; lean_object* v___f_410_; lean_object* v___f_411_; lean_object* v___f_412_; lean_object* v___f_413_; lean_object* v___f_414_; lean_object* v___f_415_; lean_object* v___f_416_; lean_object* v___x_417_; lean_object* v___f_418_; lean_object* v___f_419_; lean_object* v___x_420_; uint8_t v___x_421_; lean_object* v___x_1722__overap_422_; lean_object* v___x_423_; lean_object* v___x_424_; 
v___x_403_ = l_Std_Async_ContextAsync_instMonad;
v_context_404_ = lean_ctor_get(v_s_398_, 0);
lean_inc_ref(v_context_404_);
v_activeConnections_405_ = lean_ctor_get(v_s_398_, 1);
lean_inc_ref_n(v_activeConnections_405_, 2);
v_connectionLimit_406_ = lean_ctor_get(v_s_398_, 2);
lean_inc(v_connectionLimit_406_);
v_shutdownDone_407_ = lean_ctor_get(v_s_398_, 3);
lean_inc_ref(v_shutdownDone_407_);
lean_dec_ref(v_s_398_);
v___f_408_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__0));
v___f_409_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__1));
v___f_410_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__3___boxed), 4, 2);
lean_closure_set(v___f_410_, 0, v_context_404_);
lean_closure_set(v___f_410_, 1, v_shutdownDone_407_);
v___f_411_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__4___boxed), 5, 1);
lean_closure_set(v___f_411_, 0, v___f_410_);
v___f_412_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__2));
v___f_413_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__5));
v___f_414_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__6));
v___f_415_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__6___boxed), 9, 6);
lean_closure_set(v___f_415_, 0, v___x_403_);
lean_closure_set(v___f_415_, 1, v___f_412_);
lean_closure_set(v___f_415_, 2, v___f_411_);
lean_closure_set(v___f_415_, 3, v___f_413_);
lean_closure_set(v___f_415_, 4, v___f_414_);
lean_closure_set(v___f_415_, 5, v_activeConnections_405_);
lean_inc_ref_n(v_a_401_, 4);
lean_inc_ref(v___f_415_);
v___f_416_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__7___boxed), 4, 2);
lean_closure_set(v___f_416_, 0, v___f_415_);
lean_closure_set(v___f_416_, 1, v_a_401_);
v___x_417_ = lean_box(v_releaseConnectionPermit_399_);
v___f_418_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__8___boxed), 7, 5);
lean_closure_set(v___f_418_, 0, v___x_417_);
lean_closure_set(v___f_418_, 1, v___f_415_);
lean_closure_set(v___f_418_, 2, v_a_401_);
lean_closure_set(v___f_418_, 3, v_connectionLimit_406_);
lean_closure_set(v___f_418_, 4, v___f_416_);
v___f_419_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__9___boxed), 6, 4);
lean_closure_set(v___f_419_, 0, v___f_409_);
lean_closure_set(v___f_419_, 1, v_action_400_);
lean_closure_set(v___f_419_, 2, v_a_401_);
lean_closure_set(v___f_419_, 3, v___f_418_);
v___x_420_ = lean_unsigned_to_nat(0u);
v___x_421_ = 0;
v___x_1722__overap_422_ = l_Std_Mutex_atomically___redArg(v___x_403_, v___f_413_, v___f_414_, v_activeConnections_405_, v___f_408_);
v___x_423_ = lean_apply_2(v___x_1722__overap_422_, v_a_401_, lean_box(0));
v___x_424_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_420_, v___x_421_, v___x_423_, v___f_419_);
return v___x_424_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___boxed(lean_object* v_00_u03b1_425_, lean_object* v_s_426_, lean_object* v_releaseConnectionPermit_427_, lean_object* v_action_428_, lean_object* v_a_429_, lean_object* v_a_430_){
_start:
{
uint8_t v_releaseConnectionPermit_boxed_431_; lean_object* v_res_432_; 
v_releaseConnectionPermit_boxed_431_ = lean_unbox(v_releaseConnectionPermit_427_);
v_res_432_ = l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation(v_00_u03b1_425_, v_s_426_, v_releaseConnectionPermit_boxed_431_, v_action_428_, v_a_429_);
lean_dec_ref(v_a_429_);
return v_res_432_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__0(lean_object* v_x_433_, lean_object* v_____r_434_, lean_object* v___y_435_){
_start:
{
lean_object* v___x_437_; 
v___x_437_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_437_, 0, v_x_433_);
return v___x_437_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__0___boxed(lean_object* v_x_438_, lean_object* v_____r_439_, lean_object* v___y_440_, lean_object* v___y_441_){
_start:
{
lean_object* v_res_442_; 
v_res_442_ = l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__0(v_x_438_, v_____r_439_, v___y_440_);
lean_dec_ref(v___y_440_);
return v_res_442_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__1(lean_object* v___f_443_, lean_object* v_a_444_, lean_object* v_x_445_){
_start:
{
if (lean_ptr_tag(v_x_445_) == 0)
{
lean_object* v_a_447_; lean_object* v___x_449_; uint8_t v_isShared_450_; uint8_t v_isSharedCheck_455_; 
lean_dec_ref(v___f_443_);
v_a_447_ = lean_ctor_get(v_x_445_, 0);
v_isSharedCheck_455_ = !lean_is_exclusive(v_x_445_);
if (v_isSharedCheck_455_ == 0)
{
v___x_449_ = v_x_445_;
v_isShared_450_ = v_isSharedCheck_455_;
goto v_resetjp_448_;
}
else
{
lean_inc(v_a_447_);
lean_dec(v_x_445_);
v___x_449_ = lean_box(0);
v_isShared_450_ = v_isSharedCheck_455_;
goto v_resetjp_448_;
}
v_resetjp_448_:
{
lean_object* v___x_452_; 
if (v_isShared_450_ == 0)
{
v___x_452_ = v___x_449_;
goto v_reusejp_451_;
}
else
{
lean_object* v_reuseFailAlloc_454_; 
v_reuseFailAlloc_454_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_454_, 0, v_a_447_);
v___x_452_ = v_reuseFailAlloc_454_;
goto v_reusejp_451_;
}
v_reusejp_451_:
{
lean_object* v___x_453_; 
v___x_453_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_453_, 0, v___x_452_);
return v___x_453_;
}
}
}
else
{
lean_object* v_a_456_; lean_object* v___x_457_; 
v_a_456_ = lean_ctor_get(v_x_445_, 0);
lean_inc(v_a_456_);
lean_dec_ref_known(v_x_445_, 1);
lean_inc_ref(v_a_444_);
v___x_457_ = lean_apply_3(v___f_443_, v_a_456_, v_a_444_, lean_box(0));
return v___x_457_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__1___boxed(lean_object* v___f_458_, lean_object* v_a_459_, lean_object* v_x_460_, lean_object* v___y_461_){
_start:
{
lean_object* v_res_462_; 
v_res_462_ = l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__1(v___f_458_, v_a_459_, v_x_460_);
lean_dec_ref(v_a_459_);
return v_res_462_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__2(lean_object* v_a_463_, lean_object* v_s_464_, lean_object* v_x_465_){
_start:
{
if (lean_ptr_tag(v_x_465_) == 0)
{
lean_object* v_a_467_; lean_object* v___f_468_; uint8_t v___x_469_; 
v_a_467_ = lean_ctor_get(v_x_465_, 0);
lean_inc_ref(v_x_465_);
v___f_468_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_468_, 0, v_x_465_);
v___x_469_ = l_IO_Error_isCanceled(v_a_467_);
if (v___x_469_ == 0)
{
lean_object* v___x_470_; lean_object* v___x_471_; 
lean_dec_ref(v___f_468_);
lean_dec_ref(v_s_464_);
v___x_470_ = lean_box(0);
v___x_471_ = l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__0(v_x_465_, v___x_470_, v_a_463_);
return v___x_471_;
}
else
{
lean_object* v___x_473_; uint8_t v_isShared_474_; uint8_t v_isSharedCheck_486_; 
v_isSharedCheck_486_ = !lean_is_exclusive(v_x_465_);
if (v_isSharedCheck_486_ == 0)
{
lean_object* v_unused_487_; 
v_unused_487_ = lean_ctor_get(v_x_465_, 0);
lean_dec(v_unused_487_);
v___x_473_ = v_x_465_;
v_isShared_474_ = v_isSharedCheck_486_;
goto v_resetjp_472_;
}
else
{
lean_dec(v_x_465_);
v___x_473_ = lean_box(0);
v_isShared_474_ = v_isSharedCheck_486_;
goto v_resetjp_472_;
}
v_resetjp_472_:
{
lean_object* v_context_475_; lean_object* v___f_476_; lean_object* v___x_477_; lean_object* v___x_478_; uint8_t v___x_479_; lean_object* v___x_480_; lean_object* v___x_482_; 
v_context_475_ = lean_ctor_get(v_s_464_, 0);
lean_inc_ref(v_context_475_);
lean_dec_ref(v_s_464_);
lean_inc_ref(v_a_463_);
v___f_476_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_476_, 0, v___f_468_);
lean_closure_set(v___f_476_, 1, v_a_463_);
v___x_477_ = lean_box(1);
v___x_478_ = lean_unsigned_to_nat(0u);
v___x_479_ = 0;
v___x_480_ = l_Std_CancellationContext_cancel(v_context_475_, v___x_477_);
if (v_isShared_474_ == 0)
{
lean_ctor_set_tag(v___x_473_, 1);
lean_ctor_set(v___x_473_, 0, v___x_480_);
v___x_482_ = v___x_473_;
goto v_reusejp_481_;
}
else
{
lean_object* v_reuseFailAlloc_485_; 
v_reuseFailAlloc_485_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_485_, 0, v___x_480_);
v___x_482_ = v_reuseFailAlloc_485_;
goto v_reusejp_481_;
}
v_reusejp_481_:
{
lean_object* v___x_483_; lean_object* v___x_484_; 
v___x_483_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_483_, 0, v___x_482_);
v___x_484_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_478_, v___x_479_, v___x_483_, v___f_476_);
return v___x_484_;
}
}
}
}
else
{
lean_object* v___x_488_; 
lean_dec_ref(v_s_464_);
v___x_488_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_488_, 0, v_x_465_);
return v___x_488_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__2___boxed(lean_object* v_a_489_, lean_object* v_s_490_, lean_object* v_x_491_, lean_object* v___y_492_){
_start:
{
lean_object* v_res_493_; 
v_res_493_ = l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__2(v_a_489_, v_s_490_, v_x_491_);
lean_dec_ref(v_a_489_);
return v_res_493_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg(lean_object* v_s_494_, lean_object* v_action_495_, lean_object* v_a_496_){
_start:
{
lean_object* v___f_498_; lean_object* v___x_499_; uint8_t v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; 
lean_inc_ref_n(v_a_496_, 2);
v___f_498_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_498_, 0, v_a_496_);
lean_closure_set(v___f_498_, 1, v_s_494_);
v___x_499_ = lean_unsigned_to_nat(0u);
v___x_500_ = 0;
v___x_501_ = lean_apply_2(v_action_495_, v_a_496_, lean_box(0));
v___x_502_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_499_, v___x_500_, v___x_501_, v___f_498_);
return v___x_502_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___boxed(lean_object* v_s_503_, lean_object* v_action_504_, lean_object* v_a_505_, lean_object* v_a_506_){
_start:
{
lean_object* v_res_507_; 
v_res_507_ = l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg(v_s_503_, v_action_504_, v_a_505_);
lean_dec_ref(v_a_505_);
return v_res_507_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled(lean_object* v_00_u03b1_508_, lean_object* v_s_509_, lean_object* v_action_510_, lean_object* v_a_511_){
_start:
{
lean_object* v___f_513_; lean_object* v___x_514_; uint8_t v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; 
lean_inc_ref_n(v_a_511_, 2);
v___f_513_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_513_, 0, v_a_511_);
lean_closure_set(v___f_513_, 1, v_s_509_);
v___x_514_ = lean_unsigned_to_nat(0u);
v___x_515_ = 0;
v___x_516_ = lean_apply_2(v_action_510_, v_a_511_, lean_box(0));
v___x_517_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_514_, v___x_515_, v___x_516_, v___f_513_);
return v___x_517_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___boxed(lean_object* v_00_u03b1_518_, lean_object* v_s_519_, lean_object* v_action_520_, lean_object* v_a_521_, lean_object* v_a_522_){
_start:
{
lean_object* v_res_523_; 
v_res_523_ = l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled(v_00_u03b1_518_, v_s_519_, v_action_520_, v_a_521_);
lean_dec_ref(v_a_521_);
return v_res_523_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Http_Server_serve___redArg___lam__0(lean_object* v_a_524_){
_start:
{
uint8_t v_tag_525_; 
v_tag_525_ = 1;
struct lean_results_1 _res = {v_a_524_, v_tag_525_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__0___boxed(lean_object* v_a_526_){
_start:
{
lean_object* v_res_527_; 
{
struct lean_results_1 _res = l_Std_Http_Server_serve___redArg___lam__0(v_a_526_);
v_res_527_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_527_, 0, _res.v0);
}
return v_res_527_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__1(lean_object* v_x_528_){
_start:
{
lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; 
v___x_530_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_530_, 0, v_x_528_);
v___x_531_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_531_, 0, v___x_530_);
v___x_532_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_532_, 0, v___x_531_);
return v___x_532_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__1___boxed(lean_object* v_x_533_, lean_object* v___y_534_){
_start:
{
lean_object* v_res_535_; 
v_res_535_ = l_Std_Http_Server_serve___redArg___lam__1(v_x_533_);
return v_res_535_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__2(lean_object* v_x_540_){
_start:
{
lean_object* v___x_542_; 
v___x_542_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___lam__2___closed__1));
return v___x_542_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__2___boxed(lean_object* v_x_543_, lean_object* v___y_544_){
_start:
{
lean_object* v_res_545_; 
v_res_545_ = l_Std_Http_Server_serve___redArg___lam__2(v_x_543_);
return v_res_545_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__3(lean_object* v_x_546_){
_start:
{
lean_object* v_fst_547_; 
v_fst_547_ = lean_ctor_get(v_x_546_, 0);
lean_inc(v_fst_547_);
return v_fst_547_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__3___boxed(lean_object* v_x_548_){
_start:
{
lean_object* v_res_549_; 
v_res_549_ = l_Std_Http_Server_serve___redArg___lam__3(v_x_548_);
lean_dec_ref(v_x_548_);
return v_res_549_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__7(lean_object* v_x_550_){
_start:
{
if (lean_ptr_tag(v_x_550_) == 0)
{
lean_object* v_a_552_; lean_object* v___x_554_; uint8_t v_isShared_555_; uint8_t v_isSharedCheck_560_; 
v_a_552_ = lean_ctor_get(v_x_550_, 0);
v_isSharedCheck_560_ = !lean_is_exclusive(v_x_550_);
if (v_isSharedCheck_560_ == 0)
{
v___x_554_ = v_x_550_;
v_isShared_555_ = v_isSharedCheck_560_;
goto v_resetjp_553_;
}
else
{
lean_inc(v_a_552_);
lean_dec(v_x_550_);
v___x_554_ = lean_box(0);
v_isShared_555_ = v_isSharedCheck_560_;
goto v_resetjp_553_;
}
v_resetjp_553_:
{
lean_object* v___x_557_; 
if (v_isShared_555_ == 0)
{
v___x_557_ = v___x_554_;
goto v_reusejp_556_;
}
else
{
lean_object* v_reuseFailAlloc_559_; 
v_reuseFailAlloc_559_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_559_, 0, v_a_552_);
v___x_557_ = v_reuseFailAlloc_559_;
goto v_reusejp_556_;
}
v_reusejp_556_:
{
lean_object* v___x_558_; 
v___x_558_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_558_, 0, v___x_557_);
return v___x_558_;
}
}
}
else
{
lean_object* v_a_561_; lean_object* v___x_563_; uint8_t v_isShared_564_; uint8_t v_isSharedCheck_571_; 
v_a_561_ = lean_ctor_get(v_x_550_, 0);
v_isSharedCheck_571_ = !lean_is_exclusive(v_x_550_);
if (v_isSharedCheck_571_ == 0)
{
v___x_563_ = v_x_550_;
v_isShared_564_ = v_isSharedCheck_571_;
goto v_resetjp_562_;
}
else
{
lean_inc(v_a_561_);
lean_dec(v_x_550_);
v___x_563_ = lean_box(0);
v_isShared_564_ = v_isSharedCheck_571_;
goto v_resetjp_562_;
}
v_resetjp_562_:
{
lean_object* v_token_565_; lean_object* v___x_566_; lean_object* v___x_568_; 
v_token_565_ = lean_ctor_get(v_a_561_, 1);
lean_inc_ref(v_token_565_);
lean_dec(v_a_561_);
v___x_566_ = l_Std_CancellationToken_selector(v_token_565_);
if (v_isShared_564_ == 0)
{
lean_ctor_set(v___x_563_, 0, v___x_566_);
v___x_568_ = v___x_563_;
goto v_reusejp_567_;
}
else
{
lean_object* v_reuseFailAlloc_570_; 
v_reuseFailAlloc_570_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_570_, 0, v___x_566_);
v___x_568_ = v_reuseFailAlloc_570_;
goto v_reusejp_567_;
}
v_reusejp_567_:
{
lean_object* v___x_569_; 
v___x_569_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_569_, 0, v___x_568_);
return v___x_569_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__7___boxed(lean_object* v_x_572_, lean_object* v___y_573_){
_start:
{
lean_object* v_res_574_; 
v_res_574_ = l_Std_Http_Server_serve___redArg___lam__7(v_x_572_);
return v_res_574_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__4(lean_object* v_x_575_){
_start:
{
if (lean_ptr_tag(v_x_575_) == 0)
{
lean_object* v___x_577_; 
v___x_577_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_577_, 0, v_x_575_);
return v___x_577_;
}
else
{
lean_object* v___x_578_; 
lean_dec_ref_known(v_x_575_, 1);
v___x_578_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__0___closed__1));
return v___x_578_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__4___boxed(lean_object* v_x_579_, lean_object* v___y_580_){
_start:
{
lean_object* v_res_581_; 
v_res_581_ = l_Std_Http_Server_serve___redArg___lam__4(v_x_579_);
return v_res_581_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__5(lean_object* v_x_582_, lean_object* v_x_583_){
_start:
{
if (lean_ptr_tag(v_x_583_) == 0)
{
lean_object* v_a_585_; lean_object* v___x_587_; uint8_t v_isShared_588_; uint8_t v_isSharedCheck_593_; 
lean_dec_ref(v_x_582_);
v_a_585_ = lean_ctor_get(v_x_583_, 0);
v_isSharedCheck_593_ = !lean_is_exclusive(v_x_583_);
if (v_isSharedCheck_593_ == 0)
{
v___x_587_ = v_x_583_;
v_isShared_588_ = v_isSharedCheck_593_;
goto v_resetjp_586_;
}
else
{
lean_inc(v_a_585_);
lean_dec(v_x_583_);
v___x_587_ = lean_box(0);
v_isShared_588_ = v_isSharedCheck_593_;
goto v_resetjp_586_;
}
v_resetjp_586_:
{
lean_object* v___x_590_; 
if (v_isShared_588_ == 0)
{
v___x_590_ = v___x_587_;
goto v_reusejp_589_;
}
else
{
lean_object* v_reuseFailAlloc_592_; 
v_reuseFailAlloc_592_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_592_, 0, v_a_585_);
v___x_590_ = v_reuseFailAlloc_592_;
goto v_reusejp_589_;
}
v_reusejp_589_:
{
lean_object* v___x_591_; 
v___x_591_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_591_, 0, v___x_590_);
return v___x_591_;
}
}
}
else
{
lean_object* v___x_594_; 
lean_dec_ref_known(v_x_583_, 1);
v___x_594_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_594_, 0, v_x_582_);
return v___x_594_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__5___boxed(lean_object* v_x_595_, lean_object* v_x_596_, lean_object* v___y_597_){
_start:
{
lean_object* v_res_598_; 
v_res_598_ = l_Std_Http_Server_serve___redArg___lam__5(v_x_595_, v_x_596_);
return v_res_598_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__10(lean_object* v___x_599_, lean_object* v_x_600_){
_start:
{
lean_object* v___x_601_; lean_object* v___x_602_; 
v___x_601_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_601_, 0, v___x_599_);
lean_ctor_set(v___x_601_, 1, v___x_599_);
v___x_602_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_602_, 0, v___x_601_);
return v___x_602_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__6(lean_object* v___x_603_, lean_object* v_____r_604_, lean_object* v___y_605_){
_start:
{
lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; 
v___x_607_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_607_, 0, v___x_603_);
v___x_608_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_608_, 0, v___x_607_);
v___x_609_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_609_, 0, v___x_608_);
return v___x_609_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__6___boxed(lean_object* v___x_610_, lean_object* v_____r_611_, lean_object* v___y_612_, lean_object* v___y_613_){
_start:
{
lean_object* v_res_614_; 
v_res_614_ = l_Std_Http_Server_serve___redArg___lam__6(v___x_610_, v_____r_611_, v___y_612_);
lean_dec_ref(v___y_612_);
return v_res_614_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__8(lean_object* v___x_615_, lean_object* v_x_616_){
_start:
{
if (lean_ptr_tag(v_x_616_) == 0)
{
lean_object* v_a_618_; lean_object* v___x_620_; uint8_t v_isShared_621_; uint8_t v_isSharedCheck_626_; 
v_a_618_ = lean_ctor_get(v_x_616_, 0);
v_isSharedCheck_626_ = !lean_is_exclusive(v_x_616_);
if (v_isSharedCheck_626_ == 0)
{
v___x_620_ = v_x_616_;
v_isShared_621_ = v_isSharedCheck_626_;
goto v_resetjp_619_;
}
else
{
lean_inc(v_a_618_);
lean_dec(v_x_616_);
v___x_620_ = lean_box(0);
v_isShared_621_ = v_isSharedCheck_626_;
goto v_resetjp_619_;
}
v_resetjp_619_:
{
lean_object* v___x_623_; 
if (v_isShared_621_ == 0)
{
v___x_623_ = v___x_620_;
goto v_reusejp_622_;
}
else
{
lean_object* v_reuseFailAlloc_625_; 
v_reuseFailAlloc_625_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_625_, 0, v_a_618_);
v___x_623_ = v_reuseFailAlloc_625_;
goto v_reusejp_622_;
}
v_reusejp_622_:
{
lean_object* v___x_624_; 
v___x_624_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_624_, 0, v___x_623_);
return v___x_624_;
}
}
}
else
{
lean_object* v___x_628_; uint8_t v_isShared_629_; uint8_t v_isSharedCheck_635_; 
v_isSharedCheck_635_ = !lean_is_exclusive(v_x_616_);
if (v_isSharedCheck_635_ == 0)
{
lean_object* v_unused_636_; 
v_unused_636_ = lean_ctor_get(v_x_616_, 0);
lean_dec(v_unused_636_);
v___x_628_ = v_x_616_;
v_isShared_629_ = v_isSharedCheck_635_;
goto v_resetjp_627_;
}
else
{
lean_dec(v_x_616_);
v___x_628_ = lean_box(0);
v_isShared_629_ = v_isSharedCheck_635_;
goto v_resetjp_627_;
}
v_resetjp_627_:
{
lean_object* v___x_630_; lean_object* v___x_632_; 
v___x_630_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_630_, 0, v___x_615_);
if (v_isShared_629_ == 0)
{
lean_ctor_set(v___x_628_, 0, v___x_630_);
v___x_632_ = v___x_628_;
goto v_reusejp_631_;
}
else
{
lean_object* v_reuseFailAlloc_634_; 
v_reuseFailAlloc_634_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_634_, 0, v___x_630_);
v___x_632_ = v_reuseFailAlloc_634_;
goto v_reusejp_631_;
}
v_reusejp_631_:
{
lean_object* v___x_633_; 
v___x_633_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_633_, 0, v___x_632_);
return v___x_633_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__8___boxed(lean_object* v___x_637_, lean_object* v_x_638_, lean_object* v___y_639_){
_start:
{
lean_object* v_res_640_; 
v_res_640_ = l_Std_Http_Server_serve___redArg___lam__8(v___x_637_, v_x_638_);
return v_res_640_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__9(lean_object* v___f_641_, lean_object* v___y_642_, lean_object* v_x_643_){
_start:
{
if (lean_ptr_tag(v_x_643_) == 0)
{
lean_object* v_a_645_; lean_object* v___x_647_; uint8_t v_isShared_648_; uint8_t v_isSharedCheck_653_; 
lean_dec_ref(v___f_641_);
v_a_645_ = lean_ctor_get(v_x_643_, 0);
v_isSharedCheck_653_ = !lean_is_exclusive(v_x_643_);
if (v_isSharedCheck_653_ == 0)
{
v___x_647_ = v_x_643_;
v_isShared_648_ = v_isSharedCheck_653_;
goto v_resetjp_646_;
}
else
{
lean_inc(v_a_645_);
lean_dec(v_x_643_);
v___x_647_ = lean_box(0);
v_isShared_648_ = v_isSharedCheck_653_;
goto v_resetjp_646_;
}
v_resetjp_646_:
{
lean_object* v___x_650_; 
if (v_isShared_648_ == 0)
{
v___x_650_ = v___x_647_;
goto v_reusejp_649_;
}
else
{
lean_object* v_reuseFailAlloc_652_; 
v_reuseFailAlloc_652_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_652_, 0, v_a_645_);
v___x_650_ = v_reuseFailAlloc_652_;
goto v_reusejp_649_;
}
v_reusejp_649_:
{
lean_object* v___x_651_; 
v___x_651_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_651_, 0, v___x_650_);
return v___x_651_;
}
}
}
else
{
lean_object* v_a_654_; lean_object* v___x_655_; 
v_a_654_ = lean_ctor_get(v_x_643_, 0);
lean_inc(v_a_654_);
lean_dec_ref_known(v_x_643_, 1);
lean_inc_ref(v___y_642_);
v___x_655_ = lean_apply_3(v___f_641_, v_a_654_, v___y_642_, lean_box(0));
return v___x_655_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__9___boxed(lean_object* v___f_656_, lean_object* v___y_657_, lean_object* v_x_658_, lean_object* v___y_659_){
_start:
{
lean_object* v_res_660_; 
v_res_660_ = l_Std_Http_Server_serve___redArg___lam__9(v___f_656_, v___y_657_, v_x_658_);
lean_dec_ref(v___y_657_);
return v_res_660_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__12(lean_object* v___f_661_, lean_object* v_a_662_, lean_object* v_x_663_){
_start:
{
if (lean_ptr_tag(v_x_663_) == 0)
{
lean_object* v___x_665_; 
lean_dec_ref(v_a_662_);
lean_dec_ref(v___f_661_);
v___x_665_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_665_, 0, v_x_663_);
return v___x_665_;
}
else
{
lean_object* v_a_666_; lean_object* v___x_667_; 
v_a_666_ = lean_ctor_get(v_x_663_, 0);
lean_inc(v_a_666_);
lean_dec_ref_known(v_x_663_, 1);
v___x_667_ = lean_apply_3(v___f_661_, v_a_666_, v_a_662_, lean_box(0));
return v___x_667_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__12___boxed(lean_object* v___f_668_, lean_object* v_a_669_, lean_object* v_x_670_, lean_object* v___y_671_){
_start:
{
lean_object* v_res_672_; 
v_res_672_ = l_Std_Http_Server_serve___redArg___lam__12(v___f_668_, v_a_669_, v_x_670_);
return v_res_672_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__11(uint8_t v_permitAcquired_673_, lean_object* v___f_674_, lean_object* v___x_675_, lean_object* v_a_676_, lean_object* v_connectionLimit_677_, lean_object* v___x_678_, uint8_t v___x_679_, lean_object* v___f_680_, lean_object* v_opt_681_){
_start:
{
if (v_permitAcquired_673_ == 0)
{
lean_object* v___x_683_; 
lean_dec_ref(v___f_680_);
lean_dec(v___x_678_);
lean_dec(v_connectionLimit_677_);
v___x_683_ = lean_apply_3(v___f_674_, v___x_675_, v_a_676_, lean_box(0));
return v___x_683_;
}
else
{
if (lean_obj_tag(v_connectionLimit_677_) == 1)
{
lean_object* v_val_684_; lean_object* v___x_686_; uint8_t v_isShared_687_; uint8_t v_isSharedCheck_694_; 
lean_dec_ref(v_a_676_);
lean_dec_ref(v___f_674_);
v_val_684_ = lean_ctor_get(v_connectionLimit_677_, 0);
v_isSharedCheck_694_ = !lean_is_exclusive(v_connectionLimit_677_);
if (v_isSharedCheck_694_ == 0)
{
v___x_686_ = v_connectionLimit_677_;
v_isShared_687_ = v_isSharedCheck_694_;
goto v_resetjp_685_;
}
else
{
lean_inc(v_val_684_);
lean_dec(v_connectionLimit_677_);
v___x_686_ = lean_box(0);
v_isShared_687_ = v_isSharedCheck_694_;
goto v_resetjp_685_;
}
v_resetjp_685_:
{
lean_object* v___x_688_; lean_object* v___x_690_; 
v___x_688_ = l_Std_Semaphore_release(v_val_684_);
if (v_isShared_687_ == 0)
{
lean_ctor_set(v___x_686_, 0, v___x_688_);
v___x_690_ = v___x_686_;
goto v_reusejp_689_;
}
else
{
lean_object* v_reuseFailAlloc_693_; 
v_reuseFailAlloc_693_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_693_, 0, v___x_688_);
v___x_690_ = v_reuseFailAlloc_693_;
goto v_reusejp_689_;
}
v_reusejp_689_:
{
lean_object* v___x_691_; lean_object* v___x_692_; 
v___x_691_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_691_, 0, v___x_690_);
v___x_692_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_678_, v___x_679_, v___x_691_, v___f_680_);
return v___x_692_;
}
}
}
else
{
lean_object* v___x_695_; 
lean_dec_ref(v___f_680_);
lean_dec(v___x_678_);
lean_dec(v_connectionLimit_677_);
v___x_695_ = lean_apply_3(v___f_674_, v___x_675_, v_a_676_, lean_box(0));
return v___x_695_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__11___boxed(lean_object* v_permitAcquired_696_, lean_object* v___f_697_, lean_object* v___x_698_, lean_object* v_a_699_, lean_object* v_connectionLimit_700_, lean_object* v___x_701_, lean_object* v___x_702_, lean_object* v___f_703_, lean_object* v_opt_704_, lean_object* v___y_705_){
_start:
{
uint8_t v_permitAcquired_boxed_706_; uint8_t v___x_11355__boxed_707_; lean_object* v_res_708_; 
v_permitAcquired_boxed_706_ = lean_unbox(v_permitAcquired_696_);
v___x_11355__boxed_707_ = lean_unbox(v___x_702_);
v_res_708_ = l_Std_Http_Server_serve___redArg___lam__11(v_permitAcquired_boxed_706_, v___f_697_, v___x_698_, v_a_699_, v_connectionLimit_700_, v___x_701_, v___x_11355__boxed_707_, v___f_703_, v_opt_704_);
lean_dec(v_opt_704_);
return v_res_708_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__13(lean_object* v___f_709_, lean_object* v___x_710_, lean_object* v_inst_711_, lean_object* v_val_712_, lean_object* v_handler_713_, lean_object* v_config_714_, lean_object* v_extensions_715_, lean_object* v_a_716_, lean_object* v___f_717_, lean_object* v___x_718_, uint8_t v___x_719_, lean_object* v_x_720_){
_start:
{
if (lean_ptr_tag(v_x_720_) == 0)
{
lean_object* v___x_722_; 
lean_dec(v___x_718_);
lean_dec_ref(v___f_717_);
lean_dec_ref(v_a_716_);
lean_dec(v_extensions_715_);
lean_dec_ref(v_config_714_);
lean_dec(v_handler_713_);
lean_dec(v_val_712_);
lean_dec_ref(v_inst_711_);
lean_dec_ref(v___x_710_);
lean_dec_ref(v___f_709_);
v___x_722_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_722_, 0, v_x_720_);
return v___x_722_;
}
else
{
lean_object* v___x_724_; uint8_t v_isShared_725_; uint8_t v_isSharedCheck_761_; 
v_isSharedCheck_761_ = !lean_is_exclusive(v_x_720_);
if (v_isSharedCheck_761_ == 0)
{
lean_object* v_unused_762_; 
v_unused_762_ = lean_ctor_get(v_x_720_, 0);
lean_dec(v_unused_762_);
v___x_724_ = v_x_720_;
v_isShared_725_ = v_isSharedCheck_761_;
goto v_resetjp_723_;
}
else
{
lean_dec(v_x_720_);
v___x_724_ = lean_box(0);
v_isShared_725_ = v_isSharedCheck_761_;
goto v_resetjp_723_;
}
v_resetjp_723_:
{
lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___y_730_; 
v___x_726_ = lean_alloc_closure((void*)(l_Except_map___boxed), 5, 4);
lean_closure_set(v___x_726_, 0, lean_box(0));
lean_closure_set(v___x_726_, 1, lean_box(0));
lean_closure_set(v___x_726_, 2, lean_box(0));
lean_closure_set(v___x_726_, 3, v___f_709_);
v___x_727_ = lean_alloc_closure((void*)(l_Std_Http_Server_serveConnection___boxed), 10, 9);
lean_closure_set(v___x_727_, 0, lean_box(0));
lean_closure_set(v___x_727_, 1, lean_box(0));
lean_closure_set(v___x_727_, 2, v___x_710_);
lean_closure_set(v___x_727_, 3, v_inst_711_);
lean_closure_set(v___x_727_, 4, v_val_712_);
lean_closure_set(v___x_727_, 5, v_handler_713_);
lean_closure_set(v___x_727_, 6, v_config_714_);
lean_closure_set(v___x_727_, 7, v_extensions_715_);
lean_closure_set(v___x_727_, 8, v_a_716_);
lean_inc(v___x_718_);
v___x_728_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___x_727_, v___f_717_, v___x_718_, v___x_719_);
if (lean_ptr_tag(v___x_728_) == 0)
{
lean_object* v_a_734_; 
lean_dec_ref(v___x_726_);
lean_dec(v___x_718_);
v_a_734_ = lean_ctor_get(v___x_728_, 0);
lean_inc(v_a_734_);
lean_dec_ref_known(v___x_728_, 1);
if (lean_obj_tag(v_a_734_) == 0)
{
lean_object* v_a_735_; lean_object* v___x_737_; uint8_t v_isShared_738_; uint8_t v_isSharedCheck_742_; 
v_a_735_ = lean_ctor_get(v_a_734_, 0);
v_isSharedCheck_742_ = !lean_is_exclusive(v_a_734_);
if (v_isSharedCheck_742_ == 0)
{
v___x_737_ = v_a_734_;
v_isShared_738_ = v_isSharedCheck_742_;
goto v_resetjp_736_;
}
else
{
lean_inc(v_a_735_);
lean_dec(v_a_734_);
v___x_737_ = lean_box(0);
v_isShared_738_ = v_isSharedCheck_742_;
goto v_resetjp_736_;
}
v_resetjp_736_:
{
lean_object* v___x_740_; 
if (v_isShared_738_ == 0)
{
v___x_740_ = v___x_737_;
goto v_reusejp_739_;
}
else
{
lean_object* v_reuseFailAlloc_741_; 
v_reuseFailAlloc_741_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_741_, 0, v_a_735_);
v___x_740_ = v_reuseFailAlloc_741_;
goto v_reusejp_739_;
}
v_reusejp_739_:
{
v___y_730_ = v___x_740_;
goto v___jp_729_;
}
}
}
else
{
lean_object* v_a_743_; lean_object* v___x_745_; uint8_t v_isShared_746_; uint8_t v_isSharedCheck_751_; 
v_a_743_ = lean_ctor_get(v_a_734_, 0);
v_isSharedCheck_751_ = !lean_is_exclusive(v_a_734_);
if (v_isSharedCheck_751_ == 0)
{
v___x_745_ = v_a_734_;
v_isShared_746_ = v_isSharedCheck_751_;
goto v_resetjp_744_;
}
else
{
lean_inc(v_a_743_);
lean_dec(v_a_734_);
v___x_745_ = lean_box(0);
v_isShared_746_ = v_isSharedCheck_751_;
goto v_resetjp_744_;
}
v_resetjp_744_:
{
lean_object* v_fst_747_; lean_object* v___x_749_; 
v_fst_747_ = lean_ctor_get(v_a_743_, 0);
lean_inc(v_fst_747_);
lean_dec(v_a_743_);
if (v_isShared_746_ == 0)
{
lean_ctor_set(v___x_745_, 0, v_fst_747_);
v___x_749_ = v___x_745_;
goto v_reusejp_748_;
}
else
{
lean_object* v_reuseFailAlloc_750_; 
v_reuseFailAlloc_750_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_750_, 0, v_fst_747_);
v___x_749_ = v_reuseFailAlloc_750_;
goto v_reusejp_748_;
}
v_reusejp_748_:
{
v___y_730_ = v___x_749_;
goto v___jp_729_;
}
}
}
}
else
{
lean_object* v_a_752_; lean_object* v___x_754_; uint8_t v_isShared_755_; uint8_t v_isSharedCheck_760_; 
lean_del_object(v___x_724_);
v_a_752_ = lean_ctor_get(v___x_728_, 0);
v_isSharedCheck_760_ = !lean_is_exclusive(v___x_728_);
if (v_isSharedCheck_760_ == 0)
{
v___x_754_ = v___x_728_;
v_isShared_755_ = v_isSharedCheck_760_;
goto v_resetjp_753_;
}
else
{
lean_inc(v_a_752_);
lean_dec(v___x_728_);
v___x_754_ = lean_box(0);
v_isShared_755_ = v_isSharedCheck_760_;
goto v_resetjp_753_;
}
v_resetjp_753_:
{
lean_object* v___x_756_; lean_object* v___x_758_; 
v___x_756_ = lean_task_map(v___x_726_, v_a_752_, v___x_718_, v___x_719_);
if (v_isShared_755_ == 0)
{
lean_ctor_set(v___x_754_, 0, v___x_756_);
v___x_758_ = v___x_754_;
goto v_reusejp_757_;
}
else
{
lean_object* v_reuseFailAlloc_759_; 
v_reuseFailAlloc_759_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_759_, 0, v___x_756_);
v___x_758_ = v_reuseFailAlloc_759_;
goto v_reusejp_757_;
}
v_reusejp_757_:
{
return v___x_758_;
}
}
}
v___jp_729_:
{
lean_object* v___x_732_; 
if (v_isShared_725_ == 0)
{
lean_ctor_set_tag(v___x_724_, 0);
lean_ctor_set(v___x_724_, 0, v___y_730_);
v___x_732_ = v___x_724_;
goto v_reusejp_731_;
}
else
{
lean_object* v_reuseFailAlloc_733_; 
v_reuseFailAlloc_733_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_733_, 0, v___y_730_);
v___x_732_ = v_reuseFailAlloc_733_;
goto v_reusejp_731_;
}
v_reusejp_731_:
{
return v___x_732_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__13___boxed(lean_object* v___f_763_, lean_object* v___x_764_, lean_object* v_inst_765_, lean_object* v_val_766_, lean_object* v_handler_767_, lean_object* v_config_768_, lean_object* v_extensions_769_, lean_object* v_a_770_, lean_object* v___f_771_, lean_object* v___x_772_, lean_object* v___x_773_, lean_object* v_x_774_, lean_object* v___y_775_){
_start:
{
uint8_t v___x_11405__boxed_776_; lean_object* v_res_777_; 
v___x_11405__boxed_776_ = lean_unbox(v___x_773_);
v_res_777_ = l_Std_Http_Server_serve___redArg___lam__13(v___f_763_, v___x_764_, v_inst_765_, v_val_766_, v_handler_767_, v_config_768_, v_extensions_769_, v_a_770_, v___f_771_, v___x_772_, v___x_11405__boxed_776_, v_x_774_);
return v_res_777_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__14(lean_object* v___f_778_, lean_object* v___f_779_, lean_object* v_activeConnections_780_, lean_object* v_a_781_, uint8_t v_permitAcquired_782_, lean_object* v___x_783_, lean_object* v_connectionLimit_784_, lean_object* v___x_785_, uint8_t v___x_786_, lean_object* v___f_787_, lean_object* v___x_788_, lean_object* v_inst_789_, lean_object* v_val_790_, lean_object* v_handler_791_, lean_object* v_config_792_, lean_object* v_extensions_793_, lean_object* v___f_794_){
_start:
{
lean_object* v___x_796_; lean_object* v___f_797_; lean_object* v___f_798_; lean_object* v___f_799_; lean_object* v___f_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___f_803_; lean_object* v___x_804_; lean_object* v___f_805_; lean_object* v___x_10588__overap_806_; lean_object* v___x_807_; lean_object* v___x_808_; 
v___x_796_ = l_Std_Async_ContextAsync_instMonad;
v___f_797_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__5));
v___f_798_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__6));
lean_inc_ref(v_activeConnections_780_);
v___f_799_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__6___boxed), 9, 6);
lean_closure_set(v___f_799_, 0, v___x_796_);
lean_closure_set(v___f_799_, 1, v___f_778_);
lean_closure_set(v___f_799_, 2, v___f_779_);
lean_closure_set(v___f_799_, 3, v___f_797_);
lean_closure_set(v___f_799_, 4, v___f_798_);
lean_closure_set(v___f_799_, 5, v_activeConnections_780_);
lean_inc_ref_n(v_a_781_, 3);
lean_inc_ref(v___f_799_);
v___f_800_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__12___boxed), 4, 2);
lean_closure_set(v___f_800_, 0, v___f_799_);
lean_closure_set(v___f_800_, 1, v_a_781_);
v___x_801_ = lean_box(v_permitAcquired_782_);
v___x_802_ = lean_box(v___x_786_);
lean_inc_n(v___x_785_, 2);
v___f_803_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__11___boxed), 10, 8);
lean_closure_set(v___f_803_, 0, v___x_801_);
lean_closure_set(v___f_803_, 1, v___f_799_);
lean_closure_set(v___f_803_, 2, v___x_783_);
lean_closure_set(v___f_803_, 3, v_a_781_);
lean_closure_set(v___f_803_, 4, v_connectionLimit_784_);
lean_closure_set(v___f_803_, 5, v___x_785_);
lean_closure_set(v___f_803_, 6, v___x_802_);
lean_closure_set(v___f_803_, 7, v___f_800_);
v___x_804_ = lean_box(v___x_786_);
v___f_805_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__13___boxed), 13, 11);
lean_closure_set(v___f_805_, 0, v___f_787_);
lean_closure_set(v___f_805_, 1, v___x_788_);
lean_closure_set(v___f_805_, 2, v_inst_789_);
lean_closure_set(v___f_805_, 3, v_val_790_);
lean_closure_set(v___f_805_, 4, v_handler_791_);
lean_closure_set(v___f_805_, 5, v_config_792_);
lean_closure_set(v___f_805_, 6, v_extensions_793_);
lean_closure_set(v___f_805_, 7, v_a_781_);
lean_closure_set(v___f_805_, 8, v___f_803_);
lean_closure_set(v___f_805_, 9, v___x_785_);
lean_closure_set(v___f_805_, 10, v___x_804_);
v___x_10588__overap_806_ = l_Std_Mutex_atomically___redArg(v___x_796_, v___f_797_, v___f_798_, v_activeConnections_780_, v___f_794_);
v___x_807_ = lean_apply_2(v___x_10588__overap_806_, v_a_781_, lean_box(0));
v___x_808_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_785_, v___x_786_, v___x_807_, v___f_805_);
return v___x_808_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__14___boxed(lean_object** _args){
lean_object* v___f_809_ = _args[0];
lean_object* v___f_810_ = _args[1];
lean_object* v_activeConnections_811_ = _args[2];
lean_object* v_a_812_ = _args[3];
lean_object* v_permitAcquired_813_ = _args[4];
lean_object* v___x_814_ = _args[5];
lean_object* v_connectionLimit_815_ = _args[6];
lean_object* v___x_816_ = _args[7];
lean_object* v___x_817_ = _args[8];
lean_object* v___f_818_ = _args[9];
lean_object* v___x_819_ = _args[10];
lean_object* v_inst_820_ = _args[11];
lean_object* v_val_821_ = _args[12];
lean_object* v_handler_822_ = _args[13];
lean_object* v_config_823_ = _args[14];
lean_object* v_extensions_824_ = _args[15];
lean_object* v___f_825_ = _args[16];
lean_object* v___y_826_ = _args[17];
_start:
{
uint8_t v_permitAcquired_boxed_827_; uint8_t v___x_11521__boxed_828_; lean_object* v_res_829_; 
v_permitAcquired_boxed_827_ = lean_unbox(v_permitAcquired_813_);
v___x_11521__boxed_828_ = lean_unbox(v___x_817_);
v_res_829_ = l_Std_Http_Server_serve___redArg___lam__14(v___f_809_, v___f_810_, v_activeConnections_811_, v_a_812_, v_permitAcquired_boxed_827_, v___x_814_, v_connectionLimit_815_, v___x_816_, v___x_11521__boxed_828_, v___f_818_, v___x_819_, v_inst_820_, v_val_821_, v_handler_822_, v_config_823_, v_extensions_824_, v___f_825_);
return v_res_829_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__15(lean_object* v_a_830_, lean_object* v___x_831_, lean_object* v_a_x3f_832_){
_start:
{
lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; 
v___x_834_ = l_Std_CancellationContext_cancel(v_a_830_, v___x_831_);
v___x_835_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_835_, 0, v___x_834_);
v___x_836_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_836_, 0, v___x_835_);
return v___x_836_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__15___boxed(lean_object* v_a_837_, lean_object* v___x_838_, lean_object* v_a_x3f_839_, lean_object* v___y_840_){
_start:
{
lean_object* v_res_841_; 
v_res_841_ = l_Std_Http_Server_serve___redArg___lam__15(v_a_837_, v___x_838_, v_a_x3f_839_);
lean_dec(v_a_x3f_839_);
return v_res_841_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__16(lean_object* v___f_842_, lean_object* v___f_843_, lean_object* v___f_844_, lean_object* v___x_845_, uint8_t v___x_846_){
_start:
{
lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___y_851_; 
v___x_848_ = lean_alloc_closure((void*)(l_Except_map___boxed), 5, 4);
lean_closure_set(v___x_848_, 0, lean_box(0));
lean_closure_set(v___x_848_, 1, lean_box(0));
lean_closure_set(v___x_848_, 2, lean_box(0));
lean_closure_set(v___x_848_, 3, v___f_842_);
lean_inc(v___x_845_);
v___x_849_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___f_843_, v___f_844_, v___x_845_, v___x_846_);
if (lean_ptr_tag(v___x_849_) == 0)
{
lean_object* v_a_853_; 
lean_dec_ref(v___x_848_);
lean_dec(v___x_845_);
v_a_853_ = lean_ctor_get(v___x_849_, 0);
lean_inc(v_a_853_);
lean_dec_ref_known(v___x_849_, 1);
if (lean_obj_tag(v_a_853_) == 0)
{
lean_object* v_a_854_; lean_object* v___x_856_; uint8_t v_isShared_857_; uint8_t v_isSharedCheck_861_; 
v_a_854_ = lean_ctor_get(v_a_853_, 0);
v_isSharedCheck_861_ = !lean_is_exclusive(v_a_853_);
if (v_isSharedCheck_861_ == 0)
{
v___x_856_ = v_a_853_;
v_isShared_857_ = v_isSharedCheck_861_;
goto v_resetjp_855_;
}
else
{
lean_inc(v_a_854_);
lean_dec(v_a_853_);
v___x_856_ = lean_box(0);
v_isShared_857_ = v_isSharedCheck_861_;
goto v_resetjp_855_;
}
v_resetjp_855_:
{
lean_object* v___x_859_; 
if (v_isShared_857_ == 0)
{
v___x_859_ = v___x_856_;
goto v_reusejp_858_;
}
else
{
lean_object* v_reuseFailAlloc_860_; 
v_reuseFailAlloc_860_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_860_, 0, v_a_854_);
v___x_859_ = v_reuseFailAlloc_860_;
goto v_reusejp_858_;
}
v_reusejp_858_:
{
v___y_851_ = v___x_859_;
goto v___jp_850_;
}
}
}
else
{
lean_object* v_a_862_; lean_object* v___x_864_; uint8_t v_isShared_865_; uint8_t v_isSharedCheck_870_; 
v_a_862_ = lean_ctor_get(v_a_853_, 0);
v_isSharedCheck_870_ = !lean_is_exclusive(v_a_853_);
if (v_isSharedCheck_870_ == 0)
{
v___x_864_ = v_a_853_;
v_isShared_865_ = v_isSharedCheck_870_;
goto v_resetjp_863_;
}
else
{
lean_inc(v_a_862_);
lean_dec(v_a_853_);
v___x_864_ = lean_box(0);
v_isShared_865_ = v_isSharedCheck_870_;
goto v_resetjp_863_;
}
v_resetjp_863_:
{
lean_object* v_fst_866_; lean_object* v___x_868_; 
v_fst_866_ = lean_ctor_get(v_a_862_, 0);
lean_inc(v_fst_866_);
lean_dec(v_a_862_);
if (v_isShared_865_ == 0)
{
lean_ctor_set(v___x_864_, 0, v_fst_866_);
v___x_868_ = v___x_864_;
goto v_reusejp_867_;
}
else
{
lean_object* v_reuseFailAlloc_869_; 
v_reuseFailAlloc_869_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_869_, 0, v_fst_866_);
v___x_868_ = v_reuseFailAlloc_869_;
goto v_reusejp_867_;
}
v_reusejp_867_:
{
v___y_851_ = v___x_868_;
goto v___jp_850_;
}
}
}
}
else
{
lean_object* v_a_871_; lean_object* v___x_873_; uint8_t v_isShared_874_; uint8_t v_isSharedCheck_879_; 
v_a_871_ = lean_ctor_get(v___x_849_, 0);
v_isSharedCheck_879_ = !lean_is_exclusive(v___x_849_);
if (v_isSharedCheck_879_ == 0)
{
v___x_873_ = v___x_849_;
v_isShared_874_ = v_isSharedCheck_879_;
goto v_resetjp_872_;
}
else
{
lean_inc(v_a_871_);
lean_dec(v___x_849_);
v___x_873_ = lean_box(0);
v_isShared_874_ = v_isSharedCheck_879_;
goto v_resetjp_872_;
}
v_resetjp_872_:
{
lean_object* v___x_875_; lean_object* v___x_877_; 
v___x_875_ = lean_task_map(v___x_848_, v_a_871_, v___x_845_, v___x_846_);
if (v_isShared_874_ == 0)
{
lean_ctor_set(v___x_873_, 0, v___x_875_);
v___x_877_ = v___x_873_;
goto v_reusejp_876_;
}
else
{
lean_object* v_reuseFailAlloc_878_; 
v_reuseFailAlloc_878_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_878_, 0, v___x_875_);
v___x_877_ = v_reuseFailAlloc_878_;
goto v_reusejp_876_;
}
v_reusejp_876_:
{
return v___x_877_;
}
}
}
v___jp_850_:
{
lean_object* v___x_852_; 
v___x_852_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_852_, 0, v___y_851_);
return v___x_852_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__16___boxed(lean_object* v___f_880_, lean_object* v___f_881_, lean_object* v___f_882_, lean_object* v___x_883_, lean_object* v___x_884_, lean_object* v___y_885_){
_start:
{
uint8_t v___x_11597__boxed_886_; lean_object* v_res_887_; 
v___x_11597__boxed_886_ = lean_unbox(v___x_884_);
v_res_887_ = l_Std_Http_Server_serve___redArg___lam__16(v___f_880_, v___f_881_, v___f_882_, v___x_883_, v___x_11597__boxed_886_);
return v_res_887_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__17(lean_object* v___f_888_, lean_object* v___f_889_, lean_object* v_activeConnections_890_, uint8_t v_permitAcquired_891_, lean_object* v___x_892_, lean_object* v_connectionLimit_893_, lean_object* v___x_894_, uint8_t v___x_895_, lean_object* v___f_896_, lean_object* v___x_897_, lean_object* v_inst_898_, lean_object* v_val_899_, lean_object* v_handler_900_, lean_object* v_config_901_, lean_object* v_extensions_902_, lean_object* v___f_903_, lean_object* v___f_904_, lean_object* v_x_905_){
_start:
{
if (lean_ptr_tag(v_x_905_) == 0)
{
lean_object* v_a_907_; lean_object* v___x_909_; uint8_t v_isShared_910_; uint8_t v_isSharedCheck_915_; 
lean_dec_ref(v___f_904_);
lean_dec_ref(v___f_903_);
lean_dec(v_extensions_902_);
lean_dec_ref(v_config_901_);
lean_dec(v_handler_900_);
lean_dec(v_val_899_);
lean_dec_ref(v_inst_898_);
lean_dec_ref(v___x_897_);
lean_dec_ref(v___f_896_);
lean_dec(v___x_894_);
lean_dec(v_connectionLimit_893_);
lean_dec_ref(v_activeConnections_890_);
lean_dec_ref(v___f_889_);
lean_dec_ref(v___f_888_);
v_a_907_ = lean_ctor_get(v_x_905_, 0);
v_isSharedCheck_915_ = !lean_is_exclusive(v_x_905_);
if (v_isSharedCheck_915_ == 0)
{
v___x_909_ = v_x_905_;
v_isShared_910_ = v_isSharedCheck_915_;
goto v_resetjp_908_;
}
else
{
lean_inc(v_a_907_);
lean_dec(v_x_905_);
v___x_909_ = lean_box(0);
v_isShared_910_ = v_isSharedCheck_915_;
goto v_resetjp_908_;
}
v_resetjp_908_:
{
lean_object* v___x_912_; 
if (v_isShared_910_ == 0)
{
v___x_912_ = v___x_909_;
goto v_reusejp_911_;
}
else
{
lean_object* v_reuseFailAlloc_914_; 
v_reuseFailAlloc_914_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_914_, 0, v_a_907_);
v___x_912_ = v_reuseFailAlloc_914_;
goto v_reusejp_911_;
}
v_reusejp_911_:
{
lean_object* v___x_913_; 
v___x_913_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_913_, 0, v___x_912_);
return v___x_913_;
}
}
}
else
{
lean_object* v_a_916_; lean_object* v___x_918_; uint8_t v_isShared_919_; uint8_t v_isSharedCheck_933_; 
v_a_916_ = lean_ctor_get(v_x_905_, 0);
v_isSharedCheck_933_ = !lean_is_exclusive(v_x_905_);
if (v_isSharedCheck_933_ == 0)
{
v___x_918_ = v_x_905_;
v_isShared_919_ = v_isSharedCheck_933_;
goto v_resetjp_917_;
}
else
{
lean_inc(v_a_916_);
lean_dec(v_x_905_);
v___x_918_ = lean_box(0);
v_isShared_919_ = v_isSharedCheck_933_;
goto v_resetjp_917_;
}
v_resetjp_917_:
{
lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___f_922_; lean_object* v___x_923_; lean_object* v___f_924_; lean_object* v___x_925_; lean_object* v___f_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_930_; 
v___x_920_ = lean_box(v_permitAcquired_891_);
v___x_921_ = lean_box(v___x_895_);
lean_inc_n(v___x_894_, 2);
lean_inc(v_a_916_);
v___f_922_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__14___boxed), 18, 17);
lean_closure_set(v___f_922_, 0, v___f_888_);
lean_closure_set(v___f_922_, 1, v___f_889_);
lean_closure_set(v___f_922_, 2, v_activeConnections_890_);
lean_closure_set(v___f_922_, 3, v_a_916_);
lean_closure_set(v___f_922_, 4, v___x_920_);
lean_closure_set(v___f_922_, 5, v___x_892_);
lean_closure_set(v___f_922_, 6, v_connectionLimit_893_);
lean_closure_set(v___f_922_, 7, v___x_894_);
lean_closure_set(v___f_922_, 8, v___x_921_);
lean_closure_set(v___f_922_, 9, v___f_896_);
lean_closure_set(v___f_922_, 10, v___x_897_);
lean_closure_set(v___f_922_, 11, v_inst_898_);
lean_closure_set(v___f_922_, 12, v_val_899_);
lean_closure_set(v___f_922_, 13, v_handler_900_);
lean_closure_set(v___f_922_, 14, v_config_901_);
lean_closure_set(v___f_922_, 15, v_extensions_902_);
lean_closure_set(v___f_922_, 16, v___f_903_);
v___x_923_ = lean_box(2);
v___f_924_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__15___boxed), 4, 2);
lean_closure_set(v___f_924_, 0, v_a_916_);
lean_closure_set(v___f_924_, 1, v___x_923_);
v___x_925_ = lean_box(v___x_895_);
v___f_926_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__16___boxed), 6, 5);
lean_closure_set(v___f_926_, 0, v___f_904_);
lean_closure_set(v___f_926_, 1, v___f_922_);
lean_closure_set(v___f_926_, 2, v___f_924_);
lean_closure_set(v___f_926_, 3, v___x_894_);
lean_closure_set(v___f_926_, 4, v___x_925_);
v___x_927_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_927_, 0, lean_box(0));
lean_closure_set(v___x_927_, 1, v___f_926_);
v___x_928_ = lean_io_as_task(v___x_927_, v___x_894_);
lean_dec_ref(v___x_928_);
if (v_isShared_919_ == 0)
{
lean_ctor_set(v___x_918_, 0, v___x_892_);
v___x_930_ = v___x_918_;
goto v_reusejp_929_;
}
else
{
lean_object* v_reuseFailAlloc_932_; 
v_reuseFailAlloc_932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_932_, 0, v___x_892_);
v___x_930_ = v_reuseFailAlloc_932_;
goto v_reusejp_929_;
}
v_reusejp_929_:
{
lean_object* v___x_931_; 
v___x_931_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_931_, 0, v___x_930_);
return v___x_931_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__17___boxed(lean_object** _args){
lean_object* v___f_934_ = _args[0];
lean_object* v___f_935_ = _args[1];
lean_object* v_activeConnections_936_ = _args[2];
lean_object* v_permitAcquired_937_ = _args[3];
lean_object* v___x_938_ = _args[4];
lean_object* v_connectionLimit_939_ = _args[5];
lean_object* v___x_940_ = _args[6];
lean_object* v___x_941_ = _args[7];
lean_object* v___f_942_ = _args[8];
lean_object* v___x_943_ = _args[9];
lean_object* v_inst_944_ = _args[10];
lean_object* v_val_945_ = _args[11];
lean_object* v_handler_946_ = _args[12];
lean_object* v_config_947_ = _args[13];
lean_object* v_extensions_948_ = _args[14];
lean_object* v___f_949_ = _args[15];
lean_object* v___f_950_ = _args[16];
lean_object* v_x_951_ = _args[17];
lean_object* v___y_952_ = _args[18];
_start:
{
uint8_t v_permitAcquired_boxed_953_; uint8_t v___x_11677__boxed_954_; lean_object* v_res_955_; 
v_permitAcquired_boxed_953_ = lean_unbox(v_permitAcquired_937_);
v___x_11677__boxed_954_ = lean_unbox(v___x_941_);
v_res_955_ = l_Std_Http_Server_serve___redArg___lam__17(v___f_934_, v___f_935_, v_activeConnections_936_, v_permitAcquired_boxed_953_, v___x_938_, v_connectionLimit_939_, v___x_940_, v___x_11677__boxed_954_, v___f_942_, v___x_943_, v_inst_944_, v_val_945_, v_handler_946_, v_config_947_, v_extensions_948_, v___f_949_, v___f_950_, v_x_951_);
return v_res_955_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__18(lean_object* v___x_956_, uint8_t v___x_957_, lean_object* v___f_958_, lean_object* v_x_959_){
_start:
{
if (lean_ptr_tag(v_x_959_) == 0)
{
lean_object* v_a_961_; lean_object* v___x_963_; uint8_t v_isShared_964_; uint8_t v_isSharedCheck_969_; 
lean_dec_ref(v___f_958_);
lean_dec(v___x_956_);
v_a_961_ = lean_ctor_get(v_x_959_, 0);
v_isSharedCheck_969_ = !lean_is_exclusive(v_x_959_);
if (v_isSharedCheck_969_ == 0)
{
v___x_963_ = v_x_959_;
v_isShared_964_ = v_isSharedCheck_969_;
goto v_resetjp_962_;
}
else
{
lean_inc(v_a_961_);
lean_dec(v_x_959_);
v___x_963_ = lean_box(0);
v_isShared_964_ = v_isSharedCheck_969_;
goto v_resetjp_962_;
}
v_resetjp_962_:
{
lean_object* v___x_966_; 
if (v_isShared_964_ == 0)
{
v___x_966_ = v___x_963_;
goto v_reusejp_965_;
}
else
{
lean_object* v_reuseFailAlloc_968_; 
v_reuseFailAlloc_968_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_968_, 0, v_a_961_);
v___x_966_ = v_reuseFailAlloc_968_;
goto v_reusejp_965_;
}
v_reusejp_965_:
{
lean_object* v___x_967_; 
v___x_967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_967_, 0, v___x_966_);
return v___x_967_;
}
}
}
else
{
lean_object* v_a_970_; lean_object* v___x_972_; uint8_t v_isShared_973_; uint8_t v_isSharedCheck_980_; 
v_a_970_ = lean_ctor_get(v_x_959_, 0);
v_isSharedCheck_980_ = !lean_is_exclusive(v_x_959_);
if (v_isSharedCheck_980_ == 0)
{
v___x_972_ = v_x_959_;
v_isShared_973_ = v_isSharedCheck_980_;
goto v_resetjp_971_;
}
else
{
lean_inc(v_a_970_);
lean_dec(v_x_959_);
v___x_972_ = lean_box(0);
v_isShared_973_ = v_isSharedCheck_980_;
goto v_resetjp_971_;
}
v_resetjp_971_:
{
lean_object* v___x_974_; lean_object* v___x_976_; 
v___x_974_ = l_Std_CancellationContext_fork(v_a_970_);
if (v_isShared_973_ == 0)
{
lean_ctor_set(v___x_972_, 0, v___x_974_);
v___x_976_ = v___x_972_;
goto v_reusejp_975_;
}
else
{
lean_object* v_reuseFailAlloc_979_; 
v_reuseFailAlloc_979_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_979_, 0, v___x_974_);
v___x_976_ = v_reuseFailAlloc_979_;
goto v_reusejp_975_;
}
v_reusejp_975_:
{
lean_object* v___x_977_; lean_object* v___x_978_; 
v___x_977_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_977_, 0, v___x_976_);
v___x_978_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_956_, v___x_957_, v___x_977_, v___f_958_);
return v___x_978_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__18___boxed(lean_object* v___x_981_, lean_object* v___x_982_, lean_object* v___f_983_, lean_object* v_x_984_, lean_object* v___y_985_){
_start:
{
uint8_t v___x_11767__boxed_986_; lean_object* v_res_987_; 
v___x_11767__boxed_986_ = lean_unbox(v___x_982_);
v_res_987_ = l_Std_Http_Server_serve___redArg___lam__18(v___x_981_, v___x_11767__boxed_986_, v___f_983_, v_x_984_);
return v_res_987_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__19(lean_object* v___f_988_, lean_object* v___f_989_, lean_object* v_activeConnections_990_, uint8_t v_permitAcquired_991_, lean_object* v___x_992_, lean_object* v_connectionLimit_993_, uint8_t v___x_994_, lean_object* v___f_995_, lean_object* v___x_996_, lean_object* v_inst_997_, lean_object* v_val_998_, lean_object* v_handler_999_, lean_object* v_config_1000_, lean_object* v___f_1001_, lean_object* v___f_1002_, lean_object* v___f_1003_, lean_object* v_extensions_1004_, lean_object* v___y_1005_){
_start:
{
lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___f_1010_; lean_object* v___x_1011_; lean_object* v___f_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; 
v___x_1007_ = lean_unsigned_to_nat(0u);
v___x_1008_ = lean_box(v_permitAcquired_991_);
v___x_1009_ = lean_box(v___x_994_);
v___f_1010_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__17___boxed), 19, 17);
lean_closure_set(v___f_1010_, 0, v___f_988_);
lean_closure_set(v___f_1010_, 1, v___f_989_);
lean_closure_set(v___f_1010_, 2, v_activeConnections_990_);
lean_closure_set(v___f_1010_, 3, v___x_1008_);
lean_closure_set(v___f_1010_, 4, v___x_992_);
lean_closure_set(v___f_1010_, 5, v_connectionLimit_993_);
lean_closure_set(v___f_1010_, 6, v___x_1007_);
lean_closure_set(v___f_1010_, 7, v___x_1009_);
lean_closure_set(v___f_1010_, 8, v___f_995_);
lean_closure_set(v___f_1010_, 9, v___x_996_);
lean_closure_set(v___f_1010_, 10, v_inst_997_);
lean_closure_set(v___f_1010_, 11, v_val_998_);
lean_closure_set(v___f_1010_, 12, v_handler_999_);
lean_closure_set(v___f_1010_, 13, v_config_1000_);
lean_closure_set(v___f_1010_, 14, v_extensions_1004_);
lean_closure_set(v___f_1010_, 15, v___f_1001_);
lean_closure_set(v___f_1010_, 16, v___f_1002_);
v___x_1011_ = lean_box(v___x_994_);
v___f_1012_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__18___boxed), 5, 3);
lean_closure_set(v___f_1012_, 0, v___x_1007_);
lean_closure_set(v___f_1012_, 1, v___x_1011_);
lean_closure_set(v___f_1012_, 2, v___f_1010_);
lean_inc_ref(v___y_1005_);
v___x_1013_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1013_, 0, v___y_1005_);
v___x_1014_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1014_, 0, v___x_1013_);
v___x_1015_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1007_, v___x_994_, v___x_1014_, v___f_1012_);
v___x_1016_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1007_, v___x_994_, v___x_1015_, v___f_1003_);
return v___x_1016_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__19___boxed(lean_object** _args){
lean_object* v___f_1017_ = _args[0];
lean_object* v___f_1018_ = _args[1];
lean_object* v_activeConnections_1019_ = _args[2];
lean_object* v_permitAcquired_1020_ = _args[3];
lean_object* v___x_1021_ = _args[4];
lean_object* v_connectionLimit_1022_ = _args[5];
lean_object* v___x_1023_ = _args[6];
lean_object* v___f_1024_ = _args[7];
lean_object* v___x_1025_ = _args[8];
lean_object* v_inst_1026_ = _args[9];
lean_object* v_val_1027_ = _args[10];
lean_object* v_handler_1028_ = _args[11];
lean_object* v_config_1029_ = _args[12];
lean_object* v___f_1030_ = _args[13];
lean_object* v___f_1031_ = _args[14];
lean_object* v___f_1032_ = _args[15];
lean_object* v_extensions_1033_ = _args[16];
lean_object* v___y_1034_ = _args[17];
lean_object* v___y_1035_ = _args[18];
_start:
{
uint8_t v_permitAcquired_boxed_1036_; uint8_t v___x_11824__boxed_1037_; lean_object* v_res_1038_; 
v_permitAcquired_boxed_1036_ = lean_unbox(v_permitAcquired_1020_);
v___x_11824__boxed_1037_ = lean_unbox(v___x_1023_);
v_res_1038_ = l_Std_Http_Server_serve___redArg___lam__19(v___f_1017_, v___f_1018_, v_activeConnections_1019_, v_permitAcquired_boxed_1036_, v___x_1021_, v_connectionLimit_1022_, v___x_11824__boxed_1037_, v___f_1024_, v___x_1025_, v_inst_1026_, v_val_1027_, v_handler_1028_, v_config_1029_, v___f_1030_, v___f_1031_, v___f_1032_, v_extensions_1033_, v___y_1034_);
lean_dec_ref(v___y_1034_);
return v_res_1038_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__20(lean_object* v___f_1039_, lean_object* v___y_1040_, lean_object* v_x_1041_){
_start:
{
if (lean_ptr_tag(v_x_1041_) == 0)
{
lean_object* v_a_1043_; lean_object* v___x_1045_; uint8_t v_isShared_1046_; uint8_t v_isSharedCheck_1051_; 
lean_dec_ref(v___f_1039_);
v_a_1043_ = lean_ctor_get(v_x_1041_, 0);
v_isSharedCheck_1051_ = !lean_is_exclusive(v_x_1041_);
if (v_isSharedCheck_1051_ == 0)
{
v___x_1045_ = v_x_1041_;
v_isShared_1046_ = v_isSharedCheck_1051_;
goto v_resetjp_1044_;
}
else
{
lean_inc(v_a_1043_);
lean_dec(v_x_1041_);
v___x_1045_ = lean_box(0);
v_isShared_1046_ = v_isSharedCheck_1051_;
goto v_resetjp_1044_;
}
v_resetjp_1044_:
{
lean_object* v___x_1048_; 
if (v_isShared_1046_ == 0)
{
v___x_1048_ = v___x_1045_;
goto v_reusejp_1047_;
}
else
{
lean_object* v_reuseFailAlloc_1050_; 
v_reuseFailAlloc_1050_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1050_, 0, v_a_1043_);
v___x_1048_ = v_reuseFailAlloc_1050_;
goto v_reusejp_1047_;
}
v_reusejp_1047_:
{
lean_object* v___x_1049_; 
v___x_1049_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1049_, 0, v___x_1048_);
return v___x_1049_;
}
}
}
else
{
lean_object* v_a_1052_; lean_object* v___x_1053_; 
v_a_1052_ = lean_ctor_get(v_x_1041_, 0);
lean_inc(v_a_1052_);
lean_dec_ref_known(v_x_1041_, 1);
lean_inc_ref(v___y_1040_);
v___x_1053_ = lean_apply_3(v___f_1039_, v_a_1052_, v___y_1040_, lean_box(0));
return v___x_1053_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__20___boxed(lean_object* v___f_1054_, lean_object* v___y_1055_, lean_object* v_x_1056_, lean_object* v___y_1057_){
_start:
{
lean_object* v_res_1058_; 
v_res_1058_ = l_Std_Http_Server_serve___redArg___lam__20(v___f_1054_, v___y_1055_, v_x_1056_);
lean_dec_ref(v___y_1055_);
return v_res_1058_;
}
}
static lean_object* _init_l_Std_Http_Server_serve___redArg___lam__22___closed__0(void){
_start:
{
lean_object* v___x_1059_; lean_object* v___x_1060_; 
v___x_1059_ = l_Std_Http_Extensions_empty;
v___x_1060_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1060_, 0, v___x_1059_);
return v___x_1060_;
}
}
static lean_object* _init_l_Std_Http_Server_serve___redArg___lam__22___closed__1(void){
_start:
{
lean_object* v___x_1061_; lean_object* v___x_1062_; 
v___x_1061_ = lean_obj_once(&l_Std_Http_Server_serve___redArg___lam__22___closed__0, &l_Std_Http_Server_serve___redArg___lam__22___closed__0_once, _init_l_Std_Http_Server_serve___redArg___lam__22___closed__0);
v___x_1062_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1062_, 0, v___x_1061_);
return v___x_1062_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__22(uint8_t v___x_1064_, lean_object* v___f_1065_, lean_object* v___x_1066_, lean_object* v___f_1067_, lean_object* v_x_1068_){
_start:
{
if (lean_ptr_tag(v_x_1068_) == 0)
{
lean_object* v_a_1070_; lean_object* v___x_1072_; uint8_t v_isShared_1073_; uint8_t v_isSharedCheck_1078_; 
lean_dec_ref(v___f_1067_);
lean_dec(v___x_1066_);
lean_dec_ref(v___f_1065_);
v_a_1070_ = lean_ctor_get(v_x_1068_, 0);
v_isSharedCheck_1078_ = !lean_is_exclusive(v_x_1068_);
if (v_isSharedCheck_1078_ == 0)
{
v___x_1072_ = v_x_1068_;
v_isShared_1073_ = v_isSharedCheck_1078_;
goto v_resetjp_1071_;
}
else
{
lean_inc(v_a_1070_);
lean_dec(v_x_1068_);
v___x_1072_ = lean_box(0);
v_isShared_1073_ = v_isSharedCheck_1078_;
goto v_resetjp_1071_;
}
v_resetjp_1071_:
{
lean_object* v___x_1075_; 
if (v_isShared_1073_ == 0)
{
v___x_1075_ = v___x_1072_;
goto v_reusejp_1074_;
}
else
{
lean_object* v_reuseFailAlloc_1077_; 
v_reuseFailAlloc_1077_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1077_, 0, v_a_1070_);
v___x_1075_ = v_reuseFailAlloc_1077_;
goto v_reusejp_1074_;
}
v_reusejp_1074_:
{
lean_object* v___x_1076_; 
v___x_1076_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1076_, 0, v___x_1075_);
return v___x_1076_;
}
}
}
else
{
lean_object* v_a_1079_; 
v_a_1079_ = lean_ctor_get(v_x_1068_, 0);
lean_inc(v_a_1079_);
lean_dec_ref_known(v_x_1068_, 1);
if (lean_obj_tag(v_a_1079_) == 0)
{
lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; 
lean_dec_ref_known(v_a_1079_, 1);
lean_dec_ref(v___f_1067_);
lean_dec(v___x_1066_);
v___x_1080_ = lean_unsigned_to_nat(0u);
v___x_1081_ = lean_obj_once(&l_Std_Http_Server_serve___redArg___lam__22___closed__1, &l_Std_Http_Server_serve___redArg___lam__22___closed__1_once, _init_l_Std_Http_Server_serve___redArg___lam__22___closed__1);
v___x_1082_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1080_, v___x_1064_, v___x_1081_, v___f_1065_);
return v___x_1082_;
}
else
{
lean_object* v_a_1083_; lean_object* v___x_1085_; uint8_t v_isShared_1086_; uint8_t v_isSharedCheck_1098_; 
lean_dec_ref(v___f_1065_);
v_a_1083_ = lean_ctor_get(v_a_1079_, 0);
v_isSharedCheck_1098_ = !lean_is_exclusive(v_a_1079_);
if (v_isSharedCheck_1098_ == 0)
{
v___x_1085_ = v_a_1079_;
v_isShared_1086_ = v_isSharedCheck_1098_;
goto v_resetjp_1084_;
}
else
{
lean_inc(v_a_1083_);
lean_dec(v_a_1079_);
v___x_1085_ = lean_box(0);
v_isShared_1086_ = v_isSharedCheck_1098_;
goto v_resetjp_1084_;
}
v_resetjp_1084_:
{
lean_object* v___x_1087_; lean_object* v_dyn_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1094_; 
v___x_1087_ = l_Std_Http_Extensions_empty;
v_dyn_1088_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_dyn_1088_, 0, v___x_1066_);
lean_ctor_set(v_dyn_1088_, 1, v_a_1083_);
v___x_1089_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___lam__22___closed__2));
v___x_1090_ = l___private_Init_Dynamic_0__Dynamic_typeNameImpl(v_dyn_1088_);
v___x_1091_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v___x_1089_, v___x_1090_, v_dyn_1088_, v___x_1087_);
v___x_1092_ = lean_unsigned_to_nat(0u);
if (v_isShared_1086_ == 0)
{
lean_ctor_set(v___x_1085_, 0, v___x_1091_);
v___x_1094_ = v___x_1085_;
goto v_reusejp_1093_;
}
else
{
lean_object* v_reuseFailAlloc_1097_; 
v_reuseFailAlloc_1097_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1097_, 0, v___x_1091_);
v___x_1094_ = v_reuseFailAlloc_1097_;
goto v_reusejp_1093_;
}
v_reusejp_1093_:
{
lean_object* v___x_1095_; lean_object* v___x_1096_; 
v___x_1095_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1095_, 0, v___x_1094_);
v___x_1096_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1092_, v___x_1064_, v___x_1095_, v___f_1067_);
return v___x_1096_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__22___boxed(lean_object* v___x_1099_, lean_object* v___f_1100_, lean_object* v___x_1101_, lean_object* v___f_1102_, lean_object* v_x_1103_, lean_object* v___y_1104_){
_start:
{
uint8_t v___x_11924__boxed_1105_; lean_object* v_res_1106_; 
v___x_11924__boxed_1105_ = lean_unbox(v___x_1099_);
v_res_1106_ = l_Std_Http_Server_serve___redArg___lam__22(v___x_11924__boxed_1105_, v___f_1100_, v___x_1101_, v___f_1102_, v_x_1103_);
return v_res_1106_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__21(uint8_t v_permitAcquired_1107_, lean_object* v___f_1108_, lean_object* v___x_1109_, lean_object* v___y_1110_, lean_object* v_connectionLimit_1111_, uint8_t v___x_1112_, lean_object* v___f_1113_, lean_object* v___f_1114_, lean_object* v___f_1115_, lean_object* v_activeConnections_1116_, lean_object* v___f_1117_, lean_object* v___x_1118_, lean_object* v_inst_1119_, lean_object* v_handler_1120_, lean_object* v_config_1121_, lean_object* v___f_1122_, lean_object* v___f_1123_, lean_object* v___f_1124_, lean_object* v___x_1125_, lean_object* v_x_1126_){
_start:
{
if (lean_ptr_tag(v_x_1126_) == 0)
{
lean_object* v_a_1128_; lean_object* v___x_1130_; uint8_t v_isShared_1131_; uint8_t v_isSharedCheck_1136_; 
lean_dec(v___x_1125_);
lean_dec_ref(v___f_1124_);
lean_dec_ref(v___f_1123_);
lean_dec_ref(v___f_1122_);
lean_dec_ref(v_config_1121_);
lean_dec(v_handler_1120_);
lean_dec_ref(v_inst_1119_);
lean_dec_ref(v___x_1118_);
lean_dec_ref(v___f_1117_);
lean_dec_ref(v_activeConnections_1116_);
lean_dec_ref(v___f_1115_);
lean_dec_ref(v___f_1114_);
lean_dec_ref(v___f_1113_);
lean_dec(v_connectionLimit_1111_);
lean_dec_ref(v___f_1108_);
v_a_1128_ = lean_ctor_get(v_x_1126_, 0);
v_isSharedCheck_1136_ = !lean_is_exclusive(v_x_1126_);
if (v_isSharedCheck_1136_ == 0)
{
v___x_1130_ = v_x_1126_;
v_isShared_1131_ = v_isSharedCheck_1136_;
goto v_resetjp_1129_;
}
else
{
lean_inc(v_a_1128_);
lean_dec(v_x_1126_);
v___x_1130_ = lean_box(0);
v_isShared_1131_ = v_isSharedCheck_1136_;
goto v_resetjp_1129_;
}
v_resetjp_1129_:
{
lean_object* v___x_1133_; 
if (v_isShared_1131_ == 0)
{
v___x_1133_ = v___x_1130_;
goto v_reusejp_1132_;
}
else
{
lean_object* v_reuseFailAlloc_1135_; 
v_reuseFailAlloc_1135_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1135_, 0, v_a_1128_);
v___x_1133_ = v_reuseFailAlloc_1135_;
goto v_reusejp_1132_;
}
v_reusejp_1132_:
{
lean_object* v___x_1134_; 
v___x_1134_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1134_, 0, v___x_1133_);
return v___x_1134_;
}
}
}
else
{
lean_object* v_a_1137_; lean_object* v___x_1139_; uint8_t v_isShared_1140_; uint8_t v_isSharedCheck_1195_; 
v_a_1137_ = lean_ctor_get(v_x_1126_, 0);
v_isSharedCheck_1195_ = !lean_is_exclusive(v_x_1126_);
if (v_isSharedCheck_1195_ == 0)
{
v___x_1139_ = v_x_1126_;
v_isShared_1140_ = v_isSharedCheck_1195_;
goto v_resetjp_1138_;
}
else
{
lean_inc(v_a_1137_);
lean_dec(v_x_1126_);
v___x_1139_ = lean_box(0);
v_isShared_1140_ = v_isSharedCheck_1195_;
goto v_resetjp_1138_;
}
v_resetjp_1138_:
{
if (!lean_is_scalar(v_a_1137_))
{
lean_object* v_val_1157_; lean_object* v___x_1159_; uint8_t v_isShared_1160_; uint8_t v_isSharedCheck_1194_; 
lean_dec_ref(v___f_1113_);
lean_dec_ref(v___f_1108_);
v_val_1157_ = lean_ctor_get(v_a_1137_, 0);
v_isSharedCheck_1194_ = !lean_is_exclusive(v_a_1137_);
if (v_isSharedCheck_1194_ == 0)
{
v___x_1159_ = v_a_1137_;
v_isShared_1160_ = v_isSharedCheck_1194_;
goto v_resetjp_1158_;
}
else
{
lean_inc(v_val_1157_);
lean_dec(v_a_1137_);
v___x_1159_ = lean_box(0);
v_isShared_1160_ = v_isSharedCheck_1194_;
goto v_resetjp_1158_;
}
v_resetjp_1158_:
{
lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___f_1163_; lean_object* v___f_1164_; lean_object* v___x_1165_; lean_object* v___f_1166_; lean_object* v___x_1167_; lean_object* v_val_1169_; lean_object* v___x_1177_; 
v___x_1161_ = lean_box(v_permitAcquired_1107_);
v___x_1162_ = lean_box(v___x_1112_);
lean_inc(v_val_1157_);
v___f_1163_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__19___boxed), 19, 16);
lean_closure_set(v___f_1163_, 0, v___f_1114_);
lean_closure_set(v___f_1163_, 1, v___f_1115_);
lean_closure_set(v___f_1163_, 2, v_activeConnections_1116_);
lean_closure_set(v___f_1163_, 3, v___x_1161_);
lean_closure_set(v___f_1163_, 4, v___x_1109_);
lean_closure_set(v___f_1163_, 5, v_connectionLimit_1111_);
lean_closure_set(v___f_1163_, 6, v___x_1162_);
lean_closure_set(v___f_1163_, 7, v___f_1117_);
lean_closure_set(v___f_1163_, 8, v___x_1118_);
lean_closure_set(v___f_1163_, 9, v_inst_1119_);
lean_closure_set(v___f_1163_, 10, v_val_1157_);
lean_closure_set(v___f_1163_, 11, v_handler_1120_);
lean_closure_set(v___f_1163_, 12, v_config_1121_);
lean_closure_set(v___f_1163_, 13, v___f_1122_);
lean_closure_set(v___f_1163_, 14, v___f_1123_);
lean_closure_set(v___f_1163_, 15, v___f_1124_);
lean_inc_ref(v___y_1110_);
v___f_1164_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__20___boxed), 4, 2);
lean_closure_set(v___f_1164_, 0, v___f_1163_);
lean_closure_set(v___f_1164_, 1, v___y_1110_);
v___x_1165_ = lean_box(v___x_1112_);
lean_inc_ref(v___f_1164_);
v___f_1166_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__22___boxed), 6, 4);
lean_closure_set(v___f_1166_, 0, v___x_1165_);
lean_closure_set(v___f_1166_, 1, v___f_1164_);
lean_closure_set(v___f_1166_, 2, v___x_1125_);
lean_closure_set(v___f_1166_, 3, v___f_1164_);
v___x_1167_ = lean_unsigned_to_nat(0u);
v___x_1177_ = lean_uv_tcp_getpeername(v_val_1157_);
lean_dec(v_val_1157_);
if (lean_ptr_tag(v___x_1177_) == 0)
{
lean_object* v_a_1178_; lean_object* v___x_1180_; uint8_t v_isShared_1181_; uint8_t v_isSharedCheck_1185_; 
v_a_1178_ = lean_ctor_get(v___x_1177_, 0);
v_isSharedCheck_1185_ = !lean_is_exclusive(v___x_1177_);
if (v_isSharedCheck_1185_ == 0)
{
v___x_1180_ = v___x_1177_;
v_isShared_1181_ = v_isSharedCheck_1185_;
goto v_resetjp_1179_;
}
else
{
lean_inc(v_a_1178_);
lean_dec(v___x_1177_);
v___x_1180_ = lean_box(0);
v_isShared_1181_ = v_isSharedCheck_1185_;
goto v_resetjp_1179_;
}
v_resetjp_1179_:
{
lean_object* v___x_1183_; 
if (v_isShared_1181_ == 0)
{
lean_ctor_set_tag(v___x_1180_, 1);
v___x_1183_ = v___x_1180_;
goto v_reusejp_1182_;
}
else
{
lean_object* v_reuseFailAlloc_1184_; 
v_reuseFailAlloc_1184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1184_, 0, v_a_1178_);
v___x_1183_ = v_reuseFailAlloc_1184_;
goto v_reusejp_1182_;
}
v_reusejp_1182_:
{
v_val_1169_ = v___x_1183_;
goto v___jp_1168_;
}
}
}
else
{
lean_object* v_a_1186_; lean_object* v___x_1188_; uint8_t v_isShared_1189_; uint8_t v_isSharedCheck_1193_; 
v_a_1186_ = lean_ctor_get(v___x_1177_, 0);
v_isSharedCheck_1193_ = !lean_is_exclusive(v___x_1177_);
if (v_isSharedCheck_1193_ == 0)
{
v___x_1188_ = v___x_1177_;
v_isShared_1189_ = v_isSharedCheck_1193_;
goto v_resetjp_1187_;
}
else
{
lean_inc(v_a_1186_);
lean_dec(v___x_1177_);
v___x_1188_ = lean_box(0);
v_isShared_1189_ = v_isSharedCheck_1193_;
goto v_resetjp_1187_;
}
v_resetjp_1187_:
{
lean_object* v___x_1191_; 
if (v_isShared_1189_ == 0)
{
lean_ctor_set_tag(v___x_1188_, 0);
v___x_1191_ = v___x_1188_;
goto v_reusejp_1190_;
}
else
{
lean_object* v_reuseFailAlloc_1192_; 
v_reuseFailAlloc_1192_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1192_, 0, v_a_1186_);
v___x_1191_ = v_reuseFailAlloc_1192_;
goto v_reusejp_1190_;
}
v_reusejp_1190_:
{
v_val_1169_ = v___x_1191_;
goto v___jp_1168_;
}
}
}
v___jp_1168_:
{
lean_object* v___x_1171_; 
if (v_isShared_1140_ == 0)
{
lean_ctor_set(v___x_1139_, 0, v_val_1169_);
v___x_1171_ = v___x_1139_;
goto v_reusejp_1170_;
}
else
{
lean_object* v_reuseFailAlloc_1176_; 
v_reuseFailAlloc_1176_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1176_, 0, v_val_1169_);
v___x_1171_ = v_reuseFailAlloc_1176_;
goto v_reusejp_1170_;
}
v_reusejp_1170_:
{
lean_object* v___x_1173_; 
if (v_isShared_1160_ == 0)
{
lean_ctor_set_tag(v___x_1159_, 0);
lean_ctor_set(v___x_1159_, 0, v___x_1171_);
v___x_1173_ = v___x_1159_;
goto v_reusejp_1172_;
}
else
{
lean_object* v_reuseFailAlloc_1175_; 
v_reuseFailAlloc_1175_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1175_, 0, v___x_1171_);
v___x_1173_ = v_reuseFailAlloc_1175_;
goto v_reusejp_1172_;
}
v_reusejp_1172_:
{
lean_object* v___x_1174_; 
v___x_1174_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1167_, v___x_1112_, v___x_1173_, v___f_1166_);
return v___x_1174_;
}
}
}
}
}
else
{
lean_dec(v___x_1125_);
lean_dec_ref(v___f_1124_);
lean_dec_ref(v___f_1123_);
lean_dec_ref(v___f_1122_);
lean_dec_ref(v_config_1121_);
lean_dec(v_handler_1120_);
lean_dec_ref(v_inst_1119_);
lean_dec_ref(v___x_1118_);
lean_dec_ref(v___f_1117_);
lean_dec_ref(v_activeConnections_1116_);
lean_dec_ref(v___f_1115_);
lean_dec_ref(v___f_1114_);
if (v_permitAcquired_1107_ == 0)
{
lean_object* v___x_1141_; 
lean_del_object(v___x_1139_);
lean_dec_ref(v___f_1113_);
lean_dec(v_connectionLimit_1111_);
lean_inc_ref(v___y_1110_);
v___x_1141_ = lean_apply_3(v___f_1108_, v___x_1109_, v___y_1110_, lean_box(0));
return v___x_1141_;
}
else
{
if (lean_obj_tag(v_connectionLimit_1111_) == 1)
{
lean_object* v_val_1142_; lean_object* v___x_1144_; uint8_t v_isShared_1145_; uint8_t v_isSharedCheck_1155_; 
lean_dec_ref(v___f_1108_);
v_val_1142_ = lean_ctor_get(v_connectionLimit_1111_, 0);
v_isSharedCheck_1155_ = !lean_is_exclusive(v_connectionLimit_1111_);
if (v_isSharedCheck_1155_ == 0)
{
v___x_1144_ = v_connectionLimit_1111_;
v_isShared_1145_ = v_isSharedCheck_1155_;
goto v_resetjp_1143_;
}
else
{
lean_inc(v_val_1142_);
lean_dec(v_connectionLimit_1111_);
v___x_1144_ = lean_box(0);
v_isShared_1145_ = v_isSharedCheck_1155_;
goto v_resetjp_1143_;
}
v_resetjp_1143_:
{
lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1149_; 
v___x_1146_ = lean_unsigned_to_nat(0u);
v___x_1147_ = l_Std_Semaphore_release(v_val_1142_);
if (v_isShared_1140_ == 0)
{
lean_ctor_set(v___x_1139_, 0, v___x_1147_);
v___x_1149_ = v___x_1139_;
goto v_reusejp_1148_;
}
else
{
lean_object* v_reuseFailAlloc_1154_; 
v_reuseFailAlloc_1154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1154_, 0, v___x_1147_);
v___x_1149_ = v_reuseFailAlloc_1154_;
goto v_reusejp_1148_;
}
v_reusejp_1148_:
{
lean_object* v___x_1151_; 
if (v_isShared_1145_ == 0)
{
lean_ctor_set_tag(v___x_1144_, 0);
lean_ctor_set(v___x_1144_, 0, v___x_1149_);
v___x_1151_ = v___x_1144_;
goto v_reusejp_1150_;
}
else
{
lean_object* v_reuseFailAlloc_1153_; 
v_reuseFailAlloc_1153_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1153_, 0, v___x_1149_);
v___x_1151_ = v_reuseFailAlloc_1153_;
goto v_reusejp_1150_;
}
v_reusejp_1150_:
{
lean_object* v___x_1152_; 
v___x_1152_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1146_, v___x_1112_, v___x_1151_, v___f_1113_);
return v___x_1152_;
}
}
}
}
else
{
lean_object* v___x_1156_; 
lean_del_object(v___x_1139_);
lean_dec_ref(v___f_1113_);
lean_dec(v_connectionLimit_1111_);
lean_inc_ref(v___y_1110_);
v___x_1156_ = lean_apply_3(v___f_1108_, v___x_1109_, v___y_1110_, lean_box(0));
return v___x_1156_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__21___boxed(lean_object** _args){
lean_object* v_permitAcquired_1196_ = _args[0];
lean_object* v___f_1197_ = _args[1];
lean_object* v___x_1198_ = _args[2];
lean_object* v___y_1199_ = _args[3];
lean_object* v_connectionLimit_1200_ = _args[4];
lean_object* v___x_1201_ = _args[5];
lean_object* v___f_1202_ = _args[6];
lean_object* v___f_1203_ = _args[7];
lean_object* v___f_1204_ = _args[8];
lean_object* v_activeConnections_1205_ = _args[9];
lean_object* v___f_1206_ = _args[10];
lean_object* v___x_1207_ = _args[11];
lean_object* v_inst_1208_ = _args[12];
lean_object* v_handler_1209_ = _args[13];
lean_object* v_config_1210_ = _args[14];
lean_object* v___f_1211_ = _args[15];
lean_object* v___f_1212_ = _args[16];
lean_object* v___f_1213_ = _args[17];
lean_object* v___x_1214_ = _args[18];
lean_object* v_x_1215_ = _args[19];
lean_object* v___y_1216_ = _args[20];
_start:
{
uint8_t v_permitAcquired_boxed_1217_; uint8_t v___x_12007__boxed_1218_; lean_object* v_res_1219_; 
v_permitAcquired_boxed_1217_ = lean_unbox(v_permitAcquired_1196_);
v___x_12007__boxed_1218_ = lean_unbox(v___x_1201_);
v_res_1219_ = l_Std_Http_Server_serve___redArg___lam__21(v_permitAcquired_boxed_1217_, v___f_1197_, v___x_1198_, v___y_1199_, v_connectionLimit_1200_, v___x_12007__boxed_1218_, v___f_1202_, v___f_1203_, v___f_1204_, v_activeConnections_1205_, v___f_1206_, v___x_1207_, v_inst_1208_, v_handler_1209_, v_config_1210_, v___f_1211_, v___f_1212_, v___f_1213_, v___x_1214_, v_x_1215_);
lean_dec_ref(v___y_1199_);
return v_res_1219_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__23(lean_object* v_a_1220_, lean_object* v___f_1221_, lean_object* v___f_1222_, uint8_t v___x_1223_, lean_object* v___f_1224_, lean_object* v_x_1225_){
_start:
{
if (lean_ptr_tag(v_x_1225_) == 0)
{
lean_object* v_a_1227_; lean_object* v___x_1229_; uint8_t v_isShared_1230_; uint8_t v_isSharedCheck_1235_; 
lean_dec_ref(v___f_1224_);
lean_dec_ref(v___f_1222_);
lean_dec_ref(v___f_1221_);
lean_dec(v_a_1220_);
v_a_1227_ = lean_ctor_get(v_x_1225_, 0);
v_isSharedCheck_1235_ = !lean_is_exclusive(v_x_1225_);
if (v_isSharedCheck_1235_ == 0)
{
v___x_1229_ = v_x_1225_;
v_isShared_1230_ = v_isSharedCheck_1235_;
goto v_resetjp_1228_;
}
else
{
lean_inc(v_a_1227_);
lean_dec(v_x_1225_);
v___x_1229_ = lean_box(0);
v_isShared_1230_ = v_isSharedCheck_1235_;
goto v_resetjp_1228_;
}
v_resetjp_1228_:
{
lean_object* v___x_1232_; 
if (v_isShared_1230_ == 0)
{
v___x_1232_ = v___x_1229_;
goto v_reusejp_1231_;
}
else
{
lean_object* v_reuseFailAlloc_1234_; 
v_reuseFailAlloc_1234_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1234_, 0, v_a_1227_);
v___x_1232_ = v_reuseFailAlloc_1234_;
goto v_reusejp_1231_;
}
v_reusejp_1231_:
{
lean_object* v___x_1233_; 
v___x_1233_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1233_, 0, v___x_1232_);
return v___x_1233_;
}
}
}
else
{
lean_object* v_a_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; 
v_a_1236_ = lean_ctor_get(v_x_1225_, 0);
lean_inc(v_a_1236_);
lean_dec_ref_known(v_x_1225_, 1);
v___x_1237_ = l_Std_Async_TCP_Socket_Server_acceptSelector(v_a_1220_);
v___x_1238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1238_, 0, v___x_1237_);
lean_ctor_set(v___x_1238_, 1, v___f_1221_);
v___x_1239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1239_, 0, v_a_1236_);
lean_ctor_set(v___x_1239_, 1, v___f_1222_);
v___x_1240_ = lean_unsigned_to_nat(2u);
v___x_1241_ = lean_mk_empty_array_with_capacity(v___x_1240_);
v___x_1242_ = lean_array_push(v___x_1241_, v___x_1238_);
v___x_1243_ = lean_array_push(v___x_1242_, v___x_1239_);
v___x_1244_ = lean_unsigned_to_nat(0u);
v___x_1245_ = l_Std_Async_Selectable_one___redArg(v___x_1243_);
v___x_1246_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1244_, v___x_1223_, v___x_1245_, v___f_1224_);
return v___x_1246_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__23___boxed(lean_object* v_a_1247_, lean_object* v___f_1248_, lean_object* v___f_1249_, lean_object* v___x_1250_, lean_object* v___f_1251_, lean_object* v_x_1252_, lean_object* v___y_1253_){
_start:
{
uint8_t v___x_12191__boxed_1254_; lean_object* v_res_1255_; 
v___x_12191__boxed_1254_ = lean_unbox(v___x_1250_);
v_res_1255_ = l_Std_Http_Server_serve___redArg___lam__23(v_a_1247_, v___f_1248_, v___f_1249_, v___x_12191__boxed_1254_, v___f_1251_, v_x_1252_);
return v_res_1255_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__24(lean_object* v___f_1256_, lean_object* v___x_1257_, lean_object* v_connectionLimit_1258_, uint8_t v___x_1259_, lean_object* v___f_1260_, lean_object* v___f_1261_, lean_object* v_activeConnections_1262_, lean_object* v___f_1263_, lean_object* v___x_1264_, lean_object* v_inst_1265_, lean_object* v_handler_1266_, lean_object* v_config_1267_, lean_object* v___f_1268_, lean_object* v___f_1269_, lean_object* v___f_1270_, lean_object* v___x_1271_, lean_object* v_a_1272_, lean_object* v___f_1273_, lean_object* v___f_1274_, lean_object* v___f_1275_, uint8_t v_permitAcquired_1276_, lean_object* v___y_1277_){
_start:
{
lean_object* v___f_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___f_1282_; lean_object* v___x_1283_; lean_object* v___f_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; 
lean_inc_ref_n(v___y_1277_, 3);
lean_inc_ref(v___f_1256_);
v___f_1279_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__9___boxed), 4, 2);
lean_closure_set(v___f_1279_, 0, v___f_1256_);
lean_closure_set(v___f_1279_, 1, v___y_1277_);
v___x_1280_ = lean_box(v_permitAcquired_1276_);
v___x_1281_ = lean_box(v___x_1259_);
v___f_1282_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__21___boxed), 21, 19);
lean_closure_set(v___f_1282_, 0, v___x_1280_);
lean_closure_set(v___f_1282_, 1, v___f_1256_);
lean_closure_set(v___f_1282_, 2, v___x_1257_);
lean_closure_set(v___f_1282_, 3, v___y_1277_);
lean_closure_set(v___f_1282_, 4, v_connectionLimit_1258_);
lean_closure_set(v___f_1282_, 5, v___x_1281_);
lean_closure_set(v___f_1282_, 6, v___f_1279_);
lean_closure_set(v___f_1282_, 7, v___f_1260_);
lean_closure_set(v___f_1282_, 8, v___f_1261_);
lean_closure_set(v___f_1282_, 9, v_activeConnections_1262_);
lean_closure_set(v___f_1282_, 10, v___f_1263_);
lean_closure_set(v___f_1282_, 11, v___x_1264_);
lean_closure_set(v___f_1282_, 12, v_inst_1265_);
lean_closure_set(v___f_1282_, 13, v_handler_1266_);
lean_closure_set(v___f_1282_, 14, v_config_1267_);
lean_closure_set(v___f_1282_, 15, v___f_1268_);
lean_closure_set(v___f_1282_, 16, v___f_1269_);
lean_closure_set(v___f_1282_, 17, v___f_1270_);
lean_closure_set(v___f_1282_, 18, v___x_1271_);
v___x_1283_ = lean_box(v___x_1259_);
v___f_1284_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__23___boxed), 7, 5);
lean_closure_set(v___f_1284_, 0, v_a_1272_);
lean_closure_set(v___f_1284_, 1, v___f_1273_);
lean_closure_set(v___f_1284_, 2, v___f_1274_);
lean_closure_set(v___f_1284_, 3, v___x_1283_);
lean_closure_set(v___f_1284_, 4, v___f_1282_);
v___x_1285_ = lean_unsigned_to_nat(0u);
v___x_1286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1286_, 0, v___y_1277_);
v___x_1287_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1287_, 0, v___x_1286_);
v___x_1288_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1285_, v___x_1259_, v___x_1287_, v___f_1275_);
v___x_1289_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1285_, v___x_1259_, v___x_1288_, v___f_1284_);
return v___x_1289_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__24___boxed(lean_object** _args){
lean_object* v___f_1290_ = _args[0];
lean_object* v___x_1291_ = _args[1];
lean_object* v_connectionLimit_1292_ = _args[2];
lean_object* v___x_1293_ = _args[3];
lean_object* v___f_1294_ = _args[4];
lean_object* v___f_1295_ = _args[5];
lean_object* v_activeConnections_1296_ = _args[6];
lean_object* v___f_1297_ = _args[7];
lean_object* v___x_1298_ = _args[8];
lean_object* v_inst_1299_ = _args[9];
lean_object* v_handler_1300_ = _args[10];
lean_object* v_config_1301_ = _args[11];
lean_object* v___f_1302_ = _args[12];
lean_object* v___f_1303_ = _args[13];
lean_object* v___f_1304_ = _args[14];
lean_object* v___x_1305_ = _args[15];
lean_object* v_a_1306_ = _args[16];
lean_object* v___f_1307_ = _args[17];
lean_object* v___f_1308_ = _args[18];
lean_object* v___f_1309_ = _args[19];
lean_object* v_permitAcquired_1310_ = _args[20];
lean_object* v___y_1311_ = _args[21];
lean_object* v___y_1312_ = _args[22];
_start:
{
uint8_t v___x_12251__boxed_1313_; uint8_t v_permitAcquired_boxed_1314_; lean_object* v_res_1315_; 
v___x_12251__boxed_1313_ = lean_unbox(v___x_1293_);
v_permitAcquired_boxed_1314_ = lean_unbox(v_permitAcquired_1310_);
v_res_1315_ = l_Std_Http_Server_serve___redArg___lam__24(v___f_1290_, v___x_1291_, v_connectionLimit_1292_, v___x_12251__boxed_1313_, v___f_1294_, v___f_1295_, v_activeConnections_1296_, v___f_1297_, v___x_1298_, v_inst_1299_, v_handler_1300_, v_config_1301_, v___f_1302_, v___f_1303_, v___f_1304_, v___x_1305_, v_a_1306_, v___f_1307_, v___f_1308_, v___f_1309_, v_permitAcquired_boxed_1314_, v___y_1311_);
lean_dec_ref(v___y_1311_);
return v_res_1315_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__25(lean_object* v___f_1316_, lean_object* v___y_1317_, lean_object* v_x_1318_){
_start:
{
if (lean_ptr_tag(v_x_1318_) == 0)
{
lean_object* v_a_1320_; lean_object* v___x_1322_; uint8_t v_isShared_1323_; uint8_t v_isSharedCheck_1328_; 
lean_dec_ref(v___y_1317_);
lean_dec_ref(v___f_1316_);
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
v___x_1330_ = lean_apply_3(v___f_1316_, v_a_1329_, v___y_1317_, lean_box(0));
return v___x_1330_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__25___boxed(lean_object* v___f_1331_, lean_object* v___y_1332_, lean_object* v_x_1333_, lean_object* v___y_1334_){
_start:
{
lean_object* v_res_1335_; 
v_res_1335_ = l_Std_Http_Server_serve___redArg___lam__25(v___f_1331_, v___y_1332_, v_x_1333_);
return v_res_1335_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__27(uint8_t v___x_1336_, uint8_t v___x_1337_, lean_object* v___f_1338_, lean_object* v_x_1339_){
_start:
{
if (lean_ptr_tag(v_x_1339_) == 0)
{
lean_object* v_a_1341_; lean_object* v___x_1343_; uint8_t v_isShared_1344_; uint8_t v_isSharedCheck_1349_; 
lean_dec_ref(v___f_1338_);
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
lean_object* v___x_1351_; uint8_t v_isShared_1352_; uint8_t v_isSharedCheck_1360_; 
v_isSharedCheck_1360_ = !lean_is_exclusive(v_x_1339_);
if (v_isSharedCheck_1360_ == 0)
{
lean_object* v_unused_1361_; 
v_unused_1361_ = lean_ctor_get(v_x_1339_, 0);
lean_dec(v_unused_1361_);
v___x_1351_ = v_x_1339_;
v_isShared_1352_ = v_isSharedCheck_1360_;
goto v_resetjp_1350_;
}
else
{
lean_dec(v_x_1339_);
v___x_1351_ = lean_box(0);
v_isShared_1352_ = v_isSharedCheck_1360_;
goto v_resetjp_1350_;
}
v_resetjp_1350_:
{
lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1356_; 
v___x_1353_ = lean_unsigned_to_nat(0u);
v___x_1354_ = lean_box(v___x_1336_);
if (v_isShared_1352_ == 0)
{
lean_ctor_set(v___x_1351_, 0, v___x_1354_);
v___x_1356_ = v___x_1351_;
goto v_reusejp_1355_;
}
else
{
lean_object* v_reuseFailAlloc_1359_; 
v_reuseFailAlloc_1359_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1359_, 0, v___x_1354_);
v___x_1356_ = v_reuseFailAlloc_1359_;
goto v_reusejp_1355_;
}
v_reusejp_1355_:
{
lean_object* v___x_1357_; lean_object* v___x_1358_; 
v___x_1357_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1357_, 0, v___x_1356_);
v___x_1358_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1353_, v___x_1337_, v___x_1357_, v___f_1338_);
return v___x_1358_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__27___boxed(lean_object* v___x_1362_, lean_object* v___x_1363_, lean_object* v___f_1364_, lean_object* v_x_1365_, lean_object* v___y_1366_){
_start:
{
uint8_t v___x_12359__boxed_1367_; uint8_t v___x_12360__boxed_1368_; lean_object* v_res_1369_; 
v___x_12359__boxed_1367_ = lean_unbox(v___x_1362_);
v___x_12360__boxed_1368_ = lean_unbox(v___x_1363_);
v_res_1369_ = l_Std_Http_Server_serve___redArg___lam__27(v___x_12359__boxed_1367_, v___x_12360__boxed_1368_, v___f_1364_, v_x_1365_);
return v_res_1369_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__26(lean_object* v___f_1370_, uint8_t v___x_1371_, uint8_t v___x_1372_, lean_object* v___f_1373_, lean_object* v_x_1374_){
_start:
{
if (lean_ptr_tag(v_x_1374_) == 0)
{
lean_object* v_a_1376_; lean_object* v___x_1378_; uint8_t v_isShared_1379_; uint8_t v_isSharedCheck_1384_; 
lean_dec_ref(v___f_1373_);
lean_dec_ref(v___f_1370_);
v_a_1376_ = lean_ctor_get(v_x_1374_, 0);
v_isSharedCheck_1384_ = !lean_is_exclusive(v_x_1374_);
if (v_isSharedCheck_1384_ == 0)
{
v___x_1378_ = v_x_1374_;
v_isShared_1379_ = v_isSharedCheck_1384_;
goto v_resetjp_1377_;
}
else
{
lean_inc(v_a_1376_);
lean_dec(v_x_1374_);
v___x_1378_ = lean_box(0);
v_isShared_1379_ = v_isSharedCheck_1384_;
goto v_resetjp_1377_;
}
v_resetjp_1377_:
{
lean_object* v___x_1381_; 
if (v_isShared_1379_ == 0)
{
v___x_1381_ = v___x_1378_;
goto v_reusejp_1380_;
}
else
{
lean_object* v_reuseFailAlloc_1383_; 
v_reuseFailAlloc_1383_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1383_, 0, v_a_1376_);
v___x_1381_ = v_reuseFailAlloc_1383_;
goto v_reusejp_1380_;
}
v_reusejp_1380_:
{
lean_object* v___x_1382_; 
v___x_1382_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1382_, 0, v___x_1381_);
return v___x_1382_;
}
}
}
else
{
lean_object* v_a_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; 
v_a_1385_ = lean_ctor_get(v_x_1374_, 0);
lean_inc(v_a_1385_);
lean_dec_ref_known(v_x_1374_, 1);
v___x_1386_ = lean_unsigned_to_nat(0u);
v___x_1387_ = l_IO_Promise_result_x21___redArg(v_a_1385_);
lean_dec(v_a_1385_);
v___x_1388_ = lean_task_map(v___f_1370_, v___x_1387_, v___x_1386_, v___x_1371_);
v___x_1389_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1389_, 0, v___x_1388_);
v___x_1390_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1386_, v___x_1372_, v___x_1389_, v___f_1373_);
return v___x_1390_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__26___boxed(lean_object* v___f_1391_, lean_object* v___x_1392_, lean_object* v___x_1393_, lean_object* v___f_1394_, lean_object* v_x_1395_, lean_object* v___y_1396_){
_start:
{
uint8_t v___x_12418__boxed_1397_; uint8_t v___x_12419__boxed_1398_; lean_object* v_res_1399_; 
v___x_12418__boxed_1397_ = lean_unbox(v___x_1392_);
v___x_12419__boxed_1398_ = lean_unbox(v___x_1393_);
v_res_1399_ = l_Std_Http_Server_serve___redArg___lam__26(v___f_1391_, v___x_12418__boxed_1397_, v___x_12419__boxed_1398_, v___f_1394_, v_x_1395_);
return v_res_1399_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__28(lean_object* v_connectionLimit_1400_, uint8_t v___x_1401_, lean_object* v___f_1402_, lean_object* v___f_1403_, lean_object* v___f_1404_, lean_object* v_u_1405_, lean_object* v_b_1406_){
_start:
{
if (lean_obj_tag(v_connectionLimit_1400_) == 1)
{
lean_object* v_val_1408_; lean_object* v___x_1410_; uint8_t v_isShared_1411_; uint8_t v_isSharedCheck_1426_; 
lean_dec_ref(v___f_1404_);
v_val_1408_ = lean_ctor_get(v_connectionLimit_1400_, 0);
v_isSharedCheck_1426_ = !lean_is_exclusive(v_connectionLimit_1400_);
if (v_isSharedCheck_1426_ == 0)
{
v___x_1410_ = v_connectionLimit_1400_;
v_isShared_1411_ = v_isSharedCheck_1426_;
goto v_resetjp_1409_;
}
else
{
lean_inc(v_val_1408_);
lean_dec(v_connectionLimit_1400_);
v___x_1410_ = lean_box(0);
v_isShared_1411_ = v_isSharedCheck_1426_;
goto v_resetjp_1409_;
}
v_resetjp_1409_:
{
uint8_t v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___f_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___f_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1422_; 
v___x_1412_ = 1;
v___x_1413_ = lean_box(v___x_1412_);
v___x_1414_ = lean_box(v___x_1401_);
v___f_1415_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__27___boxed), 5, 3);
lean_closure_set(v___f_1415_, 0, v___x_1413_);
lean_closure_set(v___f_1415_, 1, v___x_1414_);
lean_closure_set(v___f_1415_, 2, v___f_1402_);
v___x_1416_ = lean_box(v___x_1412_);
v___x_1417_ = lean_box(v___x_1401_);
v___f_1418_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__26___boxed), 6, 4);
lean_closure_set(v___f_1418_, 0, v___f_1403_);
lean_closure_set(v___f_1418_, 1, v___x_1416_);
lean_closure_set(v___f_1418_, 2, v___x_1417_);
lean_closure_set(v___f_1418_, 3, v___f_1415_);
v___x_1419_ = lean_unsigned_to_nat(0u);
v___x_1420_ = l_Std_Semaphore_acquire(v_val_1408_);
if (v_isShared_1411_ == 0)
{
lean_ctor_set(v___x_1410_, 0, v___x_1420_);
v___x_1422_ = v___x_1410_;
goto v_reusejp_1421_;
}
else
{
lean_object* v_reuseFailAlloc_1425_; 
v_reuseFailAlloc_1425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1425_, 0, v___x_1420_);
v___x_1422_ = v_reuseFailAlloc_1425_;
goto v_reusejp_1421_;
}
v_reusejp_1421_:
{
lean_object* v___x_1423_; lean_object* v___x_1424_; 
v___x_1423_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1423_, 0, v___x_1422_);
v___x_1424_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1419_, v___x_1401_, v___x_1423_, v___f_1418_);
return v___x_1424_;
}
}
}
else
{
lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; 
lean_dec_ref(v___f_1403_);
lean_dec_ref(v___f_1402_);
lean_dec(v_connectionLimit_1400_);
v___x_1427_ = lean_unsigned_to_nat(0u);
v___x_1428_ = lean_box(v___x_1401_);
v___x_1429_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1429_, 0, v___x_1428_);
v___x_1430_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1430_, 0, v___x_1429_);
v___x_1431_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1427_, v___x_1401_, v___x_1430_, v___f_1404_);
return v___x_1431_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__28___boxed(lean_object* v_connectionLimit_1432_, lean_object* v___x_1433_, lean_object* v___f_1434_, lean_object* v___f_1435_, lean_object* v___f_1436_, lean_object* v_u_1437_, lean_object* v_b_1438_, lean_object* v___y_1439_){
_start:
{
uint8_t v___x_12465__boxed_1440_; lean_object* v_res_1441_; 
v___x_12465__boxed_1440_ = lean_unbox(v___x_1433_);
v_res_1441_ = l_Std_Http_Server_serve___redArg___lam__28(v_connectionLimit_1432_, v___x_12465__boxed_1440_, v___f_1434_, v___f_1435_, v___f_1436_, v_u_1437_, v_b_1438_);
return v_res_1441_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__29(lean_object* v___f_1442_, lean_object* v_connectionLimit_1443_, uint8_t v___x_1444_, lean_object* v___f_1445_, lean_object* v___f_1446_, lean_object* v___x_1447_, lean_object* v___f_1448_, lean_object* v___y_1449_){
_start:
{
lean_object* v___f_1451_; lean_object* v___x_1452_; lean_object* v___f_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; 
v___f_1451_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__25___boxed), 4, 2);
lean_closure_set(v___f_1451_, 0, v___f_1442_);
lean_closure_set(v___f_1451_, 1, v___y_1449_);
v___x_1452_ = lean_box(v___x_1444_);
lean_inc_ref(v___f_1451_);
v___f_1453_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__28___boxed), 8, 5);
lean_closure_set(v___f_1453_, 0, v_connectionLimit_1443_);
lean_closure_set(v___f_1453_, 1, v___x_1452_);
lean_closure_set(v___f_1453_, 2, v___f_1451_);
lean_closure_set(v___f_1453_, 3, v___f_1445_);
lean_closure_set(v___f_1453_, 4, v___f_1451_);
v___x_1454_ = lean_unsigned_to_nat(0u);
v___x_1455_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_1446_, v___f_1453_, v___x_1454_, v___x_1447_, v___x_1447_);
v___x_1456_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1454_, v___x_1444_, v___x_1455_, v___f_1448_);
return v___x_1456_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__29___boxed(lean_object* v___f_1457_, lean_object* v_connectionLimit_1458_, lean_object* v___x_1459_, lean_object* v___f_1460_, lean_object* v___f_1461_, lean_object* v___x_1462_, lean_object* v___f_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_){
_start:
{
uint8_t v___x_12529__boxed_1466_; lean_object* v_res_1467_; 
v___x_12529__boxed_1466_ = lean_unbox(v___x_1459_);
v_res_1467_ = l_Std_Http_Server_serve___redArg___lam__29(v___f_1457_, v_connectionLimit_1458_, v___x_12529__boxed_1466_, v___f_1460_, v___f_1461_, v___x_1462_, v___f_1463_, v___y_1464_);
return v_res_1467_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__30(lean_object* v___f_1474_, lean_object* v___f_1475_, lean_object* v___x_1476_, lean_object* v_inst_1477_, lean_object* v_handler_1478_, lean_object* v_config_1479_, lean_object* v___f_1480_, lean_object* v___f_1481_, lean_object* v___x_1482_, lean_object* v_a_1483_, lean_object* v___f_1484_, lean_object* v___f_1485_, lean_object* v___f_1486_, lean_object* v___f_1487_, lean_object* v___f_1488_, lean_object* v_x_1489_){
_start:
{
if (lean_ptr_tag(v_x_1489_) == 0)
{
lean_object* v___x_1491_; 
lean_dec_ref(v___f_1488_);
lean_dec_ref(v___f_1487_);
lean_dec_ref(v___f_1486_);
lean_dec_ref(v___f_1485_);
lean_dec_ref(v___f_1484_);
lean_dec(v_a_1483_);
lean_dec(v___x_1482_);
lean_dec_ref(v___f_1481_);
lean_dec_ref(v___f_1480_);
lean_dec_ref(v_config_1479_);
lean_dec(v_handler_1478_);
lean_dec_ref(v_inst_1477_);
lean_dec_ref(v___x_1476_);
lean_dec_ref(v___f_1475_);
lean_dec_ref(v___f_1474_);
v___x_1491_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1491_, 0, v_x_1489_);
return v___x_1491_;
}
else
{
lean_object* v_a_1492_; lean_object* v_context_1493_; lean_object* v_activeConnections_1494_; lean_object* v_connectionLimit_1495_; lean_object* v_shutdownDone_1496_; lean_object* v___f_1497_; lean_object* v___f_1498_; lean_object* v___f_1499_; uint8_t v___x_1500_; lean_object* v___x_1501_; lean_object* v___f_1502_; lean_object* v___f_1503_; lean_object* v___f_1504_; lean_object* v___x_1505_; lean_object* v___f_1506_; lean_object* v___x_1507_; lean_object* v___f_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; 
v_a_1492_ = lean_ctor_get(v_x_1489_, 0);
lean_inc_n(v_a_1492_, 2);
v_context_1493_ = lean_ctor_get(v_a_1492_, 0);
lean_inc_ref_n(v_context_1493_, 2);
v_activeConnections_1494_ = lean_ctor_get(v_a_1492_, 1);
v_connectionLimit_1495_ = lean_ctor_get(v_a_1492_, 2);
v_shutdownDone_1496_ = lean_ctor_get(v_a_1492_, 3);
v___f_1497_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__5___boxed), 3, 1);
lean_closure_set(v___f_1497_, 0, v_x_1489_);
lean_inc_ref(v_shutdownDone_1496_);
v___f_1498_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__3___boxed), 4, 2);
lean_closure_set(v___f_1498_, 0, v_context_1493_);
lean_closure_set(v___f_1498_, 1, v_shutdownDone_1496_);
v___f_1499_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__4___boxed), 5, 1);
lean_closure_set(v___f_1499_, 0, v___f_1498_);
v___x_1500_ = 0;
v___x_1501_ = lean_box(0);
v___f_1502_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___lam__30___closed__0));
v___f_1503_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___lam__30___closed__1));
v___f_1504_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___lam__30___closed__2));
v___x_1505_ = lean_box(v___x_1500_);
lean_inc_ref(v_activeConnections_1494_);
lean_inc_n(v_connectionLimit_1495_, 2);
v___f_1506_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__24___boxed), 23, 20);
lean_closure_set(v___f_1506_, 0, v___f_1503_);
lean_closure_set(v___f_1506_, 1, v___x_1501_);
lean_closure_set(v___f_1506_, 2, v_connectionLimit_1495_);
lean_closure_set(v___f_1506_, 3, v___x_1505_);
lean_closure_set(v___f_1506_, 4, v___f_1474_);
lean_closure_set(v___f_1506_, 5, v___f_1499_);
lean_closure_set(v___f_1506_, 6, v_activeConnections_1494_);
lean_closure_set(v___f_1506_, 7, v___f_1475_);
lean_closure_set(v___f_1506_, 8, v___x_1476_);
lean_closure_set(v___f_1506_, 9, v_inst_1477_);
lean_closure_set(v___f_1506_, 10, v_handler_1478_);
lean_closure_set(v___f_1506_, 11, v_config_1479_);
lean_closure_set(v___f_1506_, 12, v___f_1480_);
lean_closure_set(v___f_1506_, 13, v___f_1481_);
lean_closure_set(v___f_1506_, 14, v___f_1504_);
lean_closure_set(v___f_1506_, 15, v___x_1482_);
lean_closure_set(v___f_1506_, 16, v_a_1483_);
lean_closure_set(v___f_1506_, 17, v___f_1484_);
lean_closure_set(v___f_1506_, 18, v___f_1485_);
lean_closure_set(v___f_1506_, 19, v___f_1486_);
v___x_1507_ = lean_box(v___x_1500_);
v___f_1508_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__29___boxed), 9, 7);
lean_closure_set(v___f_1508_, 0, v___f_1506_);
lean_closure_set(v___f_1508_, 1, v_connectionLimit_1495_);
lean_closure_set(v___f_1508_, 2, v___x_1507_);
lean_closure_set(v___f_1508_, 3, v___f_1487_);
lean_closure_set(v___f_1508_, 4, v___f_1502_);
lean_closure_set(v___f_1508_, 5, v___x_1501_);
lean_closure_set(v___f_1508_, 6, v___f_1488_);
v___x_1509_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___boxed), 5, 3);
lean_closure_set(v___x_1509_, 0, lean_box(0));
lean_closure_set(v___x_1509_, 1, v_a_1492_);
lean_closure_set(v___x_1509_, 2, v___f_1508_);
v___x_1510_ = lean_box(v___x_1500_);
v___x_1511_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___boxed), 6, 5);
lean_closure_set(v___x_1511_, 0, lean_box(0));
lean_closure_set(v___x_1511_, 1, v_a_1492_);
lean_closure_set(v___x_1511_, 2, v___x_1510_);
lean_closure_set(v___x_1511_, 3, v___x_1509_);
lean_closure_set(v___x_1511_, 4, v_context_1493_);
v___x_1512_ = lean_unsigned_to_nat(0u);
v___x_1513_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1513_, 0, lean_box(0));
lean_closure_set(v___x_1513_, 1, v___x_1511_);
v___x_1514_ = lean_io_as_task(v___x_1513_, v___x_1512_);
lean_dec_ref(v___x_1514_);
v___x_1515_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__0___closed__1));
v___x_1516_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1512_, v___x_1500_, v___x_1515_, v___f_1497_);
return v___x_1516_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__30___boxed(lean_object** _args){
lean_object* v___f_1517_ = _args[0];
lean_object* v___f_1518_ = _args[1];
lean_object* v___x_1519_ = _args[2];
lean_object* v_inst_1520_ = _args[3];
lean_object* v_handler_1521_ = _args[4];
lean_object* v_config_1522_ = _args[5];
lean_object* v___f_1523_ = _args[6];
lean_object* v___f_1524_ = _args[7];
lean_object* v___x_1525_ = _args[8];
lean_object* v_a_1526_ = _args[9];
lean_object* v___f_1527_ = _args[10];
lean_object* v___f_1528_ = _args[11];
lean_object* v___f_1529_ = _args[12];
lean_object* v___f_1530_ = _args[13];
lean_object* v___f_1531_ = _args[14];
lean_object* v_x_1532_ = _args[15];
lean_object* v___y_1533_ = _args[16];
_start:
{
lean_object* v_res_1534_; 
v_res_1534_ = l_Std_Http_Server_serve___redArg___lam__30(v___f_1517_, v___f_1518_, v___x_1519_, v_inst_1520_, v_handler_1521_, v_config_1522_, v___f_1523_, v___f_1524_, v___x_1525_, v_a_1526_, v___f_1527_, v___f_1528_, v___f_1529_, v___f_1530_, v___f_1531_, v_x_1532_);
return v_res_1534_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__31(lean_object* v___f_1535_, lean_object* v_config_1536_, lean_object* v_x_1537_){
_start:
{
if (lean_ptr_tag(v_x_1537_) == 0)
{
lean_object* v_a_1539_; lean_object* v___x_1541_; uint8_t v_isShared_1542_; uint8_t v_isSharedCheck_1547_; 
lean_dec_ref(v_config_1536_);
lean_dec_ref(v___f_1535_);
v_a_1539_ = lean_ctor_get(v_x_1537_, 0);
v_isSharedCheck_1547_ = !lean_is_exclusive(v_x_1537_);
if (v_isSharedCheck_1547_ == 0)
{
v___x_1541_ = v_x_1537_;
v_isShared_1542_ = v_isSharedCheck_1547_;
goto v_resetjp_1540_;
}
else
{
lean_inc(v_a_1539_);
lean_dec(v_x_1537_);
v___x_1541_ = lean_box(0);
v_isShared_1542_ = v_isSharedCheck_1547_;
goto v_resetjp_1540_;
}
v_resetjp_1540_:
{
lean_object* v___x_1544_; 
if (v_isShared_1542_ == 0)
{
v___x_1544_ = v___x_1541_;
goto v_reusejp_1543_;
}
else
{
lean_object* v_reuseFailAlloc_1546_; 
v_reuseFailAlloc_1546_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1546_, 0, v_a_1539_);
v___x_1544_ = v_reuseFailAlloc_1546_;
goto v_reusejp_1543_;
}
v_reusejp_1543_:
{
lean_object* v___x_1545_; 
v___x_1545_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1545_, 0, v___x_1544_);
return v___x_1545_;
}
}
}
else
{
lean_object* v_a_1548_; lean_object* v___x_1550_; uint8_t v_isShared_1551_; uint8_t v_isSharedCheck_1564_; 
v_a_1548_ = lean_ctor_get(v_x_1537_, 0);
v_isSharedCheck_1564_ = !lean_is_exclusive(v_x_1537_);
if (v_isSharedCheck_1564_ == 0)
{
v___x_1550_ = v_x_1537_;
v_isShared_1551_ = v_isSharedCheck_1564_;
goto v_resetjp_1549_;
}
else
{
lean_inc(v_a_1548_);
lean_dec(v_x_1537_);
v___x_1550_ = lean_box(0);
v_isShared_1551_ = v_isSharedCheck_1564_;
goto v_resetjp_1549_;
}
v_resetjp_1549_:
{
lean_object* v___x_1552_; lean_object* v___x_1553_; uint8_t v___x_1554_; lean_object* v_val_1556_; lean_object* v___y_1559_; uint8_t v___y_1560_; lean_object* v___x_1562_; 
v___x_1552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1552_, 0, v_a_1548_);
v___x_1553_ = lean_unsigned_to_nat(0u);
v___x_1554_ = 0;
{
struct lean_results_1 _res = l_Std_Http_Server_new(v_config_1536_, v___x_1552_);
v___y_1559_ = _res.v0;
v___y_1560_ = _res.v1;
}
if (v_isShared_1551_ == 0)
{
lean_ctor_set(v___x_1550_, 0, v___y_1559_);
v___x_1562_ = v___x_1550_;
goto v_reusejp_1561_;
}
else
{
lean_object* v_reuseFailAlloc_1563_; 
v_reuseFailAlloc_1563_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1563_, 0, v___y_1559_);
v___x_1562_ = v_reuseFailAlloc_1563_;
goto v_reusejp_1561_;
}
v___jp_1555_:
{
lean_object* v___x_1557_; lean_object* v___x_1558_; 
v___x_1557_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1557_, 0, v_val_1556_);
v___x_1558_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1553_, v___x_1554_, v___x_1557_, v___f_1535_);
return v___x_1558_;
}
v_reusejp_1561_:
{
v_val_1556_ = v___x_1562_;
goto v___jp_1555_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__31___boxed(lean_object* v___f_1565_, lean_object* v_config_1566_, lean_object* v_x_1567_, lean_object* v___y_1568_){
_start:
{
lean_object* v_res_1569_; 
v_res_1569_ = l_Std_Http_Server_serve___redArg___lam__31(v___f_1565_, v_config_1566_, v_x_1567_);
return v_res_1569_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__32(lean_object* v___f_1570_, lean_object* v_a_1571_, lean_object* v_x_1572_){
_start:
{
if (lean_ptr_tag(v_x_1572_) == 0)
{
lean_object* v_a_1574_; lean_object* v___x_1576_; uint8_t v_isShared_1577_; uint8_t v_isSharedCheck_1582_; 
lean_dec_ref(v___f_1570_);
v_a_1574_ = lean_ctor_get(v_x_1572_, 0);
v_isSharedCheck_1582_ = !lean_is_exclusive(v_x_1572_);
if (v_isSharedCheck_1582_ == 0)
{
v___x_1576_ = v_x_1572_;
v_isShared_1577_ = v_isSharedCheck_1582_;
goto v_resetjp_1575_;
}
else
{
lean_inc(v_a_1574_);
lean_dec(v_x_1572_);
v___x_1576_ = lean_box(0);
v_isShared_1577_ = v_isSharedCheck_1582_;
goto v_resetjp_1575_;
}
v_resetjp_1575_:
{
lean_object* v___x_1579_; 
if (v_isShared_1577_ == 0)
{
v___x_1579_ = v___x_1576_;
goto v_reusejp_1578_;
}
else
{
lean_object* v_reuseFailAlloc_1581_; 
v_reuseFailAlloc_1581_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1581_, 0, v_a_1574_);
v___x_1579_ = v_reuseFailAlloc_1581_;
goto v_reusejp_1578_;
}
v_reusejp_1578_:
{
lean_object* v___x_1580_; 
v___x_1580_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1580_, 0, v___x_1579_);
return v___x_1580_;
}
}
}
else
{
lean_object* v___x_1584_; uint8_t v_isShared_1585_; uint8_t v_isSharedCheck_1601_; 
v_isSharedCheck_1601_ = !lean_is_exclusive(v_x_1572_);
if (v_isSharedCheck_1601_ == 0)
{
lean_object* v_unused_1602_; 
v_unused_1602_ = lean_ctor_get(v_x_1572_, 0);
lean_dec(v_unused_1602_);
v___x_1584_ = v_x_1572_;
v_isShared_1585_ = v_isSharedCheck_1601_;
goto v_resetjp_1583_;
}
else
{
lean_dec(v_x_1572_);
v___x_1584_ = lean_box(0);
v_isShared_1585_ = v_isSharedCheck_1601_;
goto v_resetjp_1583_;
}
v_resetjp_1583_:
{
lean_object* v___x_1586_; uint8_t v___x_1587_; lean_object* v_val_1589_; lean_object* v___x_1592_; 
v___x_1586_ = lean_unsigned_to_nat(0u);
v___x_1587_ = 0;
v___x_1592_ = lean_uv_tcp_getsockname(v_a_1571_);
if (lean_ptr_tag(v___x_1592_) == 0)
{
lean_object* v_a_1593_; lean_object* v___x_1595_; 
v_a_1593_ = lean_ctor_get(v___x_1592_, 0);
lean_inc(v_a_1593_);
lean_dec_ref_known(v___x_1592_, 1);
if (v_isShared_1585_ == 0)
{
lean_ctor_set(v___x_1584_, 0, v_a_1593_);
v___x_1595_ = v___x_1584_;
goto v_reusejp_1594_;
}
else
{
lean_object* v_reuseFailAlloc_1596_; 
v_reuseFailAlloc_1596_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1596_, 0, v_a_1593_);
v___x_1595_ = v_reuseFailAlloc_1596_;
goto v_reusejp_1594_;
}
v_reusejp_1594_:
{
v_val_1589_ = v___x_1595_;
goto v___jp_1588_;
}
}
else
{
lean_object* v_a_1597_; lean_object* v___x_1599_; 
v_a_1597_ = lean_ctor_get(v___x_1592_, 0);
lean_inc(v_a_1597_);
lean_dec_ref_known(v___x_1592_, 1);
if (v_isShared_1585_ == 0)
{
lean_ctor_set_tag(v___x_1584_, 0);
lean_ctor_set(v___x_1584_, 0, v_a_1597_);
v___x_1599_ = v___x_1584_;
goto v_reusejp_1598_;
}
else
{
lean_object* v_reuseFailAlloc_1600_; 
v_reuseFailAlloc_1600_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1600_, 0, v_a_1597_);
v___x_1599_ = v_reuseFailAlloc_1600_;
goto v_reusejp_1598_;
}
v_reusejp_1598_:
{
v_val_1589_ = v___x_1599_;
goto v___jp_1588_;
}
}
v___jp_1588_:
{
lean_object* v___x_1590_; lean_object* v___x_1591_; 
v___x_1590_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1590_, 0, v_val_1589_);
v___x_1591_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1586_, v___x_1587_, v___x_1590_, v___f_1570_);
return v___x_1591_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__32___boxed(lean_object* v___f_1603_, lean_object* v_a_1604_, lean_object* v_x_1605_, lean_object* v___y_1606_){
_start:
{
lean_object* v_res_1607_; 
v_res_1607_ = l_Std_Http_Server_serve___redArg___lam__32(v___f_1603_, v_a_1604_, v_x_1605_);
lean_dec(v_a_1604_);
return v_res_1607_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__33(lean_object* v___f_1608_, lean_object* v_a_1609_, lean_object* v_x_1610_){
_start:
{
if (lean_ptr_tag(v_x_1610_) == 0)
{
lean_object* v_a_1612_; lean_object* v___x_1614_; uint8_t v_isShared_1615_; uint8_t v_isSharedCheck_1620_; 
lean_dec_ref(v___f_1608_);
v_a_1612_ = lean_ctor_get(v_x_1610_, 0);
v_isSharedCheck_1620_ = !lean_is_exclusive(v_x_1610_);
if (v_isSharedCheck_1620_ == 0)
{
v___x_1614_ = v_x_1610_;
v_isShared_1615_ = v_isSharedCheck_1620_;
goto v_resetjp_1613_;
}
else
{
lean_inc(v_a_1612_);
lean_dec(v_x_1610_);
v___x_1614_ = lean_box(0);
v_isShared_1615_ = v_isSharedCheck_1620_;
goto v_resetjp_1613_;
}
v_resetjp_1613_:
{
lean_object* v___x_1617_; 
if (v_isShared_1615_ == 0)
{
v___x_1617_ = v___x_1614_;
goto v_reusejp_1616_;
}
else
{
lean_object* v_reuseFailAlloc_1619_; 
v_reuseFailAlloc_1619_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1619_, 0, v_a_1612_);
v___x_1617_ = v_reuseFailAlloc_1619_;
goto v_reusejp_1616_;
}
v_reusejp_1616_:
{
lean_object* v___x_1618_; 
v___x_1618_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1618_, 0, v___x_1617_);
return v___x_1618_;
}
}
}
else
{
lean_object* v___x_1622_; uint8_t v_isShared_1623_; uint8_t v_isSharedCheck_1639_; 
v_isSharedCheck_1639_ = !lean_is_exclusive(v_x_1610_);
if (v_isSharedCheck_1639_ == 0)
{
lean_object* v_unused_1640_; 
v_unused_1640_ = lean_ctor_get(v_x_1610_, 0);
lean_dec(v_unused_1640_);
v___x_1622_ = v_x_1610_;
v_isShared_1623_ = v_isSharedCheck_1639_;
goto v_resetjp_1621_;
}
else
{
lean_dec(v_x_1610_);
v___x_1622_ = lean_box(0);
v_isShared_1623_ = v_isSharedCheck_1639_;
goto v_resetjp_1621_;
}
v_resetjp_1621_:
{
lean_object* v___x_1624_; uint8_t v___x_1625_; lean_object* v_val_1627_; lean_object* v___x_1630_; 
v___x_1624_ = lean_unsigned_to_nat(0u);
v___x_1625_ = 0;
v___x_1630_ = lean_uv_tcp_nodelay(v_a_1609_);
if (lean_ptr_tag(v___x_1630_) == 0)
{
lean_object* v_a_1631_; lean_object* v___x_1633_; 
v_a_1631_ = lean_ctor_get(v___x_1630_, 0);
lean_inc(v_a_1631_);
lean_dec_ref_known(v___x_1630_, 1);
if (v_isShared_1623_ == 0)
{
lean_ctor_set(v___x_1622_, 0, v_a_1631_);
v___x_1633_ = v___x_1622_;
goto v_reusejp_1632_;
}
else
{
lean_object* v_reuseFailAlloc_1634_; 
v_reuseFailAlloc_1634_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1634_, 0, v_a_1631_);
v___x_1633_ = v_reuseFailAlloc_1634_;
goto v_reusejp_1632_;
}
v_reusejp_1632_:
{
v_val_1627_ = v___x_1633_;
goto v___jp_1626_;
}
}
else
{
lean_object* v_a_1635_; lean_object* v___x_1637_; 
v_a_1635_ = lean_ctor_get(v___x_1630_, 0);
lean_inc(v_a_1635_);
lean_dec_ref_known(v___x_1630_, 1);
if (v_isShared_1623_ == 0)
{
lean_ctor_set_tag(v___x_1622_, 0);
lean_ctor_set(v___x_1622_, 0, v_a_1635_);
v___x_1637_ = v___x_1622_;
goto v_reusejp_1636_;
}
else
{
lean_object* v_reuseFailAlloc_1638_; 
v_reuseFailAlloc_1638_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1638_, 0, v_a_1635_);
v___x_1637_ = v_reuseFailAlloc_1638_;
goto v_reusejp_1636_;
}
v_reusejp_1636_:
{
v_val_1627_ = v___x_1637_;
goto v___jp_1626_;
}
}
v___jp_1626_:
{
lean_object* v___x_1628_; lean_object* v___x_1629_; 
v___x_1628_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1628_, 0, v_val_1627_);
v___x_1629_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1624_, v___x_1625_, v___x_1628_, v___f_1608_);
return v___x_1629_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__33___boxed(lean_object* v___f_1641_, lean_object* v_a_1642_, lean_object* v_x_1643_, lean_object* v___y_1644_){
_start:
{
lean_object* v_res_1645_; 
v_res_1645_ = l_Std_Http_Server_serve___redArg___lam__33(v___f_1641_, v_a_1642_, v_x_1643_);
lean_dec(v_a_1642_);
return v_res_1645_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__34(lean_object* v___f_1646_, lean_object* v_a_1647_, uint32_t v_backlog_1648_, lean_object* v_x_1649_){
_start:
{
if (lean_ptr_tag(v_x_1649_) == 0)
{
lean_object* v_a_1651_; lean_object* v___x_1653_; uint8_t v_isShared_1654_; uint8_t v_isSharedCheck_1659_; 
lean_dec_ref(v___f_1646_);
v_a_1651_ = lean_ctor_get(v_x_1649_, 0);
v_isSharedCheck_1659_ = !lean_is_exclusive(v_x_1649_);
if (v_isSharedCheck_1659_ == 0)
{
v___x_1653_ = v_x_1649_;
v_isShared_1654_ = v_isSharedCheck_1659_;
goto v_resetjp_1652_;
}
else
{
lean_inc(v_a_1651_);
lean_dec(v_x_1649_);
v___x_1653_ = lean_box(0);
v_isShared_1654_ = v_isSharedCheck_1659_;
goto v_resetjp_1652_;
}
v_resetjp_1652_:
{
lean_object* v___x_1656_; 
if (v_isShared_1654_ == 0)
{
v___x_1656_ = v___x_1653_;
goto v_reusejp_1655_;
}
else
{
lean_object* v_reuseFailAlloc_1658_; 
v_reuseFailAlloc_1658_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1658_, 0, v_a_1651_);
v___x_1656_ = v_reuseFailAlloc_1658_;
goto v_reusejp_1655_;
}
v_reusejp_1655_:
{
lean_object* v___x_1657_; 
v___x_1657_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1657_, 0, v___x_1656_);
return v___x_1657_;
}
}
}
else
{
lean_object* v___x_1661_; uint8_t v_isShared_1662_; uint8_t v_isSharedCheck_1678_; 
v_isSharedCheck_1678_ = !lean_is_exclusive(v_x_1649_);
if (v_isSharedCheck_1678_ == 0)
{
lean_object* v_unused_1679_; 
v_unused_1679_ = lean_ctor_get(v_x_1649_, 0);
lean_dec(v_unused_1679_);
v___x_1661_ = v_x_1649_;
v_isShared_1662_ = v_isSharedCheck_1678_;
goto v_resetjp_1660_;
}
else
{
lean_dec(v_x_1649_);
v___x_1661_ = lean_box(0);
v_isShared_1662_ = v_isSharedCheck_1678_;
goto v_resetjp_1660_;
}
v_resetjp_1660_:
{
lean_object* v___x_1663_; uint8_t v___x_1664_; lean_object* v_val_1666_; lean_object* v___x_1669_; 
v___x_1663_ = lean_unsigned_to_nat(0u);
v___x_1664_ = 0;
v___x_1669_ = lean_uv_tcp_listen(v_a_1647_, v_backlog_1648_);
if (lean_ptr_tag(v___x_1669_) == 0)
{
lean_object* v_a_1670_; lean_object* v___x_1672_; 
v_a_1670_ = lean_ctor_get(v___x_1669_, 0);
lean_inc(v_a_1670_);
lean_dec_ref_known(v___x_1669_, 1);
if (v_isShared_1662_ == 0)
{
lean_ctor_set(v___x_1661_, 0, v_a_1670_);
v___x_1672_ = v___x_1661_;
goto v_reusejp_1671_;
}
else
{
lean_object* v_reuseFailAlloc_1673_; 
v_reuseFailAlloc_1673_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1673_, 0, v_a_1670_);
v___x_1672_ = v_reuseFailAlloc_1673_;
goto v_reusejp_1671_;
}
v_reusejp_1671_:
{
v_val_1666_ = v___x_1672_;
goto v___jp_1665_;
}
}
else
{
lean_object* v_a_1674_; lean_object* v___x_1676_; 
v_a_1674_ = lean_ctor_get(v___x_1669_, 0);
lean_inc(v_a_1674_);
lean_dec_ref_known(v___x_1669_, 1);
if (v_isShared_1662_ == 0)
{
lean_ctor_set_tag(v___x_1661_, 0);
lean_ctor_set(v___x_1661_, 0, v_a_1674_);
v___x_1676_ = v___x_1661_;
goto v_reusejp_1675_;
}
else
{
lean_object* v_reuseFailAlloc_1677_; 
v_reuseFailAlloc_1677_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1677_, 0, v_a_1674_);
v___x_1676_ = v_reuseFailAlloc_1677_;
goto v_reusejp_1675_;
}
v_reusejp_1675_:
{
v_val_1666_ = v___x_1676_;
goto v___jp_1665_;
}
}
v___jp_1665_:
{
lean_object* v___x_1667_; lean_object* v___x_1668_; 
v___x_1667_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1667_, 0, v_val_1666_);
v___x_1668_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1663_, v___x_1664_, v___x_1667_, v___f_1646_);
return v___x_1668_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__34___boxed(lean_object* v___f_1680_, lean_object* v_a_1681_, lean_object* v_backlog_1682_, lean_object* v_x_1683_, lean_object* v___y_1684_){
_start:
{
uint32_t v_backlog_boxed_1685_; lean_object* v_res_1686_; 
v_backlog_boxed_1685_ = lean_unbox_uint32(v_backlog_1682_);
lean_dec(v_backlog_1682_);
v_res_1686_ = l_Std_Http_Server_serve___redArg___lam__34(v___f_1680_, v_a_1681_, v_backlog_boxed_1685_, v_x_1683_);
lean_dec(v_a_1681_);
return v_res_1686_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__35(lean_object* v___f_1687_, lean_object* v___f_1688_, lean_object* v___x_1689_, lean_object* v_inst_1690_, lean_object* v_handler_1691_, lean_object* v_config_1692_, lean_object* v___f_1693_, lean_object* v___f_1694_, lean_object* v___x_1695_, lean_object* v___f_1696_, lean_object* v___f_1697_, lean_object* v___f_1698_, lean_object* v___f_1699_, lean_object* v___f_1700_, uint32_t v_backlog_1701_, lean_object* v_addr_1702_, lean_object* v_x_1703_){
_start:
{
if (lean_ptr_tag(v_x_1703_) == 0)
{
lean_object* v_a_1705_; lean_object* v___x_1707_; uint8_t v_isShared_1708_; uint8_t v_isSharedCheck_1713_; 
lean_dec_ref(v___f_1700_);
lean_dec_ref(v___f_1699_);
lean_dec_ref(v___f_1698_);
lean_dec_ref(v___f_1697_);
lean_dec_ref(v___f_1696_);
lean_dec(v___x_1695_);
lean_dec_ref(v___f_1694_);
lean_dec_ref(v___f_1693_);
lean_dec_ref(v_config_1692_);
lean_dec(v_handler_1691_);
lean_dec_ref(v_inst_1690_);
lean_dec_ref(v___x_1689_);
lean_dec_ref(v___f_1688_);
lean_dec_ref(v___f_1687_);
v_a_1705_ = lean_ctor_get(v_x_1703_, 0);
v_isSharedCheck_1713_ = !lean_is_exclusive(v_x_1703_);
if (v_isSharedCheck_1713_ == 0)
{
v___x_1707_ = v_x_1703_;
v_isShared_1708_ = v_isSharedCheck_1713_;
goto v_resetjp_1706_;
}
else
{
lean_inc(v_a_1705_);
lean_dec(v_x_1703_);
v___x_1707_ = lean_box(0);
v_isShared_1708_ = v_isSharedCheck_1713_;
goto v_resetjp_1706_;
}
v_resetjp_1706_:
{
lean_object* v___x_1710_; 
if (v_isShared_1708_ == 0)
{
v___x_1710_ = v___x_1707_;
goto v_reusejp_1709_;
}
else
{
lean_object* v_reuseFailAlloc_1712_; 
v_reuseFailAlloc_1712_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1712_, 0, v_a_1705_);
v___x_1710_ = v_reuseFailAlloc_1712_;
goto v_reusejp_1709_;
}
v_reusejp_1709_:
{
lean_object* v___x_1711_; 
v___x_1711_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1711_, 0, v___x_1710_);
return v___x_1711_;
}
}
}
else
{
lean_object* v_a_1714_; lean_object* v___x_1716_; uint8_t v_isShared_1717_; uint8_t v_isSharedCheck_1739_; 
v_a_1714_ = lean_ctor_get(v_x_1703_, 0);
v_isSharedCheck_1739_ = !lean_is_exclusive(v_x_1703_);
if (v_isSharedCheck_1739_ == 0)
{
v___x_1716_ = v_x_1703_;
v_isShared_1717_ = v_isSharedCheck_1739_;
goto v_resetjp_1715_;
}
else
{
lean_inc(v_a_1714_);
lean_dec(v_x_1703_);
v___x_1716_ = lean_box(0);
v_isShared_1717_ = v_isSharedCheck_1739_;
goto v_resetjp_1715_;
}
v_resetjp_1715_:
{
lean_object* v___f_1718_; lean_object* v___f_1719_; lean_object* v___f_1720_; lean_object* v___f_1721_; lean_object* v___x_1722_; lean_object* v___f_1723_; lean_object* v___x_1724_; uint8_t v___x_1725_; lean_object* v_val_1727_; lean_object* v___x_1730_; 
lean_inc_n(v_a_1714_, 4);
lean_inc_ref(v_config_1692_);
v___f_1718_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__30___boxed), 17, 15);
lean_closure_set(v___f_1718_, 0, v___f_1687_);
lean_closure_set(v___f_1718_, 1, v___f_1688_);
lean_closure_set(v___f_1718_, 2, v___x_1689_);
lean_closure_set(v___f_1718_, 3, v_inst_1690_);
lean_closure_set(v___f_1718_, 4, v_handler_1691_);
lean_closure_set(v___f_1718_, 5, v_config_1692_);
lean_closure_set(v___f_1718_, 6, v___f_1693_);
lean_closure_set(v___f_1718_, 7, v___f_1694_);
lean_closure_set(v___f_1718_, 8, v___x_1695_);
lean_closure_set(v___f_1718_, 9, v_a_1714_);
lean_closure_set(v___f_1718_, 10, v___f_1696_);
lean_closure_set(v___f_1718_, 11, v___f_1697_);
lean_closure_set(v___f_1718_, 12, v___f_1698_);
lean_closure_set(v___f_1718_, 13, v___f_1699_);
lean_closure_set(v___f_1718_, 14, v___f_1700_);
v___f_1719_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__31___boxed), 4, 2);
lean_closure_set(v___f_1719_, 0, v___f_1718_);
lean_closure_set(v___f_1719_, 1, v_config_1692_);
v___f_1720_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__32___boxed), 4, 2);
lean_closure_set(v___f_1720_, 0, v___f_1719_);
lean_closure_set(v___f_1720_, 1, v_a_1714_);
v___f_1721_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__33___boxed), 4, 2);
lean_closure_set(v___f_1721_, 0, v___f_1720_);
lean_closure_set(v___f_1721_, 1, v_a_1714_);
v___x_1722_ = lean_box_uint32(v_backlog_1701_);
v___f_1723_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__34___boxed), 5, 3);
lean_closure_set(v___f_1723_, 0, v___f_1721_);
lean_closure_set(v___f_1723_, 1, v_a_1714_);
lean_closure_set(v___f_1723_, 2, v___x_1722_);
v___x_1724_ = lean_unsigned_to_nat(0u);
v___x_1725_ = 0;
v___x_1730_ = lean_uv_tcp_bind(v_a_1714_, v_addr_1702_);
lean_dec(v_a_1714_);
if (lean_ptr_tag(v___x_1730_) == 0)
{
lean_object* v_a_1731_; lean_object* v___x_1733_; 
v_a_1731_ = lean_ctor_get(v___x_1730_, 0);
lean_inc(v_a_1731_);
lean_dec_ref_known(v___x_1730_, 1);
if (v_isShared_1717_ == 0)
{
lean_ctor_set(v___x_1716_, 0, v_a_1731_);
v___x_1733_ = v___x_1716_;
goto v_reusejp_1732_;
}
else
{
lean_object* v_reuseFailAlloc_1734_; 
v_reuseFailAlloc_1734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1734_, 0, v_a_1731_);
v___x_1733_ = v_reuseFailAlloc_1734_;
goto v_reusejp_1732_;
}
v_reusejp_1732_:
{
v_val_1727_ = v___x_1733_;
goto v___jp_1726_;
}
}
else
{
lean_object* v_a_1735_; lean_object* v___x_1737_; 
v_a_1735_ = lean_ctor_get(v___x_1730_, 0);
lean_inc(v_a_1735_);
lean_dec_ref_known(v___x_1730_, 1);
if (v_isShared_1717_ == 0)
{
lean_ctor_set_tag(v___x_1716_, 0);
lean_ctor_set(v___x_1716_, 0, v_a_1735_);
v___x_1737_ = v___x_1716_;
goto v_reusejp_1736_;
}
else
{
lean_object* v_reuseFailAlloc_1738_; 
v_reuseFailAlloc_1738_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1738_, 0, v_a_1735_);
v___x_1737_ = v_reuseFailAlloc_1738_;
goto v_reusejp_1736_;
}
v_reusejp_1736_:
{
v_val_1727_ = v___x_1737_;
goto v___jp_1726_;
}
}
v___jp_1726_:
{
lean_object* v___x_1728_; lean_object* v___x_1729_; 
v___x_1728_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1728_, 0, v_val_1727_);
v___x_1729_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1724_, v___x_1725_, v___x_1728_, v___f_1723_);
return v___x_1729_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__35___boxed(lean_object** _args){
lean_object* v___f_1740_ = _args[0];
lean_object* v___f_1741_ = _args[1];
lean_object* v___x_1742_ = _args[2];
lean_object* v_inst_1743_ = _args[3];
lean_object* v_handler_1744_ = _args[4];
lean_object* v_config_1745_ = _args[5];
lean_object* v___f_1746_ = _args[6];
lean_object* v___f_1747_ = _args[7];
lean_object* v___x_1748_ = _args[8];
lean_object* v___f_1749_ = _args[9];
lean_object* v___f_1750_ = _args[10];
lean_object* v___f_1751_ = _args[11];
lean_object* v___f_1752_ = _args[12];
lean_object* v___f_1753_ = _args[13];
lean_object* v_backlog_1754_ = _args[14];
lean_object* v_addr_1755_ = _args[15];
lean_object* v_x_1756_ = _args[16];
lean_object* v___y_1757_ = _args[17];
_start:
{
uint32_t v_backlog_boxed_1758_; lean_object* v_res_1759_; 
v_backlog_boxed_1758_ = lean_unbox_uint32(v_backlog_1754_);
lean_dec(v_backlog_1754_);
v_res_1759_ = l_Std_Http_Server_serve___redArg___lam__35(v___f_1740_, v___f_1741_, v___x_1742_, v_inst_1743_, v_handler_1744_, v_config_1745_, v___f_1746_, v___f_1747_, v___x_1748_, v___f_1749_, v___f_1750_, v___f_1751_, v___f_1752_, v___f_1753_, v_backlog_boxed_1758_, v_addr_1755_, v_x_1756_);
lean_dec_ref(v_addr_1755_);
return v_res_1759_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg(lean_object* v_inst_1766_, lean_object* v_addr_1767_, lean_object* v_handler_1768_, lean_object* v_config_1769_, uint32_t v_backlog_1770_){
_start:
{
lean_object* v___f_1772_; lean_object* v___f_1773_; lean_object* v___f_1774_; lean_object* v___f_1775_; lean_object* v___f_1776_; lean_object* v___f_1777_; lean_object* v___f_1778_; lean_object* v___f_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___f_1783_; lean_object* v___x_1784_; uint8_t v___x_1785_; lean_object* v_val_1787_; lean_object* v___x_1790_; 
v___f_1772_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___closed__0));
v___f_1773_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___closed__1));
v___f_1774_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___closed__2));
v___f_1775_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___closed__3));
v___f_1776_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__2));
v___f_1777_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__0));
v___f_1778_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___closed__4));
v___f_1779_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___closed__5));
v___x_1780_ = l_Std_Http_instTransportClient;
v___x_1781_ = l_Std_Http_Server_instImpl_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8_;
v___x_1782_ = lean_box_uint32(v_backlog_1770_);
v___f_1783_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__35___boxed), 18, 16);
lean_closure_set(v___f_1783_, 0, v___f_1776_);
lean_closure_set(v___f_1783_, 1, v___f_1775_);
lean_closure_set(v___f_1783_, 2, v___x_1780_);
lean_closure_set(v___f_1783_, 3, v_inst_1766_);
lean_closure_set(v___f_1783_, 4, v_handler_1768_);
lean_closure_set(v___f_1783_, 5, v_config_1769_);
lean_closure_set(v___f_1783_, 6, v___f_1777_);
lean_closure_set(v___f_1783_, 7, v___f_1775_);
lean_closure_set(v___f_1783_, 8, v___x_1781_);
lean_closure_set(v___f_1783_, 9, v___f_1773_);
lean_closure_set(v___f_1783_, 10, v___f_1774_);
lean_closure_set(v___f_1783_, 11, v___f_1778_);
lean_closure_set(v___f_1783_, 12, v___f_1772_);
lean_closure_set(v___f_1783_, 13, v___f_1779_);
lean_closure_set(v___f_1783_, 14, v___x_1782_);
lean_closure_set(v___f_1783_, 15, v_addr_1767_);
v___x_1784_ = lean_unsigned_to_nat(0u);
v___x_1785_ = 0;
v___x_1790_ = lean_uv_tcp_new();
if (lean_ptr_tag(v___x_1790_) == 0)
{
lean_object* v_a_1791_; lean_object* v___x_1793_; uint8_t v_isShared_1794_; uint8_t v_isSharedCheck_1798_; 
v_a_1791_ = lean_ctor_get(v___x_1790_, 0);
v_isSharedCheck_1798_ = !lean_is_exclusive(v___x_1790_);
if (v_isSharedCheck_1798_ == 0)
{
v___x_1793_ = v___x_1790_;
v_isShared_1794_ = v_isSharedCheck_1798_;
goto v_resetjp_1792_;
}
else
{
lean_inc(v_a_1791_);
lean_dec(v___x_1790_);
v___x_1793_ = lean_box(0);
v_isShared_1794_ = v_isSharedCheck_1798_;
goto v_resetjp_1792_;
}
v_resetjp_1792_:
{
lean_object* v___x_1796_; 
if (v_isShared_1794_ == 0)
{
lean_ctor_set_tag(v___x_1793_, 1);
v___x_1796_ = v___x_1793_;
goto v_reusejp_1795_;
}
else
{
lean_object* v_reuseFailAlloc_1797_; 
v_reuseFailAlloc_1797_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1797_, 0, v_a_1791_);
v___x_1796_ = v_reuseFailAlloc_1797_;
goto v_reusejp_1795_;
}
v_reusejp_1795_:
{
v_val_1787_ = v___x_1796_;
goto v___jp_1786_;
}
}
}
else
{
lean_object* v_a_1799_; lean_object* v___x_1801_; uint8_t v_isShared_1802_; uint8_t v_isSharedCheck_1806_; 
v_a_1799_ = lean_ctor_get(v___x_1790_, 0);
v_isSharedCheck_1806_ = !lean_is_exclusive(v___x_1790_);
if (v_isSharedCheck_1806_ == 0)
{
v___x_1801_ = v___x_1790_;
v_isShared_1802_ = v_isSharedCheck_1806_;
goto v_resetjp_1800_;
}
else
{
lean_inc(v_a_1799_);
lean_dec(v___x_1790_);
v___x_1801_ = lean_box(0);
v_isShared_1802_ = v_isSharedCheck_1806_;
goto v_resetjp_1800_;
}
v_resetjp_1800_:
{
lean_object* v___x_1804_; 
if (v_isShared_1802_ == 0)
{
lean_ctor_set_tag(v___x_1801_, 0);
v___x_1804_ = v___x_1801_;
goto v_reusejp_1803_;
}
else
{
lean_object* v_reuseFailAlloc_1805_; 
v_reuseFailAlloc_1805_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1805_, 0, v_a_1799_);
v___x_1804_ = v_reuseFailAlloc_1805_;
goto v_reusejp_1803_;
}
v_reusejp_1803_:
{
v_val_1787_ = v___x_1804_;
goto v___jp_1786_;
}
}
}
v___jp_1786_:
{
lean_object* v___x_1788_; lean_object* v___x_1789_; 
v___x_1788_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1788_, 0, v_val_1787_);
v___x_1789_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1784_, v___x_1785_, v___x_1788_, v___f_1783_);
return v___x_1789_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___boxed(lean_object* v_inst_1807_, lean_object* v_addr_1808_, lean_object* v_handler_1809_, lean_object* v_config_1810_, lean_object* v_backlog_1811_, lean_object* v_a_1812_){
_start:
{
uint32_t v_backlog_boxed_1813_; lean_object* v_res_1814_; 
v_backlog_boxed_1813_ = lean_unbox_uint32(v_backlog_1811_);
lean_dec(v_backlog_1811_);
v_res_1814_ = l_Std_Http_Server_serve___redArg(v_inst_1807_, v_addr_1808_, v_handler_1809_, v_config_1810_, v_backlog_boxed_1813_);
return v_res_1814_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve(lean_object* v_00_u03c3_1815_, lean_object* v_inst_1816_, lean_object* v_addr_1817_, lean_object* v_handler_1818_, lean_object* v_config_1819_, uint32_t v_backlog_1820_){
_start:
{
lean_object* v___x_1822_; 
v___x_1822_ = l_Std_Http_Server_serve___redArg(v_inst_1816_, v_addr_1817_, v_handler_1818_, v_config_1819_, v_backlog_1820_);
return v___x_1822_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___boxed(lean_object* v_00_u03c3_1823_, lean_object* v_inst_1824_, lean_object* v_addr_1825_, lean_object* v_handler_1826_, lean_object* v_config_1827_, lean_object* v_backlog_1828_, lean_object* v_a_1829_){
_start:
{
uint32_t v_backlog_boxed_1830_; lean_object* v_res_1831_; 
v_backlog_boxed_1830_ = lean_unbox_uint32(v_backlog_1828_);
lean_dec(v_backlog_1828_);
v_res_1831_ = l_Std_Http_Server_serve(v_00_u03c3_1823_, v_inst_1824_, v_addr_1825_, v_handler_1826_, v_config_1827_, v_backlog_boxed_1830_);
return v_res_1831_;
}
}
lean_object* runtime_initialize_Std_Async(uint8_t builtin);
lean_object* runtime_initialize_Std_Async_TCP(uint8_t builtin);
lean_object* runtime_initialize_Std_Sync_CancellationToken(uint8_t builtin);
lean_object* runtime_initialize_Std_Sync_Semaphore(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Server_Config(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Server_Handler(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Server_Connection(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Http_Server(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Async(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Async_TCP(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Sync_CancellationToken(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Sync_Semaphore(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Server_Config(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Server_Handler(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Server_Connection(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Http_Server(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Async(uint8_t builtin);
lean_object* initialize_Std_Async_TCP(uint8_t builtin);
lean_object* initialize_Std_Sync_CancellationToken(uint8_t builtin);
lean_object* initialize_Std_Sync_Semaphore(uint8_t builtin);
lean_object* initialize_Std_Http_Server_Config(uint8_t builtin);
lean_object* initialize_Std_Http_Server_Handler(uint8_t builtin);
lean_object* initialize_Std_Http_Server_Connection(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Http_Server(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Async(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Async_TCP(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Sync_CancellationToken(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Sync_Semaphore(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Server_Config(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Server_Handler(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Server_Connection(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Server(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Http_Server(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Http_Server(builtin);
}
#ifdef __cplusplus
}
#endif
