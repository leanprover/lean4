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
lean_object* l_Except_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Std_CancellationToken_wait(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_new(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__0(lean_object*);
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
static const lean_closure_object l_Std_Http_Server_serve___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Server_serve___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
LEAN_EXPORT lean_object* l_Std_Http_Server_new(lean_object* v_config_1_, lean_object* v_localAddr_2_){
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
lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v___x_9_ = l_Std_CancellationToken_new();
v___x_10_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_10_, 0, v___x_4_);
lean_ctor_set(v___x_10_, 1, v___x_6_);
lean_ctor_set(v___x_10_, 2, v_connectionLimit_8_);
lean_ctor_set(v___x_10_, 3, v___x_9_);
lean_ctor_set(v___x_10_, 4, v_config_1_);
lean_ctor_set(v___x_10_, 5, v_localAddr_2_);
v___x_11_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_11_, 0, v___x_10_);
return v___x_11_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_new___boxed(lean_object* v_config_17_, lean_object* v_localAddr_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
v_res_20_ = l_Std_Http_Server_new(v_config_17_, v_localAddr_18_);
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
if (lean_obj_tag(v_x_31_) == 0)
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
lean_object* v_shutdownDone_50_; lean_object* v___f_51_; lean_object* v___x_52_; uint8_t v___x_53_; lean_object* v_val_55_; lean_object* v___x_58_; 
v_shutdownDone_50_ = lean_ctor_get(v_s_48_, 3);
lean_inc_ref(v_shutdownDone_50_);
lean_dec_ref(v_s_48_);
v___f_51_ = ((lean_object*)(l_Std_Http_Server_waitShutdown___closed__0));
v___x_52_ = lean_unsigned_to_nat(0u);
v___x_53_ = 0;
v___x_58_ = l_Std_CancellationToken_wait(v_shutdownDone_50_);
if (lean_obj_tag(v___x_58_) == 0)
{
lean_object* v_a_59_; lean_object* v___x_61_; uint8_t v_isShared_62_; uint8_t v_isSharedCheck_66_; 
v_a_59_ = lean_ctor_get(v___x_58_, 0);
v_isSharedCheck_66_ = !lean_is_exclusive(v___x_58_);
if (v_isSharedCheck_66_ == 0)
{
v___x_61_ = v___x_58_;
v_isShared_62_ = v_isSharedCheck_66_;
goto v_resetjp_60_;
}
else
{
lean_inc(v_a_59_);
lean_dec(v___x_58_);
v___x_61_ = lean_box(0);
v_isShared_62_ = v_isSharedCheck_66_;
goto v_resetjp_60_;
}
v_resetjp_60_:
{
lean_object* v___x_64_; 
if (v_isShared_62_ == 0)
{
lean_ctor_set_tag(v___x_61_, 1);
v___x_64_ = v___x_61_;
goto v_reusejp_63_;
}
else
{
lean_object* v_reuseFailAlloc_65_; 
v_reuseFailAlloc_65_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_65_, 0, v_a_59_);
v___x_64_ = v_reuseFailAlloc_65_;
goto v_reusejp_63_;
}
v_reusejp_63_:
{
v_val_55_ = v___x_64_;
goto v___jp_54_;
}
}
}
else
{
lean_object* v_a_67_; lean_object* v___x_69_; uint8_t v_isShared_70_; uint8_t v_isSharedCheck_74_; 
v_a_67_ = lean_ctor_get(v___x_58_, 0);
v_isSharedCheck_74_ = !lean_is_exclusive(v___x_58_);
if (v_isSharedCheck_74_ == 0)
{
v___x_69_ = v___x_58_;
v_isShared_70_ = v_isSharedCheck_74_;
goto v_resetjp_68_;
}
else
{
lean_inc(v_a_67_);
lean_dec(v___x_58_);
v___x_69_ = lean_box(0);
v_isShared_70_ = v_isSharedCheck_74_;
goto v_resetjp_68_;
}
v_resetjp_68_:
{
lean_object* v___x_72_; 
if (v_isShared_70_ == 0)
{
lean_ctor_set_tag(v___x_69_, 0);
v___x_72_ = v___x_69_;
goto v_reusejp_71_;
}
else
{
lean_object* v_reuseFailAlloc_73_; 
v_reuseFailAlloc_73_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_73_, 0, v_a_67_);
v___x_72_ = v_reuseFailAlloc_73_;
goto v_reusejp_71_;
}
v_reusejp_71_:
{
v_val_55_ = v___x_72_;
goto v___jp_54_;
}
}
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
LEAN_EXPORT lean_object* l_Std_Http_Server_waitShutdown___boxed(lean_object* v_s_75_, lean_object* v_a_76_){
_start:
{
lean_object* v_res_77_; 
v_res_77_ = l_Std_Http_Server_waitShutdown(v_s_75_);
return v_res_77_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_waitShutdownSelector(lean_object* v_s_78_){
_start:
{
lean_object* v_shutdownDone_79_; lean_object* v___x_80_; 
v_shutdownDone_79_ = lean_ctor_get(v_s_78_, 3);
lean_inc_ref(v_shutdownDone_79_);
lean_dec_ref(v_s_78_);
v___x_80_ = l_Std_CancellationToken_selector(v_shutdownDone_79_);
return v___x_80_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_shutdownAndWait___lam__1(lean_object* v___f_81_, lean_object* v_shutdownDone_82_, lean_object* v_x_83_){
_start:
{
if (lean_obj_tag(v_x_83_) == 0)
{
lean_object* v___x_85_; 
lean_dec_ref(v_shutdownDone_82_);
lean_dec_ref(v___f_81_);
v___x_85_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_85_, 0, v_x_83_);
return v___x_85_;
}
else
{
lean_object* v___x_87_; uint8_t v_isShared_88_; uint8_t v_isSharedCheck_104_; 
v_isSharedCheck_104_ = !lean_is_exclusive(v_x_83_);
if (v_isSharedCheck_104_ == 0)
{
lean_object* v_unused_105_; 
v_unused_105_ = lean_ctor_get(v_x_83_, 0);
lean_dec(v_unused_105_);
v___x_87_ = v_x_83_;
v_isShared_88_ = v_isSharedCheck_104_;
goto v_resetjp_86_;
}
else
{
lean_dec(v_x_83_);
v___x_87_ = lean_box(0);
v_isShared_88_ = v_isSharedCheck_104_;
goto v_resetjp_86_;
}
v_resetjp_86_:
{
lean_object* v___x_89_; uint8_t v___x_90_; lean_object* v_val_92_; lean_object* v___x_95_; 
v___x_89_ = lean_unsigned_to_nat(0u);
v___x_90_ = 0;
v___x_95_ = l_Std_CancellationToken_wait(v_shutdownDone_82_);
if (lean_obj_tag(v___x_95_) == 0)
{
lean_object* v_a_96_; lean_object* v___x_98_; 
v_a_96_ = lean_ctor_get(v___x_95_, 0);
lean_inc(v_a_96_);
lean_dec_ref_known(v___x_95_, 1);
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 0, v_a_96_);
v___x_98_ = v___x_87_;
goto v_reusejp_97_;
}
else
{
lean_object* v_reuseFailAlloc_99_; 
v_reuseFailAlloc_99_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_99_, 0, v_a_96_);
v___x_98_ = v_reuseFailAlloc_99_;
goto v_reusejp_97_;
}
v_reusejp_97_:
{
v_val_92_ = v___x_98_;
goto v___jp_91_;
}
}
else
{
lean_object* v_a_100_; lean_object* v___x_102_; 
v_a_100_ = lean_ctor_get(v___x_95_, 0);
lean_inc(v_a_100_);
lean_dec_ref_known(v___x_95_, 1);
if (v_isShared_88_ == 0)
{
lean_ctor_set_tag(v___x_87_, 0);
lean_ctor_set(v___x_87_, 0, v_a_100_);
v___x_102_ = v___x_87_;
goto v_reusejp_101_;
}
else
{
lean_object* v_reuseFailAlloc_103_; 
v_reuseFailAlloc_103_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_103_, 0, v_a_100_);
v___x_102_ = v_reuseFailAlloc_103_;
goto v_reusejp_101_;
}
v_reusejp_101_:
{
v_val_92_ = v___x_102_;
goto v___jp_91_;
}
}
v___jp_91_:
{
lean_object* v___x_93_; lean_object* v___x_94_; 
v___x_93_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_93_, 0, v_val_92_);
v___x_94_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_89_, v___x_90_, v___x_93_, v___f_81_);
return v___x_94_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_shutdownAndWait___lam__1___boxed(lean_object* v___f_106_, lean_object* v_shutdownDone_107_, lean_object* v_x_108_, lean_object* v___y_109_){
_start:
{
lean_object* v_res_110_; 
v_res_110_ = l_Std_Http_Server_shutdownAndWait___lam__1(v___f_106_, v_shutdownDone_107_, v_x_108_);
return v_res_110_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_shutdownAndWait(lean_object* v_s_111_){
_start:
{
lean_object* v_context_113_; lean_object* v_shutdownDone_114_; lean_object* v___f_115_; lean_object* v___f_116_; lean_object* v___x_117_; lean_object* v___x_118_; uint8_t v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; 
v_context_113_ = lean_ctor_get(v_s_111_, 0);
lean_inc_ref(v_context_113_);
v_shutdownDone_114_ = lean_ctor_get(v_s_111_, 3);
lean_inc_ref(v_shutdownDone_114_);
lean_dec_ref(v_s_111_);
v___f_115_ = ((lean_object*)(l_Std_Http_Server_waitShutdown___closed__0));
v___f_116_ = lean_alloc_closure((void*)(l_Std_Http_Server_shutdownAndWait___lam__1___boxed), 4, 2);
lean_closure_set(v___f_116_, 0, v___f_115_);
lean_closure_set(v___f_116_, 1, v_shutdownDone_114_);
v___x_117_ = lean_box(1);
v___x_118_ = lean_unsigned_to_nat(0u);
v___x_119_ = 0;
v___x_120_ = l_Std_CancellationContext_cancel(v_context_113_, v___x_117_);
v___x_121_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_121_, 0, v___x_120_);
v___x_122_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_122_, 0, v___x_121_);
v___x_123_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_118_, v___x_119_, v___x_122_, v___f_116_);
return v___x_123_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_shutdownAndWait___boxed(lean_object* v_s_124_, lean_object* v_a_125_){
_start:
{
lean_object* v_res_126_; 
v_res_126_ = l_Std_Http_Server_shutdownAndWait(v_s_124_);
return v_res_126_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__0(lean_object* v___y_131_, lean_object* v___y_132_){
_start:
{
lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; 
v___x_134_ = lean_st_ref_take(v___y_131_);
v___x_135_ = lean_unsigned_to_nat(1u);
v___x_136_ = lean_nat_add(v___x_134_, v___x_135_);
lean_dec(v___x_134_);
v___x_137_ = lean_st_ref_put(v___y_131_, v___x_136_);
v___x_138_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__0___closed__1));
return v___x_138_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__0___boxed(lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_){
_start:
{
lean_object* v_res_142_; 
v_res_142_ = l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__0(v___y_139_, v___y_140_);
lean_dec_ref(v___y_140_);
lean_dec(v___y_139_);
return v_res_142_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__1(lean_object* v_x_143_){
_start:
{
lean_object* v_fst_144_; 
v_fst_144_ = lean_ctor_get(v_x_143_, 0);
lean_inc(v_fst_144_);
return v_fst_144_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__1___boxed(lean_object* v_x_145_){
_start:
{
lean_object* v_res_146_; 
v_res_146_ = l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__1(v_x_145_);
lean_dec_ref(v_x_145_);
return v_res_146_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__2(lean_object* v_a_147_, lean_object* v_shutdownDone_148_, lean_object* v_x_149_){
_start:
{
if (lean_obj_tag(v_x_149_) == 0)
{
lean_object* v_a_153_; lean_object* v___x_155_; uint8_t v_isShared_156_; uint8_t v_isSharedCheck_161_; 
lean_dec_ref(v_shutdownDone_148_);
v_a_153_ = lean_ctor_get(v_x_149_, 0);
v_isSharedCheck_161_ = !lean_is_exclusive(v_x_149_);
if (v_isSharedCheck_161_ == 0)
{
v___x_155_ = v_x_149_;
v_isShared_156_ = v_isSharedCheck_161_;
goto v_resetjp_154_;
}
else
{
lean_inc(v_a_153_);
lean_dec(v_x_149_);
v___x_155_ = lean_box(0);
v_isShared_156_ = v_isSharedCheck_161_;
goto v_resetjp_154_;
}
v_resetjp_154_:
{
lean_object* v___x_158_; 
if (v_isShared_156_ == 0)
{
v___x_158_ = v___x_155_;
goto v_reusejp_157_;
}
else
{
lean_object* v_reuseFailAlloc_160_; 
v_reuseFailAlloc_160_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_160_, 0, v_a_153_);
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
else
{
lean_object* v_a_162_; lean_object* v___x_164_; uint8_t v_isShared_165_; uint8_t v_isSharedCheck_175_; 
v_a_162_ = lean_ctor_get(v_x_149_, 0);
v_isSharedCheck_175_ = !lean_is_exclusive(v_x_149_);
if (v_isSharedCheck_175_ == 0)
{
v___x_164_ = v_x_149_;
v_isShared_165_ = v_isSharedCheck_175_;
goto v_resetjp_163_;
}
else
{
lean_inc(v_a_162_);
lean_dec(v_x_149_);
v___x_164_ = lean_box(0);
v_isShared_165_ = v_isSharedCheck_175_;
goto v_resetjp_163_;
}
v_resetjp_163_:
{
lean_object* v___x_166_; uint8_t v___x_167_; 
v___x_166_ = lean_unsigned_to_nat(0u);
v___x_167_ = lean_nat_dec_eq(v_a_147_, v___x_166_);
if (v___x_167_ == 0)
{
lean_del_object(v___x_164_);
lean_dec(v_a_162_);
lean_dec_ref(v_shutdownDone_148_);
goto v___jp_151_;
}
else
{
uint8_t v___x_168_; 
v___x_168_ = lean_unbox(v_a_162_);
lean_dec(v_a_162_);
if (v___x_168_ == 0)
{
lean_del_object(v___x_164_);
lean_dec_ref(v_shutdownDone_148_);
goto v___jp_151_;
}
else
{
lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_172_; 
v___x_169_ = lean_box(1);
v___x_170_ = l_Std_CancellationToken_cancel(v_shutdownDone_148_, v___x_169_);
if (v_isShared_165_ == 0)
{
lean_ctor_set(v___x_164_, 0, v___x_170_);
v___x_172_ = v___x_164_;
goto v_reusejp_171_;
}
else
{
lean_object* v_reuseFailAlloc_174_; 
v_reuseFailAlloc_174_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_174_, 0, v___x_170_);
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
}
}
v___jp_151_:
{
lean_object* v___x_152_; 
v___x_152_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__0___closed__1));
return v___x_152_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__2___boxed(lean_object* v_a_176_, lean_object* v_shutdownDone_177_, lean_object* v_x_178_, lean_object* v___y_179_){
_start:
{
lean_object* v_res_180_; 
v_res_180_ = l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__2(v_a_176_, v_shutdownDone_177_, v_x_178_);
lean_dec(v_a_176_);
return v_res_180_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__3(lean_object* v_context_181_, lean_object* v_shutdownDone_182_, lean_object* v_x_183_){
_start:
{
if (lean_obj_tag(v_x_183_) == 0)
{
lean_object* v_a_185_; lean_object* v___x_187_; uint8_t v_isShared_188_; uint8_t v_isSharedCheck_193_; 
lean_dec_ref(v_shutdownDone_182_);
lean_dec_ref(v_context_181_);
v_a_185_ = lean_ctor_get(v_x_183_, 0);
v_isSharedCheck_193_ = !lean_is_exclusive(v_x_183_);
if (v_isSharedCheck_193_ == 0)
{
v___x_187_ = v_x_183_;
v_isShared_188_ = v_isSharedCheck_193_;
goto v_resetjp_186_;
}
else
{
lean_inc(v_a_185_);
lean_dec(v_x_183_);
v___x_187_ = lean_box(0);
v_isShared_188_ = v_isSharedCheck_193_;
goto v_resetjp_186_;
}
v_resetjp_186_:
{
lean_object* v___x_190_; 
if (v_isShared_188_ == 0)
{
v___x_190_ = v___x_187_;
goto v_reusejp_189_;
}
else
{
lean_object* v_reuseFailAlloc_192_; 
v_reuseFailAlloc_192_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_192_, 0, v_a_185_);
v___x_190_ = v_reuseFailAlloc_192_;
goto v_reusejp_189_;
}
v_reusejp_189_:
{
lean_object* v___x_191_; 
v___x_191_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_191_, 0, v___x_190_);
return v___x_191_;
}
}
}
else
{
lean_object* v_a_194_; lean_object* v___x_196_; uint8_t v_isShared_197_; uint8_t v_isSharedCheck_209_; 
v_a_194_ = lean_ctor_get(v_x_183_, 0);
v_isSharedCheck_209_ = !lean_is_exclusive(v_x_183_);
if (v_isSharedCheck_209_ == 0)
{
v___x_196_ = v_x_183_;
v_isShared_197_ = v_isSharedCheck_209_;
goto v_resetjp_195_;
}
else
{
lean_inc(v_a_194_);
lean_dec(v_x_183_);
v___x_196_ = lean_box(0);
v_isShared_197_ = v_isSharedCheck_209_;
goto v_resetjp_195_;
}
v_resetjp_195_:
{
lean_object* v_token_198_; lean_object* v___f_199_; lean_object* v___x_200_; uint8_t v___x_201_; uint8_t v___x_202_; lean_object* v___x_203_; lean_object* v___x_205_; 
v_token_198_ = lean_ctor_get(v_context_181_, 1);
lean_inc_ref(v_token_198_);
lean_dec_ref(v_context_181_);
v___f_199_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_199_, 0, v_a_194_);
lean_closure_set(v___f_199_, 1, v_shutdownDone_182_);
v___x_200_ = lean_unsigned_to_nat(0u);
v___x_201_ = 0;
v___x_202_ = l_Std_CancellationToken_isCancelled(v_token_198_);
v___x_203_ = lean_box(v___x_202_);
if (v_isShared_197_ == 0)
{
lean_ctor_set(v___x_196_, 0, v___x_203_);
v___x_205_ = v___x_196_;
goto v_reusejp_204_;
}
else
{
lean_object* v_reuseFailAlloc_208_; 
v_reuseFailAlloc_208_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_208_, 0, v___x_203_);
v___x_205_ = v_reuseFailAlloc_208_;
goto v_reusejp_204_;
}
v_reusejp_204_:
{
lean_object* v___x_206_; lean_object* v___x_207_; 
v___x_206_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_206_, 0, v___x_205_);
v___x_207_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_200_, v___x_201_, v___x_206_, v___f_199_);
return v___x_207_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__3___boxed(lean_object* v_context_210_, lean_object* v_shutdownDone_211_, lean_object* v_x_212_, lean_object* v___y_213_){
_start:
{
lean_object* v_res_214_; 
v_res_214_ = l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__3(v_context_210_, v_shutdownDone_211_, v_x_212_);
return v_res_214_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__4(lean_object* v___f_215_, lean_object* v_____r_216_, lean_object* v___y_217_, lean_object* v___y_218_){
_start:
{
lean_object* v___x_220_; uint8_t v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; 
v___x_220_ = lean_unsigned_to_nat(0u);
v___x_221_ = 0;
v___x_222_ = lean_st_ref_get(v___y_217_);
v___x_223_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_223_, 0, v___x_222_);
v___x_224_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_224_, 0, v___x_223_);
v___x_225_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_220_, v___x_221_, v___x_224_, v___f_215_);
return v___x_225_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__4___boxed(lean_object* v___f_226_, lean_object* v_____r_227_, lean_object* v___y_228_, lean_object* v___y_229_, lean_object* v___y_230_){
_start:
{
lean_object* v_res_231_; 
v_res_231_ = l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__4(v___f_226_, v_____r_227_, v___y_228_, v___y_229_);
lean_dec_ref(v___y_229_);
lean_dec(v___y_228_);
return v_res_231_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__5(lean_object* v___y_232_, lean_object* v___y_233_){
_start:
{
lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; 
v___x_235_ = lean_st_ref_take(v___y_232_);
v___x_236_ = lean_unsigned_to_nat(1u);
v___x_237_ = lean_nat_sub(v___x_235_, v___x_236_);
lean_dec(v___x_235_);
v___x_238_ = lean_st_ref_put(v___y_232_, v___x_237_);
v___x_239_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__0___closed__1));
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__5___boxed(lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_){
_start:
{
lean_object* v_res_243_; 
v_res_243_ = l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__5(v___y_240_, v___y_241_);
lean_dec_ref(v___y_241_);
lean_dec(v___y_240_);
return v_res_243_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__6(lean_object* v___x_244_, lean_object* v___f_245_, lean_object* v___f_246_, lean_object* v___f_247_, lean_object* v___f_248_, lean_object* v_activeConnections_249_, lean_object* v_____r_250_, lean_object* v___y_251_){
_start:
{
lean_object* v___x_253_; lean_object* v___x_1941__overap_254_; lean_object* v___x_255_; 
lean_inc_ref(v___x_244_);
v___x_253_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_253_, 0, lean_box(0));
lean_closure_set(v___x_253_, 1, lean_box(0));
lean_closure_set(v___x_253_, 2, v___x_244_);
lean_closure_set(v___x_253_, 3, lean_box(0));
lean_closure_set(v___x_253_, 4, lean_box(0));
lean_closure_set(v___x_253_, 5, v___f_245_);
lean_closure_set(v___x_253_, 6, v___f_246_);
v___x_1941__overap_254_ = l_Std_Mutex_atomically___redArg(v___x_244_, v___f_247_, v___f_248_, v_activeConnections_249_, v___x_253_);
lean_inc_ref(v___y_251_);
v___x_255_ = lean_apply_2(v___x_1941__overap_254_, v___y_251_, lean_box(0));
return v___x_255_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__6___boxed(lean_object* v___x_256_, lean_object* v___f_257_, lean_object* v___f_258_, lean_object* v___f_259_, lean_object* v___f_260_, lean_object* v_activeConnections_261_, lean_object* v_____r_262_, lean_object* v___y_263_, lean_object* v___y_264_){
_start:
{
lean_object* v_res_265_; 
v_res_265_ = l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__6(v___x_256_, v___f_257_, v___f_258_, v___f_259_, v___f_260_, v_activeConnections_261_, v_____r_262_, v___y_263_);
lean_dec_ref(v___y_263_);
return v_res_265_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__7(lean_object* v___f_266_, lean_object* v_a_267_, lean_object* v_x_268_){
_start:
{
if (lean_obj_tag(v_x_268_) == 0)
{
lean_object* v___x_270_; 
lean_dec_ref(v___f_266_);
v___x_270_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_270_, 0, v_x_268_);
return v___x_270_;
}
else
{
lean_object* v_a_271_; lean_object* v___x_272_; 
v_a_271_ = lean_ctor_get(v_x_268_, 0);
lean_inc(v_a_271_);
lean_dec_ref_known(v_x_268_, 1);
lean_inc_ref(v_a_267_);
v___x_272_ = lean_apply_3(v___f_266_, v_a_271_, v_a_267_, lean_box(0));
return v___x_272_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__7___boxed(lean_object* v___f_273_, lean_object* v_a_274_, lean_object* v_x_275_, lean_object* v___y_276_){
_start:
{
lean_object* v_res_277_; 
v_res_277_ = l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__7(v___f_273_, v_a_274_, v_x_275_);
lean_dec_ref(v_a_274_);
return v_res_277_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__8(uint8_t v_releaseConnectionPermit_278_, lean_object* v___f_279_, lean_object* v_a_280_, lean_object* v_connectionLimit_281_, lean_object* v___f_282_, lean_object* v_opt_283_){
_start:
{
if (v_releaseConnectionPermit_278_ == 0)
{
lean_object* v___x_285_; lean_object* v___x_286_; 
lean_dec_ref(v___f_282_);
lean_dec(v_connectionLimit_281_);
v___x_285_ = lean_box(0);
lean_inc_ref(v_a_280_);
v___x_286_ = lean_apply_3(v___f_279_, v___x_285_, v_a_280_, lean_box(0));
return v___x_286_;
}
else
{
if (lean_obj_tag(v_connectionLimit_281_) == 1)
{
lean_object* v_val_287_; lean_object* v___x_289_; uint8_t v_isShared_290_; uint8_t v_isSharedCheck_299_; 
lean_dec_ref(v___f_279_);
v_val_287_ = lean_ctor_get(v_connectionLimit_281_, 0);
v_isSharedCheck_299_ = !lean_is_exclusive(v_connectionLimit_281_);
if (v_isSharedCheck_299_ == 0)
{
v___x_289_ = v_connectionLimit_281_;
v_isShared_290_ = v_isSharedCheck_299_;
goto v_resetjp_288_;
}
else
{
lean_inc(v_val_287_);
lean_dec(v_connectionLimit_281_);
v___x_289_ = lean_box(0);
v_isShared_290_ = v_isSharedCheck_299_;
goto v_resetjp_288_;
}
v_resetjp_288_:
{
lean_object* v___x_291_; uint8_t v___x_292_; lean_object* v___x_293_; lean_object* v___x_295_; 
v___x_291_ = lean_unsigned_to_nat(0u);
v___x_292_ = 0;
v___x_293_ = l_Std_Semaphore_release(v_val_287_);
if (v_isShared_290_ == 0)
{
lean_ctor_set(v___x_289_, 0, v___x_293_);
v___x_295_ = v___x_289_;
goto v_reusejp_294_;
}
else
{
lean_object* v_reuseFailAlloc_298_; 
v_reuseFailAlloc_298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_298_, 0, v___x_293_);
v___x_295_ = v_reuseFailAlloc_298_;
goto v_reusejp_294_;
}
v_reusejp_294_:
{
lean_object* v___x_296_; lean_object* v___x_297_; 
v___x_296_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_296_, 0, v___x_295_);
v___x_297_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_291_, v___x_292_, v___x_296_, v___f_282_);
return v___x_297_;
}
}
}
else
{
lean_object* v___x_300_; lean_object* v___x_301_; 
lean_dec_ref(v___f_282_);
lean_dec(v_connectionLimit_281_);
v___x_300_ = lean_box(0);
lean_inc_ref(v_a_280_);
v___x_301_ = lean_apply_3(v___f_279_, v___x_300_, v_a_280_, lean_box(0));
return v___x_301_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__8___boxed(lean_object* v_releaseConnectionPermit_302_, lean_object* v___f_303_, lean_object* v_a_304_, lean_object* v_connectionLimit_305_, lean_object* v___f_306_, lean_object* v_opt_307_, lean_object* v___y_308_){
_start:
{
uint8_t v_releaseConnectionPermit_boxed_309_; lean_object* v_res_310_; 
v_releaseConnectionPermit_boxed_309_ = lean_unbox(v_releaseConnectionPermit_302_);
v_res_310_ = l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__8(v_releaseConnectionPermit_boxed_309_, v___f_303_, v_a_304_, v_connectionLimit_305_, v___f_306_, v_opt_307_);
lean_dec(v_opt_307_);
lean_dec_ref(v_a_304_);
return v_res_310_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__9(lean_object* v___f_311_, lean_object* v_action_312_, lean_object* v_a_313_, lean_object* v___f_314_, lean_object* v_x_315_){
_start:
{
if (lean_obj_tag(v_x_315_) == 0)
{
lean_object* v_a_317_; lean_object* v___x_319_; uint8_t v_isShared_320_; uint8_t v_isSharedCheck_325_; 
lean_dec_ref(v___f_314_);
lean_dec_ref(v_action_312_);
lean_dec(v___f_311_);
v_a_317_ = lean_ctor_get(v_x_315_, 0);
v_isSharedCheck_325_ = !lean_is_exclusive(v_x_315_);
if (v_isSharedCheck_325_ == 0)
{
v___x_319_ = v_x_315_;
v_isShared_320_ = v_isSharedCheck_325_;
goto v_resetjp_318_;
}
else
{
lean_inc(v_a_317_);
lean_dec(v_x_315_);
v___x_319_ = lean_box(0);
v_isShared_320_ = v_isSharedCheck_325_;
goto v_resetjp_318_;
}
v_resetjp_318_:
{
lean_object* v___x_322_; 
if (v_isShared_320_ == 0)
{
v___x_322_ = v___x_319_;
goto v_reusejp_321_;
}
else
{
lean_object* v_reuseFailAlloc_324_; 
v_reuseFailAlloc_324_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_324_, 0, v_a_317_);
v___x_322_ = v_reuseFailAlloc_324_;
goto v_reusejp_321_;
}
v_reusejp_321_:
{
lean_object* v___x_323_; 
v___x_323_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_323_, 0, v___x_322_);
return v___x_323_;
}
}
}
else
{
lean_object* v___x_326_; lean_object* v___x_327_; uint8_t v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___y_332_; 
lean_dec_ref_known(v_x_315_, 1);
v___x_326_ = lean_alloc_closure((void*)(l_Except_map), 5, 4);
lean_closure_set(v___x_326_, 0, lean_box(0));
lean_closure_set(v___x_326_, 1, lean_box(0));
lean_closure_set(v___x_326_, 2, lean_box(0));
lean_closure_set(v___x_326_, 3, v___f_311_);
v___x_327_ = lean_unsigned_to_nat(0u);
v___x_328_ = 0;
lean_inc_ref(v_a_313_);
v___x_329_ = lean_apply_1(v_action_312_, v_a_313_);
v___x_330_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___x_329_, v___f_314_, v___x_327_, v___x_328_);
if (lean_obj_tag(v___x_330_) == 0)
{
lean_object* v_a_334_; 
lean_dec_ref(v___x_326_);
v_a_334_ = lean_ctor_get(v___x_330_, 0);
lean_inc(v_a_334_);
lean_dec_ref_known(v___x_330_, 1);
if (lean_obj_tag(v_a_334_) == 0)
{
lean_object* v_a_335_; lean_object* v___x_337_; uint8_t v_isShared_338_; uint8_t v_isSharedCheck_342_; 
v_a_335_ = lean_ctor_get(v_a_334_, 0);
v_isSharedCheck_342_ = !lean_is_exclusive(v_a_334_);
if (v_isSharedCheck_342_ == 0)
{
v___x_337_ = v_a_334_;
v_isShared_338_ = v_isSharedCheck_342_;
goto v_resetjp_336_;
}
else
{
lean_inc(v_a_335_);
lean_dec(v_a_334_);
v___x_337_ = lean_box(0);
v_isShared_338_ = v_isSharedCheck_342_;
goto v_resetjp_336_;
}
v_resetjp_336_:
{
lean_object* v___x_340_; 
if (v_isShared_338_ == 0)
{
v___x_340_ = v___x_337_;
goto v_reusejp_339_;
}
else
{
lean_object* v_reuseFailAlloc_341_; 
v_reuseFailAlloc_341_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_341_, 0, v_a_335_);
v___x_340_ = v_reuseFailAlloc_341_;
goto v_reusejp_339_;
}
v_reusejp_339_:
{
v___y_332_ = v___x_340_;
goto v___jp_331_;
}
}
}
else
{
lean_object* v_a_343_; lean_object* v___x_345_; uint8_t v_isShared_346_; uint8_t v_isSharedCheck_351_; 
v_a_343_ = lean_ctor_get(v_a_334_, 0);
v_isSharedCheck_351_ = !lean_is_exclusive(v_a_334_);
if (v_isSharedCheck_351_ == 0)
{
v___x_345_ = v_a_334_;
v_isShared_346_ = v_isSharedCheck_351_;
goto v_resetjp_344_;
}
else
{
lean_inc(v_a_343_);
lean_dec(v_a_334_);
v___x_345_ = lean_box(0);
v_isShared_346_ = v_isSharedCheck_351_;
goto v_resetjp_344_;
}
v_resetjp_344_:
{
lean_object* v_fst_347_; lean_object* v___x_349_; 
v_fst_347_ = lean_ctor_get(v_a_343_, 0);
lean_inc(v_fst_347_);
lean_dec(v_a_343_);
if (v_isShared_346_ == 0)
{
lean_ctor_set(v___x_345_, 0, v_fst_347_);
v___x_349_ = v___x_345_;
goto v_reusejp_348_;
}
else
{
lean_object* v_reuseFailAlloc_350_; 
v_reuseFailAlloc_350_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_350_, 0, v_fst_347_);
v___x_349_ = v_reuseFailAlloc_350_;
goto v_reusejp_348_;
}
v_reusejp_348_:
{
v___y_332_ = v___x_349_;
goto v___jp_331_;
}
}
}
}
else
{
lean_object* v_a_352_; lean_object* v___x_354_; uint8_t v_isShared_355_; uint8_t v_isSharedCheck_360_; 
v_a_352_ = lean_ctor_get(v___x_330_, 0);
v_isSharedCheck_360_ = !lean_is_exclusive(v___x_330_);
if (v_isSharedCheck_360_ == 0)
{
v___x_354_ = v___x_330_;
v_isShared_355_ = v_isSharedCheck_360_;
goto v_resetjp_353_;
}
else
{
lean_inc(v_a_352_);
lean_dec(v___x_330_);
v___x_354_ = lean_box(0);
v_isShared_355_ = v_isSharedCheck_360_;
goto v_resetjp_353_;
}
v_resetjp_353_:
{
lean_object* v___x_356_; lean_object* v___x_358_; 
v___x_356_ = lean_task_map(v___x_326_, v_a_352_, v___x_327_, v___x_328_);
if (v_isShared_355_ == 0)
{
lean_ctor_set(v___x_354_, 0, v___x_356_);
v___x_358_ = v___x_354_;
goto v_reusejp_357_;
}
else
{
lean_object* v_reuseFailAlloc_359_; 
v_reuseFailAlloc_359_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_359_, 0, v___x_356_);
v___x_358_ = v_reuseFailAlloc_359_;
goto v_reusejp_357_;
}
v_reusejp_357_:
{
return v___x_358_;
}
}
}
v___jp_331_:
{
lean_object* v___x_333_; 
v___x_333_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_333_, 0, v___y_332_);
return v___x_333_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__9___boxed(lean_object* v___f_361_, lean_object* v_action_362_, lean_object* v_a_363_, lean_object* v___f_364_, lean_object* v_x_365_, lean_object* v___y_366_){
_start:
{
lean_object* v_res_367_; 
v_res_367_ = l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__9(v___f_361_, v_action_362_, v_a_363_, v___f_364_, v_x_365_);
lean_dec_ref(v_a_363_);
return v_res_367_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg(lean_object* v_s_377_, uint8_t v_releaseConnectionPermit_378_, lean_object* v_action_379_, lean_object* v_a_380_){
_start:
{
lean_object* v___x_382_; lean_object* v_context_383_; lean_object* v_activeConnections_384_; lean_object* v_connectionLimit_385_; lean_object* v_shutdownDone_386_; lean_object* v___f_387_; lean_object* v___f_388_; lean_object* v___f_389_; lean_object* v___f_390_; lean_object* v___f_391_; lean_object* v___f_392_; lean_object* v___f_393_; lean_object* v___f_394_; lean_object* v___f_395_; lean_object* v___x_396_; lean_object* v___f_397_; lean_object* v___f_398_; lean_object* v___x_399_; uint8_t v___x_400_; lean_object* v___x_1694__overap_401_; lean_object* v___x_402_; lean_object* v___x_403_; 
v___x_382_ = l_Std_Async_ContextAsync_instMonad;
v_context_383_ = lean_ctor_get(v_s_377_, 0);
lean_inc_ref(v_context_383_);
v_activeConnections_384_ = lean_ctor_get(v_s_377_, 1);
lean_inc_ref_n(v_activeConnections_384_, 2);
v_connectionLimit_385_ = lean_ctor_get(v_s_377_, 2);
lean_inc(v_connectionLimit_385_);
v_shutdownDone_386_ = lean_ctor_get(v_s_377_, 3);
lean_inc_ref(v_shutdownDone_386_);
lean_dec_ref(v_s_377_);
v___f_387_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__0));
v___f_388_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__1));
v___f_389_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__3___boxed), 4, 2);
lean_closure_set(v___f_389_, 0, v_context_383_);
lean_closure_set(v___f_389_, 1, v_shutdownDone_386_);
v___f_390_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__4___boxed), 5, 1);
lean_closure_set(v___f_390_, 0, v___f_389_);
v___f_391_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__2));
v___f_392_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__5));
v___f_393_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__6));
v___f_394_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__6___boxed), 9, 6);
lean_closure_set(v___f_394_, 0, v___x_382_);
lean_closure_set(v___f_394_, 1, v___f_391_);
lean_closure_set(v___f_394_, 2, v___f_390_);
lean_closure_set(v___f_394_, 3, v___f_392_);
lean_closure_set(v___f_394_, 4, v___f_393_);
lean_closure_set(v___f_394_, 5, v_activeConnections_384_);
lean_inc_ref_n(v_a_380_, 4);
lean_inc_ref(v___f_394_);
v___f_395_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__7___boxed), 4, 2);
lean_closure_set(v___f_395_, 0, v___f_394_);
lean_closure_set(v___f_395_, 1, v_a_380_);
v___x_396_ = lean_box(v_releaseConnectionPermit_378_);
v___f_397_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__8___boxed), 7, 5);
lean_closure_set(v___f_397_, 0, v___x_396_);
lean_closure_set(v___f_397_, 1, v___f_394_);
lean_closure_set(v___f_397_, 2, v_a_380_);
lean_closure_set(v___f_397_, 3, v_connectionLimit_385_);
lean_closure_set(v___f_397_, 4, v___f_395_);
v___f_398_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__9___boxed), 6, 4);
lean_closure_set(v___f_398_, 0, v___f_388_);
lean_closure_set(v___f_398_, 1, v_action_379_);
lean_closure_set(v___f_398_, 2, v_a_380_);
lean_closure_set(v___f_398_, 3, v___f_397_);
v___x_399_ = lean_unsigned_to_nat(0u);
v___x_400_ = 0;
v___x_1694__overap_401_ = l_Std_Mutex_atomically___redArg(v___x_382_, v___f_392_, v___f_393_, v_activeConnections_384_, v___f_387_);
v___x_402_ = lean_apply_2(v___x_1694__overap_401_, v_a_380_, lean_box(0));
v___x_403_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_399_, v___x_400_, v___x_402_, v___f_398_);
return v___x_403_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___boxed(lean_object* v_s_404_, lean_object* v_releaseConnectionPermit_405_, lean_object* v_action_406_, lean_object* v_a_407_, lean_object* v_a_408_){
_start:
{
uint8_t v_releaseConnectionPermit_boxed_409_; lean_object* v_res_410_; 
v_releaseConnectionPermit_boxed_409_ = lean_unbox(v_releaseConnectionPermit_405_);
v_res_410_ = l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg(v_s_404_, v_releaseConnectionPermit_boxed_409_, v_action_406_, v_a_407_);
lean_dec_ref(v_a_407_);
return v_res_410_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation(lean_object* v_00_u03b1_411_, lean_object* v_s_412_, uint8_t v_releaseConnectionPermit_413_, lean_object* v_action_414_, lean_object* v_a_415_){
_start:
{
lean_object* v___x_417_; lean_object* v_context_418_; lean_object* v_activeConnections_419_; lean_object* v_connectionLimit_420_; lean_object* v_shutdownDone_421_; lean_object* v___f_422_; lean_object* v___f_423_; lean_object* v___f_424_; lean_object* v___f_425_; lean_object* v___f_426_; lean_object* v___f_427_; lean_object* v___f_428_; lean_object* v___f_429_; lean_object* v___f_430_; lean_object* v___x_431_; lean_object* v___f_432_; lean_object* v___f_433_; lean_object* v___x_434_; uint8_t v___x_435_; lean_object* v___x_1846__overap_436_; lean_object* v___x_437_; lean_object* v___x_438_; 
v___x_417_ = l_Std_Async_ContextAsync_instMonad;
v_context_418_ = lean_ctor_get(v_s_412_, 0);
lean_inc_ref(v_context_418_);
v_activeConnections_419_ = lean_ctor_get(v_s_412_, 1);
lean_inc_ref_n(v_activeConnections_419_, 2);
v_connectionLimit_420_ = lean_ctor_get(v_s_412_, 2);
lean_inc(v_connectionLimit_420_);
v_shutdownDone_421_ = lean_ctor_get(v_s_412_, 3);
lean_inc_ref(v_shutdownDone_421_);
lean_dec_ref(v_s_412_);
v___f_422_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__0));
v___f_423_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__1));
v___f_424_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__3___boxed), 4, 2);
lean_closure_set(v___f_424_, 0, v_context_418_);
lean_closure_set(v___f_424_, 1, v_shutdownDone_421_);
v___f_425_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__4___boxed), 5, 1);
lean_closure_set(v___f_425_, 0, v___f_424_);
v___f_426_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__2));
v___f_427_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__5));
v___f_428_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__6));
v___f_429_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__6___boxed), 9, 6);
lean_closure_set(v___f_429_, 0, v___x_417_);
lean_closure_set(v___f_429_, 1, v___f_426_);
lean_closure_set(v___f_429_, 2, v___f_425_);
lean_closure_set(v___f_429_, 3, v___f_427_);
lean_closure_set(v___f_429_, 4, v___f_428_);
lean_closure_set(v___f_429_, 5, v_activeConnections_419_);
lean_inc_ref_n(v_a_415_, 4);
lean_inc_ref(v___f_429_);
v___f_430_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__7___boxed), 4, 2);
lean_closure_set(v___f_430_, 0, v___f_429_);
lean_closure_set(v___f_430_, 1, v_a_415_);
v___x_431_ = lean_box(v_releaseConnectionPermit_413_);
v___f_432_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__8___boxed), 7, 5);
lean_closure_set(v___f_432_, 0, v___x_431_);
lean_closure_set(v___f_432_, 1, v___f_429_);
lean_closure_set(v___f_432_, 2, v_a_415_);
lean_closure_set(v___f_432_, 3, v_connectionLimit_420_);
lean_closure_set(v___f_432_, 4, v___f_430_);
v___f_433_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__9___boxed), 6, 4);
lean_closure_set(v___f_433_, 0, v___f_423_);
lean_closure_set(v___f_433_, 1, v_action_414_);
lean_closure_set(v___f_433_, 2, v_a_415_);
lean_closure_set(v___f_433_, 3, v___f_432_);
v___x_434_ = lean_unsigned_to_nat(0u);
v___x_435_ = 0;
v___x_1846__overap_436_ = l_Std_Mutex_atomically___redArg(v___x_417_, v___f_427_, v___f_428_, v_activeConnections_419_, v___f_422_);
v___x_437_ = lean_apply_2(v___x_1846__overap_436_, v_a_415_, lean_box(0));
v___x_438_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_434_, v___x_435_, v___x_437_, v___f_433_);
return v___x_438_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___boxed(lean_object* v_00_u03b1_439_, lean_object* v_s_440_, lean_object* v_releaseConnectionPermit_441_, lean_object* v_action_442_, lean_object* v_a_443_, lean_object* v_a_444_){
_start:
{
uint8_t v_releaseConnectionPermit_boxed_445_; lean_object* v_res_446_; 
v_releaseConnectionPermit_boxed_445_ = lean_unbox(v_releaseConnectionPermit_441_);
v_res_446_ = l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation(v_00_u03b1_439_, v_s_440_, v_releaseConnectionPermit_boxed_445_, v_action_442_, v_a_443_);
lean_dec_ref(v_a_443_);
return v_res_446_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__0(lean_object* v_x_447_, lean_object* v_____r_448_, lean_object* v___y_449_){
_start:
{
lean_object* v___x_451_; 
v___x_451_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_451_, 0, v_x_447_);
return v___x_451_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__0___boxed(lean_object* v_x_452_, lean_object* v_____r_453_, lean_object* v___y_454_, lean_object* v___y_455_){
_start:
{
lean_object* v_res_456_; 
v_res_456_ = l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__0(v_x_452_, v_____r_453_, v___y_454_);
lean_dec_ref(v___y_454_);
return v_res_456_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__1(lean_object* v___f_457_, lean_object* v_a_458_, lean_object* v_x_459_){
_start:
{
if (lean_obj_tag(v_x_459_) == 0)
{
lean_object* v_a_461_; lean_object* v___x_463_; uint8_t v_isShared_464_; uint8_t v_isSharedCheck_469_; 
lean_dec_ref(v___f_457_);
v_a_461_ = lean_ctor_get(v_x_459_, 0);
v_isSharedCheck_469_ = !lean_is_exclusive(v_x_459_);
if (v_isSharedCheck_469_ == 0)
{
v___x_463_ = v_x_459_;
v_isShared_464_ = v_isSharedCheck_469_;
goto v_resetjp_462_;
}
else
{
lean_inc(v_a_461_);
lean_dec(v_x_459_);
v___x_463_ = lean_box(0);
v_isShared_464_ = v_isSharedCheck_469_;
goto v_resetjp_462_;
}
v_resetjp_462_:
{
lean_object* v___x_466_; 
if (v_isShared_464_ == 0)
{
v___x_466_ = v___x_463_;
goto v_reusejp_465_;
}
else
{
lean_object* v_reuseFailAlloc_468_; 
v_reuseFailAlloc_468_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_468_, 0, v_a_461_);
v___x_466_ = v_reuseFailAlloc_468_;
goto v_reusejp_465_;
}
v_reusejp_465_:
{
lean_object* v___x_467_; 
v___x_467_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_467_, 0, v___x_466_);
return v___x_467_;
}
}
}
else
{
lean_object* v_a_470_; lean_object* v___x_471_; 
v_a_470_ = lean_ctor_get(v_x_459_, 0);
lean_inc(v_a_470_);
lean_dec_ref_known(v_x_459_, 1);
lean_inc_ref(v_a_458_);
v___x_471_ = lean_apply_3(v___f_457_, v_a_470_, v_a_458_, lean_box(0));
return v___x_471_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__1___boxed(lean_object* v___f_472_, lean_object* v_a_473_, lean_object* v_x_474_, lean_object* v___y_475_){
_start:
{
lean_object* v_res_476_; 
v_res_476_ = l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__1(v___f_472_, v_a_473_, v_x_474_);
lean_dec_ref(v_a_473_);
return v_res_476_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__2(lean_object* v_a_477_, lean_object* v_s_478_, lean_object* v_x_479_){
_start:
{
if (lean_obj_tag(v_x_479_) == 0)
{
lean_object* v_a_481_; lean_object* v___f_482_; uint8_t v___x_483_; 
v_a_481_ = lean_ctor_get(v_x_479_, 0);
lean_inc_ref(v_x_479_);
v___f_482_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_482_, 0, v_x_479_);
v___x_483_ = l_IO_Error_isCanceled(v_a_481_);
if (v___x_483_ == 0)
{
lean_object* v___x_484_; lean_object* v___x_485_; 
lean_dec_ref(v___f_482_);
lean_dec_ref(v_s_478_);
v___x_484_ = lean_box(0);
v___x_485_ = l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__0(v_x_479_, v___x_484_, v_a_477_);
return v___x_485_;
}
else
{
lean_object* v___x_487_; uint8_t v_isShared_488_; uint8_t v_isSharedCheck_500_; 
v_isSharedCheck_500_ = !lean_is_exclusive(v_x_479_);
if (v_isSharedCheck_500_ == 0)
{
lean_object* v_unused_501_; 
v_unused_501_ = lean_ctor_get(v_x_479_, 0);
lean_dec(v_unused_501_);
v___x_487_ = v_x_479_;
v_isShared_488_ = v_isSharedCheck_500_;
goto v_resetjp_486_;
}
else
{
lean_dec(v_x_479_);
v___x_487_ = lean_box(0);
v_isShared_488_ = v_isSharedCheck_500_;
goto v_resetjp_486_;
}
v_resetjp_486_:
{
lean_object* v_context_489_; lean_object* v___f_490_; lean_object* v___x_491_; lean_object* v___x_492_; uint8_t v___x_493_; lean_object* v___x_494_; lean_object* v___x_496_; 
v_context_489_ = lean_ctor_get(v_s_478_, 0);
lean_inc_ref(v_context_489_);
lean_dec_ref(v_s_478_);
lean_inc_ref(v_a_477_);
v___f_490_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_490_, 0, v___f_482_);
lean_closure_set(v___f_490_, 1, v_a_477_);
v___x_491_ = lean_box(1);
v___x_492_ = lean_unsigned_to_nat(0u);
v___x_493_ = 0;
v___x_494_ = l_Std_CancellationContext_cancel(v_context_489_, v___x_491_);
if (v_isShared_488_ == 0)
{
lean_ctor_set_tag(v___x_487_, 1);
lean_ctor_set(v___x_487_, 0, v___x_494_);
v___x_496_ = v___x_487_;
goto v_reusejp_495_;
}
else
{
lean_object* v_reuseFailAlloc_499_; 
v_reuseFailAlloc_499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_499_, 0, v___x_494_);
v___x_496_ = v_reuseFailAlloc_499_;
goto v_reusejp_495_;
}
v_reusejp_495_:
{
lean_object* v___x_497_; lean_object* v___x_498_; 
v___x_497_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_497_, 0, v___x_496_);
v___x_498_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_492_, v___x_493_, v___x_497_, v___f_490_);
return v___x_498_;
}
}
}
}
else
{
lean_object* v___x_502_; 
lean_dec_ref(v_s_478_);
v___x_502_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_502_, 0, v_x_479_);
return v___x_502_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__2___boxed(lean_object* v_a_503_, lean_object* v_s_504_, lean_object* v_x_505_, lean_object* v___y_506_){
_start:
{
lean_object* v_res_507_; 
v_res_507_ = l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__2(v_a_503_, v_s_504_, v_x_505_);
lean_dec_ref(v_a_503_);
return v_res_507_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg(lean_object* v_s_508_, lean_object* v_action_509_, lean_object* v_a_510_){
_start:
{
lean_object* v___f_512_; lean_object* v___x_513_; uint8_t v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; 
lean_inc_ref_n(v_a_510_, 2);
v___f_512_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_512_, 0, v_a_510_);
lean_closure_set(v___f_512_, 1, v_s_508_);
v___x_513_ = lean_unsigned_to_nat(0u);
v___x_514_ = 0;
v___x_515_ = lean_apply_2(v_action_509_, v_a_510_, lean_box(0));
v___x_516_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_513_, v___x_514_, v___x_515_, v___f_512_);
return v___x_516_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___boxed(lean_object* v_s_517_, lean_object* v_action_518_, lean_object* v_a_519_, lean_object* v_a_520_){
_start:
{
lean_object* v_res_521_; 
v_res_521_ = l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg(v_s_517_, v_action_518_, v_a_519_);
lean_dec_ref(v_a_519_);
return v_res_521_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled(lean_object* v_00_u03b1_522_, lean_object* v_s_523_, lean_object* v_action_524_, lean_object* v_a_525_){
_start:
{
lean_object* v___f_527_; lean_object* v___x_528_; uint8_t v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; 
lean_inc_ref_n(v_a_525_, 2);
v___f_527_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_527_, 0, v_a_525_);
lean_closure_set(v___f_527_, 1, v_s_523_);
v___x_528_ = lean_unsigned_to_nat(0u);
v___x_529_ = 0;
v___x_530_ = lean_apply_2(v_action_524_, v_a_525_, lean_box(0));
v___x_531_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_528_, v___x_529_, v___x_530_, v___f_527_);
return v___x_531_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___boxed(lean_object* v_00_u03b1_532_, lean_object* v_s_533_, lean_object* v_action_534_, lean_object* v_a_535_, lean_object* v_a_536_){
_start:
{
lean_object* v_res_537_; 
v_res_537_ = l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled(v_00_u03b1_532_, v_s_533_, v_action_534_, v_a_535_);
lean_dec_ref(v_a_535_);
return v_res_537_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__0(lean_object* v_a_538_){
_start:
{
lean_object* v___x_539_; 
v___x_539_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_539_, 0, v_a_538_);
return v___x_539_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__1(lean_object* v_x_540_){
_start:
{
lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; 
v___x_542_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_542_, 0, v_x_540_);
v___x_543_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_543_, 0, v___x_542_);
v___x_544_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_544_, 0, v___x_543_);
return v___x_544_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__1___boxed(lean_object* v_x_545_, lean_object* v___y_546_){
_start:
{
lean_object* v_res_547_; 
v_res_547_ = l_Std_Http_Server_serve___redArg___lam__1(v_x_545_);
return v_res_547_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__2(lean_object* v_x_552_){
_start:
{
lean_object* v___x_554_; 
v___x_554_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___lam__2___closed__1));
return v___x_554_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__2___boxed(lean_object* v_x_555_, lean_object* v___y_556_){
_start:
{
lean_object* v_res_557_; 
v_res_557_ = l_Std_Http_Server_serve___redArg___lam__2(v_x_555_);
return v_res_557_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__3(lean_object* v_x_558_){
_start:
{
lean_object* v_fst_559_; 
v_fst_559_ = lean_ctor_get(v_x_558_, 0);
lean_inc(v_fst_559_);
return v_fst_559_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__3___boxed(lean_object* v_x_560_){
_start:
{
lean_object* v_res_561_; 
v_res_561_ = l_Std_Http_Server_serve___redArg___lam__3(v_x_560_);
lean_dec_ref(v_x_560_);
return v_res_561_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__7(lean_object* v_x_562_){
_start:
{
if (lean_obj_tag(v_x_562_) == 0)
{
lean_object* v_a_564_; lean_object* v___x_566_; uint8_t v_isShared_567_; uint8_t v_isSharedCheck_572_; 
v_a_564_ = lean_ctor_get(v_x_562_, 0);
v_isSharedCheck_572_ = !lean_is_exclusive(v_x_562_);
if (v_isSharedCheck_572_ == 0)
{
v___x_566_ = v_x_562_;
v_isShared_567_ = v_isSharedCheck_572_;
goto v_resetjp_565_;
}
else
{
lean_inc(v_a_564_);
lean_dec(v_x_562_);
v___x_566_ = lean_box(0);
v_isShared_567_ = v_isSharedCheck_572_;
goto v_resetjp_565_;
}
v_resetjp_565_:
{
lean_object* v___x_569_; 
if (v_isShared_567_ == 0)
{
v___x_569_ = v___x_566_;
goto v_reusejp_568_;
}
else
{
lean_object* v_reuseFailAlloc_571_; 
v_reuseFailAlloc_571_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_571_, 0, v_a_564_);
v___x_569_ = v_reuseFailAlloc_571_;
goto v_reusejp_568_;
}
v_reusejp_568_:
{
lean_object* v___x_570_; 
v___x_570_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_570_, 0, v___x_569_);
return v___x_570_;
}
}
}
else
{
lean_object* v_a_573_; lean_object* v___x_575_; uint8_t v_isShared_576_; uint8_t v_isSharedCheck_583_; 
v_a_573_ = lean_ctor_get(v_x_562_, 0);
v_isSharedCheck_583_ = !lean_is_exclusive(v_x_562_);
if (v_isSharedCheck_583_ == 0)
{
v___x_575_ = v_x_562_;
v_isShared_576_ = v_isSharedCheck_583_;
goto v_resetjp_574_;
}
else
{
lean_inc(v_a_573_);
lean_dec(v_x_562_);
v___x_575_ = lean_box(0);
v_isShared_576_ = v_isSharedCheck_583_;
goto v_resetjp_574_;
}
v_resetjp_574_:
{
lean_object* v_token_577_; lean_object* v___x_578_; lean_object* v___x_580_; 
v_token_577_ = lean_ctor_get(v_a_573_, 1);
lean_inc_ref(v_token_577_);
lean_dec(v_a_573_);
v___x_578_ = l_Std_CancellationToken_selector(v_token_577_);
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 0, v___x_578_);
v___x_580_ = v___x_575_;
goto v_reusejp_579_;
}
else
{
lean_object* v_reuseFailAlloc_582_; 
v_reuseFailAlloc_582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_582_, 0, v___x_578_);
v___x_580_ = v_reuseFailAlloc_582_;
goto v_reusejp_579_;
}
v_reusejp_579_:
{
lean_object* v___x_581_; 
v___x_581_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_581_, 0, v___x_580_);
return v___x_581_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__7___boxed(lean_object* v_x_584_, lean_object* v___y_585_){
_start:
{
lean_object* v_res_586_; 
v_res_586_ = l_Std_Http_Server_serve___redArg___lam__7(v_x_584_);
return v_res_586_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__4(lean_object* v_x_587_){
_start:
{
if (lean_obj_tag(v_x_587_) == 0)
{
lean_object* v___x_589_; 
v___x_589_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_589_, 0, v_x_587_);
return v___x_589_;
}
else
{
lean_object* v___x_590_; 
lean_dec_ref_known(v_x_587_, 1);
v___x_590_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__0___closed__1));
return v___x_590_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__4___boxed(lean_object* v_x_591_, lean_object* v___y_592_){
_start:
{
lean_object* v_res_593_; 
v_res_593_ = l_Std_Http_Server_serve___redArg___lam__4(v_x_591_);
return v_res_593_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__5(lean_object* v_x_594_, lean_object* v_x_595_){
_start:
{
if (lean_obj_tag(v_x_595_) == 0)
{
lean_object* v_a_597_; lean_object* v___x_599_; uint8_t v_isShared_600_; uint8_t v_isSharedCheck_605_; 
lean_dec_ref(v_x_594_);
v_a_597_ = lean_ctor_get(v_x_595_, 0);
v_isSharedCheck_605_ = !lean_is_exclusive(v_x_595_);
if (v_isSharedCheck_605_ == 0)
{
v___x_599_ = v_x_595_;
v_isShared_600_ = v_isSharedCheck_605_;
goto v_resetjp_598_;
}
else
{
lean_inc(v_a_597_);
lean_dec(v_x_595_);
v___x_599_ = lean_box(0);
v_isShared_600_ = v_isSharedCheck_605_;
goto v_resetjp_598_;
}
v_resetjp_598_:
{
lean_object* v___x_602_; 
if (v_isShared_600_ == 0)
{
v___x_602_ = v___x_599_;
goto v_reusejp_601_;
}
else
{
lean_object* v_reuseFailAlloc_604_; 
v_reuseFailAlloc_604_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_604_, 0, v_a_597_);
v___x_602_ = v_reuseFailAlloc_604_;
goto v_reusejp_601_;
}
v_reusejp_601_:
{
lean_object* v___x_603_; 
v___x_603_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_603_, 0, v___x_602_);
return v___x_603_;
}
}
}
else
{
lean_object* v___x_606_; 
lean_dec_ref_known(v_x_595_, 1);
v___x_606_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_606_, 0, v_x_594_);
return v___x_606_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__5___boxed(lean_object* v_x_607_, lean_object* v_x_608_, lean_object* v___y_609_){
_start:
{
lean_object* v_res_610_; 
v_res_610_ = l_Std_Http_Server_serve___redArg___lam__5(v_x_607_, v_x_608_);
return v_res_610_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__10(lean_object* v___x_611_, lean_object* v_x_612_){
_start:
{
lean_object* v___x_613_; lean_object* v___x_614_; 
v___x_613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_613_, 0, v___x_611_);
lean_ctor_set(v___x_613_, 1, v___x_611_);
v___x_614_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_614_, 0, v___x_613_);
return v___x_614_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__6(lean_object* v___x_615_, lean_object* v_____r_616_, lean_object* v___y_617_){
_start:
{
lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; 
v___x_619_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_619_, 0, v___x_615_);
v___x_620_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_620_, 0, v___x_619_);
v___x_621_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_621_, 0, v___x_620_);
return v___x_621_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__6___boxed(lean_object* v___x_622_, lean_object* v_____r_623_, lean_object* v___y_624_, lean_object* v___y_625_){
_start:
{
lean_object* v_res_626_; 
v_res_626_ = l_Std_Http_Server_serve___redArg___lam__6(v___x_622_, v_____r_623_, v___y_624_);
lean_dec_ref(v___y_624_);
return v_res_626_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__8(lean_object* v___x_627_, lean_object* v_x_628_){
_start:
{
if (lean_obj_tag(v_x_628_) == 0)
{
lean_object* v_a_630_; lean_object* v___x_632_; uint8_t v_isShared_633_; uint8_t v_isSharedCheck_638_; 
v_a_630_ = lean_ctor_get(v_x_628_, 0);
v_isSharedCheck_638_ = !lean_is_exclusive(v_x_628_);
if (v_isSharedCheck_638_ == 0)
{
v___x_632_ = v_x_628_;
v_isShared_633_ = v_isSharedCheck_638_;
goto v_resetjp_631_;
}
else
{
lean_inc(v_a_630_);
lean_dec(v_x_628_);
v___x_632_ = lean_box(0);
v_isShared_633_ = v_isSharedCheck_638_;
goto v_resetjp_631_;
}
v_resetjp_631_:
{
lean_object* v___x_635_; 
if (v_isShared_633_ == 0)
{
v___x_635_ = v___x_632_;
goto v_reusejp_634_;
}
else
{
lean_object* v_reuseFailAlloc_637_; 
v_reuseFailAlloc_637_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_637_, 0, v_a_630_);
v___x_635_ = v_reuseFailAlloc_637_;
goto v_reusejp_634_;
}
v_reusejp_634_:
{
lean_object* v___x_636_; 
v___x_636_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_636_, 0, v___x_635_);
return v___x_636_;
}
}
}
else
{
lean_object* v___x_640_; uint8_t v_isShared_641_; uint8_t v_isSharedCheck_647_; 
v_isSharedCheck_647_ = !lean_is_exclusive(v_x_628_);
if (v_isSharedCheck_647_ == 0)
{
lean_object* v_unused_648_; 
v_unused_648_ = lean_ctor_get(v_x_628_, 0);
lean_dec(v_unused_648_);
v___x_640_ = v_x_628_;
v_isShared_641_ = v_isSharedCheck_647_;
goto v_resetjp_639_;
}
else
{
lean_dec(v_x_628_);
v___x_640_ = lean_box(0);
v_isShared_641_ = v_isSharedCheck_647_;
goto v_resetjp_639_;
}
v_resetjp_639_:
{
lean_object* v___x_642_; lean_object* v___x_644_; 
v___x_642_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_642_, 0, v___x_627_);
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 0, v___x_642_);
v___x_644_ = v___x_640_;
goto v_reusejp_643_;
}
else
{
lean_object* v_reuseFailAlloc_646_; 
v_reuseFailAlloc_646_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_646_, 0, v___x_642_);
v___x_644_ = v_reuseFailAlloc_646_;
goto v_reusejp_643_;
}
v_reusejp_643_:
{
lean_object* v___x_645_; 
v___x_645_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_645_, 0, v___x_644_);
return v___x_645_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__8___boxed(lean_object* v___x_649_, lean_object* v_x_650_, lean_object* v___y_651_){
_start:
{
lean_object* v_res_652_; 
v_res_652_ = l_Std_Http_Server_serve___redArg___lam__8(v___x_649_, v_x_650_);
return v_res_652_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__9(lean_object* v___f_653_, lean_object* v___y_654_, lean_object* v_x_655_){
_start:
{
if (lean_obj_tag(v_x_655_) == 0)
{
lean_object* v_a_657_; lean_object* v___x_659_; uint8_t v_isShared_660_; uint8_t v_isSharedCheck_665_; 
lean_dec_ref(v___f_653_);
v_a_657_ = lean_ctor_get(v_x_655_, 0);
v_isSharedCheck_665_ = !lean_is_exclusive(v_x_655_);
if (v_isSharedCheck_665_ == 0)
{
v___x_659_ = v_x_655_;
v_isShared_660_ = v_isSharedCheck_665_;
goto v_resetjp_658_;
}
else
{
lean_inc(v_a_657_);
lean_dec(v_x_655_);
v___x_659_ = lean_box(0);
v_isShared_660_ = v_isSharedCheck_665_;
goto v_resetjp_658_;
}
v_resetjp_658_:
{
lean_object* v___x_662_; 
if (v_isShared_660_ == 0)
{
v___x_662_ = v___x_659_;
goto v_reusejp_661_;
}
else
{
lean_object* v_reuseFailAlloc_664_; 
v_reuseFailAlloc_664_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_664_, 0, v_a_657_);
v___x_662_ = v_reuseFailAlloc_664_;
goto v_reusejp_661_;
}
v_reusejp_661_:
{
lean_object* v___x_663_; 
v___x_663_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_663_, 0, v___x_662_);
return v___x_663_;
}
}
}
else
{
lean_object* v_a_666_; lean_object* v___x_667_; 
v_a_666_ = lean_ctor_get(v_x_655_, 0);
lean_inc(v_a_666_);
lean_dec_ref_known(v_x_655_, 1);
lean_inc_ref(v___y_654_);
v___x_667_ = lean_apply_3(v___f_653_, v_a_666_, v___y_654_, lean_box(0));
return v___x_667_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__9___boxed(lean_object* v___f_668_, lean_object* v___y_669_, lean_object* v_x_670_, lean_object* v___y_671_){
_start:
{
lean_object* v_res_672_; 
v_res_672_ = l_Std_Http_Server_serve___redArg___lam__9(v___f_668_, v___y_669_, v_x_670_);
lean_dec_ref(v___y_669_);
return v_res_672_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__12(lean_object* v___f_673_, lean_object* v_a_674_, lean_object* v_x_675_){
_start:
{
if (lean_obj_tag(v_x_675_) == 0)
{
lean_object* v___x_677_; 
lean_dec_ref(v_a_674_);
lean_dec_ref(v___f_673_);
v___x_677_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_677_, 0, v_x_675_);
return v___x_677_;
}
else
{
lean_object* v_a_678_; lean_object* v___x_679_; 
v_a_678_ = lean_ctor_get(v_x_675_, 0);
lean_inc(v_a_678_);
lean_dec_ref_known(v_x_675_, 1);
v___x_679_ = lean_apply_3(v___f_673_, v_a_678_, v_a_674_, lean_box(0));
return v___x_679_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__12___boxed(lean_object* v___f_680_, lean_object* v_a_681_, lean_object* v_x_682_, lean_object* v___y_683_){
_start:
{
lean_object* v_res_684_; 
v_res_684_ = l_Std_Http_Server_serve___redArg___lam__12(v___f_680_, v_a_681_, v_x_682_);
return v_res_684_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__11(uint8_t v_permitAcquired_685_, lean_object* v___f_686_, lean_object* v___x_687_, lean_object* v_a_688_, lean_object* v_connectionLimit_689_, lean_object* v___x_690_, uint8_t v___x_691_, lean_object* v___f_692_, lean_object* v_opt_693_){
_start:
{
if (v_permitAcquired_685_ == 0)
{
lean_object* v___x_695_; 
lean_dec_ref(v___f_692_);
lean_dec(v___x_690_);
lean_dec(v_connectionLimit_689_);
v___x_695_ = lean_apply_3(v___f_686_, v___x_687_, v_a_688_, lean_box(0));
return v___x_695_;
}
else
{
if (lean_obj_tag(v_connectionLimit_689_) == 1)
{
lean_object* v_val_696_; lean_object* v___x_698_; uint8_t v_isShared_699_; uint8_t v_isSharedCheck_706_; 
lean_dec_ref(v_a_688_);
lean_dec_ref(v___f_686_);
v_val_696_ = lean_ctor_get(v_connectionLimit_689_, 0);
v_isSharedCheck_706_ = !lean_is_exclusive(v_connectionLimit_689_);
if (v_isSharedCheck_706_ == 0)
{
v___x_698_ = v_connectionLimit_689_;
v_isShared_699_ = v_isSharedCheck_706_;
goto v_resetjp_697_;
}
else
{
lean_inc(v_val_696_);
lean_dec(v_connectionLimit_689_);
v___x_698_ = lean_box(0);
v_isShared_699_ = v_isSharedCheck_706_;
goto v_resetjp_697_;
}
v_resetjp_697_:
{
lean_object* v___x_700_; lean_object* v___x_702_; 
v___x_700_ = l_Std_Semaphore_release(v_val_696_);
if (v_isShared_699_ == 0)
{
lean_ctor_set(v___x_698_, 0, v___x_700_);
v___x_702_ = v___x_698_;
goto v_reusejp_701_;
}
else
{
lean_object* v_reuseFailAlloc_705_; 
v_reuseFailAlloc_705_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_705_, 0, v___x_700_);
v___x_702_ = v_reuseFailAlloc_705_;
goto v_reusejp_701_;
}
v_reusejp_701_:
{
lean_object* v___x_703_; lean_object* v___x_704_; 
v___x_703_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_703_, 0, v___x_702_);
v___x_704_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_690_, v___x_691_, v___x_703_, v___f_692_);
return v___x_704_;
}
}
}
else
{
lean_object* v___x_707_; 
lean_dec_ref(v___f_692_);
lean_dec(v___x_690_);
lean_dec(v_connectionLimit_689_);
v___x_707_ = lean_apply_3(v___f_686_, v___x_687_, v_a_688_, lean_box(0));
return v___x_707_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__11___boxed(lean_object* v_permitAcquired_708_, lean_object* v___f_709_, lean_object* v___x_710_, lean_object* v_a_711_, lean_object* v_connectionLimit_712_, lean_object* v___x_713_, lean_object* v___x_714_, lean_object* v___f_715_, lean_object* v_opt_716_, lean_object* v___y_717_){
_start:
{
uint8_t v_permitAcquired_boxed_718_; uint8_t v___x_12824__boxed_719_; lean_object* v_res_720_; 
v_permitAcquired_boxed_718_ = lean_unbox(v_permitAcquired_708_);
v___x_12824__boxed_719_ = lean_unbox(v___x_714_);
v_res_720_ = l_Std_Http_Server_serve___redArg___lam__11(v_permitAcquired_boxed_718_, v___f_709_, v___x_710_, v_a_711_, v_connectionLimit_712_, v___x_713_, v___x_12824__boxed_719_, v___f_715_, v_opt_716_);
lean_dec(v_opt_716_);
return v_res_720_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__13(lean_object* v___f_721_, lean_object* v___x_722_, lean_object* v_inst_723_, lean_object* v_val_724_, lean_object* v_handler_725_, lean_object* v_config_726_, lean_object* v_extensions_727_, lean_object* v_a_728_, lean_object* v___f_729_, lean_object* v___x_730_, uint8_t v___x_731_, lean_object* v_x_732_){
_start:
{
if (lean_obj_tag(v_x_732_) == 0)
{
lean_object* v___x_734_; 
lean_dec(v___x_730_);
lean_dec_ref(v___f_729_);
lean_dec_ref(v_a_728_);
lean_dec(v_extensions_727_);
lean_dec_ref(v_config_726_);
lean_dec(v_handler_725_);
lean_dec(v_val_724_);
lean_dec_ref(v_inst_723_);
lean_dec_ref(v___x_722_);
lean_dec_ref(v___f_721_);
v___x_734_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_734_, 0, v_x_732_);
return v___x_734_;
}
else
{
lean_object* v___x_736_; uint8_t v_isShared_737_; uint8_t v_isSharedCheck_773_; 
v_isSharedCheck_773_ = !lean_is_exclusive(v_x_732_);
if (v_isSharedCheck_773_ == 0)
{
lean_object* v_unused_774_; 
v_unused_774_ = lean_ctor_get(v_x_732_, 0);
lean_dec(v_unused_774_);
v___x_736_ = v_x_732_;
v_isShared_737_ = v_isSharedCheck_773_;
goto v_resetjp_735_;
}
else
{
lean_dec(v_x_732_);
v___x_736_ = lean_box(0);
v_isShared_737_ = v_isSharedCheck_773_;
goto v_resetjp_735_;
}
v_resetjp_735_:
{
lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___y_742_; 
v___x_738_ = lean_alloc_closure((void*)(l_Except_map), 5, 4);
lean_closure_set(v___x_738_, 0, lean_box(0));
lean_closure_set(v___x_738_, 1, lean_box(0));
lean_closure_set(v___x_738_, 2, lean_box(0));
lean_closure_set(v___x_738_, 3, v___f_721_);
v___x_739_ = lean_alloc_closure((void*)(l_Std_Http_Server_serveConnection___boxed), 10, 9);
lean_closure_set(v___x_739_, 0, lean_box(0));
lean_closure_set(v___x_739_, 1, lean_box(0));
lean_closure_set(v___x_739_, 2, v___x_722_);
lean_closure_set(v___x_739_, 3, v_inst_723_);
lean_closure_set(v___x_739_, 4, v_val_724_);
lean_closure_set(v___x_739_, 5, v_handler_725_);
lean_closure_set(v___x_739_, 6, v_config_726_);
lean_closure_set(v___x_739_, 7, v_extensions_727_);
lean_closure_set(v___x_739_, 8, v_a_728_);
lean_inc(v___x_730_);
v___x_740_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___x_739_, v___f_729_, v___x_730_, v___x_731_);
if (lean_obj_tag(v___x_740_) == 0)
{
lean_object* v_a_746_; 
lean_dec_ref(v___x_738_);
lean_dec(v___x_730_);
v_a_746_ = lean_ctor_get(v___x_740_, 0);
lean_inc(v_a_746_);
lean_dec_ref_known(v___x_740_, 1);
if (lean_obj_tag(v_a_746_) == 0)
{
lean_object* v_a_747_; lean_object* v___x_749_; uint8_t v_isShared_750_; uint8_t v_isSharedCheck_754_; 
v_a_747_ = lean_ctor_get(v_a_746_, 0);
v_isSharedCheck_754_ = !lean_is_exclusive(v_a_746_);
if (v_isSharedCheck_754_ == 0)
{
v___x_749_ = v_a_746_;
v_isShared_750_ = v_isSharedCheck_754_;
goto v_resetjp_748_;
}
else
{
lean_inc(v_a_747_);
lean_dec(v_a_746_);
v___x_749_ = lean_box(0);
v_isShared_750_ = v_isSharedCheck_754_;
goto v_resetjp_748_;
}
v_resetjp_748_:
{
lean_object* v___x_752_; 
if (v_isShared_750_ == 0)
{
v___x_752_ = v___x_749_;
goto v_reusejp_751_;
}
else
{
lean_object* v_reuseFailAlloc_753_; 
v_reuseFailAlloc_753_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_753_, 0, v_a_747_);
v___x_752_ = v_reuseFailAlloc_753_;
goto v_reusejp_751_;
}
v_reusejp_751_:
{
v___y_742_ = v___x_752_;
goto v___jp_741_;
}
}
}
else
{
lean_object* v_a_755_; lean_object* v___x_757_; uint8_t v_isShared_758_; uint8_t v_isSharedCheck_763_; 
v_a_755_ = lean_ctor_get(v_a_746_, 0);
v_isSharedCheck_763_ = !lean_is_exclusive(v_a_746_);
if (v_isSharedCheck_763_ == 0)
{
v___x_757_ = v_a_746_;
v_isShared_758_ = v_isSharedCheck_763_;
goto v_resetjp_756_;
}
else
{
lean_inc(v_a_755_);
lean_dec(v_a_746_);
v___x_757_ = lean_box(0);
v_isShared_758_ = v_isSharedCheck_763_;
goto v_resetjp_756_;
}
v_resetjp_756_:
{
lean_object* v_fst_759_; lean_object* v___x_761_; 
v_fst_759_ = lean_ctor_get(v_a_755_, 0);
lean_inc(v_fst_759_);
lean_dec(v_a_755_);
if (v_isShared_758_ == 0)
{
lean_ctor_set(v___x_757_, 0, v_fst_759_);
v___x_761_ = v___x_757_;
goto v_reusejp_760_;
}
else
{
lean_object* v_reuseFailAlloc_762_; 
v_reuseFailAlloc_762_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_762_, 0, v_fst_759_);
v___x_761_ = v_reuseFailAlloc_762_;
goto v_reusejp_760_;
}
v_reusejp_760_:
{
v___y_742_ = v___x_761_;
goto v___jp_741_;
}
}
}
}
else
{
lean_object* v_a_764_; lean_object* v___x_766_; uint8_t v_isShared_767_; uint8_t v_isSharedCheck_772_; 
lean_del_object(v___x_736_);
v_a_764_ = lean_ctor_get(v___x_740_, 0);
v_isSharedCheck_772_ = !lean_is_exclusive(v___x_740_);
if (v_isSharedCheck_772_ == 0)
{
v___x_766_ = v___x_740_;
v_isShared_767_ = v_isSharedCheck_772_;
goto v_resetjp_765_;
}
else
{
lean_inc(v_a_764_);
lean_dec(v___x_740_);
v___x_766_ = lean_box(0);
v_isShared_767_ = v_isSharedCheck_772_;
goto v_resetjp_765_;
}
v_resetjp_765_:
{
lean_object* v___x_768_; lean_object* v___x_770_; 
v___x_768_ = lean_task_map(v___x_738_, v_a_764_, v___x_730_, v___x_731_);
if (v_isShared_767_ == 0)
{
lean_ctor_set(v___x_766_, 0, v___x_768_);
v___x_770_ = v___x_766_;
goto v_reusejp_769_;
}
else
{
lean_object* v_reuseFailAlloc_771_; 
v_reuseFailAlloc_771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_771_, 0, v___x_768_);
v___x_770_ = v_reuseFailAlloc_771_;
goto v_reusejp_769_;
}
v_reusejp_769_:
{
return v___x_770_;
}
}
}
v___jp_741_:
{
lean_object* v___x_744_; 
if (v_isShared_737_ == 0)
{
lean_ctor_set_tag(v___x_736_, 0);
lean_ctor_set(v___x_736_, 0, v___y_742_);
v___x_744_ = v___x_736_;
goto v_reusejp_743_;
}
else
{
lean_object* v_reuseFailAlloc_745_; 
v_reuseFailAlloc_745_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_745_, 0, v___y_742_);
v___x_744_ = v_reuseFailAlloc_745_;
goto v_reusejp_743_;
}
v_reusejp_743_:
{
return v___x_744_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__13___boxed(lean_object* v___f_775_, lean_object* v___x_776_, lean_object* v_inst_777_, lean_object* v_val_778_, lean_object* v_handler_779_, lean_object* v_config_780_, lean_object* v_extensions_781_, lean_object* v_a_782_, lean_object* v___f_783_, lean_object* v___x_784_, lean_object* v___x_785_, lean_object* v_x_786_, lean_object* v___y_787_){
_start:
{
uint8_t v___x_12874__boxed_788_; lean_object* v_res_789_; 
v___x_12874__boxed_788_ = lean_unbox(v___x_785_);
v_res_789_ = l_Std_Http_Server_serve___redArg___lam__13(v___f_775_, v___x_776_, v_inst_777_, v_val_778_, v_handler_779_, v_config_780_, v_extensions_781_, v_a_782_, v___f_783_, v___x_784_, v___x_12874__boxed_788_, v_x_786_);
return v_res_789_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__14(lean_object* v___f_790_, lean_object* v___f_791_, lean_object* v_activeConnections_792_, lean_object* v_a_793_, uint8_t v_permitAcquired_794_, lean_object* v___x_795_, lean_object* v_connectionLimit_796_, lean_object* v___x_797_, uint8_t v___x_798_, lean_object* v___f_799_, lean_object* v___x_800_, lean_object* v_inst_801_, lean_object* v_val_802_, lean_object* v_handler_803_, lean_object* v_config_804_, lean_object* v_extensions_805_, lean_object* v___f_806_){
_start:
{
lean_object* v___x_808_; lean_object* v___f_809_; lean_object* v___f_810_; lean_object* v___f_811_; lean_object* v___f_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___f_815_; lean_object* v___x_816_; lean_object* v___f_817_; lean_object* v___x_12059__overap_818_; lean_object* v___x_819_; lean_object* v___x_820_; 
v___x_808_ = l_Std_Async_ContextAsync_instMonad;
v___f_809_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__5));
v___f_810_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__6));
lean_inc_ref(v_activeConnections_792_);
v___f_811_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__6___boxed), 9, 6);
lean_closure_set(v___f_811_, 0, v___x_808_);
lean_closure_set(v___f_811_, 1, v___f_790_);
lean_closure_set(v___f_811_, 2, v___f_791_);
lean_closure_set(v___f_811_, 3, v___f_809_);
lean_closure_set(v___f_811_, 4, v___f_810_);
lean_closure_set(v___f_811_, 5, v_activeConnections_792_);
lean_inc_ref_n(v_a_793_, 3);
lean_inc_ref(v___f_811_);
v___f_812_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__12___boxed), 4, 2);
lean_closure_set(v___f_812_, 0, v___f_811_);
lean_closure_set(v___f_812_, 1, v_a_793_);
v___x_813_ = lean_box(v_permitAcquired_794_);
v___x_814_ = lean_box(v___x_798_);
lean_inc_n(v___x_797_, 2);
v___f_815_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__11___boxed), 10, 8);
lean_closure_set(v___f_815_, 0, v___x_813_);
lean_closure_set(v___f_815_, 1, v___f_811_);
lean_closure_set(v___f_815_, 2, v___x_795_);
lean_closure_set(v___f_815_, 3, v_a_793_);
lean_closure_set(v___f_815_, 4, v_connectionLimit_796_);
lean_closure_set(v___f_815_, 5, v___x_797_);
lean_closure_set(v___f_815_, 6, v___x_814_);
lean_closure_set(v___f_815_, 7, v___f_812_);
v___x_816_ = lean_box(v___x_798_);
v___f_817_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__13___boxed), 13, 11);
lean_closure_set(v___f_817_, 0, v___f_799_);
lean_closure_set(v___f_817_, 1, v___x_800_);
lean_closure_set(v___f_817_, 2, v_inst_801_);
lean_closure_set(v___f_817_, 3, v_val_802_);
lean_closure_set(v___f_817_, 4, v_handler_803_);
lean_closure_set(v___f_817_, 5, v_config_804_);
lean_closure_set(v___f_817_, 6, v_extensions_805_);
lean_closure_set(v___f_817_, 7, v_a_793_);
lean_closure_set(v___f_817_, 8, v___f_815_);
lean_closure_set(v___f_817_, 9, v___x_797_);
lean_closure_set(v___f_817_, 10, v___x_816_);
v___x_12059__overap_818_ = l_Std_Mutex_atomically___redArg(v___x_808_, v___f_809_, v___f_810_, v_activeConnections_792_, v___f_806_);
v___x_819_ = lean_apply_2(v___x_12059__overap_818_, v_a_793_, lean_box(0));
v___x_820_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_797_, v___x_798_, v___x_819_, v___f_817_);
return v___x_820_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__14___boxed(lean_object** _args){
lean_object* v___f_821_ = _args[0];
lean_object* v___f_822_ = _args[1];
lean_object* v_activeConnections_823_ = _args[2];
lean_object* v_a_824_ = _args[3];
lean_object* v_permitAcquired_825_ = _args[4];
lean_object* v___x_826_ = _args[5];
lean_object* v_connectionLimit_827_ = _args[6];
lean_object* v___x_828_ = _args[7];
lean_object* v___x_829_ = _args[8];
lean_object* v___f_830_ = _args[9];
lean_object* v___x_831_ = _args[10];
lean_object* v_inst_832_ = _args[11];
lean_object* v_val_833_ = _args[12];
lean_object* v_handler_834_ = _args[13];
lean_object* v_config_835_ = _args[14];
lean_object* v_extensions_836_ = _args[15];
lean_object* v___f_837_ = _args[16];
lean_object* v___y_838_ = _args[17];
_start:
{
uint8_t v_permitAcquired_boxed_839_; uint8_t v___x_12990__boxed_840_; lean_object* v_res_841_; 
v_permitAcquired_boxed_839_ = lean_unbox(v_permitAcquired_825_);
v___x_12990__boxed_840_ = lean_unbox(v___x_829_);
v_res_841_ = l_Std_Http_Server_serve___redArg___lam__14(v___f_821_, v___f_822_, v_activeConnections_823_, v_a_824_, v_permitAcquired_boxed_839_, v___x_826_, v_connectionLimit_827_, v___x_828_, v___x_12990__boxed_840_, v___f_830_, v___x_831_, v_inst_832_, v_val_833_, v_handler_834_, v_config_835_, v_extensions_836_, v___f_837_);
return v_res_841_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__15(lean_object* v_a_842_, lean_object* v___x_843_, lean_object* v_a_x3f_844_){
_start:
{
lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; 
v___x_846_ = l_Std_CancellationContext_cancel(v_a_842_, v___x_843_);
v___x_847_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_847_, 0, v___x_846_);
v___x_848_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_848_, 0, v___x_847_);
return v___x_848_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__15___boxed(lean_object* v_a_849_, lean_object* v___x_850_, lean_object* v_a_x3f_851_, lean_object* v___y_852_){
_start:
{
lean_object* v_res_853_; 
v_res_853_ = l_Std_Http_Server_serve___redArg___lam__15(v_a_849_, v___x_850_, v_a_x3f_851_);
lean_dec(v_a_x3f_851_);
return v_res_853_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__16(lean_object* v___f_854_, lean_object* v___f_855_, lean_object* v___f_856_, lean_object* v___x_857_, uint8_t v___x_858_){
_start:
{
lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___y_863_; 
v___x_860_ = lean_alloc_closure((void*)(l_Except_map), 5, 4);
lean_closure_set(v___x_860_, 0, lean_box(0));
lean_closure_set(v___x_860_, 1, lean_box(0));
lean_closure_set(v___x_860_, 2, lean_box(0));
lean_closure_set(v___x_860_, 3, v___f_854_);
lean_inc(v___x_857_);
v___x_861_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___f_855_, v___f_856_, v___x_857_, v___x_858_);
if (lean_obj_tag(v___x_861_) == 0)
{
lean_object* v_a_865_; 
lean_dec_ref(v___x_860_);
lean_dec(v___x_857_);
v_a_865_ = lean_ctor_get(v___x_861_, 0);
lean_inc(v_a_865_);
lean_dec_ref_known(v___x_861_, 1);
if (lean_obj_tag(v_a_865_) == 0)
{
lean_object* v_a_866_; lean_object* v___x_868_; uint8_t v_isShared_869_; uint8_t v_isSharedCheck_873_; 
v_a_866_ = lean_ctor_get(v_a_865_, 0);
v_isSharedCheck_873_ = !lean_is_exclusive(v_a_865_);
if (v_isSharedCheck_873_ == 0)
{
v___x_868_ = v_a_865_;
v_isShared_869_ = v_isSharedCheck_873_;
goto v_resetjp_867_;
}
else
{
lean_inc(v_a_866_);
lean_dec(v_a_865_);
v___x_868_ = lean_box(0);
v_isShared_869_ = v_isSharedCheck_873_;
goto v_resetjp_867_;
}
v_resetjp_867_:
{
lean_object* v___x_871_; 
if (v_isShared_869_ == 0)
{
v___x_871_ = v___x_868_;
goto v_reusejp_870_;
}
else
{
lean_object* v_reuseFailAlloc_872_; 
v_reuseFailAlloc_872_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_872_, 0, v_a_866_);
v___x_871_ = v_reuseFailAlloc_872_;
goto v_reusejp_870_;
}
v_reusejp_870_:
{
v___y_863_ = v___x_871_;
goto v___jp_862_;
}
}
}
else
{
lean_object* v_a_874_; lean_object* v___x_876_; uint8_t v_isShared_877_; uint8_t v_isSharedCheck_882_; 
v_a_874_ = lean_ctor_get(v_a_865_, 0);
v_isSharedCheck_882_ = !lean_is_exclusive(v_a_865_);
if (v_isSharedCheck_882_ == 0)
{
v___x_876_ = v_a_865_;
v_isShared_877_ = v_isSharedCheck_882_;
goto v_resetjp_875_;
}
else
{
lean_inc(v_a_874_);
lean_dec(v_a_865_);
v___x_876_ = lean_box(0);
v_isShared_877_ = v_isSharedCheck_882_;
goto v_resetjp_875_;
}
v_resetjp_875_:
{
lean_object* v_fst_878_; lean_object* v___x_880_; 
v_fst_878_ = lean_ctor_get(v_a_874_, 0);
lean_inc(v_fst_878_);
lean_dec(v_a_874_);
if (v_isShared_877_ == 0)
{
lean_ctor_set(v___x_876_, 0, v_fst_878_);
v___x_880_ = v___x_876_;
goto v_reusejp_879_;
}
else
{
lean_object* v_reuseFailAlloc_881_; 
v_reuseFailAlloc_881_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_881_, 0, v_fst_878_);
v___x_880_ = v_reuseFailAlloc_881_;
goto v_reusejp_879_;
}
v_reusejp_879_:
{
v___y_863_ = v___x_880_;
goto v___jp_862_;
}
}
}
}
else
{
lean_object* v_a_883_; lean_object* v___x_885_; uint8_t v_isShared_886_; uint8_t v_isSharedCheck_891_; 
v_a_883_ = lean_ctor_get(v___x_861_, 0);
v_isSharedCheck_891_ = !lean_is_exclusive(v___x_861_);
if (v_isSharedCheck_891_ == 0)
{
v___x_885_ = v___x_861_;
v_isShared_886_ = v_isSharedCheck_891_;
goto v_resetjp_884_;
}
else
{
lean_inc(v_a_883_);
lean_dec(v___x_861_);
v___x_885_ = lean_box(0);
v_isShared_886_ = v_isSharedCheck_891_;
goto v_resetjp_884_;
}
v_resetjp_884_:
{
lean_object* v___x_887_; lean_object* v___x_889_; 
v___x_887_ = lean_task_map(v___x_860_, v_a_883_, v___x_857_, v___x_858_);
if (v_isShared_886_ == 0)
{
lean_ctor_set(v___x_885_, 0, v___x_887_);
v___x_889_ = v___x_885_;
goto v_reusejp_888_;
}
else
{
lean_object* v_reuseFailAlloc_890_; 
v_reuseFailAlloc_890_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_890_, 0, v___x_887_);
v___x_889_ = v_reuseFailAlloc_890_;
goto v_reusejp_888_;
}
v_reusejp_888_:
{
return v___x_889_;
}
}
}
v___jp_862_:
{
lean_object* v___x_864_; 
v___x_864_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_864_, 0, v___y_863_);
return v___x_864_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__16___boxed(lean_object* v___f_892_, lean_object* v___f_893_, lean_object* v___f_894_, lean_object* v___x_895_, lean_object* v___x_896_, lean_object* v___y_897_){
_start:
{
uint8_t v___x_13066__boxed_898_; lean_object* v_res_899_; 
v___x_13066__boxed_898_ = lean_unbox(v___x_896_);
v_res_899_ = l_Std_Http_Server_serve___redArg___lam__16(v___f_892_, v___f_893_, v___f_894_, v___x_895_, v___x_13066__boxed_898_);
return v_res_899_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__17(lean_object* v___f_900_, lean_object* v___f_901_, lean_object* v_activeConnections_902_, uint8_t v_permitAcquired_903_, lean_object* v___x_904_, lean_object* v_connectionLimit_905_, lean_object* v___x_906_, uint8_t v___x_907_, lean_object* v___f_908_, lean_object* v___x_909_, lean_object* v_inst_910_, lean_object* v_val_911_, lean_object* v_handler_912_, lean_object* v_config_913_, lean_object* v_extensions_914_, lean_object* v___f_915_, lean_object* v___f_916_, lean_object* v_x_917_){
_start:
{
if (lean_obj_tag(v_x_917_) == 0)
{
lean_object* v_a_919_; lean_object* v___x_921_; uint8_t v_isShared_922_; uint8_t v_isSharedCheck_927_; 
lean_dec_ref(v___f_916_);
lean_dec_ref(v___f_915_);
lean_dec(v_extensions_914_);
lean_dec_ref(v_config_913_);
lean_dec(v_handler_912_);
lean_dec(v_val_911_);
lean_dec_ref(v_inst_910_);
lean_dec_ref(v___x_909_);
lean_dec_ref(v___f_908_);
lean_dec(v___x_906_);
lean_dec(v_connectionLimit_905_);
lean_dec_ref(v_activeConnections_902_);
lean_dec_ref(v___f_901_);
lean_dec_ref(v___f_900_);
v_a_919_ = lean_ctor_get(v_x_917_, 0);
v_isSharedCheck_927_ = !lean_is_exclusive(v_x_917_);
if (v_isSharedCheck_927_ == 0)
{
v___x_921_ = v_x_917_;
v_isShared_922_ = v_isSharedCheck_927_;
goto v_resetjp_920_;
}
else
{
lean_inc(v_a_919_);
lean_dec(v_x_917_);
v___x_921_ = lean_box(0);
v_isShared_922_ = v_isSharedCheck_927_;
goto v_resetjp_920_;
}
v_resetjp_920_:
{
lean_object* v___x_924_; 
if (v_isShared_922_ == 0)
{
v___x_924_ = v___x_921_;
goto v_reusejp_923_;
}
else
{
lean_object* v_reuseFailAlloc_926_; 
v_reuseFailAlloc_926_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_926_, 0, v_a_919_);
v___x_924_ = v_reuseFailAlloc_926_;
goto v_reusejp_923_;
}
v_reusejp_923_:
{
lean_object* v___x_925_; 
v___x_925_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_925_, 0, v___x_924_);
return v___x_925_;
}
}
}
else
{
lean_object* v_a_928_; lean_object* v___x_930_; uint8_t v_isShared_931_; uint8_t v_isSharedCheck_945_; 
v_a_928_ = lean_ctor_get(v_x_917_, 0);
v_isSharedCheck_945_ = !lean_is_exclusive(v_x_917_);
if (v_isSharedCheck_945_ == 0)
{
v___x_930_ = v_x_917_;
v_isShared_931_ = v_isSharedCheck_945_;
goto v_resetjp_929_;
}
else
{
lean_inc(v_a_928_);
lean_dec(v_x_917_);
v___x_930_ = lean_box(0);
v_isShared_931_ = v_isSharedCheck_945_;
goto v_resetjp_929_;
}
v_resetjp_929_:
{
lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___f_934_; lean_object* v___x_935_; lean_object* v___f_936_; lean_object* v___x_937_; lean_object* v___f_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_942_; 
v___x_932_ = lean_box(v_permitAcquired_903_);
v___x_933_ = lean_box(v___x_907_);
lean_inc_n(v___x_906_, 2);
lean_inc(v_a_928_);
v___f_934_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__14___boxed), 18, 17);
lean_closure_set(v___f_934_, 0, v___f_900_);
lean_closure_set(v___f_934_, 1, v___f_901_);
lean_closure_set(v___f_934_, 2, v_activeConnections_902_);
lean_closure_set(v___f_934_, 3, v_a_928_);
lean_closure_set(v___f_934_, 4, v___x_932_);
lean_closure_set(v___f_934_, 5, v___x_904_);
lean_closure_set(v___f_934_, 6, v_connectionLimit_905_);
lean_closure_set(v___f_934_, 7, v___x_906_);
lean_closure_set(v___f_934_, 8, v___x_933_);
lean_closure_set(v___f_934_, 9, v___f_908_);
lean_closure_set(v___f_934_, 10, v___x_909_);
lean_closure_set(v___f_934_, 11, v_inst_910_);
lean_closure_set(v___f_934_, 12, v_val_911_);
lean_closure_set(v___f_934_, 13, v_handler_912_);
lean_closure_set(v___f_934_, 14, v_config_913_);
lean_closure_set(v___f_934_, 15, v_extensions_914_);
lean_closure_set(v___f_934_, 16, v___f_915_);
v___x_935_ = lean_box(2);
v___f_936_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__15___boxed), 4, 2);
lean_closure_set(v___f_936_, 0, v_a_928_);
lean_closure_set(v___f_936_, 1, v___x_935_);
v___x_937_ = lean_box(v___x_907_);
v___f_938_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__16___boxed), 6, 5);
lean_closure_set(v___f_938_, 0, v___f_916_);
lean_closure_set(v___f_938_, 1, v___f_934_);
lean_closure_set(v___f_938_, 2, v___f_936_);
lean_closure_set(v___f_938_, 3, v___x_906_);
lean_closure_set(v___f_938_, 4, v___x_937_);
v___x_939_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_939_, 0, lean_box(0));
lean_closure_set(v___x_939_, 1, v___f_938_);
v___x_940_ = lean_io_as_task(v___x_939_, v___x_906_);
lean_dec_ref(v___x_940_);
if (v_isShared_931_ == 0)
{
lean_ctor_set(v___x_930_, 0, v___x_904_);
v___x_942_ = v___x_930_;
goto v_reusejp_941_;
}
else
{
lean_object* v_reuseFailAlloc_944_; 
v_reuseFailAlloc_944_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_944_, 0, v___x_904_);
v___x_942_ = v_reuseFailAlloc_944_;
goto v_reusejp_941_;
}
v_reusejp_941_:
{
lean_object* v___x_943_; 
v___x_943_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_943_, 0, v___x_942_);
return v___x_943_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__17___boxed(lean_object** _args){
lean_object* v___f_946_ = _args[0];
lean_object* v___f_947_ = _args[1];
lean_object* v_activeConnections_948_ = _args[2];
lean_object* v_permitAcquired_949_ = _args[3];
lean_object* v___x_950_ = _args[4];
lean_object* v_connectionLimit_951_ = _args[5];
lean_object* v___x_952_ = _args[6];
lean_object* v___x_953_ = _args[7];
lean_object* v___f_954_ = _args[8];
lean_object* v___x_955_ = _args[9];
lean_object* v_inst_956_ = _args[10];
lean_object* v_val_957_ = _args[11];
lean_object* v_handler_958_ = _args[12];
lean_object* v_config_959_ = _args[13];
lean_object* v_extensions_960_ = _args[14];
lean_object* v___f_961_ = _args[15];
lean_object* v___f_962_ = _args[16];
lean_object* v_x_963_ = _args[17];
lean_object* v___y_964_ = _args[18];
_start:
{
uint8_t v_permitAcquired_boxed_965_; uint8_t v___x_13146__boxed_966_; lean_object* v_res_967_; 
v_permitAcquired_boxed_965_ = lean_unbox(v_permitAcquired_949_);
v___x_13146__boxed_966_ = lean_unbox(v___x_953_);
v_res_967_ = l_Std_Http_Server_serve___redArg___lam__17(v___f_946_, v___f_947_, v_activeConnections_948_, v_permitAcquired_boxed_965_, v___x_950_, v_connectionLimit_951_, v___x_952_, v___x_13146__boxed_966_, v___f_954_, v___x_955_, v_inst_956_, v_val_957_, v_handler_958_, v_config_959_, v_extensions_960_, v___f_961_, v___f_962_, v_x_963_);
return v_res_967_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__18(lean_object* v___x_968_, uint8_t v___x_969_, lean_object* v___f_970_, lean_object* v_x_971_){
_start:
{
if (lean_obj_tag(v_x_971_) == 0)
{
lean_object* v_a_973_; lean_object* v___x_975_; uint8_t v_isShared_976_; uint8_t v_isSharedCheck_981_; 
lean_dec_ref(v___f_970_);
lean_dec(v___x_968_);
v_a_973_ = lean_ctor_get(v_x_971_, 0);
v_isSharedCheck_981_ = !lean_is_exclusive(v_x_971_);
if (v_isSharedCheck_981_ == 0)
{
v___x_975_ = v_x_971_;
v_isShared_976_ = v_isSharedCheck_981_;
goto v_resetjp_974_;
}
else
{
lean_inc(v_a_973_);
lean_dec(v_x_971_);
v___x_975_ = lean_box(0);
v_isShared_976_ = v_isSharedCheck_981_;
goto v_resetjp_974_;
}
v_resetjp_974_:
{
lean_object* v___x_978_; 
if (v_isShared_976_ == 0)
{
v___x_978_ = v___x_975_;
goto v_reusejp_977_;
}
else
{
lean_object* v_reuseFailAlloc_980_; 
v_reuseFailAlloc_980_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_980_, 0, v_a_973_);
v___x_978_ = v_reuseFailAlloc_980_;
goto v_reusejp_977_;
}
v_reusejp_977_:
{
lean_object* v___x_979_; 
v___x_979_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_979_, 0, v___x_978_);
return v___x_979_;
}
}
}
else
{
lean_object* v_a_982_; lean_object* v___x_984_; uint8_t v_isShared_985_; uint8_t v_isSharedCheck_992_; 
v_a_982_ = lean_ctor_get(v_x_971_, 0);
v_isSharedCheck_992_ = !lean_is_exclusive(v_x_971_);
if (v_isSharedCheck_992_ == 0)
{
v___x_984_ = v_x_971_;
v_isShared_985_ = v_isSharedCheck_992_;
goto v_resetjp_983_;
}
else
{
lean_inc(v_a_982_);
lean_dec(v_x_971_);
v___x_984_ = lean_box(0);
v_isShared_985_ = v_isSharedCheck_992_;
goto v_resetjp_983_;
}
v_resetjp_983_:
{
lean_object* v___x_986_; lean_object* v___x_988_; 
v___x_986_ = l_Std_CancellationContext_fork(v_a_982_);
if (v_isShared_985_ == 0)
{
lean_ctor_set(v___x_984_, 0, v___x_986_);
v___x_988_ = v___x_984_;
goto v_reusejp_987_;
}
else
{
lean_object* v_reuseFailAlloc_991_; 
v_reuseFailAlloc_991_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_991_, 0, v___x_986_);
v___x_988_ = v_reuseFailAlloc_991_;
goto v_reusejp_987_;
}
v_reusejp_987_:
{
lean_object* v___x_989_; lean_object* v___x_990_; 
v___x_989_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_989_, 0, v___x_988_);
v___x_990_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_968_, v___x_969_, v___x_989_, v___f_970_);
return v___x_990_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__18___boxed(lean_object* v___x_993_, lean_object* v___x_994_, lean_object* v___f_995_, lean_object* v_x_996_, lean_object* v___y_997_){
_start:
{
uint8_t v___x_13236__boxed_998_; lean_object* v_res_999_; 
v___x_13236__boxed_998_ = lean_unbox(v___x_994_);
v_res_999_ = l_Std_Http_Server_serve___redArg___lam__18(v___x_993_, v___x_13236__boxed_998_, v___f_995_, v_x_996_);
return v_res_999_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__19(lean_object* v___f_1000_, lean_object* v___f_1001_, lean_object* v_activeConnections_1002_, uint8_t v_permitAcquired_1003_, lean_object* v___x_1004_, lean_object* v_connectionLimit_1005_, uint8_t v___x_1006_, lean_object* v___f_1007_, lean_object* v___x_1008_, lean_object* v_inst_1009_, lean_object* v_val_1010_, lean_object* v_handler_1011_, lean_object* v_config_1012_, lean_object* v___f_1013_, lean_object* v___f_1014_, lean_object* v___f_1015_, lean_object* v_extensions_1016_, lean_object* v___y_1017_){
_start:
{
lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___f_1022_; lean_object* v___x_1023_; lean_object* v___f_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; 
v___x_1019_ = lean_unsigned_to_nat(0u);
v___x_1020_ = lean_box(v_permitAcquired_1003_);
v___x_1021_ = lean_box(v___x_1006_);
v___f_1022_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__17___boxed), 19, 17);
lean_closure_set(v___f_1022_, 0, v___f_1000_);
lean_closure_set(v___f_1022_, 1, v___f_1001_);
lean_closure_set(v___f_1022_, 2, v_activeConnections_1002_);
lean_closure_set(v___f_1022_, 3, v___x_1020_);
lean_closure_set(v___f_1022_, 4, v___x_1004_);
lean_closure_set(v___f_1022_, 5, v_connectionLimit_1005_);
lean_closure_set(v___f_1022_, 6, v___x_1019_);
lean_closure_set(v___f_1022_, 7, v___x_1021_);
lean_closure_set(v___f_1022_, 8, v___f_1007_);
lean_closure_set(v___f_1022_, 9, v___x_1008_);
lean_closure_set(v___f_1022_, 10, v_inst_1009_);
lean_closure_set(v___f_1022_, 11, v_val_1010_);
lean_closure_set(v___f_1022_, 12, v_handler_1011_);
lean_closure_set(v___f_1022_, 13, v_config_1012_);
lean_closure_set(v___f_1022_, 14, v_extensions_1016_);
lean_closure_set(v___f_1022_, 15, v___f_1013_);
lean_closure_set(v___f_1022_, 16, v___f_1014_);
v___x_1023_ = lean_box(v___x_1006_);
v___f_1024_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__18___boxed), 5, 3);
lean_closure_set(v___f_1024_, 0, v___x_1019_);
lean_closure_set(v___f_1024_, 1, v___x_1023_);
lean_closure_set(v___f_1024_, 2, v___f_1022_);
lean_inc_ref(v___y_1017_);
v___x_1025_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1025_, 0, v___y_1017_);
v___x_1026_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1026_, 0, v___x_1025_);
v___x_1027_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1019_, v___x_1006_, v___x_1026_, v___f_1024_);
v___x_1028_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1019_, v___x_1006_, v___x_1027_, v___f_1015_);
return v___x_1028_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__19___boxed(lean_object** _args){
lean_object* v___f_1029_ = _args[0];
lean_object* v___f_1030_ = _args[1];
lean_object* v_activeConnections_1031_ = _args[2];
lean_object* v_permitAcquired_1032_ = _args[3];
lean_object* v___x_1033_ = _args[4];
lean_object* v_connectionLimit_1034_ = _args[5];
lean_object* v___x_1035_ = _args[6];
lean_object* v___f_1036_ = _args[7];
lean_object* v___x_1037_ = _args[8];
lean_object* v_inst_1038_ = _args[9];
lean_object* v_val_1039_ = _args[10];
lean_object* v_handler_1040_ = _args[11];
lean_object* v_config_1041_ = _args[12];
lean_object* v___f_1042_ = _args[13];
lean_object* v___f_1043_ = _args[14];
lean_object* v___f_1044_ = _args[15];
lean_object* v_extensions_1045_ = _args[16];
lean_object* v___y_1046_ = _args[17];
lean_object* v___y_1047_ = _args[18];
_start:
{
uint8_t v_permitAcquired_boxed_1048_; uint8_t v___x_13293__boxed_1049_; lean_object* v_res_1050_; 
v_permitAcquired_boxed_1048_ = lean_unbox(v_permitAcquired_1032_);
v___x_13293__boxed_1049_ = lean_unbox(v___x_1035_);
v_res_1050_ = l_Std_Http_Server_serve___redArg___lam__19(v___f_1029_, v___f_1030_, v_activeConnections_1031_, v_permitAcquired_boxed_1048_, v___x_1033_, v_connectionLimit_1034_, v___x_13293__boxed_1049_, v___f_1036_, v___x_1037_, v_inst_1038_, v_val_1039_, v_handler_1040_, v_config_1041_, v___f_1042_, v___f_1043_, v___f_1044_, v_extensions_1045_, v___y_1046_);
lean_dec_ref(v___y_1046_);
return v_res_1050_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__20(lean_object* v___f_1051_, lean_object* v___y_1052_, lean_object* v_x_1053_){
_start:
{
if (lean_obj_tag(v_x_1053_) == 0)
{
lean_object* v_a_1055_; lean_object* v___x_1057_; uint8_t v_isShared_1058_; uint8_t v_isSharedCheck_1063_; 
lean_dec_ref(v___f_1051_);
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
lean_object* v_a_1064_; lean_object* v___x_1065_; 
v_a_1064_ = lean_ctor_get(v_x_1053_, 0);
lean_inc(v_a_1064_);
lean_dec_ref_known(v_x_1053_, 1);
lean_inc_ref(v___y_1052_);
v___x_1065_ = lean_apply_3(v___f_1051_, v_a_1064_, v___y_1052_, lean_box(0));
return v___x_1065_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__20___boxed(lean_object* v___f_1066_, lean_object* v___y_1067_, lean_object* v_x_1068_, lean_object* v___y_1069_){
_start:
{
lean_object* v_res_1070_; 
v_res_1070_ = l_Std_Http_Server_serve___redArg___lam__20(v___f_1066_, v___y_1067_, v_x_1068_);
lean_dec_ref(v___y_1067_);
return v_res_1070_;
}
}
static lean_object* _init_l_Std_Http_Server_serve___redArg___lam__22___closed__0(void){
_start:
{
lean_object* v___x_1071_; lean_object* v___x_1072_; 
v___x_1071_ = l_Std_Http_Extensions_empty;
v___x_1072_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1072_, 0, v___x_1071_);
return v___x_1072_;
}
}
static lean_object* _init_l_Std_Http_Server_serve___redArg___lam__22___closed__1(void){
_start:
{
lean_object* v___x_1073_; lean_object* v___x_1074_; 
v___x_1073_ = lean_obj_once(&l_Std_Http_Server_serve___redArg___lam__22___closed__0, &l_Std_Http_Server_serve___redArg___lam__22___closed__0_once, _init_l_Std_Http_Server_serve___redArg___lam__22___closed__0);
v___x_1074_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1074_, 0, v___x_1073_);
return v___x_1074_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__22(uint8_t v___x_1076_, lean_object* v___f_1077_, lean_object* v___x_1078_, lean_object* v___f_1079_, lean_object* v_x_1080_){
_start:
{
if (lean_obj_tag(v_x_1080_) == 0)
{
lean_object* v_a_1082_; lean_object* v___x_1084_; uint8_t v_isShared_1085_; uint8_t v_isSharedCheck_1090_; 
lean_dec_ref(v___f_1079_);
lean_dec(v___x_1078_);
lean_dec_ref(v___f_1077_);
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
lean_object* v_a_1091_; 
v_a_1091_ = lean_ctor_get(v_x_1080_, 0);
lean_inc(v_a_1091_);
lean_dec_ref_known(v_x_1080_, 1);
if (lean_obj_tag(v_a_1091_) == 0)
{
lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; 
lean_dec_ref_known(v_a_1091_, 1);
lean_dec_ref(v___f_1079_);
lean_dec(v___x_1078_);
v___x_1092_ = lean_unsigned_to_nat(0u);
v___x_1093_ = lean_obj_once(&l_Std_Http_Server_serve___redArg___lam__22___closed__1, &l_Std_Http_Server_serve___redArg___lam__22___closed__1_once, _init_l_Std_Http_Server_serve___redArg___lam__22___closed__1);
v___x_1094_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1092_, v___x_1076_, v___x_1093_, v___f_1077_);
return v___x_1094_;
}
else
{
lean_object* v_a_1095_; lean_object* v___x_1097_; uint8_t v_isShared_1098_; uint8_t v_isSharedCheck_1110_; 
lean_dec_ref(v___f_1077_);
v_a_1095_ = lean_ctor_get(v_a_1091_, 0);
v_isSharedCheck_1110_ = !lean_is_exclusive(v_a_1091_);
if (v_isSharedCheck_1110_ == 0)
{
v___x_1097_ = v_a_1091_;
v_isShared_1098_ = v_isSharedCheck_1110_;
goto v_resetjp_1096_;
}
else
{
lean_inc(v_a_1095_);
lean_dec(v_a_1091_);
v___x_1097_ = lean_box(0);
v_isShared_1098_ = v_isSharedCheck_1110_;
goto v_resetjp_1096_;
}
v_resetjp_1096_:
{
lean_object* v___x_1099_; lean_object* v_dyn_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1106_; 
v___x_1099_ = l_Std_Http_Extensions_empty;
v_dyn_1100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_dyn_1100_, 0, v___x_1078_);
lean_ctor_set(v_dyn_1100_, 1, v_a_1095_);
v___x_1101_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___lam__22___closed__2));
v___x_1102_ = l___private_Init_Dynamic_0__Dynamic_typeNameImpl(v_dyn_1100_);
v___x_1103_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v___x_1101_, v___x_1102_, v_dyn_1100_, v___x_1099_);
v___x_1104_ = lean_unsigned_to_nat(0u);
if (v_isShared_1098_ == 0)
{
lean_ctor_set(v___x_1097_, 0, v___x_1103_);
v___x_1106_ = v___x_1097_;
goto v_reusejp_1105_;
}
else
{
lean_object* v_reuseFailAlloc_1109_; 
v_reuseFailAlloc_1109_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1109_, 0, v___x_1103_);
v___x_1106_ = v_reuseFailAlloc_1109_;
goto v_reusejp_1105_;
}
v_reusejp_1105_:
{
lean_object* v___x_1107_; lean_object* v___x_1108_; 
v___x_1107_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1107_, 0, v___x_1106_);
v___x_1108_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1104_, v___x_1076_, v___x_1107_, v___f_1079_);
return v___x_1108_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__22___boxed(lean_object* v___x_1111_, lean_object* v___f_1112_, lean_object* v___x_1113_, lean_object* v___f_1114_, lean_object* v_x_1115_, lean_object* v___y_1116_){
_start:
{
uint8_t v___x_13393__boxed_1117_; lean_object* v_res_1118_; 
v___x_13393__boxed_1117_ = lean_unbox(v___x_1111_);
v_res_1118_ = l_Std_Http_Server_serve___redArg___lam__22(v___x_13393__boxed_1117_, v___f_1112_, v___x_1113_, v___f_1114_, v_x_1115_);
return v_res_1118_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__21(uint8_t v_permitAcquired_1119_, lean_object* v___f_1120_, lean_object* v___x_1121_, lean_object* v___y_1122_, lean_object* v_connectionLimit_1123_, uint8_t v___x_1124_, lean_object* v___f_1125_, lean_object* v___f_1126_, lean_object* v___f_1127_, lean_object* v_activeConnections_1128_, lean_object* v___f_1129_, lean_object* v___x_1130_, lean_object* v_inst_1131_, lean_object* v_handler_1132_, lean_object* v_config_1133_, lean_object* v___f_1134_, lean_object* v___f_1135_, lean_object* v___f_1136_, lean_object* v___x_1137_, lean_object* v_x_1138_){
_start:
{
if (lean_obj_tag(v_x_1138_) == 0)
{
lean_object* v_a_1140_; lean_object* v___x_1142_; uint8_t v_isShared_1143_; uint8_t v_isSharedCheck_1148_; 
lean_dec(v___x_1137_);
lean_dec_ref(v___f_1136_);
lean_dec_ref(v___f_1135_);
lean_dec_ref(v___f_1134_);
lean_dec_ref(v_config_1133_);
lean_dec(v_handler_1132_);
lean_dec_ref(v_inst_1131_);
lean_dec_ref(v___x_1130_);
lean_dec_ref(v___f_1129_);
lean_dec_ref(v_activeConnections_1128_);
lean_dec_ref(v___f_1127_);
lean_dec_ref(v___f_1126_);
lean_dec_ref(v___f_1125_);
lean_dec(v_connectionLimit_1123_);
lean_dec_ref(v___f_1120_);
v_a_1140_ = lean_ctor_get(v_x_1138_, 0);
v_isSharedCheck_1148_ = !lean_is_exclusive(v_x_1138_);
if (v_isSharedCheck_1148_ == 0)
{
v___x_1142_ = v_x_1138_;
v_isShared_1143_ = v_isSharedCheck_1148_;
goto v_resetjp_1141_;
}
else
{
lean_inc(v_a_1140_);
lean_dec(v_x_1138_);
v___x_1142_ = lean_box(0);
v_isShared_1143_ = v_isSharedCheck_1148_;
goto v_resetjp_1141_;
}
v_resetjp_1141_:
{
lean_object* v___x_1145_; 
if (v_isShared_1143_ == 0)
{
v___x_1145_ = v___x_1142_;
goto v_reusejp_1144_;
}
else
{
lean_object* v_reuseFailAlloc_1147_; 
v_reuseFailAlloc_1147_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1147_, 0, v_a_1140_);
v___x_1145_ = v_reuseFailAlloc_1147_;
goto v_reusejp_1144_;
}
v_reusejp_1144_:
{
lean_object* v___x_1146_; 
v___x_1146_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1146_, 0, v___x_1145_);
return v___x_1146_;
}
}
}
else
{
lean_object* v_a_1149_; lean_object* v___x_1151_; uint8_t v_isShared_1152_; uint8_t v_isSharedCheck_1207_; 
v_a_1149_ = lean_ctor_get(v_x_1138_, 0);
v_isSharedCheck_1207_ = !lean_is_exclusive(v_x_1138_);
if (v_isSharedCheck_1207_ == 0)
{
v___x_1151_ = v_x_1138_;
v_isShared_1152_ = v_isSharedCheck_1207_;
goto v_resetjp_1150_;
}
else
{
lean_inc(v_a_1149_);
lean_dec(v_x_1138_);
v___x_1151_ = lean_box(0);
v_isShared_1152_ = v_isSharedCheck_1207_;
goto v_resetjp_1150_;
}
v_resetjp_1150_:
{
if (lean_obj_tag(v_a_1149_) == 0)
{
lean_dec(v___x_1137_);
lean_dec_ref(v___f_1136_);
lean_dec_ref(v___f_1135_);
lean_dec_ref(v___f_1134_);
lean_dec_ref(v_config_1133_);
lean_dec(v_handler_1132_);
lean_dec_ref(v_inst_1131_);
lean_dec_ref(v___x_1130_);
lean_dec_ref(v___f_1129_);
lean_dec_ref(v_activeConnections_1128_);
lean_dec_ref(v___f_1127_);
lean_dec_ref(v___f_1126_);
if (v_permitAcquired_1119_ == 0)
{
lean_object* v___x_1153_; 
lean_del_object(v___x_1151_);
lean_dec_ref(v___f_1125_);
lean_dec(v_connectionLimit_1123_);
lean_inc_ref(v___y_1122_);
v___x_1153_ = lean_apply_3(v___f_1120_, v___x_1121_, v___y_1122_, lean_box(0));
return v___x_1153_;
}
else
{
if (lean_obj_tag(v_connectionLimit_1123_) == 1)
{
lean_object* v_val_1154_; lean_object* v___x_1156_; uint8_t v_isShared_1157_; uint8_t v_isSharedCheck_1167_; 
lean_dec_ref(v___f_1120_);
v_val_1154_ = lean_ctor_get(v_connectionLimit_1123_, 0);
v_isSharedCheck_1167_ = !lean_is_exclusive(v_connectionLimit_1123_);
if (v_isSharedCheck_1167_ == 0)
{
v___x_1156_ = v_connectionLimit_1123_;
v_isShared_1157_ = v_isSharedCheck_1167_;
goto v_resetjp_1155_;
}
else
{
lean_inc(v_val_1154_);
lean_dec(v_connectionLimit_1123_);
v___x_1156_ = lean_box(0);
v_isShared_1157_ = v_isSharedCheck_1167_;
goto v_resetjp_1155_;
}
v_resetjp_1155_:
{
lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1161_; 
v___x_1158_ = lean_unsigned_to_nat(0u);
v___x_1159_ = l_Std_Semaphore_release(v_val_1154_);
if (v_isShared_1152_ == 0)
{
lean_ctor_set(v___x_1151_, 0, v___x_1159_);
v___x_1161_ = v___x_1151_;
goto v_reusejp_1160_;
}
else
{
lean_object* v_reuseFailAlloc_1166_; 
v_reuseFailAlloc_1166_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1166_, 0, v___x_1159_);
v___x_1161_ = v_reuseFailAlloc_1166_;
goto v_reusejp_1160_;
}
v_reusejp_1160_:
{
lean_object* v___x_1163_; 
if (v_isShared_1157_ == 0)
{
lean_ctor_set_tag(v___x_1156_, 0);
lean_ctor_set(v___x_1156_, 0, v___x_1161_);
v___x_1163_ = v___x_1156_;
goto v_reusejp_1162_;
}
else
{
lean_object* v_reuseFailAlloc_1165_; 
v_reuseFailAlloc_1165_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1165_, 0, v___x_1161_);
v___x_1163_ = v_reuseFailAlloc_1165_;
goto v_reusejp_1162_;
}
v_reusejp_1162_:
{
lean_object* v___x_1164_; 
v___x_1164_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1158_, v___x_1124_, v___x_1163_, v___f_1125_);
return v___x_1164_;
}
}
}
}
else
{
lean_object* v___x_1168_; 
lean_del_object(v___x_1151_);
lean_dec_ref(v___f_1125_);
lean_dec(v_connectionLimit_1123_);
lean_inc_ref(v___y_1122_);
v___x_1168_ = lean_apply_3(v___f_1120_, v___x_1121_, v___y_1122_, lean_box(0));
return v___x_1168_;
}
}
}
else
{
lean_object* v_val_1169_; lean_object* v___x_1171_; uint8_t v_isShared_1172_; uint8_t v_isSharedCheck_1206_; 
lean_dec_ref(v___f_1125_);
lean_dec_ref(v___f_1120_);
v_val_1169_ = lean_ctor_get(v_a_1149_, 0);
v_isSharedCheck_1206_ = !lean_is_exclusive(v_a_1149_);
if (v_isSharedCheck_1206_ == 0)
{
v___x_1171_ = v_a_1149_;
v_isShared_1172_ = v_isSharedCheck_1206_;
goto v_resetjp_1170_;
}
else
{
lean_inc(v_val_1169_);
lean_dec(v_a_1149_);
v___x_1171_ = lean_box(0);
v_isShared_1172_ = v_isSharedCheck_1206_;
goto v_resetjp_1170_;
}
v_resetjp_1170_:
{
lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___f_1175_; lean_object* v___f_1176_; lean_object* v___x_1177_; lean_object* v___f_1178_; lean_object* v___x_1179_; lean_object* v_val_1181_; lean_object* v___x_1189_; 
v___x_1173_ = lean_box(v_permitAcquired_1119_);
v___x_1174_ = lean_box(v___x_1124_);
lean_inc(v_val_1169_);
v___f_1175_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__19___boxed), 19, 16);
lean_closure_set(v___f_1175_, 0, v___f_1126_);
lean_closure_set(v___f_1175_, 1, v___f_1127_);
lean_closure_set(v___f_1175_, 2, v_activeConnections_1128_);
lean_closure_set(v___f_1175_, 3, v___x_1173_);
lean_closure_set(v___f_1175_, 4, v___x_1121_);
lean_closure_set(v___f_1175_, 5, v_connectionLimit_1123_);
lean_closure_set(v___f_1175_, 6, v___x_1174_);
lean_closure_set(v___f_1175_, 7, v___f_1129_);
lean_closure_set(v___f_1175_, 8, v___x_1130_);
lean_closure_set(v___f_1175_, 9, v_inst_1131_);
lean_closure_set(v___f_1175_, 10, v_val_1169_);
lean_closure_set(v___f_1175_, 11, v_handler_1132_);
lean_closure_set(v___f_1175_, 12, v_config_1133_);
lean_closure_set(v___f_1175_, 13, v___f_1134_);
lean_closure_set(v___f_1175_, 14, v___f_1135_);
lean_closure_set(v___f_1175_, 15, v___f_1136_);
lean_inc_ref(v___y_1122_);
v___f_1176_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__20___boxed), 4, 2);
lean_closure_set(v___f_1176_, 0, v___f_1175_);
lean_closure_set(v___f_1176_, 1, v___y_1122_);
v___x_1177_ = lean_box(v___x_1124_);
lean_inc_ref(v___f_1176_);
v___f_1178_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__22___boxed), 6, 4);
lean_closure_set(v___f_1178_, 0, v___x_1177_);
lean_closure_set(v___f_1178_, 1, v___f_1176_);
lean_closure_set(v___f_1178_, 2, v___x_1137_);
lean_closure_set(v___f_1178_, 3, v___f_1176_);
v___x_1179_ = lean_unsigned_to_nat(0u);
v___x_1189_ = lean_uv_tcp_getpeername(v_val_1169_);
lean_dec(v_val_1169_);
if (lean_obj_tag(v___x_1189_) == 0)
{
lean_object* v_a_1190_; lean_object* v___x_1192_; uint8_t v_isShared_1193_; uint8_t v_isSharedCheck_1197_; 
v_a_1190_ = lean_ctor_get(v___x_1189_, 0);
v_isSharedCheck_1197_ = !lean_is_exclusive(v___x_1189_);
if (v_isSharedCheck_1197_ == 0)
{
v___x_1192_ = v___x_1189_;
v_isShared_1193_ = v_isSharedCheck_1197_;
goto v_resetjp_1191_;
}
else
{
lean_inc(v_a_1190_);
lean_dec(v___x_1189_);
v___x_1192_ = lean_box(0);
v_isShared_1193_ = v_isSharedCheck_1197_;
goto v_resetjp_1191_;
}
v_resetjp_1191_:
{
lean_object* v___x_1195_; 
if (v_isShared_1193_ == 0)
{
lean_ctor_set_tag(v___x_1192_, 1);
v___x_1195_ = v___x_1192_;
goto v_reusejp_1194_;
}
else
{
lean_object* v_reuseFailAlloc_1196_; 
v_reuseFailAlloc_1196_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1196_, 0, v_a_1190_);
v___x_1195_ = v_reuseFailAlloc_1196_;
goto v_reusejp_1194_;
}
v_reusejp_1194_:
{
v_val_1181_ = v___x_1195_;
goto v___jp_1180_;
}
}
}
else
{
lean_object* v_a_1198_; lean_object* v___x_1200_; uint8_t v_isShared_1201_; uint8_t v_isSharedCheck_1205_; 
v_a_1198_ = lean_ctor_get(v___x_1189_, 0);
v_isSharedCheck_1205_ = !lean_is_exclusive(v___x_1189_);
if (v_isSharedCheck_1205_ == 0)
{
v___x_1200_ = v___x_1189_;
v_isShared_1201_ = v_isSharedCheck_1205_;
goto v_resetjp_1199_;
}
else
{
lean_inc(v_a_1198_);
lean_dec(v___x_1189_);
v___x_1200_ = lean_box(0);
v_isShared_1201_ = v_isSharedCheck_1205_;
goto v_resetjp_1199_;
}
v_resetjp_1199_:
{
lean_object* v___x_1203_; 
if (v_isShared_1201_ == 0)
{
lean_ctor_set_tag(v___x_1200_, 0);
v___x_1203_ = v___x_1200_;
goto v_reusejp_1202_;
}
else
{
lean_object* v_reuseFailAlloc_1204_; 
v_reuseFailAlloc_1204_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1204_, 0, v_a_1198_);
v___x_1203_ = v_reuseFailAlloc_1204_;
goto v_reusejp_1202_;
}
v_reusejp_1202_:
{
v_val_1181_ = v___x_1203_;
goto v___jp_1180_;
}
}
}
v___jp_1180_:
{
lean_object* v___x_1183_; 
if (v_isShared_1152_ == 0)
{
lean_ctor_set(v___x_1151_, 0, v_val_1181_);
v___x_1183_ = v___x_1151_;
goto v_reusejp_1182_;
}
else
{
lean_object* v_reuseFailAlloc_1188_; 
v_reuseFailAlloc_1188_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1188_, 0, v_val_1181_);
v___x_1183_ = v_reuseFailAlloc_1188_;
goto v_reusejp_1182_;
}
v_reusejp_1182_:
{
lean_object* v___x_1185_; 
if (v_isShared_1172_ == 0)
{
lean_ctor_set_tag(v___x_1171_, 0);
lean_ctor_set(v___x_1171_, 0, v___x_1183_);
v___x_1185_ = v___x_1171_;
goto v_reusejp_1184_;
}
else
{
lean_object* v_reuseFailAlloc_1187_; 
v_reuseFailAlloc_1187_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1187_, 0, v___x_1183_);
v___x_1185_ = v_reuseFailAlloc_1187_;
goto v_reusejp_1184_;
}
v_reusejp_1184_:
{
lean_object* v___x_1186_; 
v___x_1186_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1179_, v___x_1124_, v___x_1185_, v___f_1178_);
return v___x_1186_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__21___boxed(lean_object** _args){
lean_object* v_permitAcquired_1208_ = _args[0];
lean_object* v___f_1209_ = _args[1];
lean_object* v___x_1210_ = _args[2];
lean_object* v___y_1211_ = _args[3];
lean_object* v_connectionLimit_1212_ = _args[4];
lean_object* v___x_1213_ = _args[5];
lean_object* v___f_1214_ = _args[6];
lean_object* v___f_1215_ = _args[7];
lean_object* v___f_1216_ = _args[8];
lean_object* v_activeConnections_1217_ = _args[9];
lean_object* v___f_1218_ = _args[10];
lean_object* v___x_1219_ = _args[11];
lean_object* v_inst_1220_ = _args[12];
lean_object* v_handler_1221_ = _args[13];
lean_object* v_config_1222_ = _args[14];
lean_object* v___f_1223_ = _args[15];
lean_object* v___f_1224_ = _args[16];
lean_object* v___f_1225_ = _args[17];
lean_object* v___x_1226_ = _args[18];
lean_object* v_x_1227_ = _args[19];
lean_object* v___y_1228_ = _args[20];
_start:
{
uint8_t v_permitAcquired_boxed_1229_; uint8_t v___x_13476__boxed_1230_; lean_object* v_res_1231_; 
v_permitAcquired_boxed_1229_ = lean_unbox(v_permitAcquired_1208_);
v___x_13476__boxed_1230_ = lean_unbox(v___x_1213_);
v_res_1231_ = l_Std_Http_Server_serve___redArg___lam__21(v_permitAcquired_boxed_1229_, v___f_1209_, v___x_1210_, v___y_1211_, v_connectionLimit_1212_, v___x_13476__boxed_1230_, v___f_1214_, v___f_1215_, v___f_1216_, v_activeConnections_1217_, v___f_1218_, v___x_1219_, v_inst_1220_, v_handler_1221_, v_config_1222_, v___f_1223_, v___f_1224_, v___f_1225_, v___x_1226_, v_x_1227_);
lean_dec_ref(v___y_1211_);
return v_res_1231_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__23(lean_object* v_a_1232_, lean_object* v___f_1233_, lean_object* v___f_1234_, uint8_t v___x_1235_, lean_object* v___f_1236_, lean_object* v_x_1237_){
_start:
{
if (lean_obj_tag(v_x_1237_) == 0)
{
lean_object* v_a_1239_; lean_object* v___x_1241_; uint8_t v_isShared_1242_; uint8_t v_isSharedCheck_1247_; 
lean_dec_ref(v___f_1236_);
lean_dec_ref(v___f_1234_);
lean_dec_ref(v___f_1233_);
lean_dec(v_a_1232_);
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
lean_object* v_a_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; 
v_a_1248_ = lean_ctor_get(v_x_1237_, 0);
lean_inc(v_a_1248_);
lean_dec_ref_known(v_x_1237_, 1);
v___x_1249_ = l_Std_Async_TCP_Socket_Server_acceptSelector(v_a_1232_);
v___x_1250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1250_, 0, v___x_1249_);
lean_ctor_set(v___x_1250_, 1, v___f_1233_);
v___x_1251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1251_, 0, v_a_1248_);
lean_ctor_set(v___x_1251_, 1, v___f_1234_);
v___x_1252_ = lean_unsigned_to_nat(2u);
v___x_1253_ = lean_mk_empty_array_with_capacity(v___x_1252_);
v___x_1254_ = lean_array_push(v___x_1253_, v___x_1250_);
v___x_1255_ = lean_array_push(v___x_1254_, v___x_1251_);
v___x_1256_ = lean_unsigned_to_nat(0u);
v___x_1257_ = l_Std_Async_Selectable_one___redArg(v___x_1255_);
v___x_1258_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1256_, v___x_1235_, v___x_1257_, v___f_1236_);
return v___x_1258_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__23___boxed(lean_object* v_a_1259_, lean_object* v___f_1260_, lean_object* v___f_1261_, lean_object* v___x_1262_, lean_object* v___f_1263_, lean_object* v_x_1264_, lean_object* v___y_1265_){
_start:
{
uint8_t v___x_13660__boxed_1266_; lean_object* v_res_1267_; 
v___x_13660__boxed_1266_ = lean_unbox(v___x_1262_);
v_res_1267_ = l_Std_Http_Server_serve___redArg___lam__23(v_a_1259_, v___f_1260_, v___f_1261_, v___x_13660__boxed_1266_, v___f_1263_, v_x_1264_);
return v_res_1267_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__24(lean_object* v___f_1268_, lean_object* v___x_1269_, lean_object* v_connectionLimit_1270_, uint8_t v___x_1271_, lean_object* v___f_1272_, lean_object* v___f_1273_, lean_object* v_activeConnections_1274_, lean_object* v___f_1275_, lean_object* v___x_1276_, lean_object* v_inst_1277_, lean_object* v_handler_1278_, lean_object* v_config_1279_, lean_object* v___f_1280_, lean_object* v___f_1281_, lean_object* v___f_1282_, lean_object* v___x_1283_, lean_object* v_a_1284_, lean_object* v___f_1285_, lean_object* v___f_1286_, lean_object* v___f_1287_, uint8_t v_permitAcquired_1288_, lean_object* v___y_1289_){
_start:
{
lean_object* v___f_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___f_1294_; lean_object* v___x_1295_; lean_object* v___f_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; 
lean_inc_ref_n(v___y_1289_, 3);
lean_inc_ref(v___f_1268_);
v___f_1291_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__9___boxed), 4, 2);
lean_closure_set(v___f_1291_, 0, v___f_1268_);
lean_closure_set(v___f_1291_, 1, v___y_1289_);
v___x_1292_ = lean_box(v_permitAcquired_1288_);
v___x_1293_ = lean_box(v___x_1271_);
v___f_1294_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__21___boxed), 21, 19);
lean_closure_set(v___f_1294_, 0, v___x_1292_);
lean_closure_set(v___f_1294_, 1, v___f_1268_);
lean_closure_set(v___f_1294_, 2, v___x_1269_);
lean_closure_set(v___f_1294_, 3, v___y_1289_);
lean_closure_set(v___f_1294_, 4, v_connectionLimit_1270_);
lean_closure_set(v___f_1294_, 5, v___x_1293_);
lean_closure_set(v___f_1294_, 6, v___f_1291_);
lean_closure_set(v___f_1294_, 7, v___f_1272_);
lean_closure_set(v___f_1294_, 8, v___f_1273_);
lean_closure_set(v___f_1294_, 9, v_activeConnections_1274_);
lean_closure_set(v___f_1294_, 10, v___f_1275_);
lean_closure_set(v___f_1294_, 11, v___x_1276_);
lean_closure_set(v___f_1294_, 12, v_inst_1277_);
lean_closure_set(v___f_1294_, 13, v_handler_1278_);
lean_closure_set(v___f_1294_, 14, v_config_1279_);
lean_closure_set(v___f_1294_, 15, v___f_1280_);
lean_closure_set(v___f_1294_, 16, v___f_1281_);
lean_closure_set(v___f_1294_, 17, v___f_1282_);
lean_closure_set(v___f_1294_, 18, v___x_1283_);
v___x_1295_ = lean_box(v___x_1271_);
v___f_1296_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__23___boxed), 7, 5);
lean_closure_set(v___f_1296_, 0, v_a_1284_);
lean_closure_set(v___f_1296_, 1, v___f_1285_);
lean_closure_set(v___f_1296_, 2, v___f_1286_);
lean_closure_set(v___f_1296_, 3, v___x_1295_);
lean_closure_set(v___f_1296_, 4, v___f_1294_);
v___x_1297_ = lean_unsigned_to_nat(0u);
v___x_1298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1298_, 0, v___y_1289_);
v___x_1299_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1299_, 0, v___x_1298_);
v___x_1300_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1297_, v___x_1271_, v___x_1299_, v___f_1287_);
v___x_1301_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1297_, v___x_1271_, v___x_1300_, v___f_1296_);
return v___x_1301_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__24___boxed(lean_object** _args){
lean_object* v___f_1302_ = _args[0];
lean_object* v___x_1303_ = _args[1];
lean_object* v_connectionLimit_1304_ = _args[2];
lean_object* v___x_1305_ = _args[3];
lean_object* v___f_1306_ = _args[4];
lean_object* v___f_1307_ = _args[5];
lean_object* v_activeConnections_1308_ = _args[6];
lean_object* v___f_1309_ = _args[7];
lean_object* v___x_1310_ = _args[8];
lean_object* v_inst_1311_ = _args[9];
lean_object* v_handler_1312_ = _args[10];
lean_object* v_config_1313_ = _args[11];
lean_object* v___f_1314_ = _args[12];
lean_object* v___f_1315_ = _args[13];
lean_object* v___f_1316_ = _args[14];
lean_object* v___x_1317_ = _args[15];
lean_object* v_a_1318_ = _args[16];
lean_object* v___f_1319_ = _args[17];
lean_object* v___f_1320_ = _args[18];
lean_object* v___f_1321_ = _args[19];
lean_object* v_permitAcquired_1322_ = _args[20];
lean_object* v___y_1323_ = _args[21];
lean_object* v___y_1324_ = _args[22];
_start:
{
uint8_t v___x_13720__boxed_1325_; uint8_t v_permitAcquired_boxed_1326_; lean_object* v_res_1327_; 
v___x_13720__boxed_1325_ = lean_unbox(v___x_1305_);
v_permitAcquired_boxed_1326_ = lean_unbox(v_permitAcquired_1322_);
v_res_1327_ = l_Std_Http_Server_serve___redArg___lam__24(v___f_1302_, v___x_1303_, v_connectionLimit_1304_, v___x_13720__boxed_1325_, v___f_1306_, v___f_1307_, v_activeConnections_1308_, v___f_1309_, v___x_1310_, v_inst_1311_, v_handler_1312_, v_config_1313_, v___f_1314_, v___f_1315_, v___f_1316_, v___x_1317_, v_a_1318_, v___f_1319_, v___f_1320_, v___f_1321_, v_permitAcquired_boxed_1326_, v___y_1323_);
lean_dec_ref(v___y_1323_);
return v_res_1327_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__25(lean_object* v___f_1328_, lean_object* v___y_1329_, lean_object* v_x_1330_){
_start:
{
if (lean_obj_tag(v_x_1330_) == 0)
{
lean_object* v_a_1332_; lean_object* v___x_1334_; uint8_t v_isShared_1335_; uint8_t v_isSharedCheck_1340_; 
lean_dec_ref(v___y_1329_);
lean_dec_ref(v___f_1328_);
v_a_1332_ = lean_ctor_get(v_x_1330_, 0);
v_isSharedCheck_1340_ = !lean_is_exclusive(v_x_1330_);
if (v_isSharedCheck_1340_ == 0)
{
v___x_1334_ = v_x_1330_;
v_isShared_1335_ = v_isSharedCheck_1340_;
goto v_resetjp_1333_;
}
else
{
lean_inc(v_a_1332_);
lean_dec(v_x_1330_);
v___x_1334_ = lean_box(0);
v_isShared_1335_ = v_isSharedCheck_1340_;
goto v_resetjp_1333_;
}
v_resetjp_1333_:
{
lean_object* v___x_1337_; 
if (v_isShared_1335_ == 0)
{
v___x_1337_ = v___x_1334_;
goto v_reusejp_1336_;
}
else
{
lean_object* v_reuseFailAlloc_1339_; 
v_reuseFailAlloc_1339_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1339_, 0, v_a_1332_);
v___x_1337_ = v_reuseFailAlloc_1339_;
goto v_reusejp_1336_;
}
v_reusejp_1336_:
{
lean_object* v___x_1338_; 
v___x_1338_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1338_, 0, v___x_1337_);
return v___x_1338_;
}
}
}
else
{
lean_object* v_a_1341_; lean_object* v___x_1342_; 
v_a_1341_ = lean_ctor_get(v_x_1330_, 0);
lean_inc(v_a_1341_);
lean_dec_ref_known(v_x_1330_, 1);
v___x_1342_ = lean_apply_3(v___f_1328_, v_a_1341_, v___y_1329_, lean_box(0));
return v___x_1342_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__25___boxed(lean_object* v___f_1343_, lean_object* v___y_1344_, lean_object* v_x_1345_, lean_object* v___y_1346_){
_start:
{
lean_object* v_res_1347_; 
v_res_1347_ = l_Std_Http_Server_serve___redArg___lam__25(v___f_1343_, v___y_1344_, v_x_1345_);
return v_res_1347_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__27(uint8_t v___x_1348_, uint8_t v___x_1349_, lean_object* v___f_1350_, lean_object* v_x_1351_){
_start:
{
if (lean_obj_tag(v_x_1351_) == 0)
{
lean_object* v_a_1353_; lean_object* v___x_1355_; uint8_t v_isShared_1356_; uint8_t v_isSharedCheck_1361_; 
lean_dec_ref(v___f_1350_);
v_a_1353_ = lean_ctor_get(v_x_1351_, 0);
v_isSharedCheck_1361_ = !lean_is_exclusive(v_x_1351_);
if (v_isSharedCheck_1361_ == 0)
{
v___x_1355_ = v_x_1351_;
v_isShared_1356_ = v_isSharedCheck_1361_;
goto v_resetjp_1354_;
}
else
{
lean_inc(v_a_1353_);
lean_dec(v_x_1351_);
v___x_1355_ = lean_box(0);
v_isShared_1356_ = v_isSharedCheck_1361_;
goto v_resetjp_1354_;
}
v_resetjp_1354_:
{
lean_object* v___x_1358_; 
if (v_isShared_1356_ == 0)
{
v___x_1358_ = v___x_1355_;
goto v_reusejp_1357_;
}
else
{
lean_object* v_reuseFailAlloc_1360_; 
v_reuseFailAlloc_1360_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1360_, 0, v_a_1353_);
v___x_1358_ = v_reuseFailAlloc_1360_;
goto v_reusejp_1357_;
}
v_reusejp_1357_:
{
lean_object* v___x_1359_; 
v___x_1359_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1359_, 0, v___x_1358_);
return v___x_1359_;
}
}
}
else
{
lean_object* v___x_1363_; uint8_t v_isShared_1364_; uint8_t v_isSharedCheck_1372_; 
v_isSharedCheck_1372_ = !lean_is_exclusive(v_x_1351_);
if (v_isSharedCheck_1372_ == 0)
{
lean_object* v_unused_1373_; 
v_unused_1373_ = lean_ctor_get(v_x_1351_, 0);
lean_dec(v_unused_1373_);
v___x_1363_ = v_x_1351_;
v_isShared_1364_ = v_isSharedCheck_1372_;
goto v_resetjp_1362_;
}
else
{
lean_dec(v_x_1351_);
v___x_1363_ = lean_box(0);
v_isShared_1364_ = v_isSharedCheck_1372_;
goto v_resetjp_1362_;
}
v_resetjp_1362_:
{
lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1368_; 
v___x_1365_ = lean_unsigned_to_nat(0u);
v___x_1366_ = lean_box(v___x_1348_);
if (v_isShared_1364_ == 0)
{
lean_ctor_set(v___x_1363_, 0, v___x_1366_);
v___x_1368_ = v___x_1363_;
goto v_reusejp_1367_;
}
else
{
lean_object* v_reuseFailAlloc_1371_; 
v_reuseFailAlloc_1371_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1371_, 0, v___x_1366_);
v___x_1368_ = v_reuseFailAlloc_1371_;
goto v_reusejp_1367_;
}
v_reusejp_1367_:
{
lean_object* v___x_1369_; lean_object* v___x_1370_; 
v___x_1369_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1369_, 0, v___x_1368_);
v___x_1370_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1365_, v___x_1349_, v___x_1369_, v___f_1350_);
return v___x_1370_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__27___boxed(lean_object* v___x_1374_, lean_object* v___x_1375_, lean_object* v___f_1376_, lean_object* v_x_1377_, lean_object* v___y_1378_){
_start:
{
uint8_t v___x_13828__boxed_1379_; uint8_t v___x_13829__boxed_1380_; lean_object* v_res_1381_; 
v___x_13828__boxed_1379_ = lean_unbox(v___x_1374_);
v___x_13829__boxed_1380_ = lean_unbox(v___x_1375_);
v_res_1381_ = l_Std_Http_Server_serve___redArg___lam__27(v___x_13828__boxed_1379_, v___x_13829__boxed_1380_, v___f_1376_, v_x_1377_);
return v_res_1381_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__26(lean_object* v___f_1382_, uint8_t v___x_1383_, uint8_t v___x_1384_, lean_object* v___f_1385_, lean_object* v_x_1386_){
_start:
{
if (lean_obj_tag(v_x_1386_) == 0)
{
lean_object* v_a_1388_; lean_object* v___x_1390_; uint8_t v_isShared_1391_; uint8_t v_isSharedCheck_1396_; 
lean_dec_ref(v___f_1385_);
lean_dec_ref(v___f_1382_);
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
lean_object* v_a_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; 
v_a_1397_ = lean_ctor_get(v_x_1386_, 0);
lean_inc(v_a_1397_);
lean_dec_ref_known(v_x_1386_, 1);
v___x_1398_ = lean_unsigned_to_nat(0u);
v___x_1399_ = l_IO_Promise_result_x21___redArg(v_a_1397_);
lean_dec(v_a_1397_);
v___x_1400_ = lean_task_map(v___f_1382_, v___x_1399_, v___x_1398_, v___x_1383_);
v___x_1401_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1401_, 0, v___x_1400_);
v___x_1402_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1398_, v___x_1384_, v___x_1401_, v___f_1385_);
return v___x_1402_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__26___boxed(lean_object* v___f_1403_, lean_object* v___x_1404_, lean_object* v___x_1405_, lean_object* v___f_1406_, lean_object* v_x_1407_, lean_object* v___y_1408_){
_start:
{
uint8_t v___x_13887__boxed_1409_; uint8_t v___x_13888__boxed_1410_; lean_object* v_res_1411_; 
v___x_13887__boxed_1409_ = lean_unbox(v___x_1404_);
v___x_13888__boxed_1410_ = lean_unbox(v___x_1405_);
v_res_1411_ = l_Std_Http_Server_serve___redArg___lam__26(v___f_1403_, v___x_13887__boxed_1409_, v___x_13888__boxed_1410_, v___f_1406_, v_x_1407_);
return v_res_1411_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__28(lean_object* v_connectionLimit_1412_, uint8_t v___x_1413_, lean_object* v___f_1414_, lean_object* v___f_1415_, lean_object* v___f_1416_, lean_object* v_u_1417_, lean_object* v_b_1418_){
_start:
{
if (lean_obj_tag(v_connectionLimit_1412_) == 1)
{
lean_object* v_val_1420_; lean_object* v___x_1422_; uint8_t v_isShared_1423_; uint8_t v_isSharedCheck_1438_; 
lean_dec_ref(v___f_1416_);
v_val_1420_ = lean_ctor_get(v_connectionLimit_1412_, 0);
v_isSharedCheck_1438_ = !lean_is_exclusive(v_connectionLimit_1412_);
if (v_isSharedCheck_1438_ == 0)
{
v___x_1422_ = v_connectionLimit_1412_;
v_isShared_1423_ = v_isSharedCheck_1438_;
goto v_resetjp_1421_;
}
else
{
lean_inc(v_val_1420_);
lean_dec(v_connectionLimit_1412_);
v___x_1422_ = lean_box(0);
v_isShared_1423_ = v_isSharedCheck_1438_;
goto v_resetjp_1421_;
}
v_resetjp_1421_:
{
uint8_t v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___f_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___f_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1434_; 
v___x_1424_ = 1;
v___x_1425_ = lean_box(v___x_1424_);
v___x_1426_ = lean_box(v___x_1413_);
v___f_1427_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__27___boxed), 5, 3);
lean_closure_set(v___f_1427_, 0, v___x_1425_);
lean_closure_set(v___f_1427_, 1, v___x_1426_);
lean_closure_set(v___f_1427_, 2, v___f_1414_);
v___x_1428_ = lean_box(v___x_1424_);
v___x_1429_ = lean_box(v___x_1413_);
v___f_1430_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__26___boxed), 6, 4);
lean_closure_set(v___f_1430_, 0, v___f_1415_);
lean_closure_set(v___f_1430_, 1, v___x_1428_);
lean_closure_set(v___f_1430_, 2, v___x_1429_);
lean_closure_set(v___f_1430_, 3, v___f_1427_);
v___x_1431_ = lean_unsigned_to_nat(0u);
v___x_1432_ = l_Std_Semaphore_acquire(v_val_1420_);
if (v_isShared_1423_ == 0)
{
lean_ctor_set(v___x_1422_, 0, v___x_1432_);
v___x_1434_ = v___x_1422_;
goto v_reusejp_1433_;
}
else
{
lean_object* v_reuseFailAlloc_1437_; 
v_reuseFailAlloc_1437_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1437_, 0, v___x_1432_);
v___x_1434_ = v_reuseFailAlloc_1437_;
goto v_reusejp_1433_;
}
v_reusejp_1433_:
{
lean_object* v___x_1435_; lean_object* v___x_1436_; 
v___x_1435_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1435_, 0, v___x_1434_);
v___x_1436_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1431_, v___x_1413_, v___x_1435_, v___f_1430_);
return v___x_1436_;
}
}
}
else
{
lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; 
lean_dec_ref(v___f_1415_);
lean_dec_ref(v___f_1414_);
lean_dec(v_connectionLimit_1412_);
v___x_1439_ = lean_unsigned_to_nat(0u);
v___x_1440_ = lean_box(v___x_1413_);
v___x_1441_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1441_, 0, v___x_1440_);
v___x_1442_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1442_, 0, v___x_1441_);
v___x_1443_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1439_, v___x_1413_, v___x_1442_, v___f_1416_);
return v___x_1443_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__28___boxed(lean_object* v_connectionLimit_1444_, lean_object* v___x_1445_, lean_object* v___f_1446_, lean_object* v___f_1447_, lean_object* v___f_1448_, lean_object* v_u_1449_, lean_object* v_b_1450_, lean_object* v___y_1451_){
_start:
{
uint8_t v___x_13934__boxed_1452_; lean_object* v_res_1453_; 
v___x_13934__boxed_1452_ = lean_unbox(v___x_1445_);
v_res_1453_ = l_Std_Http_Server_serve___redArg___lam__28(v_connectionLimit_1444_, v___x_13934__boxed_1452_, v___f_1446_, v___f_1447_, v___f_1448_, v_u_1449_, v_b_1450_);
return v_res_1453_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__29(lean_object* v___f_1454_, lean_object* v_connectionLimit_1455_, uint8_t v___x_1456_, lean_object* v___f_1457_, lean_object* v___f_1458_, lean_object* v___x_1459_, lean_object* v___f_1460_, lean_object* v___y_1461_){
_start:
{
lean_object* v___f_1463_; lean_object* v___x_1464_; lean_object* v___f_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; 
v___f_1463_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__25___boxed), 4, 2);
lean_closure_set(v___f_1463_, 0, v___f_1454_);
lean_closure_set(v___f_1463_, 1, v___y_1461_);
v___x_1464_ = lean_box(v___x_1456_);
lean_inc_ref(v___f_1463_);
v___f_1465_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__28___boxed), 8, 5);
lean_closure_set(v___f_1465_, 0, v_connectionLimit_1455_);
lean_closure_set(v___f_1465_, 1, v___x_1464_);
lean_closure_set(v___f_1465_, 2, v___f_1463_);
lean_closure_set(v___f_1465_, 3, v___f_1457_);
lean_closure_set(v___f_1465_, 4, v___f_1463_);
v___x_1466_ = lean_unsigned_to_nat(0u);
v___x_1467_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_1458_, v___f_1465_, v___x_1466_, v___x_1459_, v___x_1459_);
v___x_1468_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1466_, v___x_1456_, v___x_1467_, v___f_1460_);
return v___x_1468_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__29___boxed(lean_object* v___f_1469_, lean_object* v_connectionLimit_1470_, lean_object* v___x_1471_, lean_object* v___f_1472_, lean_object* v___f_1473_, lean_object* v___x_1474_, lean_object* v___f_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_){
_start:
{
uint8_t v___x_13998__boxed_1478_; lean_object* v_res_1479_; 
v___x_13998__boxed_1478_ = lean_unbox(v___x_1471_);
v_res_1479_ = l_Std_Http_Server_serve___redArg___lam__29(v___f_1469_, v_connectionLimit_1470_, v___x_13998__boxed_1478_, v___f_1472_, v___f_1473_, v___x_1474_, v___f_1475_, v___y_1476_);
return v_res_1479_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__30(lean_object* v___f_1486_, lean_object* v___f_1487_, lean_object* v___x_1488_, lean_object* v_inst_1489_, lean_object* v_handler_1490_, lean_object* v_config_1491_, lean_object* v___f_1492_, lean_object* v___f_1493_, lean_object* v___x_1494_, lean_object* v_a_1495_, lean_object* v___f_1496_, lean_object* v___f_1497_, lean_object* v___f_1498_, lean_object* v___f_1499_, lean_object* v___f_1500_, lean_object* v_x_1501_){
_start:
{
if (lean_obj_tag(v_x_1501_) == 0)
{
lean_object* v___x_1503_; 
lean_dec_ref(v___f_1500_);
lean_dec_ref(v___f_1499_);
lean_dec_ref(v___f_1498_);
lean_dec_ref(v___f_1497_);
lean_dec_ref(v___f_1496_);
lean_dec(v_a_1495_);
lean_dec(v___x_1494_);
lean_dec_ref(v___f_1493_);
lean_dec_ref(v___f_1492_);
lean_dec_ref(v_config_1491_);
lean_dec(v_handler_1490_);
lean_dec_ref(v_inst_1489_);
lean_dec_ref(v___x_1488_);
lean_dec_ref(v___f_1487_);
lean_dec_ref(v___f_1486_);
v___x_1503_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1503_, 0, v_x_1501_);
return v___x_1503_;
}
else
{
lean_object* v_a_1504_; lean_object* v_context_1505_; lean_object* v_activeConnections_1506_; lean_object* v_connectionLimit_1507_; lean_object* v_shutdownDone_1508_; lean_object* v___f_1509_; lean_object* v___f_1510_; lean_object* v___f_1511_; uint8_t v___x_1512_; lean_object* v___x_1513_; lean_object* v___f_1514_; lean_object* v___f_1515_; lean_object* v___f_1516_; lean_object* v___x_1517_; lean_object* v___f_1518_; lean_object* v___x_1519_; lean_object* v___f_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; 
v_a_1504_ = lean_ctor_get(v_x_1501_, 0);
lean_inc_n(v_a_1504_, 2);
v_context_1505_ = lean_ctor_get(v_a_1504_, 0);
lean_inc_ref_n(v_context_1505_, 2);
v_activeConnections_1506_ = lean_ctor_get(v_a_1504_, 1);
v_connectionLimit_1507_ = lean_ctor_get(v_a_1504_, 2);
v_shutdownDone_1508_ = lean_ctor_get(v_a_1504_, 3);
v___f_1509_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__5___boxed), 3, 1);
lean_closure_set(v___f_1509_, 0, v_x_1501_);
lean_inc_ref(v_shutdownDone_1508_);
v___f_1510_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__3___boxed), 4, 2);
lean_closure_set(v___f_1510_, 0, v_context_1505_);
lean_closure_set(v___f_1510_, 1, v_shutdownDone_1508_);
v___f_1511_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__4___boxed), 5, 1);
lean_closure_set(v___f_1511_, 0, v___f_1510_);
v___x_1512_ = 0;
v___x_1513_ = lean_box(0);
v___f_1514_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___lam__30___closed__0));
v___f_1515_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___lam__30___closed__1));
v___f_1516_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___lam__30___closed__2));
v___x_1517_ = lean_box(v___x_1512_);
lean_inc_ref(v_activeConnections_1506_);
lean_inc_n(v_connectionLimit_1507_, 2);
v___f_1518_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__24___boxed), 23, 20);
lean_closure_set(v___f_1518_, 0, v___f_1515_);
lean_closure_set(v___f_1518_, 1, v___x_1513_);
lean_closure_set(v___f_1518_, 2, v_connectionLimit_1507_);
lean_closure_set(v___f_1518_, 3, v___x_1517_);
lean_closure_set(v___f_1518_, 4, v___f_1486_);
lean_closure_set(v___f_1518_, 5, v___f_1511_);
lean_closure_set(v___f_1518_, 6, v_activeConnections_1506_);
lean_closure_set(v___f_1518_, 7, v___f_1487_);
lean_closure_set(v___f_1518_, 8, v___x_1488_);
lean_closure_set(v___f_1518_, 9, v_inst_1489_);
lean_closure_set(v___f_1518_, 10, v_handler_1490_);
lean_closure_set(v___f_1518_, 11, v_config_1491_);
lean_closure_set(v___f_1518_, 12, v___f_1492_);
lean_closure_set(v___f_1518_, 13, v___f_1493_);
lean_closure_set(v___f_1518_, 14, v___f_1516_);
lean_closure_set(v___f_1518_, 15, v___x_1494_);
lean_closure_set(v___f_1518_, 16, v_a_1495_);
lean_closure_set(v___f_1518_, 17, v___f_1496_);
lean_closure_set(v___f_1518_, 18, v___f_1497_);
lean_closure_set(v___f_1518_, 19, v___f_1498_);
v___x_1519_ = lean_box(v___x_1512_);
v___f_1520_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__29___boxed), 9, 7);
lean_closure_set(v___f_1520_, 0, v___f_1518_);
lean_closure_set(v___f_1520_, 1, v_connectionLimit_1507_);
lean_closure_set(v___f_1520_, 2, v___x_1519_);
lean_closure_set(v___f_1520_, 3, v___f_1499_);
lean_closure_set(v___f_1520_, 4, v___f_1514_);
lean_closure_set(v___f_1520_, 5, v___x_1513_);
lean_closure_set(v___f_1520_, 6, v___f_1500_);
v___x_1521_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_shutdownOnCanceled___boxed), 5, 3);
lean_closure_set(v___x_1521_, 0, lean_box(0));
lean_closure_set(v___x_1521_, 1, v_a_1504_);
lean_closure_set(v___x_1521_, 2, v___f_1520_);
v___x_1522_ = lean_box(v___x_1512_);
v___x_1523_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___boxed), 6, 5);
lean_closure_set(v___x_1523_, 0, lean_box(0));
lean_closure_set(v___x_1523_, 1, v_a_1504_);
lean_closure_set(v___x_1523_, 2, v___x_1522_);
lean_closure_set(v___x_1523_, 3, v___x_1521_);
lean_closure_set(v___x_1523_, 4, v_context_1505_);
v___x_1524_ = lean_unsigned_to_nat(0u);
v___x_1525_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1525_, 0, lean_box(0));
lean_closure_set(v___x_1525_, 1, v___x_1523_);
v___x_1526_ = lean_io_as_task(v___x_1525_, v___x_1524_);
lean_dec_ref(v___x_1526_);
v___x_1527_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__0___closed__1));
v___x_1528_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1524_, v___x_1512_, v___x_1527_, v___f_1509_);
return v___x_1528_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__30___boxed(lean_object** _args){
lean_object* v___f_1529_ = _args[0];
lean_object* v___f_1530_ = _args[1];
lean_object* v___x_1531_ = _args[2];
lean_object* v_inst_1532_ = _args[3];
lean_object* v_handler_1533_ = _args[4];
lean_object* v_config_1534_ = _args[5];
lean_object* v___f_1535_ = _args[6];
lean_object* v___f_1536_ = _args[7];
lean_object* v___x_1537_ = _args[8];
lean_object* v_a_1538_ = _args[9];
lean_object* v___f_1539_ = _args[10];
lean_object* v___f_1540_ = _args[11];
lean_object* v___f_1541_ = _args[12];
lean_object* v___f_1542_ = _args[13];
lean_object* v___f_1543_ = _args[14];
lean_object* v_x_1544_ = _args[15];
lean_object* v___y_1545_ = _args[16];
_start:
{
lean_object* v_res_1546_; 
v_res_1546_ = l_Std_Http_Server_serve___redArg___lam__30(v___f_1529_, v___f_1530_, v___x_1531_, v_inst_1532_, v_handler_1533_, v_config_1534_, v___f_1535_, v___f_1536_, v___x_1537_, v_a_1538_, v___f_1539_, v___f_1540_, v___f_1541_, v___f_1542_, v___f_1543_, v_x_1544_);
return v_res_1546_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__31(lean_object* v___f_1547_, lean_object* v_config_1548_, lean_object* v_x_1549_){
_start:
{
if (lean_obj_tag(v_x_1549_) == 0)
{
lean_object* v_a_1551_; lean_object* v___x_1553_; uint8_t v_isShared_1554_; uint8_t v_isSharedCheck_1559_; 
lean_dec_ref(v_config_1548_);
lean_dec_ref(v___f_1547_);
v_a_1551_ = lean_ctor_get(v_x_1549_, 0);
v_isSharedCheck_1559_ = !lean_is_exclusive(v_x_1549_);
if (v_isSharedCheck_1559_ == 0)
{
v___x_1553_ = v_x_1549_;
v_isShared_1554_ = v_isSharedCheck_1559_;
goto v_resetjp_1552_;
}
else
{
lean_inc(v_a_1551_);
lean_dec(v_x_1549_);
v___x_1553_ = lean_box(0);
v_isShared_1554_ = v_isSharedCheck_1559_;
goto v_resetjp_1552_;
}
v_resetjp_1552_:
{
lean_object* v___x_1556_; 
if (v_isShared_1554_ == 0)
{
v___x_1556_ = v___x_1553_;
goto v_reusejp_1555_;
}
else
{
lean_object* v_reuseFailAlloc_1558_; 
v_reuseFailAlloc_1558_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1558_, 0, v_a_1551_);
v___x_1556_ = v_reuseFailAlloc_1558_;
goto v_reusejp_1555_;
}
v_reusejp_1555_:
{
lean_object* v___x_1557_; 
v___x_1557_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1557_, 0, v___x_1556_);
return v___x_1557_;
}
}
}
else
{
lean_object* v_a_1560_; lean_object* v___x_1562_; uint8_t v_isShared_1563_; uint8_t v_isSharedCheck_1576_; 
v_a_1560_ = lean_ctor_get(v_x_1549_, 0);
v_isSharedCheck_1576_ = !lean_is_exclusive(v_x_1549_);
if (v_isSharedCheck_1576_ == 0)
{
v___x_1562_ = v_x_1549_;
v_isShared_1563_ = v_isSharedCheck_1576_;
goto v_resetjp_1561_;
}
else
{
lean_inc(v_a_1560_);
lean_dec(v_x_1549_);
v___x_1562_ = lean_box(0);
v_isShared_1563_ = v_isSharedCheck_1576_;
goto v_resetjp_1561_;
}
v_resetjp_1561_:
{
lean_object* v___x_1564_; lean_object* v___x_1565_; uint8_t v___x_1566_; lean_object* v_val_1568_; lean_object* v___x_1571_; lean_object* v_a_1572_; lean_object* v___x_1574_; 
v___x_1564_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1564_, 0, v_a_1560_);
v___x_1565_ = lean_unsigned_to_nat(0u);
v___x_1566_ = 0;
v___x_1571_ = l_Std_Http_Server_new(v_config_1548_, v___x_1564_);
v_a_1572_ = lean_ctor_get(v___x_1571_, 0);
lean_inc(v_a_1572_);
lean_dec_ref(v___x_1571_);
if (v_isShared_1563_ == 0)
{
lean_ctor_set(v___x_1562_, 0, v_a_1572_);
v___x_1574_ = v___x_1562_;
goto v_reusejp_1573_;
}
else
{
lean_object* v_reuseFailAlloc_1575_; 
v_reuseFailAlloc_1575_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1575_, 0, v_a_1572_);
v___x_1574_ = v_reuseFailAlloc_1575_;
goto v_reusejp_1573_;
}
v___jp_1567_:
{
lean_object* v___x_1569_; lean_object* v___x_1570_; 
v___x_1569_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1569_, 0, v_val_1568_);
v___x_1570_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1565_, v___x_1566_, v___x_1569_, v___f_1547_);
return v___x_1570_;
}
v_reusejp_1573_:
{
v_val_1568_ = v___x_1574_;
goto v___jp_1567_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__31___boxed(lean_object* v___f_1577_, lean_object* v_config_1578_, lean_object* v_x_1579_, lean_object* v___y_1580_){
_start:
{
lean_object* v_res_1581_; 
v_res_1581_ = l_Std_Http_Server_serve___redArg___lam__31(v___f_1577_, v_config_1578_, v_x_1579_);
return v_res_1581_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__32(lean_object* v___f_1582_, lean_object* v_a_1583_, lean_object* v_x_1584_){
_start:
{
if (lean_obj_tag(v_x_1584_) == 0)
{
lean_object* v_a_1586_; lean_object* v___x_1588_; uint8_t v_isShared_1589_; uint8_t v_isSharedCheck_1594_; 
lean_dec_ref(v___f_1582_);
v_a_1586_ = lean_ctor_get(v_x_1584_, 0);
v_isSharedCheck_1594_ = !lean_is_exclusive(v_x_1584_);
if (v_isSharedCheck_1594_ == 0)
{
v___x_1588_ = v_x_1584_;
v_isShared_1589_ = v_isSharedCheck_1594_;
goto v_resetjp_1587_;
}
else
{
lean_inc(v_a_1586_);
lean_dec(v_x_1584_);
v___x_1588_ = lean_box(0);
v_isShared_1589_ = v_isSharedCheck_1594_;
goto v_resetjp_1587_;
}
v_resetjp_1587_:
{
lean_object* v___x_1591_; 
if (v_isShared_1589_ == 0)
{
v___x_1591_ = v___x_1588_;
goto v_reusejp_1590_;
}
else
{
lean_object* v_reuseFailAlloc_1593_; 
v_reuseFailAlloc_1593_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1593_, 0, v_a_1586_);
v___x_1591_ = v_reuseFailAlloc_1593_;
goto v_reusejp_1590_;
}
v_reusejp_1590_:
{
lean_object* v___x_1592_; 
v___x_1592_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1592_, 0, v___x_1591_);
return v___x_1592_;
}
}
}
else
{
lean_object* v___x_1596_; uint8_t v_isShared_1597_; uint8_t v_isSharedCheck_1613_; 
v_isSharedCheck_1613_ = !lean_is_exclusive(v_x_1584_);
if (v_isSharedCheck_1613_ == 0)
{
lean_object* v_unused_1614_; 
v_unused_1614_ = lean_ctor_get(v_x_1584_, 0);
lean_dec(v_unused_1614_);
v___x_1596_ = v_x_1584_;
v_isShared_1597_ = v_isSharedCheck_1613_;
goto v_resetjp_1595_;
}
else
{
lean_dec(v_x_1584_);
v___x_1596_ = lean_box(0);
v_isShared_1597_ = v_isSharedCheck_1613_;
goto v_resetjp_1595_;
}
v_resetjp_1595_:
{
lean_object* v___x_1598_; uint8_t v___x_1599_; lean_object* v_val_1601_; lean_object* v___x_1604_; 
v___x_1598_ = lean_unsigned_to_nat(0u);
v___x_1599_ = 0;
v___x_1604_ = lean_uv_tcp_getsockname(v_a_1583_);
if (lean_obj_tag(v___x_1604_) == 0)
{
lean_object* v_a_1605_; lean_object* v___x_1607_; 
v_a_1605_ = lean_ctor_get(v___x_1604_, 0);
lean_inc(v_a_1605_);
lean_dec_ref_known(v___x_1604_, 1);
if (v_isShared_1597_ == 0)
{
lean_ctor_set(v___x_1596_, 0, v_a_1605_);
v___x_1607_ = v___x_1596_;
goto v_reusejp_1606_;
}
else
{
lean_object* v_reuseFailAlloc_1608_; 
v_reuseFailAlloc_1608_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1608_, 0, v_a_1605_);
v___x_1607_ = v_reuseFailAlloc_1608_;
goto v_reusejp_1606_;
}
v_reusejp_1606_:
{
v_val_1601_ = v___x_1607_;
goto v___jp_1600_;
}
}
else
{
lean_object* v_a_1609_; lean_object* v___x_1611_; 
v_a_1609_ = lean_ctor_get(v___x_1604_, 0);
lean_inc(v_a_1609_);
lean_dec_ref_known(v___x_1604_, 1);
if (v_isShared_1597_ == 0)
{
lean_ctor_set_tag(v___x_1596_, 0);
lean_ctor_set(v___x_1596_, 0, v_a_1609_);
v___x_1611_ = v___x_1596_;
goto v_reusejp_1610_;
}
else
{
lean_object* v_reuseFailAlloc_1612_; 
v_reuseFailAlloc_1612_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1612_, 0, v_a_1609_);
v___x_1611_ = v_reuseFailAlloc_1612_;
goto v_reusejp_1610_;
}
v_reusejp_1610_:
{
v_val_1601_ = v___x_1611_;
goto v___jp_1600_;
}
}
v___jp_1600_:
{
lean_object* v___x_1602_; lean_object* v___x_1603_; 
v___x_1602_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1602_, 0, v_val_1601_);
v___x_1603_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1598_, v___x_1599_, v___x_1602_, v___f_1582_);
return v___x_1603_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__32___boxed(lean_object* v___f_1615_, lean_object* v_a_1616_, lean_object* v_x_1617_, lean_object* v___y_1618_){
_start:
{
lean_object* v_res_1619_; 
v_res_1619_ = l_Std_Http_Server_serve___redArg___lam__32(v___f_1615_, v_a_1616_, v_x_1617_);
lean_dec(v_a_1616_);
return v_res_1619_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__33(lean_object* v___f_1620_, lean_object* v_a_1621_, lean_object* v_x_1622_){
_start:
{
if (lean_obj_tag(v_x_1622_) == 0)
{
lean_object* v_a_1624_; lean_object* v___x_1626_; uint8_t v_isShared_1627_; uint8_t v_isSharedCheck_1632_; 
lean_dec_ref(v___f_1620_);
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
lean_object* v___x_1634_; uint8_t v_isShared_1635_; uint8_t v_isSharedCheck_1651_; 
v_isSharedCheck_1651_ = !lean_is_exclusive(v_x_1622_);
if (v_isSharedCheck_1651_ == 0)
{
lean_object* v_unused_1652_; 
v_unused_1652_ = lean_ctor_get(v_x_1622_, 0);
lean_dec(v_unused_1652_);
v___x_1634_ = v_x_1622_;
v_isShared_1635_ = v_isSharedCheck_1651_;
goto v_resetjp_1633_;
}
else
{
lean_dec(v_x_1622_);
v___x_1634_ = lean_box(0);
v_isShared_1635_ = v_isSharedCheck_1651_;
goto v_resetjp_1633_;
}
v_resetjp_1633_:
{
lean_object* v___x_1636_; uint8_t v___x_1637_; lean_object* v_val_1639_; lean_object* v___x_1642_; 
v___x_1636_ = lean_unsigned_to_nat(0u);
v___x_1637_ = 0;
v___x_1642_ = lean_uv_tcp_nodelay(v_a_1621_);
if (lean_obj_tag(v___x_1642_) == 0)
{
lean_object* v_a_1643_; lean_object* v___x_1645_; 
v_a_1643_ = lean_ctor_get(v___x_1642_, 0);
lean_inc(v_a_1643_);
lean_dec_ref_known(v___x_1642_, 1);
if (v_isShared_1635_ == 0)
{
lean_ctor_set(v___x_1634_, 0, v_a_1643_);
v___x_1645_ = v___x_1634_;
goto v_reusejp_1644_;
}
else
{
lean_object* v_reuseFailAlloc_1646_; 
v_reuseFailAlloc_1646_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1646_, 0, v_a_1643_);
v___x_1645_ = v_reuseFailAlloc_1646_;
goto v_reusejp_1644_;
}
v_reusejp_1644_:
{
v_val_1639_ = v___x_1645_;
goto v___jp_1638_;
}
}
else
{
lean_object* v_a_1647_; lean_object* v___x_1649_; 
v_a_1647_ = lean_ctor_get(v___x_1642_, 0);
lean_inc(v_a_1647_);
lean_dec_ref_known(v___x_1642_, 1);
if (v_isShared_1635_ == 0)
{
lean_ctor_set_tag(v___x_1634_, 0);
lean_ctor_set(v___x_1634_, 0, v_a_1647_);
v___x_1649_ = v___x_1634_;
goto v_reusejp_1648_;
}
else
{
lean_object* v_reuseFailAlloc_1650_; 
v_reuseFailAlloc_1650_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1650_, 0, v_a_1647_);
v___x_1649_ = v_reuseFailAlloc_1650_;
goto v_reusejp_1648_;
}
v_reusejp_1648_:
{
v_val_1639_ = v___x_1649_;
goto v___jp_1638_;
}
}
v___jp_1638_:
{
lean_object* v___x_1640_; lean_object* v___x_1641_; 
v___x_1640_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1640_, 0, v_val_1639_);
v___x_1641_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1636_, v___x_1637_, v___x_1640_, v___f_1620_);
return v___x_1641_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__33___boxed(lean_object* v___f_1653_, lean_object* v_a_1654_, lean_object* v_x_1655_, lean_object* v___y_1656_){
_start:
{
lean_object* v_res_1657_; 
v_res_1657_ = l_Std_Http_Server_serve___redArg___lam__33(v___f_1653_, v_a_1654_, v_x_1655_);
lean_dec(v_a_1654_);
return v_res_1657_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__34(lean_object* v___f_1658_, lean_object* v_a_1659_, uint32_t v_backlog_1660_, lean_object* v_x_1661_){
_start:
{
if (lean_obj_tag(v_x_1661_) == 0)
{
lean_object* v_a_1663_; lean_object* v___x_1665_; uint8_t v_isShared_1666_; uint8_t v_isSharedCheck_1671_; 
lean_dec_ref(v___f_1658_);
v_a_1663_ = lean_ctor_get(v_x_1661_, 0);
v_isSharedCheck_1671_ = !lean_is_exclusive(v_x_1661_);
if (v_isSharedCheck_1671_ == 0)
{
v___x_1665_ = v_x_1661_;
v_isShared_1666_ = v_isSharedCheck_1671_;
goto v_resetjp_1664_;
}
else
{
lean_inc(v_a_1663_);
lean_dec(v_x_1661_);
v___x_1665_ = lean_box(0);
v_isShared_1666_ = v_isSharedCheck_1671_;
goto v_resetjp_1664_;
}
v_resetjp_1664_:
{
lean_object* v___x_1668_; 
if (v_isShared_1666_ == 0)
{
v___x_1668_ = v___x_1665_;
goto v_reusejp_1667_;
}
else
{
lean_object* v_reuseFailAlloc_1670_; 
v_reuseFailAlloc_1670_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1670_, 0, v_a_1663_);
v___x_1668_ = v_reuseFailAlloc_1670_;
goto v_reusejp_1667_;
}
v_reusejp_1667_:
{
lean_object* v___x_1669_; 
v___x_1669_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1669_, 0, v___x_1668_);
return v___x_1669_;
}
}
}
else
{
lean_object* v___x_1673_; uint8_t v_isShared_1674_; uint8_t v_isSharedCheck_1690_; 
v_isSharedCheck_1690_ = !lean_is_exclusive(v_x_1661_);
if (v_isSharedCheck_1690_ == 0)
{
lean_object* v_unused_1691_; 
v_unused_1691_ = lean_ctor_get(v_x_1661_, 0);
lean_dec(v_unused_1691_);
v___x_1673_ = v_x_1661_;
v_isShared_1674_ = v_isSharedCheck_1690_;
goto v_resetjp_1672_;
}
else
{
lean_dec(v_x_1661_);
v___x_1673_ = lean_box(0);
v_isShared_1674_ = v_isSharedCheck_1690_;
goto v_resetjp_1672_;
}
v_resetjp_1672_:
{
lean_object* v___x_1675_; uint8_t v___x_1676_; lean_object* v_val_1678_; lean_object* v___x_1681_; 
v___x_1675_ = lean_unsigned_to_nat(0u);
v___x_1676_ = 0;
v___x_1681_ = lean_uv_tcp_listen(v_a_1659_, v_backlog_1660_);
if (lean_obj_tag(v___x_1681_) == 0)
{
lean_object* v_a_1682_; lean_object* v___x_1684_; 
v_a_1682_ = lean_ctor_get(v___x_1681_, 0);
lean_inc(v_a_1682_);
lean_dec_ref_known(v___x_1681_, 1);
if (v_isShared_1674_ == 0)
{
lean_ctor_set(v___x_1673_, 0, v_a_1682_);
v___x_1684_ = v___x_1673_;
goto v_reusejp_1683_;
}
else
{
lean_object* v_reuseFailAlloc_1685_; 
v_reuseFailAlloc_1685_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1685_, 0, v_a_1682_);
v___x_1684_ = v_reuseFailAlloc_1685_;
goto v_reusejp_1683_;
}
v_reusejp_1683_:
{
v_val_1678_ = v___x_1684_;
goto v___jp_1677_;
}
}
else
{
lean_object* v_a_1686_; lean_object* v___x_1688_; 
v_a_1686_ = lean_ctor_get(v___x_1681_, 0);
lean_inc(v_a_1686_);
lean_dec_ref_known(v___x_1681_, 1);
if (v_isShared_1674_ == 0)
{
lean_ctor_set_tag(v___x_1673_, 0);
lean_ctor_set(v___x_1673_, 0, v_a_1686_);
v___x_1688_ = v___x_1673_;
goto v_reusejp_1687_;
}
else
{
lean_object* v_reuseFailAlloc_1689_; 
v_reuseFailAlloc_1689_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1689_, 0, v_a_1686_);
v___x_1688_ = v_reuseFailAlloc_1689_;
goto v_reusejp_1687_;
}
v_reusejp_1687_:
{
v_val_1678_ = v___x_1688_;
goto v___jp_1677_;
}
}
v___jp_1677_:
{
lean_object* v___x_1679_; lean_object* v___x_1680_; 
v___x_1679_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1679_, 0, v_val_1678_);
v___x_1680_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1675_, v___x_1676_, v___x_1679_, v___f_1658_);
return v___x_1680_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__34___boxed(lean_object* v___f_1692_, lean_object* v_a_1693_, lean_object* v_backlog_1694_, lean_object* v_x_1695_, lean_object* v___y_1696_){
_start:
{
uint32_t v_backlog_boxed_1697_; lean_object* v_res_1698_; 
v_backlog_boxed_1697_ = lean_unbox_uint32(v_backlog_1694_);
lean_dec(v_backlog_1694_);
v_res_1698_ = l_Std_Http_Server_serve___redArg___lam__34(v___f_1692_, v_a_1693_, v_backlog_boxed_1697_, v_x_1695_);
lean_dec(v_a_1693_);
return v_res_1698_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__35(lean_object* v___f_1699_, lean_object* v___f_1700_, lean_object* v___x_1701_, lean_object* v_inst_1702_, lean_object* v_handler_1703_, lean_object* v_config_1704_, lean_object* v___f_1705_, lean_object* v___f_1706_, lean_object* v___x_1707_, lean_object* v___f_1708_, lean_object* v___f_1709_, lean_object* v___f_1710_, lean_object* v___f_1711_, lean_object* v___f_1712_, uint32_t v_backlog_1713_, lean_object* v_addr_1714_, lean_object* v_x_1715_){
_start:
{
if (lean_obj_tag(v_x_1715_) == 0)
{
lean_object* v_a_1717_; lean_object* v___x_1719_; uint8_t v_isShared_1720_; uint8_t v_isSharedCheck_1725_; 
lean_dec_ref(v___f_1712_);
lean_dec_ref(v___f_1711_);
lean_dec_ref(v___f_1710_);
lean_dec_ref(v___f_1709_);
lean_dec_ref(v___f_1708_);
lean_dec(v___x_1707_);
lean_dec_ref(v___f_1706_);
lean_dec_ref(v___f_1705_);
lean_dec_ref(v_config_1704_);
lean_dec(v_handler_1703_);
lean_dec_ref(v_inst_1702_);
lean_dec_ref(v___x_1701_);
lean_dec_ref(v___f_1700_);
lean_dec_ref(v___f_1699_);
v_a_1717_ = lean_ctor_get(v_x_1715_, 0);
v_isSharedCheck_1725_ = !lean_is_exclusive(v_x_1715_);
if (v_isSharedCheck_1725_ == 0)
{
v___x_1719_ = v_x_1715_;
v_isShared_1720_ = v_isSharedCheck_1725_;
goto v_resetjp_1718_;
}
else
{
lean_inc(v_a_1717_);
lean_dec(v_x_1715_);
v___x_1719_ = lean_box(0);
v_isShared_1720_ = v_isSharedCheck_1725_;
goto v_resetjp_1718_;
}
v_resetjp_1718_:
{
lean_object* v___x_1722_; 
if (v_isShared_1720_ == 0)
{
v___x_1722_ = v___x_1719_;
goto v_reusejp_1721_;
}
else
{
lean_object* v_reuseFailAlloc_1724_; 
v_reuseFailAlloc_1724_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1724_, 0, v_a_1717_);
v___x_1722_ = v_reuseFailAlloc_1724_;
goto v_reusejp_1721_;
}
v_reusejp_1721_:
{
lean_object* v___x_1723_; 
v___x_1723_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1723_, 0, v___x_1722_);
return v___x_1723_;
}
}
}
else
{
lean_object* v_a_1726_; lean_object* v___x_1728_; uint8_t v_isShared_1729_; uint8_t v_isSharedCheck_1751_; 
v_a_1726_ = lean_ctor_get(v_x_1715_, 0);
v_isSharedCheck_1751_ = !lean_is_exclusive(v_x_1715_);
if (v_isSharedCheck_1751_ == 0)
{
v___x_1728_ = v_x_1715_;
v_isShared_1729_ = v_isSharedCheck_1751_;
goto v_resetjp_1727_;
}
else
{
lean_inc(v_a_1726_);
lean_dec(v_x_1715_);
v___x_1728_ = lean_box(0);
v_isShared_1729_ = v_isSharedCheck_1751_;
goto v_resetjp_1727_;
}
v_resetjp_1727_:
{
lean_object* v___f_1730_; lean_object* v___f_1731_; lean_object* v___f_1732_; lean_object* v___f_1733_; lean_object* v___x_1734_; lean_object* v___f_1735_; lean_object* v___x_1736_; uint8_t v___x_1737_; lean_object* v_val_1739_; lean_object* v___x_1742_; 
lean_inc_n(v_a_1726_, 4);
lean_inc_ref(v_config_1704_);
v___f_1730_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__30___boxed), 17, 15);
lean_closure_set(v___f_1730_, 0, v___f_1699_);
lean_closure_set(v___f_1730_, 1, v___f_1700_);
lean_closure_set(v___f_1730_, 2, v___x_1701_);
lean_closure_set(v___f_1730_, 3, v_inst_1702_);
lean_closure_set(v___f_1730_, 4, v_handler_1703_);
lean_closure_set(v___f_1730_, 5, v_config_1704_);
lean_closure_set(v___f_1730_, 6, v___f_1705_);
lean_closure_set(v___f_1730_, 7, v___f_1706_);
lean_closure_set(v___f_1730_, 8, v___x_1707_);
lean_closure_set(v___f_1730_, 9, v_a_1726_);
lean_closure_set(v___f_1730_, 10, v___f_1708_);
lean_closure_set(v___f_1730_, 11, v___f_1709_);
lean_closure_set(v___f_1730_, 12, v___f_1710_);
lean_closure_set(v___f_1730_, 13, v___f_1711_);
lean_closure_set(v___f_1730_, 14, v___f_1712_);
v___f_1731_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__31___boxed), 4, 2);
lean_closure_set(v___f_1731_, 0, v___f_1730_);
lean_closure_set(v___f_1731_, 1, v_config_1704_);
v___f_1732_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__32___boxed), 4, 2);
lean_closure_set(v___f_1732_, 0, v___f_1731_);
lean_closure_set(v___f_1732_, 1, v_a_1726_);
v___f_1733_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__33___boxed), 4, 2);
lean_closure_set(v___f_1733_, 0, v___f_1732_);
lean_closure_set(v___f_1733_, 1, v_a_1726_);
v___x_1734_ = lean_box_uint32(v_backlog_1713_);
v___f_1735_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__34___boxed), 5, 3);
lean_closure_set(v___f_1735_, 0, v___f_1733_);
lean_closure_set(v___f_1735_, 1, v_a_1726_);
lean_closure_set(v___f_1735_, 2, v___x_1734_);
v___x_1736_ = lean_unsigned_to_nat(0u);
v___x_1737_ = 0;
v___x_1742_ = lean_uv_tcp_bind(v_a_1726_, v_addr_1714_);
lean_dec(v_a_1726_);
if (lean_obj_tag(v___x_1742_) == 0)
{
lean_object* v_a_1743_; lean_object* v___x_1745_; 
v_a_1743_ = lean_ctor_get(v___x_1742_, 0);
lean_inc(v_a_1743_);
lean_dec_ref_known(v___x_1742_, 1);
if (v_isShared_1729_ == 0)
{
lean_ctor_set(v___x_1728_, 0, v_a_1743_);
v___x_1745_ = v___x_1728_;
goto v_reusejp_1744_;
}
else
{
lean_object* v_reuseFailAlloc_1746_; 
v_reuseFailAlloc_1746_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1746_, 0, v_a_1743_);
v___x_1745_ = v_reuseFailAlloc_1746_;
goto v_reusejp_1744_;
}
v_reusejp_1744_:
{
v_val_1739_ = v___x_1745_;
goto v___jp_1738_;
}
}
else
{
lean_object* v_a_1747_; lean_object* v___x_1749_; 
v_a_1747_ = lean_ctor_get(v___x_1742_, 0);
lean_inc(v_a_1747_);
lean_dec_ref_known(v___x_1742_, 1);
if (v_isShared_1729_ == 0)
{
lean_ctor_set_tag(v___x_1728_, 0);
lean_ctor_set(v___x_1728_, 0, v_a_1747_);
v___x_1749_ = v___x_1728_;
goto v_reusejp_1748_;
}
else
{
lean_object* v_reuseFailAlloc_1750_; 
v_reuseFailAlloc_1750_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1750_, 0, v_a_1747_);
v___x_1749_ = v_reuseFailAlloc_1750_;
goto v_reusejp_1748_;
}
v_reusejp_1748_:
{
v_val_1739_ = v___x_1749_;
goto v___jp_1738_;
}
}
v___jp_1738_:
{
lean_object* v___x_1740_; lean_object* v___x_1741_; 
v___x_1740_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1740_, 0, v_val_1739_);
v___x_1741_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1736_, v___x_1737_, v___x_1740_, v___f_1735_);
return v___x_1741_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__35___boxed(lean_object** _args){
lean_object* v___f_1752_ = _args[0];
lean_object* v___f_1753_ = _args[1];
lean_object* v___x_1754_ = _args[2];
lean_object* v_inst_1755_ = _args[3];
lean_object* v_handler_1756_ = _args[4];
lean_object* v_config_1757_ = _args[5];
lean_object* v___f_1758_ = _args[6];
lean_object* v___f_1759_ = _args[7];
lean_object* v___x_1760_ = _args[8];
lean_object* v___f_1761_ = _args[9];
lean_object* v___f_1762_ = _args[10];
lean_object* v___f_1763_ = _args[11];
lean_object* v___f_1764_ = _args[12];
lean_object* v___f_1765_ = _args[13];
lean_object* v_backlog_1766_ = _args[14];
lean_object* v_addr_1767_ = _args[15];
lean_object* v_x_1768_ = _args[16];
lean_object* v___y_1769_ = _args[17];
_start:
{
uint32_t v_backlog_boxed_1770_; lean_object* v_res_1771_; 
v_backlog_boxed_1770_ = lean_unbox_uint32(v_backlog_1766_);
lean_dec(v_backlog_1766_);
v_res_1771_ = l_Std_Http_Server_serve___redArg___lam__35(v___f_1752_, v___f_1753_, v___x_1754_, v_inst_1755_, v_handler_1756_, v_config_1757_, v___f_1758_, v___f_1759_, v___x_1760_, v___f_1761_, v___f_1762_, v___f_1763_, v___f_1764_, v___f_1765_, v_backlog_boxed_1770_, v_addr_1767_, v_x_1768_);
lean_dec_ref(v_addr_1767_);
return v_res_1771_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg(lean_object* v_inst_1778_, lean_object* v_addr_1779_, lean_object* v_handler_1780_, lean_object* v_config_1781_, uint32_t v_backlog_1782_){
_start:
{
lean_object* v___f_1784_; lean_object* v___f_1785_; lean_object* v___f_1786_; lean_object* v___f_1787_; lean_object* v___f_1788_; lean_object* v___f_1789_; lean_object* v___f_1790_; lean_object* v___f_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___f_1795_; lean_object* v___x_1796_; uint8_t v___x_1797_; lean_object* v_val_1799_; lean_object* v___x_1802_; 
v___f_1784_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___closed__0));
v___f_1785_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___closed__1));
v___f_1786_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___closed__2));
v___f_1787_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___closed__3));
v___f_1788_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__2));
v___f_1789_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__0));
v___f_1790_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___closed__4));
v___f_1791_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___closed__5));
v___x_1792_ = l_Std_Http_instTransportClient;
v___x_1793_ = l_Std_Http_Server_instImpl_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8_;
v___x_1794_ = lean_box_uint32(v_backlog_1782_);
v___f_1795_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__35___boxed), 18, 16);
lean_closure_set(v___f_1795_, 0, v___f_1788_);
lean_closure_set(v___f_1795_, 1, v___f_1787_);
lean_closure_set(v___f_1795_, 2, v___x_1792_);
lean_closure_set(v___f_1795_, 3, v_inst_1778_);
lean_closure_set(v___f_1795_, 4, v_handler_1780_);
lean_closure_set(v___f_1795_, 5, v_config_1781_);
lean_closure_set(v___f_1795_, 6, v___f_1789_);
lean_closure_set(v___f_1795_, 7, v___f_1787_);
lean_closure_set(v___f_1795_, 8, v___x_1793_);
lean_closure_set(v___f_1795_, 9, v___f_1785_);
lean_closure_set(v___f_1795_, 10, v___f_1786_);
lean_closure_set(v___f_1795_, 11, v___f_1790_);
lean_closure_set(v___f_1795_, 12, v___f_1784_);
lean_closure_set(v___f_1795_, 13, v___f_1791_);
lean_closure_set(v___f_1795_, 14, v___x_1794_);
lean_closure_set(v___f_1795_, 15, v_addr_1779_);
v___x_1796_ = lean_unsigned_to_nat(0u);
v___x_1797_ = 0;
v___x_1802_ = lean_uv_tcp_new();
if (lean_obj_tag(v___x_1802_) == 0)
{
lean_object* v_a_1803_; lean_object* v___x_1805_; uint8_t v_isShared_1806_; uint8_t v_isSharedCheck_1810_; 
v_a_1803_ = lean_ctor_get(v___x_1802_, 0);
v_isSharedCheck_1810_ = !lean_is_exclusive(v___x_1802_);
if (v_isSharedCheck_1810_ == 0)
{
v___x_1805_ = v___x_1802_;
v_isShared_1806_ = v_isSharedCheck_1810_;
goto v_resetjp_1804_;
}
else
{
lean_inc(v_a_1803_);
lean_dec(v___x_1802_);
v___x_1805_ = lean_box(0);
v_isShared_1806_ = v_isSharedCheck_1810_;
goto v_resetjp_1804_;
}
v_resetjp_1804_:
{
lean_object* v___x_1808_; 
if (v_isShared_1806_ == 0)
{
lean_ctor_set_tag(v___x_1805_, 1);
v___x_1808_ = v___x_1805_;
goto v_reusejp_1807_;
}
else
{
lean_object* v_reuseFailAlloc_1809_; 
v_reuseFailAlloc_1809_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1809_, 0, v_a_1803_);
v___x_1808_ = v_reuseFailAlloc_1809_;
goto v_reusejp_1807_;
}
v_reusejp_1807_:
{
v_val_1799_ = v___x_1808_;
goto v___jp_1798_;
}
}
}
else
{
lean_object* v_a_1811_; lean_object* v___x_1813_; uint8_t v_isShared_1814_; uint8_t v_isSharedCheck_1818_; 
v_a_1811_ = lean_ctor_get(v___x_1802_, 0);
v_isSharedCheck_1818_ = !lean_is_exclusive(v___x_1802_);
if (v_isSharedCheck_1818_ == 0)
{
v___x_1813_ = v___x_1802_;
v_isShared_1814_ = v_isSharedCheck_1818_;
goto v_resetjp_1812_;
}
else
{
lean_inc(v_a_1811_);
lean_dec(v___x_1802_);
v___x_1813_ = lean_box(0);
v_isShared_1814_ = v_isSharedCheck_1818_;
goto v_resetjp_1812_;
}
v_resetjp_1812_:
{
lean_object* v___x_1816_; 
if (v_isShared_1814_ == 0)
{
lean_ctor_set_tag(v___x_1813_, 0);
v___x_1816_ = v___x_1813_;
goto v_reusejp_1815_;
}
else
{
lean_object* v_reuseFailAlloc_1817_; 
v_reuseFailAlloc_1817_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1817_, 0, v_a_1811_);
v___x_1816_ = v_reuseFailAlloc_1817_;
goto v_reusejp_1815_;
}
v_reusejp_1815_:
{
v_val_1799_ = v___x_1816_;
goto v___jp_1798_;
}
}
}
v___jp_1798_:
{
lean_object* v___x_1800_; lean_object* v___x_1801_; 
v___x_1800_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1800_, 0, v_val_1799_);
v___x_1801_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1796_, v___x_1797_, v___x_1800_, v___f_1795_);
return v___x_1801_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___boxed(lean_object* v_inst_1819_, lean_object* v_addr_1820_, lean_object* v_handler_1821_, lean_object* v_config_1822_, lean_object* v_backlog_1823_, lean_object* v_a_1824_){
_start:
{
uint32_t v_backlog_boxed_1825_; lean_object* v_res_1826_; 
v_backlog_boxed_1825_ = lean_unbox_uint32(v_backlog_1823_);
lean_dec(v_backlog_1823_);
v_res_1826_ = l_Std_Http_Server_serve___redArg(v_inst_1819_, v_addr_1820_, v_handler_1821_, v_config_1822_, v_backlog_boxed_1825_);
return v_res_1826_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve(lean_object* v_00_u03c3_1827_, lean_object* v_inst_1828_, lean_object* v_addr_1829_, lean_object* v_handler_1830_, lean_object* v_config_1831_, uint32_t v_backlog_1832_){
_start:
{
lean_object* v___x_1834_; 
v___x_1834_ = l_Std_Http_Server_serve___redArg(v_inst_1828_, v_addr_1829_, v_handler_1830_, v_config_1831_, v_backlog_1832_);
return v___x_1834_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___boxed(lean_object* v_00_u03c3_1835_, lean_object* v_inst_1836_, lean_object* v_addr_1837_, lean_object* v_handler_1838_, lean_object* v_config_1839_, lean_object* v_backlog_1840_, lean_object* v_a_1841_){
_start:
{
uint32_t v_backlog_boxed_1842_; lean_object* v_res_1843_; 
v_backlog_boxed_1842_ = lean_unbox_uint32(v_backlog_1840_);
lean_dec(v_backlog_1840_);
v_res_1843_ = l_Std_Http_Server_serve(v_00_u03c3_1835_, v_inst_1836_, v_addr_1837_, v_handler_1838_, v_config_1839_, v_backlog_boxed_1842_);
return v_res_1843_;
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
