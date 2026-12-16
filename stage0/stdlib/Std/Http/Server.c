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
lean_object* l_Std_CancellationContext_cancel(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__0(lean_object* v_a_447_){
_start:
{
lean_object* v___x_448_; 
v___x_448_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_448_, 0, v_a_447_);
return v___x_448_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__1(lean_object* v_x_449_){
_start:
{
lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; 
v___x_451_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_451_, 0, v_x_449_);
v___x_452_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_452_, 0, v___x_451_);
v___x_453_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_453_, 0, v___x_452_);
return v___x_453_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__1___boxed(lean_object* v_x_454_, lean_object* v___y_455_){
_start:
{
lean_object* v_res_456_; 
v_res_456_ = l_Std_Http_Server_serve___redArg___lam__1(v_x_454_);
return v_res_456_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__2(lean_object* v_x_461_){
_start:
{
lean_object* v___x_463_; 
v___x_463_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___lam__2___closed__1));
return v___x_463_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__2___boxed(lean_object* v_x_464_, lean_object* v___y_465_){
_start:
{
lean_object* v_res_466_; 
v_res_466_ = l_Std_Http_Server_serve___redArg___lam__2(v_x_464_);
return v_res_466_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__3(lean_object* v_x_467_){
_start:
{
lean_object* v_fst_468_; 
v_fst_468_ = lean_ctor_get(v_x_467_, 0);
lean_inc(v_fst_468_);
return v_fst_468_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__3___boxed(lean_object* v_x_469_){
_start:
{
lean_object* v_res_470_; 
v_res_470_ = l_Std_Http_Server_serve___redArg___lam__3(v_x_469_);
lean_dec_ref(v_x_469_);
return v_res_470_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__7(lean_object* v_x_471_){
_start:
{
if (lean_obj_tag(v_x_471_) == 0)
{
lean_object* v_a_473_; lean_object* v___x_475_; uint8_t v_isShared_476_; uint8_t v_isSharedCheck_481_; 
v_a_473_ = lean_ctor_get(v_x_471_, 0);
v_isSharedCheck_481_ = !lean_is_exclusive(v_x_471_);
if (v_isSharedCheck_481_ == 0)
{
v___x_475_ = v_x_471_;
v_isShared_476_ = v_isSharedCheck_481_;
goto v_resetjp_474_;
}
else
{
lean_inc(v_a_473_);
lean_dec(v_x_471_);
v___x_475_ = lean_box(0);
v_isShared_476_ = v_isSharedCheck_481_;
goto v_resetjp_474_;
}
v_resetjp_474_:
{
lean_object* v___x_478_; 
if (v_isShared_476_ == 0)
{
v___x_478_ = v___x_475_;
goto v_reusejp_477_;
}
else
{
lean_object* v_reuseFailAlloc_480_; 
v_reuseFailAlloc_480_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_480_, 0, v_a_473_);
v___x_478_ = v_reuseFailAlloc_480_;
goto v_reusejp_477_;
}
v_reusejp_477_:
{
lean_object* v___x_479_; 
v___x_479_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_479_, 0, v___x_478_);
return v___x_479_;
}
}
}
else
{
lean_object* v_a_482_; lean_object* v___x_484_; uint8_t v_isShared_485_; uint8_t v_isSharedCheck_492_; 
v_a_482_ = lean_ctor_get(v_x_471_, 0);
v_isSharedCheck_492_ = !lean_is_exclusive(v_x_471_);
if (v_isSharedCheck_492_ == 0)
{
v___x_484_ = v_x_471_;
v_isShared_485_ = v_isSharedCheck_492_;
goto v_resetjp_483_;
}
else
{
lean_inc(v_a_482_);
lean_dec(v_x_471_);
v___x_484_ = lean_box(0);
v_isShared_485_ = v_isSharedCheck_492_;
goto v_resetjp_483_;
}
v_resetjp_483_:
{
lean_object* v_token_486_; lean_object* v___x_487_; lean_object* v___x_489_; 
v_token_486_ = lean_ctor_get(v_a_482_, 1);
lean_inc_ref(v_token_486_);
lean_dec(v_a_482_);
v___x_487_ = l_Std_CancellationToken_selector(v_token_486_);
if (v_isShared_485_ == 0)
{
lean_ctor_set(v___x_484_, 0, v___x_487_);
v___x_489_ = v___x_484_;
goto v_reusejp_488_;
}
else
{
lean_object* v_reuseFailAlloc_491_; 
v_reuseFailAlloc_491_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_491_, 0, v___x_487_);
v___x_489_ = v_reuseFailAlloc_491_;
goto v_reusejp_488_;
}
v_reusejp_488_:
{
lean_object* v___x_490_; 
v___x_490_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_490_, 0, v___x_489_);
return v___x_490_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__7___boxed(lean_object* v_x_493_, lean_object* v___y_494_){
_start:
{
lean_object* v_res_495_; 
v_res_495_ = l_Std_Http_Server_serve___redArg___lam__7(v_x_493_);
return v_res_495_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__4(lean_object* v_x_496_){
_start:
{
if (lean_obj_tag(v_x_496_) == 0)
{
lean_object* v___x_498_; 
v___x_498_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_498_, 0, v_x_496_);
return v___x_498_;
}
else
{
lean_object* v___x_499_; 
lean_dec_ref_known(v_x_496_, 1);
v___x_499_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__0___closed__1));
return v___x_499_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__4___boxed(lean_object* v_x_500_, lean_object* v___y_501_){
_start:
{
lean_object* v_res_502_; 
v_res_502_ = l_Std_Http_Server_serve___redArg___lam__4(v_x_500_);
return v_res_502_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__5(lean_object* v_x_503_, lean_object* v_x_504_){
_start:
{
if (lean_obj_tag(v_x_504_) == 0)
{
lean_object* v_a_506_; lean_object* v___x_508_; uint8_t v_isShared_509_; uint8_t v_isSharedCheck_514_; 
lean_dec_ref(v_x_503_);
v_a_506_ = lean_ctor_get(v_x_504_, 0);
v_isSharedCheck_514_ = !lean_is_exclusive(v_x_504_);
if (v_isSharedCheck_514_ == 0)
{
v___x_508_ = v_x_504_;
v_isShared_509_ = v_isSharedCheck_514_;
goto v_resetjp_507_;
}
else
{
lean_inc(v_a_506_);
lean_dec(v_x_504_);
v___x_508_ = lean_box(0);
v_isShared_509_ = v_isSharedCheck_514_;
goto v_resetjp_507_;
}
v_resetjp_507_:
{
lean_object* v___x_511_; 
if (v_isShared_509_ == 0)
{
v___x_511_ = v___x_508_;
goto v_reusejp_510_;
}
else
{
lean_object* v_reuseFailAlloc_513_; 
v_reuseFailAlloc_513_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_513_, 0, v_a_506_);
v___x_511_ = v_reuseFailAlloc_513_;
goto v_reusejp_510_;
}
v_reusejp_510_:
{
lean_object* v___x_512_; 
v___x_512_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_512_, 0, v___x_511_);
return v___x_512_;
}
}
}
else
{
lean_object* v___x_515_; 
lean_dec_ref_known(v_x_504_, 1);
v___x_515_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_515_, 0, v_x_503_);
return v___x_515_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__5___boxed(lean_object* v_x_516_, lean_object* v_x_517_, lean_object* v___y_518_){
_start:
{
lean_object* v_res_519_; 
v_res_519_ = l_Std_Http_Server_serve___redArg___lam__5(v_x_516_, v_x_517_);
return v_res_519_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__10(lean_object* v___x_520_, lean_object* v_x_521_){
_start:
{
lean_object* v___x_522_; lean_object* v___x_523_; 
v___x_522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_522_, 0, v___x_520_);
lean_ctor_set(v___x_522_, 1, v___x_520_);
v___x_523_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_523_, 0, v___x_522_);
return v___x_523_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__6(lean_object* v___x_524_, lean_object* v_____r_525_, lean_object* v___y_526_){
_start:
{
lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; 
v___x_528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_528_, 0, v___x_524_);
v___x_529_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_529_, 0, v___x_528_);
v___x_530_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_530_, 0, v___x_529_);
return v___x_530_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__6___boxed(lean_object* v___x_531_, lean_object* v_____r_532_, lean_object* v___y_533_, lean_object* v___y_534_){
_start:
{
lean_object* v_res_535_; 
v_res_535_ = l_Std_Http_Server_serve___redArg___lam__6(v___x_531_, v_____r_532_, v___y_533_);
lean_dec_ref(v___y_533_);
return v_res_535_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__8(lean_object* v___x_536_, lean_object* v_x_537_){
_start:
{
if (lean_obj_tag(v_x_537_) == 0)
{
lean_object* v_a_539_; lean_object* v___x_541_; uint8_t v_isShared_542_; uint8_t v_isSharedCheck_547_; 
v_a_539_ = lean_ctor_get(v_x_537_, 0);
v_isSharedCheck_547_ = !lean_is_exclusive(v_x_537_);
if (v_isSharedCheck_547_ == 0)
{
v___x_541_ = v_x_537_;
v_isShared_542_ = v_isSharedCheck_547_;
goto v_resetjp_540_;
}
else
{
lean_inc(v_a_539_);
lean_dec(v_x_537_);
v___x_541_ = lean_box(0);
v_isShared_542_ = v_isSharedCheck_547_;
goto v_resetjp_540_;
}
v_resetjp_540_:
{
lean_object* v___x_544_; 
if (v_isShared_542_ == 0)
{
v___x_544_ = v___x_541_;
goto v_reusejp_543_;
}
else
{
lean_object* v_reuseFailAlloc_546_; 
v_reuseFailAlloc_546_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_546_, 0, v_a_539_);
v___x_544_ = v_reuseFailAlloc_546_;
goto v_reusejp_543_;
}
v_reusejp_543_:
{
lean_object* v___x_545_; 
v___x_545_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_545_, 0, v___x_544_);
return v___x_545_;
}
}
}
else
{
lean_object* v___x_549_; uint8_t v_isShared_550_; uint8_t v_isSharedCheck_556_; 
v_isSharedCheck_556_ = !lean_is_exclusive(v_x_537_);
if (v_isSharedCheck_556_ == 0)
{
lean_object* v_unused_557_; 
v_unused_557_ = lean_ctor_get(v_x_537_, 0);
lean_dec(v_unused_557_);
v___x_549_ = v_x_537_;
v_isShared_550_ = v_isSharedCheck_556_;
goto v_resetjp_548_;
}
else
{
lean_dec(v_x_537_);
v___x_549_ = lean_box(0);
v_isShared_550_ = v_isSharedCheck_556_;
goto v_resetjp_548_;
}
v_resetjp_548_:
{
lean_object* v___x_551_; lean_object* v___x_553_; 
v___x_551_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_551_, 0, v___x_536_);
if (v_isShared_550_ == 0)
{
lean_ctor_set(v___x_549_, 0, v___x_551_);
v___x_553_ = v___x_549_;
goto v_reusejp_552_;
}
else
{
lean_object* v_reuseFailAlloc_555_; 
v_reuseFailAlloc_555_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_555_, 0, v___x_551_);
v___x_553_ = v_reuseFailAlloc_555_;
goto v_reusejp_552_;
}
v_reusejp_552_:
{
lean_object* v___x_554_; 
v___x_554_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_554_, 0, v___x_553_);
return v___x_554_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__8___boxed(lean_object* v___x_558_, lean_object* v_x_559_, lean_object* v___y_560_){
_start:
{
lean_object* v_res_561_; 
v_res_561_ = l_Std_Http_Server_serve___redArg___lam__8(v___x_558_, v_x_559_);
return v_res_561_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__9(lean_object* v___f_562_, lean_object* v___y_563_, lean_object* v_x_564_){
_start:
{
if (lean_obj_tag(v_x_564_) == 0)
{
lean_object* v_a_566_; lean_object* v___x_568_; uint8_t v_isShared_569_; uint8_t v_isSharedCheck_574_; 
lean_dec_ref(v___f_562_);
v_a_566_ = lean_ctor_get(v_x_564_, 0);
v_isSharedCheck_574_ = !lean_is_exclusive(v_x_564_);
if (v_isSharedCheck_574_ == 0)
{
v___x_568_ = v_x_564_;
v_isShared_569_ = v_isSharedCheck_574_;
goto v_resetjp_567_;
}
else
{
lean_inc(v_a_566_);
lean_dec(v_x_564_);
v___x_568_ = lean_box(0);
v_isShared_569_ = v_isSharedCheck_574_;
goto v_resetjp_567_;
}
v_resetjp_567_:
{
lean_object* v___x_571_; 
if (v_isShared_569_ == 0)
{
v___x_571_ = v___x_568_;
goto v_reusejp_570_;
}
else
{
lean_object* v_reuseFailAlloc_573_; 
v_reuseFailAlloc_573_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_573_, 0, v_a_566_);
v___x_571_ = v_reuseFailAlloc_573_;
goto v_reusejp_570_;
}
v_reusejp_570_:
{
lean_object* v___x_572_; 
v___x_572_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_572_, 0, v___x_571_);
return v___x_572_;
}
}
}
else
{
lean_object* v_a_575_; lean_object* v___x_576_; 
v_a_575_ = lean_ctor_get(v_x_564_, 0);
lean_inc(v_a_575_);
lean_dec_ref_known(v_x_564_, 1);
lean_inc_ref(v___y_563_);
v___x_576_ = lean_apply_3(v___f_562_, v_a_575_, v___y_563_, lean_box(0));
return v___x_576_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__9___boxed(lean_object* v___f_577_, lean_object* v___y_578_, lean_object* v_x_579_, lean_object* v___y_580_){
_start:
{
lean_object* v_res_581_; 
v_res_581_ = l_Std_Http_Server_serve___redArg___lam__9(v___f_577_, v___y_578_, v_x_579_);
lean_dec_ref(v___y_578_);
return v_res_581_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__12(lean_object* v___f_582_, lean_object* v_a_583_, lean_object* v_x_584_){
_start:
{
if (lean_obj_tag(v_x_584_) == 0)
{
lean_object* v___x_586_; 
lean_dec_ref(v_a_583_);
lean_dec_ref(v___f_582_);
v___x_586_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_586_, 0, v_x_584_);
return v___x_586_;
}
else
{
lean_object* v_a_587_; lean_object* v___x_588_; 
v_a_587_ = lean_ctor_get(v_x_584_, 0);
lean_inc(v_a_587_);
lean_dec_ref_known(v_x_584_, 1);
v___x_588_ = lean_apply_3(v___f_582_, v_a_587_, v_a_583_, lean_box(0));
return v___x_588_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__12___boxed(lean_object* v___f_589_, lean_object* v_a_590_, lean_object* v_x_591_, lean_object* v___y_592_){
_start:
{
lean_object* v_res_593_; 
v_res_593_ = l_Std_Http_Server_serve___redArg___lam__12(v___f_589_, v_a_590_, v_x_591_);
return v_res_593_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__11(uint8_t v_permitAcquired_594_, lean_object* v___f_595_, lean_object* v___x_596_, lean_object* v_a_597_, lean_object* v_connectionLimit_598_, lean_object* v___x_599_, uint8_t v___x_600_, lean_object* v___f_601_, lean_object* v_opt_602_){
_start:
{
if (v_permitAcquired_594_ == 0)
{
lean_object* v___x_604_; 
lean_dec_ref(v___f_601_);
lean_dec(v___x_599_);
lean_dec(v_connectionLimit_598_);
v___x_604_ = lean_apply_3(v___f_595_, v___x_596_, v_a_597_, lean_box(0));
return v___x_604_;
}
else
{
if (lean_obj_tag(v_connectionLimit_598_) == 1)
{
lean_object* v_val_605_; lean_object* v___x_607_; uint8_t v_isShared_608_; uint8_t v_isSharedCheck_615_; 
lean_dec_ref(v_a_597_);
lean_dec_ref(v___f_595_);
v_val_605_ = lean_ctor_get(v_connectionLimit_598_, 0);
v_isSharedCheck_615_ = !lean_is_exclusive(v_connectionLimit_598_);
if (v_isSharedCheck_615_ == 0)
{
v___x_607_ = v_connectionLimit_598_;
v_isShared_608_ = v_isSharedCheck_615_;
goto v_resetjp_606_;
}
else
{
lean_inc(v_val_605_);
lean_dec(v_connectionLimit_598_);
v___x_607_ = lean_box(0);
v_isShared_608_ = v_isSharedCheck_615_;
goto v_resetjp_606_;
}
v_resetjp_606_:
{
lean_object* v___x_609_; lean_object* v___x_611_; 
v___x_609_ = l_Std_Semaphore_release(v_val_605_);
if (v_isShared_608_ == 0)
{
lean_ctor_set(v___x_607_, 0, v___x_609_);
v___x_611_ = v___x_607_;
goto v_reusejp_610_;
}
else
{
lean_object* v_reuseFailAlloc_614_; 
v_reuseFailAlloc_614_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_614_, 0, v___x_609_);
v___x_611_ = v_reuseFailAlloc_614_;
goto v_reusejp_610_;
}
v_reusejp_610_:
{
lean_object* v___x_612_; lean_object* v___x_613_; 
v___x_612_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_612_, 0, v___x_611_);
v___x_613_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_599_, v___x_600_, v___x_612_, v___f_601_);
return v___x_613_;
}
}
}
else
{
lean_object* v___x_616_; 
lean_dec_ref(v___f_601_);
lean_dec(v___x_599_);
lean_dec(v_connectionLimit_598_);
v___x_616_ = lean_apply_3(v___f_595_, v___x_596_, v_a_597_, lean_box(0));
return v___x_616_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__11___boxed(lean_object* v_permitAcquired_617_, lean_object* v___f_618_, lean_object* v___x_619_, lean_object* v_a_620_, lean_object* v_connectionLimit_621_, lean_object* v___x_622_, lean_object* v___x_623_, lean_object* v___f_624_, lean_object* v_opt_625_, lean_object* v___y_626_){
_start:
{
uint8_t v_permitAcquired_boxed_627_; uint8_t v___x_12816__boxed_628_; lean_object* v_res_629_; 
v_permitAcquired_boxed_627_ = lean_unbox(v_permitAcquired_617_);
v___x_12816__boxed_628_ = lean_unbox(v___x_623_);
v_res_629_ = l_Std_Http_Server_serve___redArg___lam__11(v_permitAcquired_boxed_627_, v___f_618_, v___x_619_, v_a_620_, v_connectionLimit_621_, v___x_622_, v___x_12816__boxed_628_, v___f_624_, v_opt_625_);
lean_dec(v_opt_625_);
return v_res_629_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__13(lean_object* v___f_630_, lean_object* v___x_631_, lean_object* v_inst_632_, lean_object* v_val_633_, lean_object* v_handler_634_, lean_object* v_config_635_, lean_object* v_extensions_636_, lean_object* v_a_637_, lean_object* v___f_638_, lean_object* v___x_639_, uint8_t v___x_640_, lean_object* v_x_641_){
_start:
{
if (lean_obj_tag(v_x_641_) == 0)
{
lean_object* v___x_643_; 
lean_dec(v___x_639_);
lean_dec_ref(v___f_638_);
lean_dec_ref(v_a_637_);
lean_dec(v_extensions_636_);
lean_dec_ref(v_config_635_);
lean_dec(v_handler_634_);
lean_dec(v_val_633_);
lean_dec_ref(v_inst_632_);
lean_dec_ref(v___x_631_);
lean_dec_ref(v___f_630_);
v___x_643_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_643_, 0, v_x_641_);
return v___x_643_;
}
else
{
lean_object* v___x_645_; uint8_t v_isShared_646_; uint8_t v_isSharedCheck_682_; 
v_isSharedCheck_682_ = !lean_is_exclusive(v_x_641_);
if (v_isSharedCheck_682_ == 0)
{
lean_object* v_unused_683_; 
v_unused_683_ = lean_ctor_get(v_x_641_, 0);
lean_dec(v_unused_683_);
v___x_645_ = v_x_641_;
v_isShared_646_ = v_isSharedCheck_682_;
goto v_resetjp_644_;
}
else
{
lean_dec(v_x_641_);
v___x_645_ = lean_box(0);
v_isShared_646_ = v_isSharedCheck_682_;
goto v_resetjp_644_;
}
v_resetjp_644_:
{
lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___y_651_; 
v___x_647_ = lean_alloc_closure((void*)(l_Except_map), 5, 4);
lean_closure_set(v___x_647_, 0, lean_box(0));
lean_closure_set(v___x_647_, 1, lean_box(0));
lean_closure_set(v___x_647_, 2, lean_box(0));
lean_closure_set(v___x_647_, 3, v___f_630_);
v___x_648_ = lean_alloc_closure((void*)(l_Std_Http_Server_serveConnection___boxed), 10, 9);
lean_closure_set(v___x_648_, 0, lean_box(0));
lean_closure_set(v___x_648_, 1, lean_box(0));
lean_closure_set(v___x_648_, 2, v___x_631_);
lean_closure_set(v___x_648_, 3, v_inst_632_);
lean_closure_set(v___x_648_, 4, v_val_633_);
lean_closure_set(v___x_648_, 5, v_handler_634_);
lean_closure_set(v___x_648_, 6, v_config_635_);
lean_closure_set(v___x_648_, 7, v_extensions_636_);
lean_closure_set(v___x_648_, 8, v_a_637_);
lean_inc(v___x_639_);
v___x_649_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___x_648_, v___f_638_, v___x_639_, v___x_640_);
if (lean_obj_tag(v___x_649_) == 0)
{
lean_object* v_a_655_; 
lean_dec_ref(v___x_647_);
lean_dec(v___x_639_);
v_a_655_ = lean_ctor_get(v___x_649_, 0);
lean_inc(v_a_655_);
lean_dec_ref_known(v___x_649_, 1);
if (lean_obj_tag(v_a_655_) == 0)
{
lean_object* v_a_656_; lean_object* v___x_658_; uint8_t v_isShared_659_; uint8_t v_isSharedCheck_663_; 
v_a_656_ = lean_ctor_get(v_a_655_, 0);
v_isSharedCheck_663_ = !lean_is_exclusive(v_a_655_);
if (v_isSharedCheck_663_ == 0)
{
v___x_658_ = v_a_655_;
v_isShared_659_ = v_isSharedCheck_663_;
goto v_resetjp_657_;
}
else
{
lean_inc(v_a_656_);
lean_dec(v_a_655_);
v___x_658_ = lean_box(0);
v_isShared_659_ = v_isSharedCheck_663_;
goto v_resetjp_657_;
}
v_resetjp_657_:
{
lean_object* v___x_661_; 
if (v_isShared_659_ == 0)
{
v___x_661_ = v___x_658_;
goto v_reusejp_660_;
}
else
{
lean_object* v_reuseFailAlloc_662_; 
v_reuseFailAlloc_662_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_662_, 0, v_a_656_);
v___x_661_ = v_reuseFailAlloc_662_;
goto v_reusejp_660_;
}
v_reusejp_660_:
{
v___y_651_ = v___x_661_;
goto v___jp_650_;
}
}
}
else
{
lean_object* v_a_664_; lean_object* v___x_666_; uint8_t v_isShared_667_; uint8_t v_isSharedCheck_672_; 
v_a_664_ = lean_ctor_get(v_a_655_, 0);
v_isSharedCheck_672_ = !lean_is_exclusive(v_a_655_);
if (v_isSharedCheck_672_ == 0)
{
v___x_666_ = v_a_655_;
v_isShared_667_ = v_isSharedCheck_672_;
goto v_resetjp_665_;
}
else
{
lean_inc(v_a_664_);
lean_dec(v_a_655_);
v___x_666_ = lean_box(0);
v_isShared_667_ = v_isSharedCheck_672_;
goto v_resetjp_665_;
}
v_resetjp_665_:
{
lean_object* v_fst_668_; lean_object* v___x_670_; 
v_fst_668_ = lean_ctor_get(v_a_664_, 0);
lean_inc(v_fst_668_);
lean_dec(v_a_664_);
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 0, v_fst_668_);
v___x_670_ = v___x_666_;
goto v_reusejp_669_;
}
else
{
lean_object* v_reuseFailAlloc_671_; 
v_reuseFailAlloc_671_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_671_, 0, v_fst_668_);
v___x_670_ = v_reuseFailAlloc_671_;
goto v_reusejp_669_;
}
v_reusejp_669_:
{
v___y_651_ = v___x_670_;
goto v___jp_650_;
}
}
}
}
else
{
lean_object* v_a_673_; lean_object* v___x_675_; uint8_t v_isShared_676_; uint8_t v_isSharedCheck_681_; 
lean_del_object(v___x_645_);
v_a_673_ = lean_ctor_get(v___x_649_, 0);
v_isSharedCheck_681_ = !lean_is_exclusive(v___x_649_);
if (v_isSharedCheck_681_ == 0)
{
v___x_675_ = v___x_649_;
v_isShared_676_ = v_isSharedCheck_681_;
goto v_resetjp_674_;
}
else
{
lean_inc(v_a_673_);
lean_dec(v___x_649_);
v___x_675_ = lean_box(0);
v_isShared_676_ = v_isSharedCheck_681_;
goto v_resetjp_674_;
}
v_resetjp_674_:
{
lean_object* v___x_677_; lean_object* v___x_679_; 
v___x_677_ = lean_task_map(v___x_647_, v_a_673_, v___x_639_, v___x_640_);
if (v_isShared_676_ == 0)
{
lean_ctor_set(v___x_675_, 0, v___x_677_);
v___x_679_ = v___x_675_;
goto v_reusejp_678_;
}
else
{
lean_object* v_reuseFailAlloc_680_; 
v_reuseFailAlloc_680_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_680_, 0, v___x_677_);
v___x_679_ = v_reuseFailAlloc_680_;
goto v_reusejp_678_;
}
v_reusejp_678_:
{
return v___x_679_;
}
}
}
v___jp_650_:
{
lean_object* v___x_653_; 
if (v_isShared_646_ == 0)
{
lean_ctor_set_tag(v___x_645_, 0);
lean_ctor_set(v___x_645_, 0, v___y_651_);
v___x_653_ = v___x_645_;
goto v_reusejp_652_;
}
else
{
lean_object* v_reuseFailAlloc_654_; 
v_reuseFailAlloc_654_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_654_, 0, v___y_651_);
v___x_653_ = v_reuseFailAlloc_654_;
goto v_reusejp_652_;
}
v_reusejp_652_:
{
return v___x_653_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__13___boxed(lean_object* v___f_684_, lean_object* v___x_685_, lean_object* v_inst_686_, lean_object* v_val_687_, lean_object* v_handler_688_, lean_object* v_config_689_, lean_object* v_extensions_690_, lean_object* v_a_691_, lean_object* v___f_692_, lean_object* v___x_693_, lean_object* v___x_694_, lean_object* v_x_695_, lean_object* v___y_696_){
_start:
{
uint8_t v___x_12866__boxed_697_; lean_object* v_res_698_; 
v___x_12866__boxed_697_ = lean_unbox(v___x_694_);
v_res_698_ = l_Std_Http_Server_serve___redArg___lam__13(v___f_684_, v___x_685_, v_inst_686_, v_val_687_, v_handler_688_, v_config_689_, v_extensions_690_, v_a_691_, v___f_692_, v___x_693_, v___x_12866__boxed_697_, v_x_695_);
return v_res_698_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__14(lean_object* v___f_699_, lean_object* v___f_700_, lean_object* v_activeConnections_701_, lean_object* v_a_702_, uint8_t v_permitAcquired_703_, lean_object* v___x_704_, lean_object* v_connectionLimit_705_, lean_object* v___x_706_, uint8_t v___x_707_, lean_object* v___f_708_, lean_object* v___x_709_, lean_object* v_inst_710_, lean_object* v_val_711_, lean_object* v_handler_712_, lean_object* v_config_713_, lean_object* v_extensions_714_, lean_object* v___f_715_){
_start:
{
lean_object* v___x_717_; lean_object* v___f_718_; lean_object* v___f_719_; lean_object* v___f_720_; lean_object* v___f_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___f_724_; lean_object* v___x_725_; lean_object* v___f_726_; lean_object* v___x_12052__overap_727_; lean_object* v___x_728_; lean_object* v___x_729_; 
v___x_717_ = l_Std_Async_ContextAsync_instMonad;
v___f_718_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__5));
v___f_719_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__6));
lean_inc_ref(v_activeConnections_701_);
v___f_720_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__6___boxed), 9, 6);
lean_closure_set(v___f_720_, 0, v___x_717_);
lean_closure_set(v___f_720_, 1, v___f_699_);
lean_closure_set(v___f_720_, 2, v___f_700_);
lean_closure_set(v___f_720_, 3, v___f_718_);
lean_closure_set(v___f_720_, 4, v___f_719_);
lean_closure_set(v___f_720_, 5, v_activeConnections_701_);
lean_inc_ref_n(v_a_702_, 3);
lean_inc_ref(v___f_720_);
v___f_721_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__12___boxed), 4, 2);
lean_closure_set(v___f_721_, 0, v___f_720_);
lean_closure_set(v___f_721_, 1, v_a_702_);
v___x_722_ = lean_box(v_permitAcquired_703_);
v___x_723_ = lean_box(v___x_707_);
lean_inc_n(v___x_706_, 2);
v___f_724_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__11___boxed), 10, 8);
lean_closure_set(v___f_724_, 0, v___x_722_);
lean_closure_set(v___f_724_, 1, v___f_720_);
lean_closure_set(v___f_724_, 2, v___x_704_);
lean_closure_set(v___f_724_, 3, v_a_702_);
lean_closure_set(v___f_724_, 4, v_connectionLimit_705_);
lean_closure_set(v___f_724_, 5, v___x_706_);
lean_closure_set(v___f_724_, 6, v___x_723_);
lean_closure_set(v___f_724_, 7, v___f_721_);
v___x_725_ = lean_box(v___x_707_);
v___f_726_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__13___boxed), 13, 11);
lean_closure_set(v___f_726_, 0, v___f_708_);
lean_closure_set(v___f_726_, 1, v___x_709_);
lean_closure_set(v___f_726_, 2, v_inst_710_);
lean_closure_set(v___f_726_, 3, v_val_711_);
lean_closure_set(v___f_726_, 4, v_handler_712_);
lean_closure_set(v___f_726_, 5, v_config_713_);
lean_closure_set(v___f_726_, 6, v_extensions_714_);
lean_closure_set(v___f_726_, 7, v_a_702_);
lean_closure_set(v___f_726_, 8, v___f_724_);
lean_closure_set(v___f_726_, 9, v___x_706_);
lean_closure_set(v___f_726_, 10, v___x_725_);
v___x_12052__overap_727_ = l_Std_Mutex_atomically___redArg(v___x_717_, v___f_718_, v___f_719_, v_activeConnections_701_, v___f_715_);
v___x_728_ = lean_apply_2(v___x_12052__overap_727_, v_a_702_, lean_box(0));
v___x_729_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_706_, v___x_707_, v___x_728_, v___f_726_);
return v___x_729_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__14___boxed(lean_object** _args){
lean_object* v___f_730_ = _args[0];
lean_object* v___f_731_ = _args[1];
lean_object* v_activeConnections_732_ = _args[2];
lean_object* v_a_733_ = _args[3];
lean_object* v_permitAcquired_734_ = _args[4];
lean_object* v___x_735_ = _args[5];
lean_object* v_connectionLimit_736_ = _args[6];
lean_object* v___x_737_ = _args[7];
lean_object* v___x_738_ = _args[8];
lean_object* v___f_739_ = _args[9];
lean_object* v___x_740_ = _args[10];
lean_object* v_inst_741_ = _args[11];
lean_object* v_val_742_ = _args[12];
lean_object* v_handler_743_ = _args[13];
lean_object* v_config_744_ = _args[14];
lean_object* v_extensions_745_ = _args[15];
lean_object* v___f_746_ = _args[16];
lean_object* v___y_747_ = _args[17];
_start:
{
uint8_t v_permitAcquired_boxed_748_; uint8_t v___x_12982__boxed_749_; lean_object* v_res_750_; 
v_permitAcquired_boxed_748_ = lean_unbox(v_permitAcquired_734_);
v___x_12982__boxed_749_ = lean_unbox(v___x_738_);
v_res_750_ = l_Std_Http_Server_serve___redArg___lam__14(v___f_730_, v___f_731_, v_activeConnections_732_, v_a_733_, v_permitAcquired_boxed_748_, v___x_735_, v_connectionLimit_736_, v___x_737_, v___x_12982__boxed_749_, v___f_739_, v___x_740_, v_inst_741_, v_val_742_, v_handler_743_, v_config_744_, v_extensions_745_, v___f_746_);
return v_res_750_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__15(lean_object* v_a_751_, lean_object* v___x_752_, lean_object* v_a_x3f_753_){
_start:
{
lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; 
v___x_755_ = l_Std_CancellationContext_cancel(v_a_751_, v___x_752_);
v___x_756_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_756_, 0, v___x_755_);
v___x_757_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_757_, 0, v___x_756_);
return v___x_757_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__15___boxed(lean_object* v_a_758_, lean_object* v___x_759_, lean_object* v_a_x3f_760_, lean_object* v___y_761_){
_start:
{
lean_object* v_res_762_; 
v_res_762_ = l_Std_Http_Server_serve___redArg___lam__15(v_a_758_, v___x_759_, v_a_x3f_760_);
lean_dec(v_a_x3f_760_);
return v_res_762_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__16(lean_object* v___f_763_, lean_object* v___f_764_, lean_object* v___f_765_, lean_object* v___x_766_, uint8_t v___x_767_){
_start:
{
lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___y_772_; 
v___x_769_ = lean_alloc_closure((void*)(l_Except_map), 5, 4);
lean_closure_set(v___x_769_, 0, lean_box(0));
lean_closure_set(v___x_769_, 1, lean_box(0));
lean_closure_set(v___x_769_, 2, lean_box(0));
lean_closure_set(v___x_769_, 3, v___f_763_);
lean_inc(v___x_766_);
v___x_770_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___f_764_, v___f_765_, v___x_766_, v___x_767_);
if (lean_obj_tag(v___x_770_) == 0)
{
lean_object* v_a_774_; 
lean_dec_ref(v___x_769_);
lean_dec(v___x_766_);
v_a_774_ = lean_ctor_get(v___x_770_, 0);
lean_inc(v_a_774_);
lean_dec_ref_known(v___x_770_, 1);
if (lean_obj_tag(v_a_774_) == 0)
{
lean_object* v_a_775_; lean_object* v___x_777_; uint8_t v_isShared_778_; uint8_t v_isSharedCheck_782_; 
v_a_775_ = lean_ctor_get(v_a_774_, 0);
v_isSharedCheck_782_ = !lean_is_exclusive(v_a_774_);
if (v_isSharedCheck_782_ == 0)
{
v___x_777_ = v_a_774_;
v_isShared_778_ = v_isSharedCheck_782_;
goto v_resetjp_776_;
}
else
{
lean_inc(v_a_775_);
lean_dec(v_a_774_);
v___x_777_ = lean_box(0);
v_isShared_778_ = v_isSharedCheck_782_;
goto v_resetjp_776_;
}
v_resetjp_776_:
{
lean_object* v___x_780_; 
if (v_isShared_778_ == 0)
{
v___x_780_ = v___x_777_;
goto v_reusejp_779_;
}
else
{
lean_object* v_reuseFailAlloc_781_; 
v_reuseFailAlloc_781_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_781_, 0, v_a_775_);
v___x_780_ = v_reuseFailAlloc_781_;
goto v_reusejp_779_;
}
v_reusejp_779_:
{
v___y_772_ = v___x_780_;
goto v___jp_771_;
}
}
}
else
{
lean_object* v_a_783_; lean_object* v___x_785_; uint8_t v_isShared_786_; uint8_t v_isSharedCheck_791_; 
v_a_783_ = lean_ctor_get(v_a_774_, 0);
v_isSharedCheck_791_ = !lean_is_exclusive(v_a_774_);
if (v_isSharedCheck_791_ == 0)
{
v___x_785_ = v_a_774_;
v_isShared_786_ = v_isSharedCheck_791_;
goto v_resetjp_784_;
}
else
{
lean_inc(v_a_783_);
lean_dec(v_a_774_);
v___x_785_ = lean_box(0);
v_isShared_786_ = v_isSharedCheck_791_;
goto v_resetjp_784_;
}
v_resetjp_784_:
{
lean_object* v_fst_787_; lean_object* v___x_789_; 
v_fst_787_ = lean_ctor_get(v_a_783_, 0);
lean_inc(v_fst_787_);
lean_dec(v_a_783_);
if (v_isShared_786_ == 0)
{
lean_ctor_set(v___x_785_, 0, v_fst_787_);
v___x_789_ = v___x_785_;
goto v_reusejp_788_;
}
else
{
lean_object* v_reuseFailAlloc_790_; 
v_reuseFailAlloc_790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_790_, 0, v_fst_787_);
v___x_789_ = v_reuseFailAlloc_790_;
goto v_reusejp_788_;
}
v_reusejp_788_:
{
v___y_772_ = v___x_789_;
goto v___jp_771_;
}
}
}
}
else
{
lean_object* v_a_792_; lean_object* v___x_794_; uint8_t v_isShared_795_; uint8_t v_isSharedCheck_800_; 
v_a_792_ = lean_ctor_get(v___x_770_, 0);
v_isSharedCheck_800_ = !lean_is_exclusive(v___x_770_);
if (v_isSharedCheck_800_ == 0)
{
v___x_794_ = v___x_770_;
v_isShared_795_ = v_isSharedCheck_800_;
goto v_resetjp_793_;
}
else
{
lean_inc(v_a_792_);
lean_dec(v___x_770_);
v___x_794_ = lean_box(0);
v_isShared_795_ = v_isSharedCheck_800_;
goto v_resetjp_793_;
}
v_resetjp_793_:
{
lean_object* v___x_796_; lean_object* v___x_798_; 
v___x_796_ = lean_task_map(v___x_769_, v_a_792_, v___x_766_, v___x_767_);
if (v_isShared_795_ == 0)
{
lean_ctor_set(v___x_794_, 0, v___x_796_);
v___x_798_ = v___x_794_;
goto v_reusejp_797_;
}
else
{
lean_object* v_reuseFailAlloc_799_; 
v_reuseFailAlloc_799_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_799_, 0, v___x_796_);
v___x_798_ = v_reuseFailAlloc_799_;
goto v_reusejp_797_;
}
v_reusejp_797_:
{
return v___x_798_;
}
}
}
v___jp_771_:
{
lean_object* v___x_773_; 
v___x_773_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_773_, 0, v___y_772_);
return v___x_773_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__16___boxed(lean_object* v___f_801_, lean_object* v___f_802_, lean_object* v___f_803_, lean_object* v___x_804_, lean_object* v___x_805_, lean_object* v___y_806_){
_start:
{
uint8_t v___x_13058__boxed_807_; lean_object* v_res_808_; 
v___x_13058__boxed_807_ = lean_unbox(v___x_805_);
v_res_808_ = l_Std_Http_Server_serve___redArg___lam__16(v___f_801_, v___f_802_, v___f_803_, v___x_804_, v___x_13058__boxed_807_);
return v_res_808_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__17(lean_object* v___f_809_, lean_object* v___f_810_, lean_object* v_activeConnections_811_, uint8_t v_permitAcquired_812_, lean_object* v___x_813_, lean_object* v_connectionLimit_814_, lean_object* v___x_815_, uint8_t v___x_816_, lean_object* v___f_817_, lean_object* v___x_818_, lean_object* v_inst_819_, lean_object* v_val_820_, lean_object* v_handler_821_, lean_object* v_config_822_, lean_object* v_extensions_823_, lean_object* v___f_824_, lean_object* v___f_825_, lean_object* v_x_826_){
_start:
{
if (lean_obj_tag(v_x_826_) == 0)
{
lean_object* v_a_828_; lean_object* v___x_830_; uint8_t v_isShared_831_; uint8_t v_isSharedCheck_836_; 
lean_dec_ref(v___f_825_);
lean_dec_ref(v___f_824_);
lean_dec(v_extensions_823_);
lean_dec_ref(v_config_822_);
lean_dec(v_handler_821_);
lean_dec(v_val_820_);
lean_dec_ref(v_inst_819_);
lean_dec_ref(v___x_818_);
lean_dec_ref(v___f_817_);
lean_dec(v___x_815_);
lean_dec(v_connectionLimit_814_);
lean_dec_ref(v_activeConnections_811_);
lean_dec_ref(v___f_810_);
lean_dec_ref(v___f_809_);
v_a_828_ = lean_ctor_get(v_x_826_, 0);
v_isSharedCheck_836_ = !lean_is_exclusive(v_x_826_);
if (v_isSharedCheck_836_ == 0)
{
v___x_830_ = v_x_826_;
v_isShared_831_ = v_isSharedCheck_836_;
goto v_resetjp_829_;
}
else
{
lean_inc(v_a_828_);
lean_dec(v_x_826_);
v___x_830_ = lean_box(0);
v_isShared_831_ = v_isSharedCheck_836_;
goto v_resetjp_829_;
}
v_resetjp_829_:
{
lean_object* v___x_833_; 
if (v_isShared_831_ == 0)
{
v___x_833_ = v___x_830_;
goto v_reusejp_832_;
}
else
{
lean_object* v_reuseFailAlloc_835_; 
v_reuseFailAlloc_835_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_835_, 0, v_a_828_);
v___x_833_ = v_reuseFailAlloc_835_;
goto v_reusejp_832_;
}
v_reusejp_832_:
{
lean_object* v___x_834_; 
v___x_834_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_834_, 0, v___x_833_);
return v___x_834_;
}
}
}
else
{
lean_object* v_a_837_; lean_object* v___x_839_; uint8_t v_isShared_840_; uint8_t v_isSharedCheck_854_; 
v_a_837_ = lean_ctor_get(v_x_826_, 0);
v_isSharedCheck_854_ = !lean_is_exclusive(v_x_826_);
if (v_isSharedCheck_854_ == 0)
{
v___x_839_ = v_x_826_;
v_isShared_840_ = v_isSharedCheck_854_;
goto v_resetjp_838_;
}
else
{
lean_inc(v_a_837_);
lean_dec(v_x_826_);
v___x_839_ = lean_box(0);
v_isShared_840_ = v_isSharedCheck_854_;
goto v_resetjp_838_;
}
v_resetjp_838_:
{
lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___f_843_; lean_object* v___x_844_; lean_object* v___f_845_; lean_object* v___x_846_; lean_object* v___f_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_851_; 
v___x_841_ = lean_box(v_permitAcquired_812_);
v___x_842_ = lean_box(v___x_816_);
lean_inc_n(v___x_815_, 2);
lean_inc(v_a_837_);
v___f_843_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__14___boxed), 18, 17);
lean_closure_set(v___f_843_, 0, v___f_809_);
lean_closure_set(v___f_843_, 1, v___f_810_);
lean_closure_set(v___f_843_, 2, v_activeConnections_811_);
lean_closure_set(v___f_843_, 3, v_a_837_);
lean_closure_set(v___f_843_, 4, v___x_841_);
lean_closure_set(v___f_843_, 5, v___x_813_);
lean_closure_set(v___f_843_, 6, v_connectionLimit_814_);
lean_closure_set(v___f_843_, 7, v___x_815_);
lean_closure_set(v___f_843_, 8, v___x_842_);
lean_closure_set(v___f_843_, 9, v___f_817_);
lean_closure_set(v___f_843_, 10, v___x_818_);
lean_closure_set(v___f_843_, 11, v_inst_819_);
lean_closure_set(v___f_843_, 12, v_val_820_);
lean_closure_set(v___f_843_, 13, v_handler_821_);
lean_closure_set(v___f_843_, 14, v_config_822_);
lean_closure_set(v___f_843_, 15, v_extensions_823_);
lean_closure_set(v___f_843_, 16, v___f_824_);
v___x_844_ = lean_box(2);
v___f_845_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__15___boxed), 4, 2);
lean_closure_set(v___f_845_, 0, v_a_837_);
lean_closure_set(v___f_845_, 1, v___x_844_);
v___x_846_ = lean_box(v___x_816_);
v___f_847_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__16___boxed), 6, 5);
lean_closure_set(v___f_847_, 0, v___f_825_);
lean_closure_set(v___f_847_, 1, v___f_843_);
lean_closure_set(v___f_847_, 2, v___f_845_);
lean_closure_set(v___f_847_, 3, v___x_815_);
lean_closure_set(v___f_847_, 4, v___x_846_);
v___x_848_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_848_, 0, lean_box(0));
lean_closure_set(v___x_848_, 1, v___f_847_);
v___x_849_ = lean_io_as_task(v___x_848_, v___x_815_);
lean_dec_ref(v___x_849_);
if (v_isShared_840_ == 0)
{
lean_ctor_set(v___x_839_, 0, v___x_813_);
v___x_851_ = v___x_839_;
goto v_reusejp_850_;
}
else
{
lean_object* v_reuseFailAlloc_853_; 
v_reuseFailAlloc_853_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_853_, 0, v___x_813_);
v___x_851_ = v_reuseFailAlloc_853_;
goto v_reusejp_850_;
}
v_reusejp_850_:
{
lean_object* v___x_852_; 
v___x_852_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_852_, 0, v___x_851_);
return v___x_852_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__17___boxed(lean_object** _args){
lean_object* v___f_855_ = _args[0];
lean_object* v___f_856_ = _args[1];
lean_object* v_activeConnections_857_ = _args[2];
lean_object* v_permitAcquired_858_ = _args[3];
lean_object* v___x_859_ = _args[4];
lean_object* v_connectionLimit_860_ = _args[5];
lean_object* v___x_861_ = _args[6];
lean_object* v___x_862_ = _args[7];
lean_object* v___f_863_ = _args[8];
lean_object* v___x_864_ = _args[9];
lean_object* v_inst_865_ = _args[10];
lean_object* v_val_866_ = _args[11];
lean_object* v_handler_867_ = _args[12];
lean_object* v_config_868_ = _args[13];
lean_object* v_extensions_869_ = _args[14];
lean_object* v___f_870_ = _args[15];
lean_object* v___f_871_ = _args[16];
lean_object* v_x_872_ = _args[17];
lean_object* v___y_873_ = _args[18];
_start:
{
uint8_t v_permitAcquired_boxed_874_; uint8_t v___x_13138__boxed_875_; lean_object* v_res_876_; 
v_permitAcquired_boxed_874_ = lean_unbox(v_permitAcquired_858_);
v___x_13138__boxed_875_ = lean_unbox(v___x_862_);
v_res_876_ = l_Std_Http_Server_serve___redArg___lam__17(v___f_855_, v___f_856_, v_activeConnections_857_, v_permitAcquired_boxed_874_, v___x_859_, v_connectionLimit_860_, v___x_861_, v___x_13138__boxed_875_, v___f_863_, v___x_864_, v_inst_865_, v_val_866_, v_handler_867_, v_config_868_, v_extensions_869_, v___f_870_, v___f_871_, v_x_872_);
return v_res_876_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__18(lean_object* v___x_877_, uint8_t v___x_878_, lean_object* v___f_879_, lean_object* v_x_880_){
_start:
{
if (lean_obj_tag(v_x_880_) == 0)
{
lean_object* v_a_882_; lean_object* v___x_884_; uint8_t v_isShared_885_; uint8_t v_isSharedCheck_890_; 
lean_dec_ref(v___f_879_);
lean_dec(v___x_877_);
v_a_882_ = lean_ctor_get(v_x_880_, 0);
v_isSharedCheck_890_ = !lean_is_exclusive(v_x_880_);
if (v_isSharedCheck_890_ == 0)
{
v___x_884_ = v_x_880_;
v_isShared_885_ = v_isSharedCheck_890_;
goto v_resetjp_883_;
}
else
{
lean_inc(v_a_882_);
lean_dec(v_x_880_);
v___x_884_ = lean_box(0);
v_isShared_885_ = v_isSharedCheck_890_;
goto v_resetjp_883_;
}
v_resetjp_883_:
{
lean_object* v___x_887_; 
if (v_isShared_885_ == 0)
{
v___x_887_ = v___x_884_;
goto v_reusejp_886_;
}
else
{
lean_object* v_reuseFailAlloc_889_; 
v_reuseFailAlloc_889_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_889_, 0, v_a_882_);
v___x_887_ = v_reuseFailAlloc_889_;
goto v_reusejp_886_;
}
v_reusejp_886_:
{
lean_object* v___x_888_; 
v___x_888_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_888_, 0, v___x_887_);
return v___x_888_;
}
}
}
else
{
lean_object* v_a_891_; lean_object* v___x_893_; uint8_t v_isShared_894_; uint8_t v_isSharedCheck_901_; 
v_a_891_ = lean_ctor_get(v_x_880_, 0);
v_isSharedCheck_901_ = !lean_is_exclusive(v_x_880_);
if (v_isSharedCheck_901_ == 0)
{
v___x_893_ = v_x_880_;
v_isShared_894_ = v_isSharedCheck_901_;
goto v_resetjp_892_;
}
else
{
lean_inc(v_a_891_);
lean_dec(v_x_880_);
v___x_893_ = lean_box(0);
v_isShared_894_ = v_isSharedCheck_901_;
goto v_resetjp_892_;
}
v_resetjp_892_:
{
lean_object* v___x_895_; lean_object* v___x_897_; 
v___x_895_ = l_Std_CancellationContext_fork(v_a_891_);
if (v_isShared_894_ == 0)
{
lean_ctor_set(v___x_893_, 0, v___x_895_);
v___x_897_ = v___x_893_;
goto v_reusejp_896_;
}
else
{
lean_object* v_reuseFailAlloc_900_; 
v_reuseFailAlloc_900_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_900_, 0, v___x_895_);
v___x_897_ = v_reuseFailAlloc_900_;
goto v_reusejp_896_;
}
v_reusejp_896_:
{
lean_object* v___x_898_; lean_object* v___x_899_; 
v___x_898_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_898_, 0, v___x_897_);
v___x_899_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_877_, v___x_878_, v___x_898_, v___f_879_);
return v___x_899_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__18___boxed(lean_object* v___x_902_, lean_object* v___x_903_, lean_object* v___f_904_, lean_object* v_x_905_, lean_object* v___y_906_){
_start:
{
uint8_t v___x_13228__boxed_907_; lean_object* v_res_908_; 
v___x_13228__boxed_907_ = lean_unbox(v___x_903_);
v_res_908_ = l_Std_Http_Server_serve___redArg___lam__18(v___x_902_, v___x_13228__boxed_907_, v___f_904_, v_x_905_);
return v_res_908_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__19(lean_object* v___f_909_, lean_object* v___f_910_, lean_object* v_activeConnections_911_, uint8_t v_permitAcquired_912_, lean_object* v___x_913_, lean_object* v_connectionLimit_914_, uint8_t v___x_915_, lean_object* v___f_916_, lean_object* v___x_917_, lean_object* v_inst_918_, lean_object* v_val_919_, lean_object* v_handler_920_, lean_object* v_config_921_, lean_object* v___f_922_, lean_object* v___f_923_, lean_object* v___f_924_, lean_object* v_extensions_925_, lean_object* v___y_926_){
_start:
{
lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___f_931_; lean_object* v___x_932_; lean_object* v___f_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; 
v___x_928_ = lean_unsigned_to_nat(0u);
v___x_929_ = lean_box(v_permitAcquired_912_);
v___x_930_ = lean_box(v___x_915_);
v___f_931_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__17___boxed), 19, 17);
lean_closure_set(v___f_931_, 0, v___f_909_);
lean_closure_set(v___f_931_, 1, v___f_910_);
lean_closure_set(v___f_931_, 2, v_activeConnections_911_);
lean_closure_set(v___f_931_, 3, v___x_929_);
lean_closure_set(v___f_931_, 4, v___x_913_);
lean_closure_set(v___f_931_, 5, v_connectionLimit_914_);
lean_closure_set(v___f_931_, 6, v___x_928_);
lean_closure_set(v___f_931_, 7, v___x_930_);
lean_closure_set(v___f_931_, 8, v___f_916_);
lean_closure_set(v___f_931_, 9, v___x_917_);
lean_closure_set(v___f_931_, 10, v_inst_918_);
lean_closure_set(v___f_931_, 11, v_val_919_);
lean_closure_set(v___f_931_, 12, v_handler_920_);
lean_closure_set(v___f_931_, 13, v_config_921_);
lean_closure_set(v___f_931_, 14, v_extensions_925_);
lean_closure_set(v___f_931_, 15, v___f_922_);
lean_closure_set(v___f_931_, 16, v___f_923_);
v___x_932_ = lean_box(v___x_915_);
v___f_933_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__18___boxed), 5, 3);
lean_closure_set(v___f_933_, 0, v___x_928_);
lean_closure_set(v___f_933_, 1, v___x_932_);
lean_closure_set(v___f_933_, 2, v___f_931_);
lean_inc_ref(v___y_926_);
v___x_934_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_934_, 0, v___y_926_);
v___x_935_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_935_, 0, v___x_934_);
v___x_936_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_928_, v___x_915_, v___x_935_, v___f_933_);
v___x_937_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_928_, v___x_915_, v___x_936_, v___f_924_);
return v___x_937_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__19___boxed(lean_object** _args){
lean_object* v___f_938_ = _args[0];
lean_object* v___f_939_ = _args[1];
lean_object* v_activeConnections_940_ = _args[2];
lean_object* v_permitAcquired_941_ = _args[3];
lean_object* v___x_942_ = _args[4];
lean_object* v_connectionLimit_943_ = _args[5];
lean_object* v___x_944_ = _args[6];
lean_object* v___f_945_ = _args[7];
lean_object* v___x_946_ = _args[8];
lean_object* v_inst_947_ = _args[9];
lean_object* v_val_948_ = _args[10];
lean_object* v_handler_949_ = _args[11];
lean_object* v_config_950_ = _args[12];
lean_object* v___f_951_ = _args[13];
lean_object* v___f_952_ = _args[14];
lean_object* v___f_953_ = _args[15];
lean_object* v_extensions_954_ = _args[16];
lean_object* v___y_955_ = _args[17];
lean_object* v___y_956_ = _args[18];
_start:
{
uint8_t v_permitAcquired_boxed_957_; uint8_t v___x_13285__boxed_958_; lean_object* v_res_959_; 
v_permitAcquired_boxed_957_ = lean_unbox(v_permitAcquired_941_);
v___x_13285__boxed_958_ = lean_unbox(v___x_944_);
v_res_959_ = l_Std_Http_Server_serve___redArg___lam__19(v___f_938_, v___f_939_, v_activeConnections_940_, v_permitAcquired_boxed_957_, v___x_942_, v_connectionLimit_943_, v___x_13285__boxed_958_, v___f_945_, v___x_946_, v_inst_947_, v_val_948_, v_handler_949_, v_config_950_, v___f_951_, v___f_952_, v___f_953_, v_extensions_954_, v___y_955_);
lean_dec_ref(v___y_955_);
return v_res_959_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__20(lean_object* v___f_960_, lean_object* v___y_961_, lean_object* v_x_962_){
_start:
{
if (lean_obj_tag(v_x_962_) == 0)
{
lean_object* v_a_964_; lean_object* v___x_966_; uint8_t v_isShared_967_; uint8_t v_isSharedCheck_972_; 
lean_dec_ref(v___f_960_);
v_a_964_ = lean_ctor_get(v_x_962_, 0);
v_isSharedCheck_972_ = !lean_is_exclusive(v_x_962_);
if (v_isSharedCheck_972_ == 0)
{
v___x_966_ = v_x_962_;
v_isShared_967_ = v_isSharedCheck_972_;
goto v_resetjp_965_;
}
else
{
lean_inc(v_a_964_);
lean_dec(v_x_962_);
v___x_966_ = lean_box(0);
v_isShared_967_ = v_isSharedCheck_972_;
goto v_resetjp_965_;
}
v_resetjp_965_:
{
lean_object* v___x_969_; 
if (v_isShared_967_ == 0)
{
v___x_969_ = v___x_966_;
goto v_reusejp_968_;
}
else
{
lean_object* v_reuseFailAlloc_971_; 
v_reuseFailAlloc_971_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_971_, 0, v_a_964_);
v___x_969_ = v_reuseFailAlloc_971_;
goto v_reusejp_968_;
}
v_reusejp_968_:
{
lean_object* v___x_970_; 
v___x_970_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_970_, 0, v___x_969_);
return v___x_970_;
}
}
}
else
{
lean_object* v_a_973_; lean_object* v___x_974_; 
v_a_973_ = lean_ctor_get(v_x_962_, 0);
lean_inc(v_a_973_);
lean_dec_ref_known(v_x_962_, 1);
lean_inc_ref(v___y_961_);
v___x_974_ = lean_apply_3(v___f_960_, v_a_973_, v___y_961_, lean_box(0));
return v___x_974_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__20___boxed(lean_object* v___f_975_, lean_object* v___y_976_, lean_object* v_x_977_, lean_object* v___y_978_){
_start:
{
lean_object* v_res_979_; 
v_res_979_ = l_Std_Http_Server_serve___redArg___lam__20(v___f_975_, v___y_976_, v_x_977_);
lean_dec_ref(v___y_976_);
return v_res_979_;
}
}
static lean_object* _init_l_Std_Http_Server_serve___redArg___lam__22___closed__0(void){
_start:
{
lean_object* v___x_980_; lean_object* v___x_981_; 
v___x_980_ = l_Std_Http_Extensions_empty;
v___x_981_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_981_, 0, v___x_980_);
return v___x_981_;
}
}
static lean_object* _init_l_Std_Http_Server_serve___redArg___lam__22___closed__1(void){
_start:
{
lean_object* v___x_982_; lean_object* v___x_983_; 
v___x_982_ = lean_obj_once(&l_Std_Http_Server_serve___redArg___lam__22___closed__0, &l_Std_Http_Server_serve___redArg___lam__22___closed__0_once, _init_l_Std_Http_Server_serve___redArg___lam__22___closed__0);
v___x_983_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_983_, 0, v___x_982_);
return v___x_983_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__22(uint8_t v___x_985_, lean_object* v___f_986_, lean_object* v___x_987_, lean_object* v___f_988_, lean_object* v_x_989_){
_start:
{
if (lean_obj_tag(v_x_989_) == 0)
{
lean_object* v_a_991_; lean_object* v___x_993_; uint8_t v_isShared_994_; uint8_t v_isSharedCheck_999_; 
lean_dec_ref(v___f_988_);
lean_dec(v___x_987_);
lean_dec_ref(v___f_986_);
v_a_991_ = lean_ctor_get(v_x_989_, 0);
v_isSharedCheck_999_ = !lean_is_exclusive(v_x_989_);
if (v_isSharedCheck_999_ == 0)
{
v___x_993_ = v_x_989_;
v_isShared_994_ = v_isSharedCheck_999_;
goto v_resetjp_992_;
}
else
{
lean_inc(v_a_991_);
lean_dec(v_x_989_);
v___x_993_ = lean_box(0);
v_isShared_994_ = v_isSharedCheck_999_;
goto v_resetjp_992_;
}
v_resetjp_992_:
{
lean_object* v___x_996_; 
if (v_isShared_994_ == 0)
{
v___x_996_ = v___x_993_;
goto v_reusejp_995_;
}
else
{
lean_object* v_reuseFailAlloc_998_; 
v_reuseFailAlloc_998_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_998_, 0, v_a_991_);
v___x_996_ = v_reuseFailAlloc_998_;
goto v_reusejp_995_;
}
v_reusejp_995_:
{
lean_object* v___x_997_; 
v___x_997_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_997_, 0, v___x_996_);
return v___x_997_;
}
}
}
else
{
lean_object* v_a_1000_; 
v_a_1000_ = lean_ctor_get(v_x_989_, 0);
lean_inc(v_a_1000_);
lean_dec_ref_known(v_x_989_, 1);
if (lean_obj_tag(v_a_1000_) == 0)
{
lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; 
lean_dec_ref_known(v_a_1000_, 1);
lean_dec_ref(v___f_988_);
lean_dec(v___x_987_);
v___x_1001_ = lean_unsigned_to_nat(0u);
v___x_1002_ = lean_obj_once(&l_Std_Http_Server_serve___redArg___lam__22___closed__1, &l_Std_Http_Server_serve___redArg___lam__22___closed__1_once, _init_l_Std_Http_Server_serve___redArg___lam__22___closed__1);
v___x_1003_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1001_, v___x_985_, v___x_1002_, v___f_986_);
return v___x_1003_;
}
else
{
lean_object* v_a_1004_; lean_object* v___x_1006_; uint8_t v_isShared_1007_; uint8_t v_isSharedCheck_1019_; 
lean_dec_ref(v___f_986_);
v_a_1004_ = lean_ctor_get(v_a_1000_, 0);
v_isSharedCheck_1019_ = !lean_is_exclusive(v_a_1000_);
if (v_isSharedCheck_1019_ == 0)
{
v___x_1006_ = v_a_1000_;
v_isShared_1007_ = v_isSharedCheck_1019_;
goto v_resetjp_1005_;
}
else
{
lean_inc(v_a_1004_);
lean_dec(v_a_1000_);
v___x_1006_ = lean_box(0);
v_isShared_1007_ = v_isSharedCheck_1019_;
goto v_resetjp_1005_;
}
v_resetjp_1005_:
{
lean_object* v___x_1008_; lean_object* v_dyn_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1015_; 
v___x_1008_ = l_Std_Http_Extensions_empty;
v_dyn_1009_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_dyn_1009_, 0, v___x_987_);
lean_ctor_set(v_dyn_1009_, 1, v_a_1004_);
v___x_1010_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___lam__22___closed__2));
v___x_1011_ = l___private_Init_Dynamic_0__Dynamic_typeNameImpl(v_dyn_1009_);
v___x_1012_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v___x_1010_, v___x_1011_, v_dyn_1009_, v___x_1008_);
v___x_1013_ = lean_unsigned_to_nat(0u);
if (v_isShared_1007_ == 0)
{
lean_ctor_set(v___x_1006_, 0, v___x_1012_);
v___x_1015_ = v___x_1006_;
goto v_reusejp_1014_;
}
else
{
lean_object* v_reuseFailAlloc_1018_; 
v_reuseFailAlloc_1018_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1018_, 0, v___x_1012_);
v___x_1015_ = v_reuseFailAlloc_1018_;
goto v_reusejp_1014_;
}
v_reusejp_1014_:
{
lean_object* v___x_1016_; lean_object* v___x_1017_; 
v___x_1016_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1016_, 0, v___x_1015_);
v___x_1017_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1013_, v___x_985_, v___x_1016_, v___f_988_);
return v___x_1017_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__22___boxed(lean_object* v___x_1020_, lean_object* v___f_1021_, lean_object* v___x_1022_, lean_object* v___f_1023_, lean_object* v_x_1024_, lean_object* v___y_1025_){
_start:
{
uint8_t v___x_13385__boxed_1026_; lean_object* v_res_1027_; 
v___x_13385__boxed_1026_ = lean_unbox(v___x_1020_);
v_res_1027_ = l_Std_Http_Server_serve___redArg___lam__22(v___x_13385__boxed_1026_, v___f_1021_, v___x_1022_, v___f_1023_, v_x_1024_);
return v_res_1027_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__21(uint8_t v_permitAcquired_1028_, lean_object* v___f_1029_, lean_object* v___x_1030_, lean_object* v___y_1031_, lean_object* v_connectionLimit_1032_, uint8_t v___x_1033_, lean_object* v___f_1034_, lean_object* v___f_1035_, lean_object* v___f_1036_, lean_object* v_activeConnections_1037_, lean_object* v___f_1038_, lean_object* v___x_1039_, lean_object* v_inst_1040_, lean_object* v_handler_1041_, lean_object* v_config_1042_, lean_object* v___f_1043_, lean_object* v___f_1044_, lean_object* v___f_1045_, lean_object* v___x_1046_, lean_object* v_x_1047_){
_start:
{
if (lean_obj_tag(v_x_1047_) == 0)
{
lean_object* v_a_1049_; lean_object* v___x_1051_; uint8_t v_isShared_1052_; uint8_t v_isSharedCheck_1057_; 
lean_dec(v___x_1046_);
lean_dec_ref(v___f_1045_);
lean_dec_ref(v___f_1044_);
lean_dec_ref(v___f_1043_);
lean_dec_ref(v_config_1042_);
lean_dec(v_handler_1041_);
lean_dec_ref(v_inst_1040_);
lean_dec_ref(v___x_1039_);
lean_dec_ref(v___f_1038_);
lean_dec_ref(v_activeConnections_1037_);
lean_dec_ref(v___f_1036_);
lean_dec_ref(v___f_1035_);
lean_dec_ref(v___f_1034_);
lean_dec(v_connectionLimit_1032_);
lean_dec_ref(v___f_1029_);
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
lean_object* v_a_1058_; lean_object* v___x_1060_; uint8_t v_isShared_1061_; uint8_t v_isSharedCheck_1116_; 
v_a_1058_ = lean_ctor_get(v_x_1047_, 0);
v_isSharedCheck_1116_ = !lean_is_exclusive(v_x_1047_);
if (v_isSharedCheck_1116_ == 0)
{
v___x_1060_ = v_x_1047_;
v_isShared_1061_ = v_isSharedCheck_1116_;
goto v_resetjp_1059_;
}
else
{
lean_inc(v_a_1058_);
lean_dec(v_x_1047_);
v___x_1060_ = lean_box(0);
v_isShared_1061_ = v_isSharedCheck_1116_;
goto v_resetjp_1059_;
}
v_resetjp_1059_:
{
if (lean_obj_tag(v_a_1058_) == 0)
{
lean_dec(v___x_1046_);
lean_dec_ref(v___f_1045_);
lean_dec_ref(v___f_1044_);
lean_dec_ref(v___f_1043_);
lean_dec_ref(v_config_1042_);
lean_dec(v_handler_1041_);
lean_dec_ref(v_inst_1040_);
lean_dec_ref(v___x_1039_);
lean_dec_ref(v___f_1038_);
lean_dec_ref(v_activeConnections_1037_);
lean_dec_ref(v___f_1036_);
lean_dec_ref(v___f_1035_);
if (v_permitAcquired_1028_ == 0)
{
lean_object* v___x_1062_; 
lean_del_object(v___x_1060_);
lean_dec_ref(v___f_1034_);
lean_dec(v_connectionLimit_1032_);
lean_inc_ref(v___y_1031_);
v___x_1062_ = lean_apply_3(v___f_1029_, v___x_1030_, v___y_1031_, lean_box(0));
return v___x_1062_;
}
else
{
if (lean_obj_tag(v_connectionLimit_1032_) == 1)
{
lean_object* v_val_1063_; lean_object* v___x_1065_; uint8_t v_isShared_1066_; uint8_t v_isSharedCheck_1076_; 
lean_dec_ref(v___f_1029_);
v_val_1063_ = lean_ctor_get(v_connectionLimit_1032_, 0);
v_isSharedCheck_1076_ = !lean_is_exclusive(v_connectionLimit_1032_);
if (v_isSharedCheck_1076_ == 0)
{
v___x_1065_ = v_connectionLimit_1032_;
v_isShared_1066_ = v_isSharedCheck_1076_;
goto v_resetjp_1064_;
}
else
{
lean_inc(v_val_1063_);
lean_dec(v_connectionLimit_1032_);
v___x_1065_ = lean_box(0);
v_isShared_1066_ = v_isSharedCheck_1076_;
goto v_resetjp_1064_;
}
v_resetjp_1064_:
{
lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1070_; 
v___x_1067_ = lean_unsigned_to_nat(0u);
v___x_1068_ = l_Std_Semaphore_release(v_val_1063_);
if (v_isShared_1061_ == 0)
{
lean_ctor_set(v___x_1060_, 0, v___x_1068_);
v___x_1070_ = v___x_1060_;
goto v_reusejp_1069_;
}
else
{
lean_object* v_reuseFailAlloc_1075_; 
v_reuseFailAlloc_1075_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1075_, 0, v___x_1068_);
v___x_1070_ = v_reuseFailAlloc_1075_;
goto v_reusejp_1069_;
}
v_reusejp_1069_:
{
lean_object* v___x_1072_; 
if (v_isShared_1066_ == 0)
{
lean_ctor_set_tag(v___x_1065_, 0);
lean_ctor_set(v___x_1065_, 0, v___x_1070_);
v___x_1072_ = v___x_1065_;
goto v_reusejp_1071_;
}
else
{
lean_object* v_reuseFailAlloc_1074_; 
v_reuseFailAlloc_1074_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1074_, 0, v___x_1070_);
v___x_1072_ = v_reuseFailAlloc_1074_;
goto v_reusejp_1071_;
}
v_reusejp_1071_:
{
lean_object* v___x_1073_; 
v___x_1073_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1067_, v___x_1033_, v___x_1072_, v___f_1034_);
return v___x_1073_;
}
}
}
}
else
{
lean_object* v___x_1077_; 
lean_del_object(v___x_1060_);
lean_dec_ref(v___f_1034_);
lean_dec(v_connectionLimit_1032_);
lean_inc_ref(v___y_1031_);
v___x_1077_ = lean_apply_3(v___f_1029_, v___x_1030_, v___y_1031_, lean_box(0));
return v___x_1077_;
}
}
}
else
{
lean_object* v_val_1078_; lean_object* v___x_1080_; uint8_t v_isShared_1081_; uint8_t v_isSharedCheck_1115_; 
lean_dec_ref(v___f_1034_);
lean_dec_ref(v___f_1029_);
v_val_1078_ = lean_ctor_get(v_a_1058_, 0);
v_isSharedCheck_1115_ = !lean_is_exclusive(v_a_1058_);
if (v_isSharedCheck_1115_ == 0)
{
v___x_1080_ = v_a_1058_;
v_isShared_1081_ = v_isSharedCheck_1115_;
goto v_resetjp_1079_;
}
else
{
lean_inc(v_val_1078_);
lean_dec(v_a_1058_);
v___x_1080_ = lean_box(0);
v_isShared_1081_ = v_isSharedCheck_1115_;
goto v_resetjp_1079_;
}
v_resetjp_1079_:
{
lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___f_1084_; lean_object* v___f_1085_; lean_object* v___x_1086_; lean_object* v___f_1087_; lean_object* v___x_1088_; lean_object* v_val_1090_; lean_object* v___x_1098_; 
v___x_1082_ = lean_box(v_permitAcquired_1028_);
v___x_1083_ = lean_box(v___x_1033_);
lean_inc(v_val_1078_);
v___f_1084_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__19___boxed), 19, 16);
lean_closure_set(v___f_1084_, 0, v___f_1035_);
lean_closure_set(v___f_1084_, 1, v___f_1036_);
lean_closure_set(v___f_1084_, 2, v_activeConnections_1037_);
lean_closure_set(v___f_1084_, 3, v___x_1082_);
lean_closure_set(v___f_1084_, 4, v___x_1030_);
lean_closure_set(v___f_1084_, 5, v_connectionLimit_1032_);
lean_closure_set(v___f_1084_, 6, v___x_1083_);
lean_closure_set(v___f_1084_, 7, v___f_1038_);
lean_closure_set(v___f_1084_, 8, v___x_1039_);
lean_closure_set(v___f_1084_, 9, v_inst_1040_);
lean_closure_set(v___f_1084_, 10, v_val_1078_);
lean_closure_set(v___f_1084_, 11, v_handler_1041_);
lean_closure_set(v___f_1084_, 12, v_config_1042_);
lean_closure_set(v___f_1084_, 13, v___f_1043_);
lean_closure_set(v___f_1084_, 14, v___f_1044_);
lean_closure_set(v___f_1084_, 15, v___f_1045_);
lean_inc_ref(v___y_1031_);
v___f_1085_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__20___boxed), 4, 2);
lean_closure_set(v___f_1085_, 0, v___f_1084_);
lean_closure_set(v___f_1085_, 1, v___y_1031_);
v___x_1086_ = lean_box(v___x_1033_);
lean_inc_ref(v___f_1085_);
v___f_1087_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__22___boxed), 6, 4);
lean_closure_set(v___f_1087_, 0, v___x_1086_);
lean_closure_set(v___f_1087_, 1, v___f_1085_);
lean_closure_set(v___f_1087_, 2, v___x_1046_);
lean_closure_set(v___f_1087_, 3, v___f_1085_);
v___x_1088_ = lean_unsigned_to_nat(0u);
v___x_1098_ = lean_uv_tcp_getpeername(v_val_1078_);
lean_dec(v_val_1078_);
if (lean_obj_tag(v___x_1098_) == 0)
{
lean_object* v_a_1099_; lean_object* v___x_1101_; uint8_t v_isShared_1102_; uint8_t v_isSharedCheck_1106_; 
v_a_1099_ = lean_ctor_get(v___x_1098_, 0);
v_isSharedCheck_1106_ = !lean_is_exclusive(v___x_1098_);
if (v_isSharedCheck_1106_ == 0)
{
v___x_1101_ = v___x_1098_;
v_isShared_1102_ = v_isSharedCheck_1106_;
goto v_resetjp_1100_;
}
else
{
lean_inc(v_a_1099_);
lean_dec(v___x_1098_);
v___x_1101_ = lean_box(0);
v_isShared_1102_ = v_isSharedCheck_1106_;
goto v_resetjp_1100_;
}
v_resetjp_1100_:
{
lean_object* v___x_1104_; 
if (v_isShared_1102_ == 0)
{
lean_ctor_set_tag(v___x_1101_, 1);
v___x_1104_ = v___x_1101_;
goto v_reusejp_1103_;
}
else
{
lean_object* v_reuseFailAlloc_1105_; 
v_reuseFailAlloc_1105_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1105_, 0, v_a_1099_);
v___x_1104_ = v_reuseFailAlloc_1105_;
goto v_reusejp_1103_;
}
v_reusejp_1103_:
{
v_val_1090_ = v___x_1104_;
goto v___jp_1089_;
}
}
}
else
{
lean_object* v_a_1107_; lean_object* v___x_1109_; uint8_t v_isShared_1110_; uint8_t v_isSharedCheck_1114_; 
v_a_1107_ = lean_ctor_get(v___x_1098_, 0);
v_isSharedCheck_1114_ = !lean_is_exclusive(v___x_1098_);
if (v_isSharedCheck_1114_ == 0)
{
v___x_1109_ = v___x_1098_;
v_isShared_1110_ = v_isSharedCheck_1114_;
goto v_resetjp_1108_;
}
else
{
lean_inc(v_a_1107_);
lean_dec(v___x_1098_);
v___x_1109_ = lean_box(0);
v_isShared_1110_ = v_isSharedCheck_1114_;
goto v_resetjp_1108_;
}
v_resetjp_1108_:
{
lean_object* v___x_1112_; 
if (v_isShared_1110_ == 0)
{
lean_ctor_set_tag(v___x_1109_, 0);
v___x_1112_ = v___x_1109_;
goto v_reusejp_1111_;
}
else
{
lean_object* v_reuseFailAlloc_1113_; 
v_reuseFailAlloc_1113_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1113_, 0, v_a_1107_);
v___x_1112_ = v_reuseFailAlloc_1113_;
goto v_reusejp_1111_;
}
v_reusejp_1111_:
{
v_val_1090_ = v___x_1112_;
goto v___jp_1089_;
}
}
}
v___jp_1089_:
{
lean_object* v___x_1092_; 
if (v_isShared_1061_ == 0)
{
lean_ctor_set(v___x_1060_, 0, v_val_1090_);
v___x_1092_ = v___x_1060_;
goto v_reusejp_1091_;
}
else
{
lean_object* v_reuseFailAlloc_1097_; 
v_reuseFailAlloc_1097_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1097_, 0, v_val_1090_);
v___x_1092_ = v_reuseFailAlloc_1097_;
goto v_reusejp_1091_;
}
v_reusejp_1091_:
{
lean_object* v___x_1094_; 
if (v_isShared_1081_ == 0)
{
lean_ctor_set_tag(v___x_1080_, 0);
lean_ctor_set(v___x_1080_, 0, v___x_1092_);
v___x_1094_ = v___x_1080_;
goto v_reusejp_1093_;
}
else
{
lean_object* v_reuseFailAlloc_1096_; 
v_reuseFailAlloc_1096_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1096_, 0, v___x_1092_);
v___x_1094_ = v_reuseFailAlloc_1096_;
goto v_reusejp_1093_;
}
v_reusejp_1093_:
{
lean_object* v___x_1095_; 
v___x_1095_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1088_, v___x_1033_, v___x_1094_, v___f_1087_);
return v___x_1095_;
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
lean_object* v_permitAcquired_1117_ = _args[0];
lean_object* v___f_1118_ = _args[1];
lean_object* v___x_1119_ = _args[2];
lean_object* v___y_1120_ = _args[3];
lean_object* v_connectionLimit_1121_ = _args[4];
lean_object* v___x_1122_ = _args[5];
lean_object* v___f_1123_ = _args[6];
lean_object* v___f_1124_ = _args[7];
lean_object* v___f_1125_ = _args[8];
lean_object* v_activeConnections_1126_ = _args[9];
lean_object* v___f_1127_ = _args[10];
lean_object* v___x_1128_ = _args[11];
lean_object* v_inst_1129_ = _args[12];
lean_object* v_handler_1130_ = _args[13];
lean_object* v_config_1131_ = _args[14];
lean_object* v___f_1132_ = _args[15];
lean_object* v___f_1133_ = _args[16];
lean_object* v___f_1134_ = _args[17];
lean_object* v___x_1135_ = _args[18];
lean_object* v_x_1136_ = _args[19];
lean_object* v___y_1137_ = _args[20];
_start:
{
uint8_t v_permitAcquired_boxed_1138_; uint8_t v___x_13468__boxed_1139_; lean_object* v_res_1140_; 
v_permitAcquired_boxed_1138_ = lean_unbox(v_permitAcquired_1117_);
v___x_13468__boxed_1139_ = lean_unbox(v___x_1122_);
v_res_1140_ = l_Std_Http_Server_serve___redArg___lam__21(v_permitAcquired_boxed_1138_, v___f_1118_, v___x_1119_, v___y_1120_, v_connectionLimit_1121_, v___x_13468__boxed_1139_, v___f_1123_, v___f_1124_, v___f_1125_, v_activeConnections_1126_, v___f_1127_, v___x_1128_, v_inst_1129_, v_handler_1130_, v_config_1131_, v___f_1132_, v___f_1133_, v___f_1134_, v___x_1135_, v_x_1136_);
lean_dec_ref(v___y_1120_);
return v_res_1140_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__23(lean_object* v_a_1141_, lean_object* v___f_1142_, lean_object* v___f_1143_, uint8_t v___x_1144_, lean_object* v___f_1145_, lean_object* v_x_1146_){
_start:
{
if (lean_obj_tag(v_x_1146_) == 0)
{
lean_object* v_a_1148_; lean_object* v___x_1150_; uint8_t v_isShared_1151_; uint8_t v_isSharedCheck_1156_; 
lean_dec_ref(v___f_1145_);
lean_dec_ref(v___f_1143_);
lean_dec_ref(v___f_1142_);
lean_dec(v_a_1141_);
v_a_1148_ = lean_ctor_get(v_x_1146_, 0);
v_isSharedCheck_1156_ = !lean_is_exclusive(v_x_1146_);
if (v_isSharedCheck_1156_ == 0)
{
v___x_1150_ = v_x_1146_;
v_isShared_1151_ = v_isSharedCheck_1156_;
goto v_resetjp_1149_;
}
else
{
lean_inc(v_a_1148_);
lean_dec(v_x_1146_);
v___x_1150_ = lean_box(0);
v_isShared_1151_ = v_isSharedCheck_1156_;
goto v_resetjp_1149_;
}
v_resetjp_1149_:
{
lean_object* v___x_1153_; 
if (v_isShared_1151_ == 0)
{
v___x_1153_ = v___x_1150_;
goto v_reusejp_1152_;
}
else
{
lean_object* v_reuseFailAlloc_1155_; 
v_reuseFailAlloc_1155_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1155_, 0, v_a_1148_);
v___x_1153_ = v_reuseFailAlloc_1155_;
goto v_reusejp_1152_;
}
v_reusejp_1152_:
{
lean_object* v___x_1154_; 
v___x_1154_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1154_, 0, v___x_1153_);
return v___x_1154_;
}
}
}
else
{
lean_object* v_a_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; 
v_a_1157_ = lean_ctor_get(v_x_1146_, 0);
lean_inc(v_a_1157_);
lean_dec_ref_known(v_x_1146_, 1);
v___x_1158_ = l_Std_Async_TCP_Socket_Server_acceptSelector(v_a_1141_);
v___x_1159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1159_, 0, v___x_1158_);
lean_ctor_set(v___x_1159_, 1, v___f_1142_);
v___x_1160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1160_, 0, v_a_1157_);
lean_ctor_set(v___x_1160_, 1, v___f_1143_);
v___x_1161_ = lean_unsigned_to_nat(2u);
v___x_1162_ = lean_mk_empty_array_with_capacity(v___x_1161_);
v___x_1163_ = lean_array_push(v___x_1162_, v___x_1159_);
v___x_1164_ = lean_array_push(v___x_1163_, v___x_1160_);
v___x_1165_ = lean_unsigned_to_nat(0u);
v___x_1166_ = l_Std_Async_Selectable_one___redArg(v___x_1164_);
v___x_1167_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1165_, v___x_1144_, v___x_1166_, v___f_1145_);
return v___x_1167_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__23___boxed(lean_object* v_a_1168_, lean_object* v___f_1169_, lean_object* v___f_1170_, lean_object* v___x_1171_, lean_object* v___f_1172_, lean_object* v_x_1173_, lean_object* v___y_1174_){
_start:
{
uint8_t v___x_13652__boxed_1175_; lean_object* v_res_1176_; 
v___x_13652__boxed_1175_ = lean_unbox(v___x_1171_);
v_res_1176_ = l_Std_Http_Server_serve___redArg___lam__23(v_a_1168_, v___f_1169_, v___f_1170_, v___x_13652__boxed_1175_, v___f_1172_, v_x_1173_);
return v_res_1176_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__24(lean_object* v___f_1177_, lean_object* v___x_1178_, lean_object* v_connectionLimit_1179_, uint8_t v___x_1180_, lean_object* v___f_1181_, lean_object* v___f_1182_, lean_object* v_activeConnections_1183_, lean_object* v___f_1184_, lean_object* v___x_1185_, lean_object* v_inst_1186_, lean_object* v_handler_1187_, lean_object* v_config_1188_, lean_object* v___f_1189_, lean_object* v___f_1190_, lean_object* v___f_1191_, lean_object* v___x_1192_, lean_object* v_a_1193_, lean_object* v___f_1194_, lean_object* v___f_1195_, lean_object* v___f_1196_, uint8_t v_permitAcquired_1197_, lean_object* v___y_1198_){
_start:
{
lean_object* v___f_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___f_1203_; lean_object* v___x_1204_; lean_object* v___f_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; 
lean_inc_ref_n(v___y_1198_, 3);
lean_inc_ref(v___f_1177_);
v___f_1200_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__9___boxed), 4, 2);
lean_closure_set(v___f_1200_, 0, v___f_1177_);
lean_closure_set(v___f_1200_, 1, v___y_1198_);
v___x_1201_ = lean_box(v_permitAcquired_1197_);
v___x_1202_ = lean_box(v___x_1180_);
v___f_1203_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__21___boxed), 21, 19);
lean_closure_set(v___f_1203_, 0, v___x_1201_);
lean_closure_set(v___f_1203_, 1, v___f_1177_);
lean_closure_set(v___f_1203_, 2, v___x_1178_);
lean_closure_set(v___f_1203_, 3, v___y_1198_);
lean_closure_set(v___f_1203_, 4, v_connectionLimit_1179_);
lean_closure_set(v___f_1203_, 5, v___x_1202_);
lean_closure_set(v___f_1203_, 6, v___f_1200_);
lean_closure_set(v___f_1203_, 7, v___f_1181_);
lean_closure_set(v___f_1203_, 8, v___f_1182_);
lean_closure_set(v___f_1203_, 9, v_activeConnections_1183_);
lean_closure_set(v___f_1203_, 10, v___f_1184_);
lean_closure_set(v___f_1203_, 11, v___x_1185_);
lean_closure_set(v___f_1203_, 12, v_inst_1186_);
lean_closure_set(v___f_1203_, 13, v_handler_1187_);
lean_closure_set(v___f_1203_, 14, v_config_1188_);
lean_closure_set(v___f_1203_, 15, v___f_1189_);
lean_closure_set(v___f_1203_, 16, v___f_1190_);
lean_closure_set(v___f_1203_, 17, v___f_1191_);
lean_closure_set(v___f_1203_, 18, v___x_1192_);
v___x_1204_ = lean_box(v___x_1180_);
v___f_1205_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__23___boxed), 7, 5);
lean_closure_set(v___f_1205_, 0, v_a_1193_);
lean_closure_set(v___f_1205_, 1, v___f_1194_);
lean_closure_set(v___f_1205_, 2, v___f_1195_);
lean_closure_set(v___f_1205_, 3, v___x_1204_);
lean_closure_set(v___f_1205_, 4, v___f_1203_);
v___x_1206_ = lean_unsigned_to_nat(0u);
v___x_1207_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1207_, 0, v___y_1198_);
v___x_1208_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1208_, 0, v___x_1207_);
v___x_1209_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1206_, v___x_1180_, v___x_1208_, v___f_1196_);
v___x_1210_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1206_, v___x_1180_, v___x_1209_, v___f_1205_);
return v___x_1210_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__24___boxed(lean_object** _args){
lean_object* v___f_1211_ = _args[0];
lean_object* v___x_1212_ = _args[1];
lean_object* v_connectionLimit_1213_ = _args[2];
lean_object* v___x_1214_ = _args[3];
lean_object* v___f_1215_ = _args[4];
lean_object* v___f_1216_ = _args[5];
lean_object* v_activeConnections_1217_ = _args[6];
lean_object* v___f_1218_ = _args[7];
lean_object* v___x_1219_ = _args[8];
lean_object* v_inst_1220_ = _args[9];
lean_object* v_handler_1221_ = _args[10];
lean_object* v_config_1222_ = _args[11];
lean_object* v___f_1223_ = _args[12];
lean_object* v___f_1224_ = _args[13];
lean_object* v___f_1225_ = _args[14];
lean_object* v___x_1226_ = _args[15];
lean_object* v_a_1227_ = _args[16];
lean_object* v___f_1228_ = _args[17];
lean_object* v___f_1229_ = _args[18];
lean_object* v___f_1230_ = _args[19];
lean_object* v_permitAcquired_1231_ = _args[20];
lean_object* v___y_1232_ = _args[21];
lean_object* v___y_1233_ = _args[22];
_start:
{
uint8_t v___x_13712__boxed_1234_; uint8_t v_permitAcquired_boxed_1235_; lean_object* v_res_1236_; 
v___x_13712__boxed_1234_ = lean_unbox(v___x_1214_);
v_permitAcquired_boxed_1235_ = lean_unbox(v_permitAcquired_1231_);
v_res_1236_ = l_Std_Http_Server_serve___redArg___lam__24(v___f_1211_, v___x_1212_, v_connectionLimit_1213_, v___x_13712__boxed_1234_, v___f_1215_, v___f_1216_, v_activeConnections_1217_, v___f_1218_, v___x_1219_, v_inst_1220_, v_handler_1221_, v_config_1222_, v___f_1223_, v___f_1224_, v___f_1225_, v___x_1226_, v_a_1227_, v___f_1228_, v___f_1229_, v___f_1230_, v_permitAcquired_boxed_1235_, v___y_1232_);
lean_dec_ref(v___y_1232_);
return v_res_1236_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__25(lean_object* v___f_1237_, lean_object* v___y_1238_, lean_object* v_x_1239_){
_start:
{
if (lean_obj_tag(v_x_1239_) == 0)
{
lean_object* v_a_1241_; lean_object* v___x_1243_; uint8_t v_isShared_1244_; uint8_t v_isSharedCheck_1249_; 
lean_dec_ref(v___y_1238_);
lean_dec_ref(v___f_1237_);
v_a_1241_ = lean_ctor_get(v_x_1239_, 0);
v_isSharedCheck_1249_ = !lean_is_exclusive(v_x_1239_);
if (v_isSharedCheck_1249_ == 0)
{
v___x_1243_ = v_x_1239_;
v_isShared_1244_ = v_isSharedCheck_1249_;
goto v_resetjp_1242_;
}
else
{
lean_inc(v_a_1241_);
lean_dec(v_x_1239_);
v___x_1243_ = lean_box(0);
v_isShared_1244_ = v_isSharedCheck_1249_;
goto v_resetjp_1242_;
}
v_resetjp_1242_:
{
lean_object* v___x_1246_; 
if (v_isShared_1244_ == 0)
{
v___x_1246_ = v___x_1243_;
goto v_reusejp_1245_;
}
else
{
lean_object* v_reuseFailAlloc_1248_; 
v_reuseFailAlloc_1248_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1248_, 0, v_a_1241_);
v___x_1246_ = v_reuseFailAlloc_1248_;
goto v_reusejp_1245_;
}
v_reusejp_1245_:
{
lean_object* v___x_1247_; 
v___x_1247_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1247_, 0, v___x_1246_);
return v___x_1247_;
}
}
}
else
{
lean_object* v_a_1250_; lean_object* v___x_1251_; 
v_a_1250_ = lean_ctor_get(v_x_1239_, 0);
lean_inc(v_a_1250_);
lean_dec_ref_known(v_x_1239_, 1);
v___x_1251_ = lean_apply_3(v___f_1237_, v_a_1250_, v___y_1238_, lean_box(0));
return v___x_1251_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__25___boxed(lean_object* v___f_1252_, lean_object* v___y_1253_, lean_object* v_x_1254_, lean_object* v___y_1255_){
_start:
{
lean_object* v_res_1256_; 
v_res_1256_ = l_Std_Http_Server_serve___redArg___lam__25(v___f_1252_, v___y_1253_, v_x_1254_);
return v_res_1256_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__27(uint8_t v___x_1257_, uint8_t v___x_1258_, lean_object* v___f_1259_, lean_object* v_x_1260_){
_start:
{
if (lean_obj_tag(v_x_1260_) == 0)
{
lean_object* v_a_1262_; lean_object* v___x_1264_; uint8_t v_isShared_1265_; uint8_t v_isSharedCheck_1270_; 
lean_dec_ref(v___f_1259_);
v_a_1262_ = lean_ctor_get(v_x_1260_, 0);
v_isSharedCheck_1270_ = !lean_is_exclusive(v_x_1260_);
if (v_isSharedCheck_1270_ == 0)
{
v___x_1264_ = v_x_1260_;
v_isShared_1265_ = v_isSharedCheck_1270_;
goto v_resetjp_1263_;
}
else
{
lean_inc(v_a_1262_);
lean_dec(v_x_1260_);
v___x_1264_ = lean_box(0);
v_isShared_1265_ = v_isSharedCheck_1270_;
goto v_resetjp_1263_;
}
v_resetjp_1263_:
{
lean_object* v___x_1267_; 
if (v_isShared_1265_ == 0)
{
v___x_1267_ = v___x_1264_;
goto v_reusejp_1266_;
}
else
{
lean_object* v_reuseFailAlloc_1269_; 
v_reuseFailAlloc_1269_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1269_, 0, v_a_1262_);
v___x_1267_ = v_reuseFailAlloc_1269_;
goto v_reusejp_1266_;
}
v_reusejp_1266_:
{
lean_object* v___x_1268_; 
v___x_1268_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1268_, 0, v___x_1267_);
return v___x_1268_;
}
}
}
else
{
lean_object* v___x_1272_; uint8_t v_isShared_1273_; uint8_t v_isSharedCheck_1281_; 
v_isSharedCheck_1281_ = !lean_is_exclusive(v_x_1260_);
if (v_isSharedCheck_1281_ == 0)
{
lean_object* v_unused_1282_; 
v_unused_1282_ = lean_ctor_get(v_x_1260_, 0);
lean_dec(v_unused_1282_);
v___x_1272_ = v_x_1260_;
v_isShared_1273_ = v_isSharedCheck_1281_;
goto v_resetjp_1271_;
}
else
{
lean_dec(v_x_1260_);
v___x_1272_ = lean_box(0);
v_isShared_1273_ = v_isSharedCheck_1281_;
goto v_resetjp_1271_;
}
v_resetjp_1271_:
{
lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1277_; 
v___x_1274_ = lean_unsigned_to_nat(0u);
v___x_1275_ = lean_box(v___x_1257_);
if (v_isShared_1273_ == 0)
{
lean_ctor_set(v___x_1272_, 0, v___x_1275_);
v___x_1277_ = v___x_1272_;
goto v_reusejp_1276_;
}
else
{
lean_object* v_reuseFailAlloc_1280_; 
v_reuseFailAlloc_1280_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1280_, 0, v___x_1275_);
v___x_1277_ = v_reuseFailAlloc_1280_;
goto v_reusejp_1276_;
}
v_reusejp_1276_:
{
lean_object* v___x_1278_; lean_object* v___x_1279_; 
v___x_1278_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1278_, 0, v___x_1277_);
v___x_1279_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1274_, v___x_1258_, v___x_1278_, v___f_1259_);
return v___x_1279_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__27___boxed(lean_object* v___x_1283_, lean_object* v___x_1284_, lean_object* v___f_1285_, lean_object* v_x_1286_, lean_object* v___y_1287_){
_start:
{
uint8_t v___x_13820__boxed_1288_; uint8_t v___x_13821__boxed_1289_; lean_object* v_res_1290_; 
v___x_13820__boxed_1288_ = lean_unbox(v___x_1283_);
v___x_13821__boxed_1289_ = lean_unbox(v___x_1284_);
v_res_1290_ = l_Std_Http_Server_serve___redArg___lam__27(v___x_13820__boxed_1288_, v___x_13821__boxed_1289_, v___f_1285_, v_x_1286_);
return v_res_1290_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__26(lean_object* v___f_1291_, uint8_t v___x_1292_, uint8_t v___x_1293_, lean_object* v___f_1294_, lean_object* v_x_1295_){
_start:
{
if (lean_obj_tag(v_x_1295_) == 0)
{
lean_object* v_a_1297_; lean_object* v___x_1299_; uint8_t v_isShared_1300_; uint8_t v_isSharedCheck_1305_; 
lean_dec_ref(v___f_1294_);
lean_dec_ref(v___f_1291_);
v_a_1297_ = lean_ctor_get(v_x_1295_, 0);
v_isSharedCheck_1305_ = !lean_is_exclusive(v_x_1295_);
if (v_isSharedCheck_1305_ == 0)
{
v___x_1299_ = v_x_1295_;
v_isShared_1300_ = v_isSharedCheck_1305_;
goto v_resetjp_1298_;
}
else
{
lean_inc(v_a_1297_);
lean_dec(v_x_1295_);
v___x_1299_ = lean_box(0);
v_isShared_1300_ = v_isSharedCheck_1305_;
goto v_resetjp_1298_;
}
v_resetjp_1298_:
{
lean_object* v___x_1302_; 
if (v_isShared_1300_ == 0)
{
v___x_1302_ = v___x_1299_;
goto v_reusejp_1301_;
}
else
{
lean_object* v_reuseFailAlloc_1304_; 
v_reuseFailAlloc_1304_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1304_, 0, v_a_1297_);
v___x_1302_ = v_reuseFailAlloc_1304_;
goto v_reusejp_1301_;
}
v_reusejp_1301_:
{
lean_object* v___x_1303_; 
v___x_1303_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1303_, 0, v___x_1302_);
return v___x_1303_;
}
}
}
else
{
lean_object* v_a_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; 
v_a_1306_ = lean_ctor_get(v_x_1295_, 0);
lean_inc(v_a_1306_);
lean_dec_ref_known(v_x_1295_, 1);
v___x_1307_ = lean_unsigned_to_nat(0u);
v___x_1308_ = l_IO_Promise_result_x21___redArg(v_a_1306_);
lean_dec(v_a_1306_);
v___x_1309_ = lean_task_map(v___f_1291_, v___x_1308_, v___x_1307_, v___x_1292_);
v___x_1310_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1310_, 0, v___x_1309_);
v___x_1311_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1307_, v___x_1293_, v___x_1310_, v___f_1294_);
return v___x_1311_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__26___boxed(lean_object* v___f_1312_, lean_object* v___x_1313_, lean_object* v___x_1314_, lean_object* v___f_1315_, lean_object* v_x_1316_, lean_object* v___y_1317_){
_start:
{
uint8_t v___x_13879__boxed_1318_; uint8_t v___x_13880__boxed_1319_; lean_object* v_res_1320_; 
v___x_13879__boxed_1318_ = lean_unbox(v___x_1313_);
v___x_13880__boxed_1319_ = lean_unbox(v___x_1314_);
v_res_1320_ = l_Std_Http_Server_serve___redArg___lam__26(v___f_1312_, v___x_13879__boxed_1318_, v___x_13880__boxed_1319_, v___f_1315_, v_x_1316_);
return v_res_1320_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__28(lean_object* v_connectionLimit_1321_, uint8_t v___x_1322_, lean_object* v___f_1323_, lean_object* v___f_1324_, lean_object* v___f_1325_, lean_object* v_u_1326_, lean_object* v_b_1327_){
_start:
{
if (lean_obj_tag(v_connectionLimit_1321_) == 1)
{
lean_object* v_val_1329_; lean_object* v___x_1331_; uint8_t v_isShared_1332_; uint8_t v_isSharedCheck_1347_; 
lean_dec_ref(v___f_1325_);
v_val_1329_ = lean_ctor_get(v_connectionLimit_1321_, 0);
v_isSharedCheck_1347_ = !lean_is_exclusive(v_connectionLimit_1321_);
if (v_isSharedCheck_1347_ == 0)
{
v___x_1331_ = v_connectionLimit_1321_;
v_isShared_1332_ = v_isSharedCheck_1347_;
goto v_resetjp_1330_;
}
else
{
lean_inc(v_val_1329_);
lean_dec(v_connectionLimit_1321_);
v___x_1331_ = lean_box(0);
v_isShared_1332_ = v_isSharedCheck_1347_;
goto v_resetjp_1330_;
}
v_resetjp_1330_:
{
uint8_t v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___f_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___f_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1343_; 
v___x_1333_ = 1;
v___x_1334_ = lean_box(v___x_1333_);
v___x_1335_ = lean_box(v___x_1322_);
v___f_1336_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__27___boxed), 5, 3);
lean_closure_set(v___f_1336_, 0, v___x_1334_);
lean_closure_set(v___f_1336_, 1, v___x_1335_);
lean_closure_set(v___f_1336_, 2, v___f_1323_);
v___x_1337_ = lean_box(v___x_1333_);
v___x_1338_ = lean_box(v___x_1322_);
v___f_1339_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__26___boxed), 6, 4);
lean_closure_set(v___f_1339_, 0, v___f_1324_);
lean_closure_set(v___f_1339_, 1, v___x_1337_);
lean_closure_set(v___f_1339_, 2, v___x_1338_);
lean_closure_set(v___f_1339_, 3, v___f_1336_);
v___x_1340_ = lean_unsigned_to_nat(0u);
v___x_1341_ = l_Std_Semaphore_acquire(v_val_1329_);
if (v_isShared_1332_ == 0)
{
lean_ctor_set(v___x_1331_, 0, v___x_1341_);
v___x_1343_ = v___x_1331_;
goto v_reusejp_1342_;
}
else
{
lean_object* v_reuseFailAlloc_1346_; 
v_reuseFailAlloc_1346_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1346_, 0, v___x_1341_);
v___x_1343_ = v_reuseFailAlloc_1346_;
goto v_reusejp_1342_;
}
v_reusejp_1342_:
{
lean_object* v___x_1344_; lean_object* v___x_1345_; 
v___x_1344_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1344_, 0, v___x_1343_);
v___x_1345_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1340_, v___x_1322_, v___x_1344_, v___f_1339_);
return v___x_1345_;
}
}
}
else
{
lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; 
lean_dec_ref(v___f_1324_);
lean_dec_ref(v___f_1323_);
lean_dec(v_connectionLimit_1321_);
v___x_1348_ = lean_unsigned_to_nat(0u);
v___x_1349_ = lean_box(v___x_1322_);
v___x_1350_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1350_, 0, v___x_1349_);
v___x_1351_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1351_, 0, v___x_1350_);
v___x_1352_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1348_, v___x_1322_, v___x_1351_, v___f_1325_);
return v___x_1352_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__28___boxed(lean_object* v_connectionLimit_1353_, lean_object* v___x_1354_, lean_object* v___f_1355_, lean_object* v___f_1356_, lean_object* v___f_1357_, lean_object* v_u_1358_, lean_object* v_b_1359_, lean_object* v___y_1360_){
_start:
{
uint8_t v___x_13926__boxed_1361_; lean_object* v_res_1362_; 
v___x_13926__boxed_1361_ = lean_unbox(v___x_1354_);
v_res_1362_ = l_Std_Http_Server_serve___redArg___lam__28(v_connectionLimit_1353_, v___x_13926__boxed_1361_, v___f_1355_, v___f_1356_, v___f_1357_, v_u_1358_, v_b_1359_);
return v_res_1362_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__29(lean_object* v___f_1363_, lean_object* v_connectionLimit_1364_, uint8_t v___x_1365_, lean_object* v___f_1366_, lean_object* v___f_1367_, lean_object* v___x_1368_, lean_object* v___f_1369_, lean_object* v___y_1370_){
_start:
{
lean_object* v___f_1372_; lean_object* v___x_1373_; lean_object* v___f_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; 
v___f_1372_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__25___boxed), 4, 2);
lean_closure_set(v___f_1372_, 0, v___f_1363_);
lean_closure_set(v___f_1372_, 1, v___y_1370_);
v___x_1373_ = lean_box(v___x_1365_);
lean_inc_ref(v___f_1372_);
v___f_1374_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__28___boxed), 8, 5);
lean_closure_set(v___f_1374_, 0, v_connectionLimit_1364_);
lean_closure_set(v___f_1374_, 1, v___x_1373_);
lean_closure_set(v___f_1374_, 2, v___f_1372_);
lean_closure_set(v___f_1374_, 3, v___f_1366_);
lean_closure_set(v___f_1374_, 4, v___f_1372_);
v___x_1375_ = lean_unsigned_to_nat(0u);
v___x_1376_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_1367_, v___f_1374_, v___x_1375_, v___x_1368_, v___x_1368_);
v___x_1377_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1375_, v___x_1365_, v___x_1376_, v___f_1369_);
return v___x_1377_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__29___boxed(lean_object* v___f_1378_, lean_object* v_connectionLimit_1379_, lean_object* v___x_1380_, lean_object* v___f_1381_, lean_object* v___f_1382_, lean_object* v___x_1383_, lean_object* v___f_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_){
_start:
{
uint8_t v___x_13990__boxed_1387_; lean_object* v_res_1388_; 
v___x_13990__boxed_1387_ = lean_unbox(v___x_1380_);
v_res_1388_ = l_Std_Http_Server_serve___redArg___lam__29(v___f_1378_, v_connectionLimit_1379_, v___x_13990__boxed_1387_, v___f_1381_, v___f_1382_, v___x_1383_, v___f_1384_, v___y_1385_);
return v_res_1388_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__30(lean_object* v___f_1395_, lean_object* v___f_1396_, lean_object* v___x_1397_, lean_object* v_inst_1398_, lean_object* v_handler_1399_, lean_object* v_config_1400_, lean_object* v___f_1401_, lean_object* v___f_1402_, lean_object* v___x_1403_, lean_object* v_a_1404_, lean_object* v___f_1405_, lean_object* v___f_1406_, lean_object* v___f_1407_, lean_object* v___f_1408_, lean_object* v___f_1409_, lean_object* v_x_1410_){
_start:
{
if (lean_obj_tag(v_x_1410_) == 0)
{
lean_object* v___x_1412_; 
lean_dec_ref(v___f_1409_);
lean_dec_ref(v___f_1408_);
lean_dec_ref(v___f_1407_);
lean_dec_ref(v___f_1406_);
lean_dec_ref(v___f_1405_);
lean_dec(v_a_1404_);
lean_dec(v___x_1403_);
lean_dec_ref(v___f_1402_);
lean_dec_ref(v___f_1401_);
lean_dec_ref(v_config_1400_);
lean_dec(v_handler_1399_);
lean_dec_ref(v_inst_1398_);
lean_dec_ref(v___x_1397_);
lean_dec_ref(v___f_1396_);
lean_dec_ref(v___f_1395_);
v___x_1412_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1412_, 0, v_x_1410_);
return v___x_1412_;
}
else
{
lean_object* v_a_1413_; lean_object* v_context_1414_; lean_object* v_activeConnections_1415_; lean_object* v_connectionLimit_1416_; lean_object* v_shutdownDone_1417_; lean_object* v___f_1418_; lean_object* v___f_1419_; lean_object* v___f_1420_; uint8_t v___x_1421_; lean_object* v___x_1422_; lean_object* v___f_1423_; lean_object* v___f_1424_; lean_object* v___f_1425_; lean_object* v___x_1426_; lean_object* v___f_1427_; lean_object* v___x_1428_; lean_object* v___f_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; 
v_a_1413_ = lean_ctor_get(v_x_1410_, 0);
lean_inc(v_a_1413_);
v_context_1414_ = lean_ctor_get(v_a_1413_, 0);
lean_inc_ref_n(v_context_1414_, 2);
v_activeConnections_1415_ = lean_ctor_get(v_a_1413_, 1);
v_connectionLimit_1416_ = lean_ctor_get(v_a_1413_, 2);
v_shutdownDone_1417_ = lean_ctor_get(v_a_1413_, 3);
v___f_1418_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__5___boxed), 3, 1);
lean_closure_set(v___f_1418_, 0, v_x_1410_);
lean_inc_ref(v_shutdownDone_1417_);
v___f_1419_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__3___boxed), 4, 2);
lean_closure_set(v___f_1419_, 0, v_context_1414_);
lean_closure_set(v___f_1419_, 1, v_shutdownDone_1417_);
v___f_1420_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__4___boxed), 5, 1);
lean_closure_set(v___f_1420_, 0, v___f_1419_);
v___x_1421_ = 0;
v___x_1422_ = lean_box(0);
v___f_1423_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___lam__30___closed__0));
v___f_1424_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___lam__30___closed__1));
v___f_1425_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___lam__30___closed__2));
v___x_1426_ = lean_box(v___x_1421_);
lean_inc_ref(v_activeConnections_1415_);
lean_inc_n(v_connectionLimit_1416_, 2);
v___f_1427_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__24___boxed), 23, 20);
lean_closure_set(v___f_1427_, 0, v___f_1424_);
lean_closure_set(v___f_1427_, 1, v___x_1422_);
lean_closure_set(v___f_1427_, 2, v_connectionLimit_1416_);
lean_closure_set(v___f_1427_, 3, v___x_1426_);
lean_closure_set(v___f_1427_, 4, v___f_1395_);
lean_closure_set(v___f_1427_, 5, v___f_1420_);
lean_closure_set(v___f_1427_, 6, v_activeConnections_1415_);
lean_closure_set(v___f_1427_, 7, v___f_1396_);
lean_closure_set(v___f_1427_, 8, v___x_1397_);
lean_closure_set(v___f_1427_, 9, v_inst_1398_);
lean_closure_set(v___f_1427_, 10, v_handler_1399_);
lean_closure_set(v___f_1427_, 11, v_config_1400_);
lean_closure_set(v___f_1427_, 12, v___f_1401_);
lean_closure_set(v___f_1427_, 13, v___f_1402_);
lean_closure_set(v___f_1427_, 14, v___f_1425_);
lean_closure_set(v___f_1427_, 15, v___x_1403_);
lean_closure_set(v___f_1427_, 16, v_a_1404_);
lean_closure_set(v___f_1427_, 17, v___f_1405_);
lean_closure_set(v___f_1427_, 18, v___f_1406_);
lean_closure_set(v___f_1427_, 19, v___f_1407_);
v___x_1428_ = lean_box(v___x_1421_);
v___f_1429_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__29___boxed), 9, 7);
lean_closure_set(v___f_1429_, 0, v___f_1427_);
lean_closure_set(v___f_1429_, 1, v_connectionLimit_1416_);
lean_closure_set(v___f_1429_, 2, v___x_1428_);
lean_closure_set(v___f_1429_, 3, v___f_1408_);
lean_closure_set(v___f_1429_, 4, v___f_1423_);
lean_closure_set(v___f_1429_, 5, v___x_1422_);
lean_closure_set(v___f_1429_, 6, v___f_1409_);
v___x_1430_ = lean_box(v___x_1421_);
v___x_1431_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___boxed), 6, 5);
lean_closure_set(v___x_1431_, 0, lean_box(0));
lean_closure_set(v___x_1431_, 1, v_a_1413_);
lean_closure_set(v___x_1431_, 2, v___x_1430_);
lean_closure_set(v___x_1431_, 3, v___f_1429_);
lean_closure_set(v___x_1431_, 4, v_context_1414_);
v___x_1432_ = lean_unsigned_to_nat(0u);
v___x_1433_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1433_, 0, lean_box(0));
lean_closure_set(v___x_1433_, 1, v___x_1431_);
v___x_1434_ = lean_io_as_task(v___x_1433_, v___x_1432_);
lean_dec_ref(v___x_1434_);
v___x_1435_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___lam__0___closed__1));
v___x_1436_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1432_, v___x_1421_, v___x_1435_, v___f_1418_);
return v___x_1436_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__30___boxed(lean_object** _args){
lean_object* v___f_1437_ = _args[0];
lean_object* v___f_1438_ = _args[1];
lean_object* v___x_1439_ = _args[2];
lean_object* v_inst_1440_ = _args[3];
lean_object* v_handler_1441_ = _args[4];
lean_object* v_config_1442_ = _args[5];
lean_object* v___f_1443_ = _args[6];
lean_object* v___f_1444_ = _args[7];
lean_object* v___x_1445_ = _args[8];
lean_object* v_a_1446_ = _args[9];
lean_object* v___f_1447_ = _args[10];
lean_object* v___f_1448_ = _args[11];
lean_object* v___f_1449_ = _args[12];
lean_object* v___f_1450_ = _args[13];
lean_object* v___f_1451_ = _args[14];
lean_object* v_x_1452_ = _args[15];
lean_object* v___y_1453_ = _args[16];
_start:
{
lean_object* v_res_1454_; 
v_res_1454_ = l_Std_Http_Server_serve___redArg___lam__30(v___f_1437_, v___f_1438_, v___x_1439_, v_inst_1440_, v_handler_1441_, v_config_1442_, v___f_1443_, v___f_1444_, v___x_1445_, v_a_1446_, v___f_1447_, v___f_1448_, v___f_1449_, v___f_1450_, v___f_1451_, v_x_1452_);
return v_res_1454_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__31(lean_object* v___f_1455_, lean_object* v_config_1456_, lean_object* v_x_1457_){
_start:
{
if (lean_obj_tag(v_x_1457_) == 0)
{
lean_object* v_a_1459_; lean_object* v___x_1461_; uint8_t v_isShared_1462_; uint8_t v_isSharedCheck_1467_; 
lean_dec_ref(v_config_1456_);
lean_dec_ref(v___f_1455_);
v_a_1459_ = lean_ctor_get(v_x_1457_, 0);
v_isSharedCheck_1467_ = !lean_is_exclusive(v_x_1457_);
if (v_isSharedCheck_1467_ == 0)
{
v___x_1461_ = v_x_1457_;
v_isShared_1462_ = v_isSharedCheck_1467_;
goto v_resetjp_1460_;
}
else
{
lean_inc(v_a_1459_);
lean_dec(v_x_1457_);
v___x_1461_ = lean_box(0);
v_isShared_1462_ = v_isSharedCheck_1467_;
goto v_resetjp_1460_;
}
v_resetjp_1460_:
{
lean_object* v___x_1464_; 
if (v_isShared_1462_ == 0)
{
v___x_1464_ = v___x_1461_;
goto v_reusejp_1463_;
}
else
{
lean_object* v_reuseFailAlloc_1466_; 
v_reuseFailAlloc_1466_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1466_, 0, v_a_1459_);
v___x_1464_ = v_reuseFailAlloc_1466_;
goto v_reusejp_1463_;
}
v_reusejp_1463_:
{
lean_object* v___x_1465_; 
v___x_1465_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1465_, 0, v___x_1464_);
return v___x_1465_;
}
}
}
else
{
lean_object* v_a_1468_; lean_object* v___x_1470_; uint8_t v_isShared_1471_; uint8_t v_isSharedCheck_1484_; 
v_a_1468_ = lean_ctor_get(v_x_1457_, 0);
v_isSharedCheck_1484_ = !lean_is_exclusive(v_x_1457_);
if (v_isSharedCheck_1484_ == 0)
{
v___x_1470_ = v_x_1457_;
v_isShared_1471_ = v_isSharedCheck_1484_;
goto v_resetjp_1469_;
}
else
{
lean_inc(v_a_1468_);
lean_dec(v_x_1457_);
v___x_1470_ = lean_box(0);
v_isShared_1471_ = v_isSharedCheck_1484_;
goto v_resetjp_1469_;
}
v_resetjp_1469_:
{
lean_object* v___x_1472_; lean_object* v___x_1473_; uint8_t v___x_1474_; lean_object* v_val_1476_; lean_object* v___x_1479_; lean_object* v_a_1480_; lean_object* v___x_1482_; 
v___x_1472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1472_, 0, v_a_1468_);
v___x_1473_ = lean_unsigned_to_nat(0u);
v___x_1474_ = 0;
v___x_1479_ = l_Std_Http_Server_new(v_config_1456_, v___x_1472_);
v_a_1480_ = lean_ctor_get(v___x_1479_, 0);
lean_inc(v_a_1480_);
lean_dec_ref(v___x_1479_);
if (v_isShared_1471_ == 0)
{
lean_ctor_set(v___x_1470_, 0, v_a_1480_);
v___x_1482_ = v___x_1470_;
goto v_reusejp_1481_;
}
else
{
lean_object* v_reuseFailAlloc_1483_; 
v_reuseFailAlloc_1483_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1483_, 0, v_a_1480_);
v___x_1482_ = v_reuseFailAlloc_1483_;
goto v_reusejp_1481_;
}
v___jp_1475_:
{
lean_object* v___x_1477_; lean_object* v___x_1478_; 
v___x_1477_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1477_, 0, v_val_1476_);
v___x_1478_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1473_, v___x_1474_, v___x_1477_, v___f_1455_);
return v___x_1478_;
}
v_reusejp_1481_:
{
v_val_1476_ = v___x_1482_;
goto v___jp_1475_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__31___boxed(lean_object* v___f_1485_, lean_object* v_config_1486_, lean_object* v_x_1487_, lean_object* v___y_1488_){
_start:
{
lean_object* v_res_1489_; 
v_res_1489_ = l_Std_Http_Server_serve___redArg___lam__31(v___f_1485_, v_config_1486_, v_x_1487_);
return v_res_1489_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__32(lean_object* v___f_1490_, lean_object* v_a_1491_, lean_object* v_x_1492_){
_start:
{
if (lean_obj_tag(v_x_1492_) == 0)
{
lean_object* v_a_1494_; lean_object* v___x_1496_; uint8_t v_isShared_1497_; uint8_t v_isSharedCheck_1502_; 
lean_dec_ref(v___f_1490_);
v_a_1494_ = lean_ctor_get(v_x_1492_, 0);
v_isSharedCheck_1502_ = !lean_is_exclusive(v_x_1492_);
if (v_isSharedCheck_1502_ == 0)
{
v___x_1496_ = v_x_1492_;
v_isShared_1497_ = v_isSharedCheck_1502_;
goto v_resetjp_1495_;
}
else
{
lean_inc(v_a_1494_);
lean_dec(v_x_1492_);
v___x_1496_ = lean_box(0);
v_isShared_1497_ = v_isSharedCheck_1502_;
goto v_resetjp_1495_;
}
v_resetjp_1495_:
{
lean_object* v___x_1499_; 
if (v_isShared_1497_ == 0)
{
v___x_1499_ = v___x_1496_;
goto v_reusejp_1498_;
}
else
{
lean_object* v_reuseFailAlloc_1501_; 
v_reuseFailAlloc_1501_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1501_, 0, v_a_1494_);
v___x_1499_ = v_reuseFailAlloc_1501_;
goto v_reusejp_1498_;
}
v_reusejp_1498_:
{
lean_object* v___x_1500_; 
v___x_1500_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1500_, 0, v___x_1499_);
return v___x_1500_;
}
}
}
else
{
lean_object* v___x_1504_; uint8_t v_isShared_1505_; uint8_t v_isSharedCheck_1521_; 
v_isSharedCheck_1521_ = !lean_is_exclusive(v_x_1492_);
if (v_isSharedCheck_1521_ == 0)
{
lean_object* v_unused_1522_; 
v_unused_1522_ = lean_ctor_get(v_x_1492_, 0);
lean_dec(v_unused_1522_);
v___x_1504_ = v_x_1492_;
v_isShared_1505_ = v_isSharedCheck_1521_;
goto v_resetjp_1503_;
}
else
{
lean_dec(v_x_1492_);
v___x_1504_ = lean_box(0);
v_isShared_1505_ = v_isSharedCheck_1521_;
goto v_resetjp_1503_;
}
v_resetjp_1503_:
{
lean_object* v___x_1506_; uint8_t v___x_1507_; lean_object* v_val_1509_; lean_object* v___x_1512_; 
v___x_1506_ = lean_unsigned_to_nat(0u);
v___x_1507_ = 0;
v___x_1512_ = lean_uv_tcp_getsockname(v_a_1491_);
if (lean_obj_tag(v___x_1512_) == 0)
{
lean_object* v_a_1513_; lean_object* v___x_1515_; 
v_a_1513_ = lean_ctor_get(v___x_1512_, 0);
lean_inc(v_a_1513_);
lean_dec_ref_known(v___x_1512_, 1);
if (v_isShared_1505_ == 0)
{
lean_ctor_set(v___x_1504_, 0, v_a_1513_);
v___x_1515_ = v___x_1504_;
goto v_reusejp_1514_;
}
else
{
lean_object* v_reuseFailAlloc_1516_; 
v_reuseFailAlloc_1516_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1516_, 0, v_a_1513_);
v___x_1515_ = v_reuseFailAlloc_1516_;
goto v_reusejp_1514_;
}
v_reusejp_1514_:
{
v_val_1509_ = v___x_1515_;
goto v___jp_1508_;
}
}
else
{
lean_object* v_a_1517_; lean_object* v___x_1519_; 
v_a_1517_ = lean_ctor_get(v___x_1512_, 0);
lean_inc(v_a_1517_);
lean_dec_ref_known(v___x_1512_, 1);
if (v_isShared_1505_ == 0)
{
lean_ctor_set_tag(v___x_1504_, 0);
lean_ctor_set(v___x_1504_, 0, v_a_1517_);
v___x_1519_ = v___x_1504_;
goto v_reusejp_1518_;
}
else
{
lean_object* v_reuseFailAlloc_1520_; 
v_reuseFailAlloc_1520_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1520_, 0, v_a_1517_);
v___x_1519_ = v_reuseFailAlloc_1520_;
goto v_reusejp_1518_;
}
v_reusejp_1518_:
{
v_val_1509_ = v___x_1519_;
goto v___jp_1508_;
}
}
v___jp_1508_:
{
lean_object* v___x_1510_; lean_object* v___x_1511_; 
v___x_1510_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1510_, 0, v_val_1509_);
v___x_1511_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1506_, v___x_1507_, v___x_1510_, v___f_1490_);
return v___x_1511_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__32___boxed(lean_object* v___f_1523_, lean_object* v_a_1524_, lean_object* v_x_1525_, lean_object* v___y_1526_){
_start:
{
lean_object* v_res_1527_; 
v_res_1527_ = l_Std_Http_Server_serve___redArg___lam__32(v___f_1523_, v_a_1524_, v_x_1525_);
lean_dec(v_a_1524_);
return v_res_1527_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__33(lean_object* v___f_1528_, lean_object* v_a_1529_, lean_object* v_x_1530_){
_start:
{
if (lean_obj_tag(v_x_1530_) == 0)
{
lean_object* v_a_1532_; lean_object* v___x_1534_; uint8_t v_isShared_1535_; uint8_t v_isSharedCheck_1540_; 
lean_dec_ref(v___f_1528_);
v_a_1532_ = lean_ctor_get(v_x_1530_, 0);
v_isSharedCheck_1540_ = !lean_is_exclusive(v_x_1530_);
if (v_isSharedCheck_1540_ == 0)
{
v___x_1534_ = v_x_1530_;
v_isShared_1535_ = v_isSharedCheck_1540_;
goto v_resetjp_1533_;
}
else
{
lean_inc(v_a_1532_);
lean_dec(v_x_1530_);
v___x_1534_ = lean_box(0);
v_isShared_1535_ = v_isSharedCheck_1540_;
goto v_resetjp_1533_;
}
v_resetjp_1533_:
{
lean_object* v___x_1537_; 
if (v_isShared_1535_ == 0)
{
v___x_1537_ = v___x_1534_;
goto v_reusejp_1536_;
}
else
{
lean_object* v_reuseFailAlloc_1539_; 
v_reuseFailAlloc_1539_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1539_, 0, v_a_1532_);
v___x_1537_ = v_reuseFailAlloc_1539_;
goto v_reusejp_1536_;
}
v_reusejp_1536_:
{
lean_object* v___x_1538_; 
v___x_1538_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1538_, 0, v___x_1537_);
return v___x_1538_;
}
}
}
else
{
lean_object* v___x_1542_; uint8_t v_isShared_1543_; uint8_t v_isSharedCheck_1559_; 
v_isSharedCheck_1559_ = !lean_is_exclusive(v_x_1530_);
if (v_isSharedCheck_1559_ == 0)
{
lean_object* v_unused_1560_; 
v_unused_1560_ = lean_ctor_get(v_x_1530_, 0);
lean_dec(v_unused_1560_);
v___x_1542_ = v_x_1530_;
v_isShared_1543_ = v_isSharedCheck_1559_;
goto v_resetjp_1541_;
}
else
{
lean_dec(v_x_1530_);
v___x_1542_ = lean_box(0);
v_isShared_1543_ = v_isSharedCheck_1559_;
goto v_resetjp_1541_;
}
v_resetjp_1541_:
{
lean_object* v___x_1544_; uint8_t v___x_1545_; lean_object* v_val_1547_; lean_object* v___x_1550_; 
v___x_1544_ = lean_unsigned_to_nat(0u);
v___x_1545_ = 0;
v___x_1550_ = lean_uv_tcp_nodelay(v_a_1529_);
if (lean_obj_tag(v___x_1550_) == 0)
{
lean_object* v_a_1551_; lean_object* v___x_1553_; 
v_a_1551_ = lean_ctor_get(v___x_1550_, 0);
lean_inc(v_a_1551_);
lean_dec_ref_known(v___x_1550_, 1);
if (v_isShared_1543_ == 0)
{
lean_ctor_set(v___x_1542_, 0, v_a_1551_);
v___x_1553_ = v___x_1542_;
goto v_reusejp_1552_;
}
else
{
lean_object* v_reuseFailAlloc_1554_; 
v_reuseFailAlloc_1554_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1554_, 0, v_a_1551_);
v___x_1553_ = v_reuseFailAlloc_1554_;
goto v_reusejp_1552_;
}
v_reusejp_1552_:
{
v_val_1547_ = v___x_1553_;
goto v___jp_1546_;
}
}
else
{
lean_object* v_a_1555_; lean_object* v___x_1557_; 
v_a_1555_ = lean_ctor_get(v___x_1550_, 0);
lean_inc(v_a_1555_);
lean_dec_ref_known(v___x_1550_, 1);
if (v_isShared_1543_ == 0)
{
lean_ctor_set_tag(v___x_1542_, 0);
lean_ctor_set(v___x_1542_, 0, v_a_1555_);
v___x_1557_ = v___x_1542_;
goto v_reusejp_1556_;
}
else
{
lean_object* v_reuseFailAlloc_1558_; 
v_reuseFailAlloc_1558_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1558_, 0, v_a_1555_);
v___x_1557_ = v_reuseFailAlloc_1558_;
goto v_reusejp_1556_;
}
v_reusejp_1556_:
{
v_val_1547_ = v___x_1557_;
goto v___jp_1546_;
}
}
v___jp_1546_:
{
lean_object* v___x_1548_; lean_object* v___x_1549_; 
v___x_1548_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1548_, 0, v_val_1547_);
v___x_1549_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1544_, v___x_1545_, v___x_1548_, v___f_1528_);
return v___x_1549_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__33___boxed(lean_object* v___f_1561_, lean_object* v_a_1562_, lean_object* v_x_1563_, lean_object* v___y_1564_){
_start:
{
lean_object* v_res_1565_; 
v_res_1565_ = l_Std_Http_Server_serve___redArg___lam__33(v___f_1561_, v_a_1562_, v_x_1563_);
lean_dec(v_a_1562_);
return v_res_1565_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__34(lean_object* v___f_1566_, lean_object* v_a_1567_, uint32_t v_backlog_1568_, lean_object* v_x_1569_){
_start:
{
if (lean_obj_tag(v_x_1569_) == 0)
{
lean_object* v_a_1571_; lean_object* v___x_1573_; uint8_t v_isShared_1574_; uint8_t v_isSharedCheck_1579_; 
lean_dec_ref(v___f_1566_);
v_a_1571_ = lean_ctor_get(v_x_1569_, 0);
v_isSharedCheck_1579_ = !lean_is_exclusive(v_x_1569_);
if (v_isSharedCheck_1579_ == 0)
{
v___x_1573_ = v_x_1569_;
v_isShared_1574_ = v_isSharedCheck_1579_;
goto v_resetjp_1572_;
}
else
{
lean_inc(v_a_1571_);
lean_dec(v_x_1569_);
v___x_1573_ = lean_box(0);
v_isShared_1574_ = v_isSharedCheck_1579_;
goto v_resetjp_1572_;
}
v_resetjp_1572_:
{
lean_object* v___x_1576_; 
if (v_isShared_1574_ == 0)
{
v___x_1576_ = v___x_1573_;
goto v_reusejp_1575_;
}
else
{
lean_object* v_reuseFailAlloc_1578_; 
v_reuseFailAlloc_1578_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1578_, 0, v_a_1571_);
v___x_1576_ = v_reuseFailAlloc_1578_;
goto v_reusejp_1575_;
}
v_reusejp_1575_:
{
lean_object* v___x_1577_; 
v___x_1577_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1577_, 0, v___x_1576_);
return v___x_1577_;
}
}
}
else
{
lean_object* v___x_1581_; uint8_t v_isShared_1582_; uint8_t v_isSharedCheck_1598_; 
v_isSharedCheck_1598_ = !lean_is_exclusive(v_x_1569_);
if (v_isSharedCheck_1598_ == 0)
{
lean_object* v_unused_1599_; 
v_unused_1599_ = lean_ctor_get(v_x_1569_, 0);
lean_dec(v_unused_1599_);
v___x_1581_ = v_x_1569_;
v_isShared_1582_ = v_isSharedCheck_1598_;
goto v_resetjp_1580_;
}
else
{
lean_dec(v_x_1569_);
v___x_1581_ = lean_box(0);
v_isShared_1582_ = v_isSharedCheck_1598_;
goto v_resetjp_1580_;
}
v_resetjp_1580_:
{
lean_object* v___x_1583_; uint8_t v___x_1584_; lean_object* v_val_1586_; lean_object* v___x_1589_; 
v___x_1583_ = lean_unsigned_to_nat(0u);
v___x_1584_ = 0;
v___x_1589_ = lean_uv_tcp_listen(v_a_1567_, v_backlog_1568_);
if (lean_obj_tag(v___x_1589_) == 0)
{
lean_object* v_a_1590_; lean_object* v___x_1592_; 
v_a_1590_ = lean_ctor_get(v___x_1589_, 0);
lean_inc(v_a_1590_);
lean_dec_ref_known(v___x_1589_, 1);
if (v_isShared_1582_ == 0)
{
lean_ctor_set(v___x_1581_, 0, v_a_1590_);
v___x_1592_ = v___x_1581_;
goto v_reusejp_1591_;
}
else
{
lean_object* v_reuseFailAlloc_1593_; 
v_reuseFailAlloc_1593_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1593_, 0, v_a_1590_);
v___x_1592_ = v_reuseFailAlloc_1593_;
goto v_reusejp_1591_;
}
v_reusejp_1591_:
{
v_val_1586_ = v___x_1592_;
goto v___jp_1585_;
}
}
else
{
lean_object* v_a_1594_; lean_object* v___x_1596_; 
v_a_1594_ = lean_ctor_get(v___x_1589_, 0);
lean_inc(v_a_1594_);
lean_dec_ref_known(v___x_1589_, 1);
if (v_isShared_1582_ == 0)
{
lean_ctor_set_tag(v___x_1581_, 0);
lean_ctor_set(v___x_1581_, 0, v_a_1594_);
v___x_1596_ = v___x_1581_;
goto v_reusejp_1595_;
}
else
{
lean_object* v_reuseFailAlloc_1597_; 
v_reuseFailAlloc_1597_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1597_, 0, v_a_1594_);
v___x_1596_ = v_reuseFailAlloc_1597_;
goto v_reusejp_1595_;
}
v_reusejp_1595_:
{
v_val_1586_ = v___x_1596_;
goto v___jp_1585_;
}
}
v___jp_1585_:
{
lean_object* v___x_1587_; lean_object* v___x_1588_; 
v___x_1587_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1587_, 0, v_val_1586_);
v___x_1588_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1583_, v___x_1584_, v___x_1587_, v___f_1566_);
return v___x_1588_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__34___boxed(lean_object* v___f_1600_, lean_object* v_a_1601_, lean_object* v_backlog_1602_, lean_object* v_x_1603_, lean_object* v___y_1604_){
_start:
{
uint32_t v_backlog_boxed_1605_; lean_object* v_res_1606_; 
v_backlog_boxed_1605_ = lean_unbox_uint32(v_backlog_1602_);
lean_dec(v_backlog_1602_);
v_res_1606_ = l_Std_Http_Server_serve___redArg___lam__34(v___f_1600_, v_a_1601_, v_backlog_boxed_1605_, v_x_1603_);
lean_dec(v_a_1601_);
return v_res_1606_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__35(lean_object* v___f_1607_, lean_object* v___f_1608_, lean_object* v___x_1609_, lean_object* v_inst_1610_, lean_object* v_handler_1611_, lean_object* v_config_1612_, lean_object* v___f_1613_, lean_object* v___f_1614_, lean_object* v___x_1615_, lean_object* v___f_1616_, lean_object* v___f_1617_, lean_object* v___f_1618_, lean_object* v___f_1619_, lean_object* v___f_1620_, uint32_t v_backlog_1621_, lean_object* v_addr_1622_, lean_object* v_x_1623_){
_start:
{
if (lean_obj_tag(v_x_1623_) == 0)
{
lean_object* v_a_1625_; lean_object* v___x_1627_; uint8_t v_isShared_1628_; uint8_t v_isSharedCheck_1633_; 
lean_dec_ref(v___f_1620_);
lean_dec_ref(v___f_1619_);
lean_dec_ref(v___f_1618_);
lean_dec_ref(v___f_1617_);
lean_dec_ref(v___f_1616_);
lean_dec(v___x_1615_);
lean_dec_ref(v___f_1614_);
lean_dec_ref(v___f_1613_);
lean_dec_ref(v_config_1612_);
lean_dec(v_handler_1611_);
lean_dec_ref(v_inst_1610_);
lean_dec_ref(v___x_1609_);
lean_dec_ref(v___f_1608_);
lean_dec_ref(v___f_1607_);
v_a_1625_ = lean_ctor_get(v_x_1623_, 0);
v_isSharedCheck_1633_ = !lean_is_exclusive(v_x_1623_);
if (v_isSharedCheck_1633_ == 0)
{
v___x_1627_ = v_x_1623_;
v_isShared_1628_ = v_isSharedCheck_1633_;
goto v_resetjp_1626_;
}
else
{
lean_inc(v_a_1625_);
lean_dec(v_x_1623_);
v___x_1627_ = lean_box(0);
v_isShared_1628_ = v_isSharedCheck_1633_;
goto v_resetjp_1626_;
}
v_resetjp_1626_:
{
lean_object* v___x_1630_; 
if (v_isShared_1628_ == 0)
{
v___x_1630_ = v___x_1627_;
goto v_reusejp_1629_;
}
else
{
lean_object* v_reuseFailAlloc_1632_; 
v_reuseFailAlloc_1632_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1632_, 0, v_a_1625_);
v___x_1630_ = v_reuseFailAlloc_1632_;
goto v_reusejp_1629_;
}
v_reusejp_1629_:
{
lean_object* v___x_1631_; 
v___x_1631_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1631_, 0, v___x_1630_);
return v___x_1631_;
}
}
}
else
{
lean_object* v_a_1634_; lean_object* v___x_1636_; uint8_t v_isShared_1637_; uint8_t v_isSharedCheck_1659_; 
v_a_1634_ = lean_ctor_get(v_x_1623_, 0);
v_isSharedCheck_1659_ = !lean_is_exclusive(v_x_1623_);
if (v_isSharedCheck_1659_ == 0)
{
v___x_1636_ = v_x_1623_;
v_isShared_1637_ = v_isSharedCheck_1659_;
goto v_resetjp_1635_;
}
else
{
lean_inc(v_a_1634_);
lean_dec(v_x_1623_);
v___x_1636_ = lean_box(0);
v_isShared_1637_ = v_isSharedCheck_1659_;
goto v_resetjp_1635_;
}
v_resetjp_1635_:
{
lean_object* v___f_1638_; lean_object* v___f_1639_; lean_object* v___f_1640_; lean_object* v___f_1641_; lean_object* v___x_1642_; lean_object* v___f_1643_; lean_object* v___x_1644_; uint8_t v___x_1645_; lean_object* v_val_1647_; lean_object* v___x_1650_; 
lean_inc_n(v_a_1634_, 4);
lean_inc_ref(v_config_1612_);
v___f_1638_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__30___boxed), 17, 15);
lean_closure_set(v___f_1638_, 0, v___f_1607_);
lean_closure_set(v___f_1638_, 1, v___f_1608_);
lean_closure_set(v___f_1638_, 2, v___x_1609_);
lean_closure_set(v___f_1638_, 3, v_inst_1610_);
lean_closure_set(v___f_1638_, 4, v_handler_1611_);
lean_closure_set(v___f_1638_, 5, v_config_1612_);
lean_closure_set(v___f_1638_, 6, v___f_1613_);
lean_closure_set(v___f_1638_, 7, v___f_1614_);
lean_closure_set(v___f_1638_, 8, v___x_1615_);
lean_closure_set(v___f_1638_, 9, v_a_1634_);
lean_closure_set(v___f_1638_, 10, v___f_1616_);
lean_closure_set(v___f_1638_, 11, v___f_1617_);
lean_closure_set(v___f_1638_, 12, v___f_1618_);
lean_closure_set(v___f_1638_, 13, v___f_1619_);
lean_closure_set(v___f_1638_, 14, v___f_1620_);
v___f_1639_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__31___boxed), 4, 2);
lean_closure_set(v___f_1639_, 0, v___f_1638_);
lean_closure_set(v___f_1639_, 1, v_config_1612_);
v___f_1640_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__32___boxed), 4, 2);
lean_closure_set(v___f_1640_, 0, v___f_1639_);
lean_closure_set(v___f_1640_, 1, v_a_1634_);
v___f_1641_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__33___boxed), 4, 2);
lean_closure_set(v___f_1641_, 0, v___f_1640_);
lean_closure_set(v___f_1641_, 1, v_a_1634_);
v___x_1642_ = lean_box_uint32(v_backlog_1621_);
v___f_1643_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__34___boxed), 5, 3);
lean_closure_set(v___f_1643_, 0, v___f_1641_);
lean_closure_set(v___f_1643_, 1, v_a_1634_);
lean_closure_set(v___f_1643_, 2, v___x_1642_);
v___x_1644_ = lean_unsigned_to_nat(0u);
v___x_1645_ = 0;
v___x_1650_ = lean_uv_tcp_bind(v_a_1634_, v_addr_1622_);
lean_dec(v_a_1634_);
if (lean_obj_tag(v___x_1650_) == 0)
{
lean_object* v_a_1651_; lean_object* v___x_1653_; 
v_a_1651_ = lean_ctor_get(v___x_1650_, 0);
lean_inc(v_a_1651_);
lean_dec_ref_known(v___x_1650_, 1);
if (v_isShared_1637_ == 0)
{
lean_ctor_set(v___x_1636_, 0, v_a_1651_);
v___x_1653_ = v___x_1636_;
goto v_reusejp_1652_;
}
else
{
lean_object* v_reuseFailAlloc_1654_; 
v_reuseFailAlloc_1654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1654_, 0, v_a_1651_);
v___x_1653_ = v_reuseFailAlloc_1654_;
goto v_reusejp_1652_;
}
v_reusejp_1652_:
{
v_val_1647_ = v___x_1653_;
goto v___jp_1646_;
}
}
else
{
lean_object* v_a_1655_; lean_object* v___x_1657_; 
v_a_1655_ = lean_ctor_get(v___x_1650_, 0);
lean_inc(v_a_1655_);
lean_dec_ref_known(v___x_1650_, 1);
if (v_isShared_1637_ == 0)
{
lean_ctor_set_tag(v___x_1636_, 0);
lean_ctor_set(v___x_1636_, 0, v_a_1655_);
v___x_1657_ = v___x_1636_;
goto v_reusejp_1656_;
}
else
{
lean_object* v_reuseFailAlloc_1658_; 
v_reuseFailAlloc_1658_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1658_, 0, v_a_1655_);
v___x_1657_ = v_reuseFailAlloc_1658_;
goto v_reusejp_1656_;
}
v_reusejp_1656_:
{
v_val_1647_ = v___x_1657_;
goto v___jp_1646_;
}
}
v___jp_1646_:
{
lean_object* v___x_1648_; lean_object* v___x_1649_; 
v___x_1648_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1648_, 0, v_val_1647_);
v___x_1649_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1644_, v___x_1645_, v___x_1648_, v___f_1643_);
return v___x_1649_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___lam__35___boxed(lean_object** _args){
lean_object* v___f_1660_ = _args[0];
lean_object* v___f_1661_ = _args[1];
lean_object* v___x_1662_ = _args[2];
lean_object* v_inst_1663_ = _args[3];
lean_object* v_handler_1664_ = _args[4];
lean_object* v_config_1665_ = _args[5];
lean_object* v___f_1666_ = _args[6];
lean_object* v___f_1667_ = _args[7];
lean_object* v___x_1668_ = _args[8];
lean_object* v___f_1669_ = _args[9];
lean_object* v___f_1670_ = _args[10];
lean_object* v___f_1671_ = _args[11];
lean_object* v___f_1672_ = _args[12];
lean_object* v___f_1673_ = _args[13];
lean_object* v_backlog_1674_ = _args[14];
lean_object* v_addr_1675_ = _args[15];
lean_object* v_x_1676_ = _args[16];
lean_object* v___y_1677_ = _args[17];
_start:
{
uint32_t v_backlog_boxed_1678_; lean_object* v_res_1679_; 
v_backlog_boxed_1678_ = lean_unbox_uint32(v_backlog_1674_);
lean_dec(v_backlog_1674_);
v_res_1679_ = l_Std_Http_Server_serve___redArg___lam__35(v___f_1660_, v___f_1661_, v___x_1662_, v_inst_1663_, v_handler_1664_, v_config_1665_, v___f_1666_, v___f_1667_, v___x_1668_, v___f_1669_, v___f_1670_, v___f_1671_, v___f_1672_, v___f_1673_, v_backlog_boxed_1678_, v_addr_1675_, v_x_1676_);
lean_dec_ref(v_addr_1675_);
return v_res_1679_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg(lean_object* v_inst_1686_, lean_object* v_addr_1687_, lean_object* v_handler_1688_, lean_object* v_config_1689_, uint32_t v_backlog_1690_){
_start:
{
lean_object* v___f_1692_; lean_object* v___f_1693_; lean_object* v___f_1694_; lean_object* v___f_1695_; lean_object* v___f_1696_; lean_object* v___f_1697_; lean_object* v___f_1698_; lean_object* v___f_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___f_1703_; lean_object* v___x_1704_; uint8_t v___x_1705_; lean_object* v_val_1707_; lean_object* v___x_1710_; 
v___f_1692_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___closed__0));
v___f_1693_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___closed__1));
v___f_1694_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___closed__2));
v___f_1695_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___closed__3));
v___f_1696_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__2));
v___f_1697_ = ((lean_object*)(l___private_Std_Http_Server_0__Std_Http_Server_frameCancellation___redArg___closed__0));
v___f_1698_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___closed__4));
v___f_1699_ = ((lean_object*)(l_Std_Http_Server_serve___redArg___closed__5));
v___x_1700_ = l_Std_Http_instTransportClient;
v___x_1701_ = l_Std_Http_Server_instImpl_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8_;
v___x_1702_ = lean_box_uint32(v_backlog_1690_);
v___f_1703_ = lean_alloc_closure((void*)(l_Std_Http_Server_serve___redArg___lam__35___boxed), 18, 16);
lean_closure_set(v___f_1703_, 0, v___f_1696_);
lean_closure_set(v___f_1703_, 1, v___f_1695_);
lean_closure_set(v___f_1703_, 2, v___x_1700_);
lean_closure_set(v___f_1703_, 3, v_inst_1686_);
lean_closure_set(v___f_1703_, 4, v_handler_1688_);
lean_closure_set(v___f_1703_, 5, v_config_1689_);
lean_closure_set(v___f_1703_, 6, v___f_1697_);
lean_closure_set(v___f_1703_, 7, v___f_1695_);
lean_closure_set(v___f_1703_, 8, v___x_1701_);
lean_closure_set(v___f_1703_, 9, v___f_1693_);
lean_closure_set(v___f_1703_, 10, v___f_1694_);
lean_closure_set(v___f_1703_, 11, v___f_1698_);
lean_closure_set(v___f_1703_, 12, v___f_1692_);
lean_closure_set(v___f_1703_, 13, v___f_1699_);
lean_closure_set(v___f_1703_, 14, v___x_1702_);
lean_closure_set(v___f_1703_, 15, v_addr_1687_);
v___x_1704_ = lean_unsigned_to_nat(0u);
v___x_1705_ = 0;
v___x_1710_ = lean_uv_tcp_new();
if (lean_obj_tag(v___x_1710_) == 0)
{
lean_object* v_a_1711_; lean_object* v___x_1713_; uint8_t v_isShared_1714_; uint8_t v_isSharedCheck_1718_; 
v_a_1711_ = lean_ctor_get(v___x_1710_, 0);
v_isSharedCheck_1718_ = !lean_is_exclusive(v___x_1710_);
if (v_isSharedCheck_1718_ == 0)
{
v___x_1713_ = v___x_1710_;
v_isShared_1714_ = v_isSharedCheck_1718_;
goto v_resetjp_1712_;
}
else
{
lean_inc(v_a_1711_);
lean_dec(v___x_1710_);
v___x_1713_ = lean_box(0);
v_isShared_1714_ = v_isSharedCheck_1718_;
goto v_resetjp_1712_;
}
v_resetjp_1712_:
{
lean_object* v___x_1716_; 
if (v_isShared_1714_ == 0)
{
lean_ctor_set_tag(v___x_1713_, 1);
v___x_1716_ = v___x_1713_;
goto v_reusejp_1715_;
}
else
{
lean_object* v_reuseFailAlloc_1717_; 
v_reuseFailAlloc_1717_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1717_, 0, v_a_1711_);
v___x_1716_ = v_reuseFailAlloc_1717_;
goto v_reusejp_1715_;
}
v_reusejp_1715_:
{
v_val_1707_ = v___x_1716_;
goto v___jp_1706_;
}
}
}
else
{
lean_object* v_a_1719_; lean_object* v___x_1721_; uint8_t v_isShared_1722_; uint8_t v_isSharedCheck_1726_; 
v_a_1719_ = lean_ctor_get(v___x_1710_, 0);
v_isSharedCheck_1726_ = !lean_is_exclusive(v___x_1710_);
if (v_isSharedCheck_1726_ == 0)
{
v___x_1721_ = v___x_1710_;
v_isShared_1722_ = v_isSharedCheck_1726_;
goto v_resetjp_1720_;
}
else
{
lean_inc(v_a_1719_);
lean_dec(v___x_1710_);
v___x_1721_ = lean_box(0);
v_isShared_1722_ = v_isSharedCheck_1726_;
goto v_resetjp_1720_;
}
v_resetjp_1720_:
{
lean_object* v___x_1724_; 
if (v_isShared_1722_ == 0)
{
lean_ctor_set_tag(v___x_1721_, 0);
v___x_1724_ = v___x_1721_;
goto v_reusejp_1723_;
}
else
{
lean_object* v_reuseFailAlloc_1725_; 
v_reuseFailAlloc_1725_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1725_, 0, v_a_1719_);
v___x_1724_ = v_reuseFailAlloc_1725_;
goto v_reusejp_1723_;
}
v_reusejp_1723_:
{
v_val_1707_ = v___x_1724_;
goto v___jp_1706_;
}
}
}
v___jp_1706_:
{
lean_object* v___x_1708_; lean_object* v___x_1709_; 
v___x_1708_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1708_, 0, v_val_1707_);
v___x_1709_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1704_, v___x_1705_, v___x_1708_, v___f_1703_);
return v___x_1709_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___redArg___boxed(lean_object* v_inst_1727_, lean_object* v_addr_1728_, lean_object* v_handler_1729_, lean_object* v_config_1730_, lean_object* v_backlog_1731_, lean_object* v_a_1732_){
_start:
{
uint32_t v_backlog_boxed_1733_; lean_object* v_res_1734_; 
v_backlog_boxed_1733_ = lean_unbox_uint32(v_backlog_1731_);
lean_dec(v_backlog_1731_);
v_res_1734_ = l_Std_Http_Server_serve___redArg(v_inst_1727_, v_addr_1728_, v_handler_1729_, v_config_1730_, v_backlog_boxed_1733_);
return v_res_1734_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve(lean_object* v_00_u03c3_1735_, lean_object* v_inst_1736_, lean_object* v_addr_1737_, lean_object* v_handler_1738_, lean_object* v_config_1739_, uint32_t v_backlog_1740_){
_start:
{
lean_object* v___x_1742_; 
v___x_1742_ = l_Std_Http_Server_serve___redArg(v_inst_1736_, v_addr_1737_, v_handler_1738_, v_config_1739_, v_backlog_1740_);
return v___x_1742_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serve___boxed(lean_object* v_00_u03c3_1743_, lean_object* v_inst_1744_, lean_object* v_addr_1745_, lean_object* v_handler_1746_, lean_object* v_config_1747_, lean_object* v_backlog_1748_, lean_object* v_a_1749_){
_start:
{
uint32_t v_backlog_boxed_1750_; lean_object* v_res_1751_; 
v_backlog_boxed_1750_ = lean_unbox_uint32(v_backlog_1748_);
lean_dec(v_backlog_1748_);
v_res_1751_ = l_Std_Http_Server_serve(v_00_u03c3_1743_, v_inst_1744_, v_addr_1745_, v_handler_1746_, v_config_1747_, v_backlog_boxed_1750_);
return v_res_1751_;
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
