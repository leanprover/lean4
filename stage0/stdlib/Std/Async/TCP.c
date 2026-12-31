// Lean compiler output
// Module: Std.Async.TCP
// Imports: public import Std.Time public import Std.Internal.UV.TCP public import Std.Async.Select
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
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_promise_resolve(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_uv_tcp_recv(lean_object*, uint64_t);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* lean_io_promise_result_opt(lean_object*);
lean_object* lean_task_map(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_io_map_task(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_uv_tcp_new();
lean_object* lean_uv_tcp_try_accept(lean_object*);
lean_object* l_Int_toNat(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
uint32_t lean_uint32_of_nat(lean_object*);
uint8_t lean_bool_to_int8(uint8_t);
lean_object* lean_uv_tcp_keepalive(lean_object*, uint8_t, uint32_t);
lean_object* lean_uv_tcp_getsockname(lean_object*);
lean_object* l_instMonadExceptOfEIO___redArg();
lean_object* l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* lean_uv_tcp_send(lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_instMonadExceptOfMonadExceptOf___redArg(lean_object*);
lean_object* l_MonadExcept_ofExcept___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAtom(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_uv_tcp_wait_readable(lean_object*);
uint8_t l_IO_Promise_isResolved___redArg(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_EIO_chainTask___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_uv_tcp_cancel_accept(lean_object*);
lean_object* lean_uv_tcp_shutdown(lean_object*);
lean_object* lean_uv_tcp_bind(lean_object*, lean_object*);
lean_object* l_Except_map___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_uv_tcp_accept(lean_object*);
lean_object* lean_uv_tcp_nodelay(lean_object*);
lean_object* lean_uv_tcp_getpeername(lean_object*);
lean_object* lean_uv_tcp_listen(lean_object*, uint32_t);
lean_object* lean_uv_tcp_wait_acceptable(lean_object*);
lean_object* lean_uv_tcp_cancel_recv(lean_object*);
lean_object* lean_uv_tcp_close(lean_object*);
lean_object* lean_uv_tcp_connect(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
static const lean_string_object l___private_Std_Async_TCP_0__Std_Async_TCP_Socket_keepAliveDelay___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "keep-alive delay of "};
static const lean_object* l___private_Std_Async_TCP_0__Std_Async_TCP_Socket_keepAliveDelay___closed__0 = (const lean_object*)&l___private_Std_Async_TCP_0__Std_Async_TCP_Socket_keepAliveDelay___closed__0_value;
static const lean_string_object l___private_Std_Async_TCP_0__Std_Async_TCP_Socket_keepAliveDelay___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = " s is too large"};
static const lean_object* l___private_Std_Async_TCP_0__Std_Async_TCP_Socket_keepAliveDelay___closed__1 = (const lean_object*)&l___private_Std_Async_TCP_0__Std_Async_TCP_Socket_keepAliveDelay___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Std_Async_TCP_0__Std_Async_TCP_Socket_keepAliveDelay(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_TCP_0__Std_Async_TCP_Socket_keepAliveDelay___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Server_mk();
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_mk___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Server_bind(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_bind___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Server_listen(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_listen___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_accept___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_accept___lam__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Server_accept___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_accept___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_accept___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_accept___lam__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_TCP_Socket_Server_accept___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_TCP_Socket_Server_accept___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_TCP_Socket_Server_accept___closed__0 = (const lean_object*)&l_Std_Async_TCP_Socket_Server_accept___closed__0_value;
static const lean_string_object l_Std_Async_TCP_Socket_Server_accept___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "the promise linked to the Async was dropped"};
static const lean_object* l_Std_Async_TCP_Socket_Server_accept___closed__1 = (const lean_object*)&l_Std_Async_TCP_Socket_Server_accept___closed__1_value;
static const lean_closure_object l_Std_Async_TCP_Socket_Server_accept___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_TCP_Socket_Server_accept___lam__1___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_TCP_Socket_Server_accept___closed__1_value)} };
static const lean_object* l_Std_Async_TCP_Socket_Server_accept___closed__2 = (const lean_object*)&l_Std_Async_TCP_Socket_Server_accept___closed__2_value;
static const lean_closure_object l_Std_Async_TCP_Socket_Server_accept___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_TCP_Socket_Server_accept___lam__2___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_TCP_Socket_Server_accept___closed__2_value)} };
static const lean_object* l_Std_Async_TCP_Socket_Server_accept___closed__3 = (const lean_object*)&l_Std_Async_TCP_Socket_Server_accept___closed__3_value;
static const lean_closure_object l_Std_Async_TCP_Socket_Server_accept___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_map___boxed, .m_arity = 5, .m_num_fixed = 4, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Async_TCP_Socket_Server_accept___closed__0_value)} };
static const lean_object* l_Std_Async_TCP_Socket_Server_accept___closed__4 = (const lean_object*)&l_Std_Async_TCP_Socket_Server_accept___closed__4_value;
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_accept(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_accept___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Std_Async_TCP_Socket_Server_tryAccept___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_TCP_Socket_Server_tryAccept___closed__0;
static lean_once_cell_t l_Std_Async_TCP_Socket_Server_tryAccept___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_TCP_Socket_Server_tryAccept___closed__1;
static lean_once_cell_t l_Std_Async_TCP_Socket_Server_tryAccept___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_TCP_Socket_Server_tryAccept___closed__2;
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Server_tryAccept(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_tryAccept___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "the pending connection was accepted concurrently"};
static const lean_object* l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__1___closed__0 = (const lean_object*)&l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__1___closed__0_value;
static const lean_ctor_object l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__1___closed__0_value)}};
static const lean_object* l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__1___closed__1 = (const lean_object*)&l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__1___closed__1_value;
static const lean_ctor_object l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__1___closed__1_value)}};
static const lean_object* l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__1___closed__2 = (const lean_object*)&l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_acceptSelector___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_acceptSelector___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Server_acceptSelector___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_acceptSelector___lam__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_TCP_Socket_Server_acceptSelector___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_TCP_Socket_Server_acceptSelector___lam__1___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Std_Async_TCP_Socket_Server_acceptSelector___lam__2___closed__0 = (const lean_object*)&l_Std_Async_TCP_Socket_Server_acceptSelector___lam__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Server_acceptSelector___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_acceptSelector___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_acceptSelector___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_acceptSelector___lam__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_acceptSelector___lam__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_acceptSelector___lam__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_acceptSelector___lam__5(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_acceptSelector___lam__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_acceptSelector(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Server_close(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_close___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Server_getSockName(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_getSockName___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Server_noDelay(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_noDelay___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__0 = (const lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__0_value;
static const lean_string_object l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__1 = (const lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__1_value;
static const lean_string_object l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__2 = (const lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__2_value;
static const lean_string_object l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__3 = (const lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__3_value;
static const lean_ctor_object l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__4_value_aux_0),((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__4_value_aux_1),((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__4_value_aux_2),((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__4 = (const lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__4_value;
static const lean_array_object l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__5 = (const lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__5_value;
static const lean_string_object l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__6 = (const lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__6_value;
static const lean_ctor_object l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__7_value_aux_0),((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__7_value_aux_1),((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__7_value_aux_2),((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__7 = (const lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__7_value;
static const lean_string_object l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__8 = (const lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__8_value;
static const lean_ctor_object l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__8_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__9 = (const lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__9_value;
static const lean_string_object l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "decide"};
static const lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__10 = (const lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__10_value;
static const lean_ctor_object l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__11_value_aux_0),((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__11_value_aux_1),((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__11_value_aux_2),((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__10_value),LEAN_SCALAR_PTR_LITERAL(53, 158, 1, 232, 101, 200, 191, 197)}};
static const lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__11 = (const lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__11_value;
static lean_once_cell_t l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__12;
static lean_once_cell_t l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__13;
static const lean_string_object l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__14 = (const lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__14_value;
static const lean_ctor_object l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__15_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__15_value_aux_0),((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__15_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__15_value_aux_1),((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__15_value_aux_2),((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(137, 208, 10, 74, 108, 50, 106, 48)}};
static const lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__15 = (const lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__15_value;
static const lean_ctor_object l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__9_value),((lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__5_value)}};
static const lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__16 = (const lean_object*)&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__16_value;
static lean_once_cell_t l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__17;
static lean_once_cell_t l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__18;
static lean_once_cell_t l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__19;
static lean_once_cell_t l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__20;
static lean_once_cell_t l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__21;
static lean_once_cell_t l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__22;
static lean_once_cell_t l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__23;
static lean_once_cell_t l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__24;
static lean_once_cell_t l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__25;
static lean_once_cell_t l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__26;
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___auto__1;
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Server_keepAlive___redArg(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Server_keepAlive(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Client_mk();
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_mk___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Client_bind(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_bind___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Client_connect___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_connect___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_connect___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_connect___lam__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_TCP_Socket_Client_connect___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_TCP_Socket_Client_connect___lam__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_TCP_Socket_Server_accept___closed__1_value)} };
static const lean_object* l_Std_Async_TCP_Socket_Client_connect___closed__0 = (const lean_object*)&l_Std_Async_TCP_Socket_Client_connect___closed__0_value;
static const lean_closure_object l_Std_Async_TCP_Socket_Client_connect___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_TCP_Socket_Client_connect___lam__1___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_TCP_Socket_Client_connect___closed__0_value)} };
static const lean_object* l_Std_Async_TCP_Socket_Client_connect___closed__1 = (const lean_object*)&l_Std_Async_TCP_Socket_Client_connect___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_connect(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_connect___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_sendAll(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_sendAll___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_send(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_send___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Client_recv_x3f___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recv_x3f___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recv_x3f___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recv_x3f___lam__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_TCP_Socket_Client_recv_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_TCP_Socket_Client_recv_x3f___lam__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_TCP_Socket_Server_accept___closed__1_value)} };
static const lean_object* l_Std_Async_TCP_Socket_Client_recv_x3f___closed__0 = (const lean_object*)&l_Std_Async_TCP_Socket_Client_recv_x3f___closed__0_value;
static const lean_closure_object l_Std_Async_TCP_Socket_Client_recv_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_TCP_Socket_Client_recv_x3f___lam__1___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_TCP_Socket_Client_recv_x3f___closed__0_value)} };
static const lean_object* l_Std_Async_TCP_Socket_Client_recv_x3f___closed__1 = (const lean_object*)&l_Std_Async_TCP_Socket_Client_recv_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recv_x3f(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recv_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Client_recvSelector_spec__0___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Client_recvSelector_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Client_recvSelector_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "the promise linked to the Async Task was dropped"};
static const lean_object* l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Client_recvSelector_spec__0___closed__0 = (const lean_object*)&l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Client_recvSelector_spec__0___closed__0_value;
static const lean_closure_object l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Client_recvSelector_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_TCP_Socket_Client_recv_x3f___lam__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Client_recvSelector_spec__0___closed__0_value)} };
static const lean_object* l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Client_recvSelector_spec__0___closed__1 = (const lean_object*)&l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Client_recvSelector_spec__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Client_recvSelector_spec__0(lean_object*, lean_object*, uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Client_recvSelector_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__0___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Std_Async_TCP_Socket_Client_recvSelector___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__1___closed__0 = (const lean_object*)&l_Std_Async_TCP_Socket_Client_recvSelector___lam__1___closed__0_value;
static const lean_ctor_object l_Std_Async_TCP_Socket_Client_recvSelector___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_TCP_Socket_Client_recvSelector___lam__1___closed__0_value)}};
static const lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__1___closed__1 = (const lean_object*)&l_Std_Async_TCP_Socket_Client_recvSelector___lam__1___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__2(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__4(lean_object*, uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Async_TCP_Socket_Client_recvSelector___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__3___closed__0 = (const lean_object*)&l_Std_Async_TCP_Socket_Client_recvSelector___lam__3___closed__0_value;
static const lean_ctor_object l_Std_Async_TCP_Socket_Client_recvSelector___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_TCP_Socket_Client_recvSelector___lam__3___closed__0_value)}};
static const lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__3___closed__1 = (const lean_object*)&l_Std_Async_TCP_Socket_Client_recvSelector___lam__3___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__5(lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__7(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__6(lean_object*, lean_object*, lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__9___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_TCP_Socket_Client_recvSelector___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_TCP_Socket_Client_recvSelector___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___closed__0 = (const lean_object*)&l_Std_Async_TCP_Socket_Client_recvSelector___closed__0_value;
static const lean_closure_object l_Std_Async_TCP_Socket_Client_recvSelector___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_TCP_Socket_Client_recvSelector___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___closed__1 = (const lean_object*)&l_Std_Async_TCP_Socket_Client_recvSelector___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_shutdown(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_shutdown___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Client_close(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_close___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Client_getPeerName(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_getPeerName___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Client_getSockName(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_getSockName___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Client_noDelay(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_noDelay___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_keepAlive___auto__1;
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Client_keepAlive___redArg(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_keepAlive___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Client_keepAlive(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_keepAlive___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Async_TCP_0__Std_Async_TCP_Socket_keepAliveDelay(lean_object* v_delay_3_){
_start:
{
lean_object* v_seconds_5_; lean_object* v___x_6_; uint8_t v___x_7_; 
v_seconds_5_ = l_Int_toNat(v_delay_3_);
v___x_6_ = lean_uint64_to_nat(4294967296ULL);
v___x_7_ = lean_nat_dec_lt(v_seconds_5_, v___x_6_);
lean_dec(v___x_6_);
if (v___x_7_ == 0)
{
lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; uint8_t v_tag_14_; 
v___x_8_ = ((lean_object*)(l___private_Std_Async_TCP_0__Std_Async_TCP_Socket_keepAliveDelay___closed__0));
v___x_9_ = l_Nat_reprFast(v_seconds_5_);
lean_dec(v_seconds_5_);
v___x_10_ = lean_string_append(v___x_8_, v___x_9_);
lean_dec_ref(v___x_9_);
v___x_11_ = ((lean_object*)(l___private_Std_Async_TCP_0__Std_Async_TCP_Socket_keepAliveDelay___closed__1));
v___x_12_ = lean_string_append(v___x_10_, v___x_11_);
v___x_13_ = lean_mk_io_user_error(v___x_12_);
v_tag_14_ = 1;
struct lean_results_1 _res = {v___x_13_, v_tag_14_};
return _res;
}
else
{
uint32_t v___x_15_; uint8_t v_tag_16_; lean_object* v___x_17_; 
v___x_15_ = lean_uint32_of_nat(v_seconds_5_);
lean_dec(v_seconds_5_);
v_tag_16_ = 0;
v___x_17_ = lean_box_uint32(v___x_15_);
struct lean_results_1 _res = {v___x_17_, v_tag_16_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_TCP_0__Std_Async_TCP_Socket_keepAliveDelay___boxed(lean_object* v_delay_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l___private_Std_Async_TCP_0__Std_Async_TCP_Socket_keepAliveDelay(v_delay_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec(v_delay_18_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Server_mk(){
_start:
{
lean_object* v___x_22_; 
v___x_22_ = lean_uv_tcp_new();
if (lean_ptr_tag(v___x_22_) == 0)
{
lean_object* v_a_23_; uint8_t v_tag_24_; 
v_a_23_ = lean_ctor_get(v___x_22_, 0);
lean_inc(v_a_23_);
lean_dec_ref_known(v___x_22_, 1);
v_tag_24_ = 0;
struct lean_results_1 _res = {v_a_23_, v_tag_24_};
return _res;
}
else
{
lean_object* v_a_25_; uint8_t v_tag_26_; 
v_a_25_ = lean_ctor_get(v___x_22_, 0);
lean_inc(v_a_25_);
lean_dec_ref_known(v___x_22_, 1);
v_tag_26_ = 1;
struct lean_results_1 _res = {v_a_25_, v_tag_26_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_mk___boxed(lean_object* v_a_27_){
_start:
{
lean_object* v_res_28_; 
{
struct lean_results_1 _res = l_Std_Async_TCP_Socket_Server_mk();
v_res_28_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_28_, 0, _res.v0);
}
return v_res_28_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Server_bind(lean_object* v_s_29_, lean_object* v_addr_30_){
_start:
{
lean_object* v___x_32_; 
v___x_32_ = lean_uv_tcp_bind(v_s_29_, v_addr_30_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_32_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_32_);
lean_dec_ref(v___x_32_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_bind___boxed(lean_object* v_s_33_, lean_object* v_addr_34_, lean_object* v_a_35_){
_start:
{
lean_object* v_res_36_; 
{
struct lean_results_1 _res = l_Std_Async_TCP_Socket_Server_bind(v_s_33_, v_addr_34_);
v_res_36_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_36_, 0, _res.v0);
}
lean_dec_ref(v_addr_34_);
lean_dec(v_s_33_);
return v_res_36_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Server_listen(lean_object* v_s_37_, uint32_t v_backlog_38_){
_start:
{
lean_object* v___x_40_; 
v___x_40_ = lean_uv_tcp_listen(v_s_37_, v_backlog_38_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_40_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_40_);
lean_dec_ref(v___x_40_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_listen___boxed(lean_object* v_s_41_, lean_object* v_backlog_42_, lean_object* v_a_43_){
_start:
{
uint32_t v_backlog_boxed_44_; lean_object* v_res_45_; 
v_backlog_boxed_44_ = lean_unbox_uint32(v_backlog_42_);
lean_dec(v_backlog_42_);
{
struct lean_results_1 _res = l_Std_Async_TCP_Socket_Server_listen(v_s_41_, v_backlog_boxed_44_);
v_res_45_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_45_, 0, _res.v0);
}
lean_dec(v_s_41_);
return v_res_45_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_accept___lam__0(lean_object* v_native_46_){
_start:
{
lean_inc(v_native_46_);
return v_native_46_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_accept___lam__0___boxed(lean_object* v_native_47_){
_start:
{
lean_object* v_res_48_; 
v_res_48_ = l_Std_Async_TCP_Socket_Server_accept___lam__0(v_native_47_);
lean_dec(v_native_47_);
return v_res_48_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Server_accept___lam__1(lean_object* v___x_49_, lean_object* v_x_50_){
_start:
{
if (!lean_is_scalar(v_x_50_))
{
lean_object* v_val_53_; 
lean_dec_ref(v___x_49_);
v_val_53_ = lean_ctor_get(v_x_50_, 0);
lean_inc(v_val_53_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v_val_53_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v_val_53_);
lean_dec_ref(v_val_53_);
return _res;
}
else
{
lean_object* v___x_51_; uint8_t v_tag_52_; 
v___x_51_ = lean_mk_io_user_error(v___x_49_);
v_tag_52_ = 0;
struct lean_results_1 _res = {v___x_51_, v_tag_52_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_accept___lam__1___boxed(lean_object* v___x_54_, lean_object* v_x_55_){
_start:
{
lean_object* v_res_56_; 
{
struct lean_results_1 _res = l_Std_Async_TCP_Socket_Server_accept___lam__1(v___x_54_, v_x_55_);
v_res_56_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_56_, 0, _res.v0);
}
lean_dec(v_x_55_);
return v_res_56_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_accept___lam__2(lean_object* v___f_57_, lean_object* v_x_58_){
_start:
{
if (lean_ptr_tag(v_x_58_) == 0)
{
lean_object* v_a_60_; lean_object* v___x_62_; uint8_t v_isShared_63_; uint8_t v_isSharedCheck_68_; 
lean_dec_ref(v___f_57_);
v_a_60_ = lean_ctor_get(v_x_58_, 0);
v_isSharedCheck_68_ = !lean_is_exclusive(v_x_58_);
if (v_isSharedCheck_68_ == 0)
{
v___x_62_ = v_x_58_;
v_isShared_63_ = v_isSharedCheck_68_;
goto v_resetjp_61_;
}
else
{
lean_inc(v_a_60_);
lean_dec(v_x_58_);
v___x_62_ = lean_box(0);
v_isShared_63_ = v_isSharedCheck_68_;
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
lean_object* v_reuseFailAlloc_67_; 
v_reuseFailAlloc_67_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_67_, 0, v_a_60_);
v___x_65_ = v_reuseFailAlloc_67_;
goto v_reusejp_64_;
}
v_reusejp_64_:
{
lean_object* v___x_66_; 
v___x_66_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_66_, 0, v___x_65_);
return v___x_66_;
}
}
}
else
{
lean_object* v_a_69_; 
v_a_69_ = lean_ctor_get(v_x_58_, 0);
lean_inc(v_a_69_);
lean_dec_ref_known(v_x_58_, 1);
if (lean_obj_tag(v_a_69_) == 0)
{
lean_object* v_a_70_; lean_object* v___x_72_; uint8_t v_isShared_73_; uint8_t v_isSharedCheck_78_; 
lean_dec_ref(v___f_57_);
v_a_70_ = lean_ctor_get(v_a_69_, 0);
v_isSharedCheck_78_ = !lean_is_exclusive(v_a_69_);
if (v_isSharedCheck_78_ == 0)
{
v___x_72_ = v_a_69_;
v_isShared_73_ = v_isSharedCheck_78_;
goto v_resetjp_71_;
}
else
{
lean_inc(v_a_70_);
lean_dec(v_a_69_);
v___x_72_ = lean_box(0);
v_isShared_73_ = v_isSharedCheck_78_;
goto v_resetjp_71_;
}
v_resetjp_71_:
{
lean_object* v___x_75_; 
if (v_isShared_73_ == 0)
{
v___x_75_ = v___x_72_;
goto v_reusejp_74_;
}
else
{
lean_object* v_reuseFailAlloc_77_; 
v_reuseFailAlloc_77_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_77_, 0, v_a_70_);
v___x_75_ = v_reuseFailAlloc_77_;
goto v_reusejp_74_;
}
v_reusejp_74_:
{
lean_object* v___x_76_; 
v___x_76_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_76_, 0, v___x_75_);
return v___x_76_;
}
}
}
else
{
lean_object* v_a_79_; lean_object* v___x_80_; lean_object* v___x_81_; uint8_t v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; 
v_a_79_ = lean_ctor_get(v_a_69_, 0);
lean_inc(v_a_79_);
lean_dec_ref_known(v_a_69_, 1);
v___x_80_ = lean_io_promise_result_opt(v_a_79_);
lean_dec(v_a_79_);
v___x_81_ = lean_unsigned_to_nat(0u);
v___x_82_ = 1;
v___x_83_ = lean_task_map(v___f_57_, v___x_80_, v___x_81_, v___x_82_);
v___x_84_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_84_, 0, v___x_83_);
return v___x_84_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_accept___lam__2___boxed(lean_object* v___f_85_, lean_object* v_x_86_, lean_object* v___y_87_){
_start:
{
lean_object* v_res_88_; 
v_res_88_ = l_Std_Async_TCP_Socket_Server_accept___lam__2(v___f_85_, v_x_86_);
return v_res_88_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_accept(lean_object* v_s_97_){
_start:
{
lean_object* v___y_100_; lean_object* v___f_102_; lean_object* v___x_103_; lean_object* v___x_104_; uint8_t v___x_105_; lean_object* v_val_107_; lean_object* v___x_137_; 
v___f_102_ = ((lean_object*)(l_Std_Async_TCP_Socket_Server_accept___closed__3));
v___x_103_ = ((lean_object*)(l_Std_Async_TCP_Socket_Server_accept___closed__4));
v___x_104_ = lean_unsigned_to_nat(0u);
v___x_105_ = 0;
v___x_137_ = lean_uv_tcp_accept(v_s_97_);
if (lean_ptr_tag(v___x_137_) == 0)
{
lean_object* v_a_138_; lean_object* v___x_140_; uint8_t v_isShared_141_; uint8_t v_isSharedCheck_145_; 
v_a_138_ = lean_ctor_get(v___x_137_, 0);
v_isSharedCheck_145_ = !lean_is_exclusive(v___x_137_);
if (v_isSharedCheck_145_ == 0)
{
v___x_140_ = v___x_137_;
v_isShared_141_ = v_isSharedCheck_145_;
goto v_resetjp_139_;
}
else
{
lean_inc(v_a_138_);
lean_dec(v___x_137_);
v___x_140_ = lean_box(0);
v_isShared_141_ = v_isSharedCheck_145_;
goto v_resetjp_139_;
}
v_resetjp_139_:
{
lean_object* v___x_143_; 
if (v_isShared_141_ == 0)
{
lean_ctor_set_tag(v___x_140_, 1);
v___x_143_ = v___x_140_;
goto v_reusejp_142_;
}
else
{
lean_object* v_reuseFailAlloc_144_; 
v_reuseFailAlloc_144_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_144_, 0, v_a_138_);
v___x_143_ = v_reuseFailAlloc_144_;
goto v_reusejp_142_;
}
v_reusejp_142_:
{
v_val_107_ = v___x_143_;
goto v___jp_106_;
}
}
}
else
{
lean_object* v_a_146_; lean_object* v___x_148_; uint8_t v_isShared_149_; uint8_t v_isSharedCheck_153_; 
v_a_146_ = lean_ctor_get(v___x_137_, 0);
v_isSharedCheck_153_ = !lean_is_exclusive(v___x_137_);
if (v_isSharedCheck_153_ == 0)
{
v___x_148_ = v___x_137_;
v_isShared_149_ = v_isSharedCheck_153_;
goto v_resetjp_147_;
}
else
{
lean_inc(v_a_146_);
lean_dec(v___x_137_);
v___x_148_ = lean_box(0);
v_isShared_149_ = v_isSharedCheck_153_;
goto v_resetjp_147_;
}
v_resetjp_147_:
{
lean_object* v___x_151_; 
if (v_isShared_149_ == 0)
{
lean_ctor_set_tag(v___x_148_, 0);
v___x_151_ = v___x_148_;
goto v_reusejp_150_;
}
else
{
lean_object* v_reuseFailAlloc_152_; 
v_reuseFailAlloc_152_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_152_, 0, v_a_146_);
v___x_151_ = v_reuseFailAlloc_152_;
goto v_reusejp_150_;
}
v_reusejp_150_:
{
v_val_107_ = v___x_151_;
goto v___jp_106_;
}
}
}
v___jp_99_:
{
lean_object* v___x_101_; 
v___x_101_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_101_, 0, v___y_100_);
return v___x_101_;
}
v___jp_106_:
{
lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; 
v___x_108_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_108_, 0, v_val_107_);
v___x_109_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_109_, 0, v___x_108_);
v___x_110_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_104_, v___x_105_, v___x_109_, v___f_102_);
if (lean_ptr_tag(v___x_110_) == 0)
{
lean_object* v_a_111_; 
v_a_111_ = lean_ctor_get(v___x_110_, 0);
lean_inc(v_a_111_);
lean_dec_ref_known(v___x_110_, 1);
if (lean_obj_tag(v_a_111_) == 0)
{
lean_object* v_a_112_; lean_object* v___x_114_; uint8_t v_isShared_115_; uint8_t v_isSharedCheck_119_; 
v_a_112_ = lean_ctor_get(v_a_111_, 0);
v_isSharedCheck_119_ = !lean_is_exclusive(v_a_111_);
if (v_isSharedCheck_119_ == 0)
{
v___x_114_ = v_a_111_;
v_isShared_115_ = v_isSharedCheck_119_;
goto v_resetjp_113_;
}
else
{
lean_inc(v_a_112_);
lean_dec(v_a_111_);
v___x_114_ = lean_box(0);
v_isShared_115_ = v_isSharedCheck_119_;
goto v_resetjp_113_;
}
v_resetjp_113_:
{
lean_object* v___x_117_; 
if (v_isShared_115_ == 0)
{
v___x_117_ = v___x_114_;
goto v_reusejp_116_;
}
else
{
lean_object* v_reuseFailAlloc_118_; 
v_reuseFailAlloc_118_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_118_, 0, v_a_112_);
v___x_117_ = v_reuseFailAlloc_118_;
goto v_reusejp_116_;
}
v_reusejp_116_:
{
v___y_100_ = v___x_117_;
goto v___jp_99_;
}
}
}
else
{
lean_object* v_a_120_; lean_object* v___x_122_; uint8_t v_isShared_123_; uint8_t v_isSharedCheck_127_; 
v_a_120_ = lean_ctor_get(v_a_111_, 0);
v_isSharedCheck_127_ = !lean_is_exclusive(v_a_111_);
if (v_isSharedCheck_127_ == 0)
{
v___x_122_ = v_a_111_;
v_isShared_123_ = v_isSharedCheck_127_;
goto v_resetjp_121_;
}
else
{
lean_inc(v_a_120_);
lean_dec(v_a_111_);
v___x_122_ = lean_box(0);
v_isShared_123_ = v_isSharedCheck_127_;
goto v_resetjp_121_;
}
v_resetjp_121_:
{
lean_object* v___x_125_; 
if (v_isShared_123_ == 0)
{
v___x_125_ = v___x_122_;
goto v_reusejp_124_;
}
else
{
lean_object* v_reuseFailAlloc_126_; 
v_reuseFailAlloc_126_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_126_, 0, v_a_120_);
v___x_125_ = v_reuseFailAlloc_126_;
goto v_reusejp_124_;
}
v_reusejp_124_:
{
v___y_100_ = v___x_125_;
goto v___jp_99_;
}
}
}
}
else
{
lean_object* v_a_128_; lean_object* v___x_130_; uint8_t v_isShared_131_; uint8_t v_isSharedCheck_136_; 
v_a_128_ = lean_ctor_get(v___x_110_, 0);
v_isSharedCheck_136_ = !lean_is_exclusive(v___x_110_);
if (v_isSharedCheck_136_ == 0)
{
v___x_130_ = v___x_110_;
v_isShared_131_ = v_isSharedCheck_136_;
goto v_resetjp_129_;
}
else
{
lean_inc(v_a_128_);
lean_dec(v___x_110_);
v___x_130_ = lean_box(0);
v_isShared_131_ = v_isSharedCheck_136_;
goto v_resetjp_129_;
}
v_resetjp_129_:
{
lean_object* v___x_132_; lean_object* v___x_134_; 
v___x_132_ = lean_task_map(v___x_103_, v_a_128_, v___x_104_, v___x_105_);
if (v_isShared_131_ == 0)
{
lean_ctor_set(v___x_130_, 0, v___x_132_);
v___x_134_ = v___x_130_;
goto v_reusejp_133_;
}
else
{
lean_object* v_reuseFailAlloc_135_; 
v_reuseFailAlloc_135_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_135_, 0, v___x_132_);
v___x_134_ = v_reuseFailAlloc_135_;
goto v_reusejp_133_;
}
v_reusejp_133_:
{
return v___x_134_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_accept___boxed(lean_object* v_s_154_, lean_object* v_a_155_){
_start:
{
lean_object* v_res_156_; 
v_res_156_ = l_Std_Async_TCP_Socket_Server_accept(v_s_154_);
lean_dec(v_s_154_);
return v_res_156_;
}
}
static lean_object* _init_l_Std_Async_TCP_Socket_Server_tryAccept___closed__0(void){
_start:
{
lean_object* v___x_157_; 
v___x_157_ = l_instMonadEIO___redArg();
return v___x_157_;
}
}
static lean_object* _init_l_Std_Async_TCP_Socket_Server_tryAccept___closed__1(void){
_start:
{
lean_object* v___x_158_; 
v___x_158_ = l_instMonadExceptOfEIO___redArg();
return v___x_158_;
}
}
static lean_object* _init_l_Std_Async_TCP_Socket_Server_tryAccept___closed__2(void){
_start:
{
lean_object* v___x_159_; lean_object* v___x_160_; 
v___x_159_ = lean_obj_once(&l_Std_Async_TCP_Socket_Server_tryAccept___closed__1, &l_Std_Async_TCP_Socket_Server_tryAccept___closed__1_once, _init_l_Std_Async_TCP_Socket_Server_tryAccept___closed__1);
v___x_160_ = l_instMonadExceptOfMonadExceptOf___redArg(v___x_159_);
return v___x_160_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Server_tryAccept(lean_object* v_s_161_){
_start:
{
lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; 
v___x_163_ = lean_obj_once(&l_Std_Async_TCP_Socket_Server_tryAccept___closed__0, &l_Std_Async_TCP_Socket_Server_tryAccept___closed__0_once, _init_l_Std_Async_TCP_Socket_Server_tryAccept___closed__0);
v___x_164_ = lean_obj_once(&l_Std_Async_TCP_Socket_Server_tryAccept___closed__2, &l_Std_Async_TCP_Socket_Server_tryAccept___closed__2_once, _init_l_Std_Async_TCP_Socket_Server_tryAccept___closed__2);
v___x_165_ = lean_uv_tcp_try_accept(v_s_161_);
if (lean_ptr_tag(v___x_165_) == 0)
{
lean_object* v_a_166_; lean_object* v___x_84__overap_167_; lean_object* v___x_168_; 
v_a_166_ = lean_ctor_get(v___x_165_, 0);
lean_inc(v_a_166_);
lean_dec_ref_known(v___x_165_, 1);
v___x_84__overap_167_ = l_MonadExcept_ofExcept___redArg(v___x_163_, v___x_164_, v_a_166_);
v___x_168_ = lean_apply_1(v___x_84__overap_167_, lean_box(0));
if (lean_obj_tag(v___x_168_) == 0)
{
lean_object* v_a_169_; 
v_a_169_ = lean_ctor_get(v___x_168_, 0);
lean_inc(v_a_169_);
lean_dec_ref_known(v___x_168_, 1);
if (!lean_is_scalar(v_a_169_))
{
lean_object* v_val_172_; lean_object* v___x_174_; uint8_t v_isShared_175_; uint8_t v_isSharedCheck_180_; 
v_val_172_ = lean_ctor_get(v_a_169_, 0);
v_isSharedCheck_180_ = !lean_is_exclusive(v_a_169_);
if (v_isSharedCheck_180_ == 0)
{
v___x_174_ = v_a_169_;
v_isShared_175_ = v_isSharedCheck_180_;
goto v_resetjp_173_;
}
else
{
lean_inc(v_val_172_);
lean_dec(v_a_169_);
v___x_174_ = lean_box(0);
v_isShared_175_ = v_isSharedCheck_180_;
goto v_resetjp_173_;
}
v_resetjp_173_:
{
lean_object* v___x_177_; 
if (v_isShared_175_ == 0)
{
v___x_177_ = v___x_174_;
goto v_reusejp_176_;
}
else
{
lean_object* v_reuseFailAlloc_179_; 
v_reuseFailAlloc_179_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_179_, 0, v_val_172_);
v___x_177_ = v_reuseFailAlloc_179_;
goto v_reusejp_176_;
}
v_reusejp_176_:
{
uint8_t v_tag_178_; 
v_tag_178_ = 0;
struct lean_results_1 _res = {v___x_177_, v_tag_178_};
return _res;
}
}
}
else
{
lean_object* v___x_170_; uint8_t v_tag_171_; 
v___x_170_ = lean_box(0);
v_tag_171_ = 0;
struct lean_results_1 _res = {v___x_170_, v_tag_171_};
return _res;
}
}
else
{
lean_object* v_a_181_; uint8_t v_tag_182_; 
v_a_181_ = lean_ctor_get(v___x_168_, 0);
lean_inc(v_a_181_);
lean_dec_ref_known(v___x_168_, 1);
v_tag_182_ = 1;
struct lean_results_1 _res = {v_a_181_, v_tag_182_};
return _res;
}
}
else
{
lean_object* v_a_183_; uint8_t v_tag_184_; 
v_a_183_ = lean_ctor_get(v___x_165_, 0);
lean_inc(v_a_183_);
lean_dec_ref_known(v___x_165_, 1);
v_tag_184_ = 1;
struct lean_results_1 _res = {v_a_183_, v_tag_184_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_tryAccept___boxed(lean_object* v_s_185_, lean_object* v_a_186_){
_start:
{
lean_object* v_res_187_; 
{
struct lean_results_1 _res = l_Std_Async_TCP_Socket_Server_tryAccept(v_s_185_);
v_res_187_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_187_, 0, _res.v0);
}
lean_dec(v_s_185_);
return v_res_187_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__0___redArg(lean_object* v_x_188_){
_start:
{
if (lean_ptr_tag(v_x_188_) == 0)
{
lean_object* v_a_190_; uint8_t v_tag_191_; 
v_a_190_ = lean_ctor_get(v_x_188_, 0);
v_tag_191_ = 1;
lean_inc(v_a_190_);
struct lean_results_1 _res = {v_a_190_, v_tag_191_};
return _res;
}
else
{
lean_object* v_a_192_; uint8_t v_tag_193_; 
v_a_192_ = lean_ctor_get(v_x_188_, 0);
v_tag_193_ = 0;
lean_inc(v_a_192_);
struct lean_results_1 _res = {v_a_192_, v_tag_193_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__0___redArg___boxed(lean_object* v_x_194_, lean_object* v___y_195_){
_start:
{
lean_object* v_res_196_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__0___redArg(v_x_194_);
v_res_196_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_196_, 0, _res.v0);
}
lean_dec_ref(v_x_194_);
return v_res_196_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__0(lean_object* v_00_u03b1_197_, lean_object* v_x_198_){
_start:
{
return l_MonadExcept_ofExcept___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__0___redArg(v_x_198_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__0___boxed(lean_object* v_00_u03b1_202_, lean_object* v_x_203_, lean_object* v___y_204_){
_start:
{
lean_object* v_res_205_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__0(v_00_u03b1_202_, v_x_203_);
v_res_205_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_205_, 0, _res.v0);
}
lean_dec_ref(v_x_203_);
return v_res_205_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__1(lean_object* v_val_211_, lean_object* v_s_212_, lean_object* v_w_213_, lean_object* v_lose_214_){
_start:
{
lean_object* v_finished_216_; lean_object* v_promise_217_; lean_object* v_a_219_; lean_object* v___x_223_; uint8_t v___y_225_; uint8_t v___x_250_; 
v_finished_216_ = lean_ctor_get(v_w_213_, 0);
v_promise_217_ = lean_ctor_get(v_w_213_, 1);
v___x_223_ = lean_st_ref_take(v_finished_216_);
v___x_250_ = lean_unbox(v___x_223_);
lean_dec(v___x_223_);
if (v___x_250_ == 0)
{
uint8_t v___x_251_; 
v___x_251_ = 1;
v___y_225_ = v___x_251_;
goto v___jp_224_;
}
else
{
uint8_t v___x_252_; 
v___x_252_ = 0;
v___y_225_ = v___x_252_;
goto v___jp_224_;
}
v___jp_218_:
{
lean_object* v___x_220_; lean_object* v___x_221_; uint8_t v_tag_222_; 
v___x_220_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_220_, 0, v_a_219_);
v___x_221_ = lean_io_promise_resolve(v___x_220_, v_promise_217_);
v_tag_222_ = 0;
struct lean_results_1 _res = {v___x_221_, v_tag_222_};
return _res;
}
v___jp_224_:
{
uint8_t v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; 
v___x_226_ = 1;
v___x_227_ = lean_box(v___x_226_);
v___x_228_ = lean_st_ref_put(v_finished_216_, v___x_227_);
if (v___y_225_ == 0)
{
lean_object* v___x_229_; 
v___x_229_ = lean_apply_1(v_lose_214_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_229_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_229_);
lean_dec_ref(v___x_229_);
return _res;
}
else
{
lean_object* v___y_230_; uint8_t v___y_231_; 
lean_dec_ref(v_lose_214_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__0___redArg(v_val_211_);
v___y_230_ = _res.v0;
v___y_231_ = _res.v1;
}
if (v___y_231_ == 0)
{
lean_object* v___x_232_; 
lean_dec(v___y_230_);
v___x_232_ = lean_uv_tcp_try_accept(v_s_212_);
if (lean_ptr_tag(v___x_232_) == 0)
{
lean_object* v_a_233_; lean_object* v___y_234_; uint8_t v___y_235_; 
v_a_233_ = lean_ctor_get(v___x_232_, 0);
lean_inc(v_a_233_);
lean_dec_ref_known(v___x_232_, 1);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__0___redArg(v_a_233_);
v___y_234_ = _res.v0;
v___y_235_ = _res.v1;
}
lean_dec(v_a_233_);
if (v___y_235_ == 0)
{
if (!lean_is_scalar(v___y_234_))
{
lean_object* v_val_239_; lean_object* v___x_241_; uint8_t v_isShared_242_; uint8_t v_isSharedCheck_248_; 
v_val_239_ = lean_ctor_get(v___y_234_, 0);
v_isSharedCheck_248_ = !lean_is_exclusive(v___y_234_);
if (v_isSharedCheck_248_ == 0)
{
v___x_241_ = v___y_234_;
v_isShared_242_ = v_isSharedCheck_248_;
goto v_resetjp_240_;
}
else
{
lean_inc(v_val_239_);
lean_dec(v___y_234_);
v___x_241_ = lean_box(0);
v_isShared_242_ = v_isSharedCheck_248_;
goto v_resetjp_240_;
}
v_resetjp_240_:
{
lean_object* v___x_244_; 
if (v_isShared_242_ == 0)
{
v___x_244_ = v___x_241_;
goto v_reusejp_243_;
}
else
{
lean_object* v_reuseFailAlloc_247_; 
v_reuseFailAlloc_247_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_247_, 0, v_val_239_);
v___x_244_ = v_reuseFailAlloc_247_;
goto v_reusejp_243_;
}
v_reusejp_243_:
{
lean_object* v___x_245_; uint8_t v_tag_246_; 
v___x_245_ = lean_io_promise_resolve(v___x_244_, v_promise_217_);
v_tag_246_ = 0;
struct lean_results_1 _res = {v___x_245_, v_tag_246_};
return _res;
}
}
}
else
{
lean_object* v___x_236_; lean_object* v___x_237_; uint8_t v_tag_238_; 
v___x_236_ = ((lean_object*)(l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__1___closed__2));
v___x_237_ = lean_io_promise_resolve(v___x_236_, v_promise_217_);
v_tag_238_ = 0;
struct lean_results_1 _res = {v___x_237_, v_tag_238_};
return _res;
}
}
else
{
v_a_219_ = v___y_234_;
goto v___jp_218_;
}
}
else
{
lean_object* v_a_249_; 
v_a_249_ = lean_ctor_get(v___x_232_, 0);
lean_inc(v_a_249_);
lean_dec_ref_known(v___x_232_, 1);
v_a_219_ = v_a_249_;
goto v___jp_218_;
}
}
else
{
v_a_219_ = v___y_230_;
goto v___jp_218_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__1___boxed(lean_object* v_val_253_, lean_object* v_s_254_, lean_object* v_w_255_, lean_object* v_lose_256_, lean_object* v___y_257_){
_start:
{
lean_object* v_res_258_; 
{
struct lean_results_1 _res = l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__1(v_val_253_, v_s_254_, v_w_255_, v_lose_256_);
v_res_258_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_258_, 0, _res.v0);
}
lean_dec_ref(v_w_255_);
lean_dec(v_s_254_);
lean_dec_ref(v_val_253_);
return v_res_258_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_acceptSelector___lam__0(lean_object* v_s_259_){
_start:
{
lean_object* v_val_262_; lean_object* v_a_265_; lean_object* v_a_268_; lean_object* v___x_270_; 
v___x_270_ = lean_uv_tcp_try_accept(v_s_259_);
if (lean_ptr_tag(v___x_270_) == 0)
{
lean_object* v_a_271_; lean_object* v___y_272_; uint8_t v___y_273_; 
v_a_271_ = lean_ctor_get(v___x_270_, 0);
lean_inc(v_a_271_);
lean_dec_ref_known(v___x_270_, 1);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__0___redArg(v_a_271_);
v___y_272_ = _res.v0;
v___y_273_ = _res.v1;
}
lean_dec(v_a_271_);
if (v___y_273_ == 0)
{
if (!lean_is_scalar(v___y_272_))
{
lean_object* v_val_275_; lean_object* v___x_277_; uint8_t v_isShared_278_; uint8_t v_isSharedCheck_282_; 
v_val_275_ = lean_ctor_get(v___y_272_, 0);
v_isSharedCheck_282_ = !lean_is_exclusive(v___y_272_);
if (v_isSharedCheck_282_ == 0)
{
v___x_277_ = v___y_272_;
v_isShared_278_ = v_isSharedCheck_282_;
goto v_resetjp_276_;
}
else
{
lean_inc(v_val_275_);
lean_dec(v___y_272_);
v___x_277_ = lean_box(0);
v_isShared_278_ = v_isSharedCheck_282_;
goto v_resetjp_276_;
}
v_resetjp_276_:
{
lean_object* v___x_280_; 
if (v_isShared_278_ == 0)
{
v___x_280_ = v___x_277_;
goto v_reusejp_279_;
}
else
{
lean_object* v_reuseFailAlloc_281_; 
v_reuseFailAlloc_281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_281_, 0, v_val_275_);
v___x_280_ = v_reuseFailAlloc_281_;
goto v_reusejp_279_;
}
v_reusejp_279_:
{
v_a_265_ = v___x_280_;
goto v___jp_264_;
}
}
}
else
{
lean_object* v___x_274_; 
v___x_274_ = lean_box(0);
v_a_265_ = v___x_274_;
goto v___jp_264_;
}
}
else
{
v_a_268_ = v___y_272_;
goto v___jp_267_;
}
}
else
{
lean_object* v_a_283_; 
v_a_283_ = lean_ctor_get(v___x_270_, 0);
lean_inc(v_a_283_);
lean_dec_ref_known(v___x_270_, 1);
v_a_268_ = v_a_283_;
goto v___jp_267_;
}
v___jp_261_:
{
lean_object* v___x_263_; 
v___x_263_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_263_, 0, v_val_262_);
return v___x_263_;
}
v___jp_264_:
{
lean_object* v___x_266_; 
v___x_266_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_266_, 0, v_a_265_);
v_val_262_ = v___x_266_;
goto v___jp_261_;
}
v___jp_267_:
{
lean_object* v___x_269_; 
v___x_269_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_269_, 0, v_a_268_);
v_val_262_ = v___x_269_;
goto v___jp_261_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_acceptSelector___lam__0___boxed(lean_object* v_s_284_, lean_object* v___y_285_){
_start:
{
lean_object* v_res_286_; 
v_res_286_ = l_Std_Async_TCP_Socket_Server_acceptSelector___lam__0(v_s_284_);
lean_dec(v_s_284_);
return v_res_286_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Server_acceptSelector___lam__1(lean_object* v___x_287_){
_start:
{
uint8_t v_tag_289_; 
v_tag_289_ = 0;
struct lean_results_1 _res = {v___x_287_, v_tag_289_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_acceptSelector___lam__1___boxed(lean_object* v___x_290_, lean_object* v___y_291_){
_start:
{
lean_object* v_res_292_; 
{
struct lean_results_1 _res = l_Std_Async_TCP_Socket_Server_acceptSelector___lam__1(v___x_290_);
v_res_292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_292_, 0, _res.v0);
}
return v_res_292_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Server_acceptSelector___lam__2(lean_object* v_s_295_, lean_object* v_waiter_296_, lean_object* v_x_297_){
_start:
{
if (!lean_is_scalar(v_x_297_))
{
lean_object* v_val_301_; lean_object* v___f_302_; 
v_val_301_ = lean_ctor_get(v_x_297_, 0);
v___f_302_ = ((lean_object*)(l_Std_Async_TCP_Socket_Server_acceptSelector___lam__2___closed__0));
return l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__1(v_val_301_, v_s_295_, v_waiter_296_, v___f_302_);
}
else
{
lean_object* v___x_299_; uint8_t v_tag_300_; 
v___x_299_ = lean_box(0);
v_tag_300_ = 0;
struct lean_results_1 _res = {v___x_299_, v_tag_300_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_acceptSelector___lam__2___boxed(lean_object* v_s_305_, lean_object* v_waiter_306_, lean_object* v_x_307_, lean_object* v___y_308_){
_start:
{
lean_object* v_res_309_; 
{
struct lean_results_1 _res = l_Std_Async_TCP_Socket_Server_acceptSelector___lam__2(v_s_305_, v_waiter_306_, v_x_307_);
v_res_309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_309_, 0, _res.v0);
}
lean_dec(v_x_307_);
lean_dec_ref(v_waiter_306_);
lean_dec(v_s_305_);
return v_res_309_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_acceptSelector___lam__3(lean_object* v___f_310_, lean_object* v_x_311_){
_start:
{
lean_object* v_val_314_; 
if (lean_ptr_tag(v_x_311_) == 0)
{
lean_object* v_a_316_; lean_object* v___x_318_; uint8_t v_isShared_319_; uint8_t v_isSharedCheck_324_; 
lean_dec_ref(v___f_310_);
v_a_316_ = lean_ctor_get(v_x_311_, 0);
v_isSharedCheck_324_ = !lean_is_exclusive(v_x_311_);
if (v_isSharedCheck_324_ == 0)
{
v___x_318_ = v_x_311_;
v_isShared_319_ = v_isSharedCheck_324_;
goto v_resetjp_317_;
}
else
{
lean_inc(v_a_316_);
lean_dec(v_x_311_);
v___x_318_ = lean_box(0);
v_isShared_319_ = v_isSharedCheck_324_;
goto v_resetjp_317_;
}
v_resetjp_317_:
{
lean_object* v___x_321_; 
if (v_isShared_319_ == 0)
{
v___x_321_ = v___x_318_;
goto v_reusejp_320_;
}
else
{
lean_object* v_reuseFailAlloc_323_; 
v_reuseFailAlloc_323_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_323_, 0, v_a_316_);
v___x_321_ = v_reuseFailAlloc_323_;
goto v_reusejp_320_;
}
v_reusejp_320_:
{
lean_object* v___x_322_; 
v___x_322_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_322_, 0, v___x_321_);
return v___x_322_;
}
}
}
else
{
lean_object* v_a_325_; lean_object* v___x_327_; uint8_t v_isShared_328_; uint8_t v_isSharedCheck_340_; 
v_a_325_ = lean_ctor_get(v_x_311_, 0);
v_isSharedCheck_340_ = !lean_is_exclusive(v_x_311_);
if (v_isSharedCheck_340_ == 0)
{
v___x_327_ = v_x_311_;
v_isShared_328_ = v_isSharedCheck_340_;
goto v_resetjp_326_;
}
else
{
lean_inc(v_a_325_);
lean_dec(v_x_311_);
v___x_327_ = lean_box(0);
v_isShared_328_ = v_isSharedCheck_340_;
goto v_resetjp_326_;
}
v_resetjp_326_:
{
lean_object* v___x_329_; lean_object* v___x_330_; uint8_t v___x_331_; lean_object* v___y_332_; uint8_t v___y_333_; 
v___x_329_ = lean_io_promise_result_opt(v_a_325_);
lean_dec(v_a_325_);
v___x_330_ = lean_unsigned_to_nat(0u);
v___x_331_ = 0;
{
struct lean_results_1 _res = l_EIO_chainTask___redArg(v___x_329_, v___f_310_, v___x_330_, v___x_331_);
v___y_332_ = _res.v0;
v___y_333_ = _res.v1;
}
if (v___y_333_ == 0)
{
lean_object* v___x_335_; 
if (v_isShared_328_ == 0)
{
lean_ctor_set(v___x_327_, 0, v___y_332_);
v___x_335_ = v___x_327_;
goto v_reusejp_334_;
}
else
{
lean_object* v_reuseFailAlloc_336_; 
v_reuseFailAlloc_336_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_336_, 0, v___y_332_);
v___x_335_ = v_reuseFailAlloc_336_;
goto v_reusejp_334_;
}
v_reusejp_334_:
{
v_val_314_ = v___x_335_;
goto v___jp_313_;
}
}
else
{
lean_object* v___x_338_; 
if (v_isShared_328_ == 0)
{
lean_ctor_set_tag(v___x_327_, 0);
lean_ctor_set(v___x_327_, 0, v___y_332_);
v___x_338_ = v___x_327_;
goto v_reusejp_337_;
}
else
{
lean_object* v_reuseFailAlloc_339_; 
v_reuseFailAlloc_339_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_339_, 0, v___y_332_);
v___x_338_ = v_reuseFailAlloc_339_;
goto v_reusejp_337_;
}
v_reusejp_337_:
{
v_val_314_ = v___x_338_;
goto v___jp_313_;
}
}
}
}
v___jp_313_:
{
lean_object* v___x_315_; 
v___x_315_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_315_, 0, v_val_314_);
return v___x_315_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_acceptSelector___lam__3___boxed(lean_object* v___f_341_, lean_object* v_x_342_, lean_object* v___y_343_){
_start:
{
lean_object* v_res_344_; 
v_res_344_ = l_Std_Async_TCP_Socket_Server_acceptSelector___lam__3(v___f_341_, v_x_342_);
return v_res_344_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_acceptSelector___lam__4(lean_object* v_s_345_, lean_object* v_waiter_346_){
_start:
{
lean_object* v___f_348_; lean_object* v___f_349_; lean_object* v___x_350_; uint8_t v___x_351_; lean_object* v_val_353_; lean_object* v___x_356_; 
lean_inc(v_s_345_);
v___f_348_ = lean_alloc_closure((void*)(l_Std_Async_TCP_Socket_Server_acceptSelector___lam__2___boxed), 4, 2);
lean_closure_set(v___f_348_, 0, v_s_345_);
lean_closure_set(v___f_348_, 1, v_waiter_346_);
v___f_349_ = lean_alloc_closure((void*)(l_Std_Async_TCP_Socket_Server_acceptSelector___lam__3___boxed), 3, 1);
lean_closure_set(v___f_349_, 0, v___f_348_);
v___x_350_ = lean_unsigned_to_nat(0u);
v___x_351_ = 0;
v___x_356_ = lean_uv_tcp_wait_acceptable(v_s_345_);
lean_dec(v_s_345_);
if (lean_ptr_tag(v___x_356_) == 0)
{
lean_object* v_a_357_; lean_object* v___x_359_; uint8_t v_isShared_360_; uint8_t v_isSharedCheck_364_; 
v_a_357_ = lean_ctor_get(v___x_356_, 0);
v_isSharedCheck_364_ = !lean_is_exclusive(v___x_356_);
if (v_isSharedCheck_364_ == 0)
{
v___x_359_ = v___x_356_;
v_isShared_360_ = v_isSharedCheck_364_;
goto v_resetjp_358_;
}
else
{
lean_inc(v_a_357_);
lean_dec(v___x_356_);
v___x_359_ = lean_box(0);
v_isShared_360_ = v_isSharedCheck_364_;
goto v_resetjp_358_;
}
v_resetjp_358_:
{
lean_object* v___x_362_; 
if (v_isShared_360_ == 0)
{
lean_ctor_set_tag(v___x_359_, 1);
v___x_362_ = v___x_359_;
goto v_reusejp_361_;
}
else
{
lean_object* v_reuseFailAlloc_363_; 
v_reuseFailAlloc_363_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_363_, 0, v_a_357_);
v___x_362_ = v_reuseFailAlloc_363_;
goto v_reusejp_361_;
}
v_reusejp_361_:
{
v_val_353_ = v___x_362_;
goto v___jp_352_;
}
}
}
else
{
lean_object* v_a_365_; lean_object* v___x_367_; uint8_t v_isShared_368_; uint8_t v_isSharedCheck_372_; 
v_a_365_ = lean_ctor_get(v___x_356_, 0);
v_isSharedCheck_372_ = !lean_is_exclusive(v___x_356_);
if (v_isSharedCheck_372_ == 0)
{
v___x_367_ = v___x_356_;
v_isShared_368_ = v_isSharedCheck_372_;
goto v_resetjp_366_;
}
else
{
lean_inc(v_a_365_);
lean_dec(v___x_356_);
v___x_367_ = lean_box(0);
v_isShared_368_ = v_isSharedCheck_372_;
goto v_resetjp_366_;
}
v_resetjp_366_:
{
lean_object* v___x_370_; 
if (v_isShared_368_ == 0)
{
lean_ctor_set_tag(v___x_367_, 0);
v___x_370_ = v___x_367_;
goto v_reusejp_369_;
}
else
{
lean_object* v_reuseFailAlloc_371_; 
v_reuseFailAlloc_371_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_371_, 0, v_a_365_);
v___x_370_ = v_reuseFailAlloc_371_;
goto v_reusejp_369_;
}
v_reusejp_369_:
{
v_val_353_ = v___x_370_;
goto v___jp_352_;
}
}
}
v___jp_352_:
{
lean_object* v___x_354_; lean_object* v___x_355_; 
v___x_354_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_354_, 0, v_val_353_);
v___x_355_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_350_, v___x_351_, v___x_354_, v___f_349_);
return v___x_355_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_acceptSelector___lam__4___boxed(lean_object* v_s_373_, lean_object* v_waiter_374_, lean_object* v___y_375_){
_start:
{
lean_object* v_res_376_; 
v_res_376_ = l_Std_Async_TCP_Socket_Server_acceptSelector___lam__4(v_s_373_, v_waiter_374_);
return v_res_376_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_acceptSelector___lam__5(lean_object* v_s_377_){
_start:
{
lean_object* v_val_380_; lean_object* v___x_382_; 
v___x_382_ = lean_uv_tcp_cancel_accept(v_s_377_);
if (lean_ptr_tag(v___x_382_) == 0)
{
lean_object* v_a_383_; lean_object* v___x_385_; uint8_t v_isShared_386_; uint8_t v_isSharedCheck_390_; 
v_a_383_ = lean_ctor_get(v___x_382_, 0);
v_isSharedCheck_390_ = !lean_is_exclusive(v___x_382_);
if (v_isSharedCheck_390_ == 0)
{
v___x_385_ = v___x_382_;
v_isShared_386_ = v_isSharedCheck_390_;
goto v_resetjp_384_;
}
else
{
lean_inc(v_a_383_);
lean_dec(v___x_382_);
v___x_385_ = lean_box(0);
v_isShared_386_ = v_isSharedCheck_390_;
goto v_resetjp_384_;
}
v_resetjp_384_:
{
lean_object* v___x_388_; 
if (v_isShared_386_ == 0)
{
lean_ctor_set_tag(v___x_385_, 1);
v___x_388_ = v___x_385_;
goto v_reusejp_387_;
}
else
{
lean_object* v_reuseFailAlloc_389_; 
v_reuseFailAlloc_389_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_389_, 0, v_a_383_);
v___x_388_ = v_reuseFailAlloc_389_;
goto v_reusejp_387_;
}
v_reusejp_387_:
{
v_val_380_ = v___x_388_;
goto v___jp_379_;
}
}
}
else
{
lean_object* v_a_391_; lean_object* v___x_393_; uint8_t v_isShared_394_; uint8_t v_isSharedCheck_398_; 
v_a_391_ = lean_ctor_get(v___x_382_, 0);
v_isSharedCheck_398_ = !lean_is_exclusive(v___x_382_);
if (v_isSharedCheck_398_ == 0)
{
v___x_393_ = v___x_382_;
v_isShared_394_ = v_isSharedCheck_398_;
goto v_resetjp_392_;
}
else
{
lean_inc(v_a_391_);
lean_dec(v___x_382_);
v___x_393_ = lean_box(0);
v_isShared_394_ = v_isSharedCheck_398_;
goto v_resetjp_392_;
}
v_resetjp_392_:
{
lean_object* v___x_396_; 
if (v_isShared_394_ == 0)
{
lean_ctor_set_tag(v___x_393_, 0);
v___x_396_ = v___x_393_;
goto v_reusejp_395_;
}
else
{
lean_object* v_reuseFailAlloc_397_; 
v_reuseFailAlloc_397_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_397_, 0, v_a_391_);
v___x_396_ = v_reuseFailAlloc_397_;
goto v_reusejp_395_;
}
v_reusejp_395_:
{
v_val_380_ = v___x_396_;
goto v___jp_379_;
}
}
}
v___jp_379_:
{
lean_object* v___x_381_; 
v___x_381_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_381_, 0, v_val_380_);
return v___x_381_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_acceptSelector___lam__5___boxed(lean_object* v_s_399_, lean_object* v___y_400_){
_start:
{
lean_object* v_res_401_; 
v_res_401_ = l_Std_Async_TCP_Socket_Server_acceptSelector___lam__5(v_s_399_);
lean_dec(v_s_399_);
return v_res_401_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_acceptSelector(lean_object* v_s_402_){
_start:
{
lean_object* v___f_403_; lean_object* v___f_404_; lean_object* v___f_405_; lean_object* v___x_406_; 
lean_inc_n(v_s_402_, 2);
v___f_403_ = lean_alloc_closure((void*)(l_Std_Async_TCP_Socket_Server_acceptSelector___lam__0___boxed), 2, 1);
lean_closure_set(v___f_403_, 0, v_s_402_);
v___f_404_ = lean_alloc_closure((void*)(l_Std_Async_TCP_Socket_Server_acceptSelector___lam__4___boxed), 3, 1);
lean_closure_set(v___f_404_, 0, v_s_402_);
v___f_405_ = lean_alloc_closure((void*)(l_Std_Async_TCP_Socket_Server_acceptSelector___lam__5___boxed), 2, 1);
lean_closure_set(v___f_405_, 0, v_s_402_);
v___x_406_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_406_, 0, v___f_403_);
lean_ctor_set(v___x_406_, 1, v___f_404_);
lean_ctor_set(v___x_406_, 2, v___f_405_);
return v___x_406_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Server_close(lean_object* v_s_407_){
_start:
{
lean_object* v___x_409_; 
v___x_409_ = lean_uv_tcp_close(v_s_407_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_409_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_409_);
lean_dec_ref(v___x_409_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_close___boxed(lean_object* v_s_410_, lean_object* v_a_411_){
_start:
{
lean_object* v_res_412_; 
{
struct lean_results_1 _res = l_Std_Async_TCP_Socket_Server_close(v_s_410_);
v_res_412_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_412_, 0, _res.v0);
}
lean_dec(v_s_410_);
return v_res_412_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Server_getSockName(lean_object* v_s_413_){
_start:
{
lean_object* v___x_415_; 
v___x_415_ = lean_uv_tcp_getsockname(v_s_413_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_415_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_415_);
lean_dec_ref(v___x_415_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_getSockName___boxed(lean_object* v_s_416_, lean_object* v_a_417_){
_start:
{
lean_object* v_res_418_; 
{
struct lean_results_1 _res = l_Std_Async_TCP_Socket_Server_getSockName(v_s_416_);
v_res_418_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_418_, 0, _res.v0);
}
lean_dec(v_s_416_);
return v_res_418_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Server_noDelay(lean_object* v_s_419_){
_start:
{
lean_object* v___x_421_; 
v___x_421_ = lean_uv_tcp_nodelay(v_s_419_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_421_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_421_);
lean_dec_ref(v___x_421_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_noDelay___boxed(lean_object* v_s_422_, lean_object* v_a_423_){
_start:
{
lean_object* v_res_424_; 
{
struct lean_results_1 _res = l_Std_Async_TCP_Socket_Server_noDelay(v_s_422_);
v_res_424_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_424_, 0, _res.v0);
}
lean_dec(v_s_422_);
return v_res_424_;
}
}
static lean_object* _init_l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__12(void){
_start:
{
lean_object* v___x_451_; lean_object* v___x_452_; 
v___x_451_ = ((lean_object*)(l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__10));
v___x_452_ = l_Lean_mkAtom(v___x_451_);
return v___x_452_;
}
}
static lean_object* _init_l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__13(void){
_start:
{
lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; 
v___x_453_ = lean_obj_once(&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__12, &l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__12_once, _init_l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__12);
v___x_454_ = ((lean_object*)(l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__5));
v___x_455_ = lean_array_push(v___x_454_, v___x_453_);
return v___x_455_;
}
}
static lean_object* _init_l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__17(void){
_start:
{
lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; 
v___x_466_ = ((lean_object*)(l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__16));
v___x_467_ = ((lean_object*)(l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__5));
v___x_468_ = lean_array_push(v___x_467_, v___x_466_);
return v___x_468_;
}
}
static lean_object* _init_l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__18(void){
_start:
{
lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; 
v___x_469_ = lean_obj_once(&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__17, &l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__17_once, _init_l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__17);
v___x_470_ = ((lean_object*)(l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__15));
v___x_471_ = lean_box(2);
v___x_472_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_472_, 0, v___x_471_);
lean_ctor_set(v___x_472_, 1, v___x_470_);
lean_ctor_set(v___x_472_, 2, v___x_469_);
return v___x_472_;
}
}
static lean_object* _init_l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__19(void){
_start:
{
lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; 
v___x_473_ = lean_obj_once(&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__18, &l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__18_once, _init_l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__18);
v___x_474_ = lean_obj_once(&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__13, &l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__13_once, _init_l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__13);
v___x_475_ = lean_array_push(v___x_474_, v___x_473_);
return v___x_475_;
}
}
static lean_object* _init_l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__20(void){
_start:
{
lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; 
v___x_476_ = lean_obj_once(&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__19, &l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__19_once, _init_l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__19);
v___x_477_ = ((lean_object*)(l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__11));
v___x_478_ = lean_box(2);
v___x_479_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_479_, 0, v___x_478_);
lean_ctor_set(v___x_479_, 1, v___x_477_);
lean_ctor_set(v___x_479_, 2, v___x_476_);
return v___x_479_;
}
}
static lean_object* _init_l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__21(void){
_start:
{
lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; 
v___x_480_ = lean_obj_once(&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__20, &l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__20_once, _init_l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__20);
v___x_481_ = ((lean_object*)(l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__5));
v___x_482_ = lean_array_push(v___x_481_, v___x_480_);
return v___x_482_;
}
}
static lean_object* _init_l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__22(void){
_start:
{
lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; 
v___x_483_ = lean_obj_once(&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__21, &l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__21_once, _init_l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__21);
v___x_484_ = ((lean_object*)(l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__9));
v___x_485_ = lean_box(2);
v___x_486_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_486_, 0, v___x_485_);
lean_ctor_set(v___x_486_, 1, v___x_484_);
lean_ctor_set(v___x_486_, 2, v___x_483_);
return v___x_486_;
}
}
static lean_object* _init_l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__23(void){
_start:
{
lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; 
v___x_487_ = lean_obj_once(&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__22, &l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__22_once, _init_l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__22);
v___x_488_ = ((lean_object*)(l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__5));
v___x_489_ = lean_array_push(v___x_488_, v___x_487_);
return v___x_489_;
}
}
static lean_object* _init_l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__24(void){
_start:
{
lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; 
v___x_490_ = lean_obj_once(&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__23, &l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__23_once, _init_l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__23);
v___x_491_ = ((lean_object*)(l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__7));
v___x_492_ = lean_box(2);
v___x_493_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_493_, 0, v___x_492_);
lean_ctor_set(v___x_493_, 1, v___x_491_);
lean_ctor_set(v___x_493_, 2, v___x_490_);
return v___x_493_;
}
}
static lean_object* _init_l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__25(void){
_start:
{
lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; 
v___x_494_ = lean_obj_once(&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__24, &l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__24_once, _init_l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__24);
v___x_495_ = ((lean_object*)(l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__5));
v___x_496_ = lean_array_push(v___x_495_, v___x_494_);
return v___x_496_;
}
}
static lean_object* _init_l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__26(void){
_start:
{
lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; 
v___x_497_ = lean_obj_once(&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__25, &l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__25_once, _init_l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__25);
v___x_498_ = ((lean_object*)(l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__4));
v___x_499_ = lean_box(2);
v___x_500_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_500_, 0, v___x_499_);
lean_ctor_set(v___x_500_, 1, v___x_498_);
lean_ctor_set(v___x_500_, 2, v___x_497_);
return v___x_500_;
}
}
static lean_object* _init_l_Std_Async_TCP_Socket_Server_keepAlive___auto__1(void){
_start:
{
lean_object* v___x_501_; 
v___x_501_ = lean_obj_once(&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__26, &l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__26_once, _init_l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__26);
return v___x_501_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Server_keepAlive___redArg(lean_object* v_s_502_, uint8_t v_enable_503_, lean_object* v_delay_504_){
_start:
{
lean_object* v___y_506_; uint8_t v___y_507_; 
{
struct lean_results_1 _res = l___private_Std_Async_TCP_0__Std_Async_TCP_Socket_keepAliveDelay(v_delay_504_);
v___y_506_ = _res.v0;
v___y_507_ = _res.v1;
}
if (v___y_507_ == 0)
{
uint8_t v___x_508_; uint32_t v___x_509_; lean_object* v___x_510_; 
v___x_508_ = lean_bool_to_int8(v_enable_503_);
v___x_509_ = lean_unbox_uint32(v___y_506_);
lean_dec(v___y_506_);
v___x_510_ = lean_uv_tcp_keepalive(v_s_502_, v___x_508_, v___x_509_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_510_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_510_);
lean_dec_ref(v___x_510_);
return _res;
}
else
{
uint8_t v_tag_511_; 
v_tag_511_ = 1;
struct lean_results_1 _res = {v___y_506_, v_tag_511_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___redArg___boxed(lean_object* v_s_512_, lean_object* v_enable_513_, lean_object* v_delay_514_, lean_object* v_a_515_){
_start:
{
uint8_t v_enable_boxed_516_; lean_object* v_res_517_; 
v_enable_boxed_516_ = lean_unbox(v_enable_513_);
{
struct lean_results_1 _res = l_Std_Async_TCP_Socket_Server_keepAlive___redArg(v_s_512_, v_enable_boxed_516_, v_delay_514_);
v_res_517_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_517_, 0, _res.v0);
}
lean_dec(v_delay_514_);
lean_dec(v_s_512_);
return v_res_517_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Server_keepAlive(lean_object* v_s_518_, uint8_t v_enable_519_, lean_object* v_delay_520_, lean_object* v_x_521_){
_start:
{
lean_object* v___y_523_; uint8_t v___y_524_; 
{
struct lean_results_1 _res = l___private_Std_Async_TCP_0__Std_Async_TCP_Socket_keepAliveDelay(v_delay_520_);
v___y_523_ = _res.v0;
v___y_524_ = _res.v1;
}
if (v___y_524_ == 0)
{
uint8_t v___x_525_; uint32_t v___x_526_; lean_object* v___x_527_; 
v___x_525_ = lean_bool_to_int8(v_enable_519_);
v___x_526_ = lean_unbox_uint32(v___y_523_);
lean_dec(v___y_523_);
v___x_527_ = lean_uv_tcp_keepalive(v_s_518_, v___x_525_, v___x_526_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_527_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_527_);
lean_dec_ref(v___x_527_);
return _res;
}
else
{
uint8_t v_tag_528_; 
v_tag_528_ = 1;
struct lean_results_1 _res = {v___y_523_, v_tag_528_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Server_keepAlive___boxed(lean_object* v_s_529_, lean_object* v_enable_530_, lean_object* v_delay_531_, lean_object* v_x_532_, lean_object* v_a_533_){
_start:
{
uint8_t v_enable_boxed_534_; lean_object* v_res_535_; 
v_enable_boxed_534_ = lean_unbox(v_enable_530_);
{
struct lean_results_1 _res = l_Std_Async_TCP_Socket_Server_keepAlive(v_s_529_, v_enable_boxed_534_, v_delay_531_, v_x_532_);
v_res_535_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_535_, 0, _res.v0);
}
lean_dec(v_delay_531_);
lean_dec(v_s_529_);
return v_res_535_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Client_mk(){
_start:
{
lean_object* v___x_537_; 
v___x_537_ = lean_uv_tcp_new();
if (lean_ptr_tag(v___x_537_) == 0)
{
lean_object* v_a_538_; uint8_t v_tag_539_; 
v_a_538_ = lean_ctor_get(v___x_537_, 0);
lean_inc(v_a_538_);
lean_dec_ref_known(v___x_537_, 1);
v_tag_539_ = 0;
struct lean_results_1 _res = {v_a_538_, v_tag_539_};
return _res;
}
else
{
lean_object* v_a_540_; uint8_t v_tag_541_; 
v_a_540_ = lean_ctor_get(v___x_537_, 0);
lean_inc(v_a_540_);
lean_dec_ref_known(v___x_537_, 1);
v_tag_541_ = 1;
struct lean_results_1 _res = {v_a_540_, v_tag_541_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_mk___boxed(lean_object* v_a_542_){
_start:
{
lean_object* v_res_543_; 
{
struct lean_results_1 _res = l_Std_Async_TCP_Socket_Client_mk();
v_res_543_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_543_, 0, _res.v0);
}
return v_res_543_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Client_bind(lean_object* v_s_544_, lean_object* v_addr_545_){
_start:
{
lean_object* v___x_547_; 
v___x_547_ = lean_uv_tcp_bind(v_s_544_, v_addr_545_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_547_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_547_);
lean_dec_ref(v___x_547_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_bind___boxed(lean_object* v_s_548_, lean_object* v_addr_549_, lean_object* v_a_550_){
_start:
{
lean_object* v_res_551_; 
{
struct lean_results_1 _res = l_Std_Async_TCP_Socket_Client_bind(v_s_548_, v_addr_549_);
v_res_551_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_551_, 0, _res.v0);
}
lean_dec_ref(v_addr_549_);
lean_dec(v_s_548_);
return v_res_551_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Client_connect___lam__0(lean_object* v___x_552_, lean_object* v_x_553_){
_start:
{
if (!lean_is_scalar(v_x_553_))
{
lean_object* v_val_556_; 
lean_dec_ref(v___x_552_);
v_val_556_ = lean_ctor_get(v_x_553_, 0);
lean_inc(v_val_556_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v_val_556_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v_val_556_);
lean_dec_ref(v_val_556_);
return _res;
}
else
{
lean_object* v___x_554_; uint8_t v_tag_555_; 
v___x_554_ = lean_mk_io_user_error(v___x_552_);
v_tag_555_ = 0;
struct lean_results_1 _res = {v___x_554_, v_tag_555_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_connect___lam__0___boxed(lean_object* v___x_557_, lean_object* v_x_558_){
_start:
{
lean_object* v_res_559_; 
{
struct lean_results_1 _res = l_Std_Async_TCP_Socket_Client_connect___lam__0(v___x_557_, v_x_558_);
v_res_559_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_559_, 0, _res.v0);
}
lean_dec(v_x_558_);
return v_res_559_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_connect___lam__1(lean_object* v___f_560_, lean_object* v_x_561_){
_start:
{
if (lean_ptr_tag(v_x_561_) == 0)
{
lean_object* v_a_563_; lean_object* v___x_565_; uint8_t v_isShared_566_; uint8_t v_isSharedCheck_571_; 
lean_dec_ref(v___f_560_);
v_a_563_ = lean_ctor_get(v_x_561_, 0);
v_isSharedCheck_571_ = !lean_is_exclusive(v_x_561_);
if (v_isSharedCheck_571_ == 0)
{
v___x_565_ = v_x_561_;
v_isShared_566_ = v_isSharedCheck_571_;
goto v_resetjp_564_;
}
else
{
lean_inc(v_a_563_);
lean_dec(v_x_561_);
v___x_565_ = lean_box(0);
v_isShared_566_ = v_isSharedCheck_571_;
goto v_resetjp_564_;
}
v_resetjp_564_:
{
lean_object* v___x_568_; 
if (v_isShared_566_ == 0)
{
v___x_568_ = v___x_565_;
goto v_reusejp_567_;
}
else
{
lean_object* v_reuseFailAlloc_570_; 
v_reuseFailAlloc_570_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_570_, 0, v_a_563_);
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
else
{
lean_object* v_a_572_; 
v_a_572_ = lean_ctor_get(v_x_561_, 0);
lean_inc(v_a_572_);
lean_dec_ref_known(v_x_561_, 1);
if (lean_obj_tag(v_a_572_) == 0)
{
lean_object* v_a_573_; lean_object* v___x_575_; uint8_t v_isShared_576_; uint8_t v_isSharedCheck_581_; 
lean_dec_ref(v___f_560_);
v_a_573_ = lean_ctor_get(v_a_572_, 0);
v_isSharedCheck_581_ = !lean_is_exclusive(v_a_572_);
if (v_isSharedCheck_581_ == 0)
{
v___x_575_ = v_a_572_;
v_isShared_576_ = v_isSharedCheck_581_;
goto v_resetjp_574_;
}
else
{
lean_inc(v_a_573_);
lean_dec(v_a_572_);
v___x_575_ = lean_box(0);
v_isShared_576_ = v_isSharedCheck_581_;
goto v_resetjp_574_;
}
v_resetjp_574_:
{
lean_object* v___x_578_; 
if (v_isShared_576_ == 0)
{
v___x_578_ = v___x_575_;
goto v_reusejp_577_;
}
else
{
lean_object* v_reuseFailAlloc_580_; 
v_reuseFailAlloc_580_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_580_, 0, v_a_573_);
v___x_578_ = v_reuseFailAlloc_580_;
goto v_reusejp_577_;
}
v_reusejp_577_:
{
lean_object* v___x_579_; 
v___x_579_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_579_, 0, v___x_578_);
return v___x_579_;
}
}
}
else
{
lean_object* v_a_582_; lean_object* v___x_583_; lean_object* v___x_584_; uint8_t v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; 
v_a_582_ = lean_ctor_get(v_a_572_, 0);
lean_inc(v_a_582_);
lean_dec_ref_known(v_a_572_, 1);
v___x_583_ = lean_io_promise_result_opt(v_a_582_);
lean_dec(v_a_582_);
v___x_584_ = lean_unsigned_to_nat(0u);
v___x_585_ = 1;
v___x_586_ = lean_task_map(v___f_560_, v___x_583_, v___x_584_, v___x_585_);
v___x_587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_587_, 0, v___x_586_);
return v___x_587_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_connect___lam__1___boxed(lean_object* v___f_588_, lean_object* v_x_589_, lean_object* v___y_590_){
_start:
{
lean_object* v_res_591_; 
v_res_591_ = l_Std_Async_TCP_Socket_Client_connect___lam__1(v___f_588_, v_x_589_);
return v_res_591_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_connect(lean_object* v_s_596_, lean_object* v_addr_597_){
_start:
{
lean_object* v___f_599_; lean_object* v___x_600_; uint8_t v___x_601_; lean_object* v_val_603_; lean_object* v___x_607_; 
v___f_599_ = ((lean_object*)(l_Std_Async_TCP_Socket_Client_connect___closed__1));
v___x_600_ = lean_unsigned_to_nat(0u);
v___x_601_ = 0;
v___x_607_ = lean_uv_tcp_connect(v_s_596_, v_addr_597_);
if (lean_ptr_tag(v___x_607_) == 0)
{
lean_object* v_a_608_; lean_object* v___x_610_; uint8_t v_isShared_611_; uint8_t v_isSharedCheck_615_; 
v_a_608_ = lean_ctor_get(v___x_607_, 0);
v_isSharedCheck_615_ = !lean_is_exclusive(v___x_607_);
if (v_isSharedCheck_615_ == 0)
{
v___x_610_ = v___x_607_;
v_isShared_611_ = v_isSharedCheck_615_;
goto v_resetjp_609_;
}
else
{
lean_inc(v_a_608_);
lean_dec(v___x_607_);
v___x_610_ = lean_box(0);
v_isShared_611_ = v_isSharedCheck_615_;
goto v_resetjp_609_;
}
v_resetjp_609_:
{
lean_object* v___x_613_; 
if (v_isShared_611_ == 0)
{
lean_ctor_set_tag(v___x_610_, 1);
v___x_613_ = v___x_610_;
goto v_reusejp_612_;
}
else
{
lean_object* v_reuseFailAlloc_614_; 
v_reuseFailAlloc_614_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_614_, 0, v_a_608_);
v___x_613_ = v_reuseFailAlloc_614_;
goto v_reusejp_612_;
}
v_reusejp_612_:
{
v_val_603_ = v___x_613_;
goto v___jp_602_;
}
}
}
else
{
lean_object* v_a_616_; lean_object* v___x_618_; uint8_t v_isShared_619_; uint8_t v_isSharedCheck_623_; 
v_a_616_ = lean_ctor_get(v___x_607_, 0);
v_isSharedCheck_623_ = !lean_is_exclusive(v___x_607_);
if (v_isSharedCheck_623_ == 0)
{
v___x_618_ = v___x_607_;
v_isShared_619_ = v_isSharedCheck_623_;
goto v_resetjp_617_;
}
else
{
lean_inc(v_a_616_);
lean_dec(v___x_607_);
v___x_618_ = lean_box(0);
v_isShared_619_ = v_isSharedCheck_623_;
goto v_resetjp_617_;
}
v_resetjp_617_:
{
lean_object* v___x_621_; 
if (v_isShared_619_ == 0)
{
lean_ctor_set_tag(v___x_618_, 0);
v___x_621_ = v___x_618_;
goto v_reusejp_620_;
}
else
{
lean_object* v_reuseFailAlloc_622_; 
v_reuseFailAlloc_622_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_622_, 0, v_a_616_);
v___x_621_ = v_reuseFailAlloc_622_;
goto v_reusejp_620_;
}
v_reusejp_620_:
{
v_val_603_ = v___x_621_;
goto v___jp_602_;
}
}
}
v___jp_602_:
{
lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; 
v___x_604_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_604_, 0, v_val_603_);
v___x_605_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_605_, 0, v___x_604_);
v___x_606_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_600_, v___x_601_, v___x_605_, v___f_599_);
return v___x_606_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_connect___boxed(lean_object* v_s_624_, lean_object* v_addr_625_, lean_object* v_a_626_){
_start:
{
lean_object* v_res_627_; 
v_res_627_ = l_Std_Async_TCP_Socket_Client_connect(v_s_624_, v_addr_625_);
lean_dec_ref(v_addr_625_);
lean_dec(v_s_624_);
return v_res_627_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_sendAll(lean_object* v_s_628_, lean_object* v_data_629_){
_start:
{
lean_object* v___f_631_; lean_object* v___x_632_; uint8_t v___x_633_; lean_object* v_val_635_; lean_object* v___x_639_; 
v___f_631_ = ((lean_object*)(l_Std_Async_TCP_Socket_Client_connect___closed__1));
v___x_632_ = lean_unsigned_to_nat(0u);
v___x_633_ = 0;
v___x_639_ = lean_uv_tcp_send(v_s_628_, v_data_629_);
if (lean_ptr_tag(v___x_639_) == 0)
{
lean_object* v_a_640_; lean_object* v___x_642_; uint8_t v_isShared_643_; uint8_t v_isSharedCheck_647_; 
v_a_640_ = lean_ctor_get(v___x_639_, 0);
v_isSharedCheck_647_ = !lean_is_exclusive(v___x_639_);
if (v_isSharedCheck_647_ == 0)
{
v___x_642_ = v___x_639_;
v_isShared_643_ = v_isSharedCheck_647_;
goto v_resetjp_641_;
}
else
{
lean_inc(v_a_640_);
lean_dec(v___x_639_);
v___x_642_ = lean_box(0);
v_isShared_643_ = v_isSharedCheck_647_;
goto v_resetjp_641_;
}
v_resetjp_641_:
{
lean_object* v___x_645_; 
if (v_isShared_643_ == 0)
{
lean_ctor_set_tag(v___x_642_, 1);
v___x_645_ = v___x_642_;
goto v_reusejp_644_;
}
else
{
lean_object* v_reuseFailAlloc_646_; 
v_reuseFailAlloc_646_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_646_, 0, v_a_640_);
v___x_645_ = v_reuseFailAlloc_646_;
goto v_reusejp_644_;
}
v_reusejp_644_:
{
v_val_635_ = v___x_645_;
goto v___jp_634_;
}
}
}
else
{
lean_object* v_a_648_; lean_object* v___x_650_; uint8_t v_isShared_651_; uint8_t v_isSharedCheck_655_; 
v_a_648_ = lean_ctor_get(v___x_639_, 0);
v_isSharedCheck_655_ = !lean_is_exclusive(v___x_639_);
if (v_isSharedCheck_655_ == 0)
{
v___x_650_ = v___x_639_;
v_isShared_651_ = v_isSharedCheck_655_;
goto v_resetjp_649_;
}
else
{
lean_inc(v_a_648_);
lean_dec(v___x_639_);
v___x_650_ = lean_box(0);
v_isShared_651_ = v_isSharedCheck_655_;
goto v_resetjp_649_;
}
v_resetjp_649_:
{
lean_object* v___x_653_; 
if (v_isShared_651_ == 0)
{
lean_ctor_set_tag(v___x_650_, 0);
v___x_653_ = v___x_650_;
goto v_reusejp_652_;
}
else
{
lean_object* v_reuseFailAlloc_654_; 
v_reuseFailAlloc_654_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_654_, 0, v_a_648_);
v___x_653_ = v_reuseFailAlloc_654_;
goto v_reusejp_652_;
}
v_reusejp_652_:
{
v_val_635_ = v___x_653_;
goto v___jp_634_;
}
}
}
v___jp_634_:
{
lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; 
v___x_636_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_636_, 0, v_val_635_);
v___x_637_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_637_, 0, v___x_636_);
v___x_638_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_632_, v___x_633_, v___x_637_, v___f_631_);
return v___x_638_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_sendAll___boxed(lean_object* v_s_656_, lean_object* v_data_657_, lean_object* v_a_658_){
_start:
{
lean_object* v_res_659_; 
v_res_659_ = l_Std_Async_TCP_Socket_Client_sendAll(v_s_656_, v_data_657_);
lean_dec(v_s_656_);
return v_res_659_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_send(lean_object* v_s_660_, lean_object* v_data_661_){
_start:
{
lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___f_666_; lean_object* v___x_667_; uint8_t v___x_668_; lean_object* v_val_670_; lean_object* v___x_674_; 
v___x_663_ = lean_unsigned_to_nat(1u);
v___x_664_ = lean_mk_empty_array_with_capacity(v___x_663_);
v___x_665_ = lean_array_push(v___x_664_, v_data_661_);
v___f_666_ = ((lean_object*)(l_Std_Async_TCP_Socket_Client_connect___closed__1));
v___x_667_ = lean_unsigned_to_nat(0u);
v___x_668_ = 0;
v___x_674_ = lean_uv_tcp_send(v_s_660_, v___x_665_);
if (lean_ptr_tag(v___x_674_) == 0)
{
lean_object* v_a_675_; lean_object* v___x_677_; uint8_t v_isShared_678_; uint8_t v_isSharedCheck_682_; 
v_a_675_ = lean_ctor_get(v___x_674_, 0);
v_isSharedCheck_682_ = !lean_is_exclusive(v___x_674_);
if (v_isSharedCheck_682_ == 0)
{
v___x_677_ = v___x_674_;
v_isShared_678_ = v_isSharedCheck_682_;
goto v_resetjp_676_;
}
else
{
lean_inc(v_a_675_);
lean_dec(v___x_674_);
v___x_677_ = lean_box(0);
v_isShared_678_ = v_isSharedCheck_682_;
goto v_resetjp_676_;
}
v_resetjp_676_:
{
lean_object* v___x_680_; 
if (v_isShared_678_ == 0)
{
lean_ctor_set_tag(v___x_677_, 1);
v___x_680_ = v___x_677_;
goto v_reusejp_679_;
}
else
{
lean_object* v_reuseFailAlloc_681_; 
v_reuseFailAlloc_681_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_681_, 0, v_a_675_);
v___x_680_ = v_reuseFailAlloc_681_;
goto v_reusejp_679_;
}
v_reusejp_679_:
{
v_val_670_ = v___x_680_;
goto v___jp_669_;
}
}
}
else
{
lean_object* v_a_683_; lean_object* v___x_685_; uint8_t v_isShared_686_; uint8_t v_isSharedCheck_690_; 
v_a_683_ = lean_ctor_get(v___x_674_, 0);
v_isSharedCheck_690_ = !lean_is_exclusive(v___x_674_);
if (v_isSharedCheck_690_ == 0)
{
v___x_685_ = v___x_674_;
v_isShared_686_ = v_isSharedCheck_690_;
goto v_resetjp_684_;
}
else
{
lean_inc(v_a_683_);
lean_dec(v___x_674_);
v___x_685_ = lean_box(0);
v_isShared_686_ = v_isSharedCheck_690_;
goto v_resetjp_684_;
}
v_resetjp_684_:
{
lean_object* v___x_688_; 
if (v_isShared_686_ == 0)
{
lean_ctor_set_tag(v___x_685_, 0);
v___x_688_ = v___x_685_;
goto v_reusejp_687_;
}
else
{
lean_object* v_reuseFailAlloc_689_; 
v_reuseFailAlloc_689_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_689_, 0, v_a_683_);
v___x_688_ = v_reuseFailAlloc_689_;
goto v_reusejp_687_;
}
v_reusejp_687_:
{
v_val_670_ = v___x_688_;
goto v___jp_669_;
}
}
}
v___jp_669_:
{
lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; 
v___x_671_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_671_, 0, v_val_670_);
v___x_672_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_672_, 0, v___x_671_);
v___x_673_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_667_, v___x_668_, v___x_672_, v___f_666_);
return v___x_673_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_send___boxed(lean_object* v_s_691_, lean_object* v_data_692_, lean_object* v_a_693_){
_start:
{
lean_object* v_res_694_; 
v_res_694_ = l_Std_Async_TCP_Socket_Client_send(v_s_691_, v_data_692_);
lean_dec(v_s_691_);
return v_res_694_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Client_recv_x3f___lam__0(lean_object* v___x_695_, lean_object* v_x_696_){
_start:
{
if (!lean_is_scalar(v_x_696_))
{
lean_object* v_val_699_; 
lean_dec_ref(v___x_695_);
v_val_699_ = lean_ctor_get(v_x_696_, 0);
lean_inc(v_val_699_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v_val_699_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v_val_699_);
lean_dec_ref(v_val_699_);
return _res;
}
else
{
lean_object* v___x_697_; uint8_t v_tag_698_; 
v___x_697_ = lean_mk_io_user_error(v___x_695_);
v_tag_698_ = 0;
struct lean_results_1 _res = {v___x_697_, v_tag_698_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recv_x3f___lam__0___boxed(lean_object* v___x_700_, lean_object* v_x_701_){
_start:
{
lean_object* v_res_702_; 
{
struct lean_results_1 _res = l_Std_Async_TCP_Socket_Client_recv_x3f___lam__0(v___x_700_, v_x_701_);
v_res_702_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_702_, 0, _res.v0);
}
lean_dec(v_x_701_);
return v_res_702_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recv_x3f___lam__1(lean_object* v___f_703_, lean_object* v_x_704_){
_start:
{
if (lean_ptr_tag(v_x_704_) == 0)
{
lean_object* v_a_706_; lean_object* v___x_708_; uint8_t v_isShared_709_; uint8_t v_isSharedCheck_714_; 
lean_dec_ref(v___f_703_);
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
lean_object* v_a_715_; 
v_a_715_ = lean_ctor_get(v_x_704_, 0);
lean_inc(v_a_715_);
lean_dec_ref_known(v_x_704_, 1);
if (lean_obj_tag(v_a_715_) == 0)
{
lean_object* v_a_716_; lean_object* v___x_718_; uint8_t v_isShared_719_; uint8_t v_isSharedCheck_724_; 
lean_dec_ref(v___f_703_);
v_a_716_ = lean_ctor_get(v_a_715_, 0);
v_isSharedCheck_724_ = !lean_is_exclusive(v_a_715_);
if (v_isSharedCheck_724_ == 0)
{
v___x_718_ = v_a_715_;
v_isShared_719_ = v_isSharedCheck_724_;
goto v_resetjp_717_;
}
else
{
lean_inc(v_a_716_);
lean_dec(v_a_715_);
v___x_718_ = lean_box(0);
v_isShared_719_ = v_isSharedCheck_724_;
goto v_resetjp_717_;
}
v_resetjp_717_:
{
lean_object* v___x_721_; 
if (v_isShared_719_ == 0)
{
v___x_721_ = v___x_718_;
goto v_reusejp_720_;
}
else
{
lean_object* v_reuseFailAlloc_723_; 
v_reuseFailAlloc_723_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_723_, 0, v_a_716_);
v___x_721_ = v_reuseFailAlloc_723_;
goto v_reusejp_720_;
}
v_reusejp_720_:
{
lean_object* v___x_722_; 
v___x_722_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_722_, 0, v___x_721_);
return v___x_722_;
}
}
}
else
{
lean_object* v_a_725_; lean_object* v___x_726_; lean_object* v___x_727_; uint8_t v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; 
v_a_725_ = lean_ctor_get(v_a_715_, 0);
lean_inc(v_a_725_);
lean_dec_ref_known(v_a_715_, 1);
v___x_726_ = lean_io_promise_result_opt(v_a_725_);
lean_dec(v_a_725_);
v___x_727_ = lean_unsigned_to_nat(0u);
v___x_728_ = 1;
v___x_729_ = lean_task_map(v___f_703_, v___x_726_, v___x_727_, v___x_728_);
v___x_730_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_730_, 0, v___x_729_);
return v___x_730_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recv_x3f___lam__1___boxed(lean_object* v___f_731_, lean_object* v_x_732_, lean_object* v___y_733_){
_start:
{
lean_object* v_res_734_; 
v_res_734_ = l_Std_Async_TCP_Socket_Client_recv_x3f___lam__1(v___f_731_, v_x_732_);
return v_res_734_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recv_x3f(lean_object* v_s_739_, uint64_t v_size_740_){
_start:
{
lean_object* v___f_742_; lean_object* v___x_743_; uint8_t v___x_744_; lean_object* v_val_746_; lean_object* v___x_750_; 
v___f_742_ = ((lean_object*)(l_Std_Async_TCP_Socket_Client_recv_x3f___closed__1));
v___x_743_ = lean_unsigned_to_nat(0u);
v___x_744_ = 0;
v___x_750_ = lean_uv_tcp_recv(v_s_739_, v_size_740_);
if (lean_ptr_tag(v___x_750_) == 0)
{
lean_object* v_a_751_; lean_object* v___x_753_; uint8_t v_isShared_754_; uint8_t v_isSharedCheck_758_; 
v_a_751_ = lean_ctor_get(v___x_750_, 0);
v_isSharedCheck_758_ = !lean_is_exclusive(v___x_750_);
if (v_isSharedCheck_758_ == 0)
{
v___x_753_ = v___x_750_;
v_isShared_754_ = v_isSharedCheck_758_;
goto v_resetjp_752_;
}
else
{
lean_inc(v_a_751_);
lean_dec(v___x_750_);
v___x_753_ = lean_box(0);
v_isShared_754_ = v_isSharedCheck_758_;
goto v_resetjp_752_;
}
v_resetjp_752_:
{
lean_object* v___x_756_; 
if (v_isShared_754_ == 0)
{
lean_ctor_set_tag(v___x_753_, 1);
v___x_756_ = v___x_753_;
goto v_reusejp_755_;
}
else
{
lean_object* v_reuseFailAlloc_757_; 
v_reuseFailAlloc_757_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_757_, 0, v_a_751_);
v___x_756_ = v_reuseFailAlloc_757_;
goto v_reusejp_755_;
}
v_reusejp_755_:
{
v_val_746_ = v___x_756_;
goto v___jp_745_;
}
}
}
else
{
lean_object* v_a_759_; lean_object* v___x_761_; uint8_t v_isShared_762_; uint8_t v_isSharedCheck_766_; 
v_a_759_ = lean_ctor_get(v___x_750_, 0);
v_isSharedCheck_766_ = !lean_is_exclusive(v___x_750_);
if (v_isSharedCheck_766_ == 0)
{
v___x_761_ = v___x_750_;
v_isShared_762_ = v_isSharedCheck_766_;
goto v_resetjp_760_;
}
else
{
lean_inc(v_a_759_);
lean_dec(v___x_750_);
v___x_761_ = lean_box(0);
v_isShared_762_ = v_isSharedCheck_766_;
goto v_resetjp_760_;
}
v_resetjp_760_:
{
lean_object* v___x_764_; 
if (v_isShared_762_ == 0)
{
lean_ctor_set_tag(v___x_761_, 0);
v___x_764_ = v___x_761_;
goto v_reusejp_763_;
}
else
{
lean_object* v_reuseFailAlloc_765_; 
v_reuseFailAlloc_765_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_765_, 0, v_a_759_);
v___x_764_ = v_reuseFailAlloc_765_;
goto v_reusejp_763_;
}
v_reusejp_763_:
{
v_val_746_ = v___x_764_;
goto v___jp_745_;
}
}
}
v___jp_745_:
{
lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; 
v___x_747_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_747_, 0, v_val_746_);
v___x_748_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_748_, 0, v___x_747_);
v___x_749_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_743_, v___x_744_, v___x_748_, v___f_742_);
return v___x_749_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recv_x3f___boxed(lean_object* v_s_767_, lean_object* v_size_768_, lean_object* v_a_769_){
_start:
{
uint64_t v_size_boxed_770_; lean_object* v_res_771_; 
v_size_boxed_770_ = lean_unbox_uint64(v_size_768_);
lean_dec_ref(v_size_768_);
v_res_771_ = l_Std_Async_TCP_Socket_Client_recv_x3f(v_s_767_, v_size_boxed_770_);
lean_dec(v_s_767_);
return v_res_771_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Client_recvSelector_spec__0___lam__0(lean_object* v_promise_772_, lean_object* v_value_773_){
_start:
{
lean_object* v___x_775_; 
v___x_775_ = lean_io_promise_resolve(v_value_773_, v_promise_772_);
return v___x_775_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Client_recvSelector_spec__0___lam__0___boxed(lean_object* v_promise_776_, lean_object* v_value_777_, lean_object* v___y_778_){
_start:
{
lean_object* v_res_779_; 
v_res_779_ = l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Client_recvSelector_spec__0___lam__0(v_promise_776_, v_value_777_);
lean_dec(v_promise_776_);
return v_res_779_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Client_recvSelector_spec__0(lean_object* v_val_783_, lean_object* v___x_784_, uint64_t v_size_785_, lean_object* v_w_786_, lean_object* v_lose_787_){
_start:
{
lean_object* v_finished_789_; lean_object* v_promise_790_; lean_object* v_a_792_; lean_object* v___f_796_; lean_object* v___x_797_; uint8_t v___y_799_; uint8_t v___x_817_; 
v_finished_789_ = lean_ctor_get(v_w_786_, 0);
lean_inc(v_finished_789_);
v_promise_790_ = lean_ctor_get(v_w_786_, 1);
lean_inc_n(v_promise_790_, 2);
lean_dec_ref(v_w_786_);
v___f_796_ = lean_alloc_closure((void*)(l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Client_recvSelector_spec__0___lam__0___boxed), 3, 1);
lean_closure_set(v___f_796_, 0, v_promise_790_);
v___x_797_ = lean_st_ref_take(v_finished_789_);
v___x_817_ = lean_unbox(v___x_797_);
lean_dec(v___x_797_);
if (v___x_817_ == 0)
{
uint8_t v___x_818_; 
v___x_818_ = 1;
v___y_799_ = v___x_818_;
goto v___jp_798_;
}
else
{
uint8_t v___x_819_; 
v___x_819_ = 0;
v___y_799_ = v___x_819_;
goto v___jp_798_;
}
v___jp_791_:
{
lean_object* v___x_793_; lean_object* v___x_794_; uint8_t v_tag_795_; 
v___x_793_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_793_, 0, v_a_792_);
v___x_794_ = lean_io_promise_resolve(v___x_793_, v_promise_790_);
lean_dec(v_promise_790_);
v_tag_795_ = 0;
struct lean_results_1 _res = {v___x_794_, v_tag_795_};
return _res;
}
v___jp_798_:
{
uint8_t v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; 
v___x_800_ = 1;
v___x_801_ = lean_box(v___x_800_);
v___x_802_ = lean_st_ref_put(v_finished_789_, v___x_801_);
lean_dec(v_finished_789_);
if (v___y_799_ == 0)
{
lean_object* v___x_803_; 
lean_dec_ref(v___f_796_);
lean_dec(v_promise_790_);
v___x_803_ = lean_apply_1(v_lose_787_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_803_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_803_);
lean_dec_ref(v___x_803_);
return _res;
}
else
{
lean_object* v___y_804_; uint8_t v___y_805_; 
lean_dec_ref(v_lose_787_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00Std_Async_TCP_Socket_Server_acceptSelector_spec__0___redArg(v_val_783_);
v___y_804_ = _res.v0;
v___y_805_ = _res.v1;
}
if (v___y_805_ == 0)
{
lean_object* v___x_806_; 
lean_dec(v___y_804_);
v___x_806_ = lean_uv_tcp_recv(v___x_784_, v_size_785_);
if (lean_ptr_tag(v___x_806_) == 0)
{
lean_object* v_a_807_; lean_object* v___f_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; uint8_t v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; uint8_t v_tag_815_; 
lean_dec(v_promise_790_);
v_a_807_ = lean_ctor_get(v___x_806_, 0);
lean_inc(v_a_807_);
lean_dec_ref_known(v___x_806_, 1);
v___f_808_ = ((lean_object*)(l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Client_recvSelector_spec__0___closed__1));
v___x_809_ = lean_io_promise_result_opt(v_a_807_);
lean_dec(v_a_807_);
v___x_810_ = lean_unsigned_to_nat(0u);
v___x_811_ = lean_task_map(v___f_808_, v___x_809_, v___x_810_, v___y_799_);
v___x_812_ = 0;
v___x_813_ = lean_box(0);
v___x_814_ = lean_io_map_task(v___f_796_, v___x_811_, v___x_810_, v___x_812_);
lean_dec_ref(v___x_814_);
v_tag_815_ = 0;
struct lean_results_1 _res = {v___x_813_, v_tag_815_};
return _res;
}
else
{
lean_object* v_a_816_; 
lean_dec_ref(v___f_796_);
v_a_816_ = lean_ctor_get(v___x_806_, 0);
lean_inc(v_a_816_);
lean_dec_ref_known(v___x_806_, 1);
v_a_792_ = v_a_816_;
goto v___jp_791_;
}
}
else
{
lean_dec_ref(v___f_796_);
v_a_792_ = v___y_804_;
goto v___jp_791_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Client_recvSelector_spec__0___boxed(lean_object* v_val_820_, lean_object* v___x_821_, lean_object* v_size_822_, lean_object* v_w_823_, lean_object* v_lose_824_, lean_object* v___y_825_){
_start:
{
uint64_t v_size_boxed_826_; lean_object* v_res_827_; 
v_size_boxed_826_ = lean_unbox_uint64(v_size_822_);
lean_dec_ref(v_size_822_);
{
struct lean_results_1 _res = l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Client_recvSelector_spec__0(v_val_820_, v___x_821_, v_size_boxed_826_, v_w_823_, v_lose_824_);
v_res_827_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_827_, 0, _res.v0);
}
lean_dec(v___x_821_);
lean_dec_ref(v_val_820_);
return v_res_827_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__0(lean_object* v_x_828_){
_start:
{
if (lean_ptr_tag(v_x_828_) == 0)
{
lean_object* v_a_830_; lean_object* v___x_832_; uint8_t v_isShared_833_; uint8_t v_isSharedCheck_838_; 
v_a_830_ = lean_ctor_get(v_x_828_, 0);
v_isSharedCheck_838_ = !lean_is_exclusive(v_x_828_);
if (v_isSharedCheck_838_ == 0)
{
v___x_832_ = v_x_828_;
v_isShared_833_ = v_isSharedCheck_838_;
goto v_resetjp_831_;
}
else
{
lean_inc(v_a_830_);
lean_dec(v_x_828_);
v___x_832_ = lean_box(0);
v_isShared_833_ = v_isSharedCheck_838_;
goto v_resetjp_831_;
}
v_resetjp_831_:
{
lean_object* v___x_835_; 
if (v_isShared_833_ == 0)
{
v___x_835_ = v___x_832_;
goto v_reusejp_834_;
}
else
{
lean_object* v_reuseFailAlloc_837_; 
v_reuseFailAlloc_837_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_837_, 0, v_a_830_);
v___x_835_ = v_reuseFailAlloc_837_;
goto v_reusejp_834_;
}
v_reusejp_834_:
{
lean_object* v___x_836_; 
v___x_836_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_836_, 0, v___x_835_);
return v___x_836_;
}
}
}
else
{
lean_object* v_a_839_; lean_object* v___x_841_; uint8_t v_isShared_842_; uint8_t v_isSharedCheck_848_; 
v_a_839_ = lean_ctor_get(v_x_828_, 0);
v_isSharedCheck_848_ = !lean_is_exclusive(v_x_828_);
if (v_isSharedCheck_848_ == 0)
{
v___x_841_ = v_x_828_;
v_isShared_842_ = v_isSharedCheck_848_;
goto v_resetjp_840_;
}
else
{
lean_inc(v_a_839_);
lean_dec(v_x_828_);
v___x_841_ = lean_box(0);
v_isShared_842_ = v_isSharedCheck_848_;
goto v_resetjp_840_;
}
v_resetjp_840_:
{
lean_object* v___x_843_; lean_object* v___x_845_; 
v___x_843_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_843_, 0, v_a_839_);
if (v_isShared_842_ == 0)
{
lean_ctor_set(v___x_841_, 0, v___x_843_);
v___x_845_ = v___x_841_;
goto v_reusejp_844_;
}
else
{
lean_object* v_reuseFailAlloc_847_; 
v_reuseFailAlloc_847_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_847_, 0, v___x_843_);
v___x_845_ = v_reuseFailAlloc_847_;
goto v_reusejp_844_;
}
v_reusejp_844_:
{
lean_object* v___x_846_; 
v___x_846_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_846_, 0, v___x_845_);
return v___x_846_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__0___boxed(lean_object* v_x_849_, lean_object* v___y_850_){
_start:
{
lean_object* v_res_851_; 
v_res_851_ = l_Std_Async_TCP_Socket_Client_recvSelector___lam__0(v_x_849_);
return v_res_851_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__1(lean_object* v_x_856_){
_start:
{
if (lean_ptr_tag(v_x_856_) == 0)
{
lean_object* v_a_858_; lean_object* v___x_860_; uint8_t v_isShared_861_; uint8_t v_isSharedCheck_866_; 
v_a_858_ = lean_ctor_get(v_x_856_, 0);
v_isSharedCheck_866_ = !lean_is_exclusive(v_x_856_);
if (v_isSharedCheck_866_ == 0)
{
v___x_860_ = v_x_856_;
v_isShared_861_ = v_isSharedCheck_866_;
goto v_resetjp_859_;
}
else
{
lean_inc(v_a_858_);
lean_dec(v_x_856_);
v___x_860_ = lean_box(0);
v_isShared_861_ = v_isSharedCheck_866_;
goto v_resetjp_859_;
}
v_resetjp_859_:
{
lean_object* v___x_863_; 
if (v_isShared_861_ == 0)
{
v___x_863_ = v___x_860_;
goto v_reusejp_862_;
}
else
{
lean_object* v_reuseFailAlloc_865_; 
v_reuseFailAlloc_865_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_865_, 0, v_a_858_);
v___x_863_ = v_reuseFailAlloc_865_;
goto v_reusejp_862_;
}
v_reusejp_862_:
{
lean_object* v___x_864_; 
v___x_864_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_864_, 0, v___x_863_);
return v___x_864_;
}
}
}
else
{
lean_object* v___x_867_; 
lean_dec_ref_known(v_x_856_, 1);
v___x_867_ = ((lean_object*)(l_Std_Async_TCP_Socket_Client_recvSelector___lam__1___closed__1));
return v___x_867_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__1___boxed(lean_object* v_x_868_, lean_object* v___y_869_){
_start:
{
lean_object* v_res_870_; 
v_res_870_ = l_Std_Async_TCP_Socket_Client_recvSelector___lam__1(v_x_868_);
return v_res_870_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__2(lean_object* v_s_871_){
_start:
{
lean_object* v_val_874_; lean_object* v___x_876_; 
v___x_876_ = lean_uv_tcp_cancel_recv(v_s_871_);
if (lean_ptr_tag(v___x_876_) == 0)
{
lean_object* v_a_877_; lean_object* v___x_879_; uint8_t v_isShared_880_; uint8_t v_isSharedCheck_884_; 
v_a_877_ = lean_ctor_get(v___x_876_, 0);
v_isSharedCheck_884_ = !lean_is_exclusive(v___x_876_);
if (v_isSharedCheck_884_ == 0)
{
v___x_879_ = v___x_876_;
v_isShared_880_ = v_isSharedCheck_884_;
goto v_resetjp_878_;
}
else
{
lean_inc(v_a_877_);
lean_dec(v___x_876_);
v___x_879_ = lean_box(0);
v_isShared_880_ = v_isSharedCheck_884_;
goto v_resetjp_878_;
}
v_resetjp_878_:
{
lean_object* v___x_882_; 
if (v_isShared_880_ == 0)
{
lean_ctor_set_tag(v___x_879_, 1);
v___x_882_ = v___x_879_;
goto v_reusejp_881_;
}
else
{
lean_object* v_reuseFailAlloc_883_; 
v_reuseFailAlloc_883_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_883_, 0, v_a_877_);
v___x_882_ = v_reuseFailAlloc_883_;
goto v_reusejp_881_;
}
v_reusejp_881_:
{
v_val_874_ = v___x_882_;
goto v___jp_873_;
}
}
}
else
{
lean_object* v_a_885_; lean_object* v___x_887_; uint8_t v_isShared_888_; uint8_t v_isSharedCheck_892_; 
v_a_885_ = lean_ctor_get(v___x_876_, 0);
v_isSharedCheck_892_ = !lean_is_exclusive(v___x_876_);
if (v_isSharedCheck_892_ == 0)
{
v___x_887_ = v___x_876_;
v_isShared_888_ = v_isSharedCheck_892_;
goto v_resetjp_886_;
}
else
{
lean_inc(v_a_885_);
lean_dec(v___x_876_);
v___x_887_ = lean_box(0);
v_isShared_888_ = v_isSharedCheck_892_;
goto v_resetjp_886_;
}
v_resetjp_886_:
{
lean_object* v___x_890_; 
if (v_isShared_888_ == 0)
{
lean_ctor_set_tag(v___x_887_, 0);
v___x_890_ = v___x_887_;
goto v_reusejp_889_;
}
else
{
lean_object* v_reuseFailAlloc_891_; 
v_reuseFailAlloc_891_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_891_, 0, v_a_885_);
v___x_890_ = v_reuseFailAlloc_891_;
goto v_reusejp_889_;
}
v_reusejp_889_:
{
v_val_874_ = v___x_890_;
goto v___jp_873_;
}
}
}
v___jp_873_:
{
lean_object* v___x_875_; 
v___x_875_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_875_, 0, v_val_874_);
return v___x_875_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__2___boxed(lean_object* v_s_893_, lean_object* v___y_894_){
_start:
{
lean_object* v_res_895_; 
v_res_895_ = l_Std_Async_TCP_Socket_Client_recvSelector___lam__2(v_s_893_);
lean_dec(v_s_893_);
return v_res_895_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__4(lean_object* v_s_896_, uint64_t v_size_897_, lean_object* v_waiter_898_, lean_object* v_a_899_){
_start:
{
lean_object* v_a_902_; 
if (!lean_is_scalar(v_a_899_))
{
lean_object* v_val_905_; lean_object* v___x_907_; uint8_t v_isShared_908_; uint8_t v_isSharedCheck_915_; 
v_val_905_ = lean_ctor_get(v_a_899_, 0);
v_isSharedCheck_915_ = !lean_is_exclusive(v_a_899_);
if (v_isSharedCheck_915_ == 0)
{
v___x_907_ = v_a_899_;
v_isShared_908_ = v_isSharedCheck_915_;
goto v_resetjp_906_;
}
else
{
lean_inc(v_val_905_);
lean_dec(v_a_899_);
v___x_907_ = lean_box(0);
v_isShared_908_ = v_isSharedCheck_915_;
goto v_resetjp_906_;
}
v_resetjp_906_:
{
lean_object* v___f_909_; lean_object* v___y_910_; uint8_t v___y_911_; 
v___f_909_ = ((lean_object*)(l_Std_Async_TCP_Socket_Server_acceptSelector___lam__2___closed__0));
{
struct lean_results_1 _res = l_Std_Async_Waiter_race___at___00Std_Async_TCP_Socket_Client_recvSelector_spec__0(v_val_905_, v_s_896_, v_size_897_, v_waiter_898_, v___f_909_);
v___y_910_ = _res.v0;
v___y_911_ = _res.v1;
}
lean_dec(v_val_905_);
if (v___y_911_ == 0)
{
lean_del_object(v___x_907_);
v_a_902_ = v___y_910_;
goto v___jp_901_;
}
else
{
lean_object* v___x_913_; 
if (v_isShared_908_ == 0)
{
lean_ctor_set_tag(v___x_907_, 0);
lean_ctor_set(v___x_907_, 0, v___y_910_);
v___x_913_ = v___x_907_;
goto v_reusejp_912_;
}
else
{
lean_object* v_reuseFailAlloc_914_; 
v_reuseFailAlloc_914_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_914_, 0, v___y_910_);
v___x_913_ = v_reuseFailAlloc_914_;
goto v_reusejp_912_;
}
v_reusejp_912_:
{
return v___x_913_;
}
}
}
}
else
{
lean_object* v___x_904_; 
lean_dec_ref(v_waiter_898_);
v___x_904_ = lean_box(0);
v_a_902_ = v___x_904_;
goto v___jp_901_;
}
v___jp_901_:
{
lean_object* v___x_903_; 
v___x_903_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_903_, 0, v_a_902_);
return v___x_903_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__4___boxed(lean_object* v_s_916_, lean_object* v_size_917_, lean_object* v_waiter_918_, lean_object* v_a_919_, lean_object* v___y_920_){
_start:
{
uint64_t v_size_boxed_921_; lean_object* v_res_922_; 
v_size_boxed_921_ = lean_unbox_uint64(v_size_917_);
lean_dec_ref(v_size_917_);
v_res_922_ = l_Std_Async_TCP_Socket_Client_recvSelector___lam__4(v_s_916_, v_size_boxed_921_, v_waiter_918_, v_a_919_);
lean_dec(v_s_916_);
return v_res_922_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__3(lean_object* v___f_927_, lean_object* v_x_928_){
_start:
{
if (lean_ptr_tag(v_x_928_) == 0)
{
lean_object* v_a_930_; lean_object* v___x_932_; uint8_t v_isShared_933_; uint8_t v_isSharedCheck_938_; 
lean_dec_ref(v___f_927_);
v_a_930_ = lean_ctor_get(v_x_928_, 0);
v_isSharedCheck_938_ = !lean_is_exclusive(v_x_928_);
if (v_isSharedCheck_938_ == 0)
{
v___x_932_ = v_x_928_;
v_isShared_933_ = v_isSharedCheck_938_;
goto v_resetjp_931_;
}
else
{
lean_inc(v_a_930_);
lean_dec(v_x_928_);
v___x_932_ = lean_box(0);
v_isShared_933_ = v_isSharedCheck_938_;
goto v_resetjp_931_;
}
v_resetjp_931_:
{
lean_object* v___x_935_; 
if (v_isShared_933_ == 0)
{
v___x_935_ = v___x_932_;
goto v_reusejp_934_;
}
else
{
lean_object* v_reuseFailAlloc_937_; 
v_reuseFailAlloc_937_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_937_, 0, v_a_930_);
v___x_935_ = v_reuseFailAlloc_937_;
goto v_reusejp_934_;
}
v_reusejp_934_:
{
lean_object* v___x_936_; 
v___x_936_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_936_, 0, v___x_935_);
return v___x_936_;
}
}
}
else
{
lean_object* v_a_939_; lean_object* v___x_940_; lean_object* v___x_941_; uint8_t v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; 
v_a_939_ = lean_ctor_get(v_x_928_, 0);
lean_inc(v_a_939_);
lean_dec_ref_known(v_x_928_, 1);
v___x_940_ = lean_io_promise_result_opt(v_a_939_);
lean_dec(v_a_939_);
v___x_941_ = lean_unsigned_to_nat(0u);
v___x_942_ = 0;
v___x_943_ = lean_io_map_task(v___f_927_, v___x_940_, v___x_941_, v___x_942_);
lean_dec_ref(v___x_943_);
v___x_944_ = ((lean_object*)(l_Std_Async_TCP_Socket_Client_recvSelector___lam__3___closed__1));
return v___x_944_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__3___boxed(lean_object* v___f_945_, lean_object* v_x_946_, lean_object* v___y_947_){
_start:
{
lean_object* v_res_948_; 
v_res_948_ = l_Std_Async_TCP_Socket_Client_recvSelector___lam__3(v___f_945_, v_x_946_);
return v_res_948_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__5(lean_object* v_s_949_, uint64_t v_size_950_, lean_object* v_waiter_951_){
_start:
{
lean_object* v___x_953_; lean_object* v___f_954_; lean_object* v___f_955_; lean_object* v___x_956_; uint8_t v___x_957_; lean_object* v_val_959_; lean_object* v___x_962_; 
v___x_953_ = lean_box_uint64(v_size_950_);
lean_inc(v_s_949_);
v___f_954_ = lean_alloc_closure((void*)(l_Std_Async_TCP_Socket_Client_recvSelector___lam__4___boxed), 5, 3);
lean_closure_set(v___f_954_, 0, v_s_949_);
lean_closure_set(v___f_954_, 1, v___x_953_);
lean_closure_set(v___f_954_, 2, v_waiter_951_);
v___f_955_ = lean_alloc_closure((void*)(l_Std_Async_TCP_Socket_Client_recvSelector___lam__3___boxed), 3, 1);
lean_closure_set(v___f_955_, 0, v___f_954_);
v___x_956_ = lean_unsigned_to_nat(0u);
v___x_957_ = 0;
v___x_962_ = lean_uv_tcp_wait_readable(v_s_949_);
lean_dec(v_s_949_);
if (lean_ptr_tag(v___x_962_) == 0)
{
lean_object* v_a_963_; lean_object* v___x_965_; uint8_t v_isShared_966_; uint8_t v_isSharedCheck_970_; 
v_a_963_ = lean_ctor_get(v___x_962_, 0);
v_isSharedCheck_970_ = !lean_is_exclusive(v___x_962_);
if (v_isSharedCheck_970_ == 0)
{
v___x_965_ = v___x_962_;
v_isShared_966_ = v_isSharedCheck_970_;
goto v_resetjp_964_;
}
else
{
lean_inc(v_a_963_);
lean_dec(v___x_962_);
v___x_965_ = lean_box(0);
v_isShared_966_ = v_isSharedCheck_970_;
goto v_resetjp_964_;
}
v_resetjp_964_:
{
lean_object* v___x_968_; 
if (v_isShared_966_ == 0)
{
lean_ctor_set_tag(v___x_965_, 1);
v___x_968_ = v___x_965_;
goto v_reusejp_967_;
}
else
{
lean_object* v_reuseFailAlloc_969_; 
v_reuseFailAlloc_969_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_969_, 0, v_a_963_);
v___x_968_ = v_reuseFailAlloc_969_;
goto v_reusejp_967_;
}
v_reusejp_967_:
{
v_val_959_ = v___x_968_;
goto v___jp_958_;
}
}
}
else
{
lean_object* v_a_971_; lean_object* v___x_973_; uint8_t v_isShared_974_; uint8_t v_isSharedCheck_978_; 
v_a_971_ = lean_ctor_get(v___x_962_, 0);
v_isSharedCheck_978_ = !lean_is_exclusive(v___x_962_);
if (v_isSharedCheck_978_ == 0)
{
v___x_973_ = v___x_962_;
v_isShared_974_ = v_isSharedCheck_978_;
goto v_resetjp_972_;
}
else
{
lean_inc(v_a_971_);
lean_dec(v___x_962_);
v___x_973_ = lean_box(0);
v_isShared_974_ = v_isSharedCheck_978_;
goto v_resetjp_972_;
}
v_resetjp_972_:
{
lean_object* v___x_976_; 
if (v_isShared_974_ == 0)
{
lean_ctor_set_tag(v___x_973_, 0);
v___x_976_ = v___x_973_;
goto v_reusejp_975_;
}
else
{
lean_object* v_reuseFailAlloc_977_; 
v_reuseFailAlloc_977_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_977_, 0, v_a_971_);
v___x_976_ = v_reuseFailAlloc_977_;
goto v_reusejp_975_;
}
v_reusejp_975_:
{
v_val_959_ = v___x_976_;
goto v___jp_958_;
}
}
}
v___jp_958_:
{
lean_object* v___x_960_; lean_object* v___x_961_; 
v___x_960_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_960_, 0, v_val_959_);
v___x_961_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_956_, v___x_957_, v___x_960_, v___f_955_);
return v___x_961_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__5___boxed(lean_object* v_s_979_, lean_object* v_size_980_, lean_object* v_waiter_981_, lean_object* v___y_982_){
_start:
{
uint64_t v_size_boxed_983_; lean_object* v_res_984_; 
v_size_boxed_983_ = lean_unbox_uint64(v_size_980_);
lean_dec_ref(v_size_980_);
v_res_984_ = l_Std_Async_TCP_Socket_Client_recvSelector___lam__5(v_s_979_, v_size_boxed_983_, v_waiter_981_);
return v_res_984_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__7(lean_object* v___f_985_, lean_object* v___x_986_, uint8_t v_a_987_, lean_object* v_x_988_){
_start:
{
if (lean_ptr_tag(v_x_988_) == 0)
{
lean_object* v_a_990_; lean_object* v___x_992_; uint8_t v_isShared_993_; uint8_t v_isSharedCheck_998_; 
lean_dec(v___x_986_);
lean_dec_ref(v___f_985_);
v_a_990_ = lean_ctor_get(v_x_988_, 0);
v_isSharedCheck_998_ = !lean_is_exclusive(v_x_988_);
if (v_isSharedCheck_998_ == 0)
{
v___x_992_ = v_x_988_;
v_isShared_993_ = v_isSharedCheck_998_;
goto v_resetjp_991_;
}
else
{
lean_inc(v_a_990_);
lean_dec(v_x_988_);
v___x_992_ = lean_box(0);
v_isShared_993_ = v_isSharedCheck_998_;
goto v_resetjp_991_;
}
v_resetjp_991_:
{
lean_object* v___x_995_; 
if (v_isShared_993_ == 0)
{
v___x_995_ = v___x_992_;
goto v_reusejp_994_;
}
else
{
lean_object* v_reuseFailAlloc_997_; 
v_reuseFailAlloc_997_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_997_, 0, v_a_990_);
v___x_995_ = v_reuseFailAlloc_997_;
goto v_reusejp_994_;
}
v_reusejp_994_:
{
lean_object* v___x_996_; 
v___x_996_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_996_, 0, v___x_995_);
return v___x_996_;
}
}
}
else
{
lean_object* v_a_999_; 
v_a_999_ = lean_ctor_get(v_x_988_, 0);
lean_inc(v_a_999_);
lean_dec_ref_known(v_x_988_, 1);
if (lean_obj_tag(v_a_999_) == 0)
{
lean_object* v_a_1000_; lean_object* v___x_1002_; uint8_t v_isShared_1003_; uint8_t v_isSharedCheck_1008_; 
lean_dec(v___x_986_);
lean_dec_ref(v___f_985_);
v_a_1000_ = lean_ctor_get(v_a_999_, 0);
v_isSharedCheck_1008_ = !lean_is_exclusive(v_a_999_);
if (v_isSharedCheck_1008_ == 0)
{
v___x_1002_ = v_a_999_;
v_isShared_1003_ = v_isSharedCheck_1008_;
goto v_resetjp_1001_;
}
else
{
lean_inc(v_a_1000_);
lean_dec(v_a_999_);
v___x_1002_ = lean_box(0);
v_isShared_1003_ = v_isSharedCheck_1008_;
goto v_resetjp_1001_;
}
v_resetjp_1001_:
{
lean_object* v___x_1005_; 
if (v_isShared_1003_ == 0)
{
v___x_1005_ = v___x_1002_;
goto v_reusejp_1004_;
}
else
{
lean_object* v_reuseFailAlloc_1007_; 
v_reuseFailAlloc_1007_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1007_, 0, v_a_1000_);
v___x_1005_ = v_reuseFailAlloc_1007_;
goto v_reusejp_1004_;
}
v_reusejp_1004_:
{
lean_object* v___x_1006_; 
v___x_1006_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1006_, 0, v___x_1005_);
return v___x_1006_;
}
}
}
else
{
lean_object* v_a_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; 
v_a_1009_ = lean_ctor_get(v_a_999_, 0);
lean_inc(v_a_1009_);
lean_dec_ref_known(v_a_999_, 1);
v___x_1010_ = lean_io_promise_result_opt(v_a_1009_);
lean_dec(v_a_1009_);
v___x_1011_ = lean_task_map(v___f_985_, v___x_1010_, v___x_986_, v_a_987_);
v___x_1012_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1012_, 0, v___x_1011_);
return v___x_1012_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__7___boxed(lean_object* v___f_1013_, lean_object* v___x_1014_, lean_object* v_a_1015_, lean_object* v_x_1016_, lean_object* v___y_1017_){
_start:
{
uint8_t v_a_2504__boxed_1018_; lean_object* v_res_1019_; 
v_a_2504__boxed_1018_ = lean_unbox(v_a_1015_);
v_res_1019_ = l_Std_Async_TCP_Socket_Client_recvSelector___lam__7(v___f_1013_, v___x_1014_, v_a_2504__boxed_1018_, v_x_1016_);
return v_res_1019_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__6(lean_object* v___f_1020_, lean_object* v_s_1021_, lean_object* v___f_1022_, uint64_t v_size_1023_, lean_object* v_x_1024_){
_start:
{
if (lean_ptr_tag(v_x_1024_) == 0)
{
lean_object* v_a_1026_; lean_object* v___x_1028_; uint8_t v_isShared_1029_; uint8_t v_isSharedCheck_1034_; 
lean_dec_ref(v___f_1022_);
lean_dec_ref(v___f_1020_);
v_a_1026_ = lean_ctor_get(v_x_1024_, 0);
v_isSharedCheck_1034_ = !lean_is_exclusive(v_x_1024_);
if (v_isSharedCheck_1034_ == 0)
{
v___x_1028_ = v_x_1024_;
v_isShared_1029_ = v_isSharedCheck_1034_;
goto v_resetjp_1027_;
}
else
{
lean_inc(v_a_1026_);
lean_dec(v_x_1024_);
v___x_1028_ = lean_box(0);
v_isShared_1029_ = v_isSharedCheck_1034_;
goto v_resetjp_1027_;
}
v_resetjp_1027_:
{
lean_object* v___x_1031_; 
if (v_isShared_1029_ == 0)
{
v___x_1031_ = v___x_1028_;
goto v_reusejp_1030_;
}
else
{
lean_object* v_reuseFailAlloc_1033_; 
v_reuseFailAlloc_1033_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1033_, 0, v_a_1026_);
v___x_1031_ = v_reuseFailAlloc_1033_;
goto v_reusejp_1030_;
}
v_reusejp_1030_:
{
lean_object* v___x_1032_; 
v___x_1032_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1032_, 0, v___x_1031_);
return v___x_1032_;
}
}
}
else
{
lean_object* v_a_1035_; lean_object* v___x_1037_; uint8_t v_isShared_1038_; uint8_t v_isSharedCheck_1084_; 
v_a_1035_ = lean_ctor_get(v_x_1024_, 0);
v_isSharedCheck_1084_ = !lean_is_exclusive(v_x_1024_);
if (v_isSharedCheck_1084_ == 0)
{
v___x_1037_ = v_x_1024_;
v_isShared_1038_ = v_isSharedCheck_1084_;
goto v_resetjp_1036_;
}
else
{
lean_inc(v_a_1035_);
lean_dec(v_x_1024_);
v___x_1037_ = lean_box(0);
v_isShared_1038_ = v_isSharedCheck_1084_;
goto v_resetjp_1036_;
}
v_resetjp_1036_:
{
uint8_t v___x_1039_; 
v___x_1039_ = lean_unbox(v_a_1035_);
if (v___x_1039_ == 0)
{
lean_object* v___x_1040_; lean_object* v_val_1042_; lean_object* v___x_1046_; 
lean_dec_ref(v___f_1022_);
v___x_1040_ = lean_unsigned_to_nat(0u);
v___x_1046_ = lean_uv_tcp_cancel_recv(v_s_1021_);
if (lean_ptr_tag(v___x_1046_) == 0)
{
lean_object* v_a_1047_; lean_object* v___x_1049_; 
v_a_1047_ = lean_ctor_get(v___x_1046_, 0);
lean_inc(v_a_1047_);
lean_dec_ref_known(v___x_1046_, 1);
if (v_isShared_1038_ == 0)
{
lean_ctor_set(v___x_1037_, 0, v_a_1047_);
v___x_1049_ = v___x_1037_;
goto v_reusejp_1048_;
}
else
{
lean_object* v_reuseFailAlloc_1050_; 
v_reuseFailAlloc_1050_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1050_, 0, v_a_1047_);
v___x_1049_ = v_reuseFailAlloc_1050_;
goto v_reusejp_1048_;
}
v_reusejp_1048_:
{
v_val_1042_ = v___x_1049_;
goto v___jp_1041_;
}
}
else
{
lean_object* v_a_1051_; lean_object* v___x_1053_; 
v_a_1051_ = lean_ctor_get(v___x_1046_, 0);
lean_inc(v_a_1051_);
lean_dec_ref_known(v___x_1046_, 1);
if (v_isShared_1038_ == 0)
{
lean_ctor_set_tag(v___x_1037_, 0);
lean_ctor_set(v___x_1037_, 0, v_a_1051_);
v___x_1053_ = v___x_1037_;
goto v_reusejp_1052_;
}
else
{
lean_object* v_reuseFailAlloc_1054_; 
v_reuseFailAlloc_1054_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1054_, 0, v_a_1051_);
v___x_1053_ = v_reuseFailAlloc_1054_;
goto v_reusejp_1052_;
}
v_reusejp_1052_:
{
v_val_1042_ = v___x_1053_;
goto v___jp_1041_;
}
}
v___jp_1041_:
{
lean_object* v___x_1043_; uint8_t v___x_1044_; lean_object* v___x_1045_; 
v___x_1043_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1043_, 0, v_val_1042_);
v___x_1044_ = lean_unbox(v_a_1035_);
lean_dec(v_a_1035_);
v___x_1045_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1040_, v___x_1044_, v___x_1043_, v___f_1020_);
return v___x_1045_;
}
}
else
{
lean_object* v___x_1055_; uint8_t v___x_1056_; lean_object* v___f_1057_; lean_object* v___f_1058_; lean_object* v_val_1060_; lean_object* v___x_1067_; 
lean_dec_ref(v___f_1020_);
v___x_1055_ = lean_unsigned_to_nat(0u);
v___x_1056_ = 0;
v___f_1057_ = ((lean_object*)(l_Std_Async_TCP_Socket_Client_recv_x3f___closed__0));
v___f_1058_ = lean_alloc_closure((void*)(l_Std_Async_TCP_Socket_Client_recvSelector___lam__7___boxed), 5, 3);
lean_closure_set(v___f_1058_, 0, v___f_1057_);
lean_closure_set(v___f_1058_, 1, v___x_1055_);
lean_closure_set(v___f_1058_, 2, v_a_1035_);
v___x_1067_ = lean_uv_tcp_recv(v_s_1021_, v_size_1023_);
if (lean_ptr_tag(v___x_1067_) == 0)
{
lean_object* v_a_1068_; lean_object* v___x_1070_; uint8_t v_isShared_1071_; uint8_t v_isSharedCheck_1075_; 
v_a_1068_ = lean_ctor_get(v___x_1067_, 0);
v_isSharedCheck_1075_ = !lean_is_exclusive(v___x_1067_);
if (v_isSharedCheck_1075_ == 0)
{
v___x_1070_ = v___x_1067_;
v_isShared_1071_ = v_isSharedCheck_1075_;
goto v_resetjp_1069_;
}
else
{
lean_inc(v_a_1068_);
lean_dec(v___x_1067_);
v___x_1070_ = lean_box(0);
v_isShared_1071_ = v_isSharedCheck_1075_;
goto v_resetjp_1069_;
}
v_resetjp_1069_:
{
lean_object* v___x_1073_; 
if (v_isShared_1071_ == 0)
{
lean_ctor_set_tag(v___x_1070_, 1);
v___x_1073_ = v___x_1070_;
goto v_reusejp_1072_;
}
else
{
lean_object* v_reuseFailAlloc_1074_; 
v_reuseFailAlloc_1074_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1074_, 0, v_a_1068_);
v___x_1073_ = v_reuseFailAlloc_1074_;
goto v_reusejp_1072_;
}
v_reusejp_1072_:
{
v_val_1060_ = v___x_1073_;
goto v___jp_1059_;
}
}
}
else
{
lean_object* v_a_1076_; lean_object* v___x_1078_; uint8_t v_isShared_1079_; uint8_t v_isSharedCheck_1083_; 
v_a_1076_ = lean_ctor_get(v___x_1067_, 0);
v_isSharedCheck_1083_ = !lean_is_exclusive(v___x_1067_);
if (v_isSharedCheck_1083_ == 0)
{
v___x_1078_ = v___x_1067_;
v_isShared_1079_ = v_isSharedCheck_1083_;
goto v_resetjp_1077_;
}
else
{
lean_inc(v_a_1076_);
lean_dec(v___x_1067_);
v___x_1078_ = lean_box(0);
v_isShared_1079_ = v_isSharedCheck_1083_;
goto v_resetjp_1077_;
}
v_resetjp_1077_:
{
lean_object* v___x_1081_; 
if (v_isShared_1079_ == 0)
{
lean_ctor_set_tag(v___x_1078_, 0);
v___x_1081_ = v___x_1078_;
goto v_reusejp_1080_;
}
else
{
lean_object* v_reuseFailAlloc_1082_; 
v_reuseFailAlloc_1082_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1082_, 0, v_a_1076_);
v___x_1081_ = v_reuseFailAlloc_1082_;
goto v_reusejp_1080_;
}
v_reusejp_1080_:
{
v_val_1060_ = v___x_1081_;
goto v___jp_1059_;
}
}
}
v___jp_1059_:
{
lean_object* v___x_1062_; 
if (v_isShared_1038_ == 0)
{
lean_ctor_set(v___x_1037_, 0, v_val_1060_);
v___x_1062_ = v___x_1037_;
goto v_reusejp_1061_;
}
else
{
lean_object* v_reuseFailAlloc_1066_; 
v_reuseFailAlloc_1066_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1066_, 0, v_val_1060_);
v___x_1062_ = v_reuseFailAlloc_1066_;
goto v_reusejp_1061_;
}
v_reusejp_1061_:
{
lean_object* v___x_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; 
v___x_1063_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1063_, 0, v___x_1062_);
v___x_1064_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1055_, v___x_1056_, v___x_1063_, v___f_1058_);
v___x_1065_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1055_, v___x_1056_, v___x_1064_, v___f_1022_);
return v___x_1065_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__6___boxed(lean_object* v___f_1085_, lean_object* v_s_1086_, lean_object* v___f_1087_, lean_object* v_size_1088_, lean_object* v_x_1089_, lean_object* v___y_1090_){
_start:
{
uint64_t v_size_boxed_1091_; lean_object* v_res_1092_; 
v_size_boxed_1091_ = lean_unbox_uint64(v_size_1088_);
lean_dec_ref(v_size_1088_);
v_res_1092_ = l_Std_Async_TCP_Socket_Client_recvSelector___lam__6(v___f_1085_, v_s_1086_, v___f_1087_, v_size_boxed_1091_, v_x_1089_);
lean_dec(v_s_1086_);
return v_res_1092_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__8(lean_object* v___f_1093_, lean_object* v_x_1094_){
_start:
{
if (lean_ptr_tag(v_x_1094_) == 0)
{
lean_object* v_a_1096_; lean_object* v___x_1098_; uint8_t v_isShared_1099_; uint8_t v_isSharedCheck_1104_; 
lean_dec_ref(v___f_1093_);
v_a_1096_ = lean_ctor_get(v_x_1094_, 0);
v_isSharedCheck_1104_ = !lean_is_exclusive(v_x_1094_);
if (v_isSharedCheck_1104_ == 0)
{
v___x_1098_ = v_x_1094_;
v_isShared_1099_ = v_isSharedCheck_1104_;
goto v_resetjp_1097_;
}
else
{
lean_inc(v_a_1096_);
lean_dec(v_x_1094_);
v___x_1098_ = lean_box(0);
v_isShared_1099_ = v_isSharedCheck_1104_;
goto v_resetjp_1097_;
}
v_resetjp_1097_:
{
lean_object* v___x_1101_; 
if (v_isShared_1099_ == 0)
{
v___x_1101_ = v___x_1098_;
goto v_reusejp_1100_;
}
else
{
lean_object* v_reuseFailAlloc_1103_; 
v_reuseFailAlloc_1103_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1103_, 0, v_a_1096_);
v___x_1101_ = v_reuseFailAlloc_1103_;
goto v_reusejp_1100_;
}
v_reusejp_1100_:
{
lean_object* v___x_1102_; 
v___x_1102_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1102_, 0, v___x_1101_);
return v___x_1102_;
}
}
}
else
{
lean_object* v_a_1105_; lean_object* v___x_1107_; uint8_t v_isShared_1108_; uint8_t v_isSharedCheck_1118_; 
v_a_1105_ = lean_ctor_get(v_x_1094_, 0);
v_isSharedCheck_1118_ = !lean_is_exclusive(v_x_1094_);
if (v_isSharedCheck_1118_ == 0)
{
v___x_1107_ = v_x_1094_;
v_isShared_1108_ = v_isSharedCheck_1118_;
goto v_resetjp_1106_;
}
else
{
lean_inc(v_a_1105_);
lean_dec(v_x_1094_);
v___x_1107_ = lean_box(0);
v_isShared_1108_ = v_isSharedCheck_1118_;
goto v_resetjp_1106_;
}
v_resetjp_1106_:
{
lean_object* v___x_1109_; uint8_t v___x_1110_; uint8_t v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1114_; 
v___x_1109_ = lean_unsigned_to_nat(0u);
v___x_1110_ = 0;
v___x_1111_ = l_IO_Promise_isResolved___redArg(v_a_1105_);
lean_dec(v_a_1105_);
v___x_1112_ = lean_box(v___x_1111_);
if (v_isShared_1108_ == 0)
{
lean_ctor_set(v___x_1107_, 0, v___x_1112_);
v___x_1114_ = v___x_1107_;
goto v_reusejp_1113_;
}
else
{
lean_object* v_reuseFailAlloc_1117_; 
v_reuseFailAlloc_1117_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1117_, 0, v___x_1112_);
v___x_1114_ = v_reuseFailAlloc_1117_;
goto v_reusejp_1113_;
}
v_reusejp_1113_:
{
lean_object* v___x_1115_; lean_object* v___x_1116_; 
v___x_1115_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1115_, 0, v___x_1114_);
v___x_1116_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1109_, v___x_1110_, v___x_1115_, v___f_1093_);
return v___x_1116_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__8___boxed(lean_object* v___f_1119_, lean_object* v_x_1120_, lean_object* v___y_1121_){
_start:
{
lean_object* v_res_1122_; 
v_res_1122_ = l_Std_Async_TCP_Socket_Client_recvSelector___lam__8(v___f_1119_, v_x_1120_);
return v_res_1122_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__9(lean_object* v___f_1123_, lean_object* v_s_1124_){
_start:
{
lean_object* v___x_1126_; uint8_t v___x_1127_; lean_object* v_val_1129_; lean_object* v___x_1132_; 
v___x_1126_ = lean_unsigned_to_nat(0u);
v___x_1127_ = 0;
v___x_1132_ = lean_uv_tcp_wait_readable(v_s_1124_);
if (lean_ptr_tag(v___x_1132_) == 0)
{
lean_object* v_a_1133_; lean_object* v___x_1135_; uint8_t v_isShared_1136_; uint8_t v_isSharedCheck_1140_; 
v_a_1133_ = lean_ctor_get(v___x_1132_, 0);
v_isSharedCheck_1140_ = !lean_is_exclusive(v___x_1132_);
if (v_isSharedCheck_1140_ == 0)
{
v___x_1135_ = v___x_1132_;
v_isShared_1136_ = v_isSharedCheck_1140_;
goto v_resetjp_1134_;
}
else
{
lean_inc(v_a_1133_);
lean_dec(v___x_1132_);
v___x_1135_ = lean_box(0);
v_isShared_1136_ = v_isSharedCheck_1140_;
goto v_resetjp_1134_;
}
v_resetjp_1134_:
{
lean_object* v___x_1138_; 
if (v_isShared_1136_ == 0)
{
lean_ctor_set_tag(v___x_1135_, 1);
v___x_1138_ = v___x_1135_;
goto v_reusejp_1137_;
}
else
{
lean_object* v_reuseFailAlloc_1139_; 
v_reuseFailAlloc_1139_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1139_, 0, v_a_1133_);
v___x_1138_ = v_reuseFailAlloc_1139_;
goto v_reusejp_1137_;
}
v_reusejp_1137_:
{
v_val_1129_ = v___x_1138_;
goto v___jp_1128_;
}
}
}
else
{
lean_object* v_a_1141_; lean_object* v___x_1143_; uint8_t v_isShared_1144_; uint8_t v_isSharedCheck_1148_; 
v_a_1141_ = lean_ctor_get(v___x_1132_, 0);
v_isSharedCheck_1148_ = !lean_is_exclusive(v___x_1132_);
if (v_isSharedCheck_1148_ == 0)
{
v___x_1143_ = v___x_1132_;
v_isShared_1144_ = v_isSharedCheck_1148_;
goto v_resetjp_1142_;
}
else
{
lean_inc(v_a_1141_);
lean_dec(v___x_1132_);
v___x_1143_ = lean_box(0);
v_isShared_1144_ = v_isSharedCheck_1148_;
goto v_resetjp_1142_;
}
v_resetjp_1142_:
{
lean_object* v___x_1146_; 
if (v_isShared_1144_ == 0)
{
lean_ctor_set_tag(v___x_1143_, 0);
v___x_1146_ = v___x_1143_;
goto v_reusejp_1145_;
}
else
{
lean_object* v_reuseFailAlloc_1147_; 
v_reuseFailAlloc_1147_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1147_, 0, v_a_1141_);
v___x_1146_ = v_reuseFailAlloc_1147_;
goto v_reusejp_1145_;
}
v_reusejp_1145_:
{
v_val_1129_ = v___x_1146_;
goto v___jp_1128_;
}
}
}
v___jp_1128_:
{
lean_object* v___x_1130_; lean_object* v___x_1131_; 
v___x_1130_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1130_, 0, v_val_1129_);
v___x_1131_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1126_, v___x_1127_, v___x_1130_, v___f_1123_);
return v___x_1131_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___lam__9___boxed(lean_object* v___f_1149_, lean_object* v_s_1150_, lean_object* v___y_1151_){
_start:
{
lean_object* v_res_1152_; 
v_res_1152_ = l_Std_Async_TCP_Socket_Client_recvSelector___lam__9(v___f_1149_, v_s_1150_);
lean_dec(v_s_1150_);
return v_res_1152_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector(lean_object* v_s_1155_, uint64_t v_size_1156_){
_start:
{
lean_object* v___f_1157_; lean_object* v___f_1158_; lean_object* v___f_1159_; lean_object* v___x_1160_; lean_object* v___f_1161_; lean_object* v___x_1162_; lean_object* v___f_1163_; lean_object* v___f_1164_; lean_object* v___f_1165_; lean_object* v___x_1166_; 
v___f_1157_ = ((lean_object*)(l_Std_Async_TCP_Socket_Client_recvSelector___closed__0));
v___f_1158_ = ((lean_object*)(l_Std_Async_TCP_Socket_Client_recvSelector___closed__1));
lean_inc_n(v_s_1155_, 3);
v___f_1159_ = lean_alloc_closure((void*)(l_Std_Async_TCP_Socket_Client_recvSelector___lam__2___boxed), 2, 1);
lean_closure_set(v___f_1159_, 0, v_s_1155_);
v___x_1160_ = lean_box_uint64(v_size_1156_);
v___f_1161_ = lean_alloc_closure((void*)(l_Std_Async_TCP_Socket_Client_recvSelector___lam__5___boxed), 4, 2);
lean_closure_set(v___f_1161_, 0, v_s_1155_);
lean_closure_set(v___f_1161_, 1, v___x_1160_);
v___x_1162_ = lean_box_uint64(v_size_1156_);
v___f_1163_ = lean_alloc_closure((void*)(l_Std_Async_TCP_Socket_Client_recvSelector___lam__6___boxed), 6, 4);
lean_closure_set(v___f_1163_, 0, v___f_1158_);
lean_closure_set(v___f_1163_, 1, v_s_1155_);
lean_closure_set(v___f_1163_, 2, v___f_1157_);
lean_closure_set(v___f_1163_, 3, v___x_1162_);
v___f_1164_ = lean_alloc_closure((void*)(l_Std_Async_TCP_Socket_Client_recvSelector___lam__8___boxed), 3, 1);
lean_closure_set(v___f_1164_, 0, v___f_1163_);
v___f_1165_ = lean_alloc_closure((void*)(l_Std_Async_TCP_Socket_Client_recvSelector___lam__9___boxed), 3, 2);
lean_closure_set(v___f_1165_, 0, v___f_1164_);
lean_closure_set(v___f_1165_, 1, v_s_1155_);
v___x_1166_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1166_, 0, v___f_1165_);
lean_ctor_set(v___x_1166_, 1, v___f_1161_);
lean_ctor_set(v___x_1166_, 2, v___f_1159_);
return v___x_1166_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___boxed(lean_object* v_s_1167_, lean_object* v_size_1168_){
_start:
{
uint64_t v_size_boxed_1169_; lean_object* v_res_1170_; 
v_size_boxed_1169_ = lean_unbox_uint64(v_size_1168_);
lean_dec_ref(v_size_1168_);
v_res_1170_ = l_Std_Async_TCP_Socket_Client_recvSelector(v_s_1167_, v_size_boxed_1169_);
return v_res_1170_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_shutdown(lean_object* v_s_1171_){
_start:
{
lean_object* v___f_1173_; lean_object* v___x_1174_; uint8_t v___x_1175_; lean_object* v_val_1177_; lean_object* v___x_1181_; 
v___f_1173_ = ((lean_object*)(l_Std_Async_TCP_Socket_Client_connect___closed__1));
v___x_1174_ = lean_unsigned_to_nat(0u);
v___x_1175_ = 0;
v___x_1181_ = lean_uv_tcp_shutdown(v_s_1171_);
if (lean_ptr_tag(v___x_1181_) == 0)
{
lean_object* v_a_1182_; lean_object* v___x_1184_; uint8_t v_isShared_1185_; uint8_t v_isSharedCheck_1189_; 
v_a_1182_ = lean_ctor_get(v___x_1181_, 0);
v_isSharedCheck_1189_ = !lean_is_exclusive(v___x_1181_);
if (v_isSharedCheck_1189_ == 0)
{
v___x_1184_ = v___x_1181_;
v_isShared_1185_ = v_isSharedCheck_1189_;
goto v_resetjp_1183_;
}
else
{
lean_inc(v_a_1182_);
lean_dec(v___x_1181_);
v___x_1184_ = lean_box(0);
v_isShared_1185_ = v_isSharedCheck_1189_;
goto v_resetjp_1183_;
}
v_resetjp_1183_:
{
lean_object* v___x_1187_; 
if (v_isShared_1185_ == 0)
{
lean_ctor_set_tag(v___x_1184_, 1);
v___x_1187_ = v___x_1184_;
goto v_reusejp_1186_;
}
else
{
lean_object* v_reuseFailAlloc_1188_; 
v_reuseFailAlloc_1188_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1188_, 0, v_a_1182_);
v___x_1187_ = v_reuseFailAlloc_1188_;
goto v_reusejp_1186_;
}
v_reusejp_1186_:
{
v_val_1177_ = v___x_1187_;
goto v___jp_1176_;
}
}
}
else
{
lean_object* v_a_1190_; lean_object* v___x_1192_; uint8_t v_isShared_1193_; uint8_t v_isSharedCheck_1197_; 
v_a_1190_ = lean_ctor_get(v___x_1181_, 0);
v_isSharedCheck_1197_ = !lean_is_exclusive(v___x_1181_);
if (v_isSharedCheck_1197_ == 0)
{
v___x_1192_ = v___x_1181_;
v_isShared_1193_ = v_isSharedCheck_1197_;
goto v_resetjp_1191_;
}
else
{
lean_inc(v_a_1190_);
lean_dec(v___x_1181_);
v___x_1192_ = lean_box(0);
v_isShared_1193_ = v_isSharedCheck_1197_;
goto v_resetjp_1191_;
}
v_resetjp_1191_:
{
lean_object* v___x_1195_; 
if (v_isShared_1193_ == 0)
{
lean_ctor_set_tag(v___x_1192_, 0);
v___x_1195_ = v___x_1192_;
goto v_reusejp_1194_;
}
else
{
lean_object* v_reuseFailAlloc_1196_; 
v_reuseFailAlloc_1196_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1196_, 0, v_a_1190_);
v___x_1195_ = v_reuseFailAlloc_1196_;
goto v_reusejp_1194_;
}
v_reusejp_1194_:
{
v_val_1177_ = v___x_1195_;
goto v___jp_1176_;
}
}
}
v___jp_1176_:
{
lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; 
v___x_1178_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1178_, 0, v_val_1177_);
v___x_1179_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1179_, 0, v___x_1178_);
v___x_1180_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1174_, v___x_1175_, v___x_1179_, v___f_1173_);
return v___x_1180_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_shutdown___boxed(lean_object* v_s_1198_, lean_object* v_a_1199_){
_start:
{
lean_object* v_res_1200_; 
v_res_1200_ = l_Std_Async_TCP_Socket_Client_shutdown(v_s_1198_);
lean_dec(v_s_1198_);
return v_res_1200_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Client_close(lean_object* v_s_1201_){
_start:
{
lean_object* v___x_1203_; 
v___x_1203_ = lean_uv_tcp_close(v_s_1201_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1203_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1203_);
lean_dec_ref(v___x_1203_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_close___boxed(lean_object* v_s_1204_, lean_object* v_a_1205_){
_start:
{
lean_object* v_res_1206_; 
{
struct lean_results_1 _res = l_Std_Async_TCP_Socket_Client_close(v_s_1204_);
v_res_1206_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1206_, 0, _res.v0);
}
lean_dec(v_s_1204_);
return v_res_1206_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Client_getPeerName(lean_object* v_s_1207_){
_start:
{
lean_object* v___x_1209_; 
v___x_1209_ = lean_uv_tcp_getpeername(v_s_1207_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1209_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1209_);
lean_dec_ref(v___x_1209_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_getPeerName___boxed(lean_object* v_s_1210_, lean_object* v_a_1211_){
_start:
{
lean_object* v_res_1212_; 
{
struct lean_results_1 _res = l_Std_Async_TCP_Socket_Client_getPeerName(v_s_1210_);
v_res_1212_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1212_, 0, _res.v0);
}
lean_dec(v_s_1210_);
return v_res_1212_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Client_getSockName(lean_object* v_s_1213_){
_start:
{
lean_object* v___x_1215_; 
v___x_1215_ = lean_uv_tcp_getsockname(v_s_1213_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1215_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1215_);
lean_dec_ref(v___x_1215_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_getSockName___boxed(lean_object* v_s_1216_, lean_object* v_a_1217_){
_start:
{
lean_object* v_res_1218_; 
{
struct lean_results_1 _res = l_Std_Async_TCP_Socket_Client_getSockName(v_s_1216_);
v_res_1218_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1218_, 0, _res.v0);
}
lean_dec(v_s_1216_);
return v_res_1218_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Client_noDelay(lean_object* v_s_1219_){
_start:
{
lean_object* v___x_1221_; 
v___x_1221_ = lean_uv_tcp_nodelay(v_s_1219_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1221_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1221_);
lean_dec_ref(v___x_1221_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_noDelay___boxed(lean_object* v_s_1222_, lean_object* v_a_1223_){
_start:
{
lean_object* v_res_1224_; 
{
struct lean_results_1 _res = l_Std_Async_TCP_Socket_Client_noDelay(v_s_1222_);
v_res_1224_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1224_, 0, _res.v0);
}
lean_dec(v_s_1222_);
return v_res_1224_;
}
}
static lean_object* _init_l_Std_Async_TCP_Socket_Client_keepAlive___auto__1(void){
_start:
{
lean_object* v___x_1225_; 
v___x_1225_ = lean_obj_once(&l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__26, &l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__26_once, _init_l_Std_Async_TCP_Socket_Server_keepAlive___auto__1___closed__26);
return v___x_1225_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Client_keepAlive___redArg(lean_object* v_s_1226_, uint8_t v_enable_1227_, lean_object* v_delay_1228_){
_start:
{
lean_object* v___y_1230_; uint8_t v___y_1231_; 
{
struct lean_results_1 _res = l___private_Std_Async_TCP_0__Std_Async_TCP_Socket_keepAliveDelay(v_delay_1228_);
v___y_1230_ = _res.v0;
v___y_1231_ = _res.v1;
}
if (v___y_1231_ == 0)
{
uint8_t v___x_1232_; uint32_t v___x_1233_; lean_object* v___x_1234_; 
v___x_1232_ = lean_bool_to_int8(v_enable_1227_);
v___x_1233_ = lean_unbox_uint32(v___y_1230_);
lean_dec(v___y_1230_);
v___x_1234_ = lean_uv_tcp_keepalive(v_s_1226_, v___x_1232_, v___x_1233_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1234_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1234_);
lean_dec_ref(v___x_1234_);
return _res;
}
else
{
uint8_t v_tag_1235_; 
v_tag_1235_ = 1;
struct lean_results_1 _res = {v___y_1230_, v_tag_1235_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_keepAlive___redArg___boxed(lean_object* v_s_1236_, lean_object* v_enable_1237_, lean_object* v_delay_1238_, lean_object* v_a_1239_){
_start:
{
uint8_t v_enable_boxed_1240_; lean_object* v_res_1241_; 
v_enable_boxed_1240_ = lean_unbox(v_enable_1237_);
{
struct lean_results_1 _res = l_Std_Async_TCP_Socket_Client_keepAlive___redArg(v_s_1236_, v_enable_boxed_1240_, v_delay_1238_);
v_res_1241_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1241_, 0, _res.v0);
}
lean_dec(v_delay_1238_);
lean_dec(v_s_1236_);
return v_res_1241_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_TCP_Socket_Client_keepAlive(lean_object* v_s_1242_, uint8_t v_enable_1243_, lean_object* v_delay_1244_, lean_object* v_x_1245_){
_start:
{
lean_object* v___y_1247_; uint8_t v___y_1248_; 
{
struct lean_results_1 _res = l___private_Std_Async_TCP_0__Std_Async_TCP_Socket_keepAliveDelay(v_delay_1244_);
v___y_1247_ = _res.v0;
v___y_1248_ = _res.v1;
}
if (v___y_1248_ == 0)
{
uint8_t v___x_1249_; uint32_t v___x_1250_; lean_object* v___x_1251_; 
v___x_1249_ = lean_bool_to_int8(v_enable_1243_);
v___x_1250_ = lean_unbox_uint32(v___y_1247_);
lean_dec(v___y_1247_);
v___x_1251_ = lean_uv_tcp_keepalive(v_s_1242_, v___x_1249_, v___x_1250_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1251_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1251_);
lean_dec_ref(v___x_1251_);
return _res;
}
else
{
uint8_t v_tag_1252_; 
v_tag_1252_ = 1;
struct lean_results_1 _res = {v___y_1247_, v_tag_1252_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_TCP_Socket_Client_keepAlive___boxed(lean_object* v_s_1253_, lean_object* v_enable_1254_, lean_object* v_delay_1255_, lean_object* v_x_1256_, lean_object* v_a_1257_){
_start:
{
uint8_t v_enable_boxed_1258_; lean_object* v_res_1259_; 
v_enable_boxed_1258_ = lean_unbox(v_enable_1254_);
{
struct lean_results_1 _res = l_Std_Async_TCP_Socket_Client_keepAlive(v_s_1253_, v_enable_boxed_1258_, v_delay_1255_, v_x_1256_);
v_res_1259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1259_, 0, _res.v0);
}
lean_dec(v_delay_1255_);
lean_dec(v_s_1253_);
return v_res_1259_;
}
}
lean_object* runtime_initialize_Std_Time(uint8_t builtin);
lean_object* runtime_initialize_Std_Internal_UV_TCP(uint8_t builtin);
lean_object* runtime_initialize_Std_Async_Select(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Async_TCP(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Time(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Internal_UV_TCP(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Async_Select(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Async_TCP(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
l_Std_Async_TCP_Socket_Server_keepAlive___auto__1 = _init_l_Std_Async_TCP_Socket_Server_keepAlive___auto__1();
lean_mark_persistent(l_Std_Async_TCP_Socket_Server_keepAlive___auto__1);
l_Std_Async_TCP_Socket_Client_keepAlive___auto__1 = _init_l_Std_Async_TCP_Socket_Client_keepAlive___auto__1();
lean_mark_persistent(l_Std_Async_TCP_Socket_Client_keepAlive___auto__1);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Time(uint8_t builtin);
lean_object* initialize_Std_Internal_UV_TCP(uint8_t builtin);
lean_object* initialize_Std_Async_Select(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Async_TCP(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Time(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Internal_UV_TCP(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Async_Select(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Async_TCP(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Async_TCP(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Async_TCP(builtin);
}
#ifdef __cplusplus
}
#endif
