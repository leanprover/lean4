// Lean compiler output
// Module: Std.Http.Transport
// Imports: public import Std.Http.Protocol.H1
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
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* lean_task_map(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Std_CloseableChannel_send___redArg(lean_object*, lean_object*);
lean_object* l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_io_get_task_state(lean_object*);
lean_object* lean_task_get_own(lean_object*);
lean_object* lean_io_promise_new();
lean_object* lean_io_promise_resolve(lean_object*, lean_object*);
lean_object* l_BaseIO_chainTask___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_IO_Promise_result_x21___redArg(lean_object*);
lean_object* l_Std_CloseableChannel_tryRecv___redArg(lean_object*);
lean_object* lean_byte_array_size(lean_object*);
lean_object* lean_byte_array_copy_slice(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
uint64_t lean_uint64_of_nat(lean_object*);
uint8_t lean_uint64_dec_le(uint64_t, uint64_t);
uint8_t l_Std_CloseableChannel_isClosed___redArg(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Std_CloseableChannel_close___redArg(lean_object*);
lean_object* l_Std_CloseableChannel_recv___redArg(lean_object*);
lean_object* l_Std_Internal_UV_TCP_Socket_close___boxed(lean_object*, lean_object*);
lean_object* lean_uv_tcp_send(lean_object*, lean_object*);
lean_object* l_Std_CloseableChannel_recvSelector___redArg(lean_object*);
lean_object* lean_io_promise_result_opt(lean_object*);
lean_object* lean_uv_tcp_recv(lean_object*, uint64_t);
lean_object* lean_uv_tcp_shutdown(lean_object*);
lean_object* l_Std_Async_TCP_Socket_Client_recvSelector___boxed(lean_object*, lean_object*);
lean_object* l_Std_CloseableChannel_new___redArg(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Http_instTransportClient___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Http_instTransportClient___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "the promise linked to the Async was dropped"};
static const lean_object* l_Std_Http_instTransportClient___lam__2___closed__0 = (const lean_object*)&l_Std_Http_instTransportClient___lam__2___closed__0_value;
static const lean_closure_object l_Std_Http_instTransportClient___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_instTransportClient___lam__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Http_instTransportClient___lam__2___closed__0_value)} };
static const lean_object* l_Std_Http_instTransportClient___lam__2___closed__1 = (const lean_object*)&l_Std_Http_instTransportClient___lam__2___closed__1_value;
static const lean_closure_object l_Std_Http_instTransportClient___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_instTransportClient___lam__1___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Http_instTransportClient___lam__2___closed__1_value)} };
static const lean_object* l_Std_Http_instTransportClient___lam__2___closed__2 = (const lean_object*)&l_Std_Http_instTransportClient___lam__2___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__2(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__2___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Std_Http_instTransportClient___lam__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_instTransportClient___lam__3___closed__0;
static lean_once_cell_t l_Std_Http_instTransportClient___lam__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_instTransportClient___lam__3___closed__1;
LEAN_EXPORT struct lean_results_1 l_Std_Http_instTransportClient___lam__3(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__3___boxed(lean_object*);
static lean_once_cell_t l_Std_Http_instTransportClient___lam__4___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_instTransportClient___lam__4___closed__0;
static const lean_ctor_object l_Std_Http_instTransportClient___lam__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Http_instTransportClient___lam__4___closed__1 = (const lean_object*)&l_Std_Http_instTransportClient___lam__4___closed__1_value;
static const lean_ctor_object l_Std_Http_instTransportClient___lam__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_instTransportClient___lam__4___closed__1_value)}};
static const lean_object* l_Std_Http_instTransportClient___lam__4___closed__2 = (const lean_object*)&l_Std_Http_instTransportClient___lam__4___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_instTransportClient___lam__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Http_instTransportClient___lam__7___closed__0 = (const lean_object*)&l_Std_Http_instTransportClient___lam__7___closed__0_value;
static const lean_ctor_object l_Std_Http_instTransportClient___lam__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_instTransportClient___lam__7___closed__0_value)}};
static const lean_object* l_Std_Http_instTransportClient___lam__7___closed__1 = (const lean_object*)&l_Std_Http_instTransportClient___lam__7___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__7(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__7___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Http_instTransportClient___lam__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__8___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_instTransportClient___lam__10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_instTransportClient___lam__8___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Http_instTransportClient___lam__2___closed__0_value)} };
static const lean_object* l_Std_Http_instTransportClient___lam__10___closed__0 = (const lean_object*)&l_Std_Http_instTransportClient___lam__10___closed__0_value;
static const lean_closure_object l_Std_Http_instTransportClient___lam__10___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_instTransportClient___lam__9___boxed, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Std_Http_instTransportClient___lam__10___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Std_Http_instTransportClient___lam__10___closed__1 = (const lean_object*)&l_Std_Http_instTransportClient___lam__10___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__10___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_instTransportClient___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_instTransportClient___lam__2___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_instTransportClient___closed__0 = (const lean_object*)&l_Std_Http_instTransportClient___closed__0_value;
static const lean_closure_object l_Std_Http_instTransportClient___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_instTransportClient___lam__3___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_instTransportClient___closed__1 = (const lean_object*)&l_Std_Http_instTransportClient___closed__1_value;
static const lean_closure_object l_Std_Http_instTransportClient___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_instTransportClient___lam__5___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Http_instTransportClient___closed__1_value)} };
static const lean_object* l_Std_Http_instTransportClient___closed__2 = (const lean_object*)&l_Std_Http_instTransportClient___closed__2_value;
static const lean_closure_object l_Std_Http_instTransportClient___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_instTransportClient___lam__6___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Http_instTransportClient___closed__2_value)} };
static const lean_object* l_Std_Http_instTransportClient___closed__3 = (const lean_object*)&l_Std_Http_instTransportClient___closed__3_value;
static const lean_closure_object l_Std_Http_instTransportClient___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_TCP_Socket_Client_recvSelector___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_instTransportClient___closed__4 = (const lean_object*)&l_Std_Http_instTransportClient___closed__4_value;
static const lean_closure_object l_Std_Http_instTransportClient___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Internal_UV_TCP_Socket_close___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_instTransportClient___closed__5 = (const lean_object*)&l_Std_Http_instTransportClient___closed__5_value;
static const lean_closure_object l_Std_Http_instTransportClient___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_instTransportClient___lam__7___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_instTransportClient___closed__6 = (const lean_object*)&l_Std_Http_instTransportClient___closed__6_value;
static const lean_closure_object l_Std_Http_instTransportClient___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_instTransportClient___lam__10___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Http_instTransportClient___closed__6_value)} };
static const lean_object* l_Std_Http_instTransportClient___closed__7 = (const lean_object*)&l_Std_Http_instTransportClient___closed__7_value;
static const lean_ctor_object l_Std_Http_instTransportClient___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_instTransportClient___closed__0_value),((lean_object*)&l_Std_Http_instTransportClient___closed__3_value),((lean_object*)&l_Std_Http_instTransportClient___closed__4_value),((lean_object*)&l_Std_Http_instTransportClient___closed__5_value),((lean_object*)&l_Std_Http_instTransportClient___closed__7_value)}};
static const lean_object* l_Std_Http_instTransportClient___closed__8 = (const lean_object*)&l_Std_Http_instTransportClient___closed__8_value;
LEAN_EXPORT const lean_object* l_Std_Http_instTransportClient = (const lean_object*)&l_Std_Http_instTransportClient___closed__8_value;
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_new();
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_new___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_recvJoined___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_recvJoined___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_recvJoined___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_recvJoined___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Http_Internal_Mock_recvJoined___lam__2(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_recvJoined___lam__2___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_recvJoined___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_recvJoined___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Internal_Mock_recvJoined___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Internal_Mock_recvJoined___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Internal_Mock_recvJoined___closed__0 = (const lean_object*)&l_Std_Http_Internal_Mock_recvJoined___closed__0_value;
static const lean_closure_object l_Std_Http_Internal_Mock_recvJoined___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Internal_Mock_recvJoined___lam__2___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Internal_Mock_recvJoined___closed__1 = (const lean_object*)&l_Std_Http_Internal_Mock_recvJoined___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_recvJoined(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_recvJoined___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Http_Internal_Mock_send___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "trying to send on an already closed channel"};
static const lean_object* l_Std_Http_Internal_Mock_send___lam__0___closed__0 = (const lean_object*)&l_Std_Http_Internal_Mock_send___lam__0___closed__0_value;
static const lean_string_object l_Std_Http_Internal_Mock_send___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "trying to close an already closed channel"};
static const lean_object* l_Std_Http_Internal_Mock_send___lam__0___closed__1 = (const lean_object*)&l_Std_Http_Internal_Mock_send___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Std_Http_Internal_Mock_send___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_send___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_send___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_send___lam__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Internal_Mock_send___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Internal_Mock_send___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Internal_Mock_send___closed__0 = (const lean_object*)&l_Std_Http_Internal_Mock_send___closed__0_value;
static const lean_closure_object l_Std_Http_Internal_Mock_send___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Internal_Mock_send___lam__1___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Http_Internal_Mock_send___closed__0_value)} };
static const lean_object* l_Std_Http_Internal_Mock_send___closed__1 = (const lean_object*)&l_Std_Http_Internal_Mock_send___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_send(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_send___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_sendAll___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_sendAll___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_sendAll_spec__0___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_sendAll_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_sendAll_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_sendAll_spec__0___lam__0___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_sendAll_spec__0_spec__0___closed__0 = (const lean_object*)&l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_sendAll_spec__0_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_sendAll_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_sendAll_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_sendAll_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_sendAll_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Internal_Mock_sendAll___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Internal_Mock_sendAll___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Internal_Mock_sendAll___closed__0 = (const lean_object*)&l_Std_Http_Internal_Mock_sendAll___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_sendAll(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_sendAll___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_recvSelector(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Client_getRecvChan(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Client_getRecvChan___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Client_getSendChan(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Client_getSendChan___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Client_send(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Client_send___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Client_recv_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Client_recv_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_Internal_Mock_Client_tryRecv_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_Internal_Mock_Client_tryRecv_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Client_tryRecv_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Client_tryRecv_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Client_tryRecv_x3f(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Client_tryRecv_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_Internal_Mock_Client_tryRecv_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_Internal_Mock_Client_tryRecv_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_Internal_Mock_Client_close___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_Std_Http_Internal_Mock_send___lam__0___closed__0_value)}};
static const lean_object* l_Std_Http_Internal_Mock_Client_close___closed__0 = (const lean_object*)&l_Std_Http_Internal_Mock_Client_close___closed__0_value;
static const lean_ctor_object l_Std_Http_Internal_Mock_Client_close___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_Std_Http_Internal_Mock_send___lam__0___closed__1_value)}};
static const lean_object* l_Std_Http_Internal_Mock_Client_close___closed__1 = (const lean_object*)&l_Std_Http_Internal_Mock_Client_close___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Std_Http_Internal_Mock_Client_close(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Client_close___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Server_getRecvChan(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Server_getRecvChan___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Server_getSendChan(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Server_getSendChan___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Server_send(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Server_send___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Server_recv_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Server_recv_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Server_tryRecv_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Server_tryRecv_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Server_tryRecv_x3f(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Server_tryRecv_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Http_Internal_Mock_Server_close(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Server_close___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_instTransportClient___lam__0(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_instTransportClient___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_instTransportClient___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_instTransportClient___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_instTransportClient___lam__2(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_instTransportClient___lam__2___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_Internal_instTransportClient___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Http_Internal_instTransportClient___lam__3___closed__0 = (const lean_object*)&l_Std_Http_Internal_instTransportClient___lam__3___closed__0_value;
static const lean_ctor_object l_Std_Http_Internal_instTransportClient___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Internal_instTransportClient___lam__3___closed__0_value)}};
static const lean_object* l_Std_Http_Internal_instTransportClient___lam__3___closed__1 = (const lean_object*)&l_Std_Http_Internal_instTransportClient___lam__3___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_Internal_instTransportClient___lam__3(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_instTransportClient___lam__3___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Internal_instTransportClient___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Internal_instTransportClient___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Internal_instTransportClient___closed__0 = (const lean_object*)&l_Std_Http_Internal_instTransportClient___closed__0_value;
static const lean_closure_object l_Std_Http_Internal_instTransportClient___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Internal_instTransportClient___lam__1___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Internal_instTransportClient___closed__1 = (const lean_object*)&l_Std_Http_Internal_instTransportClient___closed__1_value;
static const lean_closure_object l_Std_Http_Internal_instTransportClient___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Internal_instTransportClient___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Internal_instTransportClient___closed__2 = (const lean_object*)&l_Std_Http_Internal_instTransportClient___closed__2_value;
static const lean_closure_object l_Std_Http_Internal_instTransportClient___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Internal_Mock_Client_close___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Internal_instTransportClient___closed__3 = (const lean_object*)&l_Std_Http_Internal_instTransportClient___closed__3_value;
static const lean_closure_object l_Std_Http_Internal_instTransportClient___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Internal_instTransportClient___lam__3___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Internal_instTransportClient___closed__4 = (const lean_object*)&l_Std_Http_Internal_instTransportClient___closed__4_value;
static const lean_ctor_object l_Std_Http_Internal_instTransportClient___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Internal_instTransportClient___closed__0_value),((lean_object*)&l_Std_Http_Internal_instTransportClient___closed__1_value),((lean_object*)&l_Std_Http_Internal_instTransportClient___closed__2_value),((lean_object*)&l_Std_Http_Internal_instTransportClient___closed__3_value),((lean_object*)&l_Std_Http_Internal_instTransportClient___closed__4_value)}};
static const lean_object* l_Std_Http_Internal_instTransportClient___closed__5 = (const lean_object*)&l_Std_Http_Internal_instTransportClient___closed__5_value;
LEAN_EXPORT const lean_object* l_Std_Http_Internal_instTransportClient = (const lean_object*)&l_Std_Http_Internal_instTransportClient___closed__5_value;
LEAN_EXPORT lean_object* l_Std_Http_Internal_instTransportServer___lam__0(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_instTransportServer___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_instTransportServer___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_instTransportServer___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_instTransportServer___lam__2(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_instTransportServer___lam__2___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Internal_instTransportServer___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Internal_instTransportServer___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Internal_instTransportServer___closed__0 = (const lean_object*)&l_Std_Http_Internal_instTransportServer___closed__0_value;
static const lean_closure_object l_Std_Http_Internal_instTransportServer___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Internal_instTransportServer___lam__1___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Internal_instTransportServer___closed__1 = (const lean_object*)&l_Std_Http_Internal_instTransportServer___closed__1_value;
static const lean_closure_object l_Std_Http_Internal_instTransportServer___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Internal_instTransportServer___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Internal_instTransportServer___closed__2 = (const lean_object*)&l_Std_Http_Internal_instTransportServer___closed__2_value;
static const lean_closure_object l_Std_Http_Internal_instTransportServer___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Internal_Mock_Server_close___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Internal_instTransportServer___closed__3 = (const lean_object*)&l_Std_Http_Internal_instTransportServer___closed__3_value;
static const lean_ctor_object l_Std_Http_Internal_instTransportServer___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Internal_instTransportServer___closed__0_value),((lean_object*)&l_Std_Http_Internal_instTransportServer___closed__1_value),((lean_object*)&l_Std_Http_Internal_instTransportServer___closed__2_value),((lean_object*)&l_Std_Http_Internal_instTransportServer___closed__3_value),((lean_object*)&l_Std_Http_Internal_instTransportClient___closed__4_value)}};
static const lean_object* l_Std_Http_Internal_instTransportServer___closed__4 = (const lean_object*)&l_Std_Http_Internal_instTransportServer___closed__4_value;
LEAN_EXPORT const lean_object* l_Std_Http_Internal_instTransportServer = (const lean_object*)&l_Std_Http_Internal_instTransportServer___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Std_Http_instTransportClient___lam__0(lean_object* v___x_1_, lean_object* v_x_2_){
_start:
{
if (!lean_is_scalar(v_x_2_))
{
lean_object* v_val_5_; 
lean_dec_ref(v___x_1_);
v_val_5_ = lean_ctor_get(v_x_2_, 0);
lean_inc(v_val_5_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v_val_5_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v_val_5_);
lean_dec_ref(v_val_5_);
return _res;
}
else
{
lean_object* v___x_3_; uint8_t v_tag_4_; 
v___x_3_ = lean_mk_io_user_error(v___x_1_);
v_tag_4_ = 0;
struct lean_results_1 _res = {v___x_3_, v_tag_4_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__0___boxed(lean_object* v___x_6_, lean_object* v_x_7_){
_start:
{
lean_object* v_res_8_; 
{
struct lean_results_1 _res = l_Std_Http_instTransportClient___lam__0(v___x_6_, v_x_7_);
v_res_8_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_8_, 0, _res.v0);
}
lean_dec(v_x_7_);
return v_res_8_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__1(lean_object* v___f_9_, lean_object* v_x_10_){
_start:
{
if (lean_ptr_tag(v_x_10_) == 0)
{
lean_object* v_a_12_; lean_object* v___x_14_; uint8_t v_isShared_15_; uint8_t v_isSharedCheck_20_; 
lean_dec_ref(v___f_9_);
v_a_12_ = lean_ctor_get(v_x_10_, 0);
v_isSharedCheck_20_ = !lean_is_exclusive(v_x_10_);
if (v_isSharedCheck_20_ == 0)
{
v___x_14_ = v_x_10_;
v_isShared_15_ = v_isSharedCheck_20_;
goto v_resetjp_13_;
}
else
{
lean_inc(v_a_12_);
lean_dec(v_x_10_);
v___x_14_ = lean_box(0);
v_isShared_15_ = v_isSharedCheck_20_;
goto v_resetjp_13_;
}
v_resetjp_13_:
{
lean_object* v___x_17_; 
if (v_isShared_15_ == 0)
{
v___x_17_ = v___x_14_;
goto v_reusejp_16_;
}
else
{
lean_object* v_reuseFailAlloc_19_; 
v_reuseFailAlloc_19_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_19_, 0, v_a_12_);
v___x_17_ = v_reuseFailAlloc_19_;
goto v_reusejp_16_;
}
v_reusejp_16_:
{
lean_object* v___x_18_; 
v___x_18_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_18_, 0, v___x_17_);
return v___x_18_;
}
}
}
else
{
lean_object* v_a_21_; 
v_a_21_ = lean_ctor_get(v_x_10_, 0);
lean_inc(v_a_21_);
lean_dec_ref_known(v_x_10_, 1);
if (lean_obj_tag(v_a_21_) == 0)
{
lean_object* v_a_22_; lean_object* v___x_24_; uint8_t v_isShared_25_; uint8_t v_isSharedCheck_30_; 
lean_dec_ref(v___f_9_);
v_a_22_ = lean_ctor_get(v_a_21_, 0);
v_isSharedCheck_30_ = !lean_is_exclusive(v_a_21_);
if (v_isSharedCheck_30_ == 0)
{
v___x_24_ = v_a_21_;
v_isShared_25_ = v_isSharedCheck_30_;
goto v_resetjp_23_;
}
else
{
lean_inc(v_a_22_);
lean_dec(v_a_21_);
v___x_24_ = lean_box(0);
v_isShared_25_ = v_isSharedCheck_30_;
goto v_resetjp_23_;
}
v_resetjp_23_:
{
lean_object* v___x_27_; 
if (v_isShared_25_ == 0)
{
v___x_27_ = v___x_24_;
goto v_reusejp_26_;
}
else
{
lean_object* v_reuseFailAlloc_29_; 
v_reuseFailAlloc_29_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_29_, 0, v_a_22_);
v___x_27_ = v_reuseFailAlloc_29_;
goto v_reusejp_26_;
}
v_reusejp_26_:
{
lean_object* v___x_28_; 
v___x_28_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_28_, 0, v___x_27_);
return v___x_28_;
}
}
}
else
{
lean_object* v_a_31_; lean_object* v___x_32_; lean_object* v___x_33_; uint8_t v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; 
v_a_31_ = lean_ctor_get(v_a_21_, 0);
lean_inc(v_a_31_);
lean_dec_ref_known(v_a_21_, 1);
v___x_32_ = lean_io_promise_result_opt(v_a_31_);
lean_dec(v_a_31_);
v___x_33_ = lean_unsigned_to_nat(0u);
v___x_34_ = 1;
v___x_35_ = lean_task_map(v___f_9_, v___x_32_, v___x_33_, v___x_34_);
v___x_36_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_36_, 0, v___x_35_);
return v___x_36_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__1___boxed(lean_object* v___f_37_, lean_object* v_x_38_, lean_object* v___y_39_){
_start:
{
lean_object* v_res_40_; 
v_res_40_ = l_Std_Http_instTransportClient___lam__1(v___f_37_, v_x_38_);
return v_res_40_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__2(lean_object* v_client_46_, uint64_t v_expect_47_){
_start:
{
lean_object* v___f_49_; lean_object* v___x_50_; uint8_t v___x_51_; lean_object* v_val_53_; lean_object* v___x_57_; 
v___f_49_ = ((lean_object*)(l_Std_Http_instTransportClient___lam__2___closed__2));
v___x_50_ = lean_unsigned_to_nat(0u);
v___x_51_ = 0;
v___x_57_ = lean_uv_tcp_recv(v_client_46_, v_expect_47_);
if (lean_ptr_tag(v___x_57_) == 0)
{
lean_object* v_a_58_; lean_object* v___x_60_; uint8_t v_isShared_61_; uint8_t v_isSharedCheck_65_; 
v_a_58_ = lean_ctor_get(v___x_57_, 0);
v_isSharedCheck_65_ = !lean_is_exclusive(v___x_57_);
if (v_isSharedCheck_65_ == 0)
{
v___x_60_ = v___x_57_;
v_isShared_61_ = v_isSharedCheck_65_;
goto v_resetjp_59_;
}
else
{
lean_inc(v_a_58_);
lean_dec(v___x_57_);
v___x_60_ = lean_box(0);
v_isShared_61_ = v_isSharedCheck_65_;
goto v_resetjp_59_;
}
v_resetjp_59_:
{
lean_object* v___x_63_; 
if (v_isShared_61_ == 0)
{
lean_ctor_set_tag(v___x_60_, 1);
v___x_63_ = v___x_60_;
goto v_reusejp_62_;
}
else
{
lean_object* v_reuseFailAlloc_64_; 
v_reuseFailAlloc_64_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_64_, 0, v_a_58_);
v___x_63_ = v_reuseFailAlloc_64_;
goto v_reusejp_62_;
}
v_reusejp_62_:
{
v_val_53_ = v___x_63_;
goto v___jp_52_;
}
}
}
else
{
lean_object* v_a_66_; lean_object* v___x_68_; uint8_t v_isShared_69_; uint8_t v_isSharedCheck_73_; 
v_a_66_ = lean_ctor_get(v___x_57_, 0);
v_isSharedCheck_73_ = !lean_is_exclusive(v___x_57_);
if (v_isSharedCheck_73_ == 0)
{
v___x_68_ = v___x_57_;
v_isShared_69_ = v_isSharedCheck_73_;
goto v_resetjp_67_;
}
else
{
lean_inc(v_a_66_);
lean_dec(v___x_57_);
v___x_68_ = lean_box(0);
v_isShared_69_ = v_isSharedCheck_73_;
goto v_resetjp_67_;
}
v_resetjp_67_:
{
lean_object* v___x_71_; 
if (v_isShared_69_ == 0)
{
lean_ctor_set_tag(v___x_68_, 0);
v___x_71_ = v___x_68_;
goto v_reusejp_70_;
}
else
{
lean_object* v_reuseFailAlloc_72_; 
v_reuseFailAlloc_72_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_72_, 0, v_a_66_);
v___x_71_ = v_reuseFailAlloc_72_;
goto v_reusejp_70_;
}
v_reusejp_70_:
{
v_val_53_ = v___x_71_;
goto v___jp_52_;
}
}
}
v___jp_52_:
{
lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; 
v___x_54_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_54_, 0, v_val_53_);
v___x_55_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_55_, 0, v___x_54_);
v___x_56_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_50_, v___x_51_, v___x_55_, v___f_49_);
return v___x_56_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__2___boxed(lean_object* v_client_74_, lean_object* v_expect_75_, lean_object* v___y_76_){
_start:
{
uint64_t v_expect_boxed_77_; lean_object* v_res_78_; 
v_expect_boxed_77_ = lean_unbox_uint64(v_expect_75_);
lean_dec_ref(v_expect_75_);
v_res_78_ = l_Std_Http_instTransportClient___lam__2(v_client_74_, v_expect_boxed_77_);
lean_dec(v_client_74_);
return v_res_78_;
}
}
static lean_object* _init_l_Std_Http_instTransportClient___lam__3___closed__0(void){
_start:
{
lean_object* v___x_79_; lean_object* v___x_80_; 
v___x_79_ = ((lean_object*)(l_Std_Http_instTransportClient___lam__2___closed__0));
v___x_80_ = lean_mk_io_user_error(v___x_79_);
return v___x_80_;
}
}
static lean_object* _init_l_Std_Http_instTransportClient___lam__3___closed__1(void){
_start:
{
lean_object* v___x_81_; lean_object* v___x_82_; 
v___x_81_ = lean_obj_once(&l_Std_Http_instTransportClient___lam__3___closed__0, &l_Std_Http_instTransportClient___lam__3___closed__0_once, _init_l_Std_Http_instTransportClient___lam__3___closed__0);
v___x_82_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_82_, 0, v___x_81_);
return v___x_82_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Http_instTransportClient___lam__3(lean_object* v_x_83_){
_start:
{
if (!lean_is_scalar(v_x_83_))
{
lean_object* v_val_85_; 
v_val_85_ = lean_ctor_get(v_x_83_, 0);
lean_inc(v_val_85_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v_val_85_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v_val_85_);
lean_dec_ref(v_val_85_);
return _res;
}
else
{
lean_object* v___x_84_; 
v___x_84_ = lean_obj_once(&l_Std_Http_instTransportClient___lam__3___closed__1, &l_Std_Http_instTransportClient___lam__3___closed__1_once, _init_l_Std_Http_instTransportClient___lam__3___closed__1);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_84_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_84_);
lean_dec_ref(v___x_84_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__3___boxed(lean_object* v_x_86_){
_start:
{
lean_object* v_res_87_; 
{
struct lean_results_1 _res = l_Std_Http_instTransportClient___lam__3(v_x_86_);
v_res_87_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_87_, 0, _res.v0);
}
lean_dec(v_x_86_);
return v_res_87_;
}
}
static lean_object* _init_l_Std_Http_instTransportClient___lam__4___closed__0(void){
_start:
{
lean_object* v___x_88_; lean_object* v___x_89_; 
v___x_88_ = lean_obj_once(&l_Std_Http_instTransportClient___lam__3___closed__1, &l_Std_Http_instTransportClient___lam__3___closed__1_once, _init_l_Std_Http_instTransportClient___lam__3___closed__1);
v___x_89_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_89_, 0, v___x_88_);
return v___x_89_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__4(lean_object* v___f_94_, lean_object* v___x_95_, lean_object* v_x_96_){
_start:
{
if (lean_ptr_tag(v_x_96_) == 0)
{
lean_object* v_a_98_; lean_object* v___x_100_; uint8_t v_isShared_101_; uint8_t v_isSharedCheck_106_; 
lean_dec_ref(v___x_95_);
lean_dec_ref(v___f_94_);
v_a_98_ = lean_ctor_get(v_x_96_, 0);
v_isSharedCheck_106_ = !lean_is_exclusive(v_x_96_);
if (v_isSharedCheck_106_ == 0)
{
v___x_100_ = v_x_96_;
v_isShared_101_ = v_isSharedCheck_106_;
goto v_resetjp_99_;
}
else
{
lean_inc(v_a_98_);
lean_dec(v_x_96_);
v___x_100_ = lean_box(0);
v_isShared_101_ = v_isSharedCheck_106_;
goto v_resetjp_99_;
}
v_resetjp_99_:
{
lean_object* v___x_103_; 
if (v_isShared_101_ == 0)
{
v___x_103_ = v___x_100_;
goto v_reusejp_102_;
}
else
{
lean_object* v_reuseFailAlloc_105_; 
v_reuseFailAlloc_105_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_105_, 0, v_a_98_);
v___x_103_ = v_reuseFailAlloc_105_;
goto v_reusejp_102_;
}
v_reusejp_102_:
{
lean_object* v___x_104_; 
v___x_104_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_104_, 0, v___x_103_);
return v___x_104_;
}
}
}
else
{
lean_object* v_a_107_; uint8_t v___x_108_; 
v_a_107_ = lean_ctor_get(v_x_96_, 0);
lean_inc(v_a_107_);
lean_dec_ref_known(v_x_96_, 1);
v___x_108_ = lean_unbox(v_a_107_);
lean_dec(v_a_107_);
if (v___x_108_ == 0)
{
uint8_t v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; 
v___x_109_ = 1;
v___x_110_ = lean_unsigned_to_nat(0u);
v___x_111_ = lean_task_map(v___f_94_, v___x_95_, v___x_110_, v___x_109_);
v___x_112_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_112_, 0, v___x_111_);
return v___x_112_;
}
else
{
lean_object* v___x_113_; 
lean_dec_ref(v___f_94_);
v___x_113_ = lean_task_get_own(v___x_95_);
if (!lean_is_scalar(v___x_113_))
{
lean_object* v_val_115_; lean_object* v___x_117_; uint8_t v_isShared_118_; uint8_t v_isSharedCheck_123_; 
v_val_115_ = lean_ctor_get(v___x_113_, 0);
v_isSharedCheck_123_ = !lean_is_exclusive(v___x_113_);
if (v_isSharedCheck_123_ == 0)
{
v___x_117_ = v___x_113_;
v_isShared_118_ = v_isSharedCheck_123_;
goto v_resetjp_116_;
}
else
{
lean_inc(v_val_115_);
lean_dec(v___x_113_);
v___x_117_ = lean_box(0);
v_isShared_118_ = v_isSharedCheck_123_;
goto v_resetjp_116_;
}
v_resetjp_116_:
{
if (lean_obj_tag(v_val_115_) == 0)
{
lean_object* v___x_120_; 
if (v_isShared_118_ == 0)
{
lean_ctor_set_tag(v___x_117_, 0);
v___x_120_ = v___x_117_;
goto v_reusejp_119_;
}
else
{
lean_object* v_reuseFailAlloc_121_; 
v_reuseFailAlloc_121_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_121_, 0, v_val_115_);
v___x_120_ = v_reuseFailAlloc_121_;
goto v_reusejp_119_;
}
v_reusejp_119_:
{
return v___x_120_;
}
}
else
{
lean_object* v___x_122_; 
lean_dec_ref_known(v_val_115_, 1);
lean_del_object(v___x_117_);
v___x_122_ = ((lean_object*)(l_Std_Http_instTransportClient___lam__4___closed__2));
return v___x_122_;
}
}
}
else
{
lean_object* v___x_114_; 
v___x_114_ = lean_obj_once(&l_Std_Http_instTransportClient___lam__4___closed__0, &l_Std_Http_instTransportClient___lam__4___closed__0_once, _init_l_Std_Http_instTransportClient___lam__4___closed__0);
return v___x_114_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__4___boxed(lean_object* v___f_124_, lean_object* v___x_125_, lean_object* v_x_126_, lean_object* v___y_127_){
_start:
{
lean_object* v_res_128_; 
v_res_128_ = l_Std_Http_instTransportClient___lam__4(v___f_124_, v___x_125_, v_x_126_);
return v_res_128_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__5(lean_object* v___f_129_, lean_object* v_x_130_){
_start:
{
if (lean_ptr_tag(v_x_130_) == 0)
{
lean_object* v_a_132_; lean_object* v___x_134_; uint8_t v_isShared_135_; uint8_t v_isSharedCheck_140_; 
lean_dec_ref(v___f_129_);
v_a_132_ = lean_ctor_get(v_x_130_, 0);
v_isSharedCheck_140_ = !lean_is_exclusive(v_x_130_);
if (v_isSharedCheck_140_ == 0)
{
v___x_134_ = v_x_130_;
v_isShared_135_ = v_isSharedCheck_140_;
goto v_resetjp_133_;
}
else
{
lean_inc(v_a_132_);
lean_dec(v_x_130_);
v___x_134_ = lean_box(0);
v_isShared_135_ = v_isSharedCheck_140_;
goto v_resetjp_133_;
}
v_resetjp_133_:
{
lean_object* v___x_137_; 
if (v_isShared_135_ == 0)
{
v___x_137_ = v___x_134_;
goto v_reusejp_136_;
}
else
{
lean_object* v_reuseFailAlloc_139_; 
v_reuseFailAlloc_139_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_139_, 0, v_a_132_);
v___x_137_ = v_reuseFailAlloc_139_;
goto v_reusejp_136_;
}
v_reusejp_136_:
{
lean_object* v___x_138_; 
v___x_138_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_138_, 0, v___x_137_);
return v___x_138_;
}
}
}
else
{
lean_object* v_a_141_; lean_object* v___x_143_; uint8_t v_isShared_144_; uint8_t v_isSharedCheck_159_; 
v_a_141_ = lean_ctor_get(v_x_130_, 0);
v_isSharedCheck_159_ = !lean_is_exclusive(v_x_130_);
if (v_isSharedCheck_159_ == 0)
{
v___x_143_ = v_x_130_;
v_isShared_144_ = v_isSharedCheck_159_;
goto v_resetjp_142_;
}
else
{
lean_inc(v_a_141_);
lean_dec(v_x_130_);
v___x_143_ = lean_box(0);
v_isShared_144_ = v_isSharedCheck_159_;
goto v_resetjp_142_;
}
v_resetjp_142_:
{
lean_object* v___x_145_; lean_object* v___f_146_; lean_object* v___x_147_; uint8_t v___x_148_; uint8_t v_val_150_; uint8_t v___x_157_; 
v___x_145_ = lean_io_promise_result_opt(v_a_141_);
lean_dec(v_a_141_);
lean_inc_ref(v___x_145_);
v___f_146_ = lean_alloc_closure((void*)(l_Std_Http_instTransportClient___lam__4___boxed), 4, 2);
lean_closure_set(v___f_146_, 0, v___f_129_);
lean_closure_set(v___f_146_, 1, v___x_145_);
v___x_147_ = lean_unsigned_to_nat(0u);
v___x_148_ = 0;
v___x_157_ = lean_io_get_task_state(v___x_145_);
lean_dec_ref(v___x_145_);
if (v___x_157_ == 2)
{
uint8_t v___x_158_; 
v___x_158_ = 1;
v_val_150_ = v___x_158_;
goto v___jp_149_;
}
else
{
v_val_150_ = v___x_148_;
goto v___jp_149_;
}
v___jp_149_:
{
lean_object* v___x_151_; lean_object* v___x_153_; 
v___x_151_ = lean_box(v_val_150_);
if (v_isShared_144_ == 0)
{
lean_ctor_set(v___x_143_, 0, v___x_151_);
v___x_153_ = v___x_143_;
goto v_reusejp_152_;
}
else
{
lean_object* v_reuseFailAlloc_156_; 
v_reuseFailAlloc_156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_156_, 0, v___x_151_);
v___x_153_ = v_reuseFailAlloc_156_;
goto v_reusejp_152_;
}
v_reusejp_152_:
{
lean_object* v___x_154_; lean_object* v___x_155_; 
v___x_154_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_154_, 0, v___x_153_);
v___x_155_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_147_, v___x_148_, v___x_154_, v___f_146_);
return v___x_155_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__5___boxed(lean_object* v___f_160_, lean_object* v_x_161_, lean_object* v___y_162_){
_start:
{
lean_object* v_res_163_; 
v_res_163_ = l_Std_Http_instTransportClient___lam__5(v___f_160_, v_x_161_);
return v_res_163_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__6(lean_object* v___f_164_, lean_object* v_client_165_, lean_object* v_data_166_){
_start:
{
lean_object* v___x_168_; uint8_t v___x_169_; lean_object* v_val_171_; lean_object* v___x_174_; 
v___x_168_ = lean_unsigned_to_nat(0u);
v___x_169_ = 0;
v___x_174_ = lean_uv_tcp_send(v_client_165_, v_data_166_);
if (lean_ptr_tag(v___x_174_) == 0)
{
lean_object* v_a_175_; lean_object* v___x_177_; uint8_t v_isShared_178_; uint8_t v_isSharedCheck_182_; 
v_a_175_ = lean_ctor_get(v___x_174_, 0);
v_isSharedCheck_182_ = !lean_is_exclusive(v___x_174_);
if (v_isSharedCheck_182_ == 0)
{
v___x_177_ = v___x_174_;
v_isShared_178_ = v_isSharedCheck_182_;
goto v_resetjp_176_;
}
else
{
lean_inc(v_a_175_);
lean_dec(v___x_174_);
v___x_177_ = lean_box(0);
v_isShared_178_ = v_isSharedCheck_182_;
goto v_resetjp_176_;
}
v_resetjp_176_:
{
lean_object* v___x_180_; 
if (v_isShared_178_ == 0)
{
lean_ctor_set_tag(v___x_177_, 1);
v___x_180_ = v___x_177_;
goto v_reusejp_179_;
}
else
{
lean_object* v_reuseFailAlloc_181_; 
v_reuseFailAlloc_181_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_181_, 0, v_a_175_);
v___x_180_ = v_reuseFailAlloc_181_;
goto v_reusejp_179_;
}
v_reusejp_179_:
{
v_val_171_ = v___x_180_;
goto v___jp_170_;
}
}
}
else
{
lean_object* v_a_183_; lean_object* v___x_185_; uint8_t v_isShared_186_; uint8_t v_isSharedCheck_190_; 
v_a_183_ = lean_ctor_get(v___x_174_, 0);
v_isSharedCheck_190_ = !lean_is_exclusive(v___x_174_);
if (v_isSharedCheck_190_ == 0)
{
v___x_185_ = v___x_174_;
v_isShared_186_ = v_isSharedCheck_190_;
goto v_resetjp_184_;
}
else
{
lean_inc(v_a_183_);
lean_dec(v___x_174_);
v___x_185_ = lean_box(0);
v_isShared_186_ = v_isSharedCheck_190_;
goto v_resetjp_184_;
}
v_resetjp_184_:
{
lean_object* v___x_188_; 
if (v_isShared_186_ == 0)
{
lean_ctor_set_tag(v___x_185_, 0);
v___x_188_ = v___x_185_;
goto v_reusejp_187_;
}
else
{
lean_object* v_reuseFailAlloc_189_; 
v_reuseFailAlloc_189_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_189_, 0, v_a_183_);
v___x_188_ = v_reuseFailAlloc_189_;
goto v_reusejp_187_;
}
v_reusejp_187_:
{
v_val_171_ = v___x_188_;
goto v___jp_170_;
}
}
}
v___jp_170_:
{
lean_object* v___x_172_; lean_object* v___x_173_; 
v___x_172_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_172_, 0, v_val_171_);
v___x_173_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_168_, v___x_169_, v___x_172_, v___f_164_);
return v___x_173_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__6___boxed(lean_object* v___f_191_, lean_object* v_client_192_, lean_object* v_data_193_, lean_object* v___y_194_){
_start:
{
lean_object* v_res_195_; 
v_res_195_ = l_Std_Http_instTransportClient___lam__6(v___f_191_, v_client_192_, v_data_193_);
lean_dec(v_client_192_);
return v_res_195_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__7(lean_object* v_x_201_){
_start:
{
if (lean_ptr_tag(v_x_201_) == 0)
{
lean_object* v_a_203_; lean_object* v___x_205_; uint8_t v_isShared_206_; uint8_t v_isSharedCheck_211_; 
v_a_203_ = lean_ctor_get(v_x_201_, 0);
v_isSharedCheck_211_ = !lean_is_exclusive(v_x_201_);
if (v_isSharedCheck_211_ == 0)
{
v___x_205_ = v_x_201_;
v_isShared_206_ = v_isSharedCheck_211_;
goto v_resetjp_204_;
}
else
{
lean_inc(v_a_203_);
lean_dec(v_x_201_);
v___x_205_ = lean_box(0);
v_isShared_206_ = v_isSharedCheck_211_;
goto v_resetjp_204_;
}
v_resetjp_204_:
{
lean_object* v___x_208_; 
if (v_isShared_206_ == 0)
{
v___x_208_ = v___x_205_;
goto v_reusejp_207_;
}
else
{
lean_object* v_reuseFailAlloc_210_; 
v_reuseFailAlloc_210_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_210_, 0, v_a_203_);
v___x_208_ = v_reuseFailAlloc_210_;
goto v_reusejp_207_;
}
v_reusejp_207_:
{
lean_object* v___x_209_; 
v___x_209_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_209_, 0, v___x_208_);
return v___x_209_;
}
}
}
else
{
lean_object* v___x_212_; 
lean_dec_ref_known(v_x_201_, 1);
v___x_212_ = ((lean_object*)(l_Std_Http_instTransportClient___lam__7___closed__1));
return v___x_212_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__7___boxed(lean_object* v_x_213_, lean_object* v___y_214_){
_start:
{
lean_object* v_res_215_; 
v_res_215_ = l_Std_Http_instTransportClient___lam__7(v_x_213_);
return v_res_215_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Http_instTransportClient___lam__8(lean_object* v___x_216_, lean_object* v_x_217_){
_start:
{
if (!lean_is_scalar(v_x_217_))
{
lean_object* v_val_220_; 
lean_dec_ref(v___x_216_);
v_val_220_ = lean_ctor_get(v_x_217_, 0);
lean_inc(v_val_220_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v_val_220_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v_val_220_);
lean_dec_ref(v_val_220_);
return _res;
}
else
{
lean_object* v___x_218_; uint8_t v_tag_219_; 
v___x_218_ = lean_mk_io_user_error(v___x_216_);
v_tag_219_ = 0;
struct lean_results_1 _res = {v___x_218_, v_tag_219_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__8___boxed(lean_object* v___x_221_, lean_object* v_x_222_){
_start:
{
lean_object* v_res_223_; 
{
struct lean_results_1 _res = l_Std_Http_instTransportClient___lam__8(v___x_221_, v_x_222_);
v_res_223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_223_, 0, _res.v0);
}
lean_dec(v_x_222_);
return v_res_223_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__9(lean_object* v___f_224_, lean_object* v___x_225_, lean_object* v_x_226_){
_start:
{
if (lean_ptr_tag(v_x_226_) == 0)
{
lean_object* v_a_228_; lean_object* v___x_230_; uint8_t v_isShared_231_; uint8_t v_isSharedCheck_236_; 
lean_dec(v___x_225_);
lean_dec_ref(v___f_224_);
v_a_228_ = lean_ctor_get(v_x_226_, 0);
v_isSharedCheck_236_ = !lean_is_exclusive(v_x_226_);
if (v_isSharedCheck_236_ == 0)
{
v___x_230_ = v_x_226_;
v_isShared_231_ = v_isSharedCheck_236_;
goto v_resetjp_229_;
}
else
{
lean_inc(v_a_228_);
lean_dec(v_x_226_);
v___x_230_ = lean_box(0);
v_isShared_231_ = v_isSharedCheck_236_;
goto v_resetjp_229_;
}
v_resetjp_229_:
{
lean_object* v___x_233_; 
if (v_isShared_231_ == 0)
{
v___x_233_ = v___x_230_;
goto v_reusejp_232_;
}
else
{
lean_object* v_reuseFailAlloc_235_; 
v_reuseFailAlloc_235_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_235_, 0, v_a_228_);
v___x_233_ = v_reuseFailAlloc_235_;
goto v_reusejp_232_;
}
v_reusejp_232_:
{
lean_object* v___x_234_; 
v___x_234_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_234_, 0, v___x_233_);
return v___x_234_;
}
}
}
else
{
lean_object* v_a_237_; 
v_a_237_ = lean_ctor_get(v_x_226_, 0);
lean_inc(v_a_237_);
lean_dec_ref_known(v_x_226_, 1);
if (lean_obj_tag(v_a_237_) == 0)
{
lean_object* v_a_238_; lean_object* v___x_240_; uint8_t v_isShared_241_; uint8_t v_isSharedCheck_246_; 
lean_dec(v___x_225_);
lean_dec_ref(v___f_224_);
v_a_238_ = lean_ctor_get(v_a_237_, 0);
v_isSharedCheck_246_ = !lean_is_exclusive(v_a_237_);
if (v_isSharedCheck_246_ == 0)
{
v___x_240_ = v_a_237_;
v_isShared_241_ = v_isSharedCheck_246_;
goto v_resetjp_239_;
}
else
{
lean_inc(v_a_238_);
lean_dec(v_a_237_);
v___x_240_ = lean_box(0);
v_isShared_241_ = v_isSharedCheck_246_;
goto v_resetjp_239_;
}
v_resetjp_239_:
{
lean_object* v___x_243_; 
if (v_isShared_241_ == 0)
{
v___x_243_ = v___x_240_;
goto v_reusejp_242_;
}
else
{
lean_object* v_reuseFailAlloc_245_; 
v_reuseFailAlloc_245_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_245_, 0, v_a_238_);
v___x_243_ = v_reuseFailAlloc_245_;
goto v_reusejp_242_;
}
v_reusejp_242_:
{
lean_object* v___x_244_; 
v___x_244_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_244_, 0, v___x_243_);
return v___x_244_;
}
}
}
else
{
lean_object* v_a_247_; lean_object* v___x_248_; uint8_t v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; 
v_a_247_ = lean_ctor_get(v_a_237_, 0);
lean_inc(v_a_247_);
lean_dec_ref_known(v_a_237_, 1);
v___x_248_ = lean_io_promise_result_opt(v_a_247_);
lean_dec(v_a_247_);
v___x_249_ = 1;
v___x_250_ = lean_task_map(v___f_224_, v___x_248_, v___x_225_, v___x_249_);
v___x_251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_251_, 0, v___x_250_);
return v___x_251_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__9___boxed(lean_object* v___f_252_, lean_object* v___x_253_, lean_object* v_x_254_, lean_object* v___y_255_){
_start:
{
lean_object* v_res_256_; 
v_res_256_ = l_Std_Http_instTransportClient___lam__9(v___f_252_, v___x_253_, v_x_254_);
return v_res_256_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__10(lean_object* v___f_262_, lean_object* v_client_263_){
_start:
{
lean_object* v___x_265_; uint8_t v___x_266_; lean_object* v___f_267_; lean_object* v_val_269_; lean_object* v___x_274_; 
v___x_265_ = lean_unsigned_to_nat(0u);
v___x_266_ = 0;
v___f_267_ = ((lean_object*)(l_Std_Http_instTransportClient___lam__10___closed__1));
v___x_274_ = lean_uv_tcp_shutdown(v_client_263_);
if (lean_ptr_tag(v___x_274_) == 0)
{
lean_object* v_a_275_; lean_object* v___x_277_; uint8_t v_isShared_278_; uint8_t v_isSharedCheck_282_; 
v_a_275_ = lean_ctor_get(v___x_274_, 0);
v_isSharedCheck_282_ = !lean_is_exclusive(v___x_274_);
if (v_isSharedCheck_282_ == 0)
{
v___x_277_ = v___x_274_;
v_isShared_278_ = v_isSharedCheck_282_;
goto v_resetjp_276_;
}
else
{
lean_inc(v_a_275_);
lean_dec(v___x_274_);
v___x_277_ = lean_box(0);
v_isShared_278_ = v_isSharedCheck_282_;
goto v_resetjp_276_;
}
v_resetjp_276_:
{
lean_object* v___x_280_; 
if (v_isShared_278_ == 0)
{
lean_ctor_set_tag(v___x_277_, 1);
v___x_280_ = v___x_277_;
goto v_reusejp_279_;
}
else
{
lean_object* v_reuseFailAlloc_281_; 
v_reuseFailAlloc_281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_281_, 0, v_a_275_);
v___x_280_ = v_reuseFailAlloc_281_;
goto v_reusejp_279_;
}
v_reusejp_279_:
{
v_val_269_ = v___x_280_;
goto v___jp_268_;
}
}
}
else
{
lean_object* v_a_283_; lean_object* v___x_285_; uint8_t v_isShared_286_; uint8_t v_isSharedCheck_290_; 
v_a_283_ = lean_ctor_get(v___x_274_, 0);
v_isSharedCheck_290_ = !lean_is_exclusive(v___x_274_);
if (v_isSharedCheck_290_ == 0)
{
v___x_285_ = v___x_274_;
v_isShared_286_ = v_isSharedCheck_290_;
goto v_resetjp_284_;
}
else
{
lean_inc(v_a_283_);
lean_dec(v___x_274_);
v___x_285_ = lean_box(0);
v_isShared_286_ = v_isSharedCheck_290_;
goto v_resetjp_284_;
}
v_resetjp_284_:
{
lean_object* v___x_288_; 
if (v_isShared_286_ == 0)
{
lean_ctor_set_tag(v___x_285_, 0);
v___x_288_ = v___x_285_;
goto v_reusejp_287_;
}
else
{
lean_object* v_reuseFailAlloc_289_; 
v_reuseFailAlloc_289_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_289_, 0, v_a_283_);
v___x_288_ = v_reuseFailAlloc_289_;
goto v_reusejp_287_;
}
v_reusejp_287_:
{
v_val_269_ = v___x_288_;
goto v___jp_268_;
}
}
}
v___jp_268_:
{
lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; 
v___x_270_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_270_, 0, v_val_269_);
v___x_271_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_271_, 0, v___x_270_);
v___x_272_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_265_, v___x_266_, v___x_271_, v___f_267_);
v___x_273_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_265_, v___x_266_, v___x_272_, v___f_262_);
return v___x_273_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_instTransportClient___lam__10___boxed(lean_object* v___f_291_, lean_object* v_client_292_, lean_object* v___y_293_){
_start:
{
lean_object* v_res_294_; 
v_res_294_ = l_Std_Http_instTransportClient___lam__10(v___f_291_, v_client_292_);
lean_dec(v_client_292_);
return v_res_294_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_new(){
_start:
{
lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; 
v___x_314_ = lean_box(0);
v___x_315_ = l_Std_CloseableChannel_new___redArg(v___x_314_);
v___x_316_ = l_Std_CloseableChannel_new___redArg(v___x_314_);
v___x_317_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_317_, 0, v___x_315_);
lean_ctor_set(v___x_317_, 1, v___x_316_);
lean_inc_ref(v___x_317_);
v___x_318_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_318_, 0, v___x_317_);
lean_ctor_set(v___x_318_, 1, v___x_317_);
return v___x_318_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_new___boxed(lean_object* v_a_319_){
_start:
{
lean_object* v_res_320_; 
v_res_320_ = l_Std_Http_Internal_Mock_new();
return v_res_320_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_recvJoined___lam__0(lean_object* v_x_321_){
_start:
{
if (lean_ptr_tag(v_x_321_) == 0)
{
lean_object* v_a_323_; lean_object* v___x_325_; uint8_t v_isShared_326_; uint8_t v_isSharedCheck_331_; 
v_a_323_ = lean_ctor_get(v_x_321_, 0);
v_isSharedCheck_331_ = !lean_is_exclusive(v_x_321_);
if (v_isSharedCheck_331_ == 0)
{
v___x_325_ = v_x_321_;
v_isShared_326_ = v_isSharedCheck_331_;
goto v_resetjp_324_;
}
else
{
lean_inc(v_a_323_);
lean_dec(v_x_321_);
v___x_325_ = lean_box(0);
v_isShared_326_ = v_isSharedCheck_331_;
goto v_resetjp_324_;
}
v_resetjp_324_:
{
lean_object* v___x_328_; 
if (v_isShared_326_ == 0)
{
v___x_328_ = v___x_325_;
goto v_reusejp_327_;
}
else
{
lean_object* v_reuseFailAlloc_330_; 
v_reuseFailAlloc_330_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_330_, 0, v_a_323_);
v___x_328_ = v_reuseFailAlloc_330_;
goto v_reusejp_327_;
}
v_reusejp_327_:
{
lean_object* v___x_329_; 
v___x_329_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_329_, 0, v___x_328_);
return v___x_329_;
}
}
}
else
{
lean_object* v_a_332_; lean_object* v___x_334_; uint8_t v_isShared_335_; uint8_t v_isSharedCheck_341_; 
v_a_332_ = lean_ctor_get(v_x_321_, 0);
v_isSharedCheck_341_ = !lean_is_exclusive(v_x_321_);
if (v_isSharedCheck_341_ == 0)
{
v___x_334_ = v_x_321_;
v_isShared_335_ = v_isSharedCheck_341_;
goto v_resetjp_333_;
}
else
{
lean_inc(v_a_332_);
lean_dec(v_x_321_);
v___x_334_ = lean_box(0);
v_isShared_335_ = v_isSharedCheck_341_;
goto v_resetjp_333_;
}
v_resetjp_333_:
{
lean_object* v___x_336_; lean_object* v___x_338_; 
v___x_336_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_336_, 0, v_a_332_);
if (v_isShared_335_ == 0)
{
lean_ctor_set(v___x_334_, 0, v___x_336_);
v___x_338_ = v___x_334_;
goto v_reusejp_337_;
}
else
{
lean_object* v_reuseFailAlloc_340_; 
v_reuseFailAlloc_340_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_340_, 0, v___x_336_);
v___x_338_ = v_reuseFailAlloc_340_;
goto v_reusejp_337_;
}
v_reusejp_337_:
{
lean_object* v___x_339_; 
v___x_339_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_339_, 0, v___x_338_);
return v___x_339_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_recvJoined___lam__0___boxed(lean_object* v_x_342_, lean_object* v___y_343_){
_start:
{
lean_object* v_res_344_; 
v_res_344_ = l_Std_Http_Internal_Mock_recvJoined___lam__0(v_x_342_);
return v_res_344_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0___redArg___lam__0(lean_object* v_b_345_, lean_object* v_x_346_){
_start:
{
if (lean_ptr_tag(v_x_346_) == 0)
{
lean_object* v_a_348_; lean_object* v___x_350_; uint8_t v_isShared_351_; uint8_t v_isSharedCheck_356_; 
lean_dec_ref(v_b_345_);
v_a_348_ = lean_ctor_get(v_x_346_, 0);
v_isSharedCheck_356_ = !lean_is_exclusive(v_x_346_);
if (v_isSharedCheck_356_ == 0)
{
v___x_350_ = v_x_346_;
v_isShared_351_ = v_isSharedCheck_356_;
goto v_resetjp_349_;
}
else
{
lean_inc(v_a_348_);
lean_dec(v_x_346_);
v___x_350_ = lean_box(0);
v_isShared_351_ = v_isSharedCheck_356_;
goto v_resetjp_349_;
}
v_resetjp_349_:
{
lean_object* v___x_353_; 
if (v_isShared_351_ == 0)
{
v___x_353_ = v___x_350_;
goto v_reusejp_352_;
}
else
{
lean_object* v_reuseFailAlloc_355_; 
v_reuseFailAlloc_355_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_355_, 0, v_a_348_);
v___x_353_ = v_reuseFailAlloc_355_;
goto v_reusejp_352_;
}
v_reusejp_352_:
{
lean_object* v___x_354_; 
v___x_354_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_354_, 0, v___x_353_);
return v___x_354_;
}
}
}
else
{
lean_object* v_a_357_; lean_object* v___x_359_; uint8_t v_isShared_360_; uint8_t v_isSharedCheck_383_; 
v_a_357_ = lean_ctor_get(v_x_346_, 0);
v_isSharedCheck_383_ = !lean_is_exclusive(v_x_346_);
if (v_isSharedCheck_383_ == 0)
{
v___x_359_ = v_x_346_;
v_isShared_360_ = v_isSharedCheck_383_;
goto v_resetjp_358_;
}
else
{
lean_inc(v_a_357_);
lean_dec(v_x_346_);
v___x_359_ = lean_box(0);
v_isShared_360_ = v_isSharedCheck_383_;
goto v_resetjp_358_;
}
v_resetjp_358_:
{
if (!lean_is_scalar(v_a_357_))
{
lean_object* v_val_366_; lean_object* v___x_368_; uint8_t v_isShared_369_; uint8_t v_isSharedCheck_382_; 
v_val_366_ = lean_ctor_get(v_a_357_, 0);
v_isSharedCheck_382_ = !lean_is_exclusive(v_a_357_);
if (v_isSharedCheck_382_ == 0)
{
v___x_368_ = v_a_357_;
v_isShared_369_ = v_isSharedCheck_382_;
goto v_resetjp_367_;
}
else
{
lean_inc(v_val_366_);
lean_dec(v_a_357_);
v___x_368_ = lean_box(0);
v_isShared_369_ = v_isSharedCheck_382_;
goto v_resetjp_367_;
}
v_resetjp_367_:
{
lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; uint8_t v___x_373_; lean_object* v___x_374_; lean_object* v___x_376_; 
v___x_370_ = lean_unsigned_to_nat(0u);
v___x_371_ = lean_byte_array_size(v_b_345_);
v___x_372_ = lean_byte_array_size(v_val_366_);
v___x_373_ = 0;
v___x_374_ = lean_byte_array_copy_slice(v_val_366_, v___x_370_, v_b_345_, v___x_371_, v___x_372_, v___x_373_);
lean_dec(v_val_366_);
if (v_isShared_369_ == 0)
{
lean_ctor_set(v___x_368_, 0, v___x_374_);
v___x_376_ = v___x_368_;
goto v_reusejp_375_;
}
else
{
lean_object* v_reuseFailAlloc_381_; 
v_reuseFailAlloc_381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_381_, 0, v___x_374_);
v___x_376_ = v_reuseFailAlloc_381_;
goto v_reusejp_375_;
}
v_reusejp_375_:
{
lean_object* v___x_378_; 
if (v_isShared_360_ == 0)
{
lean_ctor_set(v___x_359_, 0, v___x_376_);
v___x_378_ = v___x_359_;
goto v_reusejp_377_;
}
else
{
lean_object* v_reuseFailAlloc_380_; 
v_reuseFailAlloc_380_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_380_, 0, v___x_376_);
v___x_378_ = v_reuseFailAlloc_380_;
goto v_reusejp_377_;
}
v_reusejp_377_:
{
lean_object* v___x_379_; 
v___x_379_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_379_, 0, v___x_378_);
return v___x_379_;
}
}
}
}
else
{
lean_object* v___x_361_; lean_object* v___x_363_; 
v___x_361_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_361_, 0, v_b_345_);
if (v_isShared_360_ == 0)
{
lean_ctor_set(v___x_359_, 0, v___x_361_);
v___x_363_ = v___x_359_;
goto v_reusejp_362_;
}
else
{
lean_object* v_reuseFailAlloc_365_; 
v_reuseFailAlloc_365_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_365_, 0, v___x_361_);
v___x_363_ = v_reuseFailAlloc_365_;
goto v_reusejp_362_;
}
v_reusejp_362_:
{
lean_object* v___x_364_; 
v___x_364_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_364_, 0, v___x_363_);
return v___x_364_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0___redArg___lam__0___boxed(lean_object* v_b_384_, lean_object* v_x_385_, lean_object* v___y_386_){
_start:
{
lean_object* v_res_387_; 
v_res_387_ = l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0___redArg___lam__0(v_b_384_, v_x_385_);
return v_res_387_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0_spec__0___redArg___lam__0(lean_object* v_a_388_, lean_object* v_x_389_){
_start:
{
if (lean_ptr_tag(v_x_389_) == 0)
{
lean_object* v_a_391_; lean_object* v___x_393_; uint8_t v_isShared_394_; uint8_t v_isSharedCheck_399_; 
lean_dec_ref(v_a_388_);
v_a_391_ = lean_ctor_get(v_x_389_, 0);
v_isSharedCheck_399_ = !lean_is_exclusive(v_x_389_);
if (v_isSharedCheck_399_ == 0)
{
v___x_393_ = v_x_389_;
v_isShared_394_ = v_isSharedCheck_399_;
goto v_resetjp_392_;
}
else
{
lean_inc(v_a_391_);
lean_dec(v_x_389_);
v___x_393_ = lean_box(0);
v_isShared_394_ = v_isSharedCheck_399_;
goto v_resetjp_392_;
}
v_resetjp_392_:
{
lean_object* v___x_396_; 
if (v_isShared_394_ == 0)
{
v___x_396_ = v___x_393_;
goto v_reusejp_395_;
}
else
{
lean_object* v_reuseFailAlloc_398_; 
v_reuseFailAlloc_398_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_398_, 0, v_a_391_);
v___x_396_ = v_reuseFailAlloc_398_;
goto v_reusejp_395_;
}
v_reusejp_395_:
{
lean_object* v___x_397_; 
v___x_397_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_397_, 0, v___x_396_);
return v___x_397_;
}
}
}
else
{
lean_object* v_a_400_; lean_object* v___x_402_; uint8_t v_isShared_403_; uint8_t v_isSharedCheck_426_; 
v_a_400_ = lean_ctor_get(v_x_389_, 0);
v_isSharedCheck_426_ = !lean_is_exclusive(v_x_389_);
if (v_isSharedCheck_426_ == 0)
{
v___x_402_ = v_x_389_;
v_isShared_403_ = v_isSharedCheck_426_;
goto v_resetjp_401_;
}
else
{
lean_inc(v_a_400_);
lean_dec(v_x_389_);
v___x_402_ = lean_box(0);
v_isShared_403_ = v_isSharedCheck_426_;
goto v_resetjp_401_;
}
v_resetjp_401_:
{
if (!lean_is_scalar(v_a_400_))
{
lean_object* v_val_409_; lean_object* v___x_411_; uint8_t v_isShared_412_; uint8_t v_isSharedCheck_425_; 
v_val_409_ = lean_ctor_get(v_a_400_, 0);
v_isSharedCheck_425_ = !lean_is_exclusive(v_a_400_);
if (v_isSharedCheck_425_ == 0)
{
v___x_411_ = v_a_400_;
v_isShared_412_ = v_isSharedCheck_425_;
goto v_resetjp_410_;
}
else
{
lean_inc(v_val_409_);
lean_dec(v_a_400_);
v___x_411_ = lean_box(0);
v_isShared_412_ = v_isSharedCheck_425_;
goto v_resetjp_410_;
}
v_resetjp_410_:
{
lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; uint8_t v___x_416_; lean_object* v___x_417_; lean_object* v___x_419_; 
v___x_413_ = lean_unsigned_to_nat(0u);
v___x_414_ = lean_byte_array_size(v_a_388_);
v___x_415_ = lean_byte_array_size(v_val_409_);
v___x_416_ = 0;
v___x_417_ = lean_byte_array_copy_slice(v_val_409_, v___x_413_, v_a_388_, v___x_414_, v___x_415_, v___x_416_);
lean_dec(v_val_409_);
if (v_isShared_412_ == 0)
{
lean_ctor_set(v___x_411_, 0, v___x_417_);
v___x_419_ = v___x_411_;
goto v_reusejp_418_;
}
else
{
lean_object* v_reuseFailAlloc_424_; 
v_reuseFailAlloc_424_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_424_, 0, v___x_417_);
v___x_419_ = v_reuseFailAlloc_424_;
goto v_reusejp_418_;
}
v_reusejp_418_:
{
lean_object* v___x_421_; 
if (v_isShared_403_ == 0)
{
lean_ctor_set(v___x_402_, 0, v___x_419_);
v___x_421_ = v___x_402_;
goto v_reusejp_420_;
}
else
{
lean_object* v_reuseFailAlloc_423_; 
v_reuseFailAlloc_423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_423_, 0, v___x_419_);
v___x_421_ = v_reuseFailAlloc_423_;
goto v_reusejp_420_;
}
v_reusejp_420_:
{
lean_object* v___x_422_; 
v___x_422_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_422_, 0, v___x_421_);
return v___x_422_;
}
}
}
}
else
{
lean_object* v___x_404_; lean_object* v___x_406_; 
v___x_404_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_404_, 0, v_a_388_);
if (v_isShared_403_ == 0)
{
lean_ctor_set(v___x_402_, 0, v___x_404_);
v___x_406_ = v___x_402_;
goto v_reusejp_405_;
}
else
{
lean_object* v_reuseFailAlloc_408_; 
v_reuseFailAlloc_408_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_408_, 0, v___x_404_);
v___x_406_ = v_reuseFailAlloc_408_;
goto v_reusejp_405_;
}
v_reusejp_405_:
{
lean_object* v___x_407_; 
v___x_407_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_407_, 0, v___x_406_);
return v___x_407_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_a_427_, lean_object* v_x_428_, lean_object* v___y_429_){
_start:
{
lean_object* v_res_430_; 
v_res_430_ = l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0_spec__0___redArg___lam__0(v_a_427_, v_x_428_);
return v_res_430_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0_spec__0___redArg___boxed(lean_object* v_recvChan_431_, lean_object* v_expect_432_, lean_object* v_prio_433_, lean_object* v_promise_434_, lean_object* v_r_435_, lean_object* v_a_436_){
_start:
{
lean_object* v_res_437_; 
v_res_437_ = l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0_spec__0___redArg(v_recvChan_431_, v_expect_432_, v_prio_433_, v_promise_434_, v_r_435_);
return v_res_437_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0_spec__0___redArg(lean_object* v_recvChan_438_, lean_object* v_expect_439_, lean_object* v_prio_440_, lean_object* v_promise_441_, lean_object* v_r_442_){
_start:
{
if (lean_ptr_tag(v_r_442_) == 0)
{
lean_object* v_a_444_; lean_object* v___x_446_; uint8_t v_isShared_447_; uint8_t v_isSharedCheck_452_; 
lean_dec(v_prio_440_);
lean_dec(v_expect_439_);
lean_dec_ref(v_recvChan_438_);
v_a_444_ = lean_ctor_get(v_r_442_, 0);
v_isSharedCheck_452_ = !lean_is_exclusive(v_r_442_);
if (v_isSharedCheck_452_ == 0)
{
v___x_446_ = v_r_442_;
v_isShared_447_ = v_isSharedCheck_452_;
goto v_resetjp_445_;
}
else
{
lean_inc(v_a_444_);
lean_dec(v_r_442_);
v___x_446_ = lean_box(0);
v_isShared_447_ = v_isSharedCheck_452_;
goto v_resetjp_445_;
}
v_resetjp_445_:
{
lean_object* v___x_449_; 
if (v_isShared_447_ == 0)
{
v___x_449_ = v___x_446_;
goto v_reusejp_448_;
}
else
{
lean_object* v_reuseFailAlloc_451_; 
v_reuseFailAlloc_451_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_451_, 0, v_a_444_);
v___x_449_ = v_reuseFailAlloc_451_;
goto v_reusejp_448_;
}
v_reusejp_448_:
{
lean_object* v___x_450_; 
v___x_450_ = lean_io_promise_resolve(v___x_449_, v_promise_441_);
lean_dec(v_promise_441_);
return v___x_450_;
}
}
}
else
{
lean_object* v_a_453_; lean_object* v___x_455_; uint8_t v_isShared_456_; uint8_t v_isSharedCheck_495_; 
v_a_453_ = lean_ctor_get(v_r_442_, 0);
v_isSharedCheck_495_ = !lean_is_exclusive(v_r_442_);
if (v_isSharedCheck_495_ == 0)
{
v___x_455_ = v_r_442_;
v_isShared_456_ = v_isSharedCheck_495_;
goto v_resetjp_454_;
}
else
{
lean_inc(v_a_453_);
lean_dec(v_r_442_);
v___x_455_ = lean_box(0);
v_isShared_456_ = v_isSharedCheck_495_;
goto v_resetjp_454_;
}
v_resetjp_454_:
{
if (lean_obj_tag(v_a_453_) == 0)
{
lean_object* v_a_457_; lean_object* v___x_459_; 
lean_dec(v_prio_440_);
lean_dec(v_expect_439_);
lean_dec_ref(v_recvChan_438_);
v_a_457_ = lean_ctor_get(v_a_453_, 0);
lean_inc(v_a_457_);
lean_dec_ref_known(v_a_453_, 1);
if (v_isShared_456_ == 0)
{
lean_ctor_set(v___x_455_, 0, v_a_457_);
v___x_459_ = v___x_455_;
goto v_reusejp_458_;
}
else
{
lean_object* v_reuseFailAlloc_461_; 
v_reuseFailAlloc_461_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_461_, 0, v_a_457_);
v___x_459_ = v_reuseFailAlloc_461_;
goto v_reusejp_458_;
}
v_reusejp_458_:
{
lean_object* v___x_460_; 
v___x_460_ = lean_io_promise_resolve(v___x_459_, v_promise_441_);
lean_dec(v_promise_441_);
return v___x_460_;
}
}
else
{
lean_object* v_a_462_; lean_object* v___x_464_; uint8_t v_isShared_465_; uint8_t v_isSharedCheck_494_; 
v_a_462_ = lean_ctor_get(v_a_453_, 0);
v_isSharedCheck_494_ = !lean_is_exclusive(v_a_453_);
if (v_isSharedCheck_494_ == 0)
{
v___x_464_ = v_a_453_;
v_isShared_465_ = v_isSharedCheck_494_;
goto v_resetjp_463_;
}
else
{
lean_inc(v_a_462_);
lean_dec(v_a_453_);
v___x_464_ = lean_box(0);
v_isShared_465_ = v_isSharedCheck_494_;
goto v_resetjp_463_;
}
v_resetjp_463_:
{
lean_object* v___f_466_; 
lean_inc(v_a_462_);
v___f_466_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0_spec__0___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_466_, 0, v_a_462_);
if (lean_obj_tag(v_expect_439_) == 1)
{
lean_object* v_val_484_; lean_object* v___x_485_; uint64_t v___x_486_; uint64_t v___x_487_; uint8_t v___x_488_; 
v_val_484_ = lean_ctor_get(v_expect_439_, 0);
v___x_485_ = lean_byte_array_size(v_a_462_);
v___x_486_ = lean_uint64_of_nat(v___x_485_);
v___x_487_ = lean_unbox_uint64(v_val_484_);
v___x_488_ = lean_uint64_dec_le(v___x_487_, v___x_486_);
if (v___x_488_ == 0)
{
lean_del_object(v___x_464_);
lean_dec(v_a_462_);
goto v___jp_467_;
}
else
{
lean_object* v___x_490_; 
lean_dec_ref(v___f_466_);
lean_del_object(v___x_455_);
if (v_isShared_465_ == 0)
{
lean_ctor_set_tag(v___x_464_, 0);
v___x_490_ = v___x_464_;
goto v_reusejp_489_;
}
else
{
lean_object* v_reuseFailAlloc_493_; 
v_reuseFailAlloc_493_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_493_, 0, v_a_462_);
v___x_490_ = v_reuseFailAlloc_493_;
goto v_reusejp_489_;
}
v_reusejp_489_:
{
lean_object* v___x_491_; 
v___x_491_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_491_, 0, v___x_490_);
v_r_442_ = v___x_491_;
goto _start;
}
}
}
else
{
lean_del_object(v___x_464_);
lean_dec(v_a_462_);
goto v___jp_467_;
}
v___jp_467_:
{
lean_object* v___x_468_; uint8_t v___x_469_; lean_object* v___x_470_; lean_object* v___x_472_; 
v___x_468_ = lean_unsigned_to_nat(0u);
v___x_469_ = 0;
lean_inc_ref(v_recvChan_438_);
v___x_470_ = l_Std_CloseableChannel_tryRecv___redArg(v_recvChan_438_);
if (v_isShared_456_ == 0)
{
lean_ctor_set(v___x_455_, 0, v___x_470_);
v___x_472_ = v___x_455_;
goto v_reusejp_471_;
}
else
{
lean_object* v_reuseFailAlloc_483_; 
v_reuseFailAlloc_483_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_483_, 0, v___x_470_);
v___x_472_ = v_reuseFailAlloc_483_;
goto v_reusejp_471_;
}
v_reusejp_471_:
{
lean_object* v___x_473_; lean_object* v___x_474_; 
v___x_473_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_473_, 0, v___x_472_);
v___x_474_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_468_, v___x_469_, v___x_473_, v___f_466_);
if (lean_ptr_tag(v___x_474_) == 0)
{
lean_object* v_a_475_; 
v_a_475_ = lean_ctor_get(v___x_474_, 0);
lean_inc(v_a_475_);
lean_dec_ref_known(v___x_474_, 1);
v_r_442_ = v_a_475_;
goto _start;
}
else
{
lean_object* v_a_477_; uint8_t v___x_478_; 
v_a_477_ = lean_ctor_get(v___x_474_, 0);
lean_inc_ref(v_a_477_);
lean_dec_ref_known(v___x_474_, 1);
v___x_478_ = lean_io_get_task_state(v_a_477_);
if (v___x_478_ == 2)
{
lean_object* v___x_479_; 
v___x_479_ = lean_task_get_own(v_a_477_);
v_r_442_ = v___x_479_;
goto _start;
}
else
{
lean_object* v___x_481_; lean_object* v___x_482_; 
lean_inc(v_prio_440_);
v___x_481_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0_spec__0___redArg___boxed), 6, 4);
lean_closure_set(v___x_481_, 0, v_recvChan_438_);
lean_closure_set(v___x_481_, 1, v_expect_439_);
lean_closure_set(v___x_481_, 2, v_prio_440_);
lean_closure_set(v___x_481_, 3, v_promise_441_);
v___x_482_ = l_BaseIO_chainTask___redArg(v_a_477_, v___x_481_, v_prio_440_, v___x_469_);
return v___x_482_;
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0_spec__0(lean_object* v_recvChan_496_, lean_object* v_expect_497_, lean_object* v_prio_498_, lean_object* v_promise_499_, lean_object* v_c_500_, lean_object* v_r_501_){
_start:
{
lean_object* v___x_503_; 
v___x_503_ = l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0_spec__0___redArg(v_recvChan_496_, v_expect_497_, v_prio_498_, v_promise_499_, v_r_501_);
return v___x_503_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0_spec__0___boxed(lean_object* v_recvChan_504_, lean_object* v_expect_505_, lean_object* v_prio_506_, lean_object* v_promise_507_, lean_object* v_c_508_, lean_object* v_r_509_, lean_object* v_a_510_){
_start:
{
lean_object* v_res_511_; 
v_res_511_ = l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0_spec__0(v_recvChan_504_, v_expect_505_, v_prio_506_, v_promise_507_, v_c_508_, v_r_509_);
return v_res_511_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0___redArg(lean_object* v_recvChan_512_, lean_object* v_expect_513_, lean_object* v_prio_514_, lean_object* v_b_515_){
_start:
{
lean_object* v_e_518_; lean_object* v_b_522_; lean_object* v___f_525_; lean_object* v___x_526_; 
lean_inc_ref(v_b_515_);
v___f_525_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_525_, 0, v_b_515_);
v___x_526_ = lean_box(0);
if (lean_obj_tag(v_expect_513_) == 1)
{
lean_object* v_val_559_; lean_object* v___x_560_; uint64_t v___x_561_; uint64_t v___x_562_; uint8_t v___x_563_; 
v_val_559_ = lean_ctor_get(v_expect_513_, 0);
v___x_560_ = lean_byte_array_size(v_b_515_);
v___x_561_ = lean_uint64_of_nat(v___x_560_);
v___x_562_ = lean_unbox_uint64(v_val_559_);
v___x_563_ = lean_uint64_dec_le(v___x_562_, v___x_561_);
if (v___x_563_ == 0)
{
lean_dec_ref(v_b_515_);
goto v___jp_527_;
}
else
{
lean_dec_ref_known(v_expect_513_, 1);
lean_dec_ref(v___f_525_);
lean_dec(v_prio_514_);
lean_dec_ref(v_recvChan_512_);
v_b_522_ = v_b_515_;
goto v___jp_521_;
}
}
else
{
lean_dec_ref(v_b_515_);
goto v___jp_527_;
}
v___jp_517_:
{
lean_object* v___x_519_; lean_object* v___x_520_; 
v___x_519_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_519_, 0, v_e_518_);
v___x_520_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_520_, 0, v___x_519_);
return v___x_520_;
}
v___jp_521_:
{
lean_object* v___x_523_; lean_object* v___x_524_; 
v___x_523_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_523_, 0, v_b_522_);
v___x_524_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_524_, 0, v___x_523_);
return v___x_524_;
}
v___jp_527_:
{
lean_object* v___x_528_; uint8_t v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; 
v___x_528_ = lean_unsigned_to_nat(0u);
v___x_529_ = 0;
lean_inc_ref(v_recvChan_512_);
v___x_530_ = l_Std_CloseableChannel_tryRecv___redArg(v_recvChan_512_);
v___x_531_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_531_, 0, v___x_530_);
v___x_532_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_532_, 0, v___x_531_);
v___x_533_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_528_, v___x_529_, v___x_532_, v___f_525_);
if (lean_ptr_tag(v___x_533_) == 0)
{
lean_object* v_a_534_; 
v_a_534_ = lean_ctor_get(v___x_533_, 0);
lean_inc(v_a_534_);
lean_dec_ref_known(v___x_533_, 1);
if (lean_obj_tag(v_a_534_) == 0)
{
lean_object* v_a_535_; 
lean_dec(v_prio_514_);
lean_dec(v_expect_513_);
lean_dec_ref(v_recvChan_512_);
v_a_535_ = lean_ctor_get(v_a_534_, 0);
lean_inc(v_a_535_);
lean_dec_ref_known(v_a_534_, 1);
v_e_518_ = v_a_535_;
goto v___jp_517_;
}
else
{
lean_object* v_a_536_; 
v_a_536_ = lean_ctor_get(v_a_534_, 0);
lean_inc(v_a_536_);
lean_dec_ref_known(v_a_534_, 1);
if (lean_obj_tag(v_a_536_) == 0)
{
lean_object* v_a_537_; 
lean_dec(v_prio_514_);
lean_dec(v_expect_513_);
lean_dec_ref(v_recvChan_512_);
v_a_537_ = lean_ctor_get(v_a_536_, 0);
lean_inc(v_a_537_);
lean_dec_ref_known(v_a_536_, 1);
v_b_522_ = v_a_537_;
goto v___jp_521_;
}
else
{
lean_object* v_a_538_; 
v_a_538_ = lean_ctor_get(v_a_536_, 0);
lean_inc(v_a_538_);
lean_dec_ref_known(v_a_536_, 1);
v_b_515_ = v_a_538_;
goto _start;
}
}
}
else
{
lean_object* v_a_540_; lean_object* v___x_542_; uint8_t v_isShared_543_; uint8_t v_isSharedCheck_558_; 
v_a_540_ = lean_ctor_get(v___x_533_, 0);
v_isSharedCheck_558_ = !lean_is_exclusive(v___x_533_);
if (v_isSharedCheck_558_ == 0)
{
v___x_542_ = v___x_533_;
v_isShared_543_ = v_isSharedCheck_558_;
goto v_resetjp_541_;
}
else
{
lean_inc(v_a_540_);
lean_dec(v___x_533_);
v___x_542_ = lean_box(0);
v_isShared_543_ = v_isSharedCheck_558_;
goto v_resetjp_541_;
}
v_resetjp_541_:
{
uint8_t v___x_544_; 
v___x_544_ = lean_io_get_task_state(v_a_540_);
if (v___x_544_ == 2)
{
lean_object* v___x_545_; 
lean_del_object(v___x_542_);
v___x_545_ = lean_task_get_own(v_a_540_);
if (lean_obj_tag(v___x_545_) == 0)
{
lean_object* v_a_546_; 
lean_dec(v_prio_514_);
lean_dec(v_expect_513_);
lean_dec_ref(v_recvChan_512_);
v_a_546_ = lean_ctor_get(v___x_545_, 0);
lean_inc(v_a_546_);
lean_dec_ref_known(v___x_545_, 1);
v_e_518_ = v_a_546_;
goto v___jp_517_;
}
else
{
lean_object* v_a_547_; 
v_a_547_ = lean_ctor_get(v___x_545_, 0);
lean_inc(v_a_547_);
lean_dec_ref_known(v___x_545_, 1);
if (lean_obj_tag(v_a_547_) == 0)
{
lean_object* v_a_548_; 
lean_dec(v_prio_514_);
lean_dec(v_expect_513_);
lean_dec_ref(v_recvChan_512_);
v_a_548_ = lean_ctor_get(v_a_547_, 0);
lean_inc(v_a_548_);
lean_dec_ref_known(v_a_547_, 1);
v_b_522_ = v_a_548_;
goto v___jp_521_;
}
else
{
lean_object* v_a_549_; 
v_a_549_ = lean_ctor_get(v_a_547_, 0);
lean_inc(v_a_549_);
lean_dec_ref_known(v_a_547_, 1);
v_b_515_ = v_a_549_;
goto _start;
}
}
}
else
{
lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_556_; 
v___x_551_ = lean_io_promise_new();
lean_inc(v___x_551_);
lean_inc(v_prio_514_);
v___x_552_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0_spec__0___boxed), 7, 5);
lean_closure_set(v___x_552_, 0, v_recvChan_512_);
lean_closure_set(v___x_552_, 1, v_expect_513_);
lean_closure_set(v___x_552_, 2, v_prio_514_);
lean_closure_set(v___x_552_, 3, v___x_551_);
lean_closure_set(v___x_552_, 4, v___x_526_);
v___x_553_ = l_BaseIO_chainTask___redArg(v_a_540_, v___x_552_, v_prio_514_, v___x_529_);
v___x_554_ = l_IO_Promise_result_x21___redArg(v___x_551_);
lean_dec(v___x_551_);
if (v_isShared_543_ == 0)
{
lean_ctor_set(v___x_542_, 0, v___x_554_);
v___x_556_ = v___x_542_;
goto v_reusejp_555_;
}
else
{
lean_object* v_reuseFailAlloc_557_; 
v_reuseFailAlloc_557_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_557_, 0, v___x_554_);
v___x_556_ = v_reuseFailAlloc_557_;
goto v_reusejp_555_;
}
v_reusejp_555_:
{
return v___x_556_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0___redArg___boxed(lean_object* v_recvChan_564_, lean_object* v_expect_565_, lean_object* v_prio_566_, lean_object* v_b_567_, lean_object* v_a_568_){
_start:
{
lean_object* v_res_569_; 
v_res_569_ = l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0___redArg(v_recvChan_564_, v_expect_565_, v_prio_566_, v_b_567_);
return v_res_569_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_recvJoined___lam__1(lean_object* v_recvChan_570_, lean_object* v_expect_571_, lean_object* v___f_572_, lean_object* v_x_573_){
_start:
{
if (lean_ptr_tag(v_x_573_) == 0)
{
lean_object* v___x_575_; 
lean_dec_ref(v___f_572_);
lean_dec(v_expect_571_);
lean_dec_ref(v_recvChan_570_);
v___x_575_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_575_, 0, v_x_573_);
return v___x_575_;
}
else
{
lean_object* v_a_576_; 
v_a_576_ = lean_ctor_get(v_x_573_, 0);
if (!lean_is_scalar(v_a_576_))
{
lean_object* v_val_578_; lean_object* v___x_579_; uint8_t v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; 
lean_inc_ref(v_a_576_);
lean_dec_ref_known(v_x_573_, 1);
v_val_578_ = lean_ctor_get(v_a_576_, 0);
lean_inc(v_val_578_);
lean_dec_ref_known(v_a_576_, 1);
v___x_579_ = lean_unsigned_to_nat(0u);
v___x_580_ = 0;
v___x_581_ = l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0___redArg(v_recvChan_570_, v_expect_571_, v___x_579_, v_val_578_);
v___x_582_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_579_, v___x_580_, v___x_581_, v___f_572_);
return v___x_582_;
}
else
{
lean_object* v___x_577_; 
lean_dec_ref(v___f_572_);
lean_dec(v_expect_571_);
lean_dec_ref(v_recvChan_570_);
v___x_577_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_577_, 0, v_x_573_);
return v___x_577_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_recvJoined___lam__1___boxed(lean_object* v_recvChan_583_, lean_object* v_expect_584_, lean_object* v___f_585_, lean_object* v_x_586_, lean_object* v___y_587_){
_start:
{
lean_object* v_res_588_; 
v_res_588_ = l_Std_Http_Internal_Mock_recvJoined___lam__1(v_recvChan_583_, v_expect_584_, v___f_585_, v_x_586_);
return v_res_588_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Http_Internal_Mock_recvJoined___lam__2(lean_object* v_a_589_){
_start:
{
uint8_t v_tag_590_; 
v_tag_590_ = 1;
struct lean_results_1 _res = {v_a_589_, v_tag_590_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_recvJoined___lam__2___boxed(lean_object* v_a_591_){
_start:
{
lean_object* v_res_592_; 
{
struct lean_results_1 _res = l_Std_Http_Internal_Mock_recvJoined___lam__2(v_a_591_);
v_res_592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_592_, 0, _res.v0);
}
return v_res_592_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_recvJoined___lam__3(lean_object* v___f_593_, lean_object* v___f_594_, lean_object* v_x_595_){
_start:
{
if (lean_ptr_tag(v_x_595_) == 0)
{
lean_object* v_a_597_; lean_object* v___x_599_; uint8_t v_isShared_600_; uint8_t v_isSharedCheck_605_; 
lean_dec_ref(v___f_594_);
lean_dec_ref(v___f_593_);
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
lean_object* v_a_606_; lean_object* v___x_607_; uint8_t v___x_608_; uint8_t v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; 
v_a_606_ = lean_ctor_get(v_x_595_, 0);
lean_inc(v_a_606_);
lean_dec_ref_known(v_x_595_, 1);
v___x_607_ = lean_unsigned_to_nat(0u);
v___x_608_ = 0;
v___x_609_ = 1;
v___x_610_ = lean_task_map(v___f_593_, v_a_606_, v___x_607_, v___x_609_);
v___x_611_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_611_, 0, v___x_610_);
v___x_612_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_607_, v___x_608_, v___x_611_, v___f_594_);
return v___x_612_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_recvJoined___lam__3___boxed(lean_object* v___f_613_, lean_object* v___f_614_, lean_object* v_x_615_, lean_object* v___y_616_){
_start:
{
lean_object* v_res_617_; 
v_res_617_ = l_Std_Http_Internal_Mock_recvJoined___lam__3(v___f_613_, v___f_614_, v_x_615_);
return v_res_617_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_recvJoined(lean_object* v_recvChan_620_, lean_object* v_expect_621_){
_start:
{
lean_object* v___f_623_; lean_object* v___f_624_; lean_object* v___f_625_; lean_object* v___f_626_; lean_object* v___x_627_; uint8_t v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; 
v___f_623_ = ((lean_object*)(l_Std_Http_Internal_Mock_recvJoined___closed__0));
lean_inc_ref(v_recvChan_620_);
v___f_624_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Mock_recvJoined___lam__1___boxed), 5, 3);
lean_closure_set(v___f_624_, 0, v_recvChan_620_);
lean_closure_set(v___f_624_, 1, v_expect_621_);
lean_closure_set(v___f_624_, 2, v___f_623_);
v___f_625_ = ((lean_object*)(l_Std_Http_Internal_Mock_recvJoined___closed__1));
v___f_626_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Mock_recvJoined___lam__3___boxed), 4, 2);
lean_closure_set(v___f_626_, 0, v___f_625_);
lean_closure_set(v___f_626_, 1, v___f_624_);
v___x_627_ = lean_unsigned_to_nat(0u);
v___x_628_ = 0;
v___x_629_ = l_Std_CloseableChannel_recv___redArg(v_recvChan_620_);
v___x_630_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_630_, 0, v___x_629_);
v___x_631_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_631_, 0, v___x_630_);
v___x_632_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_627_, v___x_628_, v___x_631_, v___f_626_);
return v___x_632_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_recvJoined___boxed(lean_object* v_recvChan_633_, lean_object* v_expect_634_, lean_object* v_a_635_){
_start:
{
lean_object* v_res_636_; 
v_res_636_ = l_Std_Http_Internal_Mock_recvJoined(v_recvChan_633_, v_expect_634_);
return v_res_636_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0(lean_object* v_recvChan_637_, lean_object* v_expect_638_, lean_object* v_prio_639_, lean_object* v_c_640_, lean_object* v_b_641_){
_start:
{
lean_object* v___x_643_; 
v___x_643_ = l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0___redArg(v_recvChan_637_, v_expect_638_, v_prio_639_, v_b_641_);
return v___x_643_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0___boxed(lean_object* v_recvChan_644_, lean_object* v_expect_645_, lean_object* v_prio_646_, lean_object* v_c_647_, lean_object* v_b_648_, lean_object* v_a_649_){
_start:
{
lean_object* v_res_650_; 
v_res_650_ = l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_recvJoined_spec__0(v_recvChan_644_, v_expect_645_, v_prio_646_, v_c_647_, v_b_648_);
return v_res_650_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Http_Internal_Mock_send___lam__0(lean_object* v___y_653_){
_start:
{
lean_object* v___y_655_; 
if (lean_ptr_tag(v___y_653_) == 0)
{
lean_object* v_a_658_; uint8_t v___x_659_; 
v_a_658_ = lean_ctor_get(v___y_653_, 0);
v___x_659_ = lean_unbox(v_a_658_);
if (v___x_659_ == 0)
{
lean_object* v___x_660_; 
v___x_660_ = ((lean_object*)(l_Std_Http_Internal_Mock_send___lam__0___closed__0));
v___y_655_ = v___x_660_;
goto v___jp_654_;
}
else
{
lean_object* v___x_661_; 
v___x_661_ = ((lean_object*)(l_Std_Http_Internal_Mock_send___lam__0___closed__1));
v___y_655_ = v___x_661_;
goto v___jp_654_;
}
}
else
{
lean_object* v_a_662_; uint8_t v_tag_663_; 
v_a_662_ = lean_ctor_get(v___y_653_, 0);
v_tag_663_ = 1;
lean_inc(v_a_662_);
struct lean_results_1 _res = {v_a_662_, v_tag_663_};
return _res;
}
v___jp_654_:
{
lean_object* v___x_656_; uint8_t v_tag_657_; 
lean_inc_ref(v___y_655_);
v___x_656_ = lean_mk_io_user_error(v___y_655_);
v_tag_657_ = 0;
struct lean_results_1 _res = {v___x_656_, v_tag_657_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_send___lam__0___boxed(lean_object* v___y_664_){
_start:
{
lean_object* v_res_665_; 
{
struct lean_results_1 _res = l_Std_Http_Internal_Mock_send___lam__0(v___y_664_);
v_res_665_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_665_, 0, _res.v0);
}
lean_dec_ref(v___y_664_);
return v_res_665_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_send___lam__1(lean_object* v___f_666_, lean_object* v_x_667_){
_start:
{
if (lean_ptr_tag(v_x_667_) == 0)
{
lean_object* v_a_669_; lean_object* v___x_671_; uint8_t v_isShared_672_; uint8_t v_isSharedCheck_677_; 
lean_dec_ref(v___f_666_);
v_a_669_ = lean_ctor_get(v_x_667_, 0);
v_isSharedCheck_677_ = !lean_is_exclusive(v_x_667_);
if (v_isSharedCheck_677_ == 0)
{
v___x_671_ = v_x_667_;
v_isShared_672_ = v_isSharedCheck_677_;
goto v_resetjp_670_;
}
else
{
lean_inc(v_a_669_);
lean_dec(v_x_667_);
v___x_671_ = lean_box(0);
v_isShared_672_ = v_isSharedCheck_677_;
goto v_resetjp_670_;
}
v_resetjp_670_:
{
lean_object* v___x_674_; 
if (v_isShared_672_ == 0)
{
v___x_674_ = v___x_671_;
goto v_reusejp_673_;
}
else
{
lean_object* v_reuseFailAlloc_676_; 
v_reuseFailAlloc_676_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_676_, 0, v_a_669_);
v___x_674_ = v_reuseFailAlloc_676_;
goto v_reusejp_673_;
}
v_reusejp_673_:
{
lean_object* v___x_675_; 
v___x_675_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_675_, 0, v___x_674_);
return v___x_675_;
}
}
}
else
{
lean_object* v_a_678_; lean_object* v___x_679_; uint8_t v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; 
v_a_678_ = lean_ctor_get(v_x_667_, 0);
lean_inc(v_a_678_);
lean_dec_ref_known(v_x_667_, 1);
v___x_679_ = lean_unsigned_to_nat(0u);
v___x_680_ = 0;
v___x_681_ = lean_task_map(v___f_666_, v_a_678_, v___x_679_, v___x_680_);
v___x_682_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_682_, 0, v___x_681_);
return v___x_682_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_send___lam__1___boxed(lean_object* v___f_683_, lean_object* v_x_684_, lean_object* v___y_685_){
_start:
{
lean_object* v_res_686_; 
v_res_686_ = l_Std_Http_Internal_Mock_send___lam__1(v___f_683_, v_x_684_);
return v_res_686_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_send(lean_object* v_sendChan_690_, lean_object* v_data_691_){
_start:
{
lean_object* v___f_693_; lean_object* v___x_694_; uint8_t v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; 
v___f_693_ = ((lean_object*)(l_Std_Http_Internal_Mock_send___closed__1));
v___x_694_ = lean_unsigned_to_nat(0u);
v___x_695_ = 0;
v___x_696_ = l_Std_CloseableChannel_send___redArg(v_sendChan_690_, v_data_691_);
v___x_697_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_697_, 0, v___x_696_);
v___x_698_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_698_, 0, v___x_697_);
v___x_699_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_694_, v___x_695_, v___x_698_, v___f_693_);
return v___x_699_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_send___boxed(lean_object* v_sendChan_700_, lean_object* v_data_701_, lean_object* v_a_702_){
_start:
{
lean_object* v_res_703_; 
v_res_703_ = l_Std_Http_Internal_Mock_send(v_sendChan_700_, v_data_701_);
return v_res_703_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_sendAll___lam__0(lean_object* v_x_704_){
_start:
{
if (lean_ptr_tag(v_x_704_) == 0)
{
lean_object* v___x_706_; 
v___x_706_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_706_, 0, v_x_704_);
return v___x_706_;
}
else
{
lean_object* v___x_707_; 
lean_dec_ref_known(v_x_704_, 1);
v___x_707_ = ((lean_object*)(l_Std_Http_instTransportClient___lam__4___closed__2));
return v___x_707_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_sendAll___lam__0___boxed(lean_object* v_x_708_, lean_object* v___y_709_){
_start:
{
lean_object* v_res_710_; 
v_res_710_ = l_Std_Http_Internal_Mock_sendAll___lam__0(v_x_708_);
return v_res_710_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_sendAll_spec__0___lam__0(lean_object* v___x_711_, lean_object* v_x_712_){
_start:
{
if (lean_ptr_tag(v_x_712_) == 0)
{
lean_object* v_a_714_; lean_object* v___x_716_; uint8_t v_isShared_717_; uint8_t v_isSharedCheck_722_; 
v_a_714_ = lean_ctor_get(v_x_712_, 0);
v_isSharedCheck_722_ = !lean_is_exclusive(v_x_712_);
if (v_isSharedCheck_722_ == 0)
{
v___x_716_ = v_x_712_;
v_isShared_717_ = v_isSharedCheck_722_;
goto v_resetjp_715_;
}
else
{
lean_inc(v_a_714_);
lean_dec(v_x_712_);
v___x_716_ = lean_box(0);
v_isShared_717_ = v_isSharedCheck_722_;
goto v_resetjp_715_;
}
v_resetjp_715_:
{
lean_object* v___x_719_; 
if (v_isShared_717_ == 0)
{
v___x_719_ = v___x_716_;
goto v_reusejp_718_;
}
else
{
lean_object* v_reuseFailAlloc_721_; 
v_reuseFailAlloc_721_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_721_, 0, v_a_714_);
v___x_719_ = v_reuseFailAlloc_721_;
goto v_reusejp_718_;
}
v_reusejp_718_:
{
lean_object* v___x_720_; 
v___x_720_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_720_, 0, v___x_719_);
return v___x_720_;
}
}
}
else
{
lean_object* v___x_724_; uint8_t v_isShared_725_; uint8_t v_isSharedCheck_731_; 
v_isSharedCheck_731_ = !lean_is_exclusive(v_x_712_);
if (v_isSharedCheck_731_ == 0)
{
lean_object* v_unused_732_; 
v_unused_732_ = lean_ctor_get(v_x_712_, 0);
lean_dec(v_unused_732_);
v___x_724_ = v_x_712_;
v_isShared_725_ = v_isSharedCheck_731_;
goto v_resetjp_723_;
}
else
{
lean_dec(v_x_712_);
v___x_724_ = lean_box(0);
v_isShared_725_ = v_isSharedCheck_731_;
goto v_resetjp_723_;
}
v_resetjp_723_:
{
lean_object* v___x_726_; lean_object* v___x_728_; 
v___x_726_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_726_, 0, v___x_711_);
if (v_isShared_725_ == 0)
{
lean_ctor_set(v___x_724_, 0, v___x_726_);
v___x_728_ = v___x_724_;
goto v_reusejp_727_;
}
else
{
lean_object* v_reuseFailAlloc_730_; 
v_reuseFailAlloc_730_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_730_, 0, v___x_726_);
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
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_sendAll_spec__0___lam__0___boxed(lean_object* v___x_733_, lean_object* v_x_734_, lean_object* v___y_735_){
_start:
{
lean_object* v_res_736_; 
v_res_736_ = l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_sendAll_spec__0___lam__0(v___x_733_, v_x_734_);
return v_res_736_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_sendAll_spec__0_spec__0___boxed(lean_object* v_data_739_, lean_object* v_sendChan_740_, lean_object* v_prio_741_, lean_object* v_promise_742_, lean_object* v_c_743_, lean_object* v_r_744_, lean_object* v_a_745_){
_start:
{
lean_object* v_res_746_; 
v_res_746_ = l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_sendAll_spec__0_spec__0(v_data_739_, v_sendChan_740_, v_prio_741_, v_promise_742_, v_c_743_, v_r_744_);
return v_res_746_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_sendAll_spec__0_spec__0(lean_object* v_data_747_, lean_object* v_sendChan_748_, lean_object* v_prio_749_, lean_object* v_promise_750_, lean_object* v_c_751_, lean_object* v_r_752_){
_start:
{
if (lean_ptr_tag(v_r_752_) == 0)
{
lean_object* v_a_754_; lean_object* v___x_756_; uint8_t v_isShared_757_; uint8_t v_isSharedCheck_762_; 
lean_dec(v_c_751_);
lean_dec(v_prio_749_);
lean_dec_ref(v_sendChan_748_);
lean_dec_ref(v_data_747_);
v_a_754_ = lean_ctor_get(v_r_752_, 0);
v_isSharedCheck_762_ = !lean_is_exclusive(v_r_752_);
if (v_isSharedCheck_762_ == 0)
{
v___x_756_ = v_r_752_;
v_isShared_757_ = v_isSharedCheck_762_;
goto v_resetjp_755_;
}
else
{
lean_inc(v_a_754_);
lean_dec(v_r_752_);
v___x_756_ = lean_box(0);
v_isShared_757_ = v_isSharedCheck_762_;
goto v_resetjp_755_;
}
v_resetjp_755_:
{
lean_object* v___x_759_; 
if (v_isShared_757_ == 0)
{
v___x_759_ = v___x_756_;
goto v_reusejp_758_;
}
else
{
lean_object* v_reuseFailAlloc_761_; 
v_reuseFailAlloc_761_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_761_, 0, v_a_754_);
v___x_759_ = v_reuseFailAlloc_761_;
goto v_reusejp_758_;
}
v_reusejp_758_:
{
lean_object* v___x_760_; 
v___x_760_ = lean_io_promise_resolve(v___x_759_, v_promise_750_);
lean_dec(v_promise_750_);
return v___x_760_;
}
}
}
else
{
lean_object* v_a_763_; lean_object* v___x_765_; uint8_t v_isShared_766_; uint8_t v_isSharedCheck_795_; 
v_a_763_ = lean_ctor_get(v_r_752_, 0);
v_isSharedCheck_795_ = !lean_is_exclusive(v_r_752_);
if (v_isSharedCheck_795_ == 0)
{
v___x_765_ = v_r_752_;
v_isShared_766_ = v_isSharedCheck_795_;
goto v_resetjp_764_;
}
else
{
lean_inc(v_a_763_);
lean_dec(v_r_752_);
v___x_765_ = lean_box(0);
v_isShared_766_ = v_isSharedCheck_795_;
goto v_resetjp_764_;
}
v_resetjp_764_:
{
if (lean_obj_tag(v_a_763_) == 0)
{
lean_object* v_a_767_; lean_object* v___x_769_; 
lean_dec(v_c_751_);
lean_dec(v_prio_749_);
lean_dec_ref(v_sendChan_748_);
lean_dec_ref(v_data_747_);
v_a_767_ = lean_ctor_get(v_a_763_, 0);
lean_inc(v_a_767_);
lean_dec_ref_known(v_a_763_, 1);
if (v_isShared_766_ == 0)
{
lean_ctor_set(v___x_765_, 0, v_a_767_);
v___x_769_ = v___x_765_;
goto v_reusejp_768_;
}
else
{
lean_object* v_reuseFailAlloc_771_; 
v_reuseFailAlloc_771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_771_, 0, v_a_767_);
v___x_769_ = v_reuseFailAlloc_771_;
goto v_reusejp_768_;
}
v_reusejp_768_:
{
lean_object* v___x_770_; 
v___x_770_ = lean_io_promise_resolve(v___x_769_, v_promise_750_);
lean_dec(v_promise_750_);
return v___x_770_;
}
}
else
{
lean_object* v_a_772_; lean_object* v___x_773_; uint8_t v___x_774_; 
v_a_772_ = lean_ctor_get(v_a_763_, 0);
lean_inc(v_a_772_);
lean_dec_ref_known(v_a_763_, 1);
v___x_773_ = lean_array_get_size(v_data_747_);
v___x_774_ = lean_nat_dec_lt(v_c_751_, v___x_773_);
if (v___x_774_ == 0)
{
lean_object* v___x_776_; 
lean_dec(v_c_751_);
lean_dec(v_prio_749_);
lean_dec_ref(v_sendChan_748_);
lean_dec_ref(v_data_747_);
if (v_isShared_766_ == 0)
{
lean_ctor_set(v___x_765_, 0, v_a_772_);
v___x_776_ = v___x_765_;
goto v_reusejp_775_;
}
else
{
lean_object* v_reuseFailAlloc_778_; 
v_reuseFailAlloc_778_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_778_, 0, v_a_772_);
v___x_776_ = v_reuseFailAlloc_778_;
goto v_reusejp_775_;
}
v_reusejp_775_:
{
lean_object* v___x_777_; 
v___x_777_ = lean_io_promise_resolve(v___x_776_, v_promise_750_);
lean_dec(v_promise_750_);
return v___x_777_;
}
}
else
{
lean_object* v___f_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; uint8_t v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; 
lean_dec(v_a_772_);
lean_del_object(v___x_765_);
v___f_779_ = ((lean_object*)(l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_sendAll_spec__0_spec__0___closed__0));
v___x_780_ = lean_array_fget_borrowed(v_data_747_, v_c_751_);
v___x_781_ = lean_unsigned_to_nat(1u);
v___x_782_ = lean_nat_add(v_c_751_, v___x_781_);
lean_dec(v_c_751_);
v___x_783_ = lean_unsigned_to_nat(0u);
v___x_784_ = 0;
lean_inc(v___x_780_);
lean_inc_ref(v_sendChan_748_);
v___x_785_ = l_Std_Http_Internal_Mock_send(v_sendChan_748_, v___x_780_);
v___x_786_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_783_, v___x_784_, v___x_785_, v___f_779_);
if (lean_ptr_tag(v___x_786_) == 0)
{
lean_object* v_a_787_; 
v_a_787_ = lean_ctor_get(v___x_786_, 0);
lean_inc(v_a_787_);
lean_dec_ref_known(v___x_786_, 1);
v_c_751_ = v___x_782_;
v_r_752_ = v_a_787_;
goto _start;
}
else
{
lean_object* v_a_789_; uint8_t v___x_790_; 
v_a_789_ = lean_ctor_get(v___x_786_, 0);
lean_inc_ref(v_a_789_);
lean_dec_ref_known(v___x_786_, 1);
v___x_790_ = lean_io_get_task_state(v_a_789_);
if (v___x_790_ == 2)
{
lean_object* v___x_791_; 
v___x_791_ = lean_task_get_own(v_a_789_);
v_c_751_ = v___x_782_;
v_r_752_ = v___x_791_;
goto _start;
}
else
{
lean_object* v___x_793_; lean_object* v___x_794_; 
lean_inc(v_prio_749_);
v___x_793_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_sendAll_spec__0_spec__0___boxed), 7, 5);
lean_closure_set(v___x_793_, 0, v_data_747_);
lean_closure_set(v___x_793_, 1, v_sendChan_748_);
lean_closure_set(v___x_793_, 2, v_prio_749_);
lean_closure_set(v___x_793_, 3, v_promise_750_);
lean_closure_set(v___x_793_, 4, v___x_782_);
v___x_794_ = l_BaseIO_chainTask___redArg(v_a_789_, v___x_793_, v_prio_749_, v___x_784_);
return v___x_794_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_sendAll_spec__0(lean_object* v_data_796_, lean_object* v_sendChan_797_, lean_object* v_prio_798_, lean_object* v_c_799_, lean_object* v_b_800_){
_start:
{
lean_object* v_b_803_; lean_object* v_e_807_; lean_object* v___x_810_; uint8_t v___x_811_; 
v___x_810_ = lean_array_get_size(v_data_796_);
v___x_811_ = lean_nat_dec_lt(v_c_799_, v___x_810_);
if (v___x_811_ == 0)
{
lean_object* v___x_812_; lean_object* v___x_813_; 
lean_dec(v_c_799_);
lean_dec(v_prio_798_);
lean_dec_ref(v_sendChan_797_);
lean_dec_ref(v_data_796_);
v___x_812_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_812_, 0, v_b_800_);
v___x_813_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_813_, 0, v___x_812_);
return v___x_813_;
}
else
{
lean_object* v___f_814_; lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; uint8_t v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; 
v___f_814_ = ((lean_object*)(l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_sendAll_spec__0_spec__0___closed__0));
v___x_815_ = lean_array_fget_borrowed(v_data_796_, v_c_799_);
v___x_816_ = lean_unsigned_to_nat(1u);
v___x_817_ = lean_nat_add(v_c_799_, v___x_816_);
lean_dec(v_c_799_);
v___x_818_ = lean_unsigned_to_nat(0u);
v___x_819_ = 0;
lean_inc(v___x_815_);
lean_inc_ref(v_sendChan_797_);
v___x_820_ = l_Std_Http_Internal_Mock_send(v_sendChan_797_, v___x_815_);
v___x_821_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_818_, v___x_819_, v___x_820_, v___f_814_);
if (lean_ptr_tag(v___x_821_) == 0)
{
lean_object* v_a_822_; 
v_a_822_ = lean_ctor_get(v___x_821_, 0);
lean_inc(v_a_822_);
lean_dec_ref_known(v___x_821_, 1);
if (lean_obj_tag(v_a_822_) == 0)
{
lean_object* v_a_823_; 
lean_dec(v___x_817_);
lean_dec(v_prio_798_);
lean_dec_ref(v_sendChan_797_);
lean_dec_ref(v_data_796_);
v_a_823_ = lean_ctor_get(v_a_822_, 0);
lean_inc(v_a_823_);
lean_dec_ref_known(v_a_822_, 1);
v_e_807_ = v_a_823_;
goto v___jp_806_;
}
else
{
lean_object* v_a_824_; 
v_a_824_ = lean_ctor_get(v_a_822_, 0);
lean_inc(v_a_824_);
lean_dec_ref_known(v_a_822_, 1);
if (lean_obj_tag(v_a_824_) == 0)
{
lean_object* v_a_825_; 
lean_dec(v___x_817_);
lean_dec(v_prio_798_);
lean_dec_ref(v_sendChan_797_);
lean_dec_ref(v_data_796_);
v_a_825_ = lean_ctor_get(v_a_824_, 0);
lean_inc(v_a_825_);
lean_dec_ref_known(v_a_824_, 1);
v_b_803_ = v_a_825_;
goto v___jp_802_;
}
else
{
lean_object* v_a_826_; 
v_a_826_ = lean_ctor_get(v_a_824_, 0);
lean_inc(v_a_826_);
lean_dec_ref_known(v_a_824_, 1);
v_c_799_ = v___x_817_;
v_b_800_ = v_a_826_;
goto _start;
}
}
}
else
{
lean_object* v_a_828_; lean_object* v___x_830_; uint8_t v_isShared_831_; uint8_t v_isSharedCheck_846_; 
v_a_828_ = lean_ctor_get(v___x_821_, 0);
v_isSharedCheck_846_ = !lean_is_exclusive(v___x_821_);
if (v_isSharedCheck_846_ == 0)
{
v___x_830_ = v___x_821_;
v_isShared_831_ = v_isSharedCheck_846_;
goto v_resetjp_829_;
}
else
{
lean_inc(v_a_828_);
lean_dec(v___x_821_);
v___x_830_ = lean_box(0);
v_isShared_831_ = v_isSharedCheck_846_;
goto v_resetjp_829_;
}
v_resetjp_829_:
{
uint8_t v___x_832_; 
v___x_832_ = lean_io_get_task_state(v_a_828_);
if (v___x_832_ == 2)
{
lean_object* v___x_833_; 
lean_del_object(v___x_830_);
v___x_833_ = lean_task_get_own(v_a_828_);
if (lean_obj_tag(v___x_833_) == 0)
{
lean_object* v_a_834_; 
lean_dec(v___x_817_);
lean_dec(v_prio_798_);
lean_dec_ref(v_sendChan_797_);
lean_dec_ref(v_data_796_);
v_a_834_ = lean_ctor_get(v___x_833_, 0);
lean_inc(v_a_834_);
lean_dec_ref_known(v___x_833_, 1);
v_e_807_ = v_a_834_;
goto v___jp_806_;
}
else
{
lean_object* v_a_835_; 
v_a_835_ = lean_ctor_get(v___x_833_, 0);
lean_inc(v_a_835_);
lean_dec_ref_known(v___x_833_, 1);
if (lean_obj_tag(v_a_835_) == 0)
{
lean_object* v_a_836_; 
lean_dec(v___x_817_);
lean_dec(v_prio_798_);
lean_dec_ref(v_sendChan_797_);
lean_dec_ref(v_data_796_);
v_a_836_ = lean_ctor_get(v_a_835_, 0);
lean_inc(v_a_836_);
lean_dec_ref_known(v_a_835_, 1);
v_b_803_ = v_a_836_;
goto v___jp_802_;
}
else
{
lean_object* v_a_837_; 
v_a_837_ = lean_ctor_get(v_a_835_, 0);
lean_inc(v_a_837_);
lean_dec_ref_known(v_a_835_, 1);
v_c_799_ = v___x_817_;
v_b_800_ = v_a_837_;
goto _start;
}
}
}
else
{
lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_844_; 
v___x_839_ = lean_io_promise_new();
lean_inc(v___x_839_);
lean_inc(v_prio_798_);
v___x_840_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_forInCursorAsync___at___00Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_sendAll_spec__0_spec__0___boxed), 7, 5);
lean_closure_set(v___x_840_, 0, v_data_796_);
lean_closure_set(v___x_840_, 1, v_sendChan_797_);
lean_closure_set(v___x_840_, 2, v_prio_798_);
lean_closure_set(v___x_840_, 3, v___x_839_);
lean_closure_set(v___x_840_, 4, v___x_817_);
v___x_841_ = l_BaseIO_chainTask___redArg(v_a_828_, v___x_840_, v_prio_798_, v___x_819_);
v___x_842_ = l_IO_Promise_result_x21___redArg(v___x_839_);
lean_dec(v___x_839_);
if (v_isShared_831_ == 0)
{
lean_ctor_set(v___x_830_, 0, v___x_842_);
v___x_844_ = v___x_830_;
goto v_reusejp_843_;
}
else
{
lean_object* v_reuseFailAlloc_845_; 
v_reuseFailAlloc_845_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_845_, 0, v___x_842_);
v___x_844_ = v_reuseFailAlloc_845_;
goto v_reusejp_843_;
}
v_reusejp_843_:
{
return v___x_844_;
}
}
}
}
}
v___jp_802_:
{
lean_object* v___x_804_; lean_object* v___x_805_; 
v___x_804_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_804_, 0, v_b_803_);
v___x_805_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_805_, 0, v___x_804_);
return v___x_805_;
}
v___jp_806_:
{
lean_object* v___x_808_; lean_object* v___x_809_; 
v___x_808_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_808_, 0, v_e_807_);
v___x_809_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_809_, 0, v___x_808_);
return v___x_809_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_sendAll_spec__0___boxed(lean_object* v_data_847_, lean_object* v_sendChan_848_, lean_object* v_prio_849_, lean_object* v_c_850_, lean_object* v_b_851_, lean_object* v_a_852_){
_start:
{
lean_object* v_res_853_; 
v_res_853_ = l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_sendAll_spec__0(v_data_847_, v_sendChan_848_, v_prio_849_, v_c_850_, v_b_851_);
return v_res_853_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_sendAll(lean_object* v_sendChan_855_, lean_object* v_data_856_){
_start:
{
lean_object* v___f_858_; lean_object* v___x_859_; lean_object* v___x_860_; uint8_t v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; 
v___f_858_ = ((lean_object*)(l_Std_Http_Internal_Mock_sendAll___closed__0));
v___x_859_ = lean_box(0);
v___x_860_ = lean_unsigned_to_nat(0u);
v___x_861_ = 0;
v___x_862_ = l_Std_Async_EAsync_forInCursorSync___at___00Std_Http_Internal_Mock_sendAll_spec__0(v_data_856_, v_sendChan_855_, v___x_860_, v___x_860_, v___x_859_);
v___x_863_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_860_, v___x_861_, v___x_862_, v___f_858_);
return v___x_863_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_sendAll___boxed(lean_object* v_sendChan_864_, lean_object* v_data_865_, lean_object* v_a_866_){
_start:
{
lean_object* v_res_867_; 
v_res_867_ = l_Std_Http_Internal_Mock_sendAll(v_sendChan_864_, v_data_865_);
return v_res_867_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_recvSelector(lean_object* v_recvChan_868_){
_start:
{
lean_object* v___x_869_; 
v___x_869_ = l_Std_CloseableChannel_recvSelector___redArg(v_recvChan_868_);
return v___x_869_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Client_getRecvChan(lean_object* v_client_870_){
_start:
{
lean_object* v_serverToClient_871_; 
v_serverToClient_871_ = lean_ctor_get(v_client_870_, 1);
lean_inc_ref(v_serverToClient_871_);
return v_serverToClient_871_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Client_getRecvChan___boxed(lean_object* v_client_872_){
_start:
{
lean_object* v_res_873_; 
v_res_873_ = l_Std_Http_Internal_Mock_Client_getRecvChan(v_client_872_);
lean_dec_ref(v_client_872_);
return v_res_873_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Client_getSendChan(lean_object* v_client_874_){
_start:
{
lean_object* v_clientToServer_875_; 
v_clientToServer_875_ = lean_ctor_get(v_client_874_, 0);
lean_inc_ref(v_clientToServer_875_);
return v_clientToServer_875_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Client_getSendChan___boxed(lean_object* v_client_876_){
_start:
{
lean_object* v_res_877_; 
v_res_877_ = l_Std_Http_Internal_Mock_Client_getSendChan(v_client_876_);
lean_dec_ref(v_client_876_);
return v_res_877_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Client_send(lean_object* v_client_878_, lean_object* v_data_879_){
_start:
{
lean_object* v_clientToServer_881_; lean_object* v___x_882_; 
v_clientToServer_881_ = lean_ctor_get(v_client_878_, 0);
lean_inc_ref(v_clientToServer_881_);
lean_dec_ref(v_client_878_);
v___x_882_ = l_Std_Http_Internal_Mock_send(v_clientToServer_881_, v_data_879_);
return v___x_882_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Client_send___boxed(lean_object* v_client_883_, lean_object* v_data_884_, lean_object* v_a_885_){
_start:
{
lean_object* v_res_886_; 
v_res_886_ = l_Std_Http_Internal_Mock_Client_send(v_client_883_, v_data_884_);
return v_res_886_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Client_recv_x3f(lean_object* v_client_887_, lean_object* v_expect_888_){
_start:
{
lean_object* v_serverToClient_890_; lean_object* v___x_891_; 
v_serverToClient_890_ = lean_ctor_get(v_client_887_, 1);
lean_inc_ref(v_serverToClient_890_);
lean_dec_ref(v_client_887_);
v___x_891_ = l_Std_Http_Internal_Mock_recvJoined(v_serverToClient_890_, v_expect_888_);
return v___x_891_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Client_recv_x3f___boxed(lean_object* v_client_892_, lean_object* v_expect_893_, lean_object* v_a_894_){
_start:
{
lean_object* v_res_895_; 
v_res_895_ = l_Std_Http_Internal_Mock_Client_recv_x3f(v_client_892_, v_expect_893_);
return v_res_895_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_Internal_Mock_Client_tryRecv_x3f_spec__0___redArg(lean_object* v___x_896_, lean_object* v_a_897_){
_start:
{
lean_object* v___x_899_; 
lean_inc_ref(v___x_896_);
v___x_899_ = l_Std_CloseableChannel_tryRecv___redArg(v___x_896_);
if (!lean_is_scalar(v___x_899_))
{
lean_object* v_val_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; uint8_t v___x_904_; lean_object* v___x_905_; 
v_val_900_ = lean_ctor_get(v___x_899_, 0);
lean_inc(v_val_900_);
lean_dec_ref_known(v___x_899_, 1);
v___x_901_ = lean_unsigned_to_nat(0u);
v___x_902_ = lean_byte_array_size(v_a_897_);
v___x_903_ = lean_byte_array_size(v_val_900_);
v___x_904_ = 0;
v___x_905_ = lean_byte_array_copy_slice(v_val_900_, v___x_901_, v_a_897_, v___x_902_, v___x_903_, v___x_904_);
lean_dec(v_val_900_);
v_a_897_ = v___x_905_;
goto _start;
}
else
{
lean_dec_ref(v___x_896_);
return v_a_897_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_Internal_Mock_Client_tryRecv_x3f_spec__0___redArg___boxed(lean_object* v___x_907_, lean_object* v_a_908_, lean_object* v___y_909_){
_start:
{
lean_object* v_res_910_; 
v_res_910_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_Internal_Mock_Client_tryRecv_x3f_spec__0___redArg(v___x_907_, v_a_908_);
return v_res_910_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Client_tryRecv_x3f___redArg(lean_object* v_client_911_){
_start:
{
lean_object* v_serverToClient_913_; lean_object* v___x_914_; 
v_serverToClient_913_ = lean_ctor_get(v_client_911_, 1);
lean_inc_ref_n(v_serverToClient_913_, 2);
lean_dec_ref(v_client_911_);
v___x_914_ = l_Std_CloseableChannel_tryRecv___redArg(v_serverToClient_913_);
if (!lean_is_scalar(v___x_914_))
{
lean_object* v_val_915_; lean_object* v___x_917_; uint8_t v_isShared_918_; uint8_t v_isSharedCheck_923_; 
v_val_915_ = lean_ctor_get(v___x_914_, 0);
v_isSharedCheck_923_ = !lean_is_exclusive(v___x_914_);
if (v_isSharedCheck_923_ == 0)
{
v___x_917_ = v___x_914_;
v_isShared_918_ = v_isSharedCheck_923_;
goto v_resetjp_916_;
}
else
{
lean_inc(v_val_915_);
lean_dec(v___x_914_);
v___x_917_ = lean_box(0);
v_isShared_918_ = v_isSharedCheck_923_;
goto v_resetjp_916_;
}
v_resetjp_916_:
{
lean_object* v___x_919_; lean_object* v___x_921_; 
v___x_919_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_Internal_Mock_Client_tryRecv_x3f_spec__0___redArg(v_serverToClient_913_, v_val_915_);
if (v_isShared_918_ == 0)
{
lean_ctor_set(v___x_917_, 0, v___x_919_);
v___x_921_ = v___x_917_;
goto v_reusejp_920_;
}
else
{
lean_object* v_reuseFailAlloc_922_; 
v_reuseFailAlloc_922_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_922_, 0, v___x_919_);
v___x_921_ = v_reuseFailAlloc_922_;
goto v_reusejp_920_;
}
v_reusejp_920_:
{
return v___x_921_;
}
}
}
else
{
lean_dec_ref(v_serverToClient_913_);
return v___x_914_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Client_tryRecv_x3f___redArg___boxed(lean_object* v_client_924_, lean_object* v_a_925_){
_start:
{
lean_object* v_res_926_; 
v_res_926_ = l_Std_Http_Internal_Mock_Client_tryRecv_x3f___redArg(v_client_924_);
return v_res_926_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Client_tryRecv_x3f(lean_object* v_client_927_, uint64_t v___expect_928_){
_start:
{
lean_object* v___x_930_; 
v___x_930_ = l_Std_Http_Internal_Mock_Client_tryRecv_x3f___redArg(v_client_927_);
return v___x_930_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Client_tryRecv_x3f___boxed(lean_object* v_client_931_, lean_object* v___expect_932_, lean_object* v_a_933_){
_start:
{
uint64_t v___expect_boxed_934_; lean_object* v_res_935_; 
v___expect_boxed_934_ = lean_unbox_uint64(v___expect_932_);
lean_dec_ref(v___expect_932_);
v_res_935_ = l_Std_Http_Internal_Mock_Client_tryRecv_x3f(v_client_931_, v___expect_boxed_934_);
return v_res_935_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_Internal_Mock_Client_tryRecv_x3f_spec__0(lean_object* v___x_936_, lean_object* v_inst_937_, lean_object* v_a_938_){
_start:
{
lean_object* v___x_940_; 
v___x_940_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_Internal_Mock_Client_tryRecv_x3f_spec__0___redArg(v___x_936_, v_a_938_);
return v___x_940_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_Internal_Mock_Client_tryRecv_x3f_spec__0___boxed(lean_object* v___x_941_, lean_object* v_inst_942_, lean_object* v_a_943_, lean_object* v___y_944_){
_start:
{
lean_object* v_res_945_; 
v_res_945_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_Internal_Mock_Client_tryRecv_x3f_spec__0(v___x_941_, v_inst_942_, v_a_943_);
return v_res_945_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Http_Internal_Mock_Client_close(lean_object* v_client_950_){
_start:
{
lean_object* v_clientToServer_952_; lean_object* v_serverToClient_953_; uint8_t v___x_966_; 
v_clientToServer_952_ = lean_ctor_get(v_client_950_, 0);
lean_inc_ref_n(v_clientToServer_952_, 2);
v_serverToClient_953_ = lean_ctor_get(v_client_950_, 1);
lean_inc_ref(v_serverToClient_953_);
lean_dec_ref(v_client_950_);
v___x_966_ = l_Std_CloseableChannel_isClosed___redArg(v_clientToServer_952_);
if (v___x_966_ == 0)
{
lean_object* v___y_967_; uint8_t v___y_968_; 
{
struct lean_results_1 _res = l_Std_CloseableChannel_close___redArg(v_clientToServer_952_);
v___y_967_ = _res.v0;
v___y_968_ = _res.v1;
}
if (v___y_968_ == 0)
{
lean_dec(v___y_967_);
goto v___jp_954_;
}
else
{
uint8_t v___x_969_; 
lean_dec_ref(v_serverToClient_953_);
v___x_969_ = lean_unbox(v___y_967_);
lean_dec(v___y_967_);
if (v___x_969_ == 0)
{
lean_object* v___x_970_; uint8_t v_tag_971_; 
v___x_970_ = ((lean_object*)(l_Std_Http_Internal_Mock_Client_close___closed__0));
v_tag_971_ = 1;
struct lean_results_1 _res = {v___x_970_, v_tag_971_};
return _res;
}
else
{
lean_object* v___x_972_; uint8_t v_tag_973_; 
v___x_972_ = ((lean_object*)(l_Std_Http_Internal_Mock_Client_close___closed__1));
v_tag_973_ = 1;
struct lean_results_1 _res = {v___x_972_, v_tag_973_};
return _res;
}
}
}
else
{
lean_dec_ref(v_clientToServer_952_);
goto v___jp_954_;
}
v___jp_954_:
{
uint8_t v___x_955_; 
lean_inc_ref(v_serverToClient_953_);
v___x_955_ = l_Std_CloseableChannel_isClosed___redArg(v_serverToClient_953_);
if (v___x_955_ == 0)
{
lean_object* v___y_956_; uint8_t v___y_957_; 
{
struct lean_results_1 _res = l_Std_CloseableChannel_close___redArg(v_serverToClient_953_);
v___y_956_ = _res.v0;
v___y_957_ = _res.v1;
}
if (v___y_957_ == 0)
{
uint8_t v_tag_958_; 
v_tag_958_ = 0;
struct lean_results_1 _res = {v___y_956_, v_tag_958_};
return _res;
}
else
{
uint8_t v___x_959_; 
v___x_959_ = lean_unbox(v___y_956_);
lean_dec(v___y_956_);
if (v___x_959_ == 0)
{
lean_object* v___x_960_; uint8_t v_tag_961_; 
v___x_960_ = ((lean_object*)(l_Std_Http_Internal_Mock_Client_close___closed__0));
v_tag_961_ = 1;
struct lean_results_1 _res = {v___x_960_, v_tag_961_};
return _res;
}
else
{
lean_object* v___x_962_; uint8_t v_tag_963_; 
v___x_962_ = ((lean_object*)(l_Std_Http_Internal_Mock_Client_close___closed__1));
v_tag_963_ = 1;
struct lean_results_1 _res = {v___x_962_, v_tag_963_};
return _res;
}
}
}
else
{
lean_object* v___x_964_; uint8_t v_tag_965_; 
lean_dec_ref(v_serverToClient_953_);
v___x_964_ = lean_box(0);
v_tag_965_ = 0;
struct lean_results_1 _res = {v___x_964_, v_tag_965_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Client_close___boxed(lean_object* v_client_974_, lean_object* v_a_975_){
_start:
{
lean_object* v_res_976_; 
{
struct lean_results_1 _res = l_Std_Http_Internal_Mock_Client_close(v_client_974_);
v_res_976_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_976_, 0, _res.v0);
}
return v_res_976_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Server_getRecvChan(lean_object* v_server_977_){
_start:
{
lean_object* v_clientToServer_978_; 
v_clientToServer_978_ = lean_ctor_get(v_server_977_, 0);
lean_inc_ref(v_clientToServer_978_);
return v_clientToServer_978_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Server_getRecvChan___boxed(lean_object* v_server_979_){
_start:
{
lean_object* v_res_980_; 
v_res_980_ = l_Std_Http_Internal_Mock_Server_getRecvChan(v_server_979_);
lean_dec_ref(v_server_979_);
return v_res_980_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Server_getSendChan(lean_object* v_server_981_){
_start:
{
lean_object* v_serverToClient_982_; 
v_serverToClient_982_ = lean_ctor_get(v_server_981_, 1);
lean_inc_ref(v_serverToClient_982_);
return v_serverToClient_982_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Server_getSendChan___boxed(lean_object* v_server_983_){
_start:
{
lean_object* v_res_984_; 
v_res_984_ = l_Std_Http_Internal_Mock_Server_getSendChan(v_server_983_);
lean_dec_ref(v_server_983_);
return v_res_984_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Server_send(lean_object* v_server_985_, lean_object* v_data_986_){
_start:
{
lean_object* v_serverToClient_988_; lean_object* v___x_989_; 
v_serverToClient_988_ = lean_ctor_get(v_server_985_, 1);
lean_inc_ref(v_serverToClient_988_);
lean_dec_ref(v_server_985_);
v___x_989_ = l_Std_Http_Internal_Mock_send(v_serverToClient_988_, v_data_986_);
return v___x_989_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Server_send___boxed(lean_object* v_server_990_, lean_object* v_data_991_, lean_object* v_a_992_){
_start:
{
lean_object* v_res_993_; 
v_res_993_ = l_Std_Http_Internal_Mock_Server_send(v_server_990_, v_data_991_);
return v_res_993_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Server_recv_x3f(lean_object* v_server_994_, lean_object* v_expect_995_){
_start:
{
lean_object* v_clientToServer_997_; lean_object* v___x_998_; 
v_clientToServer_997_ = lean_ctor_get(v_server_994_, 0);
lean_inc_ref(v_clientToServer_997_);
lean_dec_ref(v_server_994_);
v___x_998_ = l_Std_Http_Internal_Mock_recvJoined(v_clientToServer_997_, v_expect_995_);
return v___x_998_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Server_recv_x3f___boxed(lean_object* v_server_999_, lean_object* v_expect_1000_, lean_object* v_a_1001_){
_start:
{
lean_object* v_res_1002_; 
v_res_1002_ = l_Std_Http_Internal_Mock_Server_recv_x3f(v_server_999_, v_expect_1000_);
return v_res_1002_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Server_tryRecv_x3f___redArg(lean_object* v_server_1003_){
_start:
{
lean_object* v_clientToServer_1005_; lean_object* v___x_1006_; 
v_clientToServer_1005_ = lean_ctor_get(v_server_1003_, 0);
lean_inc_ref_n(v_clientToServer_1005_, 2);
lean_dec_ref(v_server_1003_);
v___x_1006_ = l_Std_CloseableChannel_tryRecv___redArg(v_clientToServer_1005_);
if (!lean_is_scalar(v___x_1006_))
{
lean_object* v_val_1007_; lean_object* v___x_1009_; uint8_t v_isShared_1010_; uint8_t v_isSharedCheck_1015_; 
v_val_1007_ = lean_ctor_get(v___x_1006_, 0);
v_isSharedCheck_1015_ = !lean_is_exclusive(v___x_1006_);
if (v_isSharedCheck_1015_ == 0)
{
v___x_1009_ = v___x_1006_;
v_isShared_1010_ = v_isSharedCheck_1015_;
goto v_resetjp_1008_;
}
else
{
lean_inc(v_val_1007_);
lean_dec(v___x_1006_);
v___x_1009_ = lean_box(0);
v_isShared_1010_ = v_isSharedCheck_1015_;
goto v_resetjp_1008_;
}
v_resetjp_1008_:
{
lean_object* v___x_1011_; lean_object* v___x_1013_; 
v___x_1011_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_Internal_Mock_Client_tryRecv_x3f_spec__0___redArg(v_clientToServer_1005_, v_val_1007_);
if (v_isShared_1010_ == 0)
{
lean_ctor_set(v___x_1009_, 0, v___x_1011_);
v___x_1013_ = v___x_1009_;
goto v_reusejp_1012_;
}
else
{
lean_object* v_reuseFailAlloc_1014_; 
v_reuseFailAlloc_1014_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1014_, 0, v___x_1011_);
v___x_1013_ = v_reuseFailAlloc_1014_;
goto v_reusejp_1012_;
}
v_reusejp_1012_:
{
return v___x_1013_;
}
}
}
else
{
lean_dec_ref(v_clientToServer_1005_);
return v___x_1006_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Server_tryRecv_x3f___redArg___boxed(lean_object* v_server_1016_, lean_object* v_a_1017_){
_start:
{
lean_object* v_res_1018_; 
v_res_1018_ = l_Std_Http_Internal_Mock_Server_tryRecv_x3f___redArg(v_server_1016_);
return v_res_1018_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Server_tryRecv_x3f(lean_object* v_server_1019_, uint64_t v___expect_1020_){
_start:
{
lean_object* v___x_1022_; 
v___x_1022_ = l_Std_Http_Internal_Mock_Server_tryRecv_x3f___redArg(v_server_1019_);
return v___x_1022_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Server_tryRecv_x3f___boxed(lean_object* v_server_1023_, lean_object* v___expect_1024_, lean_object* v_a_1025_){
_start:
{
uint64_t v___expect_boxed_1026_; lean_object* v_res_1027_; 
v___expect_boxed_1026_ = lean_unbox_uint64(v___expect_1024_);
lean_dec_ref(v___expect_1024_);
v_res_1027_ = l_Std_Http_Internal_Mock_Server_tryRecv_x3f(v_server_1023_, v___expect_boxed_1026_);
return v_res_1027_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Http_Internal_Mock_Server_close(lean_object* v_server_1028_){
_start:
{
lean_object* v_clientToServer_1030_; lean_object* v_serverToClient_1031_; uint8_t v___x_1044_; 
v_clientToServer_1030_ = lean_ctor_get(v_server_1028_, 0);
lean_inc_ref_n(v_clientToServer_1030_, 2);
v_serverToClient_1031_ = lean_ctor_get(v_server_1028_, 1);
lean_inc_ref(v_serverToClient_1031_);
lean_dec_ref(v_server_1028_);
v___x_1044_ = l_Std_CloseableChannel_isClosed___redArg(v_clientToServer_1030_);
if (v___x_1044_ == 0)
{
lean_object* v___y_1045_; uint8_t v___y_1046_; 
{
struct lean_results_1 _res = l_Std_CloseableChannel_close___redArg(v_clientToServer_1030_);
v___y_1045_ = _res.v0;
v___y_1046_ = _res.v1;
}
if (v___y_1046_ == 0)
{
lean_dec(v___y_1045_);
goto v___jp_1032_;
}
else
{
uint8_t v___x_1047_; 
lean_dec_ref(v_serverToClient_1031_);
v___x_1047_ = lean_unbox(v___y_1045_);
lean_dec(v___y_1045_);
if (v___x_1047_ == 0)
{
lean_object* v___x_1048_; uint8_t v_tag_1049_; 
v___x_1048_ = ((lean_object*)(l_Std_Http_Internal_Mock_Client_close___closed__0));
v_tag_1049_ = 1;
struct lean_results_1 _res = {v___x_1048_, v_tag_1049_};
return _res;
}
else
{
lean_object* v___x_1050_; uint8_t v_tag_1051_; 
v___x_1050_ = ((lean_object*)(l_Std_Http_Internal_Mock_Client_close___closed__1));
v_tag_1051_ = 1;
struct lean_results_1 _res = {v___x_1050_, v_tag_1051_};
return _res;
}
}
}
else
{
lean_dec_ref(v_clientToServer_1030_);
goto v___jp_1032_;
}
v___jp_1032_:
{
uint8_t v___x_1033_; 
lean_inc_ref(v_serverToClient_1031_);
v___x_1033_ = l_Std_CloseableChannel_isClosed___redArg(v_serverToClient_1031_);
if (v___x_1033_ == 0)
{
lean_object* v___y_1034_; uint8_t v___y_1035_; 
{
struct lean_results_1 _res = l_Std_CloseableChannel_close___redArg(v_serverToClient_1031_);
v___y_1034_ = _res.v0;
v___y_1035_ = _res.v1;
}
if (v___y_1035_ == 0)
{
uint8_t v_tag_1036_; 
v_tag_1036_ = 0;
struct lean_results_1 _res = {v___y_1034_, v_tag_1036_};
return _res;
}
else
{
uint8_t v___x_1037_; 
v___x_1037_ = lean_unbox(v___y_1034_);
lean_dec(v___y_1034_);
if (v___x_1037_ == 0)
{
lean_object* v___x_1038_; uint8_t v_tag_1039_; 
v___x_1038_ = ((lean_object*)(l_Std_Http_Internal_Mock_Client_close___closed__0));
v_tag_1039_ = 1;
struct lean_results_1 _res = {v___x_1038_, v_tag_1039_};
return _res;
}
else
{
lean_object* v___x_1040_; uint8_t v_tag_1041_; 
v___x_1040_ = ((lean_object*)(l_Std_Http_Internal_Mock_Client_close___closed__1));
v_tag_1041_ = 1;
struct lean_results_1 _res = {v___x_1040_, v_tag_1041_};
return _res;
}
}
}
else
{
lean_object* v___x_1042_; uint8_t v_tag_1043_; 
lean_dec_ref(v_serverToClient_1031_);
v___x_1042_ = lean_box(0);
v_tag_1043_ = 0;
struct lean_results_1 _res = {v___x_1042_, v_tag_1043_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Mock_Server_close___boxed(lean_object* v_server_1052_, lean_object* v_a_1053_){
_start:
{
lean_object* v_res_1054_; 
{
struct lean_results_1 _res = l_Std_Http_Internal_Mock_Server_close(v_server_1052_);
v_res_1054_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1054_, 0, _res.v0);
}
return v_res_1054_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_instTransportClient___lam__0(lean_object* v_client_1055_, uint64_t v_expect_1056_){
_start:
{
lean_object* v_serverToClient_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; 
v_serverToClient_1058_ = lean_ctor_get(v_client_1055_, 1);
lean_inc_ref(v_serverToClient_1058_);
lean_dec_ref(v_client_1055_);
v___x_1059_ = lean_box_uint64(v_expect_1056_);
v___x_1060_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1060_, 0, v___x_1059_);
v___x_1061_ = l_Std_Http_Internal_Mock_recvJoined(v_serverToClient_1058_, v___x_1060_);
return v___x_1061_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_instTransportClient___lam__0___boxed(lean_object* v_client_1062_, lean_object* v_expect_1063_, lean_object* v___y_1064_){
_start:
{
uint64_t v_expect_boxed_1065_; lean_object* v_res_1066_; 
v_expect_boxed_1065_ = lean_unbox_uint64(v_expect_1063_);
lean_dec_ref(v_expect_1063_);
v_res_1066_ = l_Std_Http_Internal_instTransportClient___lam__0(v_client_1062_, v_expect_boxed_1065_);
return v_res_1066_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_instTransportClient___lam__1(lean_object* v_client_1067_, lean_object* v_data_1068_){
_start:
{
lean_object* v_clientToServer_1070_; lean_object* v___x_1071_; 
v_clientToServer_1070_ = lean_ctor_get(v_client_1067_, 0);
lean_inc_ref(v_clientToServer_1070_);
lean_dec_ref(v_client_1067_);
v___x_1071_ = l_Std_Http_Internal_Mock_sendAll(v_clientToServer_1070_, v_data_1068_);
return v___x_1071_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_instTransportClient___lam__1___boxed(lean_object* v_client_1072_, lean_object* v_data_1073_, lean_object* v___y_1074_){
_start:
{
lean_object* v_res_1075_; 
v_res_1075_ = l_Std_Http_Internal_instTransportClient___lam__1(v_client_1072_, v_data_1073_);
return v_res_1075_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_instTransportClient___lam__2(lean_object* v_client_1076_, uint64_t v_x_1077_){
_start:
{
lean_object* v_serverToClient_1078_; lean_object* v___x_1079_; 
v_serverToClient_1078_ = lean_ctor_get(v_client_1076_, 1);
lean_inc_ref(v_serverToClient_1078_);
lean_dec_ref(v_client_1076_);
v___x_1079_ = l_Std_CloseableChannel_recvSelector___redArg(v_serverToClient_1078_);
return v___x_1079_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_instTransportClient___lam__2___boxed(lean_object* v_client_1080_, lean_object* v_x_1081_){
_start:
{
uint64_t v_x_78__boxed_1082_; lean_object* v_res_1083_; 
v_x_78__boxed_1082_ = lean_unbox_uint64(v_x_1081_);
lean_dec_ref(v_x_1081_);
v_res_1083_ = l_Std_Http_Internal_instTransportClient___lam__2(v_client_1080_, v_x_78__boxed_1082_);
return v_res_1083_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_instTransportClient___lam__3(lean_object* v_x_1089_){
_start:
{
lean_object* v___x_1091_; 
v___x_1091_ = ((lean_object*)(l_Std_Http_Internal_instTransportClient___lam__3___closed__1));
return v___x_1091_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_instTransportClient___lam__3___boxed(lean_object* v_x_1092_, lean_object* v___y_1093_){
_start:
{
lean_object* v_res_1094_; 
v_res_1094_ = l_Std_Http_Internal_instTransportClient___lam__3(v_x_1092_);
lean_dec_ref(v_x_1092_);
return v_res_1094_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_instTransportServer___lam__0(lean_object* v_server_1107_, uint64_t v_expect_1108_){
_start:
{
lean_object* v_clientToServer_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; 
v_clientToServer_1110_ = lean_ctor_get(v_server_1107_, 0);
lean_inc_ref(v_clientToServer_1110_);
lean_dec_ref(v_server_1107_);
v___x_1111_ = lean_box_uint64(v_expect_1108_);
v___x_1112_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1112_, 0, v___x_1111_);
v___x_1113_ = l_Std_Http_Internal_Mock_recvJoined(v_clientToServer_1110_, v___x_1112_);
return v___x_1113_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_instTransportServer___lam__0___boxed(lean_object* v_server_1114_, lean_object* v_expect_1115_, lean_object* v___y_1116_){
_start:
{
uint64_t v_expect_boxed_1117_; lean_object* v_res_1118_; 
v_expect_boxed_1117_ = lean_unbox_uint64(v_expect_1115_);
lean_dec_ref(v_expect_1115_);
v_res_1118_ = l_Std_Http_Internal_instTransportServer___lam__0(v_server_1114_, v_expect_boxed_1117_);
return v_res_1118_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_instTransportServer___lam__1(lean_object* v_server_1119_, lean_object* v_data_1120_){
_start:
{
lean_object* v_serverToClient_1122_; lean_object* v___x_1123_; 
v_serverToClient_1122_ = lean_ctor_get(v_server_1119_, 1);
lean_inc_ref(v_serverToClient_1122_);
lean_dec_ref(v_server_1119_);
v___x_1123_ = l_Std_Http_Internal_Mock_sendAll(v_serverToClient_1122_, v_data_1120_);
return v___x_1123_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_instTransportServer___lam__1___boxed(lean_object* v_server_1124_, lean_object* v_data_1125_, lean_object* v___y_1126_){
_start:
{
lean_object* v_res_1127_; 
v_res_1127_ = l_Std_Http_Internal_instTransportServer___lam__1(v_server_1124_, v_data_1125_);
return v_res_1127_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_instTransportServer___lam__2(lean_object* v_server_1128_, uint64_t v_x_1129_){
_start:
{
lean_object* v_clientToServer_1130_; lean_object* v___x_1131_; 
v_clientToServer_1130_ = lean_ctor_get(v_server_1128_, 0);
lean_inc_ref(v_clientToServer_1130_);
lean_dec_ref(v_server_1128_);
v___x_1131_ = l_Std_CloseableChannel_recvSelector___redArg(v_clientToServer_1130_);
return v___x_1131_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_instTransportServer___lam__2___boxed(lean_object* v_server_1132_, lean_object* v_x_1133_){
_start:
{
uint64_t v_x_78__boxed_1134_; lean_object* v_res_1135_; 
v_x_78__boxed_1134_ = lean_unbox_uint64(v_x_1133_);
lean_dec_ref(v_x_1133_);
v_res_1135_ = l_Std_Http_Internal_instTransportServer___lam__2(v_server_1132_, v_x_78__boxed_1134_);
return v_res_1135_;
}
}
lean_object* runtime_initialize_Std_Http_Protocol_H1(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Http_Transport(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Http_Protocol_H1(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Http_Transport(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Http_Protocol_H1(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Http_Transport(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Http_Protocol_H1(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Transport(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Http_Transport(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Http_Transport(builtin);
}
#ifdef __cplusplus
}
#endif
