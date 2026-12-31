// Lean compiler output
// Module: Std.Async.UDP
// Imports: public import Std.Time public import Std.Internal.UV.UDP public import Std.Async.Select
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
lean_object* lean_io_promise_result_opt(lean_object*);
lean_object* lean_task_map(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* lean_uv_udp_recv(lean_object*, uint64_t);
lean_object* lean_uv_udp_set_ttl(lean_object*, uint32_t);
lean_object* lean_uv_udp_send(lean_object*, lean_object*, lean_object*);
lean_object* lean_uv_udp_getsockname(lean_object*);
lean_object* lean_uv_udp_set_broadcast(lean_object*, uint8_t);
lean_object* lean_io_promise_resolve(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_io_map_task(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_uv_udp_wait_readable(lean_object*);
lean_object* lean_uv_udp_cancel_recv(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_uv_udp_new();
lean_object* lean_uv_udp_connect(lean_object*, lean_object*);
uint8_t l_IO_Promise_isResolved___redArg(lean_object*);
lean_object* lean_uv_udp_set_multicast_loop(lean_object*, uint8_t);
lean_object* lean_uv_udp_set_multicast_interface(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_uv_udp_set_multicast_ttl(lean_object*, uint32_t);
lean_object* lean_uv_udp_getpeername(lean_object*);
lean_object* lean_uv_udp_set_membership(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_uv_udp_bind(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Membership_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Membership_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Membership_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Membership_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Membership_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Membership_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Membership_leaveGroup_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Membership_leaveGroup_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Membership_leaveGroup_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Membership_leaveGroup_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Membership_enterGroup_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Membership_enterGroup_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Membership_enterGroup_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Membership_enterGroup_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l_Std_Async_UDP_Socket_mk();
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_mk___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_UDP_Socket_bind(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_bind___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_UDP_Socket_connect(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_connect___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_UDP_Socket_sendAll___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_sendAll___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_sendAll___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_sendAll___lam__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Async_UDP_Socket_sendAll___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "the promise linked to the Async was dropped"};
static const lean_object* l_Std_Async_UDP_Socket_sendAll___closed__0 = (const lean_object*)&l_Std_Async_UDP_Socket_sendAll___closed__0_value;
static const lean_closure_object l_Std_Async_UDP_Socket_sendAll___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_UDP_Socket_sendAll___lam__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_UDP_Socket_sendAll___closed__0_value)} };
static const lean_object* l_Std_Async_UDP_Socket_sendAll___closed__1 = (const lean_object*)&l_Std_Async_UDP_Socket_sendAll___closed__1_value;
static const lean_closure_object l_Std_Async_UDP_Socket_sendAll___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_UDP_Socket_sendAll___lam__1___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_UDP_Socket_sendAll___closed__1_value)} };
static const lean_object* l_Std_Async_UDP_Socket_sendAll___closed__2 = (const lean_object*)&l_Std_Async_UDP_Socket_sendAll___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_sendAll(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_sendAll___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_send(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_send___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_UDP_Socket_recv___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recv___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recv___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recv___lam__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_UDP_Socket_recv___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_UDP_Socket_recv___lam__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_UDP_Socket_sendAll___closed__0_value)} };
static const lean_object* l_Std_Async_UDP_Socket_recv___closed__0 = (const lean_object*)&l_Std_Async_UDP_Socket_recv___closed__0_value;
static const lean_closure_object l_Std_Async_UDP_Socket_recv___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_UDP_Socket_recv___lam__1___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_UDP_Socket_recv___closed__0_value)} };
static const lean_object* l_Std_Async_UDP_Socket_recv___closed__1 = (const lean_object*)&l_Std_Async_UDP_Socket_recv___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recv(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recv___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00Std_Async_UDP_Socket_recvSelector_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00Std_Async_UDP_Socket_recvSelector_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00Std_Async_UDP_Socket_recvSelector_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00Std_Async_UDP_Socket_recvSelector_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Async_UDP_Socket_recvSelector_spec__1___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Async_UDP_Socket_recvSelector_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Async_Waiter_race___at___00Std_Async_UDP_Socket_recvSelector_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "the promise linked to the Async Task was dropped"};
static const lean_object* l_Std_Async_Waiter_race___at___00Std_Async_UDP_Socket_recvSelector_spec__1___closed__0 = (const lean_object*)&l_Std_Async_Waiter_race___at___00Std_Async_UDP_Socket_recvSelector_spec__1___closed__0_value;
static const lean_closure_object l_Std_Async_Waiter_race___at___00Std_Async_UDP_Socket_recvSelector_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_UDP_Socket_recv___lam__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_Waiter_race___at___00Std_Async_UDP_Socket_recvSelector_spec__1___closed__0_value)} };
static const lean_object* l_Std_Async_Waiter_race___at___00Std_Async_UDP_Socket_recvSelector_spec__1___closed__1 = (const lean_object*)&l_Std_Async_Waiter_race___at___00Std_Async_UDP_Socket_recvSelector_spec__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Std_Async_Waiter_race___at___00Std_Async_UDP_Socket_recvSelector_spec__1(lean_object*, lean_object*, uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Async_UDP_Socket_recvSelector_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__0___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Std_Async_UDP_Socket_recvSelector___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__1___closed__0 = (const lean_object*)&l_Std_Async_UDP_Socket_recvSelector___lam__1___closed__0_value;
static const lean_ctor_object l_Std_Async_UDP_Socket_recvSelector___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_UDP_Socket_recvSelector___lam__1___closed__0_value)}};
static const lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__1___closed__1 = (const lean_object*)&l_Std_Async_UDP_Socket_recvSelector___lam__1___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__2(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_UDP_Socket_recvSelector___lam__3(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__3___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_UDP_Socket_recvSelector___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_UDP_Socket_recvSelector___lam__3___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__4___closed__0 = (const lean_object*)&l_Std_Async_UDP_Socket_recvSelector___lam__4___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__4(lean_object*, uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Async_UDP_Socket_recvSelector___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__5___closed__0 = (const lean_object*)&l_Std_Async_UDP_Socket_recvSelector___lam__5___closed__0_value;
static const lean_ctor_object l_Std_Async_UDP_Socket_recvSelector___lam__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_UDP_Socket_recvSelector___lam__5___closed__0_value)}};
static const lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__5___closed__1 = (const lean_object*)&l_Std_Async_UDP_Socket_recvSelector___lam__5___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__6(lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__8(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__7(lean_object*, lean_object*, lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__10___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_UDP_Socket_recvSelector___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_UDP_Socket_recvSelector___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_UDP_Socket_recvSelector___closed__0 = (const lean_object*)&l_Std_Async_UDP_Socket_recvSelector___closed__0_value;
static const lean_closure_object l_Std_Async_UDP_Socket_recvSelector___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_UDP_Socket_recvSelector___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_UDP_Socket_recvSelector___closed__1 = (const lean_object*)&l_Std_Async_UDP_Socket_recvSelector___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_UDP_Socket_getSockName(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_getSockName___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_UDP_Socket_getPeerName(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_getPeerName___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_UDP_Socket_setBroadcast(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_setBroadcast___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_UDP_Socket_setMulticastLoop(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_setMulticastLoop___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_UDP_Socket_setMulticastTTL(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_setMulticastTTL___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_UDP_Socket_setMembership(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_setMembership___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_UDP_Socket_setMulticastInterface(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_setMulticastInterface___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_UDP_Socket_setTTL(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_setTTL___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_UDP_Membership_ctorIdx___impl(uint8_t v_x_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_box(v_x_1_);
v___x_3_ = lean_obj_tag_nat(v___x_2_);
lean_dec(v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Membership_ctorIdx___impl___boxed(lean_object* v_x_4_){
_start:
{
uint8_t v_x_4__boxed_5_; lean_object* v_res_6_; 
v_x_4__boxed_5_ = lean_unbox(v_x_4_);
v_res_6_ = l_Std_Async_UDP_Membership_ctorIdx___impl(v_x_4__boxed_5_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Membership_ctorElim___redArg(lean_object* v_k_7_){
_start:
{
lean_inc(v_k_7_);
return v_k_7_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Membership_ctorElim___redArg___boxed(lean_object* v_k_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l_Std_Async_UDP_Membership_ctorElim___redArg(v_k_8_);
lean_dec(v_k_8_);
return v_res_9_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Membership_ctorElim(lean_object* v_motive_10_, lean_object* v_ctorIdx_11_, uint8_t v_t_12_, lean_object* v_h_13_, lean_object* v_k_14_){
_start:
{
lean_inc(v_k_14_);
return v_k_14_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Membership_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
uint8_t v_t_boxed_20_; lean_object* v_res_21_; 
v_t_boxed_20_ = lean_unbox(v_t_17_);
v_res_21_ = l_Std_Async_UDP_Membership_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_boxed_20_, v_h_18_, v_k_19_);
lean_dec(v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_21_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Membership_leaveGroup_elim___redArg(lean_object* v_leaveGroup_22_){
_start:
{
lean_inc(v_leaveGroup_22_);
return v_leaveGroup_22_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Membership_leaveGroup_elim___redArg___boxed(lean_object* v_leaveGroup_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Std_Async_UDP_Membership_leaveGroup_elim___redArg(v_leaveGroup_23_);
lean_dec(v_leaveGroup_23_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Membership_leaveGroup_elim(lean_object* v_motive_25_, uint8_t v_t_26_, lean_object* v_h_27_, lean_object* v_leaveGroup_28_){
_start:
{
lean_inc(v_leaveGroup_28_);
return v_leaveGroup_28_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Membership_leaveGroup_elim___boxed(lean_object* v_motive_29_, lean_object* v_t_30_, lean_object* v_h_31_, lean_object* v_leaveGroup_32_){
_start:
{
uint8_t v_t_boxed_33_; lean_object* v_res_34_; 
v_t_boxed_33_ = lean_unbox(v_t_30_);
v_res_34_ = l_Std_Async_UDP_Membership_leaveGroup_elim(v_motive_29_, v_t_boxed_33_, v_h_31_, v_leaveGroup_32_);
lean_dec(v_leaveGroup_32_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Membership_enterGroup_elim___redArg(lean_object* v_enterGroup_35_){
_start:
{
lean_inc(v_enterGroup_35_);
return v_enterGroup_35_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Membership_enterGroup_elim___redArg___boxed(lean_object* v_enterGroup_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_Std_Async_UDP_Membership_enterGroup_elim___redArg(v_enterGroup_36_);
lean_dec(v_enterGroup_36_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Membership_enterGroup_elim(lean_object* v_motive_38_, uint8_t v_t_39_, lean_object* v_h_40_, lean_object* v_enterGroup_41_){
_start:
{
lean_inc(v_enterGroup_41_);
return v_enterGroup_41_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Membership_enterGroup_elim___boxed(lean_object* v_motive_42_, lean_object* v_t_43_, lean_object* v_h_44_, lean_object* v_enterGroup_45_){
_start:
{
uint8_t v_t_boxed_46_; lean_object* v_res_47_; 
v_t_boxed_46_ = lean_unbox(v_t_43_);
v_res_47_ = l_Std_Async_UDP_Membership_enterGroup_elim(v_motive_42_, v_t_boxed_46_, v_h_44_, v_enterGroup_45_);
lean_dec(v_enterGroup_45_);
return v_res_47_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_UDP_Socket_mk(){
_start:
{
lean_object* v___x_49_; 
v___x_49_ = lean_uv_udp_new();
if (lean_ptr_tag(v___x_49_) == 0)
{
lean_object* v_a_50_; uint8_t v_tag_51_; 
v_a_50_ = lean_ctor_get(v___x_49_, 0);
lean_inc(v_a_50_);
lean_dec_ref_known(v___x_49_, 1);
v_tag_51_ = 0;
struct lean_results_1 _res = {v_a_50_, v_tag_51_};
return _res;
}
else
{
lean_object* v_a_52_; uint8_t v_tag_53_; 
v_a_52_ = lean_ctor_get(v___x_49_, 0);
lean_inc(v_a_52_);
lean_dec_ref_known(v___x_49_, 1);
v_tag_53_ = 1;
struct lean_results_1 _res = {v_a_52_, v_tag_53_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_mk___boxed(lean_object* v_a_54_){
_start:
{
lean_object* v_res_55_; 
{
struct lean_results_1 _res = l_Std_Async_UDP_Socket_mk();
v_res_55_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_55_, 0, _res.v0);
}
return v_res_55_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_UDP_Socket_bind(lean_object* v_s_56_, lean_object* v_addr_57_){
_start:
{
lean_object* v___x_59_; 
v___x_59_ = lean_uv_udp_bind(v_s_56_, v_addr_57_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_59_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_59_);
lean_dec_ref(v___x_59_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_bind___boxed(lean_object* v_s_60_, lean_object* v_addr_61_, lean_object* v_a_62_){
_start:
{
lean_object* v_res_63_; 
{
struct lean_results_1 _res = l_Std_Async_UDP_Socket_bind(v_s_60_, v_addr_61_);
v_res_63_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_63_, 0, _res.v0);
}
lean_dec_ref(v_addr_61_);
lean_dec(v_s_60_);
return v_res_63_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_UDP_Socket_connect(lean_object* v_s_64_, lean_object* v_addr_65_){
_start:
{
lean_object* v___x_67_; 
v___x_67_ = lean_uv_udp_connect(v_s_64_, v_addr_65_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_67_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_67_);
lean_dec_ref(v___x_67_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_connect___boxed(lean_object* v_s_68_, lean_object* v_addr_69_, lean_object* v_a_70_){
_start:
{
lean_object* v_res_71_; 
{
struct lean_results_1 _res = l_Std_Async_UDP_Socket_connect(v_s_68_, v_addr_69_);
v_res_71_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_71_, 0, _res.v0);
}
lean_dec_ref(v_addr_69_);
lean_dec(v_s_68_);
return v_res_71_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_UDP_Socket_sendAll___lam__0(lean_object* v___x_72_, lean_object* v_x_73_){
_start:
{
if (!lean_is_scalar(v_x_73_))
{
lean_object* v_val_76_; 
lean_dec_ref(v___x_72_);
v_val_76_ = lean_ctor_get(v_x_73_, 0);
lean_inc(v_val_76_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v_val_76_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v_val_76_);
lean_dec_ref(v_val_76_);
return _res;
}
else
{
lean_object* v___x_74_; uint8_t v_tag_75_; 
v___x_74_ = lean_mk_io_user_error(v___x_72_);
v_tag_75_ = 0;
struct lean_results_1 _res = {v___x_74_, v_tag_75_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_sendAll___lam__0___boxed(lean_object* v___x_77_, lean_object* v_x_78_){
_start:
{
lean_object* v_res_79_; 
{
struct lean_results_1 _res = l_Std_Async_UDP_Socket_sendAll___lam__0(v___x_77_, v_x_78_);
v_res_79_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_79_, 0, _res.v0);
}
lean_dec(v_x_78_);
return v_res_79_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_sendAll___lam__1(lean_object* v___f_80_, lean_object* v_x_81_){
_start:
{
if (lean_ptr_tag(v_x_81_) == 0)
{
lean_object* v_a_83_; lean_object* v___x_85_; uint8_t v_isShared_86_; uint8_t v_isSharedCheck_91_; 
lean_dec_ref(v___f_80_);
v_a_83_ = lean_ctor_get(v_x_81_, 0);
v_isSharedCheck_91_ = !lean_is_exclusive(v_x_81_);
if (v_isSharedCheck_91_ == 0)
{
v___x_85_ = v_x_81_;
v_isShared_86_ = v_isSharedCheck_91_;
goto v_resetjp_84_;
}
else
{
lean_inc(v_a_83_);
lean_dec(v_x_81_);
v___x_85_ = lean_box(0);
v_isShared_86_ = v_isSharedCheck_91_;
goto v_resetjp_84_;
}
v_resetjp_84_:
{
lean_object* v___x_88_; 
if (v_isShared_86_ == 0)
{
v___x_88_ = v___x_85_;
goto v_reusejp_87_;
}
else
{
lean_object* v_reuseFailAlloc_90_; 
v_reuseFailAlloc_90_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_90_, 0, v_a_83_);
v___x_88_ = v_reuseFailAlloc_90_;
goto v_reusejp_87_;
}
v_reusejp_87_:
{
lean_object* v___x_89_; 
v___x_89_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_89_, 0, v___x_88_);
return v___x_89_;
}
}
}
else
{
lean_object* v_a_92_; 
v_a_92_ = lean_ctor_get(v_x_81_, 0);
lean_inc(v_a_92_);
lean_dec_ref_known(v_x_81_, 1);
if (lean_obj_tag(v_a_92_) == 0)
{
lean_object* v_a_93_; lean_object* v___x_95_; uint8_t v_isShared_96_; uint8_t v_isSharedCheck_101_; 
lean_dec_ref(v___f_80_);
v_a_93_ = lean_ctor_get(v_a_92_, 0);
v_isSharedCheck_101_ = !lean_is_exclusive(v_a_92_);
if (v_isSharedCheck_101_ == 0)
{
v___x_95_ = v_a_92_;
v_isShared_96_ = v_isSharedCheck_101_;
goto v_resetjp_94_;
}
else
{
lean_inc(v_a_93_);
lean_dec(v_a_92_);
v___x_95_ = lean_box(0);
v_isShared_96_ = v_isSharedCheck_101_;
goto v_resetjp_94_;
}
v_resetjp_94_:
{
lean_object* v___x_98_; 
if (v_isShared_96_ == 0)
{
v___x_98_ = v___x_95_;
goto v_reusejp_97_;
}
else
{
lean_object* v_reuseFailAlloc_100_; 
v_reuseFailAlloc_100_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_100_, 0, v_a_93_);
v___x_98_ = v_reuseFailAlloc_100_;
goto v_reusejp_97_;
}
v_reusejp_97_:
{
lean_object* v___x_99_; 
v___x_99_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_99_, 0, v___x_98_);
return v___x_99_;
}
}
}
else
{
lean_object* v_a_102_; lean_object* v___x_103_; lean_object* v___x_104_; uint8_t v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; 
v_a_102_ = lean_ctor_get(v_a_92_, 0);
lean_inc(v_a_102_);
lean_dec_ref_known(v_a_92_, 1);
v___x_103_ = lean_io_promise_result_opt(v_a_102_);
lean_dec(v_a_102_);
v___x_104_ = lean_unsigned_to_nat(0u);
v___x_105_ = 1;
v___x_106_ = lean_task_map(v___f_80_, v___x_103_, v___x_104_, v___x_105_);
v___x_107_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_107_, 0, v___x_106_);
return v___x_107_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_sendAll___lam__1___boxed(lean_object* v___f_108_, lean_object* v_x_109_, lean_object* v___y_110_){
_start:
{
lean_object* v_res_111_; 
v_res_111_ = l_Std_Async_UDP_Socket_sendAll___lam__1(v___f_108_, v_x_109_);
return v_res_111_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_sendAll(lean_object* v_s_117_, lean_object* v_data_118_, lean_object* v_addr_119_){
_start:
{
lean_object* v___f_121_; lean_object* v___x_122_; uint8_t v___x_123_; lean_object* v_val_125_; lean_object* v___x_129_; 
v___f_121_ = ((lean_object*)(l_Std_Async_UDP_Socket_sendAll___closed__2));
v___x_122_ = lean_unsigned_to_nat(0u);
v___x_123_ = 0;
v___x_129_ = lean_uv_udp_send(v_s_117_, v_data_118_, v_addr_119_);
if (lean_ptr_tag(v___x_129_) == 0)
{
lean_object* v_a_130_; lean_object* v___x_132_; uint8_t v_isShared_133_; uint8_t v_isSharedCheck_137_; 
v_a_130_ = lean_ctor_get(v___x_129_, 0);
v_isSharedCheck_137_ = !lean_is_exclusive(v___x_129_);
if (v_isSharedCheck_137_ == 0)
{
v___x_132_ = v___x_129_;
v_isShared_133_ = v_isSharedCheck_137_;
goto v_resetjp_131_;
}
else
{
lean_inc(v_a_130_);
lean_dec(v___x_129_);
v___x_132_ = lean_box(0);
v_isShared_133_ = v_isSharedCheck_137_;
goto v_resetjp_131_;
}
v_resetjp_131_:
{
lean_object* v___x_135_; 
if (v_isShared_133_ == 0)
{
lean_ctor_set_tag(v___x_132_, 1);
v___x_135_ = v___x_132_;
goto v_reusejp_134_;
}
else
{
lean_object* v_reuseFailAlloc_136_; 
v_reuseFailAlloc_136_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_136_, 0, v_a_130_);
v___x_135_ = v_reuseFailAlloc_136_;
goto v_reusejp_134_;
}
v_reusejp_134_:
{
v_val_125_ = v___x_135_;
goto v___jp_124_;
}
}
}
else
{
lean_object* v_a_138_; lean_object* v___x_140_; uint8_t v_isShared_141_; uint8_t v_isSharedCheck_145_; 
v_a_138_ = lean_ctor_get(v___x_129_, 0);
v_isSharedCheck_145_ = !lean_is_exclusive(v___x_129_);
if (v_isSharedCheck_145_ == 0)
{
v___x_140_ = v___x_129_;
v_isShared_141_ = v_isSharedCheck_145_;
goto v_resetjp_139_;
}
else
{
lean_inc(v_a_138_);
lean_dec(v___x_129_);
v___x_140_ = lean_box(0);
v_isShared_141_ = v_isSharedCheck_145_;
goto v_resetjp_139_;
}
v_resetjp_139_:
{
lean_object* v___x_143_; 
if (v_isShared_141_ == 0)
{
lean_ctor_set_tag(v___x_140_, 0);
v___x_143_ = v___x_140_;
goto v_reusejp_142_;
}
else
{
lean_object* v_reuseFailAlloc_144_; 
v_reuseFailAlloc_144_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_144_, 0, v_a_138_);
v___x_143_ = v_reuseFailAlloc_144_;
goto v_reusejp_142_;
}
v_reusejp_142_:
{
v_val_125_ = v___x_143_;
goto v___jp_124_;
}
}
}
v___jp_124_:
{
lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; 
v___x_126_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_126_, 0, v_val_125_);
v___x_127_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_127_, 0, v___x_126_);
v___x_128_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_122_, v___x_123_, v___x_127_, v___f_121_);
return v___x_128_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_sendAll___boxed(lean_object* v_s_146_, lean_object* v_data_147_, lean_object* v_addr_148_, lean_object* v_a_149_){
_start:
{
lean_object* v_res_150_; 
v_res_150_ = l_Std_Async_UDP_Socket_sendAll(v_s_146_, v_data_147_, v_addr_148_);
lean_dec(v_addr_148_);
lean_dec(v_s_146_);
return v_res_150_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_send(lean_object* v_s_151_, lean_object* v_data_152_, lean_object* v_addr_153_){
_start:
{
lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___f_158_; lean_object* v___x_159_; uint8_t v___x_160_; lean_object* v_val_162_; lean_object* v___x_166_; 
v___x_155_ = lean_unsigned_to_nat(1u);
v___x_156_ = lean_mk_empty_array_with_capacity(v___x_155_);
v___x_157_ = lean_array_push(v___x_156_, v_data_152_);
v___f_158_ = ((lean_object*)(l_Std_Async_UDP_Socket_sendAll___closed__2));
v___x_159_ = lean_unsigned_to_nat(0u);
v___x_160_ = 0;
v___x_166_ = lean_uv_udp_send(v_s_151_, v___x_157_, v_addr_153_);
if (lean_ptr_tag(v___x_166_) == 0)
{
lean_object* v_a_167_; lean_object* v___x_169_; uint8_t v_isShared_170_; uint8_t v_isSharedCheck_174_; 
v_a_167_ = lean_ctor_get(v___x_166_, 0);
v_isSharedCheck_174_ = !lean_is_exclusive(v___x_166_);
if (v_isSharedCheck_174_ == 0)
{
v___x_169_ = v___x_166_;
v_isShared_170_ = v_isSharedCheck_174_;
goto v_resetjp_168_;
}
else
{
lean_inc(v_a_167_);
lean_dec(v___x_166_);
v___x_169_ = lean_box(0);
v_isShared_170_ = v_isSharedCheck_174_;
goto v_resetjp_168_;
}
v_resetjp_168_:
{
lean_object* v___x_172_; 
if (v_isShared_170_ == 0)
{
lean_ctor_set_tag(v___x_169_, 1);
v___x_172_ = v___x_169_;
goto v_reusejp_171_;
}
else
{
lean_object* v_reuseFailAlloc_173_; 
v_reuseFailAlloc_173_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_173_, 0, v_a_167_);
v___x_172_ = v_reuseFailAlloc_173_;
goto v_reusejp_171_;
}
v_reusejp_171_:
{
v_val_162_ = v___x_172_;
goto v___jp_161_;
}
}
}
else
{
lean_object* v_a_175_; lean_object* v___x_177_; uint8_t v_isShared_178_; uint8_t v_isSharedCheck_182_; 
v_a_175_ = lean_ctor_get(v___x_166_, 0);
v_isSharedCheck_182_ = !lean_is_exclusive(v___x_166_);
if (v_isSharedCheck_182_ == 0)
{
v___x_177_ = v___x_166_;
v_isShared_178_ = v_isSharedCheck_182_;
goto v_resetjp_176_;
}
else
{
lean_inc(v_a_175_);
lean_dec(v___x_166_);
v___x_177_ = lean_box(0);
v_isShared_178_ = v_isSharedCheck_182_;
goto v_resetjp_176_;
}
v_resetjp_176_:
{
lean_object* v___x_180_; 
if (v_isShared_178_ == 0)
{
lean_ctor_set_tag(v___x_177_, 0);
v___x_180_ = v___x_177_;
goto v_reusejp_179_;
}
else
{
lean_object* v_reuseFailAlloc_181_; 
v_reuseFailAlloc_181_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_181_, 0, v_a_175_);
v___x_180_ = v_reuseFailAlloc_181_;
goto v_reusejp_179_;
}
v_reusejp_179_:
{
v_val_162_ = v___x_180_;
goto v___jp_161_;
}
}
}
v___jp_161_:
{
lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; 
v___x_163_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_163_, 0, v_val_162_);
v___x_164_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_164_, 0, v___x_163_);
v___x_165_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_159_, v___x_160_, v___x_164_, v___f_158_);
return v___x_165_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_send___boxed(lean_object* v_s_183_, lean_object* v_data_184_, lean_object* v_addr_185_, lean_object* v_a_186_){
_start:
{
lean_object* v_res_187_; 
v_res_187_ = l_Std_Async_UDP_Socket_send(v_s_183_, v_data_184_, v_addr_185_);
lean_dec(v_addr_185_);
lean_dec(v_s_183_);
return v_res_187_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_UDP_Socket_recv___lam__0(lean_object* v___x_188_, lean_object* v_x_189_){
_start:
{
if (!lean_is_scalar(v_x_189_))
{
lean_object* v_val_192_; 
lean_dec_ref(v___x_188_);
v_val_192_ = lean_ctor_get(v_x_189_, 0);
lean_inc(v_val_192_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v_val_192_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v_val_192_);
lean_dec_ref(v_val_192_);
return _res;
}
else
{
lean_object* v___x_190_; uint8_t v_tag_191_; 
v___x_190_ = lean_mk_io_user_error(v___x_188_);
v_tag_191_ = 0;
struct lean_results_1 _res = {v___x_190_, v_tag_191_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recv___lam__0___boxed(lean_object* v___x_193_, lean_object* v_x_194_){
_start:
{
lean_object* v_res_195_; 
{
struct lean_results_1 _res = l_Std_Async_UDP_Socket_recv___lam__0(v___x_193_, v_x_194_);
v_res_195_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_195_, 0, _res.v0);
}
lean_dec(v_x_194_);
return v_res_195_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recv___lam__1(lean_object* v___f_196_, lean_object* v_x_197_){
_start:
{
if (lean_ptr_tag(v_x_197_) == 0)
{
lean_object* v_a_199_; lean_object* v___x_201_; uint8_t v_isShared_202_; uint8_t v_isSharedCheck_207_; 
lean_dec_ref(v___f_196_);
v_a_199_ = lean_ctor_get(v_x_197_, 0);
v_isSharedCheck_207_ = !lean_is_exclusive(v_x_197_);
if (v_isSharedCheck_207_ == 0)
{
v___x_201_ = v_x_197_;
v_isShared_202_ = v_isSharedCheck_207_;
goto v_resetjp_200_;
}
else
{
lean_inc(v_a_199_);
lean_dec(v_x_197_);
v___x_201_ = lean_box(0);
v_isShared_202_ = v_isSharedCheck_207_;
goto v_resetjp_200_;
}
v_resetjp_200_:
{
lean_object* v___x_204_; 
if (v_isShared_202_ == 0)
{
v___x_204_ = v___x_201_;
goto v_reusejp_203_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v_a_199_);
v___x_204_ = v_reuseFailAlloc_206_;
goto v_reusejp_203_;
}
v_reusejp_203_:
{
lean_object* v___x_205_; 
v___x_205_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_205_, 0, v___x_204_);
return v___x_205_;
}
}
}
else
{
lean_object* v_a_208_; 
v_a_208_ = lean_ctor_get(v_x_197_, 0);
lean_inc(v_a_208_);
lean_dec_ref_known(v_x_197_, 1);
if (lean_obj_tag(v_a_208_) == 0)
{
lean_object* v_a_209_; lean_object* v___x_211_; uint8_t v_isShared_212_; uint8_t v_isSharedCheck_217_; 
lean_dec_ref(v___f_196_);
v_a_209_ = lean_ctor_get(v_a_208_, 0);
v_isSharedCheck_217_ = !lean_is_exclusive(v_a_208_);
if (v_isSharedCheck_217_ == 0)
{
v___x_211_ = v_a_208_;
v_isShared_212_ = v_isSharedCheck_217_;
goto v_resetjp_210_;
}
else
{
lean_inc(v_a_209_);
lean_dec(v_a_208_);
v___x_211_ = lean_box(0);
v_isShared_212_ = v_isSharedCheck_217_;
goto v_resetjp_210_;
}
v_resetjp_210_:
{
lean_object* v___x_214_; 
if (v_isShared_212_ == 0)
{
v___x_214_ = v___x_211_;
goto v_reusejp_213_;
}
else
{
lean_object* v_reuseFailAlloc_216_; 
v_reuseFailAlloc_216_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_216_, 0, v_a_209_);
v___x_214_ = v_reuseFailAlloc_216_;
goto v_reusejp_213_;
}
v_reusejp_213_:
{
lean_object* v___x_215_; 
v___x_215_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_215_, 0, v___x_214_);
return v___x_215_;
}
}
}
else
{
lean_object* v_a_218_; lean_object* v___x_219_; lean_object* v___x_220_; uint8_t v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; 
v_a_218_ = lean_ctor_get(v_a_208_, 0);
lean_inc(v_a_218_);
lean_dec_ref_known(v_a_208_, 1);
v___x_219_ = lean_io_promise_result_opt(v_a_218_);
lean_dec(v_a_218_);
v___x_220_ = lean_unsigned_to_nat(0u);
v___x_221_ = 1;
v___x_222_ = lean_task_map(v___f_196_, v___x_219_, v___x_220_, v___x_221_);
v___x_223_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_223_, 0, v___x_222_);
return v___x_223_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recv___lam__1___boxed(lean_object* v___f_224_, lean_object* v_x_225_, lean_object* v___y_226_){
_start:
{
lean_object* v_res_227_; 
v_res_227_ = l_Std_Async_UDP_Socket_recv___lam__1(v___f_224_, v_x_225_);
return v_res_227_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recv(lean_object* v_s_232_, uint64_t v_size_233_){
_start:
{
lean_object* v___f_235_; lean_object* v___x_236_; uint8_t v___x_237_; lean_object* v_val_239_; lean_object* v___x_243_; 
v___f_235_ = ((lean_object*)(l_Std_Async_UDP_Socket_recv___closed__1));
v___x_236_ = lean_unsigned_to_nat(0u);
v___x_237_ = 0;
v___x_243_ = lean_uv_udp_recv(v_s_232_, v_size_233_);
if (lean_ptr_tag(v___x_243_) == 0)
{
lean_object* v_a_244_; lean_object* v___x_246_; uint8_t v_isShared_247_; uint8_t v_isSharedCheck_251_; 
v_a_244_ = lean_ctor_get(v___x_243_, 0);
v_isSharedCheck_251_ = !lean_is_exclusive(v___x_243_);
if (v_isSharedCheck_251_ == 0)
{
v___x_246_ = v___x_243_;
v_isShared_247_ = v_isSharedCheck_251_;
goto v_resetjp_245_;
}
else
{
lean_inc(v_a_244_);
lean_dec(v___x_243_);
v___x_246_ = lean_box(0);
v_isShared_247_ = v_isSharedCheck_251_;
goto v_resetjp_245_;
}
v_resetjp_245_:
{
lean_object* v___x_249_; 
if (v_isShared_247_ == 0)
{
lean_ctor_set_tag(v___x_246_, 1);
v___x_249_ = v___x_246_;
goto v_reusejp_248_;
}
else
{
lean_object* v_reuseFailAlloc_250_; 
v_reuseFailAlloc_250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_250_, 0, v_a_244_);
v___x_249_ = v_reuseFailAlloc_250_;
goto v_reusejp_248_;
}
v_reusejp_248_:
{
v_val_239_ = v___x_249_;
goto v___jp_238_;
}
}
}
else
{
lean_object* v_a_252_; lean_object* v___x_254_; uint8_t v_isShared_255_; uint8_t v_isSharedCheck_259_; 
v_a_252_ = lean_ctor_get(v___x_243_, 0);
v_isSharedCheck_259_ = !lean_is_exclusive(v___x_243_);
if (v_isSharedCheck_259_ == 0)
{
v___x_254_ = v___x_243_;
v_isShared_255_ = v_isSharedCheck_259_;
goto v_resetjp_253_;
}
else
{
lean_inc(v_a_252_);
lean_dec(v___x_243_);
v___x_254_ = lean_box(0);
v_isShared_255_ = v_isSharedCheck_259_;
goto v_resetjp_253_;
}
v_resetjp_253_:
{
lean_object* v___x_257_; 
if (v_isShared_255_ == 0)
{
lean_ctor_set_tag(v___x_254_, 0);
v___x_257_ = v___x_254_;
goto v_reusejp_256_;
}
else
{
lean_object* v_reuseFailAlloc_258_; 
v_reuseFailAlloc_258_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_258_, 0, v_a_252_);
v___x_257_ = v_reuseFailAlloc_258_;
goto v_reusejp_256_;
}
v_reusejp_256_:
{
v_val_239_ = v___x_257_;
goto v___jp_238_;
}
}
}
v___jp_238_:
{
lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; 
v___x_240_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_240_, 0, v_val_239_);
v___x_241_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_241_, 0, v___x_240_);
v___x_242_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_236_, v___x_237_, v___x_241_, v___f_235_);
return v___x_242_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recv___boxed(lean_object* v_s_260_, lean_object* v_size_261_, lean_object* v_a_262_){
_start:
{
uint64_t v_size_boxed_263_; lean_object* v_res_264_; 
v_size_boxed_263_ = lean_unbox_uint64(v_size_261_);
lean_dec_ref(v_size_261_);
v_res_264_ = l_Std_Async_UDP_Socket_recv(v_s_260_, v_size_boxed_263_);
lean_dec(v_s_260_);
return v_res_264_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00Std_Async_UDP_Socket_recvSelector_spec__0___redArg(lean_object* v_x_265_){
_start:
{
if (lean_ptr_tag(v_x_265_) == 0)
{
lean_object* v_a_267_; uint8_t v_tag_268_; 
v_a_267_ = lean_ctor_get(v_x_265_, 0);
v_tag_268_ = 1;
lean_inc(v_a_267_);
struct lean_results_1 _res = {v_a_267_, v_tag_268_};
return _res;
}
else
{
lean_object* v_a_269_; uint8_t v_tag_270_; 
v_a_269_ = lean_ctor_get(v_x_265_, 0);
v_tag_270_ = 0;
lean_inc(v_a_269_);
struct lean_results_1 _res = {v_a_269_, v_tag_270_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00Std_Async_UDP_Socket_recvSelector_spec__0___redArg___boxed(lean_object* v_x_271_, lean_object* v___y_272_){
_start:
{
lean_object* v_res_273_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00Std_Async_UDP_Socket_recvSelector_spec__0___redArg(v_x_271_);
v_res_273_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_273_, 0, _res.v0);
}
lean_dec_ref(v_x_271_);
return v_res_273_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00Std_Async_UDP_Socket_recvSelector_spec__0(lean_object* v_00_u03b1_274_, lean_object* v_x_275_){
_start:
{
return l_MonadExcept_ofExcept___at___00Std_Async_UDP_Socket_recvSelector_spec__0___redArg(v_x_275_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00Std_Async_UDP_Socket_recvSelector_spec__0___boxed(lean_object* v_00_u03b1_279_, lean_object* v_x_280_, lean_object* v___y_281_){
_start:
{
lean_object* v_res_282_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00Std_Async_UDP_Socket_recvSelector_spec__0(v_00_u03b1_279_, v_x_280_);
v_res_282_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_282_, 0, _res.v0);
}
lean_dec_ref(v_x_280_);
return v_res_282_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Async_UDP_Socket_recvSelector_spec__1___lam__0(lean_object* v_promise_283_, lean_object* v_value_284_){
_start:
{
lean_object* v___x_286_; 
v___x_286_ = lean_io_promise_resolve(v_value_284_, v_promise_283_);
return v___x_286_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Async_UDP_Socket_recvSelector_spec__1___lam__0___boxed(lean_object* v_promise_287_, lean_object* v_value_288_, lean_object* v___y_289_){
_start:
{
lean_object* v_res_290_; 
v_res_290_ = l_Std_Async_Waiter_race___at___00Std_Async_UDP_Socket_recvSelector_spec__1___lam__0(v_promise_287_, v_value_288_);
lean_dec(v_promise_287_);
return v_res_290_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_Waiter_race___at___00Std_Async_UDP_Socket_recvSelector_spec__1(lean_object* v_val_294_, lean_object* v___x_295_, uint64_t v_size_296_, lean_object* v_w_297_, lean_object* v_lose_298_){
_start:
{
lean_object* v_finished_300_; lean_object* v_promise_301_; lean_object* v_a_303_; lean_object* v___f_307_; lean_object* v___x_308_; uint8_t v___y_310_; uint8_t v___x_328_; 
v_finished_300_ = lean_ctor_get(v_w_297_, 0);
lean_inc(v_finished_300_);
v_promise_301_ = lean_ctor_get(v_w_297_, 1);
lean_inc_n(v_promise_301_, 2);
lean_dec_ref(v_w_297_);
v___f_307_ = lean_alloc_closure((void*)(l_Std_Async_Waiter_race___at___00Std_Async_UDP_Socket_recvSelector_spec__1___lam__0___boxed), 3, 1);
lean_closure_set(v___f_307_, 0, v_promise_301_);
v___x_308_ = lean_st_ref_take(v_finished_300_);
v___x_328_ = lean_unbox(v___x_308_);
lean_dec(v___x_308_);
if (v___x_328_ == 0)
{
uint8_t v___x_329_; 
v___x_329_ = 1;
v___y_310_ = v___x_329_;
goto v___jp_309_;
}
else
{
uint8_t v___x_330_; 
v___x_330_ = 0;
v___y_310_ = v___x_330_;
goto v___jp_309_;
}
v___jp_302_:
{
lean_object* v___x_304_; lean_object* v___x_305_; uint8_t v_tag_306_; 
v___x_304_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_304_, 0, v_a_303_);
v___x_305_ = lean_io_promise_resolve(v___x_304_, v_promise_301_);
lean_dec(v_promise_301_);
v_tag_306_ = 0;
struct lean_results_1 _res = {v___x_305_, v_tag_306_};
return _res;
}
v___jp_309_:
{
uint8_t v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; 
v___x_311_ = 1;
v___x_312_ = lean_box(v___x_311_);
v___x_313_ = lean_st_ref_put(v_finished_300_, v___x_312_);
lean_dec(v_finished_300_);
if (v___y_310_ == 0)
{
lean_object* v___x_314_; 
lean_dec_ref(v___f_307_);
lean_dec(v_promise_301_);
v___x_314_ = lean_apply_1(v_lose_298_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_314_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_314_);
lean_dec_ref(v___x_314_);
return _res;
}
else
{
lean_object* v___y_315_; uint8_t v___y_316_; 
lean_dec_ref(v_lose_298_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00Std_Async_UDP_Socket_recvSelector_spec__0___redArg(v_val_294_);
v___y_315_ = _res.v0;
v___y_316_ = _res.v1;
}
if (v___y_316_ == 0)
{
lean_object* v___x_317_; 
lean_dec(v___y_315_);
v___x_317_ = lean_uv_udp_recv(v___x_295_, v_size_296_);
if (lean_ptr_tag(v___x_317_) == 0)
{
lean_object* v_a_318_; lean_object* v___f_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; uint8_t v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; uint8_t v_tag_326_; 
lean_dec(v_promise_301_);
v_a_318_ = lean_ctor_get(v___x_317_, 0);
lean_inc(v_a_318_);
lean_dec_ref_known(v___x_317_, 1);
v___f_319_ = ((lean_object*)(l_Std_Async_Waiter_race___at___00Std_Async_UDP_Socket_recvSelector_spec__1___closed__1));
v___x_320_ = lean_io_promise_result_opt(v_a_318_);
lean_dec(v_a_318_);
v___x_321_ = lean_unsigned_to_nat(0u);
v___x_322_ = lean_task_map(v___f_319_, v___x_320_, v___x_321_, v___y_310_);
v___x_323_ = 0;
v___x_324_ = lean_box(0);
v___x_325_ = lean_io_map_task(v___f_307_, v___x_322_, v___x_321_, v___x_323_);
lean_dec_ref(v___x_325_);
v_tag_326_ = 0;
struct lean_results_1 _res = {v___x_324_, v_tag_326_};
return _res;
}
else
{
lean_object* v_a_327_; 
lean_dec_ref(v___f_307_);
v_a_327_ = lean_ctor_get(v___x_317_, 0);
lean_inc(v_a_327_);
lean_dec_ref_known(v___x_317_, 1);
v_a_303_ = v_a_327_;
goto v___jp_302_;
}
}
else
{
lean_dec_ref(v___f_307_);
v_a_303_ = v___y_315_;
goto v___jp_302_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00Std_Async_UDP_Socket_recvSelector_spec__1___boxed(lean_object* v_val_331_, lean_object* v___x_332_, lean_object* v_size_333_, lean_object* v_w_334_, lean_object* v_lose_335_, lean_object* v___y_336_){
_start:
{
uint64_t v_size_boxed_337_; lean_object* v_res_338_; 
v_size_boxed_337_ = lean_unbox_uint64(v_size_333_);
lean_dec_ref(v_size_333_);
{
struct lean_results_1 _res = l_Std_Async_Waiter_race___at___00Std_Async_UDP_Socket_recvSelector_spec__1(v_val_331_, v___x_332_, v_size_boxed_337_, v_w_334_, v_lose_335_);
v_res_338_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_338_, 0, _res.v0);
}
lean_dec(v___x_332_);
lean_dec_ref(v_val_331_);
return v_res_338_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__0(lean_object* v_x_339_){
_start:
{
if (lean_ptr_tag(v_x_339_) == 0)
{
lean_object* v_a_341_; lean_object* v___x_343_; uint8_t v_isShared_344_; uint8_t v_isSharedCheck_349_; 
v_a_341_ = lean_ctor_get(v_x_339_, 0);
v_isSharedCheck_349_ = !lean_is_exclusive(v_x_339_);
if (v_isSharedCheck_349_ == 0)
{
v___x_343_ = v_x_339_;
v_isShared_344_ = v_isSharedCheck_349_;
goto v_resetjp_342_;
}
else
{
lean_inc(v_a_341_);
lean_dec(v_x_339_);
v___x_343_ = lean_box(0);
v_isShared_344_ = v_isSharedCheck_349_;
goto v_resetjp_342_;
}
v_resetjp_342_:
{
lean_object* v___x_346_; 
if (v_isShared_344_ == 0)
{
v___x_346_ = v___x_343_;
goto v_reusejp_345_;
}
else
{
lean_object* v_reuseFailAlloc_348_; 
v_reuseFailAlloc_348_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_348_, 0, v_a_341_);
v___x_346_ = v_reuseFailAlloc_348_;
goto v_reusejp_345_;
}
v_reusejp_345_:
{
lean_object* v___x_347_; 
v___x_347_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_347_, 0, v___x_346_);
return v___x_347_;
}
}
}
else
{
lean_object* v_a_350_; lean_object* v___x_352_; uint8_t v_isShared_353_; uint8_t v_isSharedCheck_359_; 
v_a_350_ = lean_ctor_get(v_x_339_, 0);
v_isSharedCheck_359_ = !lean_is_exclusive(v_x_339_);
if (v_isSharedCheck_359_ == 0)
{
v___x_352_ = v_x_339_;
v_isShared_353_ = v_isSharedCheck_359_;
goto v_resetjp_351_;
}
else
{
lean_inc(v_a_350_);
lean_dec(v_x_339_);
v___x_352_ = lean_box(0);
v_isShared_353_ = v_isSharedCheck_359_;
goto v_resetjp_351_;
}
v_resetjp_351_:
{
lean_object* v___x_354_; lean_object* v___x_356_; 
v___x_354_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_354_, 0, v_a_350_);
if (v_isShared_353_ == 0)
{
lean_ctor_set(v___x_352_, 0, v___x_354_);
v___x_356_ = v___x_352_;
goto v_reusejp_355_;
}
else
{
lean_object* v_reuseFailAlloc_358_; 
v_reuseFailAlloc_358_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_358_, 0, v___x_354_);
v___x_356_ = v_reuseFailAlloc_358_;
goto v_reusejp_355_;
}
v_reusejp_355_:
{
lean_object* v___x_357_; 
v___x_357_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_357_, 0, v___x_356_);
return v___x_357_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__0___boxed(lean_object* v_x_360_, lean_object* v___y_361_){
_start:
{
lean_object* v_res_362_; 
v_res_362_ = l_Std_Async_UDP_Socket_recvSelector___lam__0(v_x_360_);
return v_res_362_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__1(lean_object* v_x_367_){
_start:
{
if (lean_ptr_tag(v_x_367_) == 0)
{
lean_object* v_a_369_; lean_object* v___x_371_; uint8_t v_isShared_372_; uint8_t v_isSharedCheck_377_; 
v_a_369_ = lean_ctor_get(v_x_367_, 0);
v_isSharedCheck_377_ = !lean_is_exclusive(v_x_367_);
if (v_isSharedCheck_377_ == 0)
{
v___x_371_ = v_x_367_;
v_isShared_372_ = v_isSharedCheck_377_;
goto v_resetjp_370_;
}
else
{
lean_inc(v_a_369_);
lean_dec(v_x_367_);
v___x_371_ = lean_box(0);
v_isShared_372_ = v_isSharedCheck_377_;
goto v_resetjp_370_;
}
v_resetjp_370_:
{
lean_object* v___x_374_; 
if (v_isShared_372_ == 0)
{
v___x_374_ = v___x_371_;
goto v_reusejp_373_;
}
else
{
lean_object* v_reuseFailAlloc_376_; 
v_reuseFailAlloc_376_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_376_, 0, v_a_369_);
v___x_374_ = v_reuseFailAlloc_376_;
goto v_reusejp_373_;
}
v_reusejp_373_:
{
lean_object* v___x_375_; 
v___x_375_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_375_, 0, v___x_374_);
return v___x_375_;
}
}
}
else
{
lean_object* v___x_378_; 
lean_dec_ref_known(v_x_367_, 1);
v___x_378_ = ((lean_object*)(l_Std_Async_UDP_Socket_recvSelector___lam__1___closed__1));
return v___x_378_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__1___boxed(lean_object* v_x_379_, lean_object* v___y_380_){
_start:
{
lean_object* v_res_381_; 
v_res_381_ = l_Std_Async_UDP_Socket_recvSelector___lam__1(v_x_379_);
return v_res_381_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__2(lean_object* v_s_382_){
_start:
{
lean_object* v_val_385_; lean_object* v___x_387_; 
v___x_387_ = lean_uv_udp_cancel_recv(v_s_382_);
if (lean_ptr_tag(v___x_387_) == 0)
{
lean_object* v_a_388_; lean_object* v___x_390_; uint8_t v_isShared_391_; uint8_t v_isSharedCheck_395_; 
v_a_388_ = lean_ctor_get(v___x_387_, 0);
v_isSharedCheck_395_ = !lean_is_exclusive(v___x_387_);
if (v_isSharedCheck_395_ == 0)
{
v___x_390_ = v___x_387_;
v_isShared_391_ = v_isSharedCheck_395_;
goto v_resetjp_389_;
}
else
{
lean_inc(v_a_388_);
lean_dec(v___x_387_);
v___x_390_ = lean_box(0);
v_isShared_391_ = v_isSharedCheck_395_;
goto v_resetjp_389_;
}
v_resetjp_389_:
{
lean_object* v___x_393_; 
if (v_isShared_391_ == 0)
{
lean_ctor_set_tag(v___x_390_, 1);
v___x_393_ = v___x_390_;
goto v_reusejp_392_;
}
else
{
lean_object* v_reuseFailAlloc_394_; 
v_reuseFailAlloc_394_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_394_, 0, v_a_388_);
v___x_393_ = v_reuseFailAlloc_394_;
goto v_reusejp_392_;
}
v_reusejp_392_:
{
v_val_385_ = v___x_393_;
goto v___jp_384_;
}
}
}
else
{
lean_object* v_a_396_; lean_object* v___x_398_; uint8_t v_isShared_399_; uint8_t v_isSharedCheck_403_; 
v_a_396_ = lean_ctor_get(v___x_387_, 0);
v_isSharedCheck_403_ = !lean_is_exclusive(v___x_387_);
if (v_isSharedCheck_403_ == 0)
{
v___x_398_ = v___x_387_;
v_isShared_399_ = v_isSharedCheck_403_;
goto v_resetjp_397_;
}
else
{
lean_inc(v_a_396_);
lean_dec(v___x_387_);
v___x_398_ = lean_box(0);
v_isShared_399_ = v_isSharedCheck_403_;
goto v_resetjp_397_;
}
v_resetjp_397_:
{
lean_object* v___x_401_; 
if (v_isShared_399_ == 0)
{
lean_ctor_set_tag(v___x_398_, 0);
v___x_401_ = v___x_398_;
goto v_reusejp_400_;
}
else
{
lean_object* v_reuseFailAlloc_402_; 
v_reuseFailAlloc_402_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_402_, 0, v_a_396_);
v___x_401_ = v_reuseFailAlloc_402_;
goto v_reusejp_400_;
}
v_reusejp_400_:
{
v_val_385_ = v___x_401_;
goto v___jp_384_;
}
}
}
v___jp_384_:
{
lean_object* v___x_386_; 
v___x_386_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_386_, 0, v_val_385_);
return v___x_386_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__2___boxed(lean_object* v_s_404_, lean_object* v___y_405_){
_start:
{
lean_object* v_res_406_; 
v_res_406_ = l_Std_Async_UDP_Socket_recvSelector___lam__2(v_s_404_);
lean_dec(v_s_404_);
return v_res_406_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_UDP_Socket_recvSelector___lam__3(lean_object* v___x_407_){
_start:
{
uint8_t v_tag_409_; 
v_tag_409_ = 0;
struct lean_results_1 _res = {v___x_407_, v_tag_409_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__3___boxed(lean_object* v___x_410_, lean_object* v___y_411_){
_start:
{
lean_object* v_res_412_; 
{
struct lean_results_1 _res = l_Std_Async_UDP_Socket_recvSelector___lam__3(v___x_410_);
v_res_412_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_412_, 0, _res.v0);
}
return v_res_412_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__4(lean_object* v_s_415_, uint64_t v_size_416_, lean_object* v_waiter_417_, lean_object* v_a_418_){
_start:
{
lean_object* v_a_421_; 
if (!lean_is_scalar(v_a_418_))
{
lean_object* v_val_424_; lean_object* v___x_426_; uint8_t v_isShared_427_; uint8_t v_isSharedCheck_434_; 
v_val_424_ = lean_ctor_get(v_a_418_, 0);
v_isSharedCheck_434_ = !lean_is_exclusive(v_a_418_);
if (v_isSharedCheck_434_ == 0)
{
v___x_426_ = v_a_418_;
v_isShared_427_ = v_isSharedCheck_434_;
goto v_resetjp_425_;
}
else
{
lean_inc(v_val_424_);
lean_dec(v_a_418_);
v___x_426_ = lean_box(0);
v_isShared_427_ = v_isSharedCheck_434_;
goto v_resetjp_425_;
}
v_resetjp_425_:
{
lean_object* v___f_428_; lean_object* v___y_429_; uint8_t v___y_430_; 
v___f_428_ = ((lean_object*)(l_Std_Async_UDP_Socket_recvSelector___lam__4___closed__0));
{
struct lean_results_1 _res = l_Std_Async_Waiter_race___at___00Std_Async_UDP_Socket_recvSelector_spec__1(v_val_424_, v_s_415_, v_size_416_, v_waiter_417_, v___f_428_);
v___y_429_ = _res.v0;
v___y_430_ = _res.v1;
}
lean_dec(v_val_424_);
if (v___y_430_ == 0)
{
lean_del_object(v___x_426_);
v_a_421_ = v___y_429_;
goto v___jp_420_;
}
else
{
lean_object* v___x_432_; 
if (v_isShared_427_ == 0)
{
lean_ctor_set_tag(v___x_426_, 0);
lean_ctor_set(v___x_426_, 0, v___y_429_);
v___x_432_ = v___x_426_;
goto v_reusejp_431_;
}
else
{
lean_object* v_reuseFailAlloc_433_; 
v_reuseFailAlloc_433_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_433_, 0, v___y_429_);
v___x_432_ = v_reuseFailAlloc_433_;
goto v_reusejp_431_;
}
v_reusejp_431_:
{
return v___x_432_;
}
}
}
}
else
{
lean_object* v___x_423_; 
lean_dec_ref(v_waiter_417_);
v___x_423_ = lean_box(0);
v_a_421_ = v___x_423_;
goto v___jp_420_;
}
v___jp_420_:
{
lean_object* v___x_422_; 
v___x_422_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_422_, 0, v_a_421_);
return v___x_422_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__4___boxed(lean_object* v_s_435_, lean_object* v_size_436_, lean_object* v_waiter_437_, lean_object* v_a_438_, lean_object* v___y_439_){
_start:
{
uint64_t v_size_boxed_440_; lean_object* v_res_441_; 
v_size_boxed_440_ = lean_unbox_uint64(v_size_436_);
lean_dec_ref(v_size_436_);
v_res_441_ = l_Std_Async_UDP_Socket_recvSelector___lam__4(v_s_435_, v_size_boxed_440_, v_waiter_437_, v_a_438_);
lean_dec(v_s_435_);
return v_res_441_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__5(lean_object* v___f_446_, lean_object* v_x_447_){
_start:
{
if (lean_ptr_tag(v_x_447_) == 0)
{
lean_object* v_a_449_; lean_object* v___x_451_; uint8_t v_isShared_452_; uint8_t v_isSharedCheck_457_; 
lean_dec_ref(v___f_446_);
v_a_449_ = lean_ctor_get(v_x_447_, 0);
v_isSharedCheck_457_ = !lean_is_exclusive(v_x_447_);
if (v_isSharedCheck_457_ == 0)
{
v___x_451_ = v_x_447_;
v_isShared_452_ = v_isSharedCheck_457_;
goto v_resetjp_450_;
}
else
{
lean_inc(v_a_449_);
lean_dec(v_x_447_);
v___x_451_ = lean_box(0);
v_isShared_452_ = v_isSharedCheck_457_;
goto v_resetjp_450_;
}
v_resetjp_450_:
{
lean_object* v___x_454_; 
if (v_isShared_452_ == 0)
{
v___x_454_ = v___x_451_;
goto v_reusejp_453_;
}
else
{
lean_object* v_reuseFailAlloc_456_; 
v_reuseFailAlloc_456_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_456_, 0, v_a_449_);
v___x_454_ = v_reuseFailAlloc_456_;
goto v_reusejp_453_;
}
v_reusejp_453_:
{
lean_object* v___x_455_; 
v___x_455_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_455_, 0, v___x_454_);
return v___x_455_;
}
}
}
else
{
lean_object* v_a_458_; lean_object* v___x_459_; lean_object* v___x_460_; uint8_t v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; 
v_a_458_ = lean_ctor_get(v_x_447_, 0);
lean_inc(v_a_458_);
lean_dec_ref_known(v_x_447_, 1);
v___x_459_ = lean_io_promise_result_opt(v_a_458_);
lean_dec(v_a_458_);
v___x_460_ = lean_unsigned_to_nat(0u);
v___x_461_ = 0;
v___x_462_ = lean_io_map_task(v___f_446_, v___x_459_, v___x_460_, v___x_461_);
lean_dec_ref(v___x_462_);
v___x_463_ = ((lean_object*)(l_Std_Async_UDP_Socket_recvSelector___lam__5___closed__1));
return v___x_463_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__5___boxed(lean_object* v___f_464_, lean_object* v_x_465_, lean_object* v___y_466_){
_start:
{
lean_object* v_res_467_; 
v_res_467_ = l_Std_Async_UDP_Socket_recvSelector___lam__5(v___f_464_, v_x_465_);
return v_res_467_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__6(lean_object* v_s_468_, uint64_t v_size_469_, lean_object* v_waiter_470_){
_start:
{
lean_object* v___x_472_; lean_object* v___f_473_; lean_object* v___f_474_; lean_object* v___x_475_; uint8_t v___x_476_; lean_object* v_val_478_; lean_object* v___x_481_; 
v___x_472_ = lean_box_uint64(v_size_469_);
lean_inc(v_s_468_);
v___f_473_ = lean_alloc_closure((void*)(l_Std_Async_UDP_Socket_recvSelector___lam__4___boxed), 5, 3);
lean_closure_set(v___f_473_, 0, v_s_468_);
lean_closure_set(v___f_473_, 1, v___x_472_);
lean_closure_set(v___f_473_, 2, v_waiter_470_);
v___f_474_ = lean_alloc_closure((void*)(l_Std_Async_UDP_Socket_recvSelector___lam__5___boxed), 3, 1);
lean_closure_set(v___f_474_, 0, v___f_473_);
v___x_475_ = lean_unsigned_to_nat(0u);
v___x_476_ = 0;
v___x_481_ = lean_uv_udp_wait_readable(v_s_468_);
lean_dec(v_s_468_);
if (lean_ptr_tag(v___x_481_) == 0)
{
lean_object* v_a_482_; lean_object* v___x_484_; uint8_t v_isShared_485_; uint8_t v_isSharedCheck_489_; 
v_a_482_ = lean_ctor_get(v___x_481_, 0);
v_isSharedCheck_489_ = !lean_is_exclusive(v___x_481_);
if (v_isSharedCheck_489_ == 0)
{
v___x_484_ = v___x_481_;
v_isShared_485_ = v_isSharedCheck_489_;
goto v_resetjp_483_;
}
else
{
lean_inc(v_a_482_);
lean_dec(v___x_481_);
v___x_484_ = lean_box(0);
v_isShared_485_ = v_isSharedCheck_489_;
goto v_resetjp_483_;
}
v_resetjp_483_:
{
lean_object* v___x_487_; 
if (v_isShared_485_ == 0)
{
lean_ctor_set_tag(v___x_484_, 1);
v___x_487_ = v___x_484_;
goto v_reusejp_486_;
}
else
{
lean_object* v_reuseFailAlloc_488_; 
v_reuseFailAlloc_488_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_488_, 0, v_a_482_);
v___x_487_ = v_reuseFailAlloc_488_;
goto v_reusejp_486_;
}
v_reusejp_486_:
{
v_val_478_ = v___x_487_;
goto v___jp_477_;
}
}
}
else
{
lean_object* v_a_490_; lean_object* v___x_492_; uint8_t v_isShared_493_; uint8_t v_isSharedCheck_497_; 
v_a_490_ = lean_ctor_get(v___x_481_, 0);
v_isSharedCheck_497_ = !lean_is_exclusive(v___x_481_);
if (v_isSharedCheck_497_ == 0)
{
v___x_492_ = v___x_481_;
v_isShared_493_ = v_isSharedCheck_497_;
goto v_resetjp_491_;
}
else
{
lean_inc(v_a_490_);
lean_dec(v___x_481_);
v___x_492_ = lean_box(0);
v_isShared_493_ = v_isSharedCheck_497_;
goto v_resetjp_491_;
}
v_resetjp_491_:
{
lean_object* v___x_495_; 
if (v_isShared_493_ == 0)
{
lean_ctor_set_tag(v___x_492_, 0);
v___x_495_ = v___x_492_;
goto v_reusejp_494_;
}
else
{
lean_object* v_reuseFailAlloc_496_; 
v_reuseFailAlloc_496_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_496_, 0, v_a_490_);
v___x_495_ = v_reuseFailAlloc_496_;
goto v_reusejp_494_;
}
v_reusejp_494_:
{
v_val_478_ = v___x_495_;
goto v___jp_477_;
}
}
}
v___jp_477_:
{
lean_object* v___x_479_; lean_object* v___x_480_; 
v___x_479_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_479_, 0, v_val_478_);
v___x_480_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_475_, v___x_476_, v___x_479_, v___f_474_);
return v___x_480_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__6___boxed(lean_object* v_s_498_, lean_object* v_size_499_, lean_object* v_waiter_500_, lean_object* v___y_501_){
_start:
{
uint64_t v_size_boxed_502_; lean_object* v_res_503_; 
v_size_boxed_502_ = lean_unbox_uint64(v_size_499_);
lean_dec_ref(v_size_499_);
v_res_503_ = l_Std_Async_UDP_Socket_recvSelector___lam__6(v_s_498_, v_size_boxed_502_, v_waiter_500_);
return v_res_503_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__8(lean_object* v___f_504_, lean_object* v___x_505_, uint8_t v_a_506_, lean_object* v_x_507_){
_start:
{
if (lean_ptr_tag(v_x_507_) == 0)
{
lean_object* v_a_509_; lean_object* v___x_511_; uint8_t v_isShared_512_; uint8_t v_isSharedCheck_517_; 
lean_dec(v___x_505_);
lean_dec_ref(v___f_504_);
v_a_509_ = lean_ctor_get(v_x_507_, 0);
v_isSharedCheck_517_ = !lean_is_exclusive(v_x_507_);
if (v_isSharedCheck_517_ == 0)
{
v___x_511_ = v_x_507_;
v_isShared_512_ = v_isSharedCheck_517_;
goto v_resetjp_510_;
}
else
{
lean_inc(v_a_509_);
lean_dec(v_x_507_);
v___x_511_ = lean_box(0);
v_isShared_512_ = v_isSharedCheck_517_;
goto v_resetjp_510_;
}
v_resetjp_510_:
{
lean_object* v___x_514_; 
if (v_isShared_512_ == 0)
{
v___x_514_ = v___x_511_;
goto v_reusejp_513_;
}
else
{
lean_object* v_reuseFailAlloc_516_; 
v_reuseFailAlloc_516_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_516_, 0, v_a_509_);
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
else
{
lean_object* v_a_518_; 
v_a_518_ = lean_ctor_get(v_x_507_, 0);
lean_inc(v_a_518_);
lean_dec_ref_known(v_x_507_, 1);
if (lean_obj_tag(v_a_518_) == 0)
{
lean_object* v_a_519_; lean_object* v___x_521_; uint8_t v_isShared_522_; uint8_t v_isSharedCheck_527_; 
lean_dec(v___x_505_);
lean_dec_ref(v___f_504_);
v_a_519_ = lean_ctor_get(v_a_518_, 0);
v_isSharedCheck_527_ = !lean_is_exclusive(v_a_518_);
if (v_isSharedCheck_527_ == 0)
{
v___x_521_ = v_a_518_;
v_isShared_522_ = v_isSharedCheck_527_;
goto v_resetjp_520_;
}
else
{
lean_inc(v_a_519_);
lean_dec(v_a_518_);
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
lean_object* v_a_528_; lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; 
v_a_528_ = lean_ctor_get(v_a_518_, 0);
lean_inc(v_a_528_);
lean_dec_ref_known(v_a_518_, 1);
v___x_529_ = lean_io_promise_result_opt(v_a_528_);
lean_dec(v_a_528_);
v___x_530_ = lean_task_map(v___f_504_, v___x_529_, v___x_505_, v_a_506_);
v___x_531_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_531_, 0, v___x_530_);
return v___x_531_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__8___boxed(lean_object* v___f_532_, lean_object* v___x_533_, lean_object* v_a_534_, lean_object* v_x_535_, lean_object* v___y_536_){
_start:
{
uint8_t v_a_2582__boxed_537_; lean_object* v_res_538_; 
v_a_2582__boxed_537_ = lean_unbox(v_a_534_);
v_res_538_ = l_Std_Async_UDP_Socket_recvSelector___lam__8(v___f_532_, v___x_533_, v_a_2582__boxed_537_, v_x_535_);
return v_res_538_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__7(lean_object* v___f_539_, lean_object* v_s_540_, lean_object* v___f_541_, uint64_t v_size_542_, lean_object* v_x_543_){
_start:
{
if (lean_ptr_tag(v_x_543_) == 0)
{
lean_object* v_a_545_; lean_object* v___x_547_; uint8_t v_isShared_548_; uint8_t v_isSharedCheck_553_; 
lean_dec_ref(v___f_541_);
lean_dec_ref(v___f_539_);
v_a_545_ = lean_ctor_get(v_x_543_, 0);
v_isSharedCheck_553_ = !lean_is_exclusive(v_x_543_);
if (v_isSharedCheck_553_ == 0)
{
v___x_547_ = v_x_543_;
v_isShared_548_ = v_isSharedCheck_553_;
goto v_resetjp_546_;
}
else
{
lean_inc(v_a_545_);
lean_dec(v_x_543_);
v___x_547_ = lean_box(0);
v_isShared_548_ = v_isSharedCheck_553_;
goto v_resetjp_546_;
}
v_resetjp_546_:
{
lean_object* v___x_550_; 
if (v_isShared_548_ == 0)
{
v___x_550_ = v___x_547_;
goto v_reusejp_549_;
}
else
{
lean_object* v_reuseFailAlloc_552_; 
v_reuseFailAlloc_552_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_552_, 0, v_a_545_);
v___x_550_ = v_reuseFailAlloc_552_;
goto v_reusejp_549_;
}
v_reusejp_549_:
{
lean_object* v___x_551_; 
v___x_551_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_551_, 0, v___x_550_);
return v___x_551_;
}
}
}
else
{
lean_object* v_a_554_; lean_object* v___x_556_; uint8_t v_isShared_557_; uint8_t v_isSharedCheck_603_; 
v_a_554_ = lean_ctor_get(v_x_543_, 0);
v_isSharedCheck_603_ = !lean_is_exclusive(v_x_543_);
if (v_isSharedCheck_603_ == 0)
{
v___x_556_ = v_x_543_;
v_isShared_557_ = v_isSharedCheck_603_;
goto v_resetjp_555_;
}
else
{
lean_inc(v_a_554_);
lean_dec(v_x_543_);
v___x_556_ = lean_box(0);
v_isShared_557_ = v_isSharedCheck_603_;
goto v_resetjp_555_;
}
v_resetjp_555_:
{
uint8_t v___x_558_; 
v___x_558_ = lean_unbox(v_a_554_);
if (v___x_558_ == 0)
{
lean_object* v___x_559_; lean_object* v_val_561_; lean_object* v___x_565_; 
lean_dec_ref(v___f_541_);
v___x_559_ = lean_unsigned_to_nat(0u);
v___x_565_ = lean_uv_udp_cancel_recv(v_s_540_);
if (lean_ptr_tag(v___x_565_) == 0)
{
lean_object* v_a_566_; lean_object* v___x_568_; 
v_a_566_ = lean_ctor_get(v___x_565_, 0);
lean_inc(v_a_566_);
lean_dec_ref_known(v___x_565_, 1);
if (v_isShared_557_ == 0)
{
lean_ctor_set(v___x_556_, 0, v_a_566_);
v___x_568_ = v___x_556_;
goto v_reusejp_567_;
}
else
{
lean_object* v_reuseFailAlloc_569_; 
v_reuseFailAlloc_569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_569_, 0, v_a_566_);
v___x_568_ = v_reuseFailAlloc_569_;
goto v_reusejp_567_;
}
v_reusejp_567_:
{
v_val_561_ = v___x_568_;
goto v___jp_560_;
}
}
else
{
lean_object* v_a_570_; lean_object* v___x_572_; 
v_a_570_ = lean_ctor_get(v___x_565_, 0);
lean_inc(v_a_570_);
lean_dec_ref_known(v___x_565_, 1);
if (v_isShared_557_ == 0)
{
lean_ctor_set_tag(v___x_556_, 0);
lean_ctor_set(v___x_556_, 0, v_a_570_);
v___x_572_ = v___x_556_;
goto v_reusejp_571_;
}
else
{
lean_object* v_reuseFailAlloc_573_; 
v_reuseFailAlloc_573_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_573_, 0, v_a_570_);
v___x_572_ = v_reuseFailAlloc_573_;
goto v_reusejp_571_;
}
v_reusejp_571_:
{
v_val_561_ = v___x_572_;
goto v___jp_560_;
}
}
v___jp_560_:
{
lean_object* v___x_562_; uint8_t v___x_563_; lean_object* v___x_564_; 
v___x_562_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_562_, 0, v_val_561_);
v___x_563_ = lean_unbox(v_a_554_);
lean_dec(v_a_554_);
v___x_564_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_559_, v___x_563_, v___x_562_, v___f_539_);
return v___x_564_;
}
}
else
{
lean_object* v___x_574_; uint8_t v___x_575_; lean_object* v___f_576_; lean_object* v___f_577_; lean_object* v_val_579_; lean_object* v___x_586_; 
lean_dec_ref(v___f_539_);
v___x_574_ = lean_unsigned_to_nat(0u);
v___x_575_ = 0;
v___f_576_ = ((lean_object*)(l_Std_Async_UDP_Socket_recv___closed__0));
v___f_577_ = lean_alloc_closure((void*)(l_Std_Async_UDP_Socket_recvSelector___lam__8___boxed), 5, 3);
lean_closure_set(v___f_577_, 0, v___f_576_);
lean_closure_set(v___f_577_, 1, v___x_574_);
lean_closure_set(v___f_577_, 2, v_a_554_);
v___x_586_ = lean_uv_udp_recv(v_s_540_, v_size_542_);
if (lean_ptr_tag(v___x_586_) == 0)
{
lean_object* v_a_587_; lean_object* v___x_589_; uint8_t v_isShared_590_; uint8_t v_isSharedCheck_594_; 
v_a_587_ = lean_ctor_get(v___x_586_, 0);
v_isSharedCheck_594_ = !lean_is_exclusive(v___x_586_);
if (v_isSharedCheck_594_ == 0)
{
v___x_589_ = v___x_586_;
v_isShared_590_ = v_isSharedCheck_594_;
goto v_resetjp_588_;
}
else
{
lean_inc(v_a_587_);
lean_dec(v___x_586_);
v___x_589_ = lean_box(0);
v_isShared_590_ = v_isSharedCheck_594_;
goto v_resetjp_588_;
}
v_resetjp_588_:
{
lean_object* v___x_592_; 
if (v_isShared_590_ == 0)
{
lean_ctor_set_tag(v___x_589_, 1);
v___x_592_ = v___x_589_;
goto v_reusejp_591_;
}
else
{
lean_object* v_reuseFailAlloc_593_; 
v_reuseFailAlloc_593_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_593_, 0, v_a_587_);
v___x_592_ = v_reuseFailAlloc_593_;
goto v_reusejp_591_;
}
v_reusejp_591_:
{
v_val_579_ = v___x_592_;
goto v___jp_578_;
}
}
}
else
{
lean_object* v_a_595_; lean_object* v___x_597_; uint8_t v_isShared_598_; uint8_t v_isSharedCheck_602_; 
v_a_595_ = lean_ctor_get(v___x_586_, 0);
v_isSharedCheck_602_ = !lean_is_exclusive(v___x_586_);
if (v_isSharedCheck_602_ == 0)
{
v___x_597_ = v___x_586_;
v_isShared_598_ = v_isSharedCheck_602_;
goto v_resetjp_596_;
}
else
{
lean_inc(v_a_595_);
lean_dec(v___x_586_);
v___x_597_ = lean_box(0);
v_isShared_598_ = v_isSharedCheck_602_;
goto v_resetjp_596_;
}
v_resetjp_596_:
{
lean_object* v___x_600_; 
if (v_isShared_598_ == 0)
{
lean_ctor_set_tag(v___x_597_, 0);
v___x_600_ = v___x_597_;
goto v_reusejp_599_;
}
else
{
lean_object* v_reuseFailAlloc_601_; 
v_reuseFailAlloc_601_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_601_, 0, v_a_595_);
v___x_600_ = v_reuseFailAlloc_601_;
goto v_reusejp_599_;
}
v_reusejp_599_:
{
v_val_579_ = v___x_600_;
goto v___jp_578_;
}
}
}
v___jp_578_:
{
lean_object* v___x_581_; 
if (v_isShared_557_ == 0)
{
lean_ctor_set(v___x_556_, 0, v_val_579_);
v___x_581_ = v___x_556_;
goto v_reusejp_580_;
}
else
{
lean_object* v_reuseFailAlloc_585_; 
v_reuseFailAlloc_585_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_585_, 0, v_val_579_);
v___x_581_ = v_reuseFailAlloc_585_;
goto v_reusejp_580_;
}
v_reusejp_580_:
{
lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; 
v___x_582_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_582_, 0, v___x_581_);
v___x_583_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_574_, v___x_575_, v___x_582_, v___f_577_);
v___x_584_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_574_, v___x_575_, v___x_583_, v___f_541_);
return v___x_584_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__7___boxed(lean_object* v___f_604_, lean_object* v_s_605_, lean_object* v___f_606_, lean_object* v_size_607_, lean_object* v_x_608_, lean_object* v___y_609_){
_start:
{
uint64_t v_size_boxed_610_; lean_object* v_res_611_; 
v_size_boxed_610_ = lean_unbox_uint64(v_size_607_);
lean_dec_ref(v_size_607_);
v_res_611_ = l_Std_Async_UDP_Socket_recvSelector___lam__7(v___f_604_, v_s_605_, v___f_606_, v_size_boxed_610_, v_x_608_);
lean_dec(v_s_605_);
return v_res_611_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__9(lean_object* v___f_612_, lean_object* v_x_613_){
_start:
{
if (lean_ptr_tag(v_x_613_) == 0)
{
lean_object* v_a_615_; lean_object* v___x_617_; uint8_t v_isShared_618_; uint8_t v_isSharedCheck_623_; 
lean_dec_ref(v___f_612_);
v_a_615_ = lean_ctor_get(v_x_613_, 0);
v_isSharedCheck_623_ = !lean_is_exclusive(v_x_613_);
if (v_isSharedCheck_623_ == 0)
{
v___x_617_ = v_x_613_;
v_isShared_618_ = v_isSharedCheck_623_;
goto v_resetjp_616_;
}
else
{
lean_inc(v_a_615_);
lean_dec(v_x_613_);
v___x_617_ = lean_box(0);
v_isShared_618_ = v_isSharedCheck_623_;
goto v_resetjp_616_;
}
v_resetjp_616_:
{
lean_object* v___x_620_; 
if (v_isShared_618_ == 0)
{
v___x_620_ = v___x_617_;
goto v_reusejp_619_;
}
else
{
lean_object* v_reuseFailAlloc_622_; 
v_reuseFailAlloc_622_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_622_, 0, v_a_615_);
v___x_620_ = v_reuseFailAlloc_622_;
goto v_reusejp_619_;
}
v_reusejp_619_:
{
lean_object* v___x_621_; 
v___x_621_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_621_, 0, v___x_620_);
return v___x_621_;
}
}
}
else
{
lean_object* v_a_624_; lean_object* v___x_626_; uint8_t v_isShared_627_; uint8_t v_isSharedCheck_637_; 
v_a_624_ = lean_ctor_get(v_x_613_, 0);
v_isSharedCheck_637_ = !lean_is_exclusive(v_x_613_);
if (v_isSharedCheck_637_ == 0)
{
v___x_626_ = v_x_613_;
v_isShared_627_ = v_isSharedCheck_637_;
goto v_resetjp_625_;
}
else
{
lean_inc(v_a_624_);
lean_dec(v_x_613_);
v___x_626_ = lean_box(0);
v_isShared_627_ = v_isSharedCheck_637_;
goto v_resetjp_625_;
}
v_resetjp_625_:
{
lean_object* v___x_628_; uint8_t v___x_629_; uint8_t v___x_630_; lean_object* v___x_631_; lean_object* v___x_633_; 
v___x_628_ = lean_unsigned_to_nat(0u);
v___x_629_ = 0;
v___x_630_ = l_IO_Promise_isResolved___redArg(v_a_624_);
lean_dec(v_a_624_);
v___x_631_ = lean_box(v___x_630_);
if (v_isShared_627_ == 0)
{
lean_ctor_set(v___x_626_, 0, v___x_631_);
v___x_633_ = v___x_626_;
goto v_reusejp_632_;
}
else
{
lean_object* v_reuseFailAlloc_636_; 
v_reuseFailAlloc_636_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_636_, 0, v___x_631_);
v___x_633_ = v_reuseFailAlloc_636_;
goto v_reusejp_632_;
}
v_reusejp_632_:
{
lean_object* v___x_634_; lean_object* v___x_635_; 
v___x_634_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_634_, 0, v___x_633_);
v___x_635_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_628_, v___x_629_, v___x_634_, v___f_612_);
return v___x_635_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__9___boxed(lean_object* v___f_638_, lean_object* v_x_639_, lean_object* v___y_640_){
_start:
{
lean_object* v_res_641_; 
v_res_641_ = l_Std_Async_UDP_Socket_recvSelector___lam__9(v___f_638_, v_x_639_);
return v_res_641_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__10(lean_object* v___f_642_, lean_object* v_s_643_){
_start:
{
lean_object* v___x_645_; uint8_t v___x_646_; lean_object* v_val_648_; lean_object* v___x_651_; 
v___x_645_ = lean_unsigned_to_nat(0u);
v___x_646_ = 0;
v___x_651_ = lean_uv_udp_wait_readable(v_s_643_);
if (lean_ptr_tag(v___x_651_) == 0)
{
lean_object* v_a_652_; lean_object* v___x_654_; uint8_t v_isShared_655_; uint8_t v_isSharedCheck_659_; 
v_a_652_ = lean_ctor_get(v___x_651_, 0);
v_isSharedCheck_659_ = !lean_is_exclusive(v___x_651_);
if (v_isSharedCheck_659_ == 0)
{
v___x_654_ = v___x_651_;
v_isShared_655_ = v_isSharedCheck_659_;
goto v_resetjp_653_;
}
else
{
lean_inc(v_a_652_);
lean_dec(v___x_651_);
v___x_654_ = lean_box(0);
v_isShared_655_ = v_isSharedCheck_659_;
goto v_resetjp_653_;
}
v_resetjp_653_:
{
lean_object* v___x_657_; 
if (v_isShared_655_ == 0)
{
lean_ctor_set_tag(v___x_654_, 1);
v___x_657_ = v___x_654_;
goto v_reusejp_656_;
}
else
{
lean_object* v_reuseFailAlloc_658_; 
v_reuseFailAlloc_658_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_658_, 0, v_a_652_);
v___x_657_ = v_reuseFailAlloc_658_;
goto v_reusejp_656_;
}
v_reusejp_656_:
{
v_val_648_ = v___x_657_;
goto v___jp_647_;
}
}
}
else
{
lean_object* v_a_660_; lean_object* v___x_662_; uint8_t v_isShared_663_; uint8_t v_isSharedCheck_667_; 
v_a_660_ = lean_ctor_get(v___x_651_, 0);
v_isSharedCheck_667_ = !lean_is_exclusive(v___x_651_);
if (v_isSharedCheck_667_ == 0)
{
v___x_662_ = v___x_651_;
v_isShared_663_ = v_isSharedCheck_667_;
goto v_resetjp_661_;
}
else
{
lean_inc(v_a_660_);
lean_dec(v___x_651_);
v___x_662_ = lean_box(0);
v_isShared_663_ = v_isSharedCheck_667_;
goto v_resetjp_661_;
}
v_resetjp_661_:
{
lean_object* v___x_665_; 
if (v_isShared_663_ == 0)
{
lean_ctor_set_tag(v___x_662_, 0);
v___x_665_ = v___x_662_;
goto v_reusejp_664_;
}
else
{
lean_object* v_reuseFailAlloc_666_; 
v_reuseFailAlloc_666_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_666_, 0, v_a_660_);
v___x_665_ = v_reuseFailAlloc_666_;
goto v_reusejp_664_;
}
v_reusejp_664_:
{
v_val_648_ = v___x_665_;
goto v___jp_647_;
}
}
}
v___jp_647_:
{
lean_object* v___x_649_; lean_object* v___x_650_; 
v___x_649_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_649_, 0, v_val_648_);
v___x_650_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_645_, v___x_646_, v___x_649_, v___f_642_);
return v___x_650_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___lam__10___boxed(lean_object* v___f_668_, lean_object* v_s_669_, lean_object* v___y_670_){
_start:
{
lean_object* v_res_671_; 
v_res_671_ = l_Std_Async_UDP_Socket_recvSelector___lam__10(v___f_668_, v_s_669_);
lean_dec(v_s_669_);
return v_res_671_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector(lean_object* v_s_674_, uint64_t v_size_675_){
_start:
{
lean_object* v___f_676_; lean_object* v___f_677_; lean_object* v___f_678_; lean_object* v___x_679_; lean_object* v___f_680_; lean_object* v___x_681_; lean_object* v___f_682_; lean_object* v___f_683_; lean_object* v___f_684_; lean_object* v___x_685_; 
v___f_676_ = ((lean_object*)(l_Std_Async_UDP_Socket_recvSelector___closed__0));
v___f_677_ = ((lean_object*)(l_Std_Async_UDP_Socket_recvSelector___closed__1));
lean_inc_n(v_s_674_, 3);
v___f_678_ = lean_alloc_closure((void*)(l_Std_Async_UDP_Socket_recvSelector___lam__2___boxed), 2, 1);
lean_closure_set(v___f_678_, 0, v_s_674_);
v___x_679_ = lean_box_uint64(v_size_675_);
v___f_680_ = lean_alloc_closure((void*)(l_Std_Async_UDP_Socket_recvSelector___lam__6___boxed), 4, 2);
lean_closure_set(v___f_680_, 0, v_s_674_);
lean_closure_set(v___f_680_, 1, v___x_679_);
v___x_681_ = lean_box_uint64(v_size_675_);
v___f_682_ = lean_alloc_closure((void*)(l_Std_Async_UDP_Socket_recvSelector___lam__7___boxed), 6, 4);
lean_closure_set(v___f_682_, 0, v___f_677_);
lean_closure_set(v___f_682_, 1, v_s_674_);
lean_closure_set(v___f_682_, 2, v___f_676_);
lean_closure_set(v___f_682_, 3, v___x_681_);
v___f_683_ = lean_alloc_closure((void*)(l_Std_Async_UDP_Socket_recvSelector___lam__9___boxed), 3, 1);
lean_closure_set(v___f_683_, 0, v___f_682_);
v___f_684_ = lean_alloc_closure((void*)(l_Std_Async_UDP_Socket_recvSelector___lam__10___boxed), 3, 2);
lean_closure_set(v___f_684_, 0, v___f_683_);
lean_closure_set(v___f_684_, 1, v_s_674_);
v___x_685_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_685_, 0, v___f_684_);
lean_ctor_set(v___x_685_, 1, v___f_680_);
lean_ctor_set(v___x_685_, 2, v___f_678_);
return v___x_685_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_recvSelector___boxed(lean_object* v_s_686_, lean_object* v_size_687_){
_start:
{
uint64_t v_size_boxed_688_; lean_object* v_res_689_; 
v_size_boxed_688_ = lean_unbox_uint64(v_size_687_);
lean_dec_ref(v_size_687_);
v_res_689_ = l_Std_Async_UDP_Socket_recvSelector(v_s_686_, v_size_boxed_688_);
return v_res_689_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_UDP_Socket_getSockName(lean_object* v_s_690_){
_start:
{
lean_object* v___x_692_; 
v___x_692_ = lean_uv_udp_getsockname(v_s_690_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_692_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_692_);
lean_dec_ref(v___x_692_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_getSockName___boxed(lean_object* v_s_693_, lean_object* v_a_694_){
_start:
{
lean_object* v_res_695_; 
{
struct lean_results_1 _res = l_Std_Async_UDP_Socket_getSockName(v_s_693_);
v_res_695_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_695_, 0, _res.v0);
}
lean_dec(v_s_693_);
return v_res_695_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_UDP_Socket_getPeerName(lean_object* v_s_696_){
_start:
{
lean_object* v___x_698_; 
v___x_698_ = lean_uv_udp_getpeername(v_s_696_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_698_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_698_);
lean_dec_ref(v___x_698_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_getPeerName___boxed(lean_object* v_s_699_, lean_object* v_a_700_){
_start:
{
lean_object* v_res_701_; 
{
struct lean_results_1 _res = l_Std_Async_UDP_Socket_getPeerName(v_s_699_);
v_res_701_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_701_, 0, _res.v0);
}
lean_dec(v_s_699_);
return v_res_701_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_UDP_Socket_setBroadcast(lean_object* v_s_702_, uint8_t v_enable_703_){
_start:
{
lean_object* v___x_705_; 
v___x_705_ = lean_uv_udp_set_broadcast(v_s_702_, v_enable_703_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_705_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_705_);
lean_dec_ref(v___x_705_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_setBroadcast___boxed(lean_object* v_s_706_, lean_object* v_enable_707_, lean_object* v_a_708_){
_start:
{
uint8_t v_enable_boxed_709_; lean_object* v_res_710_; 
v_enable_boxed_709_ = lean_unbox(v_enable_707_);
{
struct lean_results_1 _res = l_Std_Async_UDP_Socket_setBroadcast(v_s_706_, v_enable_boxed_709_);
v_res_710_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_710_, 0, _res.v0);
}
lean_dec(v_s_706_);
return v_res_710_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_UDP_Socket_setMulticastLoop(lean_object* v_s_711_, uint8_t v_enable_712_){
_start:
{
lean_object* v___x_714_; 
v___x_714_ = lean_uv_udp_set_multicast_loop(v_s_711_, v_enable_712_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_714_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_714_);
lean_dec_ref(v___x_714_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_setMulticastLoop___boxed(lean_object* v_s_715_, lean_object* v_enable_716_, lean_object* v_a_717_){
_start:
{
uint8_t v_enable_boxed_718_; lean_object* v_res_719_; 
v_enable_boxed_718_ = lean_unbox(v_enable_716_);
{
struct lean_results_1 _res = l_Std_Async_UDP_Socket_setMulticastLoop(v_s_715_, v_enable_boxed_718_);
v_res_719_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_719_, 0, _res.v0);
}
lean_dec(v_s_715_);
return v_res_719_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_UDP_Socket_setMulticastTTL(lean_object* v_s_720_, uint32_t v_ttl_721_){
_start:
{
lean_object* v___x_723_; 
v___x_723_ = lean_uv_udp_set_multicast_ttl(v_s_720_, v_ttl_721_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_723_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_723_);
lean_dec_ref(v___x_723_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_setMulticastTTL___boxed(lean_object* v_s_724_, lean_object* v_ttl_725_, lean_object* v_a_726_){
_start:
{
uint32_t v_ttl_boxed_727_; lean_object* v_res_728_; 
v_ttl_boxed_727_ = lean_unbox_uint32(v_ttl_725_);
lean_dec(v_ttl_725_);
{
struct lean_results_1 _res = l_Std_Async_UDP_Socket_setMulticastTTL(v_s_724_, v_ttl_boxed_727_);
v_res_728_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_728_, 0, _res.v0);
}
lean_dec(v_s_724_);
return v_res_728_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_UDP_Socket_setMembership(lean_object* v_s_729_, lean_object* v_multicastAddr_730_, lean_object* v_interfaceAddr_731_, uint8_t v_membership_732_){
_start:
{
if (v_membership_732_ == 0)
{
uint8_t v___x_734_; lean_object* v___x_735_; 
v___x_734_ = 0;
v___x_735_ = lean_uv_udp_set_membership(v_s_729_, v_multicastAddr_730_, v_interfaceAddr_731_, v___x_734_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_735_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_735_);
lean_dec_ref(v___x_735_);
return _res;
}
else
{
uint8_t v___x_736_; lean_object* v___x_737_; 
v___x_736_ = 1;
v___x_737_ = lean_uv_udp_set_membership(v_s_729_, v_multicastAddr_730_, v_interfaceAddr_731_, v___x_736_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_737_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_737_);
lean_dec_ref(v___x_737_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_setMembership___boxed(lean_object* v_s_738_, lean_object* v_multicastAddr_739_, lean_object* v_interfaceAddr_740_, lean_object* v_membership_741_, lean_object* v_a_742_){
_start:
{
uint8_t v_membership_boxed_743_; lean_object* v_res_744_; 
v_membership_boxed_743_ = lean_unbox(v_membership_741_);
{
struct lean_results_1 _res = l_Std_Async_UDP_Socket_setMembership(v_s_738_, v_multicastAddr_739_, v_interfaceAddr_740_, v_membership_boxed_743_);
v_res_744_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_744_, 0, _res.v0);
}
lean_dec(v_interfaceAddr_740_);
lean_dec_ref(v_multicastAddr_739_);
lean_dec(v_s_738_);
return v_res_744_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_UDP_Socket_setMulticastInterface(lean_object* v_s_745_, lean_object* v_interfaceAddr_746_){
_start:
{
lean_object* v___x_748_; 
v___x_748_ = lean_uv_udp_set_multicast_interface(v_s_745_, v_interfaceAddr_746_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_748_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_748_);
lean_dec_ref(v___x_748_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_setMulticastInterface___boxed(lean_object* v_s_749_, lean_object* v_interfaceAddr_750_, lean_object* v_a_751_){
_start:
{
lean_object* v_res_752_; 
{
struct lean_results_1 _res = l_Std_Async_UDP_Socket_setMulticastInterface(v_s_749_, v_interfaceAddr_750_);
v_res_752_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_752_, 0, _res.v0);
}
lean_dec_ref(v_interfaceAddr_750_);
lean_dec(v_s_749_);
return v_res_752_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_UDP_Socket_setTTL(lean_object* v_s_753_, uint32_t v_ttl_754_){
_start:
{
lean_object* v___x_756_; 
v___x_756_ = lean_uv_udp_set_ttl(v_s_753_, v_ttl_754_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_756_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_756_);
lean_dec_ref(v___x_756_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_UDP_Socket_setTTL___boxed(lean_object* v_s_757_, lean_object* v_ttl_758_, lean_object* v_a_759_){
_start:
{
uint32_t v_ttl_boxed_760_; lean_object* v_res_761_; 
v_ttl_boxed_760_ = lean_unbox_uint32(v_ttl_758_);
lean_dec(v_ttl_758_);
{
struct lean_results_1 _res = l_Std_Async_UDP_Socket_setTTL(v_s_757_, v_ttl_boxed_760_);
v_res_761_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_761_, 0, _res.v0);
}
lean_dec(v_s_757_);
return v_res_761_;
}
}
lean_object* runtime_initialize_Std_Time(uint8_t builtin);
lean_object* runtime_initialize_Std_Internal_UV_UDP(uint8_t builtin);
lean_object* runtime_initialize_Std_Async_Select(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Async_UDP(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Time(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Internal_UV_UDP(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Async_Select(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Async_UDP(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Time(uint8_t builtin);
lean_object* initialize_Std_Internal_UV_UDP(uint8_t builtin);
lean_object* initialize_Std_Async_Select(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Async_UDP(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Time(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Internal_UV_UDP(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Async_Select(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Async_UDP(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Async_UDP(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Async_UDP(builtin);
}
#ifdef __cplusplus
}
#endif
