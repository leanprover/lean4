// Lean compiler output
// Module: Std.Internal.UV.Timer
// Imports: public import Init.System.Promise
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
lean_object* lean_io_promise_resolve(lean_object*, lean_object*);
lean_object* lean_io_promise_new();
lean_object* lean_io_promise_result_opt(lean_object*);
lean_object* l_BaseIO_chainTask___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Internal_UV_Timer_0__Std_Internal_UV_TimerImpl;
lean_object* lean_uv_timer_mk(uint64_t, uint8_t);
LEAN_EXPORT lean_object* l_Std_Internal_UV_Timer_mk___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_uv_timer_next(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_UV_Timer_nextResult___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_UV_Timer_next___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_UV_Timer_next___lam__0___boxed(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l_Std_Internal_UV_Timer_next(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_UV_Timer_next___boxed(lean_object*, lean_object*);
lean_object* lean_uv_timer_reset(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_UV_Timer_reset___boxed(lean_object*, lean_object*);
lean_object* lean_uv_timer_stop(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_UV_Timer_stop___boxed(lean_object*, lean_object*);
lean_object* lean_uv_timer_cancel(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_UV_Timer_cancel___boxed(lean_object*, lean_object*);
static lean_object* _init_l___private_Std_Internal_UV_Timer_0__Std_Internal_UV_TimerImpl(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = lean_box(0);
return v___x_1_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_UV_Timer_mk___boxed(lean_object* v_timeout_5_, lean_object* v_repeating_6_, lean_object* v_a_00___x40___internal___hyg_7_){
_start:
{
uint64_t v_timeout_boxed_8_; uint8_t v_repeating_boxed_9_; lean_object* v_res_10_; 
v_timeout_boxed_8_ = lean_unbox_uint64(v_timeout_5_);
lean_dec_ref(v_timeout_5_);
v_repeating_boxed_9_ = lean_unbox(v_repeating_6_);
v_res_10_ = lean_uv_timer_mk(v_timeout_boxed_8_, v_repeating_boxed_9_);
return v_res_10_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_UV_Timer_nextResult___boxed(lean_object* v_timer_13_, lean_object* v_a_00___x40___internal___hyg_14_){
_start:
{
lean_object* v_res_15_; 
v_res_15_ = lean_uv_timer_next(v_timer_13_);
lean_dec(v_timer_13_);
return v_res_15_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_UV_Timer_next___lam__0(lean_object* v_val_16_, lean_object* v_r_17_){
_start:
{
if (!lean_is_scalar(v_r_17_))
{
lean_object* v___x_20_; lean_object* v___x_21_; 
v___x_20_ = lean_box(0);
v___x_21_ = lean_io_promise_resolve(v___x_20_, v_val_16_);
return v___x_21_;
}
else
{
lean_object* v___x_19_; 
v___x_19_ = lean_box(0);
return v___x_19_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_UV_Timer_next___lam__0___boxed(lean_object* v_val_22_, lean_object* v_r_23_, lean_object* v___y_24_){
_start:
{
lean_object* v_res_25_; 
v_res_25_ = l_Std_Internal_UV_Timer_next___lam__0(v_val_22_, v_r_23_);
lean_dec(v_r_23_);
lean_dec(v_val_22_);
return v_res_25_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Internal_UV_Timer_next(lean_object* v_timer_26_){
_start:
{
lean_object* v___x_28_; 
v___x_28_ = lean_uv_timer_next(v_timer_26_);
if (lean_ptr_tag(v___x_28_) == 0)
{
lean_object* v_a_29_; lean_object* v___x_30_; lean_object* v___f_31_; lean_object* v___x_32_; lean_object* v___x_33_; uint8_t v___x_34_; lean_object* v___x_35_; uint8_t v_tag_36_; 
v_a_29_ = lean_ctor_get(v___x_28_, 0);
lean_inc(v_a_29_);
lean_dec_ref_known(v___x_28_, 1);
v___x_30_ = lean_io_promise_new();
lean_inc(v___x_30_);
v___f_31_ = lean_alloc_closure((void*)(l_Std_Internal_UV_Timer_next___lam__0___boxed), 3, 1);
lean_closure_set(v___f_31_, 0, v___x_30_);
v___x_32_ = lean_io_promise_result_opt(v_a_29_);
lean_dec(v_a_29_);
v___x_33_ = lean_unsigned_to_nat(0u);
v___x_34_ = 1;
v___x_35_ = l_BaseIO_chainTask___redArg(v___x_32_, v___f_31_, v___x_33_, v___x_34_);
v_tag_36_ = 0;
struct lean_results_1 _res = {v___x_30_, v_tag_36_};
return _res;
}
else
{
lean_object* v_a_37_; uint8_t v_tag_38_; 
v_a_37_ = lean_ctor_get(v___x_28_, 0);
lean_inc(v_a_37_);
lean_dec_ref_known(v___x_28_, 1);
v_tag_38_ = 1;
struct lean_results_1 _res = {v_a_37_, v_tag_38_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_UV_Timer_next___boxed(lean_object* v_timer_39_, lean_object* v_a_40_){
_start:
{
lean_object* v_res_41_; 
{
struct lean_results_1 _res = l_Std_Internal_UV_Timer_next(v_timer_39_);
v_res_41_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_41_, 0, _res.v0);
}
lean_dec(v_timer_39_);
return v_res_41_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_UV_Timer_reset___boxed(lean_object* v_timer_44_, lean_object* v_a_00___x40___internal___hyg_45_){
_start:
{
lean_object* v_res_46_; 
v_res_46_ = lean_uv_timer_reset(v_timer_44_);
lean_dec(v_timer_44_);
return v_res_46_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_UV_Timer_stop___boxed(lean_object* v_timer_49_, lean_object* v_a_00___x40___internal___hyg_50_){
_start:
{
lean_object* v_res_51_; 
v_res_51_ = lean_uv_timer_stop(v_timer_49_);
lean_dec(v_timer_49_);
return v_res_51_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_UV_Timer_cancel___boxed(lean_object* v_timer_54_, lean_object* v_a_00___x40___internal___hyg_55_){
_start:
{
lean_object* v_res_56_; 
v_res_56_ = lean_uv_timer_cancel(v_timer_54_);
lean_dec(v_timer_54_);
return v_res_56_;
}
}
lean_object* runtime_initialize_Init_System_Promise(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Internal_UV_Timer(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_System_Promise(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Std_Internal_UV_Timer_0__Std_Internal_UV_TimerImpl = _init_l___private_Std_Internal_UV_Timer_0__Std_Internal_UV_TimerImpl();
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Internal_UV_Timer(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_System_Promise(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Internal_UV_Timer(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_System_Promise(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Internal_UV_Timer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Internal_UV_Timer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Internal_UV_Timer(builtin);
}
#ifdef __cplusplus
}
#endif
