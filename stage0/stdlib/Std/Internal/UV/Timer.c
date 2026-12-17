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
LEAN_EXPORT lean_object* l_Std_Internal_UV_Timer_next(lean_object*);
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
if (lean_obj_tag(v_r_17_) == 0)
{
lean_object* v___x_19_; 
v___x_19_ = lean_box(0);
return v___x_19_;
}
else
{
lean_object* v___x_20_; lean_object* v___x_21_; 
v___x_20_ = lean_box(0);
v___x_21_ = lean_io_promise_resolve(v___x_20_, v_val_16_);
return v___x_21_;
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
LEAN_EXPORT lean_object* l_Std_Internal_UV_Timer_next(lean_object* v_timer_26_){
_start:
{
lean_object* v___x_28_; 
v___x_28_ = lean_uv_timer_next(v_timer_26_);
if (lean_obj_tag(v___x_28_) == 0)
{
lean_object* v_a_29_; lean_object* v___x_31_; uint8_t v_isShared_32_; uint8_t v_isSharedCheck_42_; 
v_a_29_ = lean_ctor_get(v___x_28_, 0);
v_isSharedCheck_42_ = !lean_is_exclusive(v___x_28_);
if (v_isSharedCheck_42_ == 0)
{
v___x_31_ = v___x_28_;
v_isShared_32_ = v_isSharedCheck_42_;
goto v_resetjp_30_;
}
else
{
lean_inc(v_a_29_);
lean_dec(v___x_28_);
v___x_31_ = lean_box(0);
v_isShared_32_ = v_isSharedCheck_42_;
goto v_resetjp_30_;
}
v_resetjp_30_:
{
lean_object* v___x_33_; lean_object* v___f_34_; lean_object* v___x_35_; lean_object* v___x_36_; uint8_t v___x_37_; lean_object* v___x_38_; lean_object* v___x_40_; 
v___x_33_ = lean_io_promise_new();
lean_inc(v___x_33_);
v___f_34_ = lean_alloc_closure((void*)(l_Std_Internal_UV_Timer_next___lam__0___boxed), 3, 1);
lean_closure_set(v___f_34_, 0, v___x_33_);
v___x_35_ = lean_io_promise_result_opt(v_a_29_);
lean_dec(v_a_29_);
v___x_36_ = lean_unsigned_to_nat(0u);
v___x_37_ = 1;
v___x_38_ = l_BaseIO_chainTask___redArg(v___x_35_, v___f_34_, v___x_36_, v___x_37_);
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 0, v___x_33_);
v___x_40_ = v___x_31_;
goto v_reusejp_39_;
}
else
{
lean_object* v_reuseFailAlloc_41_; 
v_reuseFailAlloc_41_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_41_, 0, v___x_33_);
v___x_40_ = v_reuseFailAlloc_41_;
goto v_reusejp_39_;
}
v_reusejp_39_:
{
return v___x_40_;
}
}
}
else
{
lean_object* v_a_43_; lean_object* v___x_45_; uint8_t v_isShared_46_; uint8_t v_isSharedCheck_50_; 
v_a_43_ = lean_ctor_get(v___x_28_, 0);
v_isSharedCheck_50_ = !lean_is_exclusive(v___x_28_);
if (v_isSharedCheck_50_ == 0)
{
v___x_45_ = v___x_28_;
v_isShared_46_ = v_isSharedCheck_50_;
goto v_resetjp_44_;
}
else
{
lean_inc(v_a_43_);
lean_dec(v___x_28_);
v___x_45_ = lean_box(0);
v_isShared_46_ = v_isSharedCheck_50_;
goto v_resetjp_44_;
}
v_resetjp_44_:
{
lean_object* v___x_48_; 
if (v_isShared_46_ == 0)
{
v___x_48_ = v___x_45_;
goto v_reusejp_47_;
}
else
{
lean_object* v_reuseFailAlloc_49_; 
v_reuseFailAlloc_49_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_49_, 0, v_a_43_);
v___x_48_ = v_reuseFailAlloc_49_;
goto v_reusejp_47_;
}
v_reusejp_47_:
{
return v___x_48_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_UV_Timer_next___boxed(lean_object* v_timer_51_, lean_object* v_a_52_){
_start:
{
lean_object* v_res_53_; 
v_res_53_ = l_Std_Internal_UV_Timer_next(v_timer_51_);
lean_dec(v_timer_51_);
return v_res_53_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_UV_Timer_reset___boxed(lean_object* v_timer_56_, lean_object* v_a_00___x40___internal___hyg_57_){
_start:
{
lean_object* v_res_58_; 
v_res_58_ = lean_uv_timer_reset(v_timer_56_);
lean_dec(v_timer_56_);
return v_res_58_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_UV_Timer_stop___boxed(lean_object* v_timer_61_, lean_object* v_a_00___x40___internal___hyg_62_){
_start:
{
lean_object* v_res_63_; 
v_res_63_ = lean_uv_timer_stop(v_timer_61_);
lean_dec(v_timer_61_);
return v_res_63_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_UV_Timer_cancel___boxed(lean_object* v_timer_66_, lean_object* v_a_00___x40___internal___hyg_67_){
_start:
{
lean_object* v_res_68_; 
v_res_68_ = lean_uv_timer_cancel(v_timer_66_);
lean_dec(v_timer_66_);
return v_res_68_;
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
