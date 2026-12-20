// Lean compiler output
// Module: Std.Internal.UV.Signal
// Imports: public import Init.System.Promise public import Init.Data.SInt.Basic public import Std.Net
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
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_io_promise_resolve(lean_object*, lean_object*);
lean_object* lean_io_promise_new();
lean_object* lean_io_promise_result_opt(lean_object*);
lean_object* l_BaseIO_chainTask___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Internal_UV_Signal_0__Std_Internal_UV_SignalImpl;
lean_object* lean_uv_signal_mk(uint32_t, uint8_t);
LEAN_EXPORT lean_object* l_Std_Internal_UV_Signal_mk___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_uv_signal_next(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_UV_Signal_nextResult___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Std_Internal_UV_Signal_next___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_UV_Signal_next___lam__0___closed__0;
LEAN_EXPORT lean_object* l_Std_Internal_UV_Signal_next___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_UV_Signal_next___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_UV_Signal_next(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_UV_Signal_next___boxed(lean_object*, lean_object*);
lean_object* lean_uv_signal_stop(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_UV_Signal_stop___boxed(lean_object*, lean_object*);
lean_object* lean_uv_signal_cancel(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_UV_Signal_cancel___boxed(lean_object*, lean_object*);
static lean_object* _init_l___private_Std_Internal_UV_Signal_0__Std_Internal_UV_SignalImpl(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = lean_box(0);
return v___x_1_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_UV_Signal_mk___boxed(lean_object* v_signum_5_, lean_object* v_repeating_6_, lean_object* v_a_00___x40___internal___hyg_7_){
_start:
{
uint32_t v_signum_boxed_8_; uint8_t v_repeating_boxed_9_; lean_object* v_res_10_; 
v_signum_boxed_8_ = lean_unbox_uint32(v_signum_5_);
lean_dec(v_signum_5_);
v_repeating_boxed_9_ = lean_unbox(v_repeating_6_);
v_res_10_ = lean_uv_signal_mk(v_signum_boxed_8_, v_repeating_boxed_9_);
return v_res_10_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_UV_Signal_nextResult___boxed(lean_object* v_signal_13_, lean_object* v_a_00___x40___internal___hyg_14_){
_start:
{
lean_object* v_res_15_; 
v_res_15_ = lean_uv_signal_next(v_signal_13_);
lean_dec(v_signal_13_);
return v_res_15_;
}
}
static lean_object* _init_l_Std_Internal_UV_Signal_next___lam__0___closed__0(void){
_start:
{
lean_object* v___x_16_; lean_object* v___x_17_; 
v___x_16_ = lean_unsigned_to_nat(0u);
v___x_17_ = lean_nat_to_int(v___x_16_);
return v___x_17_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_UV_Signal_next___lam__0(lean_object* v_val_18_, lean_object* v_x_19_){
_start:
{
if (lean_obj_tag(v_x_19_) == 0)
{
lean_object* v___x_21_; 
v___x_21_ = lean_box(0);
return v___x_21_;
}
else
{
lean_object* v_val_22_; 
v_val_22_ = lean_ctor_get(v_x_19_, 0);
lean_inc(v_val_22_);
lean_dec_ref_known(v_x_19_, 1);
if (lean_obj_tag(v_val_22_) == 0)
{
lean_object* v___x_23_; lean_object* v___x_24_; 
lean_dec_ref_known(v_val_22_, 1);
v___x_23_ = lean_obj_once(&l_Std_Internal_UV_Signal_next___lam__0___closed__0, &l_Std_Internal_UV_Signal_next___lam__0___closed__0_once, _init_l_Std_Internal_UV_Signal_next___lam__0___closed__0);
v___x_24_ = lean_io_promise_resolve(v___x_23_, v_val_18_);
return v___x_24_;
}
else
{
lean_object* v_a_25_; lean_object* v___x_26_; 
v_a_25_ = lean_ctor_get(v_val_22_, 0);
lean_inc(v_a_25_);
lean_dec_ref_known(v_val_22_, 1);
v___x_26_ = lean_io_promise_resolve(v_a_25_, v_val_18_);
return v___x_26_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_UV_Signal_next___lam__0___boxed(lean_object* v_val_27_, lean_object* v_x_28_, lean_object* v___y_29_){
_start:
{
lean_object* v_res_30_; 
v_res_30_ = l_Std_Internal_UV_Signal_next___lam__0(v_val_27_, v_x_28_);
lean_dec(v_val_27_);
return v_res_30_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_UV_Signal_next(lean_object* v_signal_31_){
_start:
{
lean_object* v___x_33_; 
v___x_33_ = lean_uv_signal_next(v_signal_31_);
if (lean_obj_tag(v___x_33_) == 0)
{
lean_object* v_a_34_; lean_object* v___x_36_; uint8_t v_isShared_37_; uint8_t v_isSharedCheck_47_; 
v_a_34_ = lean_ctor_get(v___x_33_, 0);
v_isSharedCheck_47_ = !lean_is_exclusive(v___x_33_);
if (v_isSharedCheck_47_ == 0)
{
v___x_36_ = v___x_33_;
v_isShared_37_ = v_isSharedCheck_47_;
goto v_resetjp_35_;
}
else
{
lean_inc(v_a_34_);
lean_dec(v___x_33_);
v___x_36_ = lean_box(0);
v_isShared_37_ = v_isSharedCheck_47_;
goto v_resetjp_35_;
}
v_resetjp_35_:
{
lean_object* v___x_38_; lean_object* v___f_39_; lean_object* v___x_40_; lean_object* v___x_41_; uint8_t v___x_42_; lean_object* v___x_43_; lean_object* v___x_45_; 
v___x_38_ = lean_io_promise_new();
lean_inc(v___x_38_);
v___f_39_ = lean_alloc_closure((void*)(l_Std_Internal_UV_Signal_next___lam__0___boxed), 3, 1);
lean_closure_set(v___f_39_, 0, v___x_38_);
v___x_40_ = lean_io_promise_result_opt(v_a_34_);
lean_dec(v_a_34_);
v___x_41_ = lean_unsigned_to_nat(0u);
v___x_42_ = 1;
v___x_43_ = l_BaseIO_chainTask___redArg(v___x_40_, v___f_39_, v___x_41_, v___x_42_);
if (v_isShared_37_ == 0)
{
lean_ctor_set(v___x_36_, 0, v___x_38_);
v___x_45_ = v___x_36_;
goto v_reusejp_44_;
}
else
{
lean_object* v_reuseFailAlloc_46_; 
v_reuseFailAlloc_46_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_46_, 0, v___x_38_);
v___x_45_ = v_reuseFailAlloc_46_;
goto v_reusejp_44_;
}
v_reusejp_44_:
{
return v___x_45_;
}
}
}
else
{
lean_object* v_a_48_; lean_object* v___x_50_; uint8_t v_isShared_51_; uint8_t v_isSharedCheck_55_; 
v_a_48_ = lean_ctor_get(v___x_33_, 0);
v_isSharedCheck_55_ = !lean_is_exclusive(v___x_33_);
if (v_isSharedCheck_55_ == 0)
{
v___x_50_ = v___x_33_;
v_isShared_51_ = v_isSharedCheck_55_;
goto v_resetjp_49_;
}
else
{
lean_inc(v_a_48_);
lean_dec(v___x_33_);
v___x_50_ = lean_box(0);
v_isShared_51_ = v_isSharedCheck_55_;
goto v_resetjp_49_;
}
v_resetjp_49_:
{
lean_object* v___x_53_; 
if (v_isShared_51_ == 0)
{
v___x_53_ = v___x_50_;
goto v_reusejp_52_;
}
else
{
lean_object* v_reuseFailAlloc_54_; 
v_reuseFailAlloc_54_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_54_, 0, v_a_48_);
v___x_53_ = v_reuseFailAlloc_54_;
goto v_reusejp_52_;
}
v_reusejp_52_:
{
return v___x_53_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_UV_Signal_next___boxed(lean_object* v_signal_56_, lean_object* v_a_57_){
_start:
{
lean_object* v_res_58_; 
v_res_58_ = l_Std_Internal_UV_Signal_next(v_signal_56_);
lean_dec(v_signal_56_);
return v_res_58_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_UV_Signal_stop___boxed(lean_object* v_signal_61_, lean_object* v_a_00___x40___internal___hyg_62_){
_start:
{
lean_object* v_res_63_; 
v_res_63_ = lean_uv_signal_stop(v_signal_61_);
lean_dec(v_signal_61_);
return v_res_63_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_UV_Signal_cancel___boxed(lean_object* v_signal_66_, lean_object* v_a_00___x40___internal___hyg_67_){
_start:
{
lean_object* v_res_68_; 
v_res_68_ = lean_uv_signal_cancel(v_signal_66_);
lean_dec(v_signal_66_);
return v_res_68_;
}
}
lean_object* runtime_initialize_Init_System_Promise(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_SInt_Basic(uint8_t builtin);
lean_object* runtime_initialize_Std_Net(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Internal_UV_Signal(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_System_Promise(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_SInt_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Net(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Std_Internal_UV_Signal_0__Std_Internal_UV_SignalImpl = _init_l___private_Std_Internal_UV_Signal_0__Std_Internal_UV_SignalImpl();
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Internal_UV_Signal(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_System_Promise(uint8_t builtin);
lean_object* initialize_Init_Data_SInt_Basic(uint8_t builtin);
lean_object* initialize_Std_Net(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Internal_UV_Signal(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_System_Promise(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_SInt_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Net(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Internal_UV_Signal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Internal_UV_Signal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Internal_UV_Signal(builtin);
}
#ifdef __cplusplus
}
#endif
