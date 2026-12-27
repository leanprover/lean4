// Lean compiler output
// Module: Init.Data.UInt.Wide
// Imports: public import Init.Data.UInt.Basic import Init.Data.UInt.Lemmas import Init.Data.Nat.Lemmas import Init.Omega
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
uint64_t lean_uint64_mul_hi(uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_UInt64_mulHi___boxed(lean_object*, lean_object*);
uint64_t lean_uint64_div_wide(uint64_t, uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_UInt64_divWide___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_UInt64_mulHi___boxed(lean_object* v_a_3_, lean_object* v_b_4_){
_start:
{
uint64_t v_a_boxed_5_; uint64_t v_b_boxed_6_; uint64_t v_res_7_; lean_object* v_r_8_; 
v_a_boxed_5_ = lean_unbox_uint64(v_a_3_);
lean_dec_ref(v_a_3_);
v_b_boxed_6_ = lean_unbox_uint64(v_b_4_);
lean_dec_ref(v_b_4_);
v_res_7_ = lean_uint64_mul_hi(v_a_boxed_5_, v_b_boxed_6_);
v_r_8_ = lean_box_uint64(v_res_7_);
return v_r_8_;
}
}
LEAN_EXPORT lean_object* l_UInt64_divWide___boxed(lean_object* v_hi_12_, lean_object* v_lo_13_, lean_object* v_d_14_){
_start:
{
uint64_t v_hi_boxed_15_; uint64_t v_lo_boxed_16_; uint64_t v_d_boxed_17_; uint64_t v_res_18_; lean_object* v_r_19_; 
v_hi_boxed_15_ = lean_unbox_uint64(v_hi_12_);
lean_dec_ref(v_hi_12_);
v_lo_boxed_16_ = lean_unbox_uint64(v_lo_13_);
lean_dec_ref(v_lo_13_);
v_d_boxed_17_ = lean_unbox_uint64(v_d_14_);
lean_dec_ref(v_d_14_);
v_res_18_ = lean_uint64_div_wide(v_hi_boxed_15_, v_lo_boxed_16_, v_d_boxed_17_);
v_r_19_ = lean_box_uint64(v_res_18_);
return v_r_19_;
}
}
lean_object* runtime_initialize_Init_Data_UInt_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_UInt_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_UInt_Wide(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_UInt_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_UInt_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_UInt_Wide(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_UInt_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_UInt_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_UInt_Wide(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_UInt_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_UInt_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_UInt_Wide(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_UInt_Wide(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_UInt_Wide(builtin);
}
#ifdef __cplusplus
}
#endif
