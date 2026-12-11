// Lean compiler output
// Module: Init.Data.Rat.Lemmas
// Imports: public import Init.Data.Rat.Basic public import Init.Data.Int.Gcd import Init.ByCases import Init.Data.Bool import Init.Data.Int.DivMod.Lemmas import Init.Data.Int.Pow import Init.Data.Nat.Dvd import Init.Omega import Init.TacticsExtra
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
LEAN_EXPORT lean_object* l_Rat_numDenCasesOn___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Rat_numDenCasesOn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Rat_numDenCasesOn_x27___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Rat_numDenCasesOn_x27___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Rat_numDenCasesOn_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Rat_numDenCasesOn_x27_x27___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Rat_numDenCasesOn_x27_x27___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Rat_numDenCasesOn_x27_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Rat_numDenCasesOn___redArg(lean_object* v_x_1_, lean_object* v_x_2_){
_start:
{
lean_object* v_num_3_; lean_object* v_den_4_; lean_object* v___x_5_; 
v_num_3_ = lean_ctor_get(v_x_1_, 0);
lean_inc(v_num_3_);
v_den_4_ = lean_ctor_get(v_x_1_, 1);
lean_inc(v_den_4_);
lean_dec_ref(v_x_1_);
v___x_5_ = lean_apply_4(v_x_2_, v_num_3_, v_den_4_, lean_box(0), lean_box(0));
return v___x_5_;
}
}
LEAN_EXPORT lean_object* l_Rat_numDenCasesOn(lean_object* v_C_6_, lean_object* v_x_7_, lean_object* v_x_8_){
_start:
{
lean_object* v___x_9_; 
v___x_9_ = l_Rat_numDenCasesOn___redArg(v_x_7_, v_x_8_);
return v___x_9_;
}
}
LEAN_EXPORT lean_object* l_Rat_numDenCasesOn_x27___redArg___lam__0(lean_object* v_H_10_, lean_object* v_n_11_, lean_object* v_d_12_, lean_object* v_h_13_, lean_object* v_x_14_){
_start:
{
lean_object* v___x_15_; 
v___x_15_ = lean_apply_3(v_H_10_, v_n_11_, v_d_12_, lean_box(0));
return v___x_15_;
}
}
LEAN_EXPORT lean_object* l_Rat_numDenCasesOn_x27___redArg(lean_object* v_a_16_, lean_object* v_H_17_){
_start:
{
lean_object* v___f_18_; lean_object* v___x_19_; 
v___f_18_ = lean_alloc_closure((void*)(l_Rat_numDenCasesOn_x27___redArg___lam__0), 5, 1);
lean_closure_set(v___f_18_, 0, v_H_17_);
v___x_19_ = l_Rat_numDenCasesOn___redArg(v_a_16_, v___f_18_);
return v___x_19_;
}
}
LEAN_EXPORT lean_object* l_Rat_numDenCasesOn_x27(lean_object* v_C_20_, lean_object* v_a_21_, lean_object* v_H_22_){
_start:
{
lean_object* v___x_23_; 
v___x_23_ = l_Rat_numDenCasesOn_x27___redArg(v_a_21_, v_H_22_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_Rat_numDenCasesOn_x27_x27___redArg___lam__0(lean_object* v_H_24_, lean_object* v_n_25_, lean_object* v_d_26_, lean_object* v_h_27_, lean_object* v_h_x27_28_){
_start:
{
lean_object* v___x_29_; 
v___x_29_ = lean_apply_4(v_H_24_, v_n_25_, v_d_26_, lean_box(0), lean_box(0));
return v___x_29_;
}
}
LEAN_EXPORT lean_object* l_Rat_numDenCasesOn_x27_x27___redArg(lean_object* v_a_30_, lean_object* v_H_31_){
_start:
{
lean_object* v___f_32_; lean_object* v___x_33_; 
v___f_32_ = lean_alloc_closure((void*)(l_Rat_numDenCasesOn_x27_x27___redArg___lam__0), 5, 1);
lean_closure_set(v___f_32_, 0, v_H_31_);
v___x_33_ = l_Rat_numDenCasesOn___redArg(v_a_30_, v___f_32_);
return v___x_33_;
}
}
LEAN_EXPORT lean_object* l_Rat_numDenCasesOn_x27_x27(lean_object* v_C_34_, lean_object* v_a_35_, lean_object* v_H_36_){
_start:
{
lean_object* v___x_37_; 
v___x_37_ = l_Rat_numDenCasesOn_x27_x27___redArg(v_a_35_, v_H_36_);
return v___x_37_;
}
}
lean_object* runtime_initialize_Init_Data_Rat_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_Gcd(uint8_t builtin);
lean_object* runtime_initialize_Init_ByCases(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Bool(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_DivMod_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_Pow(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Dvd(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Init_TacticsExtra(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Rat_Lemmas(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Rat_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_Gcd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_DivMod_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_Pow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Dvd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_TacticsExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Rat_Lemmas(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Rat_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Int_Gcd(uint8_t builtin);
lean_object* initialize_Init_ByCases(uint8_t builtin);
lean_object* initialize_Init_Data_Bool(uint8_t builtin);
lean_object* initialize_Init_Data_Int_DivMod_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Int_Pow(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Dvd(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Init_TacticsExtra(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Rat_Lemmas(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Rat_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_Gcd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_DivMod_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_Pow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Dvd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_TacticsExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Rat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Rat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Rat_Lemmas(builtin);
}
#ifdef __cplusplus
}
#endif
