// Lean compiler output
// Module: Std.Do.SPred.Laws
// Imports: public import Std.Do.SPred.Notation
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
lean_object* l_Std_Do_SPred_pure___redArg(lean_object*);
lean_object* l_Std_Do_SVal_curry___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Do_SPred_Laws_0__Std_Do_SPred_entails_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Do_SPred_Laws_0__Std_Do_SPred_entails_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Std_Do_SVal_evalsTo___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Do_SVal_evalsTo___redArg___lam__0___closed__0;
LEAN_EXPORT lean_object* l_Std_Do_SVal_evalsTo___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_evalsTo___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Std_Do_SVal_evalsTo___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Do_SVal_evalsTo___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Do_SVal_evalsTo___redArg___closed__0 = (const lean_object*)&l_Std_Do_SVal_evalsTo___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Do_SVal_evalsTo___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_evalsTo(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_evalsTo___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Do_SPred_Laws_0__Std_Do_SPred_entails_match__1_splitter___redArg(lean_object* v_00_u03c3s_1_, lean_object* v_P_2_, lean_object* v_Q_3_, lean_object* v_h__1_4_, lean_object* v_h__2_5_){
_start:
{
if (lean_obj_tag(v_00_u03c3s_1_) == 0)
{
lean_object* v___x_6_; 
lean_dec(v_h__2_5_);
v___x_6_ = lean_apply_2(v_h__1_4_, v_P_2_, v_Q_3_);
return v___x_6_;
}
else
{
lean_object* v_tail_7_; lean_object* v___x_8_; 
lean_dec(v_h__1_4_);
v_tail_7_ = lean_ctor_get(v_00_u03c3s_1_, 1);
lean_inc(v_tail_7_);
lean_dec_ref_known(v_00_u03c3s_1_, 2);
v___x_8_ = lean_apply_4(v_h__2_5_, lean_box(0), v_tail_7_, v_P_2_, v_Q_3_);
return v___x_8_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Do_SPred_Laws_0__Std_Do_SPred_entails_match__1_splitter(lean_object* v_motive_9_, lean_object* v_00_u03c3s_10_, lean_object* v_P_11_, lean_object* v_Q_12_, lean_object* v_h__1_13_, lean_object* v_h__2_14_){
_start:
{
if (lean_obj_tag(v_00_u03c3s_10_) == 0)
{
lean_object* v___x_15_; 
lean_dec(v_h__2_14_);
v___x_15_ = lean_apply_2(v_h__1_13_, v_P_11_, v_Q_12_);
return v___x_15_;
}
else
{
lean_object* v_tail_16_; lean_object* v___x_17_; 
lean_dec(v_h__1_13_);
v_tail_16_ = lean_ctor_get(v_00_u03c3s_10_, 1);
lean_inc(v_tail_16_);
lean_dec_ref_known(v_00_u03c3s_10_, 2);
v___x_17_ = lean_apply_4(v_h__2_14_, lean_box(0), v_tail_16_, v_P_11_, v_Q_12_);
return v___x_17_;
}
}
}
static lean_object* _init_l_Std_Do_SVal_evalsTo___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_18_; lean_object* v___x_19_; 
v___x_18_ = lean_box(0);
v___x_19_ = l_Std_Do_SPred_pure___redArg(v___x_18_);
return v___x_19_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_evalsTo___redArg___lam__0(lean_object* v_t_20_){
_start:
{
lean_object* v___x_21_; 
v___x_21_ = lean_obj_once(&l_Std_Do_SVal_evalsTo___redArg___lam__0___closed__0, &l_Std_Do_SVal_evalsTo___redArg___lam__0___closed__0_once, _init_l_Std_Do_SVal_evalsTo___redArg___lam__0___closed__0);
return v___x_21_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_evalsTo___redArg___lam__0___boxed(lean_object* v_t_22_){
_start:
{
lean_object* v_res_23_; 
v_res_23_ = l_Std_Do_SVal_evalsTo___redArg___lam__0(v_t_22_);
lean_dec(v_t_22_);
return v_res_23_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_evalsTo___redArg(lean_object* v_00_u03c3s_25_){
_start:
{
lean_object* v___f_26_; lean_object* v___x_27_; 
v___f_26_ = ((lean_object*)(l_Std_Do_SVal_evalsTo___redArg___closed__0));
v___x_27_ = l_Std_Do_SVal_curry___redArg(v_00_u03c3s_25_, v___f_26_);
return v___x_27_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_evalsTo(lean_object* v_00_u03b1_28_, lean_object* v_00_u03c3s_29_, lean_object* v_f_30_, lean_object* v_a_31_){
_start:
{
lean_object* v___x_32_; 
v___x_32_ = l_Std_Do_SVal_evalsTo___redArg(v_00_u03c3s_29_);
return v___x_32_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_evalsTo___boxed(lean_object* v_00_u03b1_33_, lean_object* v_00_u03c3s_34_, lean_object* v_f_35_, lean_object* v_a_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_Std_Do_SVal_evalsTo(v_00_u03b1_33_, v_00_u03c3s_34_, v_f_35_, v_a_36_);
lean_dec(v_a_36_);
lean_dec(v_f_35_);
return v_res_37_;
}
}
lean_object* runtime_initialize_Std_Do_SPred_Notation(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Do_SPred_Laws(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Do_SPred_Notation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Do_SPred_Laws(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Do_SPred_Notation(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Do_SPred_Laws(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Do_SPred_Notation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Do_SPred_Laws(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Do_SPred_Laws(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Do_SPred_Laws(builtin);
}
#ifdef __cplusplus
}
#endif
