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
static lean_once_cell_t l_Std_Do_SVal_evalsTo___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Do_SVal_evalsTo___redArg___lam__0___closed__0;
LEAN_EXPORT lean_object* l_Std_Do_SVal_evalsTo___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_evalsTo___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Std_Do_SVal_evalsTo___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Do_SVal_evalsTo___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Do_SVal_evalsTo___redArg___closed__0 = (const lean_object*)&l_Std_Do_SVal_evalsTo___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Do_SVal_evalsTo___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_evalsTo(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_evalsTo___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Std_Do_SVal_evalsTo___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; 
v___x_1_ = lean_box(0);
v___x_2_ = l_Std_Do_SPred_pure___redArg(v___x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_evalsTo___redArg___lam__0(lean_object* v_t_3_){
_start:
{
lean_object* v___x_4_; 
v___x_4_ = lean_obj_once(&l_Std_Do_SVal_evalsTo___redArg___lam__0___closed__0, &l_Std_Do_SVal_evalsTo___redArg___lam__0___closed__0_once, _init_l_Std_Do_SVal_evalsTo___redArg___lam__0___closed__0);
return v___x_4_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_evalsTo___redArg___lam__0___boxed(lean_object* v_t_5_){
_start:
{
lean_object* v_res_6_; 
v_res_6_ = l_Std_Do_SVal_evalsTo___redArg___lam__0(v_t_5_);
lean_dec(v_t_5_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_evalsTo___redArg(lean_object* v_00_u03c3s_8_){
_start:
{
lean_object* v___f_9_; lean_object* v___x_10_; 
v___f_9_ = ((lean_object*)(l_Std_Do_SVal_evalsTo___redArg___closed__0));
v___x_10_ = l_Std_Do_SVal_curry___redArg(v_00_u03c3s_8_, v___f_9_);
return v___x_10_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_evalsTo(lean_object* v_00_u03b1_11_, lean_object* v_00_u03c3s_12_, lean_object* v_f_13_, lean_object* v_a_14_){
_start:
{
lean_object* v___x_15_; 
v___x_15_ = l_Std_Do_SVal_evalsTo___redArg(v_00_u03c3s_12_);
return v___x_15_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_evalsTo___boxed(lean_object* v_00_u03b1_16_, lean_object* v_00_u03c3s_17_, lean_object* v_f_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
v_res_20_ = l_Std_Do_SVal_evalsTo(v_00_u03b1_16_, v_00_u03c3s_17_, v_f_18_, v_a_19_);
lean_dec(v_a_19_);
lean_dec(v_f_18_);
return v_res_20_;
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
