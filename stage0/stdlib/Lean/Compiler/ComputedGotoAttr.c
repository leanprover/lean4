// Lean compiler output
// Module: Lean.Compiler.ComputedGotoAttr
// Imports: public import Lean.Attributes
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
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_registerTagAttribute(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t);
uint8_t l_Lean_TagAttribute_hasTag(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isInternal(lean_object*);
lean_object* l_Lean_Name_getPrefix(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__0_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2____boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__0_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__0_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__1_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "computed_goto"};
static const lean_object* l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__1_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__1_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__2_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__1_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(91, 81, 200, 226, 186, 26, 131, 170)}};
static const lean_object* l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__2_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__2_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__3_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 129, .m_capacity = 129, .m_length = 128, .m_data = "instruct the C backend to compile each `match` on an inductive type in the function to a jump through a table of label addresses"};
static const lean_object* l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__3_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__3_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__4_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__4_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__4_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__5_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "computedGotoAttr"};
static const lean_object* l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__5_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__5_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__6_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__4_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__6_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__6_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__5_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(219, 33, 222, 64, 178, 4, 18, 206)}};
static const lean_object* l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__6_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__6_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_computedGotoAttr;
LEAN_EXPORT uint8_t l_Lean_hasComputedGotoAttribute(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasComputedGotoAttribute___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2_(lean_object* v_x_1_, lean_object* v___y_2_, lean_object* v___y_3_){
_start:
{
lean_object* v___x_5_; uint8_t v_tag_6_; 
v___x_5_ = lean_box(0);
v_tag_6_ = 0;
struct lean_results_1 _res = {v___x_5_, v_tag_6_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2____boxed(lean_object* v_x_7_, lean_object* v___y_8_, lean_object* v___y_9_, lean_object* v___y_10_){
_start:
{
lean_object* v_res_11_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2_(v_x_7_, v___y_8_, v___y_9_);
v_res_11_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_11_, 0, _res.v0);
}
lean_dec(v___y_9_);
lean_dec_ref(v___y_8_);
lean_dec(v_x_7_);
return v_res_11_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_23_; lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; uint8_t v___x_27_; lean_object* v___x_28_; uint8_t v___x_29_; 
v___f_23_ = ((lean_object*)(l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__0_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2_));
v___x_24_ = ((lean_object*)(l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__2_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2_));
v___x_25_ = ((lean_object*)(l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__3_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2_));
v___x_26_ = ((lean_object*)(l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn___closed__6_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2_));
v___x_27_ = 0;
v___x_28_ = lean_box(2);
v___x_29_ = 0;
return l_Lean_registerTagAttribute(v___x_24_, v___x_25_, v___f_23_, v___x_26_, v___x_27_, v___x_28_, v___x_29_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2____boxed(lean_object* v_a_32_){
_start:
{
lean_object* v_res_33_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2_();
v_res_33_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_33_, 0, _res.v0);
}
return v_res_33_;
}
}
LEAN_EXPORT uint8_t l_Lean_hasComputedGotoAttribute(lean_object* v_env_34_, lean_object* v_n_35_){
_start:
{
lean_object* v___x_36_; uint8_t v___x_37_; 
v___x_36_ = l_Lean_computedGotoAttr;
lean_inc(v_n_35_);
v___x_37_ = l_Lean_TagAttribute_hasTag(v___x_36_, v_env_34_, v_n_35_);
if (v___x_37_ == 0)
{
uint8_t v___x_38_; 
v___x_38_ = l_Lean_Name_isInternal(v_n_35_);
if (v___x_38_ == 0)
{
lean_dec(v_n_35_);
return v___x_38_;
}
else
{
lean_object* v___x_39_; 
v___x_39_ = l_Lean_Name_getPrefix(v_n_35_);
lean_dec(v_n_35_);
v_n_35_ = v___x_39_;
goto _start;
}
}
else
{
lean_dec(v_n_35_);
return v___x_37_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_hasComputedGotoAttribute___boxed(lean_object* v_env_41_, lean_object* v_n_42_){
_start:
{
uint8_t v_res_43_; lean_object* v_r_44_; 
v_res_43_ = l_Lean_hasComputedGotoAttribute(v_env_41_, v_n_42_);
lean_dec_ref(v_env_41_);
v_r_44_ = lean_box(v_res_43_);
return v_r_44_;
}
}
lean_object* runtime_initialize_Lean_Attributes(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_ComputedGotoAttr(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Attributes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Compiler_ComputedGotoAttr_0__Lean_initFn_00___x40_Lean_Compiler_ComputedGotoAttr_2638993059____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_computedGotoAttr = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_computedGotoAttr);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_ComputedGotoAttr(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Attributes(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_ComputedGotoAttr(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Attributes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_ComputedGotoAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_ComputedGotoAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_ComputedGotoAttr(builtin);
}
#ifdef __cplusplus
}
#endif
