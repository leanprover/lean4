// Lean compiler output
// Module: Lean.Compiler.LCNF.Simp.Basic
// Imports: public import Lean.Compiler.LCNF.CompilerM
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(uint8_t, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_findFunDecl_x27_x3f___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_findFunDecl_x27_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_findFunDecl_x27_x3f(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_findFunDecl_x27_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_findFunDecl_x27_x3f___redArg(uint8_t v_pu_1_, lean_object* v_fvarId_2_, lean_object* v_a_3_){
_start:
{
lean_object* v___y_8_; uint8_t v___y_9_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v_pu_1_, v_fvarId_2_, v_a_3_);
v___y_8_ = _res.v0;
v___y_9_ = _res.v1;
}
if (v___y_9_ == 0)
{
if (lean_obj_tag(v___y_8_) == 1)
{
lean_dec(v_fvarId_2_);
struct lean_results_1 _res = {v___y_8_, v___y_9_};
return _res;
}
else
{
lean_object* v___y_10_; uint8_t v___y_11_; 
lean_dec(v___y_8_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v_pu_1_, v_fvarId_2_, v_a_3_);
v___y_10_ = _res.v0;
v___y_11_ = _res.v1;
}
lean_dec(v_fvarId_2_);
if (v___y_11_ == 0)
{
if (lean_obj_tag(v___y_10_) == 1)
{
lean_object* v_val_12_; 
v_val_12_ = lean_ctor_get(v___y_10_, 0);
lean_inc(v_val_12_);
lean_dec_ref_known(v___y_10_, 1);
if (lean_obj_tag(v_val_12_) == 4)
{
lean_object* v_fvarId_13_; lean_object* v_args_14_; lean_object* v___x_15_; lean_object* v___x_16_; uint8_t v___x_17_; 
v_fvarId_13_ = lean_ctor_get(v_val_12_, 0);
lean_inc(v_fvarId_13_);
v_args_14_ = lean_ctor_get(v_val_12_, 1);
lean_inc_ref(v_args_14_);
lean_dec_ref_known(v_val_12_, 2);
v___x_15_ = lean_array_get_size(v_args_14_);
lean_dec_ref(v_args_14_);
v___x_16_ = lean_unsigned_to_nat(0u);
v___x_17_ = lean_nat_dec_eq(v___x_15_, v___x_16_);
if (v___x_17_ == 0)
{
lean_dec(v_fvarId_13_);
goto v___jp_5_;
}
else
{
v_fvarId_2_ = v_fvarId_13_;
goto _start;
}
}
else
{
lean_dec(v_val_12_);
goto v___jp_5_;
}
}
else
{
lean_dec(v___y_10_);
goto v___jp_5_;
}
}
else
{
uint8_t v_tag_20_; 
v_tag_20_ = 1;
struct lean_results_1 _res = {v___y_10_, v_tag_20_};
return _res;
}
}
}
else
{
lean_dec(v_fvarId_2_);
struct lean_results_1 _res = {v___y_8_, v___y_9_};
return _res;
}
v___jp_5_:
{
lean_object* v___x_6_; uint8_t v_tag_7_; 
v___x_6_ = lean_box(0);
v_tag_7_ = 0;
struct lean_results_1 _res = {v___x_6_, v_tag_7_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_findFunDecl_x27_x3f___redArg___boxed(lean_object* v_pu_21_, lean_object* v_fvarId_22_, lean_object* v_a_23_, lean_object* v_a_24_){
_start:
{
uint8_t v_pu_boxed_25_; lean_object* v_res_26_; 
v_pu_boxed_25_ = lean_unbox(v_pu_21_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_findFunDecl_x27_x3f___redArg(v_pu_boxed_25_, v_fvarId_22_, v_a_23_);
v_res_26_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_26_, 0, _res.v0);
}
lean_dec(v_a_23_);
return v_res_26_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_findFunDecl_x27_x3f(uint8_t v_pu_27_, lean_object* v_fvarId_28_, lean_object* v_a_29_, lean_object* v_a_30_, lean_object* v_a_31_, lean_object* v_a_32_){
_start:
{
return l_Lean_Compiler_LCNF_Simp_findFunDecl_x27_x3f___redArg(v_pu_27_, v_fvarId_28_, v_a_30_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_findFunDecl_x27_x3f___boxed(lean_object* v_pu_36_, lean_object* v_fvarId_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_, lean_object* v_a_42_){
_start:
{
uint8_t v_pu_boxed_43_; lean_object* v_res_44_; 
v_pu_boxed_43_ = lean_unbox(v_pu_36_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_findFunDecl_x27_x3f(v_pu_boxed_43_, v_fvarId_37_, v_a_38_, v_a_39_, v_a_40_, v_a_41_);
v_res_44_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_44_, 0, _res.v0);
}
lean_dec(v_a_41_);
lean_dec_ref(v_a_40_);
lean_dec(v_a_39_);
lean_dec_ref(v_a_38_);
return v_res_44_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_CompilerM(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_Simp_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_Simp_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_CompilerM(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_Simp_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Simp_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_Simp_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_Simp_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
