// Lean compiler output
// Module: Init.Control.Lawful.Instances
// Imports: public import Init.Control.Lawful.Basic import all Init.Control.Except public import Init.Control.Option import all Init.Control.Option import all Init.Control.State public import Init.Control.StateRef public import Init.Control.State public import Init.Ext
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
LEAN_EXPORT lean_object* l___private_Init_Control_Lawful_Instances_0__ExceptT_run__bind_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Control_Lawful_Instances_0__ExceptT_run__bind_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Control_Lawful_Instances_0__Option_elim_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Control_Lawful_Instances_0__Option_elim_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Control_Lawful_Instances_0__EStateM_bind_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Control_Lawful_Instances_0__EStateM_bind_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Control_Lawful_Instances_0__ExceptT_run__bind_match__1_splitter___redArg(lean_object* v_x_1_, lean_object* v_h__1_2_, lean_object* v_h__2_3_){
_start:
{
if (lean_obj_tag(v_x_1_) == 0)
{
lean_object* v_a_4_; lean_object* v___x_5_; 
lean_dec(v_h__1_2_);
v_a_4_ = lean_ctor_get(v_x_1_, 0);
lean_inc(v_a_4_);
lean_dec_ref_known(v_x_1_, 1);
v___x_5_ = lean_apply_1(v_h__2_3_, v_a_4_);
return v___x_5_;
}
else
{
lean_object* v_a_6_; lean_object* v___x_7_; 
lean_dec(v_h__2_3_);
v_a_6_ = lean_ctor_get(v_x_1_, 0);
lean_inc(v_a_6_);
lean_dec_ref_known(v_x_1_, 1);
v___x_7_ = lean_apply_1(v_h__1_2_, v_a_6_);
return v___x_7_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Control_Lawful_Instances_0__ExceptT_run__bind_match__1_splitter(lean_object* v_00_u03b5_8_, lean_object* v_00_u03b1_9_, lean_object* v_motive_10_, lean_object* v_x_11_, lean_object* v_h__1_12_, lean_object* v_h__2_13_){
_start:
{
if (lean_obj_tag(v_x_11_) == 0)
{
lean_object* v_a_14_; lean_object* v___x_15_; 
lean_dec(v_h__1_12_);
v_a_14_ = lean_ctor_get(v_x_11_, 0);
lean_inc(v_a_14_);
lean_dec_ref_known(v_x_11_, 1);
v___x_15_ = lean_apply_1(v_h__2_13_, v_a_14_);
return v___x_15_;
}
else
{
lean_object* v_a_16_; lean_object* v___x_17_; 
lean_dec(v_h__2_13_);
v_a_16_ = lean_ctor_get(v_x_11_, 0);
lean_inc(v_a_16_);
lean_dec_ref_known(v_x_11_, 1);
v___x_17_ = lean_apply_1(v_h__1_12_, v_a_16_);
return v___x_17_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Control_Lawful_Instances_0__Option_elim_match__1_splitter___redArg(lean_object* v_x_18_, lean_object* v_x_19_, lean_object* v_x_20_, lean_object* v_h__1_21_, lean_object* v_h__2_22_){
_start:
{
if (lean_obj_tag(v_x_18_) == 0)
{
lean_object* v___x_23_; 
lean_dec(v_h__1_21_);
v___x_23_ = lean_apply_2(v_h__2_22_, v_x_19_, v_x_20_);
return v___x_23_;
}
else
{
lean_object* v_val_24_; lean_object* v___x_25_; 
lean_dec(v_h__2_22_);
v_val_24_ = lean_ctor_get(v_x_18_, 0);
lean_inc(v_val_24_);
lean_dec_ref_known(v_x_18_, 1);
v___x_25_ = lean_apply_3(v_h__1_21_, v_val_24_, v_x_19_, v_x_20_);
return v___x_25_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Control_Lawful_Instances_0__Option_elim_match__1_splitter(lean_object* v_00_u03b1_26_, lean_object* v_00_u03b2_27_, lean_object* v_motive_28_, lean_object* v_x_29_, lean_object* v_x_30_, lean_object* v_x_31_, lean_object* v_h__1_32_, lean_object* v_h__2_33_){
_start:
{
if (lean_obj_tag(v_x_29_) == 0)
{
lean_object* v___x_34_; 
lean_dec(v_h__1_32_);
v___x_34_ = lean_apply_2(v_h__2_33_, v_x_30_, v_x_31_);
return v___x_34_;
}
else
{
lean_object* v_val_35_; lean_object* v___x_36_; 
lean_dec(v_h__2_33_);
v_val_35_ = lean_ctor_get(v_x_29_, 0);
lean_inc(v_val_35_);
lean_dec_ref_known(v_x_29_, 1);
v___x_36_ = lean_apply_3(v_h__1_32_, v_val_35_, v_x_30_, v_x_31_);
return v___x_36_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Control_Lawful_Instances_0__EStateM_bind_match__1_splitter___redArg(lean_object* v_x_37_, lean_object* v_h__1_38_, lean_object* v_h__2_39_){
_start:
{
if (lean_obj_tag(v_x_37_) == 0)
{
lean_object* v_a_40_; lean_object* v_a_41_; lean_object* v___x_42_; 
lean_dec(v_h__2_39_);
v_a_40_ = lean_ctor_get(v_x_37_, 0);
lean_inc(v_a_40_);
v_a_41_ = lean_ctor_get(v_x_37_, 1);
lean_inc(v_a_41_);
lean_dec_ref_known(v_x_37_, 2);
v___x_42_ = lean_apply_2(v_h__1_38_, v_a_40_, v_a_41_);
return v___x_42_;
}
else
{
lean_object* v_a_43_; lean_object* v_a_44_; lean_object* v___x_45_; 
lean_dec(v_h__1_38_);
v_a_43_ = lean_ctor_get(v_x_37_, 0);
lean_inc(v_a_43_);
v_a_44_ = lean_ctor_get(v_x_37_, 1);
lean_inc(v_a_44_);
lean_dec_ref_known(v_x_37_, 2);
v___x_45_ = lean_apply_2(v_h__2_39_, v_a_43_, v_a_44_);
return v___x_45_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Control_Lawful_Instances_0__EStateM_bind_match__1_splitter(lean_object* v_00_u03b5_46_, lean_object* v_00_u03c3_47_, lean_object* v_00_u03b1_48_, lean_object* v_motive_49_, lean_object* v_x_50_, lean_object* v_h__1_51_, lean_object* v_h__2_52_){
_start:
{
if (lean_obj_tag(v_x_50_) == 0)
{
lean_object* v_a_53_; lean_object* v_a_54_; lean_object* v___x_55_; 
lean_dec(v_h__2_52_);
v_a_53_ = lean_ctor_get(v_x_50_, 0);
lean_inc(v_a_53_);
v_a_54_ = lean_ctor_get(v_x_50_, 1);
lean_inc(v_a_54_);
lean_dec_ref_known(v_x_50_, 2);
v___x_55_ = lean_apply_2(v_h__1_51_, v_a_53_, v_a_54_);
return v___x_55_;
}
else
{
lean_object* v_a_56_; lean_object* v_a_57_; lean_object* v___x_58_; 
lean_dec(v_h__1_51_);
v_a_56_ = lean_ctor_get(v_x_50_, 0);
lean_inc(v_a_56_);
v_a_57_ = lean_ctor_get(v_x_50_, 1);
lean_inc(v_a_57_);
lean_dec_ref_known(v_x_50_, 2);
v___x_58_ = lean_apply_2(v_h__2_52_, v_a_56_, v_a_57_);
return v___x_58_;
}
}
}
lean_object* runtime_initialize_Init_Control_Lawful_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Control_Except(uint8_t builtin);
lean_object* runtime_initialize_Init_Control_Option(uint8_t builtin);
lean_object* runtime_initialize_Init_Control_Option(uint8_t builtin);
lean_object* runtime_initialize_Init_Control_State(uint8_t builtin);
lean_object* runtime_initialize_Init_Control_StateRef(uint8_t builtin);
lean_object* runtime_initialize_Init_Control_State(uint8_t builtin);
lean_object* runtime_initialize_Init_Ext(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Control_Lawful_Instances(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Control_Lawful_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Control_Except(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Control_Option(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Control_Option(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Control_State(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Control_StateRef(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Control_State(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Ext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Control_Lawful_Instances(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Control_Lawful_Basic(uint8_t builtin);
lean_object* initialize_Init_Control_Except(uint8_t builtin);
lean_object* initialize_Init_Control_Option(uint8_t builtin);
lean_object* initialize_Init_Control_Option(uint8_t builtin);
lean_object* initialize_Init_Control_State(uint8_t builtin);
lean_object* initialize_Init_Control_StateRef(uint8_t builtin);
lean_object* initialize_Init_Control_State(uint8_t builtin);
lean_object* initialize_Init_Ext(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Control_Lawful_Instances(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Control_Lawful_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Control_Except(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Control_Option(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Control_Option(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Control_State(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Control_StateRef(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Control_State(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Ext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Control_Lawful_Instances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Control_Lawful_Instances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Control_Lawful_Instances(builtin);
}
#ifdef __cplusplus
}
#endif
