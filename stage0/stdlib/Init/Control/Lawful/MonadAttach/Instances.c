// Lean compiler output
// Module: Init.Control.Lawful.MonadAttach.Instances
// Imports: import Init.Control.Lawful.MonadAttach.Lemmas public import Init.Control.Lawful.Basic public import Init.Control.State public import Init.Control.StateRef public import Init.Control.EState public import Init.Ext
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
LEAN_EXPORT lean_object* l___private_Init_Control_Lawful_MonadAttach_Instances_0__Except_map_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Control_Lawful_MonadAttach_Instances_0__Except_map_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Control_Lawful_MonadAttach_Instances_0__ExceptT_bindCont_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Control_Lawful_MonadAttach_Instances_0__ExceptT_bindCont_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Control_Lawful_MonadAttach_Instances_0__EStateM_bind_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Control_Lawful_MonadAttach_Instances_0__EStateM_bind_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Control_Lawful_MonadAttach_Instances_0__EStateM_instMonadAttach_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Control_Lawful_MonadAttach_Instances_0__EStateM_instMonadAttach_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Control_Lawful_MonadAttach_Instances_0__Except_map_match__1_splitter___redArg(lean_object* v_x_1_, lean_object* v_h__1_2_, lean_object* v_h__2_3_){
_start:
{
if (lean_obj_tag(v_x_1_) == 0)
{
lean_object* v_a_4_; lean_object* v___x_5_; 
lean_dec(v_h__2_3_);
v_a_4_ = lean_ctor_get(v_x_1_, 0);
lean_inc(v_a_4_);
lean_dec_ref_known(v_x_1_, 1);
v___x_5_ = lean_apply_1(v_h__1_2_, v_a_4_);
return v___x_5_;
}
else
{
lean_object* v_a_6_; lean_object* v___x_7_; 
lean_dec(v_h__1_2_);
v_a_6_ = lean_ctor_get(v_x_1_, 0);
lean_inc(v_a_6_);
lean_dec_ref_known(v_x_1_, 1);
v___x_7_ = lean_apply_1(v_h__2_3_, v_a_6_);
return v___x_7_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Control_Lawful_MonadAttach_Instances_0__Except_map_match__1_splitter(lean_object* v_00_u03b5_8_, lean_object* v_00_u03b1_9_, lean_object* v_motive_10_, lean_object* v_x_11_, lean_object* v_h__1_12_, lean_object* v_h__2_13_){
_start:
{
if (lean_obj_tag(v_x_11_) == 0)
{
lean_object* v_a_14_; lean_object* v___x_15_; 
lean_dec(v_h__2_13_);
v_a_14_ = lean_ctor_get(v_x_11_, 0);
lean_inc(v_a_14_);
lean_dec_ref_known(v_x_11_, 1);
v___x_15_ = lean_apply_1(v_h__1_12_, v_a_14_);
return v___x_15_;
}
else
{
lean_object* v_a_16_; lean_object* v___x_17_; 
lean_dec(v_h__1_12_);
v_a_16_ = lean_ctor_get(v_x_11_, 0);
lean_inc(v_a_16_);
lean_dec_ref_known(v_x_11_, 1);
v___x_17_ = lean_apply_1(v_h__2_13_, v_a_16_);
return v___x_17_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Control_Lawful_MonadAttach_Instances_0__ExceptT_bindCont_match__1_splitter___redArg(lean_object* v_x_18_, lean_object* v_h__1_19_, lean_object* v_h__2_20_){
_start:
{
if (lean_obj_tag(v_x_18_) == 0)
{
lean_object* v_a_21_; lean_object* v___x_22_; 
lean_dec(v_h__1_19_);
v_a_21_ = lean_ctor_get(v_x_18_, 0);
lean_inc(v_a_21_);
lean_dec_ref_known(v_x_18_, 1);
v___x_22_ = lean_apply_1(v_h__2_20_, v_a_21_);
return v___x_22_;
}
else
{
lean_object* v_a_23_; lean_object* v___x_24_; 
lean_dec(v_h__2_20_);
v_a_23_ = lean_ctor_get(v_x_18_, 0);
lean_inc(v_a_23_);
lean_dec_ref_known(v_x_18_, 1);
v___x_24_ = lean_apply_1(v_h__1_19_, v_a_23_);
return v___x_24_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Control_Lawful_MonadAttach_Instances_0__ExceptT_bindCont_match__1_splitter(lean_object* v_00_u03b5_25_, lean_object* v_00_u03b1_26_, lean_object* v_motive_27_, lean_object* v_x_28_, lean_object* v_h__1_29_, lean_object* v_h__2_30_){
_start:
{
if (lean_obj_tag(v_x_28_) == 0)
{
lean_object* v_a_31_; lean_object* v___x_32_; 
lean_dec(v_h__1_29_);
v_a_31_ = lean_ctor_get(v_x_28_, 0);
lean_inc(v_a_31_);
lean_dec_ref_known(v_x_28_, 1);
v___x_32_ = lean_apply_1(v_h__2_30_, v_a_31_);
return v___x_32_;
}
else
{
lean_object* v_a_33_; lean_object* v___x_34_; 
lean_dec(v_h__2_30_);
v_a_33_ = lean_ctor_get(v_x_28_, 0);
lean_inc(v_a_33_);
lean_dec_ref_known(v_x_28_, 1);
v___x_34_ = lean_apply_1(v_h__1_29_, v_a_33_);
return v___x_34_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Control_Lawful_MonadAttach_Instances_0__EStateM_bind_match__1_splitter___redArg(lean_object* v_x_35_, lean_object* v_h__1_36_, lean_object* v_h__2_37_){
_start:
{
if (lean_obj_tag(v_x_35_) == 0)
{
lean_object* v_a_38_; lean_object* v_a_39_; lean_object* v___x_40_; 
lean_dec(v_h__2_37_);
v_a_38_ = lean_ctor_get(v_x_35_, 0);
lean_inc(v_a_38_);
v_a_39_ = lean_ctor_get(v_x_35_, 1);
lean_inc(v_a_39_);
lean_dec_ref_known(v_x_35_, 2);
v___x_40_ = lean_apply_2(v_h__1_36_, v_a_38_, v_a_39_);
return v___x_40_;
}
else
{
lean_object* v_a_41_; lean_object* v_a_42_; lean_object* v___x_43_; 
lean_dec(v_h__1_36_);
v_a_41_ = lean_ctor_get(v_x_35_, 0);
lean_inc(v_a_41_);
v_a_42_ = lean_ctor_get(v_x_35_, 1);
lean_inc(v_a_42_);
lean_dec_ref_known(v_x_35_, 2);
v___x_43_ = lean_apply_2(v_h__2_37_, v_a_41_, v_a_42_);
return v___x_43_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Control_Lawful_MonadAttach_Instances_0__EStateM_bind_match__1_splitter(lean_object* v_00_u03b5_44_, lean_object* v_00_u03c3_45_, lean_object* v_00_u03b1_46_, lean_object* v_motive_47_, lean_object* v_x_48_, lean_object* v_h__1_49_, lean_object* v_h__2_50_){
_start:
{
if (lean_obj_tag(v_x_48_) == 0)
{
lean_object* v_a_51_; lean_object* v_a_52_; lean_object* v___x_53_; 
lean_dec(v_h__2_50_);
v_a_51_ = lean_ctor_get(v_x_48_, 0);
lean_inc(v_a_51_);
v_a_52_ = lean_ctor_get(v_x_48_, 1);
lean_inc(v_a_52_);
lean_dec_ref_known(v_x_48_, 2);
v___x_53_ = lean_apply_2(v_h__1_49_, v_a_51_, v_a_52_);
return v___x_53_;
}
else
{
lean_object* v_a_54_; lean_object* v_a_55_; lean_object* v___x_56_; 
lean_dec(v_h__1_49_);
v_a_54_ = lean_ctor_get(v_x_48_, 0);
lean_inc(v_a_54_);
v_a_55_ = lean_ctor_get(v_x_48_, 1);
lean_inc(v_a_55_);
lean_dec_ref_known(v_x_48_, 2);
v___x_56_ = lean_apply_2(v_h__2_50_, v_a_54_, v_a_55_);
return v___x_56_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Control_Lawful_MonadAttach_Instances_0__EStateM_instMonadAttach_match__1_splitter___redArg(lean_object* v_x_57_, lean_object* v_h__1_58_, lean_object* v_h__2_59_){
_start:
{
if (lean_obj_tag(v_x_57_) == 0)
{
lean_object* v_a_60_; lean_object* v_a_61_; lean_object* v___x_62_; 
lean_dec(v_h__2_59_);
v_a_60_ = lean_ctor_get(v_x_57_, 0);
lean_inc(v_a_60_);
v_a_61_ = lean_ctor_get(v_x_57_, 1);
lean_inc(v_a_61_);
lean_dec_ref_known(v_x_57_, 2);
v___x_62_ = lean_apply_3(v_h__1_58_, v_a_60_, v_a_61_, lean_box(0));
return v___x_62_;
}
else
{
lean_object* v_a_63_; lean_object* v_a_64_; lean_object* v___x_65_; 
lean_dec(v_h__1_58_);
v_a_63_ = lean_ctor_get(v_x_57_, 0);
lean_inc(v_a_63_);
v_a_64_ = lean_ctor_get(v_x_57_, 1);
lean_inc(v_a_64_);
lean_dec_ref_known(v_x_57_, 2);
v___x_65_ = lean_apply_3(v_h__2_59_, v_a_63_, v_a_64_, lean_box(0));
return v___x_65_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Control_Lawful_MonadAttach_Instances_0__EStateM_instMonadAttach_match__1_splitter(lean_object* v_00_u03b5_66_, lean_object* v_00_u03c3_67_, lean_object* v_00_u03b1_68_, lean_object* v_motive_69_, lean_object* v_x_70_, lean_object* v_h__1_71_, lean_object* v_h__2_72_){
_start:
{
if (lean_obj_tag(v_x_70_) == 0)
{
lean_object* v_a_73_; lean_object* v_a_74_; lean_object* v___x_75_; 
lean_dec(v_h__2_72_);
v_a_73_ = lean_ctor_get(v_x_70_, 0);
lean_inc(v_a_73_);
v_a_74_ = lean_ctor_get(v_x_70_, 1);
lean_inc(v_a_74_);
lean_dec_ref_known(v_x_70_, 2);
v___x_75_ = lean_apply_3(v_h__1_71_, v_a_73_, v_a_74_, lean_box(0));
return v___x_75_;
}
else
{
lean_object* v_a_76_; lean_object* v_a_77_; lean_object* v___x_78_; 
lean_dec(v_h__1_71_);
v_a_76_ = lean_ctor_get(v_x_70_, 0);
lean_inc(v_a_76_);
v_a_77_ = lean_ctor_get(v_x_70_, 1);
lean_inc(v_a_77_);
lean_dec_ref_known(v_x_70_, 2);
v___x_78_ = lean_apply_3(v_h__2_72_, v_a_76_, v_a_77_, lean_box(0));
return v___x_78_;
}
}
}
lean_object* runtime_initialize_Init_Control_Lawful_MonadAttach_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Control_Lawful_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Control_State(uint8_t builtin);
lean_object* runtime_initialize_Init_Control_StateRef(uint8_t builtin);
lean_object* runtime_initialize_Init_Control_EState(uint8_t builtin);
lean_object* runtime_initialize_Init_Ext(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Control_Lawful_MonadAttach_Instances(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Control_Lawful_MonadAttach_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Control_Lawful_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Control_State(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Control_StateRef(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Control_EState(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Ext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Control_Lawful_MonadAttach_Instances(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Control_Lawful_MonadAttach_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Control_Lawful_Basic(uint8_t builtin);
lean_object* initialize_Init_Control_State(uint8_t builtin);
lean_object* initialize_Init_Control_StateRef(uint8_t builtin);
lean_object* initialize_Init_Control_EState(uint8_t builtin);
lean_object* initialize_Init_Ext(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Control_Lawful_MonadAttach_Instances(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Control_Lawful_MonadAttach_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Control_Lawful_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Control_State(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Control_StateRef(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Control_EState(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Ext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Control_Lawful_MonadAttach_Instances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Control_Lawful_MonadAttach_Instances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Control_Lawful_MonadAttach_Instances(builtin);
}
#ifdef __cplusplus
}
#endif
