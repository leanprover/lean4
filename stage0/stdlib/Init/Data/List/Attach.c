// Lean compiler output
// Module: Init.Data.List.Attach
// Imports: import all Init.Data.List.Lemmas public import Init.Data.List.Lemmas import Init.Data.List.Count import Init.Data.Subtype.Basic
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
lean_object* l_List_mapTR_loop___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Attach_0__List_attachWithImpl___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Attach_0__List_attachWithImpl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Attach_0__List_attachWithImpl(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Attach_0__List_attachWithImpl___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_attach___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_attach___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_attach(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_attach___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_pmapImpl___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_pmapImpl___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_pmapImpl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_unattach_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_unattach___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_unattach(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_unattach_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Attach_0__List_attachWithImpl___redArg(lean_object* v_l_1_){
_start:
{
lean_inc(v_l_1_);
return v_l_1_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Attach_0__List_attachWithImpl___redArg___boxed(lean_object* v_l_2_){
_start:
{
lean_object* v_res_3_; 
v_res_3_ = l___private_Init_Data_List_Attach_0__List_attachWithImpl___redArg(v_l_2_);
lean_dec(v_l_2_);
return v_res_3_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Attach_0__List_attachWithImpl(lean_object* v_00_u03b1_4_, lean_object* v_l_5_, lean_object* v_P_6_, lean_object* v_x_7_){
_start:
{
lean_inc(v_l_5_);
return v_l_5_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Attach_0__List_attachWithImpl___boxed(lean_object* v_00_u03b1_8_, lean_object* v_l_9_, lean_object* v_P_10_, lean_object* v_x_11_){
_start:
{
lean_object* v_res_12_; 
v_res_12_ = l___private_Init_Data_List_Attach_0__List_attachWithImpl(v_00_u03b1_8_, v_l_9_, v_P_10_, v_x_11_);
lean_dec(v_l_9_);
return v_res_12_;
}
}
LEAN_EXPORT lean_object* l_List_attach___redArg(lean_object* v_l_13_){
_start:
{
lean_inc(v_l_13_);
return v_l_13_;
}
}
LEAN_EXPORT lean_object* l_List_attach___redArg___boxed(lean_object* v_l_14_){
_start:
{
lean_object* v_res_15_; 
v_res_15_ = l_List_attach___redArg(v_l_14_);
lean_dec(v_l_14_);
return v_res_15_;
}
}
LEAN_EXPORT lean_object* l_List_attach(lean_object* v_00_u03b1_16_, lean_object* v_l_17_){
_start:
{
lean_inc(v_l_17_);
return v_l_17_;
}
}
LEAN_EXPORT lean_object* l_List_attach___boxed(lean_object* v_00_u03b1_18_, lean_object* v_l_19_){
_start:
{
lean_object* v_res_20_; 
v_res_20_ = l_List_attach(v_00_u03b1_18_, v_l_19_);
lean_dec(v_l_19_);
return v_res_20_;
}
}
LEAN_EXPORT lean_object* l_List_pmapImpl___redArg___lam__0(lean_object* v_f_21_, lean_object* v_x_22_){
_start:
{
lean_object* v___x_23_; 
v___x_23_ = lean_apply_2(v_f_21_, v_x_22_, lean_box(0));
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_List_pmapImpl___redArg(lean_object* v_f_24_, lean_object* v_l_25_){
_start:
{
lean_object* v___f_26_; lean_object* v___x_27_; lean_object* v___x_28_; 
v___f_26_ = lean_alloc_closure((void*)(l_List_pmapImpl___redArg___lam__0), 2, 1);
lean_closure_set(v___f_26_, 0, v_f_24_);
v___x_27_ = lean_box(0);
v___x_28_ = l_List_mapTR_loop___redArg(v___f_26_, v_l_25_, v___x_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l_List_pmapImpl(lean_object* v_00_u03b1_29_, lean_object* v_00_u03b2_30_, lean_object* v_P_31_, lean_object* v_f_32_, lean_object* v_l_33_, lean_object* v_H_34_){
_start:
{
lean_object* v___f_35_; lean_object* v___x_36_; lean_object* v___x_37_; 
v___f_35_ = lean_alloc_closure((void*)(l_List_pmapImpl___redArg___lam__0), 2, 1);
lean_closure_set(v___f_35_, 0, v_f_32_);
v___x_36_ = lean_box(0);
v___x_37_ = l_List_mapTR_loop___redArg(v___f_35_, v_l_33_, v___x_36_);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_unattach_spec__0___redArg(lean_object* v_a_38_, lean_object* v_a_39_){
_start:
{
if (lean_obj_tag(v_a_38_) == 0)
{
lean_object* v___x_40_; 
v___x_40_ = l_List_reverse___redArg(v_a_39_);
return v___x_40_;
}
else
{
lean_object* v_head_41_; lean_object* v_tail_42_; lean_object* v___x_44_; uint8_t v_isShared_45_; uint8_t v_isSharedCheck_50_; 
v_head_41_ = lean_ctor_get(v_a_38_, 0);
v_tail_42_ = lean_ctor_get(v_a_38_, 1);
v_isSharedCheck_50_ = !lean_is_exclusive(v_a_38_);
if (v_isSharedCheck_50_ == 0)
{
v___x_44_ = v_a_38_;
v_isShared_45_ = v_isSharedCheck_50_;
goto v_resetjp_43_;
}
else
{
lean_inc(v_tail_42_);
lean_inc(v_head_41_);
lean_dec(v_a_38_);
v___x_44_ = lean_box(0);
v_isShared_45_ = v_isSharedCheck_50_;
goto v_resetjp_43_;
}
v_resetjp_43_:
{
lean_object* v___x_47_; 
if (v_isShared_45_ == 0)
{
lean_ctor_set(v___x_44_, 1, v_a_39_);
v___x_47_ = v___x_44_;
goto v_reusejp_46_;
}
else
{
lean_object* v_reuseFailAlloc_49_; 
v_reuseFailAlloc_49_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_49_, 0, v_head_41_);
lean_ctor_set(v_reuseFailAlloc_49_, 1, v_a_39_);
v___x_47_ = v_reuseFailAlloc_49_;
goto v_reusejp_46_;
}
v_reusejp_46_:
{
v_a_38_ = v_tail_42_;
v_a_39_ = v___x_47_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_unattach___redArg(lean_object* v_l_51_){
_start:
{
lean_object* v___x_52_; lean_object* v___x_53_; 
v___x_52_ = lean_box(0);
v___x_53_ = l_List_mapTR_loop___at___00List_unattach_spec__0___redArg(v_l_51_, v___x_52_);
return v___x_53_;
}
}
LEAN_EXPORT lean_object* l_List_unattach(lean_object* v_00_u03b1_54_, lean_object* v_p_55_, lean_object* v_l_56_){
_start:
{
lean_object* v___x_57_; 
v___x_57_ = l_List_unattach___redArg(v_l_56_);
return v___x_57_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_unattach_spec__0(lean_object* v_00_u03b1_58_, lean_object* v_a_59_, lean_object* v_a_60_){
_start:
{
lean_object* v___x_61_; 
v___x_61_ = l_List_mapTR_loop___at___00List_unattach_spec__0___redArg(v_a_59_, v_a_60_);
return v___x_61_;
}
}
lean_object* runtime_initialize_Init_Data_List_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Count(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Subtype_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_List_Attach(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_List_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Count(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Subtype_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_List_Attach(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_List_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_List_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_List_Count(uint8_t builtin);
lean_object* initialize_Init_Data_Subtype_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_List_Attach(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_List_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Count(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Subtype_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Attach(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_List_Attach(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_List_Attach(builtin);
}
#ifdef __cplusplus
}
#endif
