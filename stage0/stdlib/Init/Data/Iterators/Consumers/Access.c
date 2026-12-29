// Lean compiler output
// Module: Init.Data.Iterators.Consumers.Access
// Imports: public import Init.Data.Iterators.Consumers.Monadic.Access public import Init.Data.Iterators.Consumers.Partial public import Init.Data.Iterators.Consumers.Total public import Init.Ext public import Init.WFExtrinsicFix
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Iter_atIdxSlow_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Iter_atIdxSlow_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Iter_atIdxSlow_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Iter_Total_atIdxSlow_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Iter_Total_atIdxSlow_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Iter_Partial_atIdxSlow_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Iter_Partial_atIdxSlow_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Iter_atIdx_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Iter_atIdx_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Iter_atIdx_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Iter_atIdxSlow_x3f___redArg___lam__0(lean_object* v_inst_1_, lean_object* v_it_2_, lean_object* v_n_3_, lean_object* v_recur_4_){
_start:
{
lean_object* v___x_5_; 
v___x_5_ = lean_apply_1(v_inst_1_, v_it_2_);
switch(lean_obj_tag(v___x_5_))
{
case 0:
{
lean_object* v_it_6_; lean_object* v_out_7_; lean_object* v_zero_8_; uint8_t v_isZero_9_; 
v_it_6_ = lean_ctor_get(v___x_5_, 0);
lean_inc(v_it_6_);
v_out_7_ = lean_ctor_get(v___x_5_, 1);
lean_inc(v_out_7_);
lean_dec_ref_known(v___x_5_, 2);
v_zero_8_ = lean_unsigned_to_nat(0u);
v_isZero_9_ = lean_nat_dec_eq(v_n_3_, v_zero_8_);
if (v_isZero_9_ == 1)
{
lean_object* v___x_10_; 
lean_dec(v_it_6_);
lean_dec_ref(v_recur_4_);
lean_dec(v_n_3_);
v___x_10_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_10_, 0, v_out_7_);
return v___x_10_;
}
else
{
lean_object* v_one_11_; lean_object* v_n_12_; lean_object* v___x_13_; 
lean_dec(v_out_7_);
v_one_11_ = lean_unsigned_to_nat(1u);
v_n_12_ = lean_nat_sub(v_n_3_, v_one_11_);
lean_dec(v_n_3_);
v___x_13_ = lean_apply_3(v_recur_4_, v_it_6_, v_n_12_, lean_box(0));
return v___x_13_;
}
}
case 1:
{
lean_object* v_it_14_; lean_object* v___x_15_; 
v_it_14_ = lean_ctor_get(v___x_5_, 0);
lean_inc(v_it_14_);
lean_dec_ref_known(v___x_5_, 1);
v___x_15_ = lean_apply_3(v_recur_4_, v_it_14_, v_n_3_, lean_box(0));
return v___x_15_;
}
case 2:
{
lean_object* v___x_16_; 
lean_dec_ref(v_recur_4_);
lean_dec(v_n_3_);
v___x_16_ = lean_box(0);
return v___x_16_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Iter_atIdxSlow_x3f___redArg(lean_object* v_inst_17_, lean_object* v_n_18_, lean_object* v_it_19_){
_start:
{
lean_object* v___f_20_; lean_object* v___x_21_; 
v___f_20_ = lean_alloc_closure((void*)(l_Std_Iter_atIdxSlow_x3f___redArg___lam__0), 4, 1);
lean_closure_set(v___f_20_, 0, v_inst_17_);
v___x_21_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___redArg(v___f_20_, v_it_19_, v_n_18_);
return v___x_21_;
}
}
LEAN_EXPORT lean_object* l_Std_Iter_atIdxSlow_x3f(lean_object* v_00_u03b1_22_, lean_object* v_00_u03b2_23_, lean_object* v_inst_24_, lean_object* v_n_25_, lean_object* v_it_26_){
_start:
{
lean_object* v___x_27_; 
v___x_27_ = l_Std_Iter_atIdxSlow_x3f___redArg(v_inst_24_, v_n_25_, v_it_26_);
return v___x_27_;
}
}
LEAN_EXPORT lean_object* l_Std_Iter_Total_atIdxSlow_x3f___redArg(lean_object* v_inst_28_, lean_object* v_n_29_, lean_object* v_it_30_){
_start:
{
lean_object* v___x_31_; 
v___x_31_ = l_Std_Iter_atIdxSlow_x3f___redArg(v_inst_28_, v_n_29_, v_it_30_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l_Std_Iter_Total_atIdxSlow_x3f(lean_object* v_00_u03b1_32_, lean_object* v_00_u03b2_33_, lean_object* v_inst_34_, lean_object* v_inst_35_, lean_object* v_n_36_, lean_object* v_it_37_){
_start:
{
lean_object* v___x_38_; 
v___x_38_ = l_Std_Iter_atIdxSlow_x3f___redArg(v_inst_34_, v_n_36_, v_it_37_);
return v___x_38_;
}
}
LEAN_EXPORT lean_object* l_Std_Iter_Partial_atIdxSlow_x3f___redArg(lean_object* v_inst_39_, lean_object* v_n_40_, lean_object* v_it_41_){
_start:
{
lean_object* v___x_42_; 
v___x_42_ = l_Std_Iter_atIdxSlow_x3f___redArg(v_inst_39_, v_n_40_, v_it_41_);
return v___x_42_;
}
}
LEAN_EXPORT lean_object* l_Std_Iter_Partial_atIdxSlow_x3f(lean_object* v_00_u03b1_43_, lean_object* v_00_u03b2_44_, lean_object* v_inst_45_, lean_object* v_n_46_, lean_object* v_it_47_){
_start:
{
lean_object* v___x_48_; 
v___x_48_ = l_Std_Iter_atIdxSlow_x3f___redArg(v_inst_45_, v_n_46_, v_it_47_);
return v___x_48_;
}
}
LEAN_EXPORT lean_object* l_Std_Iter_atIdx_x3f___redArg(lean_object* v_inst_49_, lean_object* v_n_50_, lean_object* v_it_51_){
_start:
{
lean_object* v___x_52_; 
v___x_52_ = lean_apply_2(v_inst_49_, v_it_51_, v_n_50_);
if (lean_obj_tag(v___x_52_) == 0)
{
lean_object* v_out_53_; lean_object* v___x_54_; 
v_out_53_ = lean_ctor_get(v___x_52_, 1);
lean_inc(v_out_53_);
lean_dec_ref_known(v___x_52_, 2);
v___x_54_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_54_, 0, v_out_53_);
return v___x_54_;
}
else
{
lean_object* v___x_55_; 
lean_dec(v___x_52_);
v___x_55_ = lean_box(0);
return v___x_55_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Iter_atIdx_x3f(lean_object* v_00_u03b1_56_, lean_object* v_00_u03b2_57_, lean_object* v_inst_58_, lean_object* v_inst_59_, lean_object* v_n_60_, lean_object* v_it_61_){
_start:
{
lean_object* v___x_62_; 
v___x_62_ = lean_apply_2(v_inst_59_, v_it_61_, v_n_60_);
if (lean_obj_tag(v___x_62_) == 0)
{
lean_object* v_out_63_; lean_object* v___x_64_; 
v_out_63_ = lean_ctor_get(v___x_62_, 1);
lean_inc(v_out_63_);
lean_dec_ref_known(v___x_62_, 2);
v___x_64_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_64_, 0, v_out_63_);
return v___x_64_;
}
else
{
lean_object* v___x_65_; 
lean_dec(v___x_62_);
v___x_65_ = lean_box(0);
return v___x_65_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Iter_atIdx_x3f___boxed(lean_object* v_00_u03b1_66_, lean_object* v_00_u03b2_67_, lean_object* v_inst_68_, lean_object* v_inst_69_, lean_object* v_n_70_, lean_object* v_it_71_){
_start:
{
lean_object* v_res_72_; 
v_res_72_ = l_Std_Iter_atIdx_x3f(v_00_u03b1_66_, v_00_u03b2_67_, v_inst_68_, v_inst_69_, v_n_70_, v_it_71_);
lean_dec(v_inst_68_);
return v_res_72_;
}
}
lean_object* runtime_initialize_Init_Data_Iterators_Consumers_Monadic_Access(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Consumers_Partial(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Consumers_Total(uint8_t builtin);
lean_object* runtime_initialize_Init_Ext(uint8_t builtin);
lean_object* runtime_initialize_Init_WFExtrinsicFix(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Iterators_Consumers_Access(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Iterators_Consumers_Monadic_Access(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers_Partial(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers_Total(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Ext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_WFExtrinsicFix(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Iterators_Consumers_Access(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Iterators_Consumers_Monadic_Access(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Consumers_Partial(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Consumers_Total(uint8_t builtin);
lean_object* initialize_Init_Ext(uint8_t builtin);
lean_object* initialize_Init_WFExtrinsicFix(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Iterators_Consumers_Access(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Iterators_Consumers_Monadic_Access(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Consumers_Partial(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Consumers_Total(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Ext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_WFExtrinsicFix(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers_Access(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Iterators_Consumers_Access(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Iterators_Consumers_Access(builtin);
}
#ifdef __cplusplus
}
#endif
