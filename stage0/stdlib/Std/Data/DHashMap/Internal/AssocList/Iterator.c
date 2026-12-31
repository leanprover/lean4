// Lean compiler output
// Module: Std.Data.DHashMap.Internal.AssocList.Iterator
// Imports: import Init.Data.Nat.Lemmas public import Init.Data.Iterators.Consumers public import Std.Data.DHashMap.Internal.AssocList.Basic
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
lean_object* l_WellFounded_opaqueFix_u2083___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_instIteratorAssocListIteratorIdSigma___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_instIteratorAssocListIteratorIdSigma___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Std_DHashMap_Internal_AssocList_instIteratorAssocListIteratorIdSigma___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DHashMap_Internal_AssocList_instIteratorAssocListIteratorIdSigma___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DHashMap_Internal_AssocList_instIteratorAssocListIteratorIdSigma___redArg___closed__0 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_instIteratorAssocListIteratorIdSigma___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_instIteratorAssocListIteratorIdSigma___redArg();
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_instIteratorAssocListIteratorIdSigma___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_instIteratorAssocListIteratorIdSigma(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Iterator_0__Std_DHashMap_Internal_AssocList_AssocListIterator_finitenessRelation___redArg();
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Iterator_0__Std_DHashMap_Internal_AssocList_AssocListIterator_finitenessRelation___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Iterator_0__Std_DHashMap_Internal_AssocList_AssocListIterator_finitenessRelation(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_instIteratorLoopAssocListIteratorIdSigmaOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_instIteratorLoopAssocListIteratorIdSigmaOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_instIteratorLoopAssocListIteratorIdSigmaOfMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_instIteratorLoopAssocListIteratorIdSigmaOfMonad___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_instIteratorLoopAssocListIteratorIdSigmaOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_instIteratorLoopAssocListIteratorIdSigmaOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_instIteratorLoopAssocListIteratorIdSigmaOfMonad(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_iter___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_iter___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_iter(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_iter___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_instIteratorAssocListIteratorIdSigma___redArg___lam__0(lean_object* v_it_1_){
_start:
{
if (!lean_is_scalar(v_it_1_))
{
lean_object* v_key_3_; lean_object* v_value_4_; lean_object* v_tail_5_; lean_object* v___x_6_; lean_object* v___x_7_; 
v_key_3_ = lean_ctor_get(v_it_1_, 0);
v_value_4_ = lean_ctor_get(v_it_1_, 1);
v_tail_5_ = lean_ctor_get(v_it_1_, 2);
lean_inc(v_value_4_);
lean_inc(v_key_3_);
v___x_6_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6_, 0, v_key_3_);
lean_ctor_set(v___x_6_, 1, v_value_4_);
lean_inc(v_tail_5_);
v___x_7_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7_, 0, v_tail_5_);
lean_ctor_set(v___x_7_, 1, v___x_6_);
return v___x_7_;
}
else
{
lean_object* v___x_2_; 
v___x_2_ = lean_box(2);
return v___x_2_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_instIteratorAssocListIteratorIdSigma___redArg___lam__0___boxed(lean_object* v_it_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l_Std_DHashMap_Internal_AssocList_instIteratorAssocListIteratorIdSigma___redArg___lam__0(v_it_8_);
lean_dec(v_it_8_);
return v_res_9_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_instIteratorAssocListIteratorIdSigma___redArg(){
_start:
{
lean_object* v___f_12_; 
v___f_12_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_instIteratorAssocListIteratorIdSigma___redArg___closed__0));
return v___f_12_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_instIteratorAssocListIteratorIdSigma___redArg___boxed(lean_object* v___dummy_13_){
_start:
{
lean_object* v_res_14_; 
v_res_14_ = l_Std_DHashMap_Internal_AssocList_instIteratorAssocListIteratorIdSigma___redArg();
return v_res_14_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_instIteratorAssocListIteratorIdSigma(lean_object* v_00_u03b1_15_, lean_object* v_00_u03b2_16_){
_start:
{
lean_object* v___f_17_; 
v___f_17_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_instIteratorAssocListIteratorIdSigma___redArg___closed__0));
return v___f_17_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Iterator_0__Std_DHashMap_Internal_AssocList_AssocListIterator_finitenessRelation___redArg(){
_start:
{
lean_object* v___x_19_; 
v___x_19_ = lean_box(0);
return v___x_19_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Iterator_0__Std_DHashMap_Internal_AssocList_AssocListIterator_finitenessRelation___redArg___boxed(lean_object* v___dummy_20_){
_start:
{
lean_object* v_res_21_; 
v_res_21_ = l___private_Std_Data_DHashMap_Internal_AssocList_Iterator_0__Std_DHashMap_Internal_AssocList_AssocListIterator_finitenessRelation___redArg();
return v_res_21_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Iterator_0__Std_DHashMap_Internal_AssocList_AssocListIterator_finitenessRelation(lean_object* v_00_u03b1_22_, lean_object* v_00_u03b2_23_){
_start:
{
lean_object* v___x_24_; 
v___x_24_ = lean_box(0);
return v___x_24_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_instIteratorLoopAssocListIteratorIdSigmaOfMonad___redArg___lam__0(lean_object* v_toPure_25_, lean_object* v_recur_26_, lean_object* v_it_27_, lean_object* v_____do__lift_28_){
_start:
{
if (lean_ptr_tag(v_____do__lift_28_) == 0)
{
lean_object* v_a_29_; lean_object* v___x_30_; 
lean_dec(v_it_27_);
lean_dec(v_recur_26_);
v_a_29_ = lean_ctor_get(v_____do__lift_28_, 0);
lean_inc(v_a_29_);
lean_dec_ref_known(v_____do__lift_28_, 1);
v___x_30_ = lean_apply_2(v_toPure_25_, lean_box(0), v_a_29_);
return v___x_30_;
}
else
{
lean_object* v_a_31_; lean_object* v___x_32_; 
lean_dec(v_toPure_25_);
v_a_31_ = lean_ctor_get(v_____do__lift_28_, 0);
lean_inc(v_a_31_);
lean_dec_ref_known(v_____do__lift_28_, 1);
v___x_32_ = lean_apply_4(v_recur_26_, v_it_27_, v_a_31_, lean_box(0), lean_box(0));
return v___x_32_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_instIteratorLoopAssocListIteratorIdSigmaOfMonad___redArg___lam__1(lean_object* v_toPure_33_, lean_object* v_recur_34_, lean_object* v___y_35_, lean_object* v_acc_36_, lean_object* v_toBind_37_, lean_object* v_s_38_){
_start:
{
switch(lean_obj_tag(v_s_38_))
{
case 0:
{
lean_object* v_it_39_; lean_object* v_out_40_; lean_object* v___f_41_; lean_object* v___x_42_; lean_object* v___x_43_; 
v_it_39_ = lean_ctor_get(v_s_38_, 0);
lean_inc(v_it_39_);
v_out_40_ = lean_ctor_get(v_s_38_, 1);
lean_inc(v_out_40_);
lean_dec_ref_known(v_s_38_, 2);
v___f_41_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_AssocList_instIteratorLoopAssocListIteratorIdSigmaOfMonad___redArg___lam__0), 4, 3);
lean_closure_set(v___f_41_, 0, v_toPure_33_);
lean_closure_set(v___f_41_, 1, v_recur_34_);
lean_closure_set(v___f_41_, 2, v_it_39_);
v___x_42_ = lean_apply_3(v___y_35_, v_out_40_, lean_box(0), v_acc_36_);
v___x_43_ = lean_apply_4(v_toBind_37_, lean_box(0), lean_box(0), v___x_42_, v___f_41_);
return v___x_43_;
}
case 1:
{
lean_object* v_it_44_; lean_object* v___x_45_; 
lean_dec(v_toBind_37_);
lean_dec(v___y_35_);
lean_dec(v_toPure_33_);
v_it_44_ = lean_ctor_get(v_s_38_, 0);
lean_inc(v_it_44_);
lean_dec_ref_known(v_s_38_, 1);
v___x_45_ = lean_apply_4(v_recur_34_, v_it_44_, v_acc_36_, lean_box(0), lean_box(0));
return v___x_45_;
}
case 2:
{
lean_object* v___x_46_; 
lean_dec(v_toBind_37_);
lean_dec(v___y_35_);
lean_dec(v_recur_34_);
v___x_46_ = lean_apply_2(v_toPure_33_, lean_box(0), v_acc_36_);
return v___x_46_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_instIteratorLoopAssocListIteratorIdSigmaOfMonad___redArg___lam__2(lean_object* v_toPure_47_, lean_object* v___y_48_, lean_object* v_toBind_49_, lean_object* v_lift_50_, lean_object* v_it_51_, lean_object* v_acc_52_, lean_object* v_hP_53_, lean_object* v_recur_54_){
_start:
{
lean_object* v___f_55_; 
v___f_55_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_AssocList_instIteratorLoopAssocListIteratorIdSigmaOfMonad___redArg___lam__1), 6, 5);
lean_closure_set(v___f_55_, 0, v_toPure_47_);
lean_closure_set(v___f_55_, 1, v_recur_54_);
lean_closure_set(v___f_55_, 2, v___y_48_);
lean_closure_set(v___f_55_, 3, v_acc_52_);
lean_closure_set(v___f_55_, 4, v_toBind_49_);
if (!lean_is_scalar(v_it_51_))
{
lean_object* v_key_58_; lean_object* v_value_59_; lean_object* v_tail_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; 
v_key_58_ = lean_ctor_get(v_it_51_, 0);
v_value_59_ = lean_ctor_get(v_it_51_, 1);
v_tail_60_ = lean_ctor_get(v_it_51_, 2);
lean_inc(v_value_59_);
lean_inc(v_key_58_);
v___x_61_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_61_, 0, v_key_58_);
lean_ctor_set(v___x_61_, 1, v_value_59_);
lean_inc(v_tail_60_);
v___x_62_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_62_, 0, v_tail_60_);
lean_ctor_set(v___x_62_, 1, v___x_61_);
v___x_63_ = lean_apply_4(v_lift_50_, lean_box(0), lean_box(0), v___f_55_, v___x_62_);
return v___x_63_;
}
else
{
lean_object* v___x_56_; lean_object* v___x_57_; 
v___x_56_ = lean_box(2);
v___x_57_ = lean_apply_4(v_lift_50_, lean_box(0), lean_box(0), v___f_55_, v___x_56_);
return v___x_57_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_instIteratorLoopAssocListIteratorIdSigmaOfMonad___redArg___lam__2___boxed(lean_object* v_toPure_64_, lean_object* v___y_65_, lean_object* v_toBind_66_, lean_object* v_lift_67_, lean_object* v_it_68_, lean_object* v_acc_69_, lean_object* v_hP_70_, lean_object* v_recur_71_){
_start:
{
lean_object* v_res_72_; 
v_res_72_ = l_Std_DHashMap_Internal_AssocList_instIteratorLoopAssocListIteratorIdSigmaOfMonad___redArg___lam__2(v_toPure_64_, v___y_65_, v_toBind_66_, v_lift_67_, v_it_68_, v_acc_69_, v_hP_70_, v_recur_71_);
lean_dec(v_it_68_);
return v_res_72_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_instIteratorLoopAssocListIteratorIdSigmaOfMonad___redArg___lam__3(lean_object* v_inst_73_, lean_object* v_lift_74_, lean_object* v_00_u03b3_75_, lean_object* v_Pl_76_, lean_object* v_it_77_, lean_object* v_init_78_, lean_object* v___y_79_){
_start:
{
lean_object* v_toApplicative_80_; lean_object* v_toBind_81_; lean_object* v_toPure_82_; lean_object* v___f_83_; lean_object* v___x_84_; 
v_toApplicative_80_ = lean_ctor_get(v_inst_73_, 0);
lean_inc_ref(v_toApplicative_80_);
v_toBind_81_ = lean_ctor_get(v_inst_73_, 1);
lean_inc(v_toBind_81_);
lean_dec_ref(v_inst_73_);
v_toPure_82_ = lean_ctor_get(v_toApplicative_80_, 1);
lean_inc(v_toPure_82_);
lean_dec_ref(v_toApplicative_80_);
v___f_83_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_AssocList_instIteratorLoopAssocListIteratorIdSigmaOfMonad___redArg___lam__2___boxed), 8, 4);
lean_closure_set(v___f_83_, 0, v_toPure_82_);
lean_closure_set(v___f_83_, 1, v___y_79_);
lean_closure_set(v___f_83_, 2, v_toBind_81_);
lean_closure_set(v___f_83_, 3, v_lift_74_);
v___x_84_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_83_, v_it_77_, v_init_78_, lean_box(0));
return v___x_84_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_instIteratorLoopAssocListIteratorIdSigmaOfMonad___redArg(lean_object* v_inst_85_){
_start:
{
lean_object* v___f_86_; 
v___f_86_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_AssocList_instIteratorLoopAssocListIteratorIdSigmaOfMonad___redArg___lam__3), 7, 1);
lean_closure_set(v___f_86_, 0, v_inst_85_);
return v___f_86_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_instIteratorLoopAssocListIteratorIdSigmaOfMonad(lean_object* v_00_u03b1_87_, lean_object* v_00_u03b2_88_, lean_object* v_m_89_, lean_object* v_inst_90_){
_start:
{
lean_object* v___f_91_; 
v___f_91_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_AssocList_instIteratorLoopAssocListIteratorIdSigmaOfMonad___redArg___lam__3), 7, 1);
lean_closure_set(v___f_91_, 0, v_inst_90_);
return v___f_91_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_iter___redArg(lean_object* v_l_92_){
_start:
{
lean_inc(v_l_92_);
return v_l_92_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_iter___redArg___boxed(lean_object* v_l_93_){
_start:
{
lean_object* v_res_94_; 
v_res_94_ = l_Std_DHashMap_Internal_AssocList_iter___redArg(v_l_93_);
lean_dec(v_l_93_);
return v_res_94_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_iter(lean_object* v_00_u03b1_95_, lean_object* v_00_u03b2_96_, lean_object* v_l_97_){
_start:
{
lean_inc(v_l_97_);
return v_l_97_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_iter___boxed(lean_object* v_00_u03b1_98_, lean_object* v_00_u03b2_99_, lean_object* v_l_100_){
_start:
{
lean_object* v_res_101_; 
v_res_101_ = l_Std_DHashMap_Internal_AssocList_iter(v_00_u03b1_98_, v_00_u03b2_99_, v_l_100_);
lean_dec(v_l_100_);
return v_res_101_;
}
}
lean_object* runtime_initialize_Init_Data_Nat_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Consumers(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_DHashMap_Internal_AssocList_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Data_DHashMap_Internal_AssocList_Iterator(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Nat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_DHashMap_Internal_AssocList_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Data_DHashMap_Internal_AssocList_Iterator(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Nat_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Consumers(uint8_t builtin);
lean_object* initialize_Std_Data_DHashMap_Internal_AssocList_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Data_DHashMap_Internal_AssocList_Iterator(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Nat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Consumers(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_DHashMap_Internal_AssocList_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_DHashMap_Internal_AssocList_Iterator(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Data_DHashMap_Internal_AssocList_Iterator(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Data_DHashMap_Internal_AssocList_Iterator(builtin);
}
#ifdef __cplusplus
}
#endif
