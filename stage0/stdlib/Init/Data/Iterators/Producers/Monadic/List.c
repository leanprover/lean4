// Lean compiler output
// Module: Init.Data.Iterators.Producers.Monadic.List
// Imports: public import Init.Data.Iterators.Consumers import Init.Data.Nat.Lemmas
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
LEAN_EXPORT lean_object* l_List_iterM___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_iterM___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_iterM(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_iterM___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Iterators_Types_ListIterator_instIterator___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Iterators_Types_ListIterator_instIterator___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Iterators_Types_ListIterator_instIterator(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Producers_Monadic_List_0__Std_Iterators_Types_ListIterator_instFinitenessRelation___redArg();
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Producers_Monadic_List_0__Std_Iterators_Types_ListIterator_instFinitenessRelation___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Producers_Monadic_List_0__Std_Iterators_Types_ListIterator_instFinitenessRelation(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Producers_Monadic_List_0__Std_Iterators_Types_ListIterator_instFinitenessRelation___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Iterators_Types_ListIterator_instIteratorLoop___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Iterators_Types_ListIterator_instIteratorLoop___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Iterators_Types_ListIterator_instIteratorLoop___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Iterators_Types_ListIterator_instIteratorLoop___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Iterators_Types_ListIterator_instIteratorLoop___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Iterators_Types_ListIterator_instIteratorLoop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_iterM___redArg(lean_object* v_l_1_){
_start:
{
lean_inc(v_l_1_);
return v_l_1_;
}
}
LEAN_EXPORT lean_object* l_List_iterM___redArg___boxed(lean_object* v_l_2_){
_start:
{
lean_object* v_res_3_; 
v_res_3_ = l_List_iterM___redArg(v_l_2_);
lean_dec(v_l_2_);
return v_res_3_;
}
}
LEAN_EXPORT lean_object* l_List_iterM(lean_object* v_00_u03b1_4_, lean_object* v_l_5_, lean_object* v_m_6_, lean_object* v_inst_7_){
_start:
{
lean_inc(v_l_5_);
return v_l_5_;
}
}
LEAN_EXPORT lean_object* l_List_iterM___boxed(lean_object* v_00_u03b1_8_, lean_object* v_l_9_, lean_object* v_m_10_, lean_object* v_inst_11_){
_start:
{
lean_object* v_res_12_; 
v_res_12_ = l_List_iterM(v_00_u03b1_8_, v_l_9_, v_m_10_, v_inst_11_);
lean_dec(v_inst_11_);
lean_dec(v_l_9_);
return v_res_12_;
}
}
LEAN_EXPORT lean_object* l_Std_Iterators_Types_ListIterator_instIterator___redArg___lam__0(lean_object* v_inst_13_, lean_object* v_it_14_){
_start:
{
if (!lean_is_scalar(v_it_14_))
{
lean_object* v_head_17_; lean_object* v_tail_18_; lean_object* v___x_20_; uint8_t v_isShared_21_; uint8_t v_isSharedCheck_26_; 
v_head_17_ = lean_ctor_get(v_it_14_, 0);
v_tail_18_ = lean_ctor_get(v_it_14_, 1);
v_isSharedCheck_26_ = !lean_is_exclusive(v_it_14_);
if (v_isSharedCheck_26_ == 0)
{
v___x_20_ = v_it_14_;
v_isShared_21_ = v_isSharedCheck_26_;
goto v_resetjp_19_;
}
else
{
lean_inc(v_tail_18_);
lean_inc(v_head_17_);
lean_dec(v_it_14_);
v___x_20_ = lean_box(0);
v_isShared_21_ = v_isSharedCheck_26_;
goto v_resetjp_19_;
}
v_resetjp_19_:
{
lean_object* v___x_23_; 
if (v_isShared_21_ == 0)
{
lean_ctor_set_tag(v___x_20_, 0);
lean_ctor_set(v___x_20_, 1, v_head_17_);
lean_ctor_set(v___x_20_, 0, v_tail_18_);
v___x_23_ = v___x_20_;
goto v_reusejp_22_;
}
else
{
lean_object* v_reuseFailAlloc_25_; 
v_reuseFailAlloc_25_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_25_, 0, v_tail_18_);
lean_ctor_set(v_reuseFailAlloc_25_, 1, v_head_17_);
v___x_23_ = v_reuseFailAlloc_25_;
goto v_reusejp_22_;
}
v_reusejp_22_:
{
lean_object* v___x_24_; 
v___x_24_ = lean_apply_2(v_inst_13_, lean_box(0), v___x_23_);
return v___x_24_;
}
}
}
else
{
lean_object* v___x_15_; lean_object* v___x_16_; 
v___x_15_ = lean_box(2);
v___x_16_ = lean_apply_2(v_inst_13_, lean_box(0), v___x_15_);
return v___x_16_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Iterators_Types_ListIterator_instIterator___redArg(lean_object* v_inst_27_){
_start:
{
lean_object* v___f_28_; 
v___f_28_ = lean_alloc_closure((void*)(l_Std_Iterators_Types_ListIterator_instIterator___redArg___lam__0), 2, 1);
lean_closure_set(v___f_28_, 0, v_inst_27_);
return v___f_28_;
}
}
LEAN_EXPORT lean_object* l_Std_Iterators_Types_ListIterator_instIterator(lean_object* v_m_29_, lean_object* v_00_u03b1_30_, lean_object* v_inst_31_){
_start:
{
lean_object* v___f_32_; 
v___f_32_ = lean_alloc_closure((void*)(l_Std_Iterators_Types_ListIterator_instIterator___redArg___lam__0), 2, 1);
lean_closure_set(v___f_32_, 0, v_inst_31_);
return v___f_32_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Producers_Monadic_List_0__Std_Iterators_Types_ListIterator_instFinitenessRelation___redArg(){
_start:
{
lean_object* v___x_34_; 
v___x_34_ = lean_box(0);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Producers_Monadic_List_0__Std_Iterators_Types_ListIterator_instFinitenessRelation___redArg___boxed(lean_object* v___dummy_35_){
_start:
{
lean_object* v_res_36_; 
v_res_36_ = l___private_Init_Data_Iterators_Producers_Monadic_List_0__Std_Iterators_Types_ListIterator_instFinitenessRelation___redArg();
return v_res_36_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Producers_Monadic_List_0__Std_Iterators_Types_ListIterator_instFinitenessRelation(lean_object* v_00_u03b1_37_, lean_object* v_m_38_, lean_object* v_inst_39_){
_start:
{
lean_object* v___x_40_; 
v___x_40_ = lean_box(0);
return v___x_40_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Producers_Monadic_List_0__Std_Iterators_Types_ListIterator_instFinitenessRelation___boxed(lean_object* v_00_u03b1_41_, lean_object* v_m_42_, lean_object* v_inst_43_){
_start:
{
lean_object* v_res_44_; 
v_res_44_ = l___private_Init_Data_Iterators_Producers_Monadic_List_0__Std_Iterators_Types_ListIterator_instFinitenessRelation(v_00_u03b1_41_, v_m_42_, v_inst_43_);
lean_dec(v_inst_43_);
return v_res_44_;
}
}
LEAN_EXPORT lean_object* l_Std_Iterators_Types_ListIterator_instIteratorLoop___redArg___lam__0(lean_object* v_toPure_45_, lean_object* v_recur_46_, lean_object* v_it_47_, lean_object* v_____do__lift_48_){
_start:
{
if (lean_ptr_tag(v_____do__lift_48_) == 0)
{
lean_object* v_a_49_; lean_object* v___x_50_; 
lean_dec(v_it_47_);
lean_dec(v_recur_46_);
v_a_49_ = lean_ctor_get(v_____do__lift_48_, 0);
lean_inc(v_a_49_);
lean_dec_ref_known(v_____do__lift_48_, 1);
v___x_50_ = lean_apply_2(v_toPure_45_, lean_box(0), v_a_49_);
return v___x_50_;
}
else
{
lean_object* v_a_51_; lean_object* v___x_52_; 
lean_dec(v_toPure_45_);
v_a_51_ = lean_ctor_get(v_____do__lift_48_, 0);
lean_inc(v_a_51_);
lean_dec_ref_known(v_____do__lift_48_, 1);
v___x_52_ = lean_apply_4(v_recur_46_, v_it_47_, v_a_51_, lean_box(0), lean_box(0));
return v___x_52_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Iterators_Types_ListIterator_instIteratorLoop___redArg___lam__1(lean_object* v_toPure_53_, lean_object* v_recur_54_, lean_object* v___y_55_, lean_object* v_acc_56_, lean_object* v_toBind_57_, lean_object* v_s_58_){
_start:
{
switch(lean_obj_tag(v_s_58_))
{
case 0:
{
lean_object* v_it_59_; lean_object* v_out_60_; lean_object* v___f_61_; lean_object* v___x_62_; lean_object* v___x_63_; 
v_it_59_ = lean_ctor_get(v_s_58_, 0);
lean_inc(v_it_59_);
v_out_60_ = lean_ctor_get(v_s_58_, 1);
lean_inc(v_out_60_);
lean_dec_ref_known(v_s_58_, 2);
v___f_61_ = lean_alloc_closure((void*)(l_Std_Iterators_Types_ListIterator_instIteratorLoop___redArg___lam__0), 4, 3);
lean_closure_set(v___f_61_, 0, v_toPure_53_);
lean_closure_set(v___f_61_, 1, v_recur_54_);
lean_closure_set(v___f_61_, 2, v_it_59_);
v___x_62_ = lean_apply_3(v___y_55_, v_out_60_, lean_box(0), v_acc_56_);
v___x_63_ = lean_apply_4(v_toBind_57_, lean_box(0), lean_box(0), v___x_62_, v___f_61_);
return v___x_63_;
}
case 1:
{
lean_object* v_it_64_; lean_object* v___x_65_; 
lean_dec(v_toBind_57_);
lean_dec(v___y_55_);
lean_dec(v_toPure_53_);
v_it_64_ = lean_ctor_get(v_s_58_, 0);
lean_inc(v_it_64_);
lean_dec_ref_known(v_s_58_, 1);
v___x_65_ = lean_apply_4(v_recur_54_, v_it_64_, v_acc_56_, lean_box(0), lean_box(0));
return v___x_65_;
}
case 2:
{
lean_object* v___x_66_; 
lean_dec(v_toBind_57_);
lean_dec(v___y_55_);
lean_dec(v_recur_54_);
v___x_66_ = lean_apply_2(v_toPure_53_, lean_box(0), v_acc_56_);
return v___x_66_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Iterators_Types_ListIterator_instIteratorLoop___redArg___lam__2(lean_object* v_toPure_67_, lean_object* v___y_68_, lean_object* v_toBind_69_, lean_object* v_toPure_70_, lean_object* v_lift_71_, lean_object* v_it_72_, lean_object* v_acc_73_, lean_object* v_hP_74_, lean_object* v_recur_75_){
_start:
{
lean_object* v___f_76_; 
v___f_76_ = lean_alloc_closure((void*)(l_Std_Iterators_Types_ListIterator_instIteratorLoop___redArg___lam__1), 6, 5);
lean_closure_set(v___f_76_, 0, v_toPure_67_);
lean_closure_set(v___f_76_, 1, v_recur_75_);
lean_closure_set(v___f_76_, 2, v___y_68_);
lean_closure_set(v___f_76_, 3, v_acc_73_);
lean_closure_set(v___f_76_, 4, v_toBind_69_);
if (!lean_is_scalar(v_it_72_))
{
lean_object* v_head_80_; lean_object* v_tail_81_; lean_object* v___x_83_; uint8_t v_isShared_84_; uint8_t v_isSharedCheck_90_; 
v_head_80_ = lean_ctor_get(v_it_72_, 0);
v_tail_81_ = lean_ctor_get(v_it_72_, 1);
v_isSharedCheck_90_ = !lean_is_exclusive(v_it_72_);
if (v_isSharedCheck_90_ == 0)
{
v___x_83_ = v_it_72_;
v_isShared_84_ = v_isSharedCheck_90_;
goto v_resetjp_82_;
}
else
{
lean_inc(v_tail_81_);
lean_inc(v_head_80_);
lean_dec(v_it_72_);
v___x_83_ = lean_box(0);
v_isShared_84_ = v_isSharedCheck_90_;
goto v_resetjp_82_;
}
v_resetjp_82_:
{
lean_object* v___x_86_; 
if (v_isShared_84_ == 0)
{
lean_ctor_set_tag(v___x_83_, 0);
lean_ctor_set(v___x_83_, 1, v_head_80_);
lean_ctor_set(v___x_83_, 0, v_tail_81_);
v___x_86_ = v___x_83_;
goto v_reusejp_85_;
}
else
{
lean_object* v_reuseFailAlloc_89_; 
v_reuseFailAlloc_89_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_89_, 0, v_tail_81_);
lean_ctor_set(v_reuseFailAlloc_89_, 1, v_head_80_);
v___x_86_ = v_reuseFailAlloc_89_;
goto v_reusejp_85_;
}
v_reusejp_85_:
{
lean_object* v___x_87_; lean_object* v___x_88_; 
v___x_87_ = lean_apply_2(v_toPure_70_, lean_box(0), v___x_86_);
v___x_88_ = lean_apply_4(v_lift_71_, lean_box(0), lean_box(0), v___f_76_, v___x_87_);
return v___x_88_;
}
}
}
else
{
lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; 
v___x_77_ = lean_box(2);
v___x_78_ = lean_apply_2(v_toPure_70_, lean_box(0), v___x_77_);
v___x_79_ = lean_apply_4(v_lift_71_, lean_box(0), lean_box(0), v___f_76_, v___x_78_);
return v___x_79_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Iterators_Types_ListIterator_instIteratorLoop___redArg___lam__3(lean_object* v_inst_91_, lean_object* v_toPure_92_, lean_object* v_lift_93_, lean_object* v_00_u03b3_94_, lean_object* v_Pl_95_, lean_object* v_it_96_, lean_object* v_init_97_, lean_object* v___y_98_){
_start:
{
lean_object* v_toApplicative_99_; lean_object* v_toBind_100_; lean_object* v_toPure_101_; lean_object* v___f_102_; lean_object* v___x_103_; 
v_toApplicative_99_ = lean_ctor_get(v_inst_91_, 0);
lean_inc_ref(v_toApplicative_99_);
v_toBind_100_ = lean_ctor_get(v_inst_91_, 1);
lean_inc(v_toBind_100_);
lean_dec_ref(v_inst_91_);
v_toPure_101_ = lean_ctor_get(v_toApplicative_99_, 1);
lean_inc(v_toPure_101_);
lean_dec_ref(v_toApplicative_99_);
v___f_102_ = lean_alloc_closure((void*)(l_Std_Iterators_Types_ListIterator_instIteratorLoop___redArg___lam__2), 9, 5);
lean_closure_set(v___f_102_, 0, v_toPure_101_);
lean_closure_set(v___f_102_, 1, v___y_98_);
lean_closure_set(v___f_102_, 2, v_toBind_100_);
lean_closure_set(v___f_102_, 3, v_toPure_92_);
lean_closure_set(v___f_102_, 4, v_lift_93_);
v___x_103_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_102_, v_it_96_, v_init_97_, lean_box(0));
return v___x_103_;
}
}
LEAN_EXPORT lean_object* l_Std_Iterators_Types_ListIterator_instIteratorLoop___redArg(lean_object* v_inst_104_, lean_object* v_inst_105_){
_start:
{
lean_object* v_toApplicative_106_; lean_object* v_toPure_107_; lean_object* v___f_108_; 
v_toApplicative_106_ = lean_ctor_get(v_inst_104_, 0);
lean_inc_ref(v_toApplicative_106_);
lean_dec_ref(v_inst_104_);
v_toPure_107_ = lean_ctor_get(v_toApplicative_106_, 1);
lean_inc(v_toPure_107_);
lean_dec_ref(v_toApplicative_106_);
v___f_108_ = lean_alloc_closure((void*)(l_Std_Iterators_Types_ListIterator_instIteratorLoop___redArg___lam__3), 8, 2);
lean_closure_set(v___f_108_, 0, v_inst_105_);
lean_closure_set(v___f_108_, 1, v_toPure_107_);
return v___f_108_;
}
}
LEAN_EXPORT lean_object* l_Std_Iterators_Types_ListIterator_instIteratorLoop(lean_object* v_m_109_, lean_object* v_00_u03b1_110_, lean_object* v_inst_111_, lean_object* v_n_112_, lean_object* v_inst_113_){
_start:
{
lean_object* v_toApplicative_114_; lean_object* v_toPure_115_; lean_object* v___f_116_; 
v_toApplicative_114_ = lean_ctor_get(v_inst_111_, 0);
lean_inc_ref(v_toApplicative_114_);
lean_dec_ref(v_inst_111_);
v_toPure_115_ = lean_ctor_get(v_toApplicative_114_, 1);
lean_inc(v_toPure_115_);
lean_dec_ref(v_toApplicative_114_);
v___f_116_ = lean_alloc_closure((void*)(l_Std_Iterators_Types_ListIterator_instIteratorLoop___redArg___lam__3), 8, 2);
lean_closure_set(v___f_116_, 0, v_inst_113_);
lean_closure_set(v___f_116_, 1, v_toPure_115_);
return v___f_116_;
}
}
lean_object* runtime_initialize_Init_Data_Iterators_Consumers(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Lemmas(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Iterators_Producers_Monadic_List(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Iterators_Consumers(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Iterators_Producers_Monadic_List(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Iterators_Consumers(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Lemmas(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Iterators_Producers_Monadic_List(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Iterators_Consumers(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Producers_Monadic_List(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Iterators_Producers_Monadic_List(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Iterators_Producers_Monadic_List(builtin);
}
#ifdef __cplusplus
}
#endif
