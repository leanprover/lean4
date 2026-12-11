// Lean compiler output
// Module: Init.Data.Range.Polymorphic.RangeIterator
// Imports: import Init.Data.Iterators.Lemmas.Consumers.Monadic.Loop public import Init.Data.Range.Polymorphic.PRange public import Init.Data.Iterators.Consumers.Monadic.Access public import Init.Data.Iterators.Consumers.Monadic.Loop import Init.ByCases import Init.Data.Bool import Init.Data.List.Lemmas import Init.Data.List.Sublist import Init.Data.Option.Lemmas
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
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_Monadic_step___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_Monadic_step(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_step___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_step(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxc_instIteratorIteratorIdOfUpwardEnumerableOfDecidableLE___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxc_instIteratorIteratorIdOfUpwardEnumerableOfDecidableLE___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxc_instIteratorIteratorIdOfUpwardEnumerableOfDecidableLE(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_Monadic_step_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_Monadic_step_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_IterStep_successor_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_IterStep_successor_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instFinitenessRelation___redArg();
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instFinitenessRelation___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instFinitenessRelation(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instFinitenessRelation___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instProductivenessRelation___redArg();
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instProductivenessRelation___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instProductivenessRelation(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instProductivenessRelation___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instIteratorAccess_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instIteratorAccess_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorAccess___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorAccess___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorAccess(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop_loop___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop_loop___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop_loop___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instIteratorLoop_loop_wf_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instIteratorLoop_loop_wf_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instIteratorLoop_loop_wf_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instIteratorLoop_loop_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instIteratorLoop_loop_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instIteratorLoop_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instIteratorLoop_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instIteratorLoop_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_IterM_DefaultConsumers_forIn_x27_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_IterM_DefaultConsumers_forIn_x27_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_IterM_DefaultConsumers_forIn_x27_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_IterM_DefaultConsumers_forIn_x27_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_IterM_DefaultConsumers_forIn_x27_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_IterM_DefaultConsumers_forIn_x27_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_Monadic_step___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_Monadic_step(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_step___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_step(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxo_instIteratorIteratorIdOfUpwardEnumerableOfDecidableLT___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxo_instIteratorIteratorIdOfUpwardEnumerableOfDecidableLT___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxo_instIteratorIteratorIdOfUpwardEnumerableOfDecidableLT(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instFinitenessRelation___redArg();
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instFinitenessRelation___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instFinitenessRelation(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instFinitenessRelation___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instProductivenessRelation___redArg();
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instProductivenessRelation___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instProductivenessRelation(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instProductivenessRelation___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_instIteratorAccess___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_instIteratorAccess___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_instIteratorAccess(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_instIteratorLoop_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_instIteratorLoop_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_instIteratorLoop___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_instIteratorLoop___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_instIteratorLoop___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_instIteratorLoop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instIteratorLoop_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instIteratorLoop_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instIteratorLoop_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_Monadic_step___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_Monadic_step(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_step___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_step(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxi_instIteratorIteratorIdOfUpwardEnumerable___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxi_instIteratorIteratorIdOfUpwardEnumerable___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxi_instIteratorIteratorIdOfUpwardEnumerable(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instFinitenessRelation___redArg();
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instFinitenessRelation___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instFinitenessRelation(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instFinitenessRelation___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instProductivenessRelation___redArg();
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instProductivenessRelation___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instProductivenessRelation(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instProductivenessRelation___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorAccess___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorAccess___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorAccess(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorLoop_loop___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorLoop_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorLoop_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorLoop___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorLoop___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorLoop___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorLoop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instIteratorLoop_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instIteratorLoop_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instIteratorLoop_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_Monadic_step___redArg(lean_object* v_inst_1_, lean_object* v_inst_2_, lean_object* v_it_3_){
_start:
{
lean_object* v_next_4_; 
v_next_4_ = lean_ctor_get(v_it_3_, 0);
lean_inc(v_next_4_);
if (lean_obj_tag(v_next_4_) == 0)
{
lean_object* v___x_5_; 
lean_dec_ref(v_it_3_);
lean_dec_ref(v_inst_2_);
lean_dec_ref(v_inst_1_);
v___x_5_ = lean_box(2);
return v___x_5_;
}
else
{
lean_object* v_upperBound_6_; lean_object* v___x_8_; uint8_t v_isShared_9_; uint8_t v_isSharedCheck_27_; 
v_upperBound_6_ = lean_ctor_get(v_it_3_, 1);
v_isSharedCheck_27_ = !lean_is_exclusive(v_it_3_);
if (v_isSharedCheck_27_ == 0)
{
lean_object* v_unused_28_; 
v_unused_28_ = lean_ctor_get(v_it_3_, 0);
lean_dec(v_unused_28_);
v___x_8_ = v_it_3_;
v_isShared_9_ = v_isSharedCheck_27_;
goto v_resetjp_7_;
}
else
{
lean_inc(v_upperBound_6_);
lean_dec(v_it_3_);
v___x_8_ = lean_box(0);
v_isShared_9_ = v_isSharedCheck_27_;
goto v_resetjp_7_;
}
v_resetjp_7_:
{
lean_object* v_val_10_; lean_object* v___x_11_; uint8_t v___x_12_; 
v_val_10_ = lean_ctor_get(v_next_4_, 0);
lean_inc_n(v_val_10_, 2);
lean_dec_ref_known(v_next_4_, 1);
lean_inc(v_upperBound_6_);
v___x_11_ = lean_apply_2(v_inst_2_, v_val_10_, v_upperBound_6_);
v___x_12_ = lean_unbox(v___x_11_);
if (v___x_12_ == 0)
{
lean_object* v___x_13_; 
lean_dec(v_val_10_);
lean_del_object(v___x_8_);
lean_dec(v_upperBound_6_);
lean_dec_ref(v_inst_1_);
v___x_13_ = lean_box(2);
return v___x_13_;
}
else
{
lean_object* v_succ_x3f_14_; lean_object* v___x_16_; uint8_t v_isShared_17_; uint8_t v_isSharedCheck_25_; 
v_succ_x3f_14_ = lean_ctor_get(v_inst_1_, 0);
v_isSharedCheck_25_ = !lean_is_exclusive(v_inst_1_);
if (v_isSharedCheck_25_ == 0)
{
lean_object* v_unused_26_; 
v_unused_26_ = lean_ctor_get(v_inst_1_, 1);
lean_dec(v_unused_26_);
v___x_16_ = v_inst_1_;
v_isShared_17_ = v_isSharedCheck_25_;
goto v_resetjp_15_;
}
else
{
lean_inc(v_succ_x3f_14_);
lean_dec(v_inst_1_);
v___x_16_ = lean_box(0);
v_isShared_17_ = v_isSharedCheck_25_;
goto v_resetjp_15_;
}
v_resetjp_15_:
{
lean_object* v___x_18_; lean_object* v___x_20_; 
lean_inc(v_val_10_);
v___x_18_ = lean_apply_1(v_succ_x3f_14_, v_val_10_);
if (v_isShared_9_ == 0)
{
lean_ctor_set(v___x_8_, 0, v___x_18_);
v___x_20_ = v___x_8_;
goto v_reusejp_19_;
}
else
{
lean_object* v_reuseFailAlloc_24_; 
v_reuseFailAlloc_24_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_24_, 0, v___x_18_);
lean_ctor_set(v_reuseFailAlloc_24_, 1, v_upperBound_6_);
v___x_20_ = v_reuseFailAlloc_24_;
goto v_reusejp_19_;
}
v_reusejp_19_:
{
lean_object* v___x_22_; 
if (v_isShared_17_ == 0)
{
lean_ctor_set(v___x_16_, 1, v_val_10_);
lean_ctor_set(v___x_16_, 0, v___x_20_);
v___x_22_ = v___x_16_;
goto v_reusejp_21_;
}
else
{
lean_object* v_reuseFailAlloc_23_; 
v_reuseFailAlloc_23_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_23_, 0, v___x_20_);
lean_ctor_set(v_reuseFailAlloc_23_, 1, v_val_10_);
v___x_22_ = v_reuseFailAlloc_23_;
goto v_reusejp_21_;
}
v_reusejp_21_:
{
return v___x_22_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_Monadic_step(lean_object* v_00_u03b1_29_, lean_object* v_inst_30_, lean_object* v_inst_31_, lean_object* v_inst_32_, lean_object* v_it_33_){
_start:
{
lean_object* v_next_34_; 
v_next_34_ = lean_ctor_get(v_it_33_, 0);
lean_inc(v_next_34_);
if (lean_obj_tag(v_next_34_) == 0)
{
lean_object* v___x_35_; 
lean_dec_ref(v_it_33_);
lean_dec_ref(v_inst_32_);
lean_dec_ref(v_inst_30_);
v___x_35_ = lean_box(2);
return v___x_35_;
}
else
{
lean_object* v_upperBound_36_; lean_object* v___x_38_; uint8_t v_isShared_39_; uint8_t v_isSharedCheck_57_; 
v_upperBound_36_ = lean_ctor_get(v_it_33_, 1);
v_isSharedCheck_57_ = !lean_is_exclusive(v_it_33_);
if (v_isSharedCheck_57_ == 0)
{
lean_object* v_unused_58_; 
v_unused_58_ = lean_ctor_get(v_it_33_, 0);
lean_dec(v_unused_58_);
v___x_38_ = v_it_33_;
v_isShared_39_ = v_isSharedCheck_57_;
goto v_resetjp_37_;
}
else
{
lean_inc(v_upperBound_36_);
lean_dec(v_it_33_);
v___x_38_ = lean_box(0);
v_isShared_39_ = v_isSharedCheck_57_;
goto v_resetjp_37_;
}
v_resetjp_37_:
{
lean_object* v_val_40_; lean_object* v___x_41_; uint8_t v___x_42_; 
v_val_40_ = lean_ctor_get(v_next_34_, 0);
lean_inc_n(v_val_40_, 2);
lean_dec_ref_known(v_next_34_, 1);
lean_inc(v_upperBound_36_);
v___x_41_ = lean_apply_2(v_inst_32_, v_val_40_, v_upperBound_36_);
v___x_42_ = lean_unbox(v___x_41_);
if (v___x_42_ == 0)
{
lean_object* v___x_43_; 
lean_dec(v_val_40_);
lean_del_object(v___x_38_);
lean_dec(v_upperBound_36_);
lean_dec_ref(v_inst_30_);
v___x_43_ = lean_box(2);
return v___x_43_;
}
else
{
lean_object* v_succ_x3f_44_; lean_object* v___x_46_; uint8_t v_isShared_47_; uint8_t v_isSharedCheck_55_; 
v_succ_x3f_44_ = lean_ctor_get(v_inst_30_, 0);
v_isSharedCheck_55_ = !lean_is_exclusive(v_inst_30_);
if (v_isSharedCheck_55_ == 0)
{
lean_object* v_unused_56_; 
v_unused_56_ = lean_ctor_get(v_inst_30_, 1);
lean_dec(v_unused_56_);
v___x_46_ = v_inst_30_;
v_isShared_47_ = v_isSharedCheck_55_;
goto v_resetjp_45_;
}
else
{
lean_inc(v_succ_x3f_44_);
lean_dec(v_inst_30_);
v___x_46_ = lean_box(0);
v_isShared_47_ = v_isSharedCheck_55_;
goto v_resetjp_45_;
}
v_resetjp_45_:
{
lean_object* v___x_48_; lean_object* v___x_50_; 
lean_inc(v_val_40_);
v___x_48_ = lean_apply_1(v_succ_x3f_44_, v_val_40_);
if (v_isShared_39_ == 0)
{
lean_ctor_set(v___x_38_, 0, v___x_48_);
v___x_50_ = v___x_38_;
goto v_reusejp_49_;
}
else
{
lean_object* v_reuseFailAlloc_54_; 
v_reuseFailAlloc_54_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_54_, 0, v___x_48_);
lean_ctor_set(v_reuseFailAlloc_54_, 1, v_upperBound_36_);
v___x_50_ = v_reuseFailAlloc_54_;
goto v_reusejp_49_;
}
v_reusejp_49_:
{
lean_object* v___x_52_; 
if (v_isShared_47_ == 0)
{
lean_ctor_set(v___x_46_, 1, v_val_40_);
lean_ctor_set(v___x_46_, 0, v___x_50_);
v___x_52_ = v___x_46_;
goto v_reusejp_51_;
}
else
{
lean_object* v_reuseFailAlloc_53_; 
v_reuseFailAlloc_53_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_53_, 0, v___x_50_);
lean_ctor_set(v_reuseFailAlloc_53_, 1, v_val_40_);
v___x_52_ = v_reuseFailAlloc_53_;
goto v_reusejp_51_;
}
v_reusejp_51_:
{
return v___x_52_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_step___redArg(lean_object* v_inst_59_, lean_object* v_inst_60_, lean_object* v_it_61_){
_start:
{
lean_object* v_next_62_; 
v_next_62_ = lean_ctor_get(v_it_61_, 0);
lean_inc(v_next_62_);
if (lean_obj_tag(v_next_62_) == 0)
{
lean_object* v___x_63_; 
lean_dec_ref(v_it_61_);
lean_dec_ref(v_inst_60_);
lean_dec_ref(v_inst_59_);
v___x_63_ = lean_box(2);
return v___x_63_;
}
else
{
lean_object* v_upperBound_64_; lean_object* v___x_66_; uint8_t v_isShared_67_; uint8_t v_isSharedCheck_85_; 
v_upperBound_64_ = lean_ctor_get(v_it_61_, 1);
v_isSharedCheck_85_ = !lean_is_exclusive(v_it_61_);
if (v_isSharedCheck_85_ == 0)
{
lean_object* v_unused_86_; 
v_unused_86_ = lean_ctor_get(v_it_61_, 0);
lean_dec(v_unused_86_);
v___x_66_ = v_it_61_;
v_isShared_67_ = v_isSharedCheck_85_;
goto v_resetjp_65_;
}
else
{
lean_inc(v_upperBound_64_);
lean_dec(v_it_61_);
v___x_66_ = lean_box(0);
v_isShared_67_ = v_isSharedCheck_85_;
goto v_resetjp_65_;
}
v_resetjp_65_:
{
lean_object* v_val_68_; lean_object* v___x_69_; uint8_t v___x_70_; 
v_val_68_ = lean_ctor_get(v_next_62_, 0);
lean_inc_n(v_val_68_, 2);
lean_dec_ref_known(v_next_62_, 1);
lean_inc(v_upperBound_64_);
v___x_69_ = lean_apply_2(v_inst_60_, v_val_68_, v_upperBound_64_);
v___x_70_ = lean_unbox(v___x_69_);
if (v___x_70_ == 0)
{
lean_object* v___x_71_; 
lean_dec(v_val_68_);
lean_del_object(v___x_66_);
lean_dec(v_upperBound_64_);
lean_dec_ref(v_inst_59_);
v___x_71_ = lean_box(2);
return v___x_71_;
}
else
{
lean_object* v_succ_x3f_72_; lean_object* v___x_74_; uint8_t v_isShared_75_; uint8_t v_isSharedCheck_83_; 
v_succ_x3f_72_ = lean_ctor_get(v_inst_59_, 0);
v_isSharedCheck_83_ = !lean_is_exclusive(v_inst_59_);
if (v_isSharedCheck_83_ == 0)
{
lean_object* v_unused_84_; 
v_unused_84_ = lean_ctor_get(v_inst_59_, 1);
lean_dec(v_unused_84_);
v___x_74_ = v_inst_59_;
v_isShared_75_ = v_isSharedCheck_83_;
goto v_resetjp_73_;
}
else
{
lean_inc(v_succ_x3f_72_);
lean_dec(v_inst_59_);
v___x_74_ = lean_box(0);
v_isShared_75_ = v_isSharedCheck_83_;
goto v_resetjp_73_;
}
v_resetjp_73_:
{
lean_object* v___x_76_; lean_object* v___x_78_; 
lean_inc(v_val_68_);
v___x_76_ = lean_apply_1(v_succ_x3f_72_, v_val_68_);
if (v_isShared_67_ == 0)
{
lean_ctor_set(v___x_66_, 0, v___x_76_);
v___x_78_ = v___x_66_;
goto v_reusejp_77_;
}
else
{
lean_object* v_reuseFailAlloc_82_; 
v_reuseFailAlloc_82_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_82_, 0, v___x_76_);
lean_ctor_set(v_reuseFailAlloc_82_, 1, v_upperBound_64_);
v___x_78_ = v_reuseFailAlloc_82_;
goto v_reusejp_77_;
}
v_reusejp_77_:
{
lean_object* v___x_80_; 
if (v_isShared_75_ == 0)
{
lean_ctor_set(v___x_74_, 1, v_val_68_);
lean_ctor_set(v___x_74_, 0, v___x_78_);
v___x_80_ = v___x_74_;
goto v_reusejp_79_;
}
else
{
lean_object* v_reuseFailAlloc_81_; 
v_reuseFailAlloc_81_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_81_, 0, v___x_78_);
lean_ctor_set(v_reuseFailAlloc_81_, 1, v_val_68_);
v___x_80_ = v_reuseFailAlloc_81_;
goto v_reusejp_79_;
}
v_reusejp_79_:
{
return v___x_80_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_step(lean_object* v_00_u03b1_87_, lean_object* v_inst_88_, lean_object* v_inst_89_, lean_object* v_inst_90_, lean_object* v_it_91_){
_start:
{
lean_object* v_next_92_; 
v_next_92_ = lean_ctor_get(v_it_91_, 0);
lean_inc(v_next_92_);
if (lean_obj_tag(v_next_92_) == 0)
{
lean_object* v___x_93_; 
lean_dec_ref(v_it_91_);
lean_dec_ref(v_inst_90_);
lean_dec_ref(v_inst_88_);
v___x_93_ = lean_box(2);
return v___x_93_;
}
else
{
lean_object* v_upperBound_94_; lean_object* v___x_96_; uint8_t v_isShared_97_; uint8_t v_isSharedCheck_115_; 
v_upperBound_94_ = lean_ctor_get(v_it_91_, 1);
v_isSharedCheck_115_ = !lean_is_exclusive(v_it_91_);
if (v_isSharedCheck_115_ == 0)
{
lean_object* v_unused_116_; 
v_unused_116_ = lean_ctor_get(v_it_91_, 0);
lean_dec(v_unused_116_);
v___x_96_ = v_it_91_;
v_isShared_97_ = v_isSharedCheck_115_;
goto v_resetjp_95_;
}
else
{
lean_inc(v_upperBound_94_);
lean_dec(v_it_91_);
v___x_96_ = lean_box(0);
v_isShared_97_ = v_isSharedCheck_115_;
goto v_resetjp_95_;
}
v_resetjp_95_:
{
lean_object* v_val_98_; lean_object* v___x_99_; uint8_t v___x_100_; 
v_val_98_ = lean_ctor_get(v_next_92_, 0);
lean_inc_n(v_val_98_, 2);
lean_dec_ref_known(v_next_92_, 1);
lean_inc(v_upperBound_94_);
v___x_99_ = lean_apply_2(v_inst_90_, v_val_98_, v_upperBound_94_);
v___x_100_ = lean_unbox(v___x_99_);
if (v___x_100_ == 0)
{
lean_object* v___x_101_; 
lean_dec(v_val_98_);
lean_del_object(v___x_96_);
lean_dec(v_upperBound_94_);
lean_dec_ref(v_inst_88_);
v___x_101_ = lean_box(2);
return v___x_101_;
}
else
{
lean_object* v_succ_x3f_102_; lean_object* v___x_104_; uint8_t v_isShared_105_; uint8_t v_isSharedCheck_113_; 
v_succ_x3f_102_ = lean_ctor_get(v_inst_88_, 0);
v_isSharedCheck_113_ = !lean_is_exclusive(v_inst_88_);
if (v_isSharedCheck_113_ == 0)
{
lean_object* v_unused_114_; 
v_unused_114_ = lean_ctor_get(v_inst_88_, 1);
lean_dec(v_unused_114_);
v___x_104_ = v_inst_88_;
v_isShared_105_ = v_isSharedCheck_113_;
goto v_resetjp_103_;
}
else
{
lean_inc(v_succ_x3f_102_);
lean_dec(v_inst_88_);
v___x_104_ = lean_box(0);
v_isShared_105_ = v_isSharedCheck_113_;
goto v_resetjp_103_;
}
v_resetjp_103_:
{
lean_object* v___x_106_; lean_object* v___x_108_; 
lean_inc(v_val_98_);
v___x_106_ = lean_apply_1(v_succ_x3f_102_, v_val_98_);
if (v_isShared_97_ == 0)
{
lean_ctor_set(v___x_96_, 0, v___x_106_);
v___x_108_ = v___x_96_;
goto v_reusejp_107_;
}
else
{
lean_object* v_reuseFailAlloc_112_; 
v_reuseFailAlloc_112_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_112_, 0, v___x_106_);
lean_ctor_set(v_reuseFailAlloc_112_, 1, v_upperBound_94_);
v___x_108_ = v_reuseFailAlloc_112_;
goto v_reusejp_107_;
}
v_reusejp_107_:
{
lean_object* v___x_110_; 
if (v_isShared_105_ == 0)
{
lean_ctor_set(v___x_104_, 1, v_val_98_);
lean_ctor_set(v___x_104_, 0, v___x_108_);
v___x_110_ = v___x_104_;
goto v_reusejp_109_;
}
else
{
lean_object* v_reuseFailAlloc_111_; 
v_reuseFailAlloc_111_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_111_, 0, v___x_108_);
lean_ctor_set(v_reuseFailAlloc_111_, 1, v_val_98_);
v___x_110_ = v_reuseFailAlloc_111_;
goto v_reusejp_109_;
}
v_reusejp_109_:
{
return v___x_110_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_instIteratorIteratorIdOfUpwardEnumerableOfDecidableLE___redArg___lam__0(lean_object* v_inst_117_, lean_object* v_inst_118_, lean_object* v_it_119_){
_start:
{
lean_object* v_next_120_; 
v_next_120_ = lean_ctor_get(v_it_119_, 0);
lean_inc(v_next_120_);
if (lean_obj_tag(v_next_120_) == 0)
{
lean_object* v___x_121_; 
lean_dec_ref(v_it_119_);
lean_dec_ref(v_inst_118_);
lean_dec_ref(v_inst_117_);
v___x_121_ = lean_box(2);
return v___x_121_;
}
else
{
lean_object* v_upperBound_122_; lean_object* v___x_124_; uint8_t v_isShared_125_; uint8_t v_isSharedCheck_143_; 
v_upperBound_122_ = lean_ctor_get(v_it_119_, 1);
v_isSharedCheck_143_ = !lean_is_exclusive(v_it_119_);
if (v_isSharedCheck_143_ == 0)
{
lean_object* v_unused_144_; 
v_unused_144_ = lean_ctor_get(v_it_119_, 0);
lean_dec(v_unused_144_);
v___x_124_ = v_it_119_;
v_isShared_125_ = v_isSharedCheck_143_;
goto v_resetjp_123_;
}
else
{
lean_inc(v_upperBound_122_);
lean_dec(v_it_119_);
v___x_124_ = lean_box(0);
v_isShared_125_ = v_isSharedCheck_143_;
goto v_resetjp_123_;
}
v_resetjp_123_:
{
lean_object* v_val_126_; lean_object* v___x_127_; uint8_t v___x_128_; 
v_val_126_ = lean_ctor_get(v_next_120_, 0);
lean_inc_n(v_val_126_, 2);
lean_dec_ref_known(v_next_120_, 1);
lean_inc(v_upperBound_122_);
v___x_127_ = lean_apply_2(v_inst_117_, v_val_126_, v_upperBound_122_);
v___x_128_ = lean_unbox(v___x_127_);
if (v___x_128_ == 0)
{
lean_object* v___x_129_; 
lean_dec(v_val_126_);
lean_del_object(v___x_124_);
lean_dec(v_upperBound_122_);
lean_dec_ref(v_inst_118_);
v___x_129_ = lean_box(2);
return v___x_129_;
}
else
{
lean_object* v_succ_x3f_130_; lean_object* v___x_132_; uint8_t v_isShared_133_; uint8_t v_isSharedCheck_141_; 
v_succ_x3f_130_ = lean_ctor_get(v_inst_118_, 0);
v_isSharedCheck_141_ = !lean_is_exclusive(v_inst_118_);
if (v_isSharedCheck_141_ == 0)
{
lean_object* v_unused_142_; 
v_unused_142_ = lean_ctor_get(v_inst_118_, 1);
lean_dec(v_unused_142_);
v___x_132_ = v_inst_118_;
v_isShared_133_ = v_isSharedCheck_141_;
goto v_resetjp_131_;
}
else
{
lean_inc(v_succ_x3f_130_);
lean_dec(v_inst_118_);
v___x_132_ = lean_box(0);
v_isShared_133_ = v_isSharedCheck_141_;
goto v_resetjp_131_;
}
v_resetjp_131_:
{
lean_object* v___x_134_; lean_object* v___x_136_; 
lean_inc(v_val_126_);
v___x_134_ = lean_apply_1(v_succ_x3f_130_, v_val_126_);
if (v_isShared_125_ == 0)
{
lean_ctor_set(v___x_124_, 0, v___x_134_);
v___x_136_ = v___x_124_;
goto v_reusejp_135_;
}
else
{
lean_object* v_reuseFailAlloc_140_; 
v_reuseFailAlloc_140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_140_, 0, v___x_134_);
lean_ctor_set(v_reuseFailAlloc_140_, 1, v_upperBound_122_);
v___x_136_ = v_reuseFailAlloc_140_;
goto v_reusejp_135_;
}
v_reusejp_135_:
{
lean_object* v___x_138_; 
if (v_isShared_133_ == 0)
{
lean_ctor_set(v___x_132_, 1, v_val_126_);
lean_ctor_set(v___x_132_, 0, v___x_136_);
v___x_138_ = v___x_132_;
goto v_reusejp_137_;
}
else
{
lean_object* v_reuseFailAlloc_139_; 
v_reuseFailAlloc_139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_139_, 0, v___x_136_);
lean_ctor_set(v_reuseFailAlloc_139_, 1, v_val_126_);
v___x_138_ = v_reuseFailAlloc_139_;
goto v_reusejp_137_;
}
v_reusejp_137_:
{
return v___x_138_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_instIteratorIteratorIdOfUpwardEnumerableOfDecidableLE___redArg(lean_object* v_inst_145_, lean_object* v_inst_146_){
_start:
{
lean_object* v___f_147_; 
v___f_147_ = lean_alloc_closure((void*)(l_Std_Rxc_instIteratorIteratorIdOfUpwardEnumerableOfDecidableLE___redArg___lam__0), 3, 2);
lean_closure_set(v___f_147_, 0, v_inst_146_);
lean_closure_set(v___f_147_, 1, v_inst_145_);
return v___f_147_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_instIteratorIteratorIdOfUpwardEnumerableOfDecidableLE(lean_object* v_00_u03b1_148_, lean_object* v_inst_149_, lean_object* v_inst_150_, lean_object* v_inst_151_){
_start:
{
lean_object* v___f_152_; 
v___f_152_ = lean_alloc_closure((void*)(l_Std_Rxc_instIteratorIteratorIdOfUpwardEnumerableOfDecidableLE___redArg___lam__0), 3, 2);
lean_closure_set(v___f_152_, 0, v_inst_151_);
lean_closure_set(v___f_152_, 1, v_inst_149_);
return v___f_152_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_Monadic_step_match__1_splitter___redArg(lean_object* v_x_153_, lean_object* v_h__1_154_, lean_object* v_h__2_155_){
_start:
{
if (lean_obj_tag(v_x_153_) == 0)
{
lean_object* v___x_156_; lean_object* v___x_157_; 
lean_dec(v_h__2_155_);
v___x_156_ = lean_box(0);
v___x_157_ = lean_apply_1(v_h__1_154_, v___x_156_);
return v___x_157_;
}
else
{
lean_object* v_val_158_; lean_object* v___x_159_; 
lean_dec(v_h__1_154_);
v_val_158_ = lean_ctor_get(v_x_153_, 0);
lean_inc(v_val_158_);
lean_dec_ref_known(v_x_153_, 1);
v___x_159_ = lean_apply_1(v_h__2_155_, v_val_158_);
return v___x_159_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_Monadic_step_match__1_splitter(lean_object* v_00_u03b1_160_, lean_object* v_motive_161_, lean_object* v_x_162_, lean_object* v_h__1_163_, lean_object* v_h__2_164_){
_start:
{
if (lean_obj_tag(v_x_162_) == 0)
{
lean_object* v___x_165_; lean_object* v___x_166_; 
lean_dec(v_h__2_164_);
v___x_165_ = lean_box(0);
v___x_166_ = lean_apply_1(v_h__1_163_, v___x_165_);
return v___x_166_;
}
else
{
lean_object* v_val_167_; lean_object* v___x_168_; 
lean_dec(v_h__1_163_);
v_val_167_ = lean_ctor_get(v_x_162_, 0);
lean_inc(v_val_167_);
lean_dec_ref_known(v_x_162_, 1);
v___x_168_ = lean_apply_1(v_h__2_164_, v_val_167_);
return v___x_168_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_IterStep_successor_match__1_splitter___redArg(lean_object* v_x_169_, lean_object* v_h__1_170_, lean_object* v_h__2_171_, lean_object* v_h__3_172_){
_start:
{
switch(lean_obj_tag(v_x_169_))
{
case 0:
{
lean_object* v_it_173_; lean_object* v_out_174_; lean_object* v___x_175_; 
lean_dec(v_h__3_172_);
lean_dec(v_h__2_171_);
v_it_173_ = lean_ctor_get(v_x_169_, 0);
lean_inc(v_it_173_);
v_out_174_ = lean_ctor_get(v_x_169_, 1);
lean_inc(v_out_174_);
lean_dec_ref_known(v_x_169_, 2);
v___x_175_ = lean_apply_2(v_h__1_170_, v_it_173_, v_out_174_);
return v___x_175_;
}
case 1:
{
lean_object* v_it_176_; lean_object* v___x_177_; 
lean_dec(v_h__3_172_);
lean_dec(v_h__1_170_);
v_it_176_ = lean_ctor_get(v_x_169_, 0);
lean_inc(v_it_176_);
lean_dec_ref_known(v_x_169_, 1);
v___x_177_ = lean_apply_1(v_h__2_171_, v_it_176_);
return v___x_177_;
}
default: 
{
lean_object* v___x_178_; lean_object* v___x_179_; 
lean_dec(v_h__2_171_);
lean_dec(v_h__1_170_);
v___x_178_ = lean_box(0);
v___x_179_ = lean_apply_1(v_h__3_172_, v___x_178_);
return v___x_179_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_IterStep_successor_match__1_splitter(lean_object* v_00_u03b1_180_, lean_object* v_00_u03b2_181_, lean_object* v_motive_182_, lean_object* v_x_183_, lean_object* v_h__1_184_, lean_object* v_h__2_185_, lean_object* v_h__3_186_){
_start:
{
switch(lean_obj_tag(v_x_183_))
{
case 0:
{
lean_object* v_it_187_; lean_object* v_out_188_; lean_object* v___x_189_; 
lean_dec(v_h__3_186_);
lean_dec(v_h__2_185_);
v_it_187_ = lean_ctor_get(v_x_183_, 0);
lean_inc(v_it_187_);
v_out_188_ = lean_ctor_get(v_x_183_, 1);
lean_inc(v_out_188_);
lean_dec_ref_known(v_x_183_, 2);
v___x_189_ = lean_apply_2(v_h__1_184_, v_it_187_, v_out_188_);
return v___x_189_;
}
case 1:
{
lean_object* v_it_190_; lean_object* v___x_191_; 
lean_dec(v_h__3_186_);
lean_dec(v_h__1_184_);
v_it_190_ = lean_ctor_get(v_x_183_, 0);
lean_inc(v_it_190_);
lean_dec_ref_known(v_x_183_, 1);
v___x_191_ = lean_apply_1(v_h__2_185_, v_it_190_);
return v___x_191_;
}
default: 
{
lean_object* v___x_192_; lean_object* v___x_193_; 
lean_dec(v_h__2_185_);
lean_dec(v_h__1_184_);
v___x_192_ = lean_box(0);
v___x_193_ = lean_apply_1(v_h__3_186_, v___x_192_);
return v___x_193_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instFinitenessRelation___redArg(){
_start:
{
lean_object* v___x_195_; 
v___x_195_ = lean_box(0);
return v___x_195_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instFinitenessRelation___redArg___boxed(lean_object* v___dummy_196_){
_start:
{
lean_object* v_res_197_; 
v_res_197_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instFinitenessRelation___redArg();
return v_res_197_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instFinitenessRelation(lean_object* v_00_u03b1_198_, lean_object* v_inst_199_, lean_object* v_inst_200_, lean_object* v_inst_201_, lean_object* v_inst_202_, lean_object* v_inst_203_){
_start:
{
lean_object* v___x_204_; 
v___x_204_ = lean_box(0);
return v___x_204_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instFinitenessRelation___boxed(lean_object* v_00_u03b1_205_, lean_object* v_inst_206_, lean_object* v_inst_207_, lean_object* v_inst_208_, lean_object* v_inst_209_, lean_object* v_inst_210_){
_start:
{
lean_object* v_res_211_; 
v_res_211_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instFinitenessRelation(v_00_u03b1_205_, v_inst_206_, v_inst_207_, v_inst_208_, v_inst_209_, v_inst_210_);
lean_dec_ref(v_inst_208_);
lean_dec_ref(v_inst_206_);
return v_res_211_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instProductivenessRelation___redArg(){
_start:
{
lean_object* v___x_213_; 
v___x_213_ = lean_box(0);
return v___x_213_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instProductivenessRelation___redArg___boxed(lean_object* v___dummy_214_){
_start:
{
lean_object* v_res_215_; 
v_res_215_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instProductivenessRelation___redArg();
return v_res_215_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instProductivenessRelation(lean_object* v_00_u03b1_216_, lean_object* v_inst_217_, lean_object* v_inst_218_, lean_object* v_inst_219_, lean_object* v_inst_220_){
_start:
{
lean_object* v___x_221_; 
v___x_221_ = lean_box(0);
return v___x_221_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instProductivenessRelation___boxed(lean_object* v_00_u03b1_222_, lean_object* v_inst_223_, lean_object* v_inst_224_, lean_object* v_inst_225_, lean_object* v_inst_226_){
_start:
{
lean_object* v_res_227_; 
v_res_227_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instProductivenessRelation(v_00_u03b1_222_, v_inst_223_, v_inst_224_, v_inst_225_, v_inst_226_);
lean_dec_ref(v_inst_225_);
lean_dec_ref(v_inst_223_);
return v_res_227_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instIteratorAccess_match__1_splitter___redArg(lean_object* v_x_228_, lean_object* v_h__1_229_, lean_object* v_h__2_230_){
_start:
{
if (lean_obj_tag(v_x_228_) == 0)
{
lean_object* v___x_231_; lean_object* v___x_232_; 
lean_dec(v_h__2_230_);
v___x_231_ = lean_box(0);
v___x_232_ = lean_apply_1(v_h__1_229_, v___x_231_);
return v___x_232_;
}
else
{
lean_object* v_val_233_; lean_object* v___x_234_; 
lean_dec(v_h__1_229_);
v_val_233_ = lean_ctor_get(v_x_228_, 0);
lean_inc(v_val_233_);
lean_dec_ref_known(v_x_228_, 1);
v___x_234_ = lean_apply_1(v_h__2_230_, v_val_233_);
return v___x_234_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instIteratorAccess_match__1_splitter(lean_object* v_00_u03b1_235_, lean_object* v_motive_236_, lean_object* v_x_237_, lean_object* v_h__1_238_, lean_object* v_h__2_239_){
_start:
{
if (lean_obj_tag(v_x_237_) == 0)
{
lean_object* v___x_240_; lean_object* v___x_241_; 
lean_dec(v_h__2_239_);
v___x_240_ = lean_box(0);
v___x_241_ = lean_apply_1(v_h__1_238_, v___x_240_);
return v___x_241_;
}
else
{
lean_object* v_val_242_; lean_object* v___x_243_; 
lean_dec(v_h__1_238_);
v_val_242_ = lean_ctor_get(v_x_237_, 0);
lean_inc(v_val_242_);
lean_dec_ref_known(v_x_237_, 1);
v___x_243_ = lean_apply_1(v_h__2_239_, v_val_242_);
return v___x_243_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorAccess___redArg___lam__0(lean_object* v_inst_244_, lean_object* v_inst_245_, lean_object* v_it_246_, lean_object* v_n_247_){
_start:
{
lean_object* v_next_248_; 
v_next_248_ = lean_ctor_get(v_it_246_, 0);
lean_inc(v_next_248_);
if (lean_obj_tag(v_next_248_) == 0)
{
lean_object* v___x_249_; 
lean_dec(v_n_247_);
lean_dec_ref(v_it_246_);
lean_dec_ref(v_inst_245_);
lean_dec_ref(v_inst_244_);
v___x_249_ = lean_box(2);
return v___x_249_;
}
else
{
lean_object* v_upperBound_250_; lean_object* v___x_252_; uint8_t v_isShared_253_; uint8_t v_isSharedCheck_274_; 
v_upperBound_250_ = lean_ctor_get(v_it_246_, 1);
v_isSharedCheck_274_ = !lean_is_exclusive(v_it_246_);
if (v_isSharedCheck_274_ == 0)
{
lean_object* v_unused_275_; 
v_unused_275_ = lean_ctor_get(v_it_246_, 0);
lean_dec(v_unused_275_);
v___x_252_ = v_it_246_;
v_isShared_253_ = v_isSharedCheck_274_;
goto v_resetjp_251_;
}
else
{
lean_inc(v_upperBound_250_);
lean_dec(v_it_246_);
v___x_252_ = lean_box(0);
v_isShared_253_ = v_isSharedCheck_274_;
goto v_resetjp_251_;
}
v_resetjp_251_:
{
lean_object* v_succ_x3f_254_; lean_object* v_succMany_x3f_255_; lean_object* v___x_257_; uint8_t v_isShared_258_; uint8_t v_isSharedCheck_273_; 
v_succ_x3f_254_ = lean_ctor_get(v_inst_244_, 0);
v_succMany_x3f_255_ = lean_ctor_get(v_inst_244_, 1);
v_isSharedCheck_273_ = !lean_is_exclusive(v_inst_244_);
if (v_isSharedCheck_273_ == 0)
{
v___x_257_ = v_inst_244_;
v_isShared_258_ = v_isSharedCheck_273_;
goto v_resetjp_256_;
}
else
{
lean_inc(v_succMany_x3f_255_);
lean_inc(v_succ_x3f_254_);
lean_dec(v_inst_244_);
v___x_257_ = lean_box(0);
v_isShared_258_ = v_isSharedCheck_273_;
goto v_resetjp_256_;
}
v_resetjp_256_:
{
lean_object* v_val_259_; lean_object* v___x_260_; 
v_val_259_ = lean_ctor_get(v_next_248_, 0);
lean_inc(v_val_259_);
lean_dec_ref_known(v_next_248_, 1);
v___x_260_ = lean_apply_2(v_succMany_x3f_255_, v_n_247_, v_val_259_);
if (lean_obj_tag(v___x_260_) == 0)
{
lean_object* v___x_261_; 
lean_del_object(v___x_257_);
lean_dec_ref(v_succ_x3f_254_);
lean_del_object(v___x_252_);
lean_dec(v_upperBound_250_);
lean_dec_ref(v_inst_245_);
v___x_261_ = lean_box(2);
return v___x_261_;
}
else
{
lean_object* v_val_262_; lean_object* v___x_263_; uint8_t v___x_264_; 
v_val_262_ = lean_ctor_get(v___x_260_, 0);
lean_inc_n(v_val_262_, 2);
lean_dec_ref_known(v___x_260_, 1);
lean_inc(v_upperBound_250_);
v___x_263_ = lean_apply_2(v_inst_245_, v_val_262_, v_upperBound_250_);
v___x_264_ = lean_unbox(v___x_263_);
if (v___x_264_ == 0)
{
lean_object* v___x_265_; 
lean_dec(v_val_262_);
lean_del_object(v___x_257_);
lean_dec_ref(v_succ_x3f_254_);
lean_del_object(v___x_252_);
lean_dec(v_upperBound_250_);
v___x_265_ = lean_box(2);
return v___x_265_;
}
else
{
lean_object* v___x_266_; lean_object* v___x_268_; 
lean_inc(v_val_262_);
v___x_266_ = lean_apply_1(v_succ_x3f_254_, v_val_262_);
if (v_isShared_253_ == 0)
{
lean_ctor_set(v___x_252_, 0, v___x_266_);
v___x_268_ = v___x_252_;
goto v_reusejp_267_;
}
else
{
lean_object* v_reuseFailAlloc_272_; 
v_reuseFailAlloc_272_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_272_, 0, v___x_266_);
lean_ctor_set(v_reuseFailAlloc_272_, 1, v_upperBound_250_);
v___x_268_ = v_reuseFailAlloc_272_;
goto v_reusejp_267_;
}
v_reusejp_267_:
{
lean_object* v___x_270_; 
if (v_isShared_258_ == 0)
{
lean_ctor_set(v___x_257_, 1, v_val_262_);
lean_ctor_set(v___x_257_, 0, v___x_268_);
v___x_270_ = v___x_257_;
goto v_reusejp_269_;
}
else
{
lean_object* v_reuseFailAlloc_271_; 
v_reuseFailAlloc_271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_271_, 0, v___x_268_);
lean_ctor_set(v_reuseFailAlloc_271_, 1, v_val_262_);
v___x_270_ = v_reuseFailAlloc_271_;
goto v_reusejp_269_;
}
v_reusejp_269_:
{
return v___x_270_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorAccess___redArg(lean_object* v_inst_276_, lean_object* v_inst_277_){
_start:
{
lean_object* v___f_278_; 
v___f_278_ = lean_alloc_closure((void*)(l_Std_Rxc_Iterator_instIteratorAccess___redArg___lam__0), 4, 2);
lean_closure_set(v___f_278_, 0, v_inst_276_);
lean_closure_set(v___f_278_, 1, v_inst_277_);
return v___f_278_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorAccess(lean_object* v_00_u03b1_279_, lean_object* v_inst_280_, lean_object* v_inst_281_, lean_object* v_inst_282_, lean_object* v_inst_283_, lean_object* v_inst_284_){
_start:
{
lean_object* v___f_285_; 
v___f_285_ = lean_alloc_closure((void*)(l_Std_Rxc_Iterator_instIteratorAccess___redArg___lam__0), 4, 2);
lean_closure_set(v___f_285_, 0, v_inst_280_);
lean_closure_set(v___f_285_, 1, v_inst_282_);
return v___f_285_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop_loop___redArg___lam__0(lean_object* v_toPure_286_, lean_object* v_inst_287_, lean_object* v_next_288_, lean_object* v_G_289_, lean_object* v_____do__lift_290_){
_start:
{
if (lean_obj_tag(v_____do__lift_290_) == 0)
{
lean_object* v_a_291_; lean_object* v___x_292_; 
lean_dec(v_G_289_);
lean_dec(v_next_288_);
lean_dec_ref(v_inst_287_);
v_a_291_ = lean_ctor_get(v_____do__lift_290_, 0);
lean_inc(v_a_291_);
lean_dec_ref_known(v_____do__lift_290_, 1);
v___x_292_ = lean_apply_2(v_toPure_286_, lean_box(0), v_a_291_);
return v___x_292_;
}
else
{
lean_object* v_a_293_; lean_object* v_succ_x3f_294_; lean_object* v___x_295_; 
v_a_293_ = lean_ctor_get(v_____do__lift_290_, 0);
lean_inc(v_a_293_);
lean_dec_ref_known(v_____do__lift_290_, 1);
v_succ_x3f_294_ = lean_ctor_get(v_inst_287_, 0);
lean_inc_ref(v_succ_x3f_294_);
lean_dec_ref(v_inst_287_);
v___x_295_ = lean_apply_1(v_succ_x3f_294_, v_next_288_);
if (lean_obj_tag(v___x_295_) == 0)
{
lean_object* v___x_296_; 
lean_dec(v_G_289_);
v___x_296_ = lean_apply_2(v_toPure_286_, lean_box(0), v_a_293_);
return v___x_296_;
}
else
{
lean_object* v_val_297_; lean_object* v___x_298_; 
lean_dec(v_toPure_286_);
v_val_297_ = lean_ctor_get(v___x_295_, 0);
lean_inc(v_val_297_);
lean_dec_ref_known(v___x_295_, 1);
v___x_298_ = lean_apply_4(v_G_289_, v_val_297_, v_a_293_, lean_box(0), lean_box(0));
return v___x_298_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop_loop___redArg___lam__1(lean_object* v_inst_299_, lean_object* v_upperBound_300_, lean_object* v_toPure_301_, lean_object* v_inst_302_, lean_object* v_f_303_, lean_object* v_toBind_304_, lean_object* v_next_305_, lean_object* v_acc_306_, lean_object* v_h_307_, lean_object* v_G_308_){
_start:
{
lean_object* v___x_309_; uint8_t v___x_310_; 
lean_inc(v_next_305_);
v___x_309_ = lean_apply_2(v_inst_299_, v_next_305_, v_upperBound_300_);
v___x_310_ = lean_unbox(v___x_309_);
if (v___x_310_ == 0)
{
lean_object* v___x_311_; 
lean_dec(v_G_308_);
lean_dec(v_next_305_);
lean_dec(v_toBind_304_);
lean_dec(v_f_303_);
lean_dec_ref(v_inst_302_);
v___x_311_ = lean_apply_2(v_toPure_301_, lean_box(0), v_acc_306_);
return v___x_311_;
}
else
{
lean_object* v___f_312_; lean_object* v___x_313_; lean_object* v___x_314_; 
lean_inc(v_next_305_);
v___f_312_ = lean_alloc_closure((void*)(l_Std_Rxc_Iterator_instIteratorLoop_loop___redArg___lam__0), 5, 4);
lean_closure_set(v___f_312_, 0, v_toPure_301_);
lean_closure_set(v___f_312_, 1, v_inst_302_);
lean_closure_set(v___f_312_, 2, v_next_305_);
lean_closure_set(v___f_312_, 3, v_G_308_);
v___x_313_ = lean_apply_4(v_f_303_, v_next_305_, lean_box(0), lean_box(0), v_acc_306_);
v___x_314_ = lean_apply_4(v_toBind_304_, lean_box(0), lean_box(0), v___x_313_, v___f_312_);
return v___x_314_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop_loop___redArg(lean_object* v_inst_315_, lean_object* v_inst_316_, lean_object* v_inst_317_, lean_object* v_upperBound_318_, lean_object* v_acc_319_, lean_object* v_next_320_, lean_object* v_f_321_){
_start:
{
lean_object* v_toApplicative_322_; lean_object* v_toBind_323_; lean_object* v_toPure_324_; lean_object* v___f_325_; lean_object* v___x_326_; 
v_toApplicative_322_ = lean_ctor_get(v_inst_317_, 0);
lean_inc_ref(v_toApplicative_322_);
v_toBind_323_ = lean_ctor_get(v_inst_317_, 1);
lean_inc(v_toBind_323_);
lean_dec_ref(v_inst_317_);
v_toPure_324_ = lean_ctor_get(v_toApplicative_322_, 1);
lean_inc(v_toPure_324_);
lean_dec_ref(v_toApplicative_322_);
v___f_325_ = lean_alloc_closure((void*)(l_Std_Rxc_Iterator_instIteratorLoop_loop___redArg___lam__1), 10, 6);
lean_closure_set(v___f_325_, 0, v_inst_316_);
lean_closure_set(v___f_325_, 1, v_upperBound_318_);
lean_closure_set(v___f_325_, 2, v_toPure_324_);
lean_closure_set(v___f_325_, 3, v_inst_315_);
lean_closure_set(v___f_325_, 4, v_f_321_);
lean_closure_set(v___f_325_, 5, v_toBind_323_);
v___x_326_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_325_, v_next_320_, v_acc_319_, lean_box(0));
return v___x_326_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop_loop(lean_object* v_00_u03b1_327_, lean_object* v_inst_328_, lean_object* v_inst_329_, lean_object* v_inst_330_, lean_object* v_inst_331_, lean_object* v_inst_332_, lean_object* v_n_333_, lean_object* v_inst_334_, lean_object* v_00_u03b3_335_, lean_object* v_Pl_336_, lean_object* v_LargeEnough_337_, lean_object* v_hl_338_, lean_object* v_upperBound_339_, lean_object* v_acc_340_, lean_object* v_next_341_, lean_object* v_h_342_, lean_object* v_f_343_){
_start:
{
lean_object* v_toApplicative_344_; lean_object* v_toBind_345_; lean_object* v_toPure_346_; lean_object* v___f_347_; lean_object* v___x_348_; 
v_toApplicative_344_ = lean_ctor_get(v_inst_334_, 0);
lean_inc_ref(v_toApplicative_344_);
v_toBind_345_ = lean_ctor_get(v_inst_334_, 1);
lean_inc(v_toBind_345_);
lean_dec_ref(v_inst_334_);
v_toPure_346_ = lean_ctor_get(v_toApplicative_344_, 1);
lean_inc(v_toPure_346_);
lean_dec_ref(v_toApplicative_344_);
v___f_347_ = lean_alloc_closure((void*)(l_Std_Rxc_Iterator_instIteratorLoop_loop___redArg___lam__1), 10, 6);
lean_closure_set(v___f_347_, 0, v_inst_330_);
lean_closure_set(v___f_347_, 1, v_upperBound_339_);
lean_closure_set(v___f_347_, 2, v_toPure_346_);
lean_closure_set(v___f_347_, 3, v_inst_328_);
lean_closure_set(v___f_347_, 4, v_f_343_);
lean_closure_set(v___f_347_, 5, v_toBind_345_);
v___x_348_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_347_, v_next_341_, v_acc_340_, lean_box(0));
return v___x_348_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop_loop___boxed(lean_object** _args){
lean_object* v_00_u03b1_349_ = _args[0];
lean_object* v_inst_350_ = _args[1];
lean_object* v_inst_351_ = _args[2];
lean_object* v_inst_352_ = _args[3];
lean_object* v_inst_353_ = _args[4];
lean_object* v_inst_354_ = _args[5];
lean_object* v_n_355_ = _args[6];
lean_object* v_inst_356_ = _args[7];
lean_object* v_00_u03b3_357_ = _args[8];
lean_object* v_Pl_358_ = _args[9];
lean_object* v_LargeEnough_359_ = _args[10];
lean_object* v_hl_360_ = _args[11];
lean_object* v_upperBound_361_ = _args[12];
lean_object* v_acc_362_ = _args[13];
lean_object* v_next_363_ = _args[14];
lean_object* v_h_364_ = _args[15];
lean_object* v_f_365_ = _args[16];
_start:
{
lean_object* v_res_366_; 
v_res_366_ = l_Std_Rxc_Iterator_instIteratorLoop_loop(v_00_u03b1_349_, v_inst_350_, v_inst_351_, v_inst_352_, v_inst_353_, v_inst_354_, v_n_355_, v_inst_356_, v_00_u03b3_357_, v_Pl_358_, v_LargeEnough_359_, v_hl_360_, v_upperBound_361_, v_acc_362_, v_next_363_, v_h_364_, v_f_365_);
return v_res_366_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop___redArg___lam__1(lean_object* v_inst_367_, lean_object* v_upperBound_368_, lean_object* v_toPure_369_, lean_object* v_inst_370_, lean_object* v_f_371_, lean_object* v_toBind_372_, lean_object* v_next_373_, lean_object* v_acc_374_, lean_object* v_h_375_, lean_object* v_G_376_){
_start:
{
lean_object* v___x_377_; uint8_t v___x_378_; 
lean_inc(v_next_373_);
v___x_377_ = lean_apply_2(v_inst_367_, v_next_373_, v_upperBound_368_);
v___x_378_ = lean_unbox(v___x_377_);
if (v___x_378_ == 0)
{
lean_object* v___x_379_; 
lean_dec(v_G_376_);
lean_dec(v_next_373_);
lean_dec(v_toBind_372_);
lean_dec(v_f_371_);
lean_dec_ref(v_inst_370_);
v___x_379_ = lean_apply_2(v_toPure_369_, lean_box(0), v_acc_374_);
return v___x_379_;
}
else
{
lean_object* v___f_380_; lean_object* v___x_381_; lean_object* v___x_382_; 
lean_inc(v_next_373_);
v___f_380_ = lean_alloc_closure((void*)(l_Std_Rxc_Iterator_instIteratorLoop_loop___redArg___lam__0), 5, 4);
lean_closure_set(v___f_380_, 0, v_toPure_369_);
lean_closure_set(v___f_380_, 1, v_inst_370_);
lean_closure_set(v___f_380_, 2, v_next_373_);
lean_closure_set(v___f_380_, 3, v_G_376_);
v___x_381_ = lean_apply_3(v_f_371_, v_next_373_, lean_box(0), v_acc_374_);
v___x_382_ = lean_apply_4(v_toBind_372_, lean_box(0), lean_box(0), v___x_381_, v___f_380_);
return v___x_382_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop___redArg___lam__0(lean_object* v_toPure_383_, lean_object* v_inst_384_, lean_object* v_inst_385_, lean_object* v_toBind_386_, lean_object* v_x_387_, lean_object* v_00_u03b3_388_, lean_object* v_Pl_389_, lean_object* v_it_390_, lean_object* v_init_391_, lean_object* v_f_392_){
_start:
{
lean_object* v_next_393_; 
v_next_393_ = lean_ctor_get(v_it_390_, 0);
lean_inc(v_next_393_);
if (lean_obj_tag(v_next_393_) == 0)
{
lean_object* v___x_394_; 
lean_dec(v_f_392_);
lean_dec_ref(v_it_390_);
lean_dec(v_toBind_386_);
lean_dec_ref(v_inst_385_);
lean_dec_ref(v_inst_384_);
v___x_394_ = lean_apply_2(v_toPure_383_, lean_box(0), v_init_391_);
return v___x_394_;
}
else
{
lean_object* v_upperBound_395_; lean_object* v_val_396_; lean_object* v___f_397_; lean_object* v___x_398_; 
v_upperBound_395_ = lean_ctor_get(v_it_390_, 1);
lean_inc(v_upperBound_395_);
lean_dec_ref(v_it_390_);
v_val_396_ = lean_ctor_get(v_next_393_, 0);
lean_inc(v_val_396_);
lean_dec_ref_known(v_next_393_, 1);
v___f_397_ = lean_alloc_closure((void*)(l_Std_Rxc_Iterator_instIteratorLoop___redArg___lam__1), 10, 6);
lean_closure_set(v___f_397_, 0, v_inst_384_);
lean_closure_set(v___f_397_, 1, v_upperBound_395_);
lean_closure_set(v___f_397_, 2, v_toPure_383_);
lean_closure_set(v___f_397_, 3, v_inst_385_);
lean_closure_set(v___f_397_, 4, v_f_392_);
lean_closure_set(v___f_397_, 5, v_toBind_386_);
v___x_398_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_397_, v_val_396_, v_init_391_, lean_box(0));
return v___x_398_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop___redArg___lam__0___boxed(lean_object* v_toPure_399_, lean_object* v_inst_400_, lean_object* v_inst_401_, lean_object* v_toBind_402_, lean_object* v_x_403_, lean_object* v_00_u03b3_404_, lean_object* v_Pl_405_, lean_object* v_it_406_, lean_object* v_init_407_, lean_object* v_f_408_){
_start:
{
lean_object* v_res_409_; 
v_res_409_ = l_Std_Rxc_Iterator_instIteratorLoop___redArg___lam__0(v_toPure_399_, v_inst_400_, v_inst_401_, v_toBind_402_, v_x_403_, v_00_u03b3_404_, v_Pl_405_, v_it_406_, v_init_407_, v_f_408_);
lean_dec(v_x_403_);
return v_res_409_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop___redArg(lean_object* v_inst_410_, lean_object* v_inst_411_, lean_object* v_inst_412_){
_start:
{
lean_object* v_toApplicative_413_; lean_object* v_toBind_414_; lean_object* v_toPure_415_; lean_object* v___f_416_; 
v_toApplicative_413_ = lean_ctor_get(v_inst_412_, 0);
lean_inc_ref(v_toApplicative_413_);
v_toBind_414_ = lean_ctor_get(v_inst_412_, 1);
lean_inc(v_toBind_414_);
lean_dec_ref(v_inst_412_);
v_toPure_415_ = lean_ctor_get(v_toApplicative_413_, 1);
lean_inc(v_toPure_415_);
lean_dec_ref(v_toApplicative_413_);
v___f_416_ = lean_alloc_closure((void*)(l_Std_Rxc_Iterator_instIteratorLoop___redArg___lam__0___boxed), 10, 4);
lean_closure_set(v___f_416_, 0, v_toPure_415_);
lean_closure_set(v___f_416_, 1, v_inst_411_);
lean_closure_set(v___f_416_, 2, v_inst_410_);
lean_closure_set(v___f_416_, 3, v_toBind_414_);
return v___f_416_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop(lean_object* v_00_u03b1_417_, lean_object* v_inst_418_, lean_object* v_inst_419_, lean_object* v_inst_420_, lean_object* v_inst_421_, lean_object* v_inst_422_, lean_object* v_n_423_, lean_object* v_inst_424_){
_start:
{
lean_object* v_toApplicative_425_; lean_object* v_toBind_426_; lean_object* v_toPure_427_; lean_object* v___f_428_; 
v_toApplicative_425_ = lean_ctor_get(v_inst_424_, 0);
lean_inc_ref(v_toApplicative_425_);
v_toBind_426_ = lean_ctor_get(v_inst_424_, 1);
lean_inc(v_toBind_426_);
lean_dec_ref(v_inst_424_);
v_toPure_427_ = lean_ctor_get(v_toApplicative_425_, 1);
lean_inc(v_toPure_427_);
lean_dec_ref(v_toApplicative_425_);
v___f_428_ = lean_alloc_closure((void*)(l_Std_Rxc_Iterator_instIteratorLoop___redArg___lam__0___boxed), 10, 4);
lean_closure_set(v___f_428_, 0, v_toPure_427_);
lean_closure_set(v___f_428_, 1, v_inst_420_);
lean_closure_set(v___f_428_, 2, v_inst_418_);
lean_closure_set(v___f_428_, 3, v_toBind_426_);
return v___f_428_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instIteratorLoop_loop_wf_match__1_splitter___redArg(lean_object* v_____do__lift_429_, lean_object* v_h__1_430_, lean_object* v_h__2_431_){
_start:
{
if (lean_obj_tag(v_____do__lift_429_) == 0)
{
lean_object* v_a_432_; lean_object* v___x_433_; 
lean_dec(v_h__1_430_);
v_a_432_ = lean_ctor_get(v_____do__lift_429_, 0);
lean_inc(v_a_432_);
lean_dec_ref_known(v_____do__lift_429_, 1);
v___x_433_ = lean_apply_2(v_h__2_431_, v_a_432_, lean_box(0));
return v___x_433_;
}
else
{
lean_object* v_a_434_; lean_object* v___x_435_; 
lean_dec(v_h__2_431_);
v_a_434_ = lean_ctor_get(v_____do__lift_429_, 0);
lean_inc(v_a_434_);
lean_dec_ref_known(v_____do__lift_429_, 1);
v___x_435_ = lean_apply_2(v_h__1_430_, v_a_434_, lean_box(0));
return v___x_435_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instIteratorLoop_loop_wf_match__1_splitter(lean_object* v_00_u03b1_436_, lean_object* v_00_u03b3_437_, lean_object* v_Pl_438_, lean_object* v_acc_439_, lean_object* v_next_440_, lean_object* v_motive_441_, lean_object* v_____do__lift_442_, lean_object* v_h__1_443_, lean_object* v_h__2_444_){
_start:
{
if (lean_obj_tag(v_____do__lift_442_) == 0)
{
lean_object* v_a_445_; lean_object* v___x_446_; 
lean_dec(v_h__1_443_);
v_a_445_ = lean_ctor_get(v_____do__lift_442_, 0);
lean_inc(v_a_445_);
lean_dec_ref_known(v_____do__lift_442_, 1);
v___x_446_ = lean_apply_2(v_h__2_444_, v_a_445_, lean_box(0));
return v___x_446_;
}
else
{
lean_object* v_a_447_; lean_object* v___x_448_; 
lean_dec(v_h__2_444_);
v_a_447_ = lean_ctor_get(v_____do__lift_442_, 0);
lean_inc(v_a_447_);
lean_dec_ref_known(v_____do__lift_442_, 1);
v___x_448_ = lean_apply_2(v_h__1_443_, v_a_447_, lean_box(0));
return v___x_448_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instIteratorLoop_loop_wf_match__1_splitter___boxed(lean_object* v_00_u03b1_449_, lean_object* v_00_u03b3_450_, lean_object* v_Pl_451_, lean_object* v_acc_452_, lean_object* v_next_453_, lean_object* v_motive_454_, lean_object* v_____do__lift_455_, lean_object* v_h__1_456_, lean_object* v_h__2_457_){
_start:
{
lean_object* v_res_458_; 
v_res_458_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instIteratorLoop_loop_wf_match__1_splitter(v_00_u03b1_449_, v_00_u03b3_450_, v_Pl_451_, v_acc_452_, v_next_453_, v_motive_454_, v_____do__lift_455_, v_h__1_456_, v_h__2_457_);
lean_dec(v_next_453_);
lean_dec(v_acc_452_);
return v_res_458_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instIteratorLoop_loop_match__1_splitter___redArg(lean_object* v_x_459_, lean_object* v_h__1_460_, lean_object* v_h__2_461_){
_start:
{
if (lean_obj_tag(v_x_459_) == 0)
{
lean_object* v___x_462_; 
lean_dec(v_h__1_460_);
v___x_462_ = lean_apply_1(v_h__2_461_, lean_box(0));
return v___x_462_;
}
else
{
lean_object* v_val_463_; lean_object* v___x_464_; 
lean_dec(v_h__2_461_);
v_val_463_ = lean_ctor_get(v_x_459_, 0);
lean_inc(v_val_463_);
lean_dec_ref_known(v_x_459_, 1);
v___x_464_ = lean_apply_2(v_h__1_460_, v_val_463_, lean_box(0));
return v___x_464_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instIteratorLoop_loop_match__1_splitter(lean_object* v_00_u03b1_465_, lean_object* v_motive_466_, lean_object* v_x_467_, lean_object* v_h__1_468_, lean_object* v_h__2_469_){
_start:
{
if (lean_obj_tag(v_x_467_) == 0)
{
lean_object* v___x_470_; 
lean_dec(v_h__1_468_);
v___x_470_ = lean_apply_1(v_h__2_469_, lean_box(0));
return v___x_470_;
}
else
{
lean_object* v_val_471_; lean_object* v___x_472_; 
lean_dec(v_h__2_469_);
v_val_471_ = lean_ctor_get(v_x_467_, 0);
lean_inc(v_val_471_);
lean_dec_ref_known(v_x_467_, 1);
v___x_472_ = lean_apply_2(v_h__1_468_, v_val_471_, lean_box(0));
return v___x_472_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instIteratorLoop_match__1_splitter___redArg(lean_object* v_it_473_, lean_object* v_f_474_, lean_object* v_h__1_475_, lean_object* v_h__2_476_){
_start:
{
lean_object* v_next_477_; 
v_next_477_ = lean_ctor_get(v_it_473_, 0);
if (lean_obj_tag(v_next_477_) == 0)
{
lean_object* v_upperBound_478_; lean_object* v___x_479_; 
lean_dec(v_h__1_475_);
v_upperBound_478_ = lean_ctor_get(v_it_473_, 1);
lean_inc(v_upperBound_478_);
lean_dec_ref(v_it_473_);
v___x_479_ = lean_apply_2(v_h__2_476_, v_upperBound_478_, v_f_474_);
return v___x_479_;
}
else
{
lean_object* v_upperBound_480_; lean_object* v_val_481_; lean_object* v___x_482_; 
lean_inc_ref(v_next_477_);
lean_dec(v_h__2_476_);
v_upperBound_480_ = lean_ctor_get(v_it_473_, 1);
lean_inc(v_upperBound_480_);
lean_dec_ref(v_it_473_);
v_val_481_ = lean_ctor_get(v_next_477_, 0);
lean_inc(v_val_481_);
lean_dec_ref_known(v_next_477_, 1);
v___x_482_ = lean_apply_3(v_h__1_475_, v_val_481_, v_upperBound_480_, v_f_474_);
return v___x_482_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instIteratorLoop_match__1_splitter(lean_object* v_00_u03b1_483_, lean_object* v_inst_484_, lean_object* v_inst_485_, lean_object* v_inst_486_, lean_object* v_n_487_, lean_object* v_00_u03b3_488_, lean_object* v_Pl_489_, lean_object* v_motive_490_, lean_object* v_it_491_, lean_object* v_f_492_, lean_object* v_h__1_493_, lean_object* v_h__2_494_){
_start:
{
lean_object* v_next_495_; 
v_next_495_ = lean_ctor_get(v_it_491_, 0);
if (lean_obj_tag(v_next_495_) == 0)
{
lean_object* v_upperBound_496_; lean_object* v___x_497_; 
lean_dec(v_h__1_493_);
v_upperBound_496_ = lean_ctor_get(v_it_491_, 1);
lean_inc(v_upperBound_496_);
lean_dec_ref(v_it_491_);
v___x_497_ = lean_apply_2(v_h__2_494_, v_upperBound_496_, v_f_492_);
return v___x_497_;
}
else
{
lean_object* v_upperBound_498_; lean_object* v_val_499_; lean_object* v___x_500_; 
lean_inc_ref(v_next_495_);
lean_dec(v_h__2_494_);
v_upperBound_498_ = lean_ctor_get(v_it_491_, 1);
lean_inc(v_upperBound_498_);
lean_dec_ref(v_it_491_);
v_val_499_ = lean_ctor_get(v_next_495_, 0);
lean_inc(v_val_499_);
lean_dec_ref_known(v_next_495_, 1);
v___x_500_ = lean_apply_3(v_h__1_493_, v_val_499_, v_upperBound_498_, v_f_492_);
return v___x_500_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instIteratorLoop_match__1_splitter___boxed(lean_object* v_00_u03b1_501_, lean_object* v_inst_502_, lean_object* v_inst_503_, lean_object* v_inst_504_, lean_object* v_n_505_, lean_object* v_00_u03b3_506_, lean_object* v_Pl_507_, lean_object* v_motive_508_, lean_object* v_it_509_, lean_object* v_f_510_, lean_object* v_h__1_511_, lean_object* v_h__2_512_){
_start:
{
lean_object* v_res_513_; 
v_res_513_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instIteratorLoop_match__1_splitter(v_00_u03b1_501_, v_inst_502_, v_inst_503_, v_inst_504_, v_n_505_, v_00_u03b3_506_, v_Pl_507_, v_motive_508_, v_it_509_, v_f_510_, v_h__1_511_, v_h__2_512_);
lean_dec_ref(v_inst_504_);
lean_dec_ref(v_inst_502_);
return v_res_513_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_IterM_DefaultConsumers_forIn_x27_match__3_splitter___redArg(lean_object* v_x_514_, lean_object* v_h__1_515_, lean_object* v_h__2_516_, lean_object* v_h__3_517_){
_start:
{
switch(lean_obj_tag(v_x_514_))
{
case 0:
{
lean_object* v_it_518_; lean_object* v_out_519_; lean_object* v___x_520_; 
lean_dec(v_h__3_517_);
lean_dec(v_h__2_516_);
v_it_518_ = lean_ctor_get(v_x_514_, 0);
lean_inc(v_it_518_);
v_out_519_ = lean_ctor_get(v_x_514_, 1);
lean_inc(v_out_519_);
lean_dec_ref_known(v_x_514_, 2);
v___x_520_ = lean_apply_3(v_h__1_515_, v_it_518_, v_out_519_, lean_box(0));
return v___x_520_;
}
case 1:
{
lean_object* v_it_521_; lean_object* v___x_522_; 
lean_dec(v_h__3_517_);
lean_dec(v_h__1_515_);
v_it_521_ = lean_ctor_get(v_x_514_, 0);
lean_inc(v_it_521_);
lean_dec_ref_known(v_x_514_, 1);
v___x_522_ = lean_apply_2(v_h__2_516_, v_it_521_, lean_box(0));
return v___x_522_;
}
default: 
{
lean_object* v___x_523_; 
lean_dec(v_h__2_516_);
lean_dec(v_h__1_515_);
v___x_523_ = lean_apply_1(v_h__3_517_, lean_box(0));
return v___x_523_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_IterM_DefaultConsumers_forIn_x27_match__3_splitter(lean_object* v_m_524_, lean_object* v_00_u03b1_525_, lean_object* v_00_u03b2_526_, lean_object* v_inst_527_, lean_object* v_it_528_, lean_object* v_motive_529_, lean_object* v_x_530_, lean_object* v_h__1_531_, lean_object* v_h__2_532_, lean_object* v_h__3_533_){
_start:
{
switch(lean_obj_tag(v_x_530_))
{
case 0:
{
lean_object* v_it_534_; lean_object* v_out_535_; lean_object* v___x_536_; 
lean_dec(v_h__3_533_);
lean_dec(v_h__2_532_);
v_it_534_ = lean_ctor_get(v_x_530_, 0);
lean_inc(v_it_534_);
v_out_535_ = lean_ctor_get(v_x_530_, 1);
lean_inc(v_out_535_);
lean_dec_ref_known(v_x_530_, 2);
v___x_536_ = lean_apply_3(v_h__1_531_, v_it_534_, v_out_535_, lean_box(0));
return v___x_536_;
}
case 1:
{
lean_object* v_it_537_; lean_object* v___x_538_; 
lean_dec(v_h__3_533_);
lean_dec(v_h__1_531_);
v_it_537_ = lean_ctor_get(v_x_530_, 0);
lean_inc(v_it_537_);
lean_dec_ref_known(v_x_530_, 1);
v___x_538_ = lean_apply_2(v_h__2_532_, v_it_537_, lean_box(0));
return v___x_538_;
}
default: 
{
lean_object* v___x_539_; 
lean_dec(v_h__2_532_);
lean_dec(v_h__1_531_);
v___x_539_ = lean_apply_1(v_h__3_533_, lean_box(0));
return v___x_539_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_IterM_DefaultConsumers_forIn_x27_match__3_splitter___boxed(lean_object* v_m_540_, lean_object* v_00_u03b1_541_, lean_object* v_00_u03b2_542_, lean_object* v_inst_543_, lean_object* v_it_544_, lean_object* v_motive_545_, lean_object* v_x_546_, lean_object* v_h__1_547_, lean_object* v_h__2_548_, lean_object* v_h__3_549_){
_start:
{
lean_object* v_res_550_; 
v_res_550_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_IterM_DefaultConsumers_forIn_x27_match__3_splitter(v_m_540_, v_00_u03b1_541_, v_00_u03b2_542_, v_inst_543_, v_it_544_, v_motive_545_, v_x_546_, v_h__1_547_, v_h__2_548_, v_h__3_549_);
lean_dec(v_it_544_);
lean_dec(v_inst_543_);
return v_res_550_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_IterM_DefaultConsumers_forIn_x27_match__1_splitter___redArg(lean_object* v_____do__lift_551_, lean_object* v_h__1_552_, lean_object* v_h__2_553_){
_start:
{
if (lean_obj_tag(v_____do__lift_551_) == 0)
{
lean_object* v_a_554_; lean_object* v___x_555_; 
lean_dec(v_h__1_552_);
v_a_554_ = lean_ctor_get(v_____do__lift_551_, 0);
lean_inc(v_a_554_);
lean_dec_ref_known(v_____do__lift_551_, 1);
v___x_555_ = lean_apply_2(v_h__2_553_, v_a_554_, lean_box(0));
return v___x_555_;
}
else
{
lean_object* v_a_556_; lean_object* v___x_557_; 
lean_dec(v_h__2_553_);
v_a_556_ = lean_ctor_get(v_____do__lift_551_, 0);
lean_inc(v_a_556_);
lean_dec_ref_known(v_____do__lift_551_, 1);
v___x_557_ = lean_apply_2(v_h__1_552_, v_a_556_, lean_box(0));
return v___x_557_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_IterM_DefaultConsumers_forIn_x27_match__1_splitter(lean_object* v_00_u03b2_558_, lean_object* v_00_u03b3_559_, lean_object* v_PlausibleForInStep_560_, lean_object* v_acc_561_, lean_object* v_out_562_, lean_object* v_motive_563_, lean_object* v_____do__lift_564_, lean_object* v_h__1_565_, lean_object* v_h__2_566_){
_start:
{
if (lean_obj_tag(v_____do__lift_564_) == 0)
{
lean_object* v_a_567_; lean_object* v___x_568_; 
lean_dec(v_h__1_565_);
v_a_567_ = lean_ctor_get(v_____do__lift_564_, 0);
lean_inc(v_a_567_);
lean_dec_ref_known(v_____do__lift_564_, 1);
v___x_568_ = lean_apply_2(v_h__2_566_, v_a_567_, lean_box(0));
return v___x_568_;
}
else
{
lean_object* v_a_569_; lean_object* v___x_570_; 
lean_dec(v_h__2_566_);
v_a_569_ = lean_ctor_get(v_____do__lift_564_, 0);
lean_inc(v_a_569_);
lean_dec_ref_known(v_____do__lift_564_, 1);
v___x_570_ = lean_apply_2(v_h__1_565_, v_a_569_, lean_box(0));
return v___x_570_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_IterM_DefaultConsumers_forIn_x27_match__1_splitter___boxed(lean_object* v_00_u03b2_571_, lean_object* v_00_u03b3_572_, lean_object* v_PlausibleForInStep_573_, lean_object* v_acc_574_, lean_object* v_out_575_, lean_object* v_motive_576_, lean_object* v_____do__lift_577_, lean_object* v_h__1_578_, lean_object* v_h__2_579_){
_start:
{
lean_object* v_res_580_; 
v_res_580_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_IterM_DefaultConsumers_forIn_x27_match__1_splitter(v_00_u03b2_571_, v_00_u03b3_572_, v_PlausibleForInStep_573_, v_acc_574_, v_out_575_, v_motive_576_, v_____do__lift_577_, v_h__1_578_, v_h__2_579_);
lean_dec(v_out_575_);
lean_dec(v_acc_574_);
return v_res_580_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_Monadic_step___redArg(lean_object* v_inst_581_, lean_object* v_inst_582_, lean_object* v_it_583_){
_start:
{
lean_object* v_next_584_; 
v_next_584_ = lean_ctor_get(v_it_583_, 0);
lean_inc(v_next_584_);
if (lean_obj_tag(v_next_584_) == 0)
{
lean_object* v___x_585_; 
lean_dec_ref(v_it_583_);
lean_dec_ref(v_inst_582_);
lean_dec_ref(v_inst_581_);
v___x_585_ = lean_box(2);
return v___x_585_;
}
else
{
lean_object* v_upperBound_586_; lean_object* v___x_588_; uint8_t v_isShared_589_; uint8_t v_isSharedCheck_607_; 
v_upperBound_586_ = lean_ctor_get(v_it_583_, 1);
v_isSharedCheck_607_ = !lean_is_exclusive(v_it_583_);
if (v_isSharedCheck_607_ == 0)
{
lean_object* v_unused_608_; 
v_unused_608_ = lean_ctor_get(v_it_583_, 0);
lean_dec(v_unused_608_);
v___x_588_ = v_it_583_;
v_isShared_589_ = v_isSharedCheck_607_;
goto v_resetjp_587_;
}
else
{
lean_inc(v_upperBound_586_);
lean_dec(v_it_583_);
v___x_588_ = lean_box(0);
v_isShared_589_ = v_isSharedCheck_607_;
goto v_resetjp_587_;
}
v_resetjp_587_:
{
lean_object* v_val_590_; lean_object* v___x_591_; uint8_t v___x_592_; 
v_val_590_ = lean_ctor_get(v_next_584_, 0);
lean_inc_n(v_val_590_, 2);
lean_dec_ref_known(v_next_584_, 1);
lean_inc(v_upperBound_586_);
v___x_591_ = lean_apply_2(v_inst_582_, v_val_590_, v_upperBound_586_);
v___x_592_ = lean_unbox(v___x_591_);
if (v___x_592_ == 0)
{
lean_object* v___x_593_; 
lean_dec(v_val_590_);
lean_del_object(v___x_588_);
lean_dec(v_upperBound_586_);
lean_dec_ref(v_inst_581_);
v___x_593_ = lean_box(2);
return v___x_593_;
}
else
{
lean_object* v_succ_x3f_594_; lean_object* v___x_596_; uint8_t v_isShared_597_; uint8_t v_isSharedCheck_605_; 
v_succ_x3f_594_ = lean_ctor_get(v_inst_581_, 0);
v_isSharedCheck_605_ = !lean_is_exclusive(v_inst_581_);
if (v_isSharedCheck_605_ == 0)
{
lean_object* v_unused_606_; 
v_unused_606_ = lean_ctor_get(v_inst_581_, 1);
lean_dec(v_unused_606_);
v___x_596_ = v_inst_581_;
v_isShared_597_ = v_isSharedCheck_605_;
goto v_resetjp_595_;
}
else
{
lean_inc(v_succ_x3f_594_);
lean_dec(v_inst_581_);
v___x_596_ = lean_box(0);
v_isShared_597_ = v_isSharedCheck_605_;
goto v_resetjp_595_;
}
v_resetjp_595_:
{
lean_object* v___x_598_; lean_object* v___x_600_; 
lean_inc(v_val_590_);
v___x_598_ = lean_apply_1(v_succ_x3f_594_, v_val_590_);
if (v_isShared_589_ == 0)
{
lean_ctor_set(v___x_588_, 0, v___x_598_);
v___x_600_ = v___x_588_;
goto v_reusejp_599_;
}
else
{
lean_object* v_reuseFailAlloc_604_; 
v_reuseFailAlloc_604_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_604_, 0, v___x_598_);
lean_ctor_set(v_reuseFailAlloc_604_, 1, v_upperBound_586_);
v___x_600_ = v_reuseFailAlloc_604_;
goto v_reusejp_599_;
}
v_reusejp_599_:
{
lean_object* v___x_602_; 
if (v_isShared_597_ == 0)
{
lean_ctor_set(v___x_596_, 1, v_val_590_);
lean_ctor_set(v___x_596_, 0, v___x_600_);
v___x_602_ = v___x_596_;
goto v_reusejp_601_;
}
else
{
lean_object* v_reuseFailAlloc_603_; 
v_reuseFailAlloc_603_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_603_, 0, v___x_600_);
lean_ctor_set(v_reuseFailAlloc_603_, 1, v_val_590_);
v___x_602_ = v_reuseFailAlloc_603_;
goto v_reusejp_601_;
}
v_reusejp_601_:
{
return v___x_602_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_Monadic_step(lean_object* v_00_u03b1_609_, lean_object* v_inst_610_, lean_object* v_inst_611_, lean_object* v_inst_612_, lean_object* v_it_613_){
_start:
{
lean_object* v_next_614_; 
v_next_614_ = lean_ctor_get(v_it_613_, 0);
lean_inc(v_next_614_);
if (lean_obj_tag(v_next_614_) == 0)
{
lean_object* v___x_615_; 
lean_dec_ref(v_it_613_);
lean_dec_ref(v_inst_612_);
lean_dec_ref(v_inst_610_);
v___x_615_ = lean_box(2);
return v___x_615_;
}
else
{
lean_object* v_upperBound_616_; lean_object* v___x_618_; uint8_t v_isShared_619_; uint8_t v_isSharedCheck_637_; 
v_upperBound_616_ = lean_ctor_get(v_it_613_, 1);
v_isSharedCheck_637_ = !lean_is_exclusive(v_it_613_);
if (v_isSharedCheck_637_ == 0)
{
lean_object* v_unused_638_; 
v_unused_638_ = lean_ctor_get(v_it_613_, 0);
lean_dec(v_unused_638_);
v___x_618_ = v_it_613_;
v_isShared_619_ = v_isSharedCheck_637_;
goto v_resetjp_617_;
}
else
{
lean_inc(v_upperBound_616_);
lean_dec(v_it_613_);
v___x_618_ = lean_box(0);
v_isShared_619_ = v_isSharedCheck_637_;
goto v_resetjp_617_;
}
v_resetjp_617_:
{
lean_object* v_val_620_; lean_object* v___x_621_; uint8_t v___x_622_; 
v_val_620_ = lean_ctor_get(v_next_614_, 0);
lean_inc_n(v_val_620_, 2);
lean_dec_ref_known(v_next_614_, 1);
lean_inc(v_upperBound_616_);
v___x_621_ = lean_apply_2(v_inst_612_, v_val_620_, v_upperBound_616_);
v___x_622_ = lean_unbox(v___x_621_);
if (v___x_622_ == 0)
{
lean_object* v___x_623_; 
lean_dec(v_val_620_);
lean_del_object(v___x_618_);
lean_dec(v_upperBound_616_);
lean_dec_ref(v_inst_610_);
v___x_623_ = lean_box(2);
return v___x_623_;
}
else
{
lean_object* v_succ_x3f_624_; lean_object* v___x_626_; uint8_t v_isShared_627_; uint8_t v_isSharedCheck_635_; 
v_succ_x3f_624_ = lean_ctor_get(v_inst_610_, 0);
v_isSharedCheck_635_ = !lean_is_exclusive(v_inst_610_);
if (v_isSharedCheck_635_ == 0)
{
lean_object* v_unused_636_; 
v_unused_636_ = lean_ctor_get(v_inst_610_, 1);
lean_dec(v_unused_636_);
v___x_626_ = v_inst_610_;
v_isShared_627_ = v_isSharedCheck_635_;
goto v_resetjp_625_;
}
else
{
lean_inc(v_succ_x3f_624_);
lean_dec(v_inst_610_);
v___x_626_ = lean_box(0);
v_isShared_627_ = v_isSharedCheck_635_;
goto v_resetjp_625_;
}
v_resetjp_625_:
{
lean_object* v___x_628_; lean_object* v___x_630_; 
lean_inc(v_val_620_);
v___x_628_ = lean_apply_1(v_succ_x3f_624_, v_val_620_);
if (v_isShared_619_ == 0)
{
lean_ctor_set(v___x_618_, 0, v___x_628_);
v___x_630_ = v___x_618_;
goto v_reusejp_629_;
}
else
{
lean_object* v_reuseFailAlloc_634_; 
v_reuseFailAlloc_634_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_634_, 0, v___x_628_);
lean_ctor_set(v_reuseFailAlloc_634_, 1, v_upperBound_616_);
v___x_630_ = v_reuseFailAlloc_634_;
goto v_reusejp_629_;
}
v_reusejp_629_:
{
lean_object* v___x_632_; 
if (v_isShared_627_ == 0)
{
lean_ctor_set(v___x_626_, 1, v_val_620_);
lean_ctor_set(v___x_626_, 0, v___x_630_);
v___x_632_ = v___x_626_;
goto v_reusejp_631_;
}
else
{
lean_object* v_reuseFailAlloc_633_; 
v_reuseFailAlloc_633_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_633_, 0, v___x_630_);
lean_ctor_set(v_reuseFailAlloc_633_, 1, v_val_620_);
v___x_632_ = v_reuseFailAlloc_633_;
goto v_reusejp_631_;
}
v_reusejp_631_:
{
return v___x_632_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_step___redArg(lean_object* v_inst_639_, lean_object* v_inst_640_, lean_object* v_it_641_){
_start:
{
lean_object* v_next_642_; 
v_next_642_ = lean_ctor_get(v_it_641_, 0);
lean_inc(v_next_642_);
if (lean_obj_tag(v_next_642_) == 0)
{
lean_object* v___x_643_; 
lean_dec_ref(v_it_641_);
lean_dec_ref(v_inst_640_);
lean_dec_ref(v_inst_639_);
v___x_643_ = lean_box(2);
return v___x_643_;
}
else
{
lean_object* v_upperBound_644_; lean_object* v___x_646_; uint8_t v_isShared_647_; uint8_t v_isSharedCheck_665_; 
v_upperBound_644_ = lean_ctor_get(v_it_641_, 1);
v_isSharedCheck_665_ = !lean_is_exclusive(v_it_641_);
if (v_isSharedCheck_665_ == 0)
{
lean_object* v_unused_666_; 
v_unused_666_ = lean_ctor_get(v_it_641_, 0);
lean_dec(v_unused_666_);
v___x_646_ = v_it_641_;
v_isShared_647_ = v_isSharedCheck_665_;
goto v_resetjp_645_;
}
else
{
lean_inc(v_upperBound_644_);
lean_dec(v_it_641_);
v___x_646_ = lean_box(0);
v_isShared_647_ = v_isSharedCheck_665_;
goto v_resetjp_645_;
}
v_resetjp_645_:
{
lean_object* v_val_648_; lean_object* v___x_649_; uint8_t v___x_650_; 
v_val_648_ = lean_ctor_get(v_next_642_, 0);
lean_inc_n(v_val_648_, 2);
lean_dec_ref_known(v_next_642_, 1);
lean_inc(v_upperBound_644_);
v___x_649_ = lean_apply_2(v_inst_640_, v_val_648_, v_upperBound_644_);
v___x_650_ = lean_unbox(v___x_649_);
if (v___x_650_ == 0)
{
lean_object* v___x_651_; 
lean_dec(v_val_648_);
lean_del_object(v___x_646_);
lean_dec(v_upperBound_644_);
lean_dec_ref(v_inst_639_);
v___x_651_ = lean_box(2);
return v___x_651_;
}
else
{
lean_object* v_succ_x3f_652_; lean_object* v___x_654_; uint8_t v_isShared_655_; uint8_t v_isSharedCheck_663_; 
v_succ_x3f_652_ = lean_ctor_get(v_inst_639_, 0);
v_isSharedCheck_663_ = !lean_is_exclusive(v_inst_639_);
if (v_isSharedCheck_663_ == 0)
{
lean_object* v_unused_664_; 
v_unused_664_ = lean_ctor_get(v_inst_639_, 1);
lean_dec(v_unused_664_);
v___x_654_ = v_inst_639_;
v_isShared_655_ = v_isSharedCheck_663_;
goto v_resetjp_653_;
}
else
{
lean_inc(v_succ_x3f_652_);
lean_dec(v_inst_639_);
v___x_654_ = lean_box(0);
v_isShared_655_ = v_isSharedCheck_663_;
goto v_resetjp_653_;
}
v_resetjp_653_:
{
lean_object* v___x_656_; lean_object* v___x_658_; 
lean_inc(v_val_648_);
v___x_656_ = lean_apply_1(v_succ_x3f_652_, v_val_648_);
if (v_isShared_647_ == 0)
{
lean_ctor_set(v___x_646_, 0, v___x_656_);
v___x_658_ = v___x_646_;
goto v_reusejp_657_;
}
else
{
lean_object* v_reuseFailAlloc_662_; 
v_reuseFailAlloc_662_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_662_, 0, v___x_656_);
lean_ctor_set(v_reuseFailAlloc_662_, 1, v_upperBound_644_);
v___x_658_ = v_reuseFailAlloc_662_;
goto v_reusejp_657_;
}
v_reusejp_657_:
{
lean_object* v___x_660_; 
if (v_isShared_655_ == 0)
{
lean_ctor_set(v___x_654_, 1, v_val_648_);
lean_ctor_set(v___x_654_, 0, v___x_658_);
v___x_660_ = v___x_654_;
goto v_reusejp_659_;
}
else
{
lean_object* v_reuseFailAlloc_661_; 
v_reuseFailAlloc_661_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_661_, 0, v___x_658_);
lean_ctor_set(v_reuseFailAlloc_661_, 1, v_val_648_);
v___x_660_ = v_reuseFailAlloc_661_;
goto v_reusejp_659_;
}
v_reusejp_659_:
{
return v___x_660_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_step(lean_object* v_00_u03b1_667_, lean_object* v_inst_668_, lean_object* v_inst_669_, lean_object* v_inst_670_, lean_object* v_it_671_){
_start:
{
lean_object* v_next_672_; 
v_next_672_ = lean_ctor_get(v_it_671_, 0);
lean_inc(v_next_672_);
if (lean_obj_tag(v_next_672_) == 0)
{
lean_object* v___x_673_; 
lean_dec_ref(v_it_671_);
lean_dec_ref(v_inst_670_);
lean_dec_ref(v_inst_668_);
v___x_673_ = lean_box(2);
return v___x_673_;
}
else
{
lean_object* v_upperBound_674_; lean_object* v___x_676_; uint8_t v_isShared_677_; uint8_t v_isSharedCheck_695_; 
v_upperBound_674_ = lean_ctor_get(v_it_671_, 1);
v_isSharedCheck_695_ = !lean_is_exclusive(v_it_671_);
if (v_isSharedCheck_695_ == 0)
{
lean_object* v_unused_696_; 
v_unused_696_ = lean_ctor_get(v_it_671_, 0);
lean_dec(v_unused_696_);
v___x_676_ = v_it_671_;
v_isShared_677_ = v_isSharedCheck_695_;
goto v_resetjp_675_;
}
else
{
lean_inc(v_upperBound_674_);
lean_dec(v_it_671_);
v___x_676_ = lean_box(0);
v_isShared_677_ = v_isSharedCheck_695_;
goto v_resetjp_675_;
}
v_resetjp_675_:
{
lean_object* v_val_678_; lean_object* v___x_679_; uint8_t v___x_680_; 
v_val_678_ = lean_ctor_get(v_next_672_, 0);
lean_inc_n(v_val_678_, 2);
lean_dec_ref_known(v_next_672_, 1);
lean_inc(v_upperBound_674_);
v___x_679_ = lean_apply_2(v_inst_670_, v_val_678_, v_upperBound_674_);
v___x_680_ = lean_unbox(v___x_679_);
if (v___x_680_ == 0)
{
lean_object* v___x_681_; 
lean_dec(v_val_678_);
lean_del_object(v___x_676_);
lean_dec(v_upperBound_674_);
lean_dec_ref(v_inst_668_);
v___x_681_ = lean_box(2);
return v___x_681_;
}
else
{
lean_object* v_succ_x3f_682_; lean_object* v___x_684_; uint8_t v_isShared_685_; uint8_t v_isSharedCheck_693_; 
v_succ_x3f_682_ = lean_ctor_get(v_inst_668_, 0);
v_isSharedCheck_693_ = !lean_is_exclusive(v_inst_668_);
if (v_isSharedCheck_693_ == 0)
{
lean_object* v_unused_694_; 
v_unused_694_ = lean_ctor_get(v_inst_668_, 1);
lean_dec(v_unused_694_);
v___x_684_ = v_inst_668_;
v_isShared_685_ = v_isSharedCheck_693_;
goto v_resetjp_683_;
}
else
{
lean_inc(v_succ_x3f_682_);
lean_dec(v_inst_668_);
v___x_684_ = lean_box(0);
v_isShared_685_ = v_isSharedCheck_693_;
goto v_resetjp_683_;
}
v_resetjp_683_:
{
lean_object* v___x_686_; lean_object* v___x_688_; 
lean_inc(v_val_678_);
v___x_686_ = lean_apply_1(v_succ_x3f_682_, v_val_678_);
if (v_isShared_677_ == 0)
{
lean_ctor_set(v___x_676_, 0, v___x_686_);
v___x_688_ = v___x_676_;
goto v_reusejp_687_;
}
else
{
lean_object* v_reuseFailAlloc_692_; 
v_reuseFailAlloc_692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_692_, 0, v___x_686_);
lean_ctor_set(v_reuseFailAlloc_692_, 1, v_upperBound_674_);
v___x_688_ = v_reuseFailAlloc_692_;
goto v_reusejp_687_;
}
v_reusejp_687_:
{
lean_object* v___x_690_; 
if (v_isShared_685_ == 0)
{
lean_ctor_set(v___x_684_, 1, v_val_678_);
lean_ctor_set(v___x_684_, 0, v___x_688_);
v___x_690_ = v___x_684_;
goto v_reusejp_689_;
}
else
{
lean_object* v_reuseFailAlloc_691_; 
v_reuseFailAlloc_691_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_691_, 0, v___x_688_);
lean_ctor_set(v_reuseFailAlloc_691_, 1, v_val_678_);
v___x_690_ = v_reuseFailAlloc_691_;
goto v_reusejp_689_;
}
v_reusejp_689_:
{
return v___x_690_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_instIteratorIteratorIdOfUpwardEnumerableOfDecidableLT___redArg___lam__0(lean_object* v_inst_697_, lean_object* v_inst_698_, lean_object* v_it_699_){
_start:
{
lean_object* v_next_700_; 
v_next_700_ = lean_ctor_get(v_it_699_, 0);
lean_inc(v_next_700_);
if (lean_obj_tag(v_next_700_) == 0)
{
lean_object* v___x_701_; 
lean_dec_ref(v_it_699_);
lean_dec_ref(v_inst_698_);
lean_dec_ref(v_inst_697_);
v___x_701_ = lean_box(2);
return v___x_701_;
}
else
{
lean_object* v_upperBound_702_; lean_object* v___x_704_; uint8_t v_isShared_705_; uint8_t v_isSharedCheck_723_; 
v_upperBound_702_ = lean_ctor_get(v_it_699_, 1);
v_isSharedCheck_723_ = !lean_is_exclusive(v_it_699_);
if (v_isSharedCheck_723_ == 0)
{
lean_object* v_unused_724_; 
v_unused_724_ = lean_ctor_get(v_it_699_, 0);
lean_dec(v_unused_724_);
v___x_704_ = v_it_699_;
v_isShared_705_ = v_isSharedCheck_723_;
goto v_resetjp_703_;
}
else
{
lean_inc(v_upperBound_702_);
lean_dec(v_it_699_);
v___x_704_ = lean_box(0);
v_isShared_705_ = v_isSharedCheck_723_;
goto v_resetjp_703_;
}
v_resetjp_703_:
{
lean_object* v_val_706_; lean_object* v___x_707_; uint8_t v___x_708_; 
v_val_706_ = lean_ctor_get(v_next_700_, 0);
lean_inc_n(v_val_706_, 2);
lean_dec_ref_known(v_next_700_, 1);
lean_inc(v_upperBound_702_);
v___x_707_ = lean_apply_2(v_inst_697_, v_val_706_, v_upperBound_702_);
v___x_708_ = lean_unbox(v___x_707_);
if (v___x_708_ == 0)
{
lean_object* v___x_709_; 
lean_dec(v_val_706_);
lean_del_object(v___x_704_);
lean_dec(v_upperBound_702_);
lean_dec_ref(v_inst_698_);
v___x_709_ = lean_box(2);
return v___x_709_;
}
else
{
lean_object* v_succ_x3f_710_; lean_object* v___x_712_; uint8_t v_isShared_713_; uint8_t v_isSharedCheck_721_; 
v_succ_x3f_710_ = lean_ctor_get(v_inst_698_, 0);
v_isSharedCheck_721_ = !lean_is_exclusive(v_inst_698_);
if (v_isSharedCheck_721_ == 0)
{
lean_object* v_unused_722_; 
v_unused_722_ = lean_ctor_get(v_inst_698_, 1);
lean_dec(v_unused_722_);
v___x_712_ = v_inst_698_;
v_isShared_713_ = v_isSharedCheck_721_;
goto v_resetjp_711_;
}
else
{
lean_inc(v_succ_x3f_710_);
lean_dec(v_inst_698_);
v___x_712_ = lean_box(0);
v_isShared_713_ = v_isSharedCheck_721_;
goto v_resetjp_711_;
}
v_resetjp_711_:
{
lean_object* v___x_714_; lean_object* v___x_716_; 
lean_inc(v_val_706_);
v___x_714_ = lean_apply_1(v_succ_x3f_710_, v_val_706_);
if (v_isShared_705_ == 0)
{
lean_ctor_set(v___x_704_, 0, v___x_714_);
v___x_716_ = v___x_704_;
goto v_reusejp_715_;
}
else
{
lean_object* v_reuseFailAlloc_720_; 
v_reuseFailAlloc_720_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_720_, 0, v___x_714_);
lean_ctor_set(v_reuseFailAlloc_720_, 1, v_upperBound_702_);
v___x_716_ = v_reuseFailAlloc_720_;
goto v_reusejp_715_;
}
v_reusejp_715_:
{
lean_object* v___x_718_; 
if (v_isShared_713_ == 0)
{
lean_ctor_set(v___x_712_, 1, v_val_706_);
lean_ctor_set(v___x_712_, 0, v___x_716_);
v___x_718_ = v___x_712_;
goto v_reusejp_717_;
}
else
{
lean_object* v_reuseFailAlloc_719_; 
v_reuseFailAlloc_719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_719_, 0, v___x_716_);
lean_ctor_set(v_reuseFailAlloc_719_, 1, v_val_706_);
v___x_718_ = v_reuseFailAlloc_719_;
goto v_reusejp_717_;
}
v_reusejp_717_:
{
return v___x_718_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_instIteratorIteratorIdOfUpwardEnumerableOfDecidableLT___redArg(lean_object* v_inst_725_, lean_object* v_inst_726_){
_start:
{
lean_object* v___f_727_; 
v___f_727_ = lean_alloc_closure((void*)(l_Std_Rxo_instIteratorIteratorIdOfUpwardEnumerableOfDecidableLT___redArg___lam__0), 3, 2);
lean_closure_set(v___f_727_, 0, v_inst_726_);
lean_closure_set(v___f_727_, 1, v_inst_725_);
return v___f_727_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_instIteratorIteratorIdOfUpwardEnumerableOfDecidableLT(lean_object* v_00_u03b1_728_, lean_object* v_inst_729_, lean_object* v_inst_730_, lean_object* v_inst_731_){
_start:
{
lean_object* v___f_732_; 
v___f_732_ = lean_alloc_closure((void*)(l_Std_Rxo_instIteratorIteratorIdOfUpwardEnumerableOfDecidableLT___redArg___lam__0), 3, 2);
lean_closure_set(v___f_732_, 0, v_inst_731_);
lean_closure_set(v___f_732_, 1, v_inst_729_);
return v___f_732_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instFinitenessRelation___redArg(){
_start:
{
lean_object* v___x_734_; 
v___x_734_ = lean_box(0);
return v___x_734_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instFinitenessRelation___redArg___boxed(lean_object* v___dummy_735_){
_start:
{
lean_object* v_res_736_; 
v_res_736_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instFinitenessRelation___redArg();
return v_res_736_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instFinitenessRelation(lean_object* v_00_u03b1_737_, lean_object* v_inst_738_, lean_object* v_inst_739_, lean_object* v_inst_740_, lean_object* v_inst_741_, lean_object* v_inst_742_){
_start:
{
lean_object* v___x_743_; 
v___x_743_ = lean_box(0);
return v___x_743_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instFinitenessRelation___boxed(lean_object* v_00_u03b1_744_, lean_object* v_inst_745_, lean_object* v_inst_746_, lean_object* v_inst_747_, lean_object* v_inst_748_, lean_object* v_inst_749_){
_start:
{
lean_object* v_res_750_; 
v_res_750_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instFinitenessRelation(v_00_u03b1_744_, v_inst_745_, v_inst_746_, v_inst_747_, v_inst_748_, v_inst_749_);
lean_dec_ref(v_inst_747_);
lean_dec_ref(v_inst_745_);
return v_res_750_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instProductivenessRelation___redArg(){
_start:
{
lean_object* v___x_752_; 
v___x_752_ = lean_box(0);
return v___x_752_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instProductivenessRelation___redArg___boxed(lean_object* v___dummy_753_){
_start:
{
lean_object* v_res_754_; 
v_res_754_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instProductivenessRelation___redArg();
return v_res_754_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instProductivenessRelation(lean_object* v_00_u03b1_755_, lean_object* v_inst_756_, lean_object* v_inst_757_, lean_object* v_inst_758_, lean_object* v_inst_759_){
_start:
{
lean_object* v___x_760_; 
v___x_760_ = lean_box(0);
return v___x_760_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instProductivenessRelation___boxed(lean_object* v_00_u03b1_761_, lean_object* v_inst_762_, lean_object* v_inst_763_, lean_object* v_inst_764_, lean_object* v_inst_765_){
_start:
{
lean_object* v_res_766_; 
v_res_766_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instProductivenessRelation(v_00_u03b1_761_, v_inst_762_, v_inst_763_, v_inst_764_, v_inst_765_);
lean_dec_ref(v_inst_764_);
lean_dec_ref(v_inst_762_);
return v_res_766_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_instIteratorAccess___redArg___lam__0(lean_object* v_inst_767_, lean_object* v_inst_768_, lean_object* v_it_769_, lean_object* v_n_770_){
_start:
{
lean_object* v_next_771_; 
v_next_771_ = lean_ctor_get(v_it_769_, 0);
lean_inc(v_next_771_);
if (lean_obj_tag(v_next_771_) == 0)
{
lean_object* v___x_772_; 
lean_dec(v_n_770_);
lean_dec_ref(v_it_769_);
lean_dec_ref(v_inst_768_);
lean_dec_ref(v_inst_767_);
v___x_772_ = lean_box(2);
return v___x_772_;
}
else
{
lean_object* v_upperBound_773_; lean_object* v___x_775_; uint8_t v_isShared_776_; uint8_t v_isSharedCheck_797_; 
v_upperBound_773_ = lean_ctor_get(v_it_769_, 1);
v_isSharedCheck_797_ = !lean_is_exclusive(v_it_769_);
if (v_isSharedCheck_797_ == 0)
{
lean_object* v_unused_798_; 
v_unused_798_ = lean_ctor_get(v_it_769_, 0);
lean_dec(v_unused_798_);
v___x_775_ = v_it_769_;
v_isShared_776_ = v_isSharedCheck_797_;
goto v_resetjp_774_;
}
else
{
lean_inc(v_upperBound_773_);
lean_dec(v_it_769_);
v___x_775_ = lean_box(0);
v_isShared_776_ = v_isSharedCheck_797_;
goto v_resetjp_774_;
}
v_resetjp_774_:
{
lean_object* v_succ_x3f_777_; lean_object* v_succMany_x3f_778_; lean_object* v___x_780_; uint8_t v_isShared_781_; uint8_t v_isSharedCheck_796_; 
v_succ_x3f_777_ = lean_ctor_get(v_inst_767_, 0);
v_succMany_x3f_778_ = lean_ctor_get(v_inst_767_, 1);
v_isSharedCheck_796_ = !lean_is_exclusive(v_inst_767_);
if (v_isSharedCheck_796_ == 0)
{
v___x_780_ = v_inst_767_;
v_isShared_781_ = v_isSharedCheck_796_;
goto v_resetjp_779_;
}
else
{
lean_inc(v_succMany_x3f_778_);
lean_inc(v_succ_x3f_777_);
lean_dec(v_inst_767_);
v___x_780_ = lean_box(0);
v_isShared_781_ = v_isSharedCheck_796_;
goto v_resetjp_779_;
}
v_resetjp_779_:
{
lean_object* v_val_782_; lean_object* v___x_783_; 
v_val_782_ = lean_ctor_get(v_next_771_, 0);
lean_inc(v_val_782_);
lean_dec_ref_known(v_next_771_, 1);
v___x_783_ = lean_apply_2(v_succMany_x3f_778_, v_n_770_, v_val_782_);
if (lean_obj_tag(v___x_783_) == 0)
{
lean_object* v___x_784_; 
lean_del_object(v___x_780_);
lean_dec_ref(v_succ_x3f_777_);
lean_del_object(v___x_775_);
lean_dec(v_upperBound_773_);
lean_dec_ref(v_inst_768_);
v___x_784_ = lean_box(2);
return v___x_784_;
}
else
{
lean_object* v_val_785_; lean_object* v___x_786_; uint8_t v___x_787_; 
v_val_785_ = lean_ctor_get(v___x_783_, 0);
lean_inc_n(v_val_785_, 2);
lean_dec_ref_known(v___x_783_, 1);
lean_inc(v_upperBound_773_);
v___x_786_ = lean_apply_2(v_inst_768_, v_val_785_, v_upperBound_773_);
v___x_787_ = lean_unbox(v___x_786_);
if (v___x_787_ == 0)
{
lean_object* v___x_788_; 
lean_dec(v_val_785_);
lean_del_object(v___x_780_);
lean_dec_ref(v_succ_x3f_777_);
lean_del_object(v___x_775_);
lean_dec(v_upperBound_773_);
v___x_788_ = lean_box(2);
return v___x_788_;
}
else
{
lean_object* v___x_789_; lean_object* v___x_791_; 
lean_inc(v_val_785_);
v___x_789_ = lean_apply_1(v_succ_x3f_777_, v_val_785_);
if (v_isShared_776_ == 0)
{
lean_ctor_set(v___x_775_, 0, v___x_789_);
v___x_791_ = v___x_775_;
goto v_reusejp_790_;
}
else
{
lean_object* v_reuseFailAlloc_795_; 
v_reuseFailAlloc_795_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_795_, 0, v___x_789_);
lean_ctor_set(v_reuseFailAlloc_795_, 1, v_upperBound_773_);
v___x_791_ = v_reuseFailAlloc_795_;
goto v_reusejp_790_;
}
v_reusejp_790_:
{
lean_object* v___x_793_; 
if (v_isShared_781_ == 0)
{
lean_ctor_set(v___x_780_, 1, v_val_785_);
lean_ctor_set(v___x_780_, 0, v___x_791_);
v___x_793_ = v___x_780_;
goto v_reusejp_792_;
}
else
{
lean_object* v_reuseFailAlloc_794_; 
v_reuseFailAlloc_794_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_794_, 0, v___x_791_);
lean_ctor_set(v_reuseFailAlloc_794_, 1, v_val_785_);
v___x_793_ = v_reuseFailAlloc_794_;
goto v_reusejp_792_;
}
v_reusejp_792_:
{
return v___x_793_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_instIteratorAccess___redArg(lean_object* v_inst_799_, lean_object* v_inst_800_){
_start:
{
lean_object* v___f_801_; 
v___f_801_ = lean_alloc_closure((void*)(l_Std_Rxo_Iterator_instIteratorAccess___redArg___lam__0), 4, 2);
lean_closure_set(v___f_801_, 0, v_inst_799_);
lean_closure_set(v___f_801_, 1, v_inst_800_);
return v___f_801_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_instIteratorAccess(lean_object* v_00_u03b1_802_, lean_object* v_inst_803_, lean_object* v_inst_804_, lean_object* v_inst_805_, lean_object* v_inst_806_, lean_object* v_inst_807_){
_start:
{
lean_object* v___f_808_; 
v___f_808_ = lean_alloc_closure((void*)(l_Std_Rxo_Iterator_instIteratorAccess___redArg___lam__0), 4, 2);
lean_closure_set(v___f_808_, 0, v_inst_803_);
lean_closure_set(v___f_808_, 1, v_inst_805_);
return v___f_808_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_instIteratorLoop_loop___redArg(lean_object* v_inst_809_, lean_object* v_inst_810_, lean_object* v_inst_811_, lean_object* v_upperBound_812_, lean_object* v_acc_813_, lean_object* v_next_814_, lean_object* v_f_815_){
_start:
{
lean_object* v_toApplicative_816_; lean_object* v_toBind_817_; lean_object* v_toPure_818_; lean_object* v___f_819_; lean_object* v___x_820_; 
v_toApplicative_816_ = lean_ctor_get(v_inst_811_, 0);
lean_inc_ref(v_toApplicative_816_);
v_toBind_817_ = lean_ctor_get(v_inst_811_, 1);
lean_inc(v_toBind_817_);
lean_dec_ref(v_inst_811_);
v_toPure_818_ = lean_ctor_get(v_toApplicative_816_, 1);
lean_inc(v_toPure_818_);
lean_dec_ref(v_toApplicative_816_);
v___f_819_ = lean_alloc_closure((void*)(l_Std_Rxc_Iterator_instIteratorLoop_loop___redArg___lam__1), 10, 6);
lean_closure_set(v___f_819_, 0, v_inst_810_);
lean_closure_set(v___f_819_, 1, v_upperBound_812_);
lean_closure_set(v___f_819_, 2, v_toPure_818_);
lean_closure_set(v___f_819_, 3, v_inst_809_);
lean_closure_set(v___f_819_, 4, v_f_815_);
lean_closure_set(v___f_819_, 5, v_toBind_817_);
v___x_820_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_819_, v_next_814_, v_acc_813_, lean_box(0));
return v___x_820_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_instIteratorLoop_loop(lean_object* v_00_u03b1_821_, lean_object* v_inst_822_, lean_object* v_inst_823_, lean_object* v_inst_824_, lean_object* v_inst_825_, lean_object* v_n_826_, lean_object* v_inst_827_, lean_object* v_00_u03b3_828_, lean_object* v_Pl_829_, lean_object* v_LargeEnough_830_, lean_object* v_hl_831_, lean_object* v_upperBound_832_, lean_object* v_acc_833_, lean_object* v_next_834_, lean_object* v_h_835_, lean_object* v_f_836_){
_start:
{
lean_object* v_toApplicative_837_; lean_object* v_toBind_838_; lean_object* v_toPure_839_; lean_object* v___f_840_; lean_object* v___x_841_; 
v_toApplicative_837_ = lean_ctor_get(v_inst_827_, 0);
lean_inc_ref(v_toApplicative_837_);
v_toBind_838_ = lean_ctor_get(v_inst_827_, 1);
lean_inc(v_toBind_838_);
lean_dec_ref(v_inst_827_);
v_toPure_839_ = lean_ctor_get(v_toApplicative_837_, 1);
lean_inc(v_toPure_839_);
lean_dec_ref(v_toApplicative_837_);
v___f_840_ = lean_alloc_closure((void*)(l_Std_Rxc_Iterator_instIteratorLoop_loop___redArg___lam__1), 10, 6);
lean_closure_set(v___f_840_, 0, v_inst_824_);
lean_closure_set(v___f_840_, 1, v_upperBound_832_);
lean_closure_set(v___f_840_, 2, v_toPure_839_);
lean_closure_set(v___f_840_, 3, v_inst_822_);
lean_closure_set(v___f_840_, 4, v_f_836_);
lean_closure_set(v___f_840_, 5, v_toBind_838_);
v___x_841_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_840_, v_next_834_, v_acc_833_, lean_box(0));
return v___x_841_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_instIteratorLoop___redArg___lam__2(lean_object* v_toPure_842_, lean_object* v_inst_843_, lean_object* v_inst_844_, lean_object* v_toBind_845_, lean_object* v_x_846_, lean_object* v_00_u03b3_847_, lean_object* v_Pl_848_, lean_object* v_it_849_, lean_object* v_init_850_, lean_object* v_f_851_){
_start:
{
lean_object* v_next_852_; 
v_next_852_ = lean_ctor_get(v_it_849_, 0);
lean_inc(v_next_852_);
if (lean_obj_tag(v_next_852_) == 0)
{
lean_object* v___x_853_; 
lean_dec(v_f_851_);
lean_dec_ref(v_it_849_);
lean_dec(v_toBind_845_);
lean_dec_ref(v_inst_844_);
lean_dec_ref(v_inst_843_);
v___x_853_ = lean_apply_2(v_toPure_842_, lean_box(0), v_init_850_);
return v___x_853_;
}
else
{
lean_object* v_upperBound_854_; lean_object* v_val_855_; lean_object* v___f_856_; lean_object* v___x_857_; 
v_upperBound_854_ = lean_ctor_get(v_it_849_, 1);
lean_inc(v_upperBound_854_);
lean_dec_ref(v_it_849_);
v_val_855_ = lean_ctor_get(v_next_852_, 0);
lean_inc(v_val_855_);
lean_dec_ref_known(v_next_852_, 1);
v___f_856_ = lean_alloc_closure((void*)(l_Std_Rxc_Iterator_instIteratorLoop___redArg___lam__1), 10, 6);
lean_closure_set(v___f_856_, 0, v_inst_843_);
lean_closure_set(v___f_856_, 1, v_upperBound_854_);
lean_closure_set(v___f_856_, 2, v_toPure_842_);
lean_closure_set(v___f_856_, 3, v_inst_844_);
lean_closure_set(v___f_856_, 4, v_f_851_);
lean_closure_set(v___f_856_, 5, v_toBind_845_);
v___x_857_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_856_, v_val_855_, v_init_850_, lean_box(0));
return v___x_857_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_instIteratorLoop___redArg___lam__2___boxed(lean_object* v_toPure_858_, lean_object* v_inst_859_, lean_object* v_inst_860_, lean_object* v_toBind_861_, lean_object* v_x_862_, lean_object* v_00_u03b3_863_, lean_object* v_Pl_864_, lean_object* v_it_865_, lean_object* v_init_866_, lean_object* v_f_867_){
_start:
{
lean_object* v_res_868_; 
v_res_868_ = l_Std_Rxo_Iterator_instIteratorLoop___redArg___lam__2(v_toPure_858_, v_inst_859_, v_inst_860_, v_toBind_861_, v_x_862_, v_00_u03b3_863_, v_Pl_864_, v_it_865_, v_init_866_, v_f_867_);
lean_dec(v_x_862_);
return v_res_868_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_instIteratorLoop___redArg(lean_object* v_inst_869_, lean_object* v_inst_870_, lean_object* v_inst_871_){
_start:
{
lean_object* v_toApplicative_872_; lean_object* v_toBind_873_; lean_object* v_toPure_874_; lean_object* v___f_875_; 
v_toApplicative_872_ = lean_ctor_get(v_inst_871_, 0);
lean_inc_ref(v_toApplicative_872_);
v_toBind_873_ = lean_ctor_get(v_inst_871_, 1);
lean_inc(v_toBind_873_);
lean_dec_ref(v_inst_871_);
v_toPure_874_ = lean_ctor_get(v_toApplicative_872_, 1);
lean_inc(v_toPure_874_);
lean_dec_ref(v_toApplicative_872_);
v___f_875_ = lean_alloc_closure((void*)(l_Std_Rxo_Iterator_instIteratorLoop___redArg___lam__2___boxed), 10, 4);
lean_closure_set(v___f_875_, 0, v_toPure_874_);
lean_closure_set(v___f_875_, 1, v_inst_870_);
lean_closure_set(v___f_875_, 2, v_inst_869_);
lean_closure_set(v___f_875_, 3, v_toBind_873_);
return v___f_875_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_instIteratorLoop(lean_object* v_00_u03b1_876_, lean_object* v_inst_877_, lean_object* v_inst_878_, lean_object* v_inst_879_, lean_object* v_inst_880_, lean_object* v_inst_881_, lean_object* v_n_882_, lean_object* v_inst_883_){
_start:
{
lean_object* v_toApplicative_884_; lean_object* v_toBind_885_; lean_object* v_toPure_886_; lean_object* v___f_887_; 
v_toApplicative_884_ = lean_ctor_get(v_inst_883_, 0);
lean_inc_ref(v_toApplicative_884_);
v_toBind_885_ = lean_ctor_get(v_inst_883_, 1);
lean_inc(v_toBind_885_);
lean_dec_ref(v_inst_883_);
v_toPure_886_ = lean_ctor_get(v_toApplicative_884_, 1);
lean_inc(v_toPure_886_);
lean_dec_ref(v_toApplicative_884_);
v___f_887_ = lean_alloc_closure((void*)(l_Std_Rxo_Iterator_instIteratorLoop___redArg___lam__2___boxed), 10, 4);
lean_closure_set(v___f_887_, 0, v_toPure_886_);
lean_closure_set(v___f_887_, 1, v_inst_879_);
lean_closure_set(v___f_887_, 2, v_inst_877_);
lean_closure_set(v___f_887_, 3, v_toBind_885_);
return v___f_887_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instIteratorLoop_match__1_splitter___redArg(lean_object* v_it_888_, lean_object* v_f_889_, lean_object* v_h__1_890_, lean_object* v_h__2_891_){
_start:
{
lean_object* v_next_892_; 
v_next_892_ = lean_ctor_get(v_it_888_, 0);
if (lean_obj_tag(v_next_892_) == 0)
{
lean_object* v_upperBound_893_; lean_object* v___x_894_; 
lean_dec(v_h__1_890_);
v_upperBound_893_ = lean_ctor_get(v_it_888_, 1);
lean_inc(v_upperBound_893_);
lean_dec_ref(v_it_888_);
v___x_894_ = lean_apply_2(v_h__2_891_, v_upperBound_893_, v_f_889_);
return v___x_894_;
}
else
{
lean_object* v_upperBound_895_; lean_object* v_val_896_; lean_object* v___x_897_; 
lean_inc_ref(v_next_892_);
lean_dec(v_h__2_891_);
v_upperBound_895_ = lean_ctor_get(v_it_888_, 1);
lean_inc(v_upperBound_895_);
lean_dec_ref(v_it_888_);
v_val_896_ = lean_ctor_get(v_next_892_, 0);
lean_inc(v_val_896_);
lean_dec_ref_known(v_next_892_, 1);
v___x_897_ = lean_apply_3(v_h__1_890_, v_val_896_, v_upperBound_895_, v_f_889_);
return v___x_897_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instIteratorLoop_match__1_splitter(lean_object* v_00_u03b1_898_, lean_object* v_inst_899_, lean_object* v_inst_900_, lean_object* v_inst_901_, lean_object* v_n_902_, lean_object* v_00_u03b3_903_, lean_object* v_Pl_904_, lean_object* v_motive_905_, lean_object* v_it_906_, lean_object* v_f_907_, lean_object* v_h__1_908_, lean_object* v_h__2_909_){
_start:
{
lean_object* v_next_910_; 
v_next_910_ = lean_ctor_get(v_it_906_, 0);
if (lean_obj_tag(v_next_910_) == 0)
{
lean_object* v_upperBound_911_; lean_object* v___x_912_; 
lean_dec(v_h__1_908_);
v_upperBound_911_ = lean_ctor_get(v_it_906_, 1);
lean_inc(v_upperBound_911_);
lean_dec_ref(v_it_906_);
v___x_912_ = lean_apply_2(v_h__2_909_, v_upperBound_911_, v_f_907_);
return v___x_912_;
}
else
{
lean_object* v_upperBound_913_; lean_object* v_val_914_; lean_object* v___x_915_; 
lean_inc_ref(v_next_910_);
lean_dec(v_h__2_909_);
v_upperBound_913_ = lean_ctor_get(v_it_906_, 1);
lean_inc(v_upperBound_913_);
lean_dec_ref(v_it_906_);
v_val_914_ = lean_ctor_get(v_next_910_, 0);
lean_inc(v_val_914_);
lean_dec_ref_known(v_next_910_, 1);
v___x_915_ = lean_apply_3(v_h__1_908_, v_val_914_, v_upperBound_913_, v_f_907_);
return v___x_915_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instIteratorLoop_match__1_splitter___boxed(lean_object* v_00_u03b1_916_, lean_object* v_inst_917_, lean_object* v_inst_918_, lean_object* v_inst_919_, lean_object* v_n_920_, lean_object* v_00_u03b3_921_, lean_object* v_Pl_922_, lean_object* v_motive_923_, lean_object* v_it_924_, lean_object* v_f_925_, lean_object* v_h__1_926_, lean_object* v_h__2_927_){
_start:
{
lean_object* v_res_928_; 
v_res_928_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instIteratorLoop_match__1_splitter(v_00_u03b1_916_, v_inst_917_, v_inst_918_, v_inst_919_, v_n_920_, v_00_u03b3_921_, v_Pl_922_, v_motive_923_, v_it_924_, v_f_925_, v_h__1_926_, v_h__2_927_);
lean_dec_ref(v_inst_919_);
lean_dec_ref(v_inst_917_);
return v_res_928_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_Monadic_step___redArg(lean_object* v_inst_929_, lean_object* v_it_930_){
_start:
{
if (lean_obj_tag(v_it_930_) == 0)
{
lean_object* v___x_931_; 
lean_dec_ref(v_inst_929_);
v___x_931_ = lean_box(2);
return v___x_931_;
}
else
{
lean_object* v_val_932_; lean_object* v_succ_x3f_933_; lean_object* v___x_935_; uint8_t v_isShared_936_; uint8_t v_isSharedCheck_941_; 
v_val_932_ = lean_ctor_get(v_it_930_, 0);
lean_inc(v_val_932_);
lean_dec_ref_known(v_it_930_, 1);
v_succ_x3f_933_ = lean_ctor_get(v_inst_929_, 0);
v_isSharedCheck_941_ = !lean_is_exclusive(v_inst_929_);
if (v_isSharedCheck_941_ == 0)
{
lean_object* v_unused_942_; 
v_unused_942_ = lean_ctor_get(v_inst_929_, 1);
lean_dec(v_unused_942_);
v___x_935_ = v_inst_929_;
v_isShared_936_ = v_isSharedCheck_941_;
goto v_resetjp_934_;
}
else
{
lean_inc(v_succ_x3f_933_);
lean_dec(v_inst_929_);
v___x_935_ = lean_box(0);
v_isShared_936_ = v_isSharedCheck_941_;
goto v_resetjp_934_;
}
v_resetjp_934_:
{
lean_object* v___x_937_; lean_object* v___x_939_; 
lean_inc(v_val_932_);
v___x_937_ = lean_apply_1(v_succ_x3f_933_, v_val_932_);
if (v_isShared_936_ == 0)
{
lean_ctor_set(v___x_935_, 1, v_val_932_);
lean_ctor_set(v___x_935_, 0, v___x_937_);
v___x_939_ = v___x_935_;
goto v_reusejp_938_;
}
else
{
lean_object* v_reuseFailAlloc_940_; 
v_reuseFailAlloc_940_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_940_, 0, v___x_937_);
lean_ctor_set(v_reuseFailAlloc_940_, 1, v_val_932_);
v___x_939_ = v_reuseFailAlloc_940_;
goto v_reusejp_938_;
}
v_reusejp_938_:
{
return v___x_939_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_Monadic_step(lean_object* v_00_u03b1_943_, lean_object* v_inst_944_, lean_object* v_it_945_){
_start:
{
if (lean_obj_tag(v_it_945_) == 0)
{
lean_object* v___x_946_; 
lean_dec_ref(v_inst_944_);
v___x_946_ = lean_box(2);
return v___x_946_;
}
else
{
lean_object* v_val_947_; lean_object* v_succ_x3f_948_; lean_object* v___x_950_; uint8_t v_isShared_951_; uint8_t v_isSharedCheck_956_; 
v_val_947_ = lean_ctor_get(v_it_945_, 0);
lean_inc(v_val_947_);
lean_dec_ref_known(v_it_945_, 1);
v_succ_x3f_948_ = lean_ctor_get(v_inst_944_, 0);
v_isSharedCheck_956_ = !lean_is_exclusive(v_inst_944_);
if (v_isSharedCheck_956_ == 0)
{
lean_object* v_unused_957_; 
v_unused_957_ = lean_ctor_get(v_inst_944_, 1);
lean_dec(v_unused_957_);
v___x_950_ = v_inst_944_;
v_isShared_951_ = v_isSharedCheck_956_;
goto v_resetjp_949_;
}
else
{
lean_inc(v_succ_x3f_948_);
lean_dec(v_inst_944_);
v___x_950_ = lean_box(0);
v_isShared_951_ = v_isSharedCheck_956_;
goto v_resetjp_949_;
}
v_resetjp_949_:
{
lean_object* v___x_952_; lean_object* v___x_954_; 
lean_inc(v_val_947_);
v___x_952_ = lean_apply_1(v_succ_x3f_948_, v_val_947_);
if (v_isShared_951_ == 0)
{
lean_ctor_set(v___x_950_, 1, v_val_947_);
lean_ctor_set(v___x_950_, 0, v___x_952_);
v___x_954_ = v___x_950_;
goto v_reusejp_953_;
}
else
{
lean_object* v_reuseFailAlloc_955_; 
v_reuseFailAlloc_955_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_955_, 0, v___x_952_);
lean_ctor_set(v_reuseFailAlloc_955_, 1, v_val_947_);
v___x_954_ = v_reuseFailAlloc_955_;
goto v_reusejp_953_;
}
v_reusejp_953_:
{
return v___x_954_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_step___redArg(lean_object* v_inst_958_, lean_object* v_it_959_){
_start:
{
if (lean_obj_tag(v_it_959_) == 0)
{
lean_object* v___x_960_; 
lean_dec_ref(v_inst_958_);
v___x_960_ = lean_box(2);
return v___x_960_;
}
else
{
lean_object* v_val_961_; lean_object* v_succ_x3f_962_; lean_object* v___x_964_; uint8_t v_isShared_965_; uint8_t v_isSharedCheck_970_; 
v_val_961_ = lean_ctor_get(v_it_959_, 0);
lean_inc(v_val_961_);
lean_dec_ref_known(v_it_959_, 1);
v_succ_x3f_962_ = lean_ctor_get(v_inst_958_, 0);
v_isSharedCheck_970_ = !lean_is_exclusive(v_inst_958_);
if (v_isSharedCheck_970_ == 0)
{
lean_object* v_unused_971_; 
v_unused_971_ = lean_ctor_get(v_inst_958_, 1);
lean_dec(v_unused_971_);
v___x_964_ = v_inst_958_;
v_isShared_965_ = v_isSharedCheck_970_;
goto v_resetjp_963_;
}
else
{
lean_inc(v_succ_x3f_962_);
lean_dec(v_inst_958_);
v___x_964_ = lean_box(0);
v_isShared_965_ = v_isSharedCheck_970_;
goto v_resetjp_963_;
}
v_resetjp_963_:
{
lean_object* v___x_966_; lean_object* v___x_968_; 
lean_inc(v_val_961_);
v___x_966_ = lean_apply_1(v_succ_x3f_962_, v_val_961_);
if (v_isShared_965_ == 0)
{
lean_ctor_set(v___x_964_, 1, v_val_961_);
lean_ctor_set(v___x_964_, 0, v___x_966_);
v___x_968_ = v___x_964_;
goto v_reusejp_967_;
}
else
{
lean_object* v_reuseFailAlloc_969_; 
v_reuseFailAlloc_969_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_969_, 0, v___x_966_);
lean_ctor_set(v_reuseFailAlloc_969_, 1, v_val_961_);
v___x_968_ = v_reuseFailAlloc_969_;
goto v_reusejp_967_;
}
v_reusejp_967_:
{
return v___x_968_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_step(lean_object* v_00_u03b1_972_, lean_object* v_inst_973_, lean_object* v_it_974_){
_start:
{
if (lean_obj_tag(v_it_974_) == 0)
{
lean_object* v___x_975_; 
lean_dec_ref(v_inst_973_);
v___x_975_ = lean_box(2);
return v___x_975_;
}
else
{
lean_object* v_val_976_; lean_object* v_succ_x3f_977_; lean_object* v___x_979_; uint8_t v_isShared_980_; uint8_t v_isSharedCheck_985_; 
v_val_976_ = lean_ctor_get(v_it_974_, 0);
lean_inc(v_val_976_);
lean_dec_ref_known(v_it_974_, 1);
v_succ_x3f_977_ = lean_ctor_get(v_inst_973_, 0);
v_isSharedCheck_985_ = !lean_is_exclusive(v_inst_973_);
if (v_isSharedCheck_985_ == 0)
{
lean_object* v_unused_986_; 
v_unused_986_ = lean_ctor_get(v_inst_973_, 1);
lean_dec(v_unused_986_);
v___x_979_ = v_inst_973_;
v_isShared_980_ = v_isSharedCheck_985_;
goto v_resetjp_978_;
}
else
{
lean_inc(v_succ_x3f_977_);
lean_dec(v_inst_973_);
v___x_979_ = lean_box(0);
v_isShared_980_ = v_isSharedCheck_985_;
goto v_resetjp_978_;
}
v_resetjp_978_:
{
lean_object* v___x_981_; lean_object* v___x_983_; 
lean_inc(v_val_976_);
v___x_981_ = lean_apply_1(v_succ_x3f_977_, v_val_976_);
if (v_isShared_980_ == 0)
{
lean_ctor_set(v___x_979_, 1, v_val_976_);
lean_ctor_set(v___x_979_, 0, v___x_981_);
v___x_983_ = v___x_979_;
goto v_reusejp_982_;
}
else
{
lean_object* v_reuseFailAlloc_984_; 
v_reuseFailAlloc_984_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_984_, 0, v___x_981_);
lean_ctor_set(v_reuseFailAlloc_984_, 1, v_val_976_);
v___x_983_ = v_reuseFailAlloc_984_;
goto v_reusejp_982_;
}
v_reusejp_982_:
{
return v___x_983_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_instIteratorIteratorIdOfUpwardEnumerable___redArg___lam__0(lean_object* v_inst_987_, lean_object* v_it_988_){
_start:
{
if (lean_obj_tag(v_it_988_) == 0)
{
lean_object* v___x_989_; 
lean_dec_ref(v_inst_987_);
v___x_989_ = lean_box(2);
return v___x_989_;
}
else
{
lean_object* v_val_990_; lean_object* v_succ_x3f_991_; lean_object* v___x_993_; uint8_t v_isShared_994_; uint8_t v_isSharedCheck_999_; 
v_val_990_ = lean_ctor_get(v_it_988_, 0);
lean_inc(v_val_990_);
lean_dec_ref_known(v_it_988_, 1);
v_succ_x3f_991_ = lean_ctor_get(v_inst_987_, 0);
v_isSharedCheck_999_ = !lean_is_exclusive(v_inst_987_);
if (v_isSharedCheck_999_ == 0)
{
lean_object* v_unused_1000_; 
v_unused_1000_ = lean_ctor_get(v_inst_987_, 1);
lean_dec(v_unused_1000_);
v___x_993_ = v_inst_987_;
v_isShared_994_ = v_isSharedCheck_999_;
goto v_resetjp_992_;
}
else
{
lean_inc(v_succ_x3f_991_);
lean_dec(v_inst_987_);
v___x_993_ = lean_box(0);
v_isShared_994_ = v_isSharedCheck_999_;
goto v_resetjp_992_;
}
v_resetjp_992_:
{
lean_object* v___x_995_; lean_object* v___x_997_; 
lean_inc(v_val_990_);
v___x_995_ = lean_apply_1(v_succ_x3f_991_, v_val_990_);
if (v_isShared_994_ == 0)
{
lean_ctor_set(v___x_993_, 1, v_val_990_);
lean_ctor_set(v___x_993_, 0, v___x_995_);
v___x_997_ = v___x_993_;
goto v_reusejp_996_;
}
else
{
lean_object* v_reuseFailAlloc_998_; 
v_reuseFailAlloc_998_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_998_, 0, v___x_995_);
lean_ctor_set(v_reuseFailAlloc_998_, 1, v_val_990_);
v___x_997_ = v_reuseFailAlloc_998_;
goto v_reusejp_996_;
}
v_reusejp_996_:
{
return v___x_997_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_instIteratorIteratorIdOfUpwardEnumerable___redArg(lean_object* v_inst_1001_){
_start:
{
lean_object* v___f_1002_; 
v___f_1002_ = lean_alloc_closure((void*)(l_Std_Rxi_instIteratorIteratorIdOfUpwardEnumerable___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1002_, 0, v_inst_1001_);
return v___f_1002_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_instIteratorIteratorIdOfUpwardEnumerable(lean_object* v_00_u03b1_1003_, lean_object* v_inst_1004_){
_start:
{
lean_object* v___f_1005_; 
v___f_1005_ = lean_alloc_closure((void*)(l_Std_Rxi_instIteratorIteratorIdOfUpwardEnumerable___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1005_, 0, v_inst_1004_);
return v___f_1005_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instFinitenessRelation___redArg(){
_start:
{
lean_object* v___x_1007_; 
v___x_1007_ = lean_box(0);
return v___x_1007_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instFinitenessRelation___redArg___boxed(lean_object* v___dummy_1008_){
_start:
{
lean_object* v_res_1009_; 
v_res_1009_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instFinitenessRelation___redArg();
return v_res_1009_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instFinitenessRelation(lean_object* v_00_u03b1_1010_, lean_object* v_inst_1011_, lean_object* v_inst_1012_, lean_object* v_inst_1013_){
_start:
{
lean_object* v___x_1014_; 
v___x_1014_ = lean_box(0);
return v___x_1014_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instFinitenessRelation___boxed(lean_object* v_00_u03b1_1015_, lean_object* v_inst_1016_, lean_object* v_inst_1017_, lean_object* v_inst_1018_){
_start:
{
lean_object* v_res_1019_; 
v_res_1019_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instFinitenessRelation(v_00_u03b1_1015_, v_inst_1016_, v_inst_1017_, v_inst_1018_);
lean_dec_ref(v_inst_1016_);
return v_res_1019_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instProductivenessRelation___redArg(){
_start:
{
lean_object* v___x_1021_; 
v___x_1021_ = lean_box(0);
return v___x_1021_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instProductivenessRelation___redArg___boxed(lean_object* v___dummy_1022_){
_start:
{
lean_object* v_res_1023_; 
v_res_1023_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instProductivenessRelation___redArg();
return v_res_1023_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instProductivenessRelation(lean_object* v_00_u03b1_1024_, lean_object* v_inst_1025_, lean_object* v_inst_1026_){
_start:
{
lean_object* v___x_1027_; 
v___x_1027_ = lean_box(0);
return v___x_1027_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instProductivenessRelation___boxed(lean_object* v_00_u03b1_1028_, lean_object* v_inst_1029_, lean_object* v_inst_1030_){
_start:
{
lean_object* v_res_1031_; 
v_res_1031_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instProductivenessRelation(v_00_u03b1_1028_, v_inst_1029_, v_inst_1030_);
lean_dec_ref(v_inst_1029_);
return v_res_1031_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorAccess___redArg___lam__0(lean_object* v_inst_1032_, lean_object* v_it_1033_, lean_object* v_n_1034_){
_start:
{
if (lean_obj_tag(v_it_1033_) == 0)
{
lean_object* v___x_1035_; 
lean_dec(v_n_1034_);
lean_dec_ref(v_inst_1032_);
v___x_1035_ = lean_box(2);
return v___x_1035_;
}
else
{
lean_object* v_succ_x3f_1036_; lean_object* v_succMany_x3f_1037_; lean_object* v___x_1039_; uint8_t v_isShared_1040_; uint8_t v_isSharedCheck_1049_; 
v_succ_x3f_1036_ = lean_ctor_get(v_inst_1032_, 0);
v_succMany_x3f_1037_ = lean_ctor_get(v_inst_1032_, 1);
v_isSharedCheck_1049_ = !lean_is_exclusive(v_inst_1032_);
if (v_isSharedCheck_1049_ == 0)
{
v___x_1039_ = v_inst_1032_;
v_isShared_1040_ = v_isSharedCheck_1049_;
goto v_resetjp_1038_;
}
else
{
lean_inc(v_succMany_x3f_1037_);
lean_inc(v_succ_x3f_1036_);
lean_dec(v_inst_1032_);
v___x_1039_ = lean_box(0);
v_isShared_1040_ = v_isSharedCheck_1049_;
goto v_resetjp_1038_;
}
v_resetjp_1038_:
{
lean_object* v_val_1041_; lean_object* v___x_1042_; 
v_val_1041_ = lean_ctor_get(v_it_1033_, 0);
lean_inc(v_val_1041_);
lean_dec_ref_known(v_it_1033_, 1);
v___x_1042_ = lean_apply_2(v_succMany_x3f_1037_, v_n_1034_, v_val_1041_);
if (lean_obj_tag(v___x_1042_) == 0)
{
lean_object* v___x_1043_; 
lean_del_object(v___x_1039_);
lean_dec_ref(v_succ_x3f_1036_);
v___x_1043_ = lean_box(2);
return v___x_1043_;
}
else
{
lean_object* v_val_1044_; lean_object* v___x_1045_; lean_object* v___x_1047_; 
v_val_1044_ = lean_ctor_get(v___x_1042_, 0);
lean_inc_n(v_val_1044_, 2);
lean_dec_ref_known(v___x_1042_, 1);
v___x_1045_ = lean_apply_1(v_succ_x3f_1036_, v_val_1044_);
if (v_isShared_1040_ == 0)
{
lean_ctor_set(v___x_1039_, 1, v_val_1044_);
lean_ctor_set(v___x_1039_, 0, v___x_1045_);
v___x_1047_ = v___x_1039_;
goto v_reusejp_1046_;
}
else
{
lean_object* v_reuseFailAlloc_1048_; 
v_reuseFailAlloc_1048_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1048_, 0, v___x_1045_);
lean_ctor_set(v_reuseFailAlloc_1048_, 1, v_val_1044_);
v___x_1047_ = v_reuseFailAlloc_1048_;
goto v_reusejp_1046_;
}
v_reusejp_1046_:
{
return v___x_1047_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorAccess___redArg(lean_object* v_inst_1050_){
_start:
{
lean_object* v___f_1051_; 
v___f_1051_ = lean_alloc_closure((void*)(l_Std_Rxi_Iterator_instIteratorAccess___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1051_, 0, v_inst_1050_);
return v___f_1051_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorAccess(lean_object* v_00_u03b1_1052_, lean_object* v_inst_1053_, lean_object* v_inst_1054_){
_start:
{
lean_object* v___f_1055_; 
v___f_1055_ = lean_alloc_closure((void*)(l_Std_Rxi_Iterator_instIteratorAccess___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1055_, 0, v_inst_1053_);
return v___f_1055_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorLoop_loop___redArg___lam__1(lean_object* v_toPure_1056_, lean_object* v_inst_1057_, lean_object* v_f_1058_, lean_object* v_toBind_1059_, lean_object* v_next_1060_, lean_object* v_acc_1061_, lean_object* v_h_1062_, lean_object* v_G_1063_){
_start:
{
lean_object* v___f_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; 
lean_inc(v_next_1060_);
v___f_1064_ = lean_alloc_closure((void*)(l_Std_Rxc_Iterator_instIteratorLoop_loop___redArg___lam__0), 5, 4);
lean_closure_set(v___f_1064_, 0, v_toPure_1056_);
lean_closure_set(v___f_1064_, 1, v_inst_1057_);
lean_closure_set(v___f_1064_, 2, v_next_1060_);
lean_closure_set(v___f_1064_, 3, v_G_1063_);
v___x_1065_ = lean_apply_3(v_f_1058_, v_next_1060_, lean_box(0), v_acc_1061_);
v___x_1066_ = lean_apply_4(v_toBind_1059_, lean_box(0), lean_box(0), v___x_1065_, v___f_1064_);
return v___x_1066_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorLoop_loop___redArg(lean_object* v_inst_1067_, lean_object* v_inst_1068_, lean_object* v_acc_1069_, lean_object* v_next_1070_, lean_object* v_f_1071_){
_start:
{
lean_object* v_toApplicative_1072_; lean_object* v_toBind_1073_; lean_object* v_toPure_1074_; lean_object* v___f_1075_; lean_object* v___x_1076_; 
v_toApplicative_1072_ = lean_ctor_get(v_inst_1068_, 0);
lean_inc_ref(v_toApplicative_1072_);
v_toBind_1073_ = lean_ctor_get(v_inst_1068_, 1);
lean_inc(v_toBind_1073_);
lean_dec_ref(v_inst_1068_);
v_toPure_1074_ = lean_ctor_get(v_toApplicative_1072_, 1);
lean_inc(v_toPure_1074_);
lean_dec_ref(v_toApplicative_1072_);
v___f_1075_ = lean_alloc_closure((void*)(l_Std_Rxi_Iterator_instIteratorLoop_loop___redArg___lam__1), 8, 4);
lean_closure_set(v___f_1075_, 0, v_toPure_1074_);
lean_closure_set(v___f_1075_, 1, v_inst_1067_);
lean_closure_set(v___f_1075_, 2, v_f_1071_);
lean_closure_set(v___f_1075_, 3, v_toBind_1073_);
v___x_1076_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_1075_, v_next_1070_, v_acc_1069_, lean_box(0));
return v___x_1076_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorLoop_loop(lean_object* v_00_u03b1_1077_, lean_object* v_inst_1078_, lean_object* v_inst_1079_, lean_object* v_n_1080_, lean_object* v_inst_1081_, lean_object* v_00_u03b3_1082_, lean_object* v_Pl_1083_, lean_object* v_LargeEnough_1084_, lean_object* v_hl_1085_, lean_object* v_acc_1086_, lean_object* v_next_1087_, lean_object* v_h_1088_, lean_object* v_f_1089_){
_start:
{
lean_object* v_toApplicative_1090_; lean_object* v_toBind_1091_; lean_object* v_toPure_1092_; lean_object* v___f_1093_; lean_object* v___x_1094_; 
v_toApplicative_1090_ = lean_ctor_get(v_inst_1081_, 0);
lean_inc_ref(v_toApplicative_1090_);
v_toBind_1091_ = lean_ctor_get(v_inst_1081_, 1);
lean_inc(v_toBind_1091_);
lean_dec_ref(v_inst_1081_);
v_toPure_1092_ = lean_ctor_get(v_toApplicative_1090_, 1);
lean_inc(v_toPure_1092_);
lean_dec_ref(v_toApplicative_1090_);
v___f_1093_ = lean_alloc_closure((void*)(l_Std_Rxi_Iterator_instIteratorLoop_loop___redArg___lam__1), 8, 4);
lean_closure_set(v___f_1093_, 0, v_toPure_1092_);
lean_closure_set(v___f_1093_, 1, v_inst_1078_);
lean_closure_set(v___f_1093_, 2, v_f_1089_);
lean_closure_set(v___f_1093_, 3, v_toBind_1091_);
v___x_1094_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_1093_, v_next_1087_, v_acc_1086_, lean_box(0));
return v___x_1094_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorLoop___redArg___lam__2(lean_object* v_toPure_1095_, lean_object* v_inst_1096_, lean_object* v_toBind_1097_, lean_object* v_x_1098_, lean_object* v_00_u03b3_1099_, lean_object* v_Pl_1100_, lean_object* v_it_1101_, lean_object* v_init_1102_, lean_object* v_f_1103_){
_start:
{
if (lean_obj_tag(v_it_1101_) == 0)
{
lean_object* v___x_1104_; 
lean_dec(v_f_1103_);
lean_dec(v_toBind_1097_);
lean_dec_ref(v_inst_1096_);
v___x_1104_ = lean_apply_2(v_toPure_1095_, lean_box(0), v_init_1102_);
return v___x_1104_;
}
else
{
lean_object* v_val_1105_; lean_object* v___f_1106_; lean_object* v___x_1107_; 
v_val_1105_ = lean_ctor_get(v_it_1101_, 0);
lean_inc(v_val_1105_);
lean_dec_ref_known(v_it_1101_, 1);
v___f_1106_ = lean_alloc_closure((void*)(l_Std_Rxi_Iterator_instIteratorLoop_loop___redArg___lam__1), 8, 4);
lean_closure_set(v___f_1106_, 0, v_toPure_1095_);
lean_closure_set(v___f_1106_, 1, v_inst_1096_);
lean_closure_set(v___f_1106_, 2, v_f_1103_);
lean_closure_set(v___f_1106_, 3, v_toBind_1097_);
v___x_1107_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_1106_, v_val_1105_, v_init_1102_, lean_box(0));
return v___x_1107_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorLoop___redArg___lam__2___boxed(lean_object* v_toPure_1108_, lean_object* v_inst_1109_, lean_object* v_toBind_1110_, lean_object* v_x_1111_, lean_object* v_00_u03b3_1112_, lean_object* v_Pl_1113_, lean_object* v_it_1114_, lean_object* v_init_1115_, lean_object* v_f_1116_){
_start:
{
lean_object* v_res_1117_; 
v_res_1117_ = l_Std_Rxi_Iterator_instIteratorLoop___redArg___lam__2(v_toPure_1108_, v_inst_1109_, v_toBind_1110_, v_x_1111_, v_00_u03b3_1112_, v_Pl_1113_, v_it_1114_, v_init_1115_, v_f_1116_);
lean_dec(v_x_1111_);
return v_res_1117_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorLoop___redArg(lean_object* v_inst_1118_, lean_object* v_inst_1119_){
_start:
{
lean_object* v_toApplicative_1120_; lean_object* v_toBind_1121_; lean_object* v_toPure_1122_; lean_object* v___f_1123_; 
v_toApplicative_1120_ = lean_ctor_get(v_inst_1119_, 0);
lean_inc_ref(v_toApplicative_1120_);
v_toBind_1121_ = lean_ctor_get(v_inst_1119_, 1);
lean_inc(v_toBind_1121_);
lean_dec_ref(v_inst_1119_);
v_toPure_1122_ = lean_ctor_get(v_toApplicative_1120_, 1);
lean_inc(v_toPure_1122_);
lean_dec_ref(v_toApplicative_1120_);
v___f_1123_ = lean_alloc_closure((void*)(l_Std_Rxi_Iterator_instIteratorLoop___redArg___lam__2___boxed), 9, 3);
lean_closure_set(v___f_1123_, 0, v_toPure_1122_);
lean_closure_set(v___f_1123_, 1, v_inst_1118_);
lean_closure_set(v___f_1123_, 2, v_toBind_1121_);
return v___f_1123_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorLoop(lean_object* v_00_u03b1_1124_, lean_object* v_inst_1125_, lean_object* v_inst_1126_, lean_object* v_n_1127_, lean_object* v_inst_1128_){
_start:
{
lean_object* v_toApplicative_1129_; lean_object* v_toBind_1130_; lean_object* v_toPure_1131_; lean_object* v___f_1132_; 
v_toApplicative_1129_ = lean_ctor_get(v_inst_1128_, 0);
lean_inc_ref(v_toApplicative_1129_);
v_toBind_1130_ = lean_ctor_get(v_inst_1128_, 1);
lean_inc(v_toBind_1130_);
lean_dec_ref(v_inst_1128_);
v_toPure_1131_ = lean_ctor_get(v_toApplicative_1129_, 1);
lean_inc(v_toPure_1131_);
lean_dec_ref(v_toApplicative_1129_);
v___f_1132_ = lean_alloc_closure((void*)(l_Std_Rxi_Iterator_instIteratorLoop___redArg___lam__2___boxed), 9, 3);
lean_closure_set(v___f_1132_, 0, v_toPure_1131_);
lean_closure_set(v___f_1132_, 1, v_inst_1125_);
lean_closure_set(v___f_1132_, 2, v_toBind_1130_);
return v___f_1132_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instIteratorLoop_match__1_splitter___redArg(lean_object* v_it_1133_, lean_object* v_f_1134_, lean_object* v_h__1_1135_, lean_object* v_h__2_1136_){
_start:
{
if (lean_obj_tag(v_it_1133_) == 0)
{
lean_object* v___x_1137_; 
lean_dec(v_h__1_1135_);
v___x_1137_ = lean_apply_1(v_h__2_1136_, v_f_1134_);
return v___x_1137_;
}
else
{
lean_object* v_val_1138_; lean_object* v___x_1139_; 
lean_dec(v_h__2_1136_);
v_val_1138_ = lean_ctor_get(v_it_1133_, 0);
lean_inc(v_val_1138_);
lean_dec_ref_known(v_it_1133_, 1);
v___x_1139_ = lean_apply_2(v_h__1_1135_, v_val_1138_, v_f_1134_);
return v___x_1139_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instIteratorLoop_match__1_splitter(lean_object* v_00_u03b1_1140_, lean_object* v_inst_1141_, lean_object* v_n_1142_, lean_object* v_00_u03b3_1143_, lean_object* v_Pl_1144_, lean_object* v_motive_1145_, lean_object* v_it_1146_, lean_object* v_f_1147_, lean_object* v_h__1_1148_, lean_object* v_h__2_1149_){
_start:
{
if (lean_obj_tag(v_it_1146_) == 0)
{
lean_object* v___x_1150_; 
lean_dec(v_h__1_1148_);
v___x_1150_ = lean_apply_1(v_h__2_1149_, v_f_1147_);
return v___x_1150_;
}
else
{
lean_object* v_val_1151_; lean_object* v___x_1152_; 
lean_dec(v_h__2_1149_);
v_val_1151_ = lean_ctor_get(v_it_1146_, 0);
lean_inc(v_val_1151_);
lean_dec_ref_known(v_it_1146_, 1);
v___x_1152_ = lean_apply_2(v_h__1_1148_, v_val_1151_, v_f_1147_);
return v___x_1152_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instIteratorLoop_match__1_splitter___boxed(lean_object* v_00_u03b1_1153_, lean_object* v_inst_1154_, lean_object* v_n_1155_, lean_object* v_00_u03b3_1156_, lean_object* v_Pl_1157_, lean_object* v_motive_1158_, lean_object* v_it_1159_, lean_object* v_f_1160_, lean_object* v_h__1_1161_, lean_object* v_h__2_1162_){
_start:
{
lean_object* v_res_1163_; 
v_res_1163_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instIteratorLoop_match__1_splitter(v_00_u03b1_1153_, v_inst_1154_, v_n_1155_, v_00_u03b3_1156_, v_Pl_1157_, v_motive_1158_, v_it_1159_, v_f_1160_, v_h__1_1161_, v_h__2_1162_);
lean_dec_ref(v_inst_1154_);
return v_res_1163_;
}
}
lean_object* runtime_initialize_Init_Data_Iterators_Lemmas_Consumers_Monadic_Loop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_PRange(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Consumers_Monadic_Access(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Consumers_Monadic_Loop(uint8_t builtin);
lean_object* runtime_initialize_Init_ByCases(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Bool(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Sublist(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Option_Lemmas(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Range_Polymorphic_RangeIterator(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Iterators_Lemmas_Consumers_Monadic_Loop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_PRange(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers_Monadic_Access(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers_Monadic_Loop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Sublist(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Option_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Range_Polymorphic_RangeIterator(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Iterators_Lemmas_Consumers_Monadic_Loop(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_PRange(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Consumers_Monadic_Access(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Consumers_Monadic_Loop(uint8_t builtin);
lean_object* initialize_Init_ByCases(uint8_t builtin);
lean_object* initialize_Init_Data_Bool(uint8_t builtin);
lean_object* initialize_Init_Data_List_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_List_Sublist(uint8_t builtin);
lean_object* initialize_Init_Data_Option_Lemmas(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Range_Polymorphic_RangeIterator(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Iterators_Lemmas_Consumers_Monadic_Loop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_PRange(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Consumers_Monadic_Access(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Consumers_Monadic_Loop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Sublist(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Option_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_RangeIterator(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Range_Polymorphic_RangeIterator(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Range_Polymorphic_RangeIterator(builtin);
}
#ifdef __cplusplus
}
#endif
