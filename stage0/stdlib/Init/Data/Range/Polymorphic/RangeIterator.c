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
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instFinitenessRelation___redArg();
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instFinitenessRelation___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instFinitenessRelation(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instFinitenessRelation___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instProductivenessRelation___redArg();
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instProductivenessRelation___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instProductivenessRelation(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instProductivenessRelation___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instFinitenessRelation___redArg(){
_start:
{
lean_object* v___x_154_; 
v___x_154_ = lean_box(0);
return v___x_154_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instFinitenessRelation___redArg___boxed(lean_object* v___dummy_155_){
_start:
{
lean_object* v_res_156_; 
v_res_156_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instFinitenessRelation___redArg();
return v_res_156_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instFinitenessRelation(lean_object* v_00_u03b1_157_, lean_object* v_inst_158_, lean_object* v_inst_159_, lean_object* v_inst_160_, lean_object* v_inst_161_, lean_object* v_inst_162_){
_start:
{
lean_object* v___x_163_; 
v___x_163_ = lean_box(0);
return v___x_163_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instFinitenessRelation___boxed(lean_object* v_00_u03b1_164_, lean_object* v_inst_165_, lean_object* v_inst_166_, lean_object* v_inst_167_, lean_object* v_inst_168_, lean_object* v_inst_169_){
_start:
{
lean_object* v_res_170_; 
v_res_170_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instFinitenessRelation(v_00_u03b1_164_, v_inst_165_, v_inst_166_, v_inst_167_, v_inst_168_, v_inst_169_);
lean_dec_ref(v_inst_167_);
lean_dec_ref(v_inst_165_);
return v_res_170_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instProductivenessRelation___redArg(){
_start:
{
lean_object* v___x_172_; 
v___x_172_ = lean_box(0);
return v___x_172_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instProductivenessRelation___redArg___boxed(lean_object* v___dummy_173_){
_start:
{
lean_object* v_res_174_; 
v_res_174_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instProductivenessRelation___redArg();
return v_res_174_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instProductivenessRelation(lean_object* v_00_u03b1_175_, lean_object* v_inst_176_, lean_object* v_inst_177_, lean_object* v_inst_178_, lean_object* v_inst_179_){
_start:
{
lean_object* v___x_180_; 
v___x_180_ = lean_box(0);
return v___x_180_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instProductivenessRelation___boxed(lean_object* v_00_u03b1_181_, lean_object* v_inst_182_, lean_object* v_inst_183_, lean_object* v_inst_184_, lean_object* v_inst_185_){
_start:
{
lean_object* v_res_186_; 
v_res_186_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxc_Iterator_instProductivenessRelation(v_00_u03b1_181_, v_inst_182_, v_inst_183_, v_inst_184_, v_inst_185_);
lean_dec_ref(v_inst_184_);
lean_dec_ref(v_inst_182_);
return v_res_186_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorAccess___redArg___lam__0(lean_object* v_inst_187_, lean_object* v_inst_188_, lean_object* v_it_189_, lean_object* v_n_190_){
_start:
{
lean_object* v_next_191_; 
v_next_191_ = lean_ctor_get(v_it_189_, 0);
lean_inc(v_next_191_);
if (lean_obj_tag(v_next_191_) == 0)
{
lean_object* v___x_192_; 
lean_dec(v_n_190_);
lean_dec_ref(v_it_189_);
lean_dec_ref(v_inst_188_);
lean_dec_ref(v_inst_187_);
v___x_192_ = lean_box(2);
return v___x_192_;
}
else
{
lean_object* v_upperBound_193_; lean_object* v___x_195_; uint8_t v_isShared_196_; uint8_t v_isSharedCheck_217_; 
v_upperBound_193_ = lean_ctor_get(v_it_189_, 1);
v_isSharedCheck_217_ = !lean_is_exclusive(v_it_189_);
if (v_isSharedCheck_217_ == 0)
{
lean_object* v_unused_218_; 
v_unused_218_ = lean_ctor_get(v_it_189_, 0);
lean_dec(v_unused_218_);
v___x_195_ = v_it_189_;
v_isShared_196_ = v_isSharedCheck_217_;
goto v_resetjp_194_;
}
else
{
lean_inc(v_upperBound_193_);
lean_dec(v_it_189_);
v___x_195_ = lean_box(0);
v_isShared_196_ = v_isSharedCheck_217_;
goto v_resetjp_194_;
}
v_resetjp_194_:
{
lean_object* v_succ_x3f_197_; lean_object* v_succMany_x3f_198_; lean_object* v___x_200_; uint8_t v_isShared_201_; uint8_t v_isSharedCheck_216_; 
v_succ_x3f_197_ = lean_ctor_get(v_inst_187_, 0);
v_succMany_x3f_198_ = lean_ctor_get(v_inst_187_, 1);
v_isSharedCheck_216_ = !lean_is_exclusive(v_inst_187_);
if (v_isSharedCheck_216_ == 0)
{
v___x_200_ = v_inst_187_;
v_isShared_201_ = v_isSharedCheck_216_;
goto v_resetjp_199_;
}
else
{
lean_inc(v_succMany_x3f_198_);
lean_inc(v_succ_x3f_197_);
lean_dec(v_inst_187_);
v___x_200_ = lean_box(0);
v_isShared_201_ = v_isSharedCheck_216_;
goto v_resetjp_199_;
}
v_resetjp_199_:
{
lean_object* v_val_202_; lean_object* v___x_203_; 
v_val_202_ = lean_ctor_get(v_next_191_, 0);
lean_inc(v_val_202_);
lean_dec_ref_known(v_next_191_, 1);
v___x_203_ = lean_apply_2(v_succMany_x3f_198_, v_n_190_, v_val_202_);
if (lean_obj_tag(v___x_203_) == 0)
{
lean_object* v___x_204_; 
lean_del_object(v___x_200_);
lean_dec_ref(v_succ_x3f_197_);
lean_del_object(v___x_195_);
lean_dec(v_upperBound_193_);
lean_dec_ref(v_inst_188_);
v___x_204_ = lean_box(2);
return v___x_204_;
}
else
{
lean_object* v_val_205_; lean_object* v___x_206_; uint8_t v___x_207_; 
v_val_205_ = lean_ctor_get(v___x_203_, 0);
lean_inc_n(v_val_205_, 2);
lean_dec_ref_known(v___x_203_, 1);
lean_inc(v_upperBound_193_);
v___x_206_ = lean_apply_2(v_inst_188_, v_val_205_, v_upperBound_193_);
v___x_207_ = lean_unbox(v___x_206_);
if (v___x_207_ == 0)
{
lean_object* v___x_208_; 
lean_dec(v_val_205_);
lean_del_object(v___x_200_);
lean_dec_ref(v_succ_x3f_197_);
lean_del_object(v___x_195_);
lean_dec(v_upperBound_193_);
v___x_208_ = lean_box(2);
return v___x_208_;
}
else
{
lean_object* v___x_209_; lean_object* v___x_211_; 
lean_inc(v_val_205_);
v___x_209_ = lean_apply_1(v_succ_x3f_197_, v_val_205_);
if (v_isShared_196_ == 0)
{
lean_ctor_set(v___x_195_, 0, v___x_209_);
v___x_211_ = v___x_195_;
goto v_reusejp_210_;
}
else
{
lean_object* v_reuseFailAlloc_215_; 
v_reuseFailAlloc_215_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_215_, 0, v___x_209_);
lean_ctor_set(v_reuseFailAlloc_215_, 1, v_upperBound_193_);
v___x_211_ = v_reuseFailAlloc_215_;
goto v_reusejp_210_;
}
v_reusejp_210_:
{
lean_object* v___x_213_; 
if (v_isShared_201_ == 0)
{
lean_ctor_set(v___x_200_, 1, v_val_205_);
lean_ctor_set(v___x_200_, 0, v___x_211_);
v___x_213_ = v___x_200_;
goto v_reusejp_212_;
}
else
{
lean_object* v_reuseFailAlloc_214_; 
v_reuseFailAlloc_214_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_214_, 0, v___x_211_);
lean_ctor_set(v_reuseFailAlloc_214_, 1, v_val_205_);
v___x_213_ = v_reuseFailAlloc_214_;
goto v_reusejp_212_;
}
v_reusejp_212_:
{
return v___x_213_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorAccess___redArg(lean_object* v_inst_219_, lean_object* v_inst_220_){
_start:
{
lean_object* v___f_221_; 
v___f_221_ = lean_alloc_closure((void*)(l_Std_Rxc_Iterator_instIteratorAccess___redArg___lam__0), 4, 2);
lean_closure_set(v___f_221_, 0, v_inst_219_);
lean_closure_set(v___f_221_, 1, v_inst_220_);
return v___f_221_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorAccess(lean_object* v_00_u03b1_222_, lean_object* v_inst_223_, lean_object* v_inst_224_, lean_object* v_inst_225_, lean_object* v_inst_226_, lean_object* v_inst_227_){
_start:
{
lean_object* v___f_228_; 
v___f_228_ = lean_alloc_closure((void*)(l_Std_Rxc_Iterator_instIteratorAccess___redArg___lam__0), 4, 2);
lean_closure_set(v___f_228_, 0, v_inst_223_);
lean_closure_set(v___f_228_, 1, v_inst_225_);
return v___f_228_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop_loop___redArg___lam__0(lean_object* v_toPure_229_, lean_object* v_inst_230_, lean_object* v_next_231_, lean_object* v_G_232_, lean_object* v_____do__lift_233_){
_start:
{
if (lean_obj_tag(v_____do__lift_233_) == 0)
{
lean_object* v_a_234_; lean_object* v___x_235_; 
lean_dec(v_G_232_);
lean_dec(v_next_231_);
lean_dec_ref(v_inst_230_);
v_a_234_ = lean_ctor_get(v_____do__lift_233_, 0);
lean_inc(v_a_234_);
lean_dec_ref_known(v_____do__lift_233_, 1);
v___x_235_ = lean_apply_2(v_toPure_229_, lean_box(0), v_a_234_);
return v___x_235_;
}
else
{
lean_object* v_a_236_; lean_object* v_succ_x3f_237_; lean_object* v___x_238_; 
v_a_236_ = lean_ctor_get(v_____do__lift_233_, 0);
lean_inc(v_a_236_);
lean_dec_ref_known(v_____do__lift_233_, 1);
v_succ_x3f_237_ = lean_ctor_get(v_inst_230_, 0);
lean_inc_ref(v_succ_x3f_237_);
lean_dec_ref(v_inst_230_);
v___x_238_ = lean_apply_1(v_succ_x3f_237_, v_next_231_);
if (lean_obj_tag(v___x_238_) == 0)
{
lean_object* v___x_239_; 
lean_dec(v_G_232_);
v___x_239_ = lean_apply_2(v_toPure_229_, lean_box(0), v_a_236_);
return v___x_239_;
}
else
{
lean_object* v_val_240_; lean_object* v___x_241_; 
lean_dec(v_toPure_229_);
v_val_240_ = lean_ctor_get(v___x_238_, 0);
lean_inc(v_val_240_);
lean_dec_ref_known(v___x_238_, 1);
v___x_241_ = lean_apply_4(v_G_232_, v_val_240_, v_a_236_, lean_box(0), lean_box(0));
return v___x_241_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop_loop___redArg___lam__1(lean_object* v_inst_242_, lean_object* v_upperBound_243_, lean_object* v_toPure_244_, lean_object* v_inst_245_, lean_object* v_f_246_, lean_object* v_toBind_247_, lean_object* v_next_248_, lean_object* v_acc_249_, lean_object* v_h_250_, lean_object* v_G_251_){
_start:
{
lean_object* v___x_252_; uint8_t v___x_253_; 
lean_inc(v_next_248_);
v___x_252_ = lean_apply_2(v_inst_242_, v_next_248_, v_upperBound_243_);
v___x_253_ = lean_unbox(v___x_252_);
if (v___x_253_ == 0)
{
lean_object* v___x_254_; 
lean_dec(v_G_251_);
lean_dec(v_next_248_);
lean_dec(v_toBind_247_);
lean_dec(v_f_246_);
lean_dec_ref(v_inst_245_);
v___x_254_ = lean_apply_2(v_toPure_244_, lean_box(0), v_acc_249_);
return v___x_254_;
}
else
{
lean_object* v___f_255_; lean_object* v___x_256_; lean_object* v___x_257_; 
lean_inc(v_next_248_);
v___f_255_ = lean_alloc_closure((void*)(l_Std_Rxc_Iterator_instIteratorLoop_loop___redArg___lam__0), 5, 4);
lean_closure_set(v___f_255_, 0, v_toPure_244_);
lean_closure_set(v___f_255_, 1, v_inst_245_);
lean_closure_set(v___f_255_, 2, v_next_248_);
lean_closure_set(v___f_255_, 3, v_G_251_);
v___x_256_ = lean_apply_4(v_f_246_, v_next_248_, lean_box(0), lean_box(0), v_acc_249_);
v___x_257_ = lean_apply_4(v_toBind_247_, lean_box(0), lean_box(0), v___x_256_, v___f_255_);
return v___x_257_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop_loop___redArg(lean_object* v_inst_258_, lean_object* v_inst_259_, lean_object* v_inst_260_, lean_object* v_upperBound_261_, lean_object* v_acc_262_, lean_object* v_next_263_, lean_object* v_f_264_){
_start:
{
lean_object* v_toApplicative_265_; lean_object* v_toBind_266_; lean_object* v_toPure_267_; lean_object* v___f_268_; lean_object* v___x_269_; 
v_toApplicative_265_ = lean_ctor_get(v_inst_260_, 0);
lean_inc_ref(v_toApplicative_265_);
v_toBind_266_ = lean_ctor_get(v_inst_260_, 1);
lean_inc(v_toBind_266_);
lean_dec_ref(v_inst_260_);
v_toPure_267_ = lean_ctor_get(v_toApplicative_265_, 1);
lean_inc(v_toPure_267_);
lean_dec_ref(v_toApplicative_265_);
v___f_268_ = lean_alloc_closure((void*)(l_Std_Rxc_Iterator_instIteratorLoop_loop___redArg___lam__1), 10, 6);
lean_closure_set(v___f_268_, 0, v_inst_259_);
lean_closure_set(v___f_268_, 1, v_upperBound_261_);
lean_closure_set(v___f_268_, 2, v_toPure_267_);
lean_closure_set(v___f_268_, 3, v_inst_258_);
lean_closure_set(v___f_268_, 4, v_f_264_);
lean_closure_set(v___f_268_, 5, v_toBind_266_);
v___x_269_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_268_, v_next_263_, v_acc_262_, lean_box(0));
return v___x_269_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop_loop(lean_object* v_00_u03b1_270_, lean_object* v_inst_271_, lean_object* v_inst_272_, lean_object* v_inst_273_, lean_object* v_inst_274_, lean_object* v_inst_275_, lean_object* v_n_276_, lean_object* v_inst_277_, lean_object* v_00_u03b3_278_, lean_object* v_Pl_279_, lean_object* v_LargeEnough_280_, lean_object* v_hl_281_, lean_object* v_upperBound_282_, lean_object* v_acc_283_, lean_object* v_next_284_, lean_object* v_h_285_, lean_object* v_f_286_){
_start:
{
lean_object* v_toApplicative_287_; lean_object* v_toBind_288_; lean_object* v_toPure_289_; lean_object* v___f_290_; lean_object* v___x_291_; 
v_toApplicative_287_ = lean_ctor_get(v_inst_277_, 0);
lean_inc_ref(v_toApplicative_287_);
v_toBind_288_ = lean_ctor_get(v_inst_277_, 1);
lean_inc(v_toBind_288_);
lean_dec_ref(v_inst_277_);
v_toPure_289_ = lean_ctor_get(v_toApplicative_287_, 1);
lean_inc(v_toPure_289_);
lean_dec_ref(v_toApplicative_287_);
v___f_290_ = lean_alloc_closure((void*)(l_Std_Rxc_Iterator_instIteratorLoop_loop___redArg___lam__1), 10, 6);
lean_closure_set(v___f_290_, 0, v_inst_273_);
lean_closure_set(v___f_290_, 1, v_upperBound_282_);
lean_closure_set(v___f_290_, 2, v_toPure_289_);
lean_closure_set(v___f_290_, 3, v_inst_271_);
lean_closure_set(v___f_290_, 4, v_f_286_);
lean_closure_set(v___f_290_, 5, v_toBind_288_);
v___x_291_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_290_, v_next_284_, v_acc_283_, lean_box(0));
return v___x_291_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop_loop___boxed(lean_object** _args){
lean_object* v_00_u03b1_292_ = _args[0];
lean_object* v_inst_293_ = _args[1];
lean_object* v_inst_294_ = _args[2];
lean_object* v_inst_295_ = _args[3];
lean_object* v_inst_296_ = _args[4];
lean_object* v_inst_297_ = _args[5];
lean_object* v_n_298_ = _args[6];
lean_object* v_inst_299_ = _args[7];
lean_object* v_00_u03b3_300_ = _args[8];
lean_object* v_Pl_301_ = _args[9];
lean_object* v_LargeEnough_302_ = _args[10];
lean_object* v_hl_303_ = _args[11];
lean_object* v_upperBound_304_ = _args[12];
lean_object* v_acc_305_ = _args[13];
lean_object* v_next_306_ = _args[14];
lean_object* v_h_307_ = _args[15];
lean_object* v_f_308_ = _args[16];
_start:
{
lean_object* v_res_309_; 
v_res_309_ = l_Std_Rxc_Iterator_instIteratorLoop_loop(v_00_u03b1_292_, v_inst_293_, v_inst_294_, v_inst_295_, v_inst_296_, v_inst_297_, v_n_298_, v_inst_299_, v_00_u03b3_300_, v_Pl_301_, v_LargeEnough_302_, v_hl_303_, v_upperBound_304_, v_acc_305_, v_next_306_, v_h_307_, v_f_308_);
return v_res_309_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop___redArg___lam__1(lean_object* v_inst_310_, lean_object* v_upperBound_311_, lean_object* v_toPure_312_, lean_object* v_inst_313_, lean_object* v_f_314_, lean_object* v_toBind_315_, lean_object* v_next_316_, lean_object* v_acc_317_, lean_object* v_h_318_, lean_object* v_G_319_){
_start:
{
lean_object* v___x_320_; uint8_t v___x_321_; 
lean_inc(v_next_316_);
v___x_320_ = lean_apply_2(v_inst_310_, v_next_316_, v_upperBound_311_);
v___x_321_ = lean_unbox(v___x_320_);
if (v___x_321_ == 0)
{
lean_object* v___x_322_; 
lean_dec(v_G_319_);
lean_dec(v_next_316_);
lean_dec(v_toBind_315_);
lean_dec(v_f_314_);
lean_dec_ref(v_inst_313_);
v___x_322_ = lean_apply_2(v_toPure_312_, lean_box(0), v_acc_317_);
return v___x_322_;
}
else
{
lean_object* v___f_323_; lean_object* v___x_324_; lean_object* v___x_325_; 
lean_inc(v_next_316_);
v___f_323_ = lean_alloc_closure((void*)(l_Std_Rxc_Iterator_instIteratorLoop_loop___redArg___lam__0), 5, 4);
lean_closure_set(v___f_323_, 0, v_toPure_312_);
lean_closure_set(v___f_323_, 1, v_inst_313_);
lean_closure_set(v___f_323_, 2, v_next_316_);
lean_closure_set(v___f_323_, 3, v_G_319_);
v___x_324_ = lean_apply_3(v_f_314_, v_next_316_, lean_box(0), v_acc_317_);
v___x_325_ = lean_apply_4(v_toBind_315_, lean_box(0), lean_box(0), v___x_324_, v___f_323_);
return v___x_325_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop___redArg___lam__0(lean_object* v_toPure_326_, lean_object* v_inst_327_, lean_object* v_inst_328_, lean_object* v_toBind_329_, lean_object* v_x_330_, lean_object* v_00_u03b3_331_, lean_object* v_Pl_332_, lean_object* v_it_333_, lean_object* v_init_334_, lean_object* v_f_335_){
_start:
{
lean_object* v_next_336_; 
v_next_336_ = lean_ctor_get(v_it_333_, 0);
lean_inc(v_next_336_);
if (lean_obj_tag(v_next_336_) == 0)
{
lean_object* v___x_337_; 
lean_dec(v_f_335_);
lean_dec_ref(v_it_333_);
lean_dec(v_toBind_329_);
lean_dec_ref(v_inst_328_);
lean_dec_ref(v_inst_327_);
v___x_337_ = lean_apply_2(v_toPure_326_, lean_box(0), v_init_334_);
return v___x_337_;
}
else
{
lean_object* v_upperBound_338_; lean_object* v_val_339_; lean_object* v___f_340_; lean_object* v___x_341_; 
v_upperBound_338_ = lean_ctor_get(v_it_333_, 1);
lean_inc(v_upperBound_338_);
lean_dec_ref(v_it_333_);
v_val_339_ = lean_ctor_get(v_next_336_, 0);
lean_inc(v_val_339_);
lean_dec_ref_known(v_next_336_, 1);
v___f_340_ = lean_alloc_closure((void*)(l_Std_Rxc_Iterator_instIteratorLoop___redArg___lam__1), 10, 6);
lean_closure_set(v___f_340_, 0, v_inst_327_);
lean_closure_set(v___f_340_, 1, v_upperBound_338_);
lean_closure_set(v___f_340_, 2, v_toPure_326_);
lean_closure_set(v___f_340_, 3, v_inst_328_);
lean_closure_set(v___f_340_, 4, v_f_335_);
lean_closure_set(v___f_340_, 5, v_toBind_329_);
v___x_341_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_340_, v_val_339_, v_init_334_, lean_box(0));
return v___x_341_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop___redArg___lam__0___boxed(lean_object* v_toPure_342_, lean_object* v_inst_343_, lean_object* v_inst_344_, lean_object* v_toBind_345_, lean_object* v_x_346_, lean_object* v_00_u03b3_347_, lean_object* v_Pl_348_, lean_object* v_it_349_, lean_object* v_init_350_, lean_object* v_f_351_){
_start:
{
lean_object* v_res_352_; 
v_res_352_ = l_Std_Rxc_Iterator_instIteratorLoop___redArg___lam__0(v_toPure_342_, v_inst_343_, v_inst_344_, v_toBind_345_, v_x_346_, v_00_u03b3_347_, v_Pl_348_, v_it_349_, v_init_350_, v_f_351_);
lean_dec(v_x_346_);
return v_res_352_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop___redArg(lean_object* v_inst_353_, lean_object* v_inst_354_, lean_object* v_inst_355_){
_start:
{
lean_object* v_toApplicative_356_; lean_object* v_toBind_357_; lean_object* v_toPure_358_; lean_object* v___f_359_; 
v_toApplicative_356_ = lean_ctor_get(v_inst_355_, 0);
lean_inc_ref(v_toApplicative_356_);
v_toBind_357_ = lean_ctor_get(v_inst_355_, 1);
lean_inc(v_toBind_357_);
lean_dec_ref(v_inst_355_);
v_toPure_358_ = lean_ctor_get(v_toApplicative_356_, 1);
lean_inc(v_toPure_358_);
lean_dec_ref(v_toApplicative_356_);
v___f_359_ = lean_alloc_closure((void*)(l_Std_Rxc_Iterator_instIteratorLoop___redArg___lam__0___boxed), 10, 4);
lean_closure_set(v___f_359_, 0, v_toPure_358_);
lean_closure_set(v___f_359_, 1, v_inst_354_);
lean_closure_set(v___f_359_, 2, v_inst_353_);
lean_closure_set(v___f_359_, 3, v_toBind_357_);
return v___f_359_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxc_Iterator_instIteratorLoop(lean_object* v_00_u03b1_360_, lean_object* v_inst_361_, lean_object* v_inst_362_, lean_object* v_inst_363_, lean_object* v_inst_364_, lean_object* v_inst_365_, lean_object* v_n_366_, lean_object* v_inst_367_){
_start:
{
lean_object* v_toApplicative_368_; lean_object* v_toBind_369_; lean_object* v_toPure_370_; lean_object* v___f_371_; 
v_toApplicative_368_ = lean_ctor_get(v_inst_367_, 0);
lean_inc_ref(v_toApplicative_368_);
v_toBind_369_ = lean_ctor_get(v_inst_367_, 1);
lean_inc(v_toBind_369_);
lean_dec_ref(v_inst_367_);
v_toPure_370_ = lean_ctor_get(v_toApplicative_368_, 1);
lean_inc(v_toPure_370_);
lean_dec_ref(v_toApplicative_368_);
v___f_371_ = lean_alloc_closure((void*)(l_Std_Rxc_Iterator_instIteratorLoop___redArg___lam__0___boxed), 10, 4);
lean_closure_set(v___f_371_, 0, v_toPure_370_);
lean_closure_set(v___f_371_, 1, v_inst_363_);
lean_closure_set(v___f_371_, 2, v_inst_361_);
lean_closure_set(v___f_371_, 3, v_toBind_369_);
return v___f_371_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_Monadic_step___redArg(lean_object* v_inst_372_, lean_object* v_inst_373_, lean_object* v_it_374_){
_start:
{
lean_object* v_next_375_; 
v_next_375_ = lean_ctor_get(v_it_374_, 0);
lean_inc(v_next_375_);
if (lean_obj_tag(v_next_375_) == 0)
{
lean_object* v___x_376_; 
lean_dec_ref(v_it_374_);
lean_dec_ref(v_inst_373_);
lean_dec_ref(v_inst_372_);
v___x_376_ = lean_box(2);
return v___x_376_;
}
else
{
lean_object* v_upperBound_377_; lean_object* v___x_379_; uint8_t v_isShared_380_; uint8_t v_isSharedCheck_398_; 
v_upperBound_377_ = lean_ctor_get(v_it_374_, 1);
v_isSharedCheck_398_ = !lean_is_exclusive(v_it_374_);
if (v_isSharedCheck_398_ == 0)
{
lean_object* v_unused_399_; 
v_unused_399_ = lean_ctor_get(v_it_374_, 0);
lean_dec(v_unused_399_);
v___x_379_ = v_it_374_;
v_isShared_380_ = v_isSharedCheck_398_;
goto v_resetjp_378_;
}
else
{
lean_inc(v_upperBound_377_);
lean_dec(v_it_374_);
v___x_379_ = lean_box(0);
v_isShared_380_ = v_isSharedCheck_398_;
goto v_resetjp_378_;
}
v_resetjp_378_:
{
lean_object* v_val_381_; lean_object* v___x_382_; uint8_t v___x_383_; 
v_val_381_ = lean_ctor_get(v_next_375_, 0);
lean_inc_n(v_val_381_, 2);
lean_dec_ref_known(v_next_375_, 1);
lean_inc(v_upperBound_377_);
v___x_382_ = lean_apply_2(v_inst_373_, v_val_381_, v_upperBound_377_);
v___x_383_ = lean_unbox(v___x_382_);
if (v___x_383_ == 0)
{
lean_object* v___x_384_; 
lean_dec(v_val_381_);
lean_del_object(v___x_379_);
lean_dec(v_upperBound_377_);
lean_dec_ref(v_inst_372_);
v___x_384_ = lean_box(2);
return v___x_384_;
}
else
{
lean_object* v_succ_x3f_385_; lean_object* v___x_387_; uint8_t v_isShared_388_; uint8_t v_isSharedCheck_396_; 
v_succ_x3f_385_ = lean_ctor_get(v_inst_372_, 0);
v_isSharedCheck_396_ = !lean_is_exclusive(v_inst_372_);
if (v_isSharedCheck_396_ == 0)
{
lean_object* v_unused_397_; 
v_unused_397_ = lean_ctor_get(v_inst_372_, 1);
lean_dec(v_unused_397_);
v___x_387_ = v_inst_372_;
v_isShared_388_ = v_isSharedCheck_396_;
goto v_resetjp_386_;
}
else
{
lean_inc(v_succ_x3f_385_);
lean_dec(v_inst_372_);
v___x_387_ = lean_box(0);
v_isShared_388_ = v_isSharedCheck_396_;
goto v_resetjp_386_;
}
v_resetjp_386_:
{
lean_object* v___x_389_; lean_object* v___x_391_; 
lean_inc(v_val_381_);
v___x_389_ = lean_apply_1(v_succ_x3f_385_, v_val_381_);
if (v_isShared_380_ == 0)
{
lean_ctor_set(v___x_379_, 0, v___x_389_);
v___x_391_ = v___x_379_;
goto v_reusejp_390_;
}
else
{
lean_object* v_reuseFailAlloc_395_; 
v_reuseFailAlloc_395_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_395_, 0, v___x_389_);
lean_ctor_set(v_reuseFailAlloc_395_, 1, v_upperBound_377_);
v___x_391_ = v_reuseFailAlloc_395_;
goto v_reusejp_390_;
}
v_reusejp_390_:
{
lean_object* v___x_393_; 
if (v_isShared_388_ == 0)
{
lean_ctor_set(v___x_387_, 1, v_val_381_);
lean_ctor_set(v___x_387_, 0, v___x_391_);
v___x_393_ = v___x_387_;
goto v_reusejp_392_;
}
else
{
lean_object* v_reuseFailAlloc_394_; 
v_reuseFailAlloc_394_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_394_, 0, v___x_391_);
lean_ctor_set(v_reuseFailAlloc_394_, 1, v_val_381_);
v___x_393_ = v_reuseFailAlloc_394_;
goto v_reusejp_392_;
}
v_reusejp_392_:
{
return v___x_393_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_Monadic_step(lean_object* v_00_u03b1_400_, lean_object* v_inst_401_, lean_object* v_inst_402_, lean_object* v_inst_403_, lean_object* v_it_404_){
_start:
{
lean_object* v_next_405_; 
v_next_405_ = lean_ctor_get(v_it_404_, 0);
lean_inc(v_next_405_);
if (lean_obj_tag(v_next_405_) == 0)
{
lean_object* v___x_406_; 
lean_dec_ref(v_it_404_);
lean_dec_ref(v_inst_403_);
lean_dec_ref(v_inst_401_);
v___x_406_ = lean_box(2);
return v___x_406_;
}
else
{
lean_object* v_upperBound_407_; lean_object* v___x_409_; uint8_t v_isShared_410_; uint8_t v_isSharedCheck_428_; 
v_upperBound_407_ = lean_ctor_get(v_it_404_, 1);
v_isSharedCheck_428_ = !lean_is_exclusive(v_it_404_);
if (v_isSharedCheck_428_ == 0)
{
lean_object* v_unused_429_; 
v_unused_429_ = lean_ctor_get(v_it_404_, 0);
lean_dec(v_unused_429_);
v___x_409_ = v_it_404_;
v_isShared_410_ = v_isSharedCheck_428_;
goto v_resetjp_408_;
}
else
{
lean_inc(v_upperBound_407_);
lean_dec(v_it_404_);
v___x_409_ = lean_box(0);
v_isShared_410_ = v_isSharedCheck_428_;
goto v_resetjp_408_;
}
v_resetjp_408_:
{
lean_object* v_val_411_; lean_object* v___x_412_; uint8_t v___x_413_; 
v_val_411_ = lean_ctor_get(v_next_405_, 0);
lean_inc_n(v_val_411_, 2);
lean_dec_ref_known(v_next_405_, 1);
lean_inc(v_upperBound_407_);
v___x_412_ = lean_apply_2(v_inst_403_, v_val_411_, v_upperBound_407_);
v___x_413_ = lean_unbox(v___x_412_);
if (v___x_413_ == 0)
{
lean_object* v___x_414_; 
lean_dec(v_val_411_);
lean_del_object(v___x_409_);
lean_dec(v_upperBound_407_);
lean_dec_ref(v_inst_401_);
v___x_414_ = lean_box(2);
return v___x_414_;
}
else
{
lean_object* v_succ_x3f_415_; lean_object* v___x_417_; uint8_t v_isShared_418_; uint8_t v_isSharedCheck_426_; 
v_succ_x3f_415_ = lean_ctor_get(v_inst_401_, 0);
v_isSharedCheck_426_ = !lean_is_exclusive(v_inst_401_);
if (v_isSharedCheck_426_ == 0)
{
lean_object* v_unused_427_; 
v_unused_427_ = lean_ctor_get(v_inst_401_, 1);
lean_dec(v_unused_427_);
v___x_417_ = v_inst_401_;
v_isShared_418_ = v_isSharedCheck_426_;
goto v_resetjp_416_;
}
else
{
lean_inc(v_succ_x3f_415_);
lean_dec(v_inst_401_);
v___x_417_ = lean_box(0);
v_isShared_418_ = v_isSharedCheck_426_;
goto v_resetjp_416_;
}
v_resetjp_416_:
{
lean_object* v___x_419_; lean_object* v___x_421_; 
lean_inc(v_val_411_);
v___x_419_ = lean_apply_1(v_succ_x3f_415_, v_val_411_);
if (v_isShared_410_ == 0)
{
lean_ctor_set(v___x_409_, 0, v___x_419_);
v___x_421_ = v___x_409_;
goto v_reusejp_420_;
}
else
{
lean_object* v_reuseFailAlloc_425_; 
v_reuseFailAlloc_425_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_425_, 0, v___x_419_);
lean_ctor_set(v_reuseFailAlloc_425_, 1, v_upperBound_407_);
v___x_421_ = v_reuseFailAlloc_425_;
goto v_reusejp_420_;
}
v_reusejp_420_:
{
lean_object* v___x_423_; 
if (v_isShared_418_ == 0)
{
lean_ctor_set(v___x_417_, 1, v_val_411_);
lean_ctor_set(v___x_417_, 0, v___x_421_);
v___x_423_ = v___x_417_;
goto v_reusejp_422_;
}
else
{
lean_object* v_reuseFailAlloc_424_; 
v_reuseFailAlloc_424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_424_, 0, v___x_421_);
lean_ctor_set(v_reuseFailAlloc_424_, 1, v_val_411_);
v___x_423_ = v_reuseFailAlloc_424_;
goto v_reusejp_422_;
}
v_reusejp_422_:
{
return v___x_423_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_step___redArg(lean_object* v_inst_430_, lean_object* v_inst_431_, lean_object* v_it_432_){
_start:
{
lean_object* v_next_433_; 
v_next_433_ = lean_ctor_get(v_it_432_, 0);
lean_inc(v_next_433_);
if (lean_obj_tag(v_next_433_) == 0)
{
lean_object* v___x_434_; 
lean_dec_ref(v_it_432_);
lean_dec_ref(v_inst_431_);
lean_dec_ref(v_inst_430_);
v___x_434_ = lean_box(2);
return v___x_434_;
}
else
{
lean_object* v_upperBound_435_; lean_object* v___x_437_; uint8_t v_isShared_438_; uint8_t v_isSharedCheck_456_; 
v_upperBound_435_ = lean_ctor_get(v_it_432_, 1);
v_isSharedCheck_456_ = !lean_is_exclusive(v_it_432_);
if (v_isSharedCheck_456_ == 0)
{
lean_object* v_unused_457_; 
v_unused_457_ = lean_ctor_get(v_it_432_, 0);
lean_dec(v_unused_457_);
v___x_437_ = v_it_432_;
v_isShared_438_ = v_isSharedCheck_456_;
goto v_resetjp_436_;
}
else
{
lean_inc(v_upperBound_435_);
lean_dec(v_it_432_);
v___x_437_ = lean_box(0);
v_isShared_438_ = v_isSharedCheck_456_;
goto v_resetjp_436_;
}
v_resetjp_436_:
{
lean_object* v_val_439_; lean_object* v___x_440_; uint8_t v___x_441_; 
v_val_439_ = lean_ctor_get(v_next_433_, 0);
lean_inc_n(v_val_439_, 2);
lean_dec_ref_known(v_next_433_, 1);
lean_inc(v_upperBound_435_);
v___x_440_ = lean_apply_2(v_inst_431_, v_val_439_, v_upperBound_435_);
v___x_441_ = lean_unbox(v___x_440_);
if (v___x_441_ == 0)
{
lean_object* v___x_442_; 
lean_dec(v_val_439_);
lean_del_object(v___x_437_);
lean_dec(v_upperBound_435_);
lean_dec_ref(v_inst_430_);
v___x_442_ = lean_box(2);
return v___x_442_;
}
else
{
lean_object* v_succ_x3f_443_; lean_object* v___x_445_; uint8_t v_isShared_446_; uint8_t v_isSharedCheck_454_; 
v_succ_x3f_443_ = lean_ctor_get(v_inst_430_, 0);
v_isSharedCheck_454_ = !lean_is_exclusive(v_inst_430_);
if (v_isSharedCheck_454_ == 0)
{
lean_object* v_unused_455_; 
v_unused_455_ = lean_ctor_get(v_inst_430_, 1);
lean_dec(v_unused_455_);
v___x_445_ = v_inst_430_;
v_isShared_446_ = v_isSharedCheck_454_;
goto v_resetjp_444_;
}
else
{
lean_inc(v_succ_x3f_443_);
lean_dec(v_inst_430_);
v___x_445_ = lean_box(0);
v_isShared_446_ = v_isSharedCheck_454_;
goto v_resetjp_444_;
}
v_resetjp_444_:
{
lean_object* v___x_447_; lean_object* v___x_449_; 
lean_inc(v_val_439_);
v___x_447_ = lean_apply_1(v_succ_x3f_443_, v_val_439_);
if (v_isShared_438_ == 0)
{
lean_ctor_set(v___x_437_, 0, v___x_447_);
v___x_449_ = v___x_437_;
goto v_reusejp_448_;
}
else
{
lean_object* v_reuseFailAlloc_453_; 
v_reuseFailAlloc_453_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_453_, 0, v___x_447_);
lean_ctor_set(v_reuseFailAlloc_453_, 1, v_upperBound_435_);
v___x_449_ = v_reuseFailAlloc_453_;
goto v_reusejp_448_;
}
v_reusejp_448_:
{
lean_object* v___x_451_; 
if (v_isShared_446_ == 0)
{
lean_ctor_set(v___x_445_, 1, v_val_439_);
lean_ctor_set(v___x_445_, 0, v___x_449_);
v___x_451_ = v___x_445_;
goto v_reusejp_450_;
}
else
{
lean_object* v_reuseFailAlloc_452_; 
v_reuseFailAlloc_452_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_452_, 0, v___x_449_);
lean_ctor_set(v_reuseFailAlloc_452_, 1, v_val_439_);
v___x_451_ = v_reuseFailAlloc_452_;
goto v_reusejp_450_;
}
v_reusejp_450_:
{
return v___x_451_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_step(lean_object* v_00_u03b1_458_, lean_object* v_inst_459_, lean_object* v_inst_460_, lean_object* v_inst_461_, lean_object* v_it_462_){
_start:
{
lean_object* v_next_463_; 
v_next_463_ = lean_ctor_get(v_it_462_, 0);
lean_inc(v_next_463_);
if (lean_obj_tag(v_next_463_) == 0)
{
lean_object* v___x_464_; 
lean_dec_ref(v_it_462_);
lean_dec_ref(v_inst_461_);
lean_dec_ref(v_inst_459_);
v___x_464_ = lean_box(2);
return v___x_464_;
}
else
{
lean_object* v_upperBound_465_; lean_object* v___x_467_; uint8_t v_isShared_468_; uint8_t v_isSharedCheck_486_; 
v_upperBound_465_ = lean_ctor_get(v_it_462_, 1);
v_isSharedCheck_486_ = !lean_is_exclusive(v_it_462_);
if (v_isSharedCheck_486_ == 0)
{
lean_object* v_unused_487_; 
v_unused_487_ = lean_ctor_get(v_it_462_, 0);
lean_dec(v_unused_487_);
v___x_467_ = v_it_462_;
v_isShared_468_ = v_isSharedCheck_486_;
goto v_resetjp_466_;
}
else
{
lean_inc(v_upperBound_465_);
lean_dec(v_it_462_);
v___x_467_ = lean_box(0);
v_isShared_468_ = v_isSharedCheck_486_;
goto v_resetjp_466_;
}
v_resetjp_466_:
{
lean_object* v_val_469_; lean_object* v___x_470_; uint8_t v___x_471_; 
v_val_469_ = lean_ctor_get(v_next_463_, 0);
lean_inc_n(v_val_469_, 2);
lean_dec_ref_known(v_next_463_, 1);
lean_inc(v_upperBound_465_);
v___x_470_ = lean_apply_2(v_inst_461_, v_val_469_, v_upperBound_465_);
v___x_471_ = lean_unbox(v___x_470_);
if (v___x_471_ == 0)
{
lean_object* v___x_472_; 
lean_dec(v_val_469_);
lean_del_object(v___x_467_);
lean_dec(v_upperBound_465_);
lean_dec_ref(v_inst_459_);
v___x_472_ = lean_box(2);
return v___x_472_;
}
else
{
lean_object* v_succ_x3f_473_; lean_object* v___x_475_; uint8_t v_isShared_476_; uint8_t v_isSharedCheck_484_; 
v_succ_x3f_473_ = lean_ctor_get(v_inst_459_, 0);
v_isSharedCheck_484_ = !lean_is_exclusive(v_inst_459_);
if (v_isSharedCheck_484_ == 0)
{
lean_object* v_unused_485_; 
v_unused_485_ = lean_ctor_get(v_inst_459_, 1);
lean_dec(v_unused_485_);
v___x_475_ = v_inst_459_;
v_isShared_476_ = v_isSharedCheck_484_;
goto v_resetjp_474_;
}
else
{
lean_inc(v_succ_x3f_473_);
lean_dec(v_inst_459_);
v___x_475_ = lean_box(0);
v_isShared_476_ = v_isSharedCheck_484_;
goto v_resetjp_474_;
}
v_resetjp_474_:
{
lean_object* v___x_477_; lean_object* v___x_479_; 
lean_inc(v_val_469_);
v___x_477_ = lean_apply_1(v_succ_x3f_473_, v_val_469_);
if (v_isShared_468_ == 0)
{
lean_ctor_set(v___x_467_, 0, v___x_477_);
v___x_479_ = v___x_467_;
goto v_reusejp_478_;
}
else
{
lean_object* v_reuseFailAlloc_483_; 
v_reuseFailAlloc_483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_483_, 0, v___x_477_);
lean_ctor_set(v_reuseFailAlloc_483_, 1, v_upperBound_465_);
v___x_479_ = v_reuseFailAlloc_483_;
goto v_reusejp_478_;
}
v_reusejp_478_:
{
lean_object* v___x_481_; 
if (v_isShared_476_ == 0)
{
lean_ctor_set(v___x_475_, 1, v_val_469_);
lean_ctor_set(v___x_475_, 0, v___x_479_);
v___x_481_ = v___x_475_;
goto v_reusejp_480_;
}
else
{
lean_object* v_reuseFailAlloc_482_; 
v_reuseFailAlloc_482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_482_, 0, v___x_479_);
lean_ctor_set(v_reuseFailAlloc_482_, 1, v_val_469_);
v___x_481_ = v_reuseFailAlloc_482_;
goto v_reusejp_480_;
}
v_reusejp_480_:
{
return v___x_481_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_instIteratorIteratorIdOfUpwardEnumerableOfDecidableLT___redArg___lam__0(lean_object* v_inst_488_, lean_object* v_inst_489_, lean_object* v_it_490_){
_start:
{
lean_object* v_next_491_; 
v_next_491_ = lean_ctor_get(v_it_490_, 0);
lean_inc(v_next_491_);
if (lean_obj_tag(v_next_491_) == 0)
{
lean_object* v___x_492_; 
lean_dec_ref(v_it_490_);
lean_dec_ref(v_inst_489_);
lean_dec_ref(v_inst_488_);
v___x_492_ = lean_box(2);
return v___x_492_;
}
else
{
lean_object* v_upperBound_493_; lean_object* v___x_495_; uint8_t v_isShared_496_; uint8_t v_isSharedCheck_514_; 
v_upperBound_493_ = lean_ctor_get(v_it_490_, 1);
v_isSharedCheck_514_ = !lean_is_exclusive(v_it_490_);
if (v_isSharedCheck_514_ == 0)
{
lean_object* v_unused_515_; 
v_unused_515_ = lean_ctor_get(v_it_490_, 0);
lean_dec(v_unused_515_);
v___x_495_ = v_it_490_;
v_isShared_496_ = v_isSharedCheck_514_;
goto v_resetjp_494_;
}
else
{
lean_inc(v_upperBound_493_);
lean_dec(v_it_490_);
v___x_495_ = lean_box(0);
v_isShared_496_ = v_isSharedCheck_514_;
goto v_resetjp_494_;
}
v_resetjp_494_:
{
lean_object* v_val_497_; lean_object* v___x_498_; uint8_t v___x_499_; 
v_val_497_ = lean_ctor_get(v_next_491_, 0);
lean_inc_n(v_val_497_, 2);
lean_dec_ref_known(v_next_491_, 1);
lean_inc(v_upperBound_493_);
v___x_498_ = lean_apply_2(v_inst_488_, v_val_497_, v_upperBound_493_);
v___x_499_ = lean_unbox(v___x_498_);
if (v___x_499_ == 0)
{
lean_object* v___x_500_; 
lean_dec(v_val_497_);
lean_del_object(v___x_495_);
lean_dec(v_upperBound_493_);
lean_dec_ref(v_inst_489_);
v___x_500_ = lean_box(2);
return v___x_500_;
}
else
{
lean_object* v_succ_x3f_501_; lean_object* v___x_503_; uint8_t v_isShared_504_; uint8_t v_isSharedCheck_512_; 
v_succ_x3f_501_ = lean_ctor_get(v_inst_489_, 0);
v_isSharedCheck_512_ = !lean_is_exclusive(v_inst_489_);
if (v_isSharedCheck_512_ == 0)
{
lean_object* v_unused_513_; 
v_unused_513_ = lean_ctor_get(v_inst_489_, 1);
lean_dec(v_unused_513_);
v___x_503_ = v_inst_489_;
v_isShared_504_ = v_isSharedCheck_512_;
goto v_resetjp_502_;
}
else
{
lean_inc(v_succ_x3f_501_);
lean_dec(v_inst_489_);
v___x_503_ = lean_box(0);
v_isShared_504_ = v_isSharedCheck_512_;
goto v_resetjp_502_;
}
v_resetjp_502_:
{
lean_object* v___x_505_; lean_object* v___x_507_; 
lean_inc(v_val_497_);
v___x_505_ = lean_apply_1(v_succ_x3f_501_, v_val_497_);
if (v_isShared_496_ == 0)
{
lean_ctor_set(v___x_495_, 0, v___x_505_);
v___x_507_ = v___x_495_;
goto v_reusejp_506_;
}
else
{
lean_object* v_reuseFailAlloc_511_; 
v_reuseFailAlloc_511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_511_, 0, v___x_505_);
lean_ctor_set(v_reuseFailAlloc_511_, 1, v_upperBound_493_);
v___x_507_ = v_reuseFailAlloc_511_;
goto v_reusejp_506_;
}
v_reusejp_506_:
{
lean_object* v___x_509_; 
if (v_isShared_504_ == 0)
{
lean_ctor_set(v___x_503_, 1, v_val_497_);
lean_ctor_set(v___x_503_, 0, v___x_507_);
v___x_509_ = v___x_503_;
goto v_reusejp_508_;
}
else
{
lean_object* v_reuseFailAlloc_510_; 
v_reuseFailAlloc_510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_510_, 0, v___x_507_);
lean_ctor_set(v_reuseFailAlloc_510_, 1, v_val_497_);
v___x_509_ = v_reuseFailAlloc_510_;
goto v_reusejp_508_;
}
v_reusejp_508_:
{
return v___x_509_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_instIteratorIteratorIdOfUpwardEnumerableOfDecidableLT___redArg(lean_object* v_inst_516_, lean_object* v_inst_517_){
_start:
{
lean_object* v___f_518_; 
v___f_518_ = lean_alloc_closure((void*)(l_Std_Rxo_instIteratorIteratorIdOfUpwardEnumerableOfDecidableLT___redArg___lam__0), 3, 2);
lean_closure_set(v___f_518_, 0, v_inst_517_);
lean_closure_set(v___f_518_, 1, v_inst_516_);
return v___f_518_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_instIteratorIteratorIdOfUpwardEnumerableOfDecidableLT(lean_object* v_00_u03b1_519_, lean_object* v_inst_520_, lean_object* v_inst_521_, lean_object* v_inst_522_){
_start:
{
lean_object* v___f_523_; 
v___f_523_ = lean_alloc_closure((void*)(l_Std_Rxo_instIteratorIteratorIdOfUpwardEnumerableOfDecidableLT___redArg___lam__0), 3, 2);
lean_closure_set(v___f_523_, 0, v_inst_522_);
lean_closure_set(v___f_523_, 1, v_inst_520_);
return v___f_523_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instFinitenessRelation___redArg(){
_start:
{
lean_object* v___x_525_; 
v___x_525_ = lean_box(0);
return v___x_525_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instFinitenessRelation___redArg___boxed(lean_object* v___dummy_526_){
_start:
{
lean_object* v_res_527_; 
v_res_527_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instFinitenessRelation___redArg();
return v_res_527_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instFinitenessRelation(lean_object* v_00_u03b1_528_, lean_object* v_inst_529_, lean_object* v_inst_530_, lean_object* v_inst_531_, lean_object* v_inst_532_, lean_object* v_inst_533_){
_start:
{
lean_object* v___x_534_; 
v___x_534_ = lean_box(0);
return v___x_534_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instFinitenessRelation___boxed(lean_object* v_00_u03b1_535_, lean_object* v_inst_536_, lean_object* v_inst_537_, lean_object* v_inst_538_, lean_object* v_inst_539_, lean_object* v_inst_540_){
_start:
{
lean_object* v_res_541_; 
v_res_541_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instFinitenessRelation(v_00_u03b1_535_, v_inst_536_, v_inst_537_, v_inst_538_, v_inst_539_, v_inst_540_);
lean_dec_ref(v_inst_538_);
lean_dec_ref(v_inst_536_);
return v_res_541_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instProductivenessRelation___redArg(){
_start:
{
lean_object* v___x_543_; 
v___x_543_ = lean_box(0);
return v___x_543_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instProductivenessRelation___redArg___boxed(lean_object* v___dummy_544_){
_start:
{
lean_object* v_res_545_; 
v_res_545_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instProductivenessRelation___redArg();
return v_res_545_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instProductivenessRelation(lean_object* v_00_u03b1_546_, lean_object* v_inst_547_, lean_object* v_inst_548_, lean_object* v_inst_549_, lean_object* v_inst_550_){
_start:
{
lean_object* v___x_551_; 
v___x_551_ = lean_box(0);
return v___x_551_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instProductivenessRelation___boxed(lean_object* v_00_u03b1_552_, lean_object* v_inst_553_, lean_object* v_inst_554_, lean_object* v_inst_555_, lean_object* v_inst_556_){
_start:
{
lean_object* v_res_557_; 
v_res_557_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxo_Iterator_instProductivenessRelation(v_00_u03b1_552_, v_inst_553_, v_inst_554_, v_inst_555_, v_inst_556_);
lean_dec_ref(v_inst_555_);
lean_dec_ref(v_inst_553_);
return v_res_557_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_instIteratorAccess___redArg___lam__0(lean_object* v_inst_558_, lean_object* v_inst_559_, lean_object* v_it_560_, lean_object* v_n_561_){
_start:
{
lean_object* v_next_562_; 
v_next_562_ = lean_ctor_get(v_it_560_, 0);
lean_inc(v_next_562_);
if (lean_obj_tag(v_next_562_) == 0)
{
lean_object* v___x_563_; 
lean_dec(v_n_561_);
lean_dec_ref(v_it_560_);
lean_dec_ref(v_inst_559_);
lean_dec_ref(v_inst_558_);
v___x_563_ = lean_box(2);
return v___x_563_;
}
else
{
lean_object* v_upperBound_564_; lean_object* v___x_566_; uint8_t v_isShared_567_; uint8_t v_isSharedCheck_588_; 
v_upperBound_564_ = lean_ctor_get(v_it_560_, 1);
v_isSharedCheck_588_ = !lean_is_exclusive(v_it_560_);
if (v_isSharedCheck_588_ == 0)
{
lean_object* v_unused_589_; 
v_unused_589_ = lean_ctor_get(v_it_560_, 0);
lean_dec(v_unused_589_);
v___x_566_ = v_it_560_;
v_isShared_567_ = v_isSharedCheck_588_;
goto v_resetjp_565_;
}
else
{
lean_inc(v_upperBound_564_);
lean_dec(v_it_560_);
v___x_566_ = lean_box(0);
v_isShared_567_ = v_isSharedCheck_588_;
goto v_resetjp_565_;
}
v_resetjp_565_:
{
lean_object* v_succ_x3f_568_; lean_object* v_succMany_x3f_569_; lean_object* v___x_571_; uint8_t v_isShared_572_; uint8_t v_isSharedCheck_587_; 
v_succ_x3f_568_ = lean_ctor_get(v_inst_558_, 0);
v_succMany_x3f_569_ = lean_ctor_get(v_inst_558_, 1);
v_isSharedCheck_587_ = !lean_is_exclusive(v_inst_558_);
if (v_isSharedCheck_587_ == 0)
{
v___x_571_ = v_inst_558_;
v_isShared_572_ = v_isSharedCheck_587_;
goto v_resetjp_570_;
}
else
{
lean_inc(v_succMany_x3f_569_);
lean_inc(v_succ_x3f_568_);
lean_dec(v_inst_558_);
v___x_571_ = lean_box(0);
v_isShared_572_ = v_isSharedCheck_587_;
goto v_resetjp_570_;
}
v_resetjp_570_:
{
lean_object* v_val_573_; lean_object* v___x_574_; 
v_val_573_ = lean_ctor_get(v_next_562_, 0);
lean_inc(v_val_573_);
lean_dec_ref_known(v_next_562_, 1);
v___x_574_ = lean_apply_2(v_succMany_x3f_569_, v_n_561_, v_val_573_);
if (lean_obj_tag(v___x_574_) == 0)
{
lean_object* v___x_575_; 
lean_del_object(v___x_571_);
lean_dec_ref(v_succ_x3f_568_);
lean_del_object(v___x_566_);
lean_dec(v_upperBound_564_);
lean_dec_ref(v_inst_559_);
v___x_575_ = lean_box(2);
return v___x_575_;
}
else
{
lean_object* v_val_576_; lean_object* v___x_577_; uint8_t v___x_578_; 
v_val_576_ = lean_ctor_get(v___x_574_, 0);
lean_inc_n(v_val_576_, 2);
lean_dec_ref_known(v___x_574_, 1);
lean_inc(v_upperBound_564_);
v___x_577_ = lean_apply_2(v_inst_559_, v_val_576_, v_upperBound_564_);
v___x_578_ = lean_unbox(v___x_577_);
if (v___x_578_ == 0)
{
lean_object* v___x_579_; 
lean_dec(v_val_576_);
lean_del_object(v___x_571_);
lean_dec_ref(v_succ_x3f_568_);
lean_del_object(v___x_566_);
lean_dec(v_upperBound_564_);
v___x_579_ = lean_box(2);
return v___x_579_;
}
else
{
lean_object* v___x_580_; lean_object* v___x_582_; 
lean_inc(v_val_576_);
v___x_580_ = lean_apply_1(v_succ_x3f_568_, v_val_576_);
if (v_isShared_567_ == 0)
{
lean_ctor_set(v___x_566_, 0, v___x_580_);
v___x_582_ = v___x_566_;
goto v_reusejp_581_;
}
else
{
lean_object* v_reuseFailAlloc_586_; 
v_reuseFailAlloc_586_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_586_, 0, v___x_580_);
lean_ctor_set(v_reuseFailAlloc_586_, 1, v_upperBound_564_);
v___x_582_ = v_reuseFailAlloc_586_;
goto v_reusejp_581_;
}
v_reusejp_581_:
{
lean_object* v___x_584_; 
if (v_isShared_572_ == 0)
{
lean_ctor_set(v___x_571_, 1, v_val_576_);
lean_ctor_set(v___x_571_, 0, v___x_582_);
v___x_584_ = v___x_571_;
goto v_reusejp_583_;
}
else
{
lean_object* v_reuseFailAlloc_585_; 
v_reuseFailAlloc_585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_585_, 0, v___x_582_);
lean_ctor_set(v_reuseFailAlloc_585_, 1, v_val_576_);
v___x_584_ = v_reuseFailAlloc_585_;
goto v_reusejp_583_;
}
v_reusejp_583_:
{
return v___x_584_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_instIteratorAccess___redArg(lean_object* v_inst_590_, lean_object* v_inst_591_){
_start:
{
lean_object* v___f_592_; 
v___f_592_ = lean_alloc_closure((void*)(l_Std_Rxo_Iterator_instIteratorAccess___redArg___lam__0), 4, 2);
lean_closure_set(v___f_592_, 0, v_inst_590_);
lean_closure_set(v___f_592_, 1, v_inst_591_);
return v___f_592_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_instIteratorAccess(lean_object* v_00_u03b1_593_, lean_object* v_inst_594_, lean_object* v_inst_595_, lean_object* v_inst_596_, lean_object* v_inst_597_, lean_object* v_inst_598_){
_start:
{
lean_object* v___f_599_; 
v___f_599_ = lean_alloc_closure((void*)(l_Std_Rxo_Iterator_instIteratorAccess___redArg___lam__0), 4, 2);
lean_closure_set(v___f_599_, 0, v_inst_594_);
lean_closure_set(v___f_599_, 1, v_inst_596_);
return v___f_599_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_instIteratorLoop_loop___redArg(lean_object* v_inst_600_, lean_object* v_inst_601_, lean_object* v_inst_602_, lean_object* v_upperBound_603_, lean_object* v_acc_604_, lean_object* v_next_605_, lean_object* v_f_606_){
_start:
{
lean_object* v_toApplicative_607_; lean_object* v_toBind_608_; lean_object* v_toPure_609_; lean_object* v___f_610_; lean_object* v___x_611_; 
v_toApplicative_607_ = lean_ctor_get(v_inst_602_, 0);
lean_inc_ref(v_toApplicative_607_);
v_toBind_608_ = lean_ctor_get(v_inst_602_, 1);
lean_inc(v_toBind_608_);
lean_dec_ref(v_inst_602_);
v_toPure_609_ = lean_ctor_get(v_toApplicative_607_, 1);
lean_inc(v_toPure_609_);
lean_dec_ref(v_toApplicative_607_);
v___f_610_ = lean_alloc_closure((void*)(l_Std_Rxc_Iterator_instIteratorLoop_loop___redArg___lam__1), 10, 6);
lean_closure_set(v___f_610_, 0, v_inst_601_);
lean_closure_set(v___f_610_, 1, v_upperBound_603_);
lean_closure_set(v___f_610_, 2, v_toPure_609_);
lean_closure_set(v___f_610_, 3, v_inst_600_);
lean_closure_set(v___f_610_, 4, v_f_606_);
lean_closure_set(v___f_610_, 5, v_toBind_608_);
v___x_611_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_610_, v_next_605_, v_acc_604_, lean_box(0));
return v___x_611_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_instIteratorLoop_loop(lean_object* v_00_u03b1_612_, lean_object* v_inst_613_, lean_object* v_inst_614_, lean_object* v_inst_615_, lean_object* v_inst_616_, lean_object* v_n_617_, lean_object* v_inst_618_, lean_object* v_00_u03b3_619_, lean_object* v_Pl_620_, lean_object* v_LargeEnough_621_, lean_object* v_hl_622_, lean_object* v_upperBound_623_, lean_object* v_acc_624_, lean_object* v_next_625_, lean_object* v_h_626_, lean_object* v_f_627_){
_start:
{
lean_object* v_toApplicative_628_; lean_object* v_toBind_629_; lean_object* v_toPure_630_; lean_object* v___f_631_; lean_object* v___x_632_; 
v_toApplicative_628_ = lean_ctor_get(v_inst_618_, 0);
lean_inc_ref(v_toApplicative_628_);
v_toBind_629_ = lean_ctor_get(v_inst_618_, 1);
lean_inc(v_toBind_629_);
lean_dec_ref(v_inst_618_);
v_toPure_630_ = lean_ctor_get(v_toApplicative_628_, 1);
lean_inc(v_toPure_630_);
lean_dec_ref(v_toApplicative_628_);
v___f_631_ = lean_alloc_closure((void*)(l_Std_Rxc_Iterator_instIteratorLoop_loop___redArg___lam__1), 10, 6);
lean_closure_set(v___f_631_, 0, v_inst_615_);
lean_closure_set(v___f_631_, 1, v_upperBound_623_);
lean_closure_set(v___f_631_, 2, v_toPure_630_);
lean_closure_set(v___f_631_, 3, v_inst_613_);
lean_closure_set(v___f_631_, 4, v_f_627_);
lean_closure_set(v___f_631_, 5, v_toBind_629_);
v___x_632_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_631_, v_next_625_, v_acc_624_, lean_box(0));
return v___x_632_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_instIteratorLoop___redArg___lam__2(lean_object* v_toPure_633_, lean_object* v_inst_634_, lean_object* v_inst_635_, lean_object* v_toBind_636_, lean_object* v_x_637_, lean_object* v_00_u03b3_638_, lean_object* v_Pl_639_, lean_object* v_it_640_, lean_object* v_init_641_, lean_object* v_f_642_){
_start:
{
lean_object* v_next_643_; 
v_next_643_ = lean_ctor_get(v_it_640_, 0);
lean_inc(v_next_643_);
if (lean_obj_tag(v_next_643_) == 0)
{
lean_object* v___x_644_; 
lean_dec(v_f_642_);
lean_dec_ref(v_it_640_);
lean_dec(v_toBind_636_);
lean_dec_ref(v_inst_635_);
lean_dec_ref(v_inst_634_);
v___x_644_ = lean_apply_2(v_toPure_633_, lean_box(0), v_init_641_);
return v___x_644_;
}
else
{
lean_object* v_upperBound_645_; lean_object* v_val_646_; lean_object* v___f_647_; lean_object* v___x_648_; 
v_upperBound_645_ = lean_ctor_get(v_it_640_, 1);
lean_inc(v_upperBound_645_);
lean_dec_ref(v_it_640_);
v_val_646_ = lean_ctor_get(v_next_643_, 0);
lean_inc(v_val_646_);
lean_dec_ref_known(v_next_643_, 1);
v___f_647_ = lean_alloc_closure((void*)(l_Std_Rxc_Iterator_instIteratorLoop___redArg___lam__1), 10, 6);
lean_closure_set(v___f_647_, 0, v_inst_634_);
lean_closure_set(v___f_647_, 1, v_upperBound_645_);
lean_closure_set(v___f_647_, 2, v_toPure_633_);
lean_closure_set(v___f_647_, 3, v_inst_635_);
lean_closure_set(v___f_647_, 4, v_f_642_);
lean_closure_set(v___f_647_, 5, v_toBind_636_);
v___x_648_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_647_, v_val_646_, v_init_641_, lean_box(0));
return v___x_648_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_instIteratorLoop___redArg___lam__2___boxed(lean_object* v_toPure_649_, lean_object* v_inst_650_, lean_object* v_inst_651_, lean_object* v_toBind_652_, lean_object* v_x_653_, lean_object* v_00_u03b3_654_, lean_object* v_Pl_655_, lean_object* v_it_656_, lean_object* v_init_657_, lean_object* v_f_658_){
_start:
{
lean_object* v_res_659_; 
v_res_659_ = l_Std_Rxo_Iterator_instIteratorLoop___redArg___lam__2(v_toPure_649_, v_inst_650_, v_inst_651_, v_toBind_652_, v_x_653_, v_00_u03b3_654_, v_Pl_655_, v_it_656_, v_init_657_, v_f_658_);
lean_dec(v_x_653_);
return v_res_659_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_instIteratorLoop___redArg(lean_object* v_inst_660_, lean_object* v_inst_661_, lean_object* v_inst_662_){
_start:
{
lean_object* v_toApplicative_663_; lean_object* v_toBind_664_; lean_object* v_toPure_665_; lean_object* v___f_666_; 
v_toApplicative_663_ = lean_ctor_get(v_inst_662_, 0);
lean_inc_ref(v_toApplicative_663_);
v_toBind_664_ = lean_ctor_get(v_inst_662_, 1);
lean_inc(v_toBind_664_);
lean_dec_ref(v_inst_662_);
v_toPure_665_ = lean_ctor_get(v_toApplicative_663_, 1);
lean_inc(v_toPure_665_);
lean_dec_ref(v_toApplicative_663_);
v___f_666_ = lean_alloc_closure((void*)(l_Std_Rxo_Iterator_instIteratorLoop___redArg___lam__2___boxed), 10, 4);
lean_closure_set(v___f_666_, 0, v_toPure_665_);
lean_closure_set(v___f_666_, 1, v_inst_661_);
lean_closure_set(v___f_666_, 2, v_inst_660_);
lean_closure_set(v___f_666_, 3, v_toBind_664_);
return v___f_666_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxo_Iterator_instIteratorLoop(lean_object* v_00_u03b1_667_, lean_object* v_inst_668_, lean_object* v_inst_669_, lean_object* v_inst_670_, lean_object* v_inst_671_, lean_object* v_inst_672_, lean_object* v_n_673_, lean_object* v_inst_674_){
_start:
{
lean_object* v_toApplicative_675_; lean_object* v_toBind_676_; lean_object* v_toPure_677_; lean_object* v___f_678_; 
v_toApplicative_675_ = lean_ctor_get(v_inst_674_, 0);
lean_inc_ref(v_toApplicative_675_);
v_toBind_676_ = lean_ctor_get(v_inst_674_, 1);
lean_inc(v_toBind_676_);
lean_dec_ref(v_inst_674_);
v_toPure_677_ = lean_ctor_get(v_toApplicative_675_, 1);
lean_inc(v_toPure_677_);
lean_dec_ref(v_toApplicative_675_);
v___f_678_ = lean_alloc_closure((void*)(l_Std_Rxo_Iterator_instIteratorLoop___redArg___lam__2___boxed), 10, 4);
lean_closure_set(v___f_678_, 0, v_toPure_677_);
lean_closure_set(v___f_678_, 1, v_inst_670_);
lean_closure_set(v___f_678_, 2, v_inst_668_);
lean_closure_set(v___f_678_, 3, v_toBind_676_);
return v___f_678_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_Monadic_step___redArg(lean_object* v_inst_679_, lean_object* v_it_680_){
_start:
{
if (lean_obj_tag(v_it_680_) == 0)
{
lean_object* v___x_681_; 
lean_dec_ref(v_inst_679_);
v___x_681_ = lean_box(2);
return v___x_681_;
}
else
{
lean_object* v_val_682_; lean_object* v_succ_x3f_683_; lean_object* v___x_685_; uint8_t v_isShared_686_; uint8_t v_isSharedCheck_691_; 
v_val_682_ = lean_ctor_get(v_it_680_, 0);
lean_inc(v_val_682_);
lean_dec_ref_known(v_it_680_, 1);
v_succ_x3f_683_ = lean_ctor_get(v_inst_679_, 0);
v_isSharedCheck_691_ = !lean_is_exclusive(v_inst_679_);
if (v_isSharedCheck_691_ == 0)
{
lean_object* v_unused_692_; 
v_unused_692_ = lean_ctor_get(v_inst_679_, 1);
lean_dec(v_unused_692_);
v___x_685_ = v_inst_679_;
v_isShared_686_ = v_isSharedCheck_691_;
goto v_resetjp_684_;
}
else
{
lean_inc(v_succ_x3f_683_);
lean_dec(v_inst_679_);
v___x_685_ = lean_box(0);
v_isShared_686_ = v_isSharedCheck_691_;
goto v_resetjp_684_;
}
v_resetjp_684_:
{
lean_object* v___x_687_; lean_object* v___x_689_; 
lean_inc(v_val_682_);
v___x_687_ = lean_apply_1(v_succ_x3f_683_, v_val_682_);
if (v_isShared_686_ == 0)
{
lean_ctor_set(v___x_685_, 1, v_val_682_);
lean_ctor_set(v___x_685_, 0, v___x_687_);
v___x_689_ = v___x_685_;
goto v_reusejp_688_;
}
else
{
lean_object* v_reuseFailAlloc_690_; 
v_reuseFailAlloc_690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_690_, 0, v___x_687_);
lean_ctor_set(v_reuseFailAlloc_690_, 1, v_val_682_);
v___x_689_ = v_reuseFailAlloc_690_;
goto v_reusejp_688_;
}
v_reusejp_688_:
{
return v___x_689_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_Monadic_step(lean_object* v_00_u03b1_693_, lean_object* v_inst_694_, lean_object* v_it_695_){
_start:
{
if (lean_obj_tag(v_it_695_) == 0)
{
lean_object* v___x_696_; 
lean_dec_ref(v_inst_694_);
v___x_696_ = lean_box(2);
return v___x_696_;
}
else
{
lean_object* v_val_697_; lean_object* v_succ_x3f_698_; lean_object* v___x_700_; uint8_t v_isShared_701_; uint8_t v_isSharedCheck_706_; 
v_val_697_ = lean_ctor_get(v_it_695_, 0);
lean_inc(v_val_697_);
lean_dec_ref_known(v_it_695_, 1);
v_succ_x3f_698_ = lean_ctor_get(v_inst_694_, 0);
v_isSharedCheck_706_ = !lean_is_exclusive(v_inst_694_);
if (v_isSharedCheck_706_ == 0)
{
lean_object* v_unused_707_; 
v_unused_707_ = lean_ctor_get(v_inst_694_, 1);
lean_dec(v_unused_707_);
v___x_700_ = v_inst_694_;
v_isShared_701_ = v_isSharedCheck_706_;
goto v_resetjp_699_;
}
else
{
lean_inc(v_succ_x3f_698_);
lean_dec(v_inst_694_);
v___x_700_ = lean_box(0);
v_isShared_701_ = v_isSharedCheck_706_;
goto v_resetjp_699_;
}
v_resetjp_699_:
{
lean_object* v___x_702_; lean_object* v___x_704_; 
lean_inc(v_val_697_);
v___x_702_ = lean_apply_1(v_succ_x3f_698_, v_val_697_);
if (v_isShared_701_ == 0)
{
lean_ctor_set(v___x_700_, 1, v_val_697_);
lean_ctor_set(v___x_700_, 0, v___x_702_);
v___x_704_ = v___x_700_;
goto v_reusejp_703_;
}
else
{
lean_object* v_reuseFailAlloc_705_; 
v_reuseFailAlloc_705_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_705_, 0, v___x_702_);
lean_ctor_set(v_reuseFailAlloc_705_, 1, v_val_697_);
v___x_704_ = v_reuseFailAlloc_705_;
goto v_reusejp_703_;
}
v_reusejp_703_:
{
return v___x_704_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_step___redArg(lean_object* v_inst_708_, lean_object* v_it_709_){
_start:
{
if (lean_obj_tag(v_it_709_) == 0)
{
lean_object* v___x_710_; 
lean_dec_ref(v_inst_708_);
v___x_710_ = lean_box(2);
return v___x_710_;
}
else
{
lean_object* v_val_711_; lean_object* v_succ_x3f_712_; lean_object* v___x_714_; uint8_t v_isShared_715_; uint8_t v_isSharedCheck_720_; 
v_val_711_ = lean_ctor_get(v_it_709_, 0);
lean_inc(v_val_711_);
lean_dec_ref_known(v_it_709_, 1);
v_succ_x3f_712_ = lean_ctor_get(v_inst_708_, 0);
v_isSharedCheck_720_ = !lean_is_exclusive(v_inst_708_);
if (v_isSharedCheck_720_ == 0)
{
lean_object* v_unused_721_; 
v_unused_721_ = lean_ctor_get(v_inst_708_, 1);
lean_dec(v_unused_721_);
v___x_714_ = v_inst_708_;
v_isShared_715_ = v_isSharedCheck_720_;
goto v_resetjp_713_;
}
else
{
lean_inc(v_succ_x3f_712_);
lean_dec(v_inst_708_);
v___x_714_ = lean_box(0);
v_isShared_715_ = v_isSharedCheck_720_;
goto v_resetjp_713_;
}
v_resetjp_713_:
{
lean_object* v___x_716_; lean_object* v___x_718_; 
lean_inc(v_val_711_);
v___x_716_ = lean_apply_1(v_succ_x3f_712_, v_val_711_);
if (v_isShared_715_ == 0)
{
lean_ctor_set(v___x_714_, 1, v_val_711_);
lean_ctor_set(v___x_714_, 0, v___x_716_);
v___x_718_ = v___x_714_;
goto v_reusejp_717_;
}
else
{
lean_object* v_reuseFailAlloc_719_; 
v_reuseFailAlloc_719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_719_, 0, v___x_716_);
lean_ctor_set(v_reuseFailAlloc_719_, 1, v_val_711_);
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
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_step(lean_object* v_00_u03b1_722_, lean_object* v_inst_723_, lean_object* v_it_724_){
_start:
{
if (lean_obj_tag(v_it_724_) == 0)
{
lean_object* v___x_725_; 
lean_dec_ref(v_inst_723_);
v___x_725_ = lean_box(2);
return v___x_725_;
}
else
{
lean_object* v_val_726_; lean_object* v_succ_x3f_727_; lean_object* v___x_729_; uint8_t v_isShared_730_; uint8_t v_isSharedCheck_735_; 
v_val_726_ = lean_ctor_get(v_it_724_, 0);
lean_inc(v_val_726_);
lean_dec_ref_known(v_it_724_, 1);
v_succ_x3f_727_ = lean_ctor_get(v_inst_723_, 0);
v_isSharedCheck_735_ = !lean_is_exclusive(v_inst_723_);
if (v_isSharedCheck_735_ == 0)
{
lean_object* v_unused_736_; 
v_unused_736_ = lean_ctor_get(v_inst_723_, 1);
lean_dec(v_unused_736_);
v___x_729_ = v_inst_723_;
v_isShared_730_ = v_isSharedCheck_735_;
goto v_resetjp_728_;
}
else
{
lean_inc(v_succ_x3f_727_);
lean_dec(v_inst_723_);
v___x_729_ = lean_box(0);
v_isShared_730_ = v_isSharedCheck_735_;
goto v_resetjp_728_;
}
v_resetjp_728_:
{
lean_object* v___x_731_; lean_object* v___x_733_; 
lean_inc(v_val_726_);
v___x_731_ = lean_apply_1(v_succ_x3f_727_, v_val_726_);
if (v_isShared_730_ == 0)
{
lean_ctor_set(v___x_729_, 1, v_val_726_);
lean_ctor_set(v___x_729_, 0, v___x_731_);
v___x_733_ = v___x_729_;
goto v_reusejp_732_;
}
else
{
lean_object* v_reuseFailAlloc_734_; 
v_reuseFailAlloc_734_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_734_, 0, v___x_731_);
lean_ctor_set(v_reuseFailAlloc_734_, 1, v_val_726_);
v___x_733_ = v_reuseFailAlloc_734_;
goto v_reusejp_732_;
}
v_reusejp_732_:
{
return v___x_733_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_instIteratorIteratorIdOfUpwardEnumerable___redArg___lam__0(lean_object* v_inst_737_, lean_object* v_it_738_){
_start:
{
if (lean_obj_tag(v_it_738_) == 0)
{
lean_object* v___x_739_; 
lean_dec_ref(v_inst_737_);
v___x_739_ = lean_box(2);
return v___x_739_;
}
else
{
lean_object* v_val_740_; lean_object* v_succ_x3f_741_; lean_object* v___x_743_; uint8_t v_isShared_744_; uint8_t v_isSharedCheck_749_; 
v_val_740_ = lean_ctor_get(v_it_738_, 0);
lean_inc(v_val_740_);
lean_dec_ref_known(v_it_738_, 1);
v_succ_x3f_741_ = lean_ctor_get(v_inst_737_, 0);
v_isSharedCheck_749_ = !lean_is_exclusive(v_inst_737_);
if (v_isSharedCheck_749_ == 0)
{
lean_object* v_unused_750_; 
v_unused_750_ = lean_ctor_get(v_inst_737_, 1);
lean_dec(v_unused_750_);
v___x_743_ = v_inst_737_;
v_isShared_744_ = v_isSharedCheck_749_;
goto v_resetjp_742_;
}
else
{
lean_inc(v_succ_x3f_741_);
lean_dec(v_inst_737_);
v___x_743_ = lean_box(0);
v_isShared_744_ = v_isSharedCheck_749_;
goto v_resetjp_742_;
}
v_resetjp_742_:
{
lean_object* v___x_745_; lean_object* v___x_747_; 
lean_inc(v_val_740_);
v___x_745_ = lean_apply_1(v_succ_x3f_741_, v_val_740_);
if (v_isShared_744_ == 0)
{
lean_ctor_set(v___x_743_, 1, v_val_740_);
lean_ctor_set(v___x_743_, 0, v___x_745_);
v___x_747_ = v___x_743_;
goto v_reusejp_746_;
}
else
{
lean_object* v_reuseFailAlloc_748_; 
v_reuseFailAlloc_748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_748_, 0, v___x_745_);
lean_ctor_set(v_reuseFailAlloc_748_, 1, v_val_740_);
v___x_747_ = v_reuseFailAlloc_748_;
goto v_reusejp_746_;
}
v_reusejp_746_:
{
return v___x_747_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_instIteratorIteratorIdOfUpwardEnumerable___redArg(lean_object* v_inst_751_){
_start:
{
lean_object* v___f_752_; 
v___f_752_ = lean_alloc_closure((void*)(l_Std_Rxi_instIteratorIteratorIdOfUpwardEnumerable___redArg___lam__0), 2, 1);
lean_closure_set(v___f_752_, 0, v_inst_751_);
return v___f_752_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_instIteratorIteratorIdOfUpwardEnumerable(lean_object* v_00_u03b1_753_, lean_object* v_inst_754_){
_start:
{
lean_object* v___f_755_; 
v___f_755_ = lean_alloc_closure((void*)(l_Std_Rxi_instIteratorIteratorIdOfUpwardEnumerable___redArg___lam__0), 2, 1);
lean_closure_set(v___f_755_, 0, v_inst_754_);
return v___f_755_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instFinitenessRelation___redArg(){
_start:
{
lean_object* v___x_757_; 
v___x_757_ = lean_box(0);
return v___x_757_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instFinitenessRelation___redArg___boxed(lean_object* v___dummy_758_){
_start:
{
lean_object* v_res_759_; 
v_res_759_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instFinitenessRelation___redArg();
return v_res_759_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instFinitenessRelation(lean_object* v_00_u03b1_760_, lean_object* v_inst_761_, lean_object* v_inst_762_, lean_object* v_inst_763_){
_start:
{
lean_object* v___x_764_; 
v___x_764_ = lean_box(0);
return v___x_764_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instFinitenessRelation___boxed(lean_object* v_00_u03b1_765_, lean_object* v_inst_766_, lean_object* v_inst_767_, lean_object* v_inst_768_){
_start:
{
lean_object* v_res_769_; 
v_res_769_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instFinitenessRelation(v_00_u03b1_765_, v_inst_766_, v_inst_767_, v_inst_768_);
lean_dec_ref(v_inst_766_);
return v_res_769_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instProductivenessRelation___redArg(){
_start:
{
lean_object* v___x_771_; 
v___x_771_ = lean_box(0);
return v___x_771_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instProductivenessRelation___redArg___boxed(lean_object* v___dummy_772_){
_start:
{
lean_object* v_res_773_; 
v_res_773_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instProductivenessRelation___redArg();
return v_res_773_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instProductivenessRelation(lean_object* v_00_u03b1_774_, lean_object* v_inst_775_, lean_object* v_inst_776_){
_start:
{
lean_object* v___x_777_; 
v___x_777_ = lean_box(0);
return v___x_777_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instProductivenessRelation___boxed(lean_object* v_00_u03b1_778_, lean_object* v_inst_779_, lean_object* v_inst_780_){
_start:
{
lean_object* v_res_781_; 
v_res_781_ = l___private_Init_Data_Range_Polymorphic_RangeIterator_0__Std_Rxi_Iterator_instProductivenessRelation(v_00_u03b1_778_, v_inst_779_, v_inst_780_);
lean_dec_ref(v_inst_779_);
return v_res_781_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorAccess___redArg___lam__0(lean_object* v_inst_782_, lean_object* v_it_783_, lean_object* v_n_784_){
_start:
{
if (lean_obj_tag(v_it_783_) == 0)
{
lean_object* v___x_785_; 
lean_dec(v_n_784_);
lean_dec_ref(v_inst_782_);
v___x_785_ = lean_box(2);
return v___x_785_;
}
else
{
lean_object* v_succ_x3f_786_; lean_object* v_succMany_x3f_787_; lean_object* v___x_789_; uint8_t v_isShared_790_; uint8_t v_isSharedCheck_799_; 
v_succ_x3f_786_ = lean_ctor_get(v_inst_782_, 0);
v_succMany_x3f_787_ = lean_ctor_get(v_inst_782_, 1);
v_isSharedCheck_799_ = !lean_is_exclusive(v_inst_782_);
if (v_isSharedCheck_799_ == 0)
{
v___x_789_ = v_inst_782_;
v_isShared_790_ = v_isSharedCheck_799_;
goto v_resetjp_788_;
}
else
{
lean_inc(v_succMany_x3f_787_);
lean_inc(v_succ_x3f_786_);
lean_dec(v_inst_782_);
v___x_789_ = lean_box(0);
v_isShared_790_ = v_isSharedCheck_799_;
goto v_resetjp_788_;
}
v_resetjp_788_:
{
lean_object* v_val_791_; lean_object* v___x_792_; 
v_val_791_ = lean_ctor_get(v_it_783_, 0);
lean_inc(v_val_791_);
lean_dec_ref_known(v_it_783_, 1);
v___x_792_ = lean_apply_2(v_succMany_x3f_787_, v_n_784_, v_val_791_);
if (lean_obj_tag(v___x_792_) == 0)
{
lean_object* v___x_793_; 
lean_del_object(v___x_789_);
lean_dec_ref(v_succ_x3f_786_);
v___x_793_ = lean_box(2);
return v___x_793_;
}
else
{
lean_object* v_val_794_; lean_object* v___x_795_; lean_object* v___x_797_; 
v_val_794_ = lean_ctor_get(v___x_792_, 0);
lean_inc_n(v_val_794_, 2);
lean_dec_ref_known(v___x_792_, 1);
v___x_795_ = lean_apply_1(v_succ_x3f_786_, v_val_794_);
if (v_isShared_790_ == 0)
{
lean_ctor_set(v___x_789_, 1, v_val_794_);
lean_ctor_set(v___x_789_, 0, v___x_795_);
v___x_797_ = v___x_789_;
goto v_reusejp_796_;
}
else
{
lean_object* v_reuseFailAlloc_798_; 
v_reuseFailAlloc_798_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_798_, 0, v___x_795_);
lean_ctor_set(v_reuseFailAlloc_798_, 1, v_val_794_);
v___x_797_ = v_reuseFailAlloc_798_;
goto v_reusejp_796_;
}
v_reusejp_796_:
{
return v___x_797_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorAccess___redArg(lean_object* v_inst_800_){
_start:
{
lean_object* v___f_801_; 
v___f_801_ = lean_alloc_closure((void*)(l_Std_Rxi_Iterator_instIteratorAccess___redArg___lam__0), 3, 1);
lean_closure_set(v___f_801_, 0, v_inst_800_);
return v___f_801_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorAccess(lean_object* v_00_u03b1_802_, lean_object* v_inst_803_, lean_object* v_inst_804_){
_start:
{
lean_object* v___f_805_; 
v___f_805_ = lean_alloc_closure((void*)(l_Std_Rxi_Iterator_instIteratorAccess___redArg___lam__0), 3, 1);
lean_closure_set(v___f_805_, 0, v_inst_803_);
return v___f_805_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorLoop_loop___redArg___lam__1(lean_object* v_toPure_806_, lean_object* v_inst_807_, lean_object* v_f_808_, lean_object* v_toBind_809_, lean_object* v_next_810_, lean_object* v_acc_811_, lean_object* v_h_812_, lean_object* v_G_813_){
_start:
{
lean_object* v___f_814_; lean_object* v___x_815_; lean_object* v___x_816_; 
lean_inc(v_next_810_);
v___f_814_ = lean_alloc_closure((void*)(l_Std_Rxc_Iterator_instIteratorLoop_loop___redArg___lam__0), 5, 4);
lean_closure_set(v___f_814_, 0, v_toPure_806_);
lean_closure_set(v___f_814_, 1, v_inst_807_);
lean_closure_set(v___f_814_, 2, v_next_810_);
lean_closure_set(v___f_814_, 3, v_G_813_);
v___x_815_ = lean_apply_3(v_f_808_, v_next_810_, lean_box(0), v_acc_811_);
v___x_816_ = lean_apply_4(v_toBind_809_, lean_box(0), lean_box(0), v___x_815_, v___f_814_);
return v___x_816_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorLoop_loop___redArg(lean_object* v_inst_817_, lean_object* v_inst_818_, lean_object* v_acc_819_, lean_object* v_next_820_, lean_object* v_f_821_){
_start:
{
lean_object* v_toApplicative_822_; lean_object* v_toBind_823_; lean_object* v_toPure_824_; lean_object* v___f_825_; lean_object* v___x_826_; 
v_toApplicative_822_ = lean_ctor_get(v_inst_818_, 0);
lean_inc_ref(v_toApplicative_822_);
v_toBind_823_ = lean_ctor_get(v_inst_818_, 1);
lean_inc(v_toBind_823_);
lean_dec_ref(v_inst_818_);
v_toPure_824_ = lean_ctor_get(v_toApplicative_822_, 1);
lean_inc(v_toPure_824_);
lean_dec_ref(v_toApplicative_822_);
v___f_825_ = lean_alloc_closure((void*)(l_Std_Rxi_Iterator_instIteratorLoop_loop___redArg___lam__1), 8, 4);
lean_closure_set(v___f_825_, 0, v_toPure_824_);
lean_closure_set(v___f_825_, 1, v_inst_817_);
lean_closure_set(v___f_825_, 2, v_f_821_);
lean_closure_set(v___f_825_, 3, v_toBind_823_);
v___x_826_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_825_, v_next_820_, v_acc_819_, lean_box(0));
return v___x_826_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorLoop_loop(lean_object* v_00_u03b1_827_, lean_object* v_inst_828_, lean_object* v_inst_829_, lean_object* v_n_830_, lean_object* v_inst_831_, lean_object* v_00_u03b3_832_, lean_object* v_Pl_833_, lean_object* v_LargeEnough_834_, lean_object* v_hl_835_, lean_object* v_acc_836_, lean_object* v_next_837_, lean_object* v_h_838_, lean_object* v_f_839_){
_start:
{
lean_object* v_toApplicative_840_; lean_object* v_toBind_841_; lean_object* v_toPure_842_; lean_object* v___f_843_; lean_object* v___x_844_; 
v_toApplicative_840_ = lean_ctor_get(v_inst_831_, 0);
lean_inc_ref(v_toApplicative_840_);
v_toBind_841_ = lean_ctor_get(v_inst_831_, 1);
lean_inc(v_toBind_841_);
lean_dec_ref(v_inst_831_);
v_toPure_842_ = lean_ctor_get(v_toApplicative_840_, 1);
lean_inc(v_toPure_842_);
lean_dec_ref(v_toApplicative_840_);
v___f_843_ = lean_alloc_closure((void*)(l_Std_Rxi_Iterator_instIteratorLoop_loop___redArg___lam__1), 8, 4);
lean_closure_set(v___f_843_, 0, v_toPure_842_);
lean_closure_set(v___f_843_, 1, v_inst_828_);
lean_closure_set(v___f_843_, 2, v_f_839_);
lean_closure_set(v___f_843_, 3, v_toBind_841_);
v___x_844_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_843_, v_next_837_, v_acc_836_, lean_box(0));
return v___x_844_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorLoop___redArg___lam__2(lean_object* v_toPure_845_, lean_object* v_inst_846_, lean_object* v_toBind_847_, lean_object* v_x_848_, lean_object* v_00_u03b3_849_, lean_object* v_Pl_850_, lean_object* v_it_851_, lean_object* v_init_852_, lean_object* v_f_853_){
_start:
{
if (lean_obj_tag(v_it_851_) == 0)
{
lean_object* v___x_854_; 
lean_dec(v_f_853_);
lean_dec(v_toBind_847_);
lean_dec_ref(v_inst_846_);
v___x_854_ = lean_apply_2(v_toPure_845_, lean_box(0), v_init_852_);
return v___x_854_;
}
else
{
lean_object* v_val_855_; lean_object* v___f_856_; lean_object* v___x_857_; 
v_val_855_ = lean_ctor_get(v_it_851_, 0);
lean_inc(v_val_855_);
lean_dec_ref_known(v_it_851_, 1);
v___f_856_ = lean_alloc_closure((void*)(l_Std_Rxi_Iterator_instIteratorLoop_loop___redArg___lam__1), 8, 4);
lean_closure_set(v___f_856_, 0, v_toPure_845_);
lean_closure_set(v___f_856_, 1, v_inst_846_);
lean_closure_set(v___f_856_, 2, v_f_853_);
lean_closure_set(v___f_856_, 3, v_toBind_847_);
v___x_857_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_856_, v_val_855_, v_init_852_, lean_box(0));
return v___x_857_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorLoop___redArg___lam__2___boxed(lean_object* v_toPure_858_, lean_object* v_inst_859_, lean_object* v_toBind_860_, lean_object* v_x_861_, lean_object* v_00_u03b3_862_, lean_object* v_Pl_863_, lean_object* v_it_864_, lean_object* v_init_865_, lean_object* v_f_866_){
_start:
{
lean_object* v_res_867_; 
v_res_867_ = l_Std_Rxi_Iterator_instIteratorLoop___redArg___lam__2(v_toPure_858_, v_inst_859_, v_toBind_860_, v_x_861_, v_00_u03b3_862_, v_Pl_863_, v_it_864_, v_init_865_, v_f_866_);
lean_dec(v_x_861_);
return v_res_867_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorLoop___redArg(lean_object* v_inst_868_, lean_object* v_inst_869_){
_start:
{
lean_object* v_toApplicative_870_; lean_object* v_toBind_871_; lean_object* v_toPure_872_; lean_object* v___f_873_; 
v_toApplicative_870_ = lean_ctor_get(v_inst_869_, 0);
lean_inc_ref(v_toApplicative_870_);
v_toBind_871_ = lean_ctor_get(v_inst_869_, 1);
lean_inc(v_toBind_871_);
lean_dec_ref(v_inst_869_);
v_toPure_872_ = lean_ctor_get(v_toApplicative_870_, 1);
lean_inc(v_toPure_872_);
lean_dec_ref(v_toApplicative_870_);
v___f_873_ = lean_alloc_closure((void*)(l_Std_Rxi_Iterator_instIteratorLoop___redArg___lam__2___boxed), 9, 3);
lean_closure_set(v___f_873_, 0, v_toPure_872_);
lean_closure_set(v___f_873_, 1, v_inst_868_);
lean_closure_set(v___f_873_, 2, v_toBind_871_);
return v___f_873_;
}
}
LEAN_EXPORT lean_object* l_Std_Rxi_Iterator_instIteratorLoop(lean_object* v_00_u03b1_874_, lean_object* v_inst_875_, lean_object* v_inst_876_, lean_object* v_n_877_, lean_object* v_inst_878_){
_start:
{
lean_object* v_toApplicative_879_; lean_object* v_toBind_880_; lean_object* v_toPure_881_; lean_object* v___f_882_; 
v_toApplicative_879_ = lean_ctor_get(v_inst_878_, 0);
lean_inc_ref(v_toApplicative_879_);
v_toBind_880_ = lean_ctor_get(v_inst_878_, 1);
lean_inc(v_toBind_880_);
lean_dec_ref(v_inst_878_);
v_toPure_881_ = lean_ctor_get(v_toApplicative_879_, 1);
lean_inc(v_toPure_881_);
lean_dec_ref(v_toApplicative_879_);
v___f_882_ = lean_alloc_closure((void*)(l_Std_Rxi_Iterator_instIteratorLoop___redArg___lam__2___boxed), 9, 3);
lean_closure_set(v___f_882_, 0, v_toPure_881_);
lean_closure_set(v___f_882_, 1, v_inst_875_);
lean_closure_set(v___f_882_, 2, v_toBind_880_);
return v___f_882_;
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
