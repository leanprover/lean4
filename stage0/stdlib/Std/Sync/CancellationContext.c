// Lean compiler output
// Module: Std.Sync.CancellationContext
// Imports: public import Std.Sync.CancellationToken public import Init.Data.Ord.UInt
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
uint8_t lean_uint64_dec_lt(uint64_t, uint64_t);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Std_CancellationToken_cancel(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
lean_object* l_Prod_map___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Std_CancellationToken_wait(lean_object*);
lean_object* lean_io_basemutex_lock(lean_object*);
lean_object* lean_io_basemutex_unlock(lean_object*);
lean_object* l_Std_CancellationToken_selector(lean_object*);
lean_object* l_Std_CancellationToken_getCancellationReason(lean_object*);
uint8_t l_Std_CancellationToken_isCancelled(lean_object*);
lean_object* l_Std_CancellationToken_new();
lean_object* l_Std_Mutex_new___redArg(lean_object*);
uint64_t lean_uint64_add(uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Std_CancellationContext_new_spec__0___redArg(uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Std_CancellationContext_new_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CancellationContext_new();
LEAN_EXPORT lean_object* l_Std_CancellationContext_new___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Std_CancellationContext_new_spec__0(lean_object*, uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Std_CancellationContext_new_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_CancellationContext_fork_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_CancellationContext_fork_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_CancellationContext_fork_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_CancellationContext_fork_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Std_CancellationContext_fork_spec__0___redArg(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Std_CancellationContext_fork_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_fork_spec__1___lam__1(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_fork_spec__1___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_fork_spec__1___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_fork_spec__1___lam__0___boxed(lean_object*);
static const lean_closure_object l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_fork_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_fork_spec__1___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_fork_spec__1___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_fork_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_fork_spec__1(uint64_t, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_fork_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CancellationContext_fork___lam__0(lean_object*, uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CancellationContext_fork___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CancellationContext_fork(lean_object*);
LEAN_EXPORT lean_object* l_Std_CancellationContext_fork___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Std_CancellationContext_fork_spec__0(lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Std_CancellationContext_fork_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__1___redArg(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__0___redArg(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren(lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__0(lean_object*, lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__1(lean_object*, uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_cancel_spec__0___lam__1(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_cancel_spec__0___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_cancel_spec__0(uint64_t, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_cancel_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CancellationContext_cancel___lam__0(uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CancellationContext_cancel___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CancellationContext_cancel(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CancellationContext_cancel___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_CancellationContext_isCancelled(lean_object*);
LEAN_EXPORT lean_object* l_Std_CancellationContext_isCancelled___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CancellationContext_getCancellationReason(lean_object*);
LEAN_EXPORT lean_object* l_Std_CancellationContext_getCancellationReason___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_CancellationContext_done(lean_object*);
LEAN_EXPORT lean_object* l_Std_CancellationContext_done___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CancellationContext_doneSelector(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_CancellationContext_0__Std_CancellationContext_countAliveTokensRec(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_countAliveTokensRec_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_countAliveTokensRec_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_CancellationContext_0__Std_CancellationContext_countAliveTokensRec___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_countAliveTokensRec_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_countAliveTokensRec_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CancellationContext_countAliveTokens___lam__0(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_CancellationContext_countAliveTokens___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CancellationContext_countAliveTokens(lean_object*);
LEAN_EXPORT lean_object* l_Std_CancellationContext_countAliveTokens___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Std_CancellationContext_new_spec__0___redArg(uint64_t v_k_1_, lean_object* v_v_2_, lean_object* v_t_3_){
_start:
{
if (!lean_is_scalar(v_t_3_))
{
lean_object* v_size_4_; lean_object* v_k_5_; lean_object* v_v_6_; lean_object* v_l_7_; lean_object* v_r_8_; lean_object* v___x_10_; uint8_t v_isShared_11_; uint8_t v_isSharedCheck_274_; 
v_size_4_ = lean_ctor_get(v_t_3_, 0);
v_k_5_ = lean_ctor_get(v_t_3_, 1);
v_v_6_ = lean_ctor_get(v_t_3_, 2);
v_l_7_ = lean_ctor_get(v_t_3_, 3);
v_r_8_ = lean_ctor_get(v_t_3_, 4);
v_isSharedCheck_274_ = !lean_is_exclusive(v_t_3_);
if (v_isSharedCheck_274_ == 0)
{
v___x_10_ = v_t_3_;
v_isShared_11_ = v_isSharedCheck_274_;
goto v_resetjp_9_;
}
else
{
lean_inc(v_r_8_);
lean_inc(v_l_7_);
lean_inc(v_v_6_);
lean_inc(v_k_5_);
lean_inc(v_size_4_);
lean_dec(v_t_3_);
v___x_10_ = lean_box(0);
v_isShared_11_ = v_isSharedCheck_274_;
goto v_resetjp_9_;
}
v_resetjp_9_:
{
uint64_t v___x_12_; uint8_t v___x_13_; 
v___x_12_ = lean_unbox_uint64(v_k_5_);
v___x_13_ = lean_uint64_dec_lt(v_k_1_, v___x_12_);
if (v___x_13_ == 0)
{
uint64_t v___x_14_; uint8_t v___x_15_; 
v___x_14_ = lean_unbox_uint64(v_k_5_);
v___x_15_ = lean_uint64_dec_eq(v_k_1_, v___x_14_);
if (v___x_15_ == 0)
{
lean_object* v_impl_16_; lean_object* v___x_17_; 
lean_dec(v_size_4_);
v_impl_16_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Std_CancellationContext_new_spec__0___redArg(v_k_1_, v_v_2_, v_r_8_);
v___x_17_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_7_))
{
lean_object* v_size_18_; lean_object* v_size_19_; lean_object* v_k_20_; lean_object* v_v_21_; lean_object* v_l_22_; lean_object* v_r_23_; lean_object* v___x_24_; lean_object* v___x_25_; uint8_t v___x_26_; 
v_size_18_ = lean_ctor_get(v_l_7_, 0);
v_size_19_ = lean_ctor_get(v_impl_16_, 0);
v_k_20_ = lean_ctor_get(v_impl_16_, 1);
v_v_21_ = lean_ctor_get(v_impl_16_, 2);
v_l_22_ = lean_ctor_get(v_impl_16_, 3);
lean_inc(v_l_22_);
v_r_23_ = lean_ctor_get(v_impl_16_, 4);
v___x_24_ = lean_unsigned_to_nat(3u);
v___x_25_ = lean_nat_mul(v___x_24_, v_size_18_);
v___x_26_ = lean_nat_dec_lt(v___x_25_, v_size_19_);
lean_dec(v___x_25_);
if (v___x_26_ == 0)
{
lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_30_; 
lean_dec(v_l_22_);
v___x_27_ = lean_nat_add(v___x_17_, v_size_18_);
v___x_28_ = lean_nat_add(v___x_27_, v_size_19_);
lean_dec(v___x_27_);
if (v_isShared_11_ == 0)
{
lean_ctor_set(v___x_10_, 4, v_impl_16_);
lean_ctor_set(v___x_10_, 0, v___x_28_);
v___x_30_ = v___x_10_;
goto v_reusejp_29_;
}
else
{
lean_object* v_reuseFailAlloc_31_; 
v_reuseFailAlloc_31_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_31_, 0, v___x_28_);
lean_ctor_set(v_reuseFailAlloc_31_, 1, v_k_5_);
lean_ctor_set(v_reuseFailAlloc_31_, 2, v_v_6_);
lean_ctor_set(v_reuseFailAlloc_31_, 3, v_l_7_);
lean_ctor_set(v_reuseFailAlloc_31_, 4, v_impl_16_);
v___x_30_ = v_reuseFailAlloc_31_;
goto v_reusejp_29_;
}
v_reusejp_29_:
{
return v___x_30_;
}
}
else
{
lean_object* v___x_33_; uint8_t v_isShared_34_; uint8_t v_isSharedCheck_86_; 
lean_inc(v_r_23_);
lean_inc(v_v_21_);
lean_inc(v_k_20_);
lean_inc(v_size_19_);
v_isSharedCheck_86_ = !lean_is_exclusive(v_impl_16_);
if (v_isSharedCheck_86_ == 0)
{
lean_object* v_unused_87_; lean_object* v_unused_88_; lean_object* v_unused_89_; lean_object* v_unused_90_; lean_object* v_unused_91_; 
v_unused_87_ = lean_ctor_get(v_impl_16_, 4);
lean_dec(v_unused_87_);
v_unused_88_ = lean_ctor_get(v_impl_16_, 3);
lean_dec(v_unused_88_);
v_unused_89_ = lean_ctor_get(v_impl_16_, 2);
lean_dec(v_unused_89_);
v_unused_90_ = lean_ctor_get(v_impl_16_, 1);
lean_dec(v_unused_90_);
v_unused_91_ = lean_ctor_get(v_impl_16_, 0);
lean_dec(v_unused_91_);
v___x_33_ = v_impl_16_;
v_isShared_34_ = v_isSharedCheck_86_;
goto v_resetjp_32_;
}
else
{
lean_dec(v_impl_16_);
v___x_33_ = lean_box(0);
v_isShared_34_ = v_isSharedCheck_86_;
goto v_resetjp_32_;
}
v_resetjp_32_:
{
lean_object* v_size_35_; lean_object* v_k_36_; lean_object* v_v_37_; lean_object* v_l_38_; lean_object* v_r_39_; lean_object* v_size_40_; lean_object* v___x_41_; lean_object* v___x_42_; uint8_t v___x_43_; 
v_size_35_ = lean_ctor_get(v_l_22_, 0);
v_k_36_ = lean_ctor_get(v_l_22_, 1);
v_v_37_ = lean_ctor_get(v_l_22_, 2);
v_l_38_ = lean_ctor_get(v_l_22_, 3);
v_r_39_ = lean_ctor_get(v_l_22_, 4);
v_size_40_ = lean_ctor_get(v_r_23_, 0);
v___x_41_ = lean_unsigned_to_nat(2u);
v___x_42_ = lean_nat_mul(v___x_41_, v_size_40_);
v___x_43_ = lean_nat_dec_lt(v_size_35_, v___x_42_);
lean_dec(v___x_42_);
if (v___x_43_ == 0)
{
lean_object* v___x_45_; uint8_t v_isShared_46_; uint8_t v_isSharedCheck_71_; 
lean_inc(v_r_39_);
lean_inc(v_l_38_);
lean_inc(v_v_37_);
lean_inc(v_k_36_);
v_isSharedCheck_71_ = !lean_is_exclusive(v_l_22_);
if (v_isSharedCheck_71_ == 0)
{
lean_object* v_unused_72_; lean_object* v_unused_73_; lean_object* v_unused_74_; lean_object* v_unused_75_; lean_object* v_unused_76_; 
v_unused_72_ = lean_ctor_get(v_l_22_, 4);
lean_dec(v_unused_72_);
v_unused_73_ = lean_ctor_get(v_l_22_, 3);
lean_dec(v_unused_73_);
v_unused_74_ = lean_ctor_get(v_l_22_, 2);
lean_dec(v_unused_74_);
v_unused_75_ = lean_ctor_get(v_l_22_, 1);
lean_dec(v_unused_75_);
v_unused_76_ = lean_ctor_get(v_l_22_, 0);
lean_dec(v_unused_76_);
v___x_45_ = v_l_22_;
v_isShared_46_ = v_isSharedCheck_71_;
goto v_resetjp_44_;
}
else
{
lean_dec(v_l_22_);
v___x_45_ = lean_box(0);
v_isShared_46_ = v_isSharedCheck_71_;
goto v_resetjp_44_;
}
v_resetjp_44_:
{
lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___y_50_; lean_object* v___y_51_; lean_object* v___y_52_; lean_object* v___y_61_; 
v___x_47_ = lean_nat_add(v___x_17_, v_size_18_);
v___x_48_ = lean_nat_add(v___x_47_, v_size_19_);
lean_dec(v_size_19_);
if (!lean_is_scalar(v_l_38_))
{
lean_object* v_size_69_; 
v_size_69_ = lean_ctor_get(v_l_38_, 0);
lean_inc(v_size_69_);
v___y_61_ = v_size_69_;
goto v___jp_60_;
}
else
{
lean_object* v___x_70_; 
v___x_70_ = lean_unsigned_to_nat(0u);
v___y_61_ = v___x_70_;
goto v___jp_60_;
}
v___jp_49_:
{
lean_object* v___x_53_; lean_object* v___x_55_; 
v___x_53_ = lean_nat_add(v___y_50_, v___y_52_);
lean_dec(v___y_52_);
lean_dec(v___y_50_);
if (v_isShared_46_ == 0)
{
lean_ctor_set(v___x_45_, 4, v_r_23_);
lean_ctor_set(v___x_45_, 3, v_r_39_);
lean_ctor_set(v___x_45_, 2, v_v_21_);
lean_ctor_set(v___x_45_, 1, v_k_20_);
lean_ctor_set(v___x_45_, 0, v___x_53_);
v___x_55_ = v___x_45_;
goto v_reusejp_54_;
}
else
{
lean_object* v_reuseFailAlloc_59_; 
v_reuseFailAlloc_59_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_59_, 0, v___x_53_);
lean_ctor_set(v_reuseFailAlloc_59_, 1, v_k_20_);
lean_ctor_set(v_reuseFailAlloc_59_, 2, v_v_21_);
lean_ctor_set(v_reuseFailAlloc_59_, 3, v_r_39_);
lean_ctor_set(v_reuseFailAlloc_59_, 4, v_r_23_);
v___x_55_ = v_reuseFailAlloc_59_;
goto v_reusejp_54_;
}
v_reusejp_54_:
{
lean_object* v___x_57_; 
if (v_isShared_34_ == 0)
{
lean_ctor_set(v___x_33_, 4, v___x_55_);
lean_ctor_set(v___x_33_, 3, v___y_51_);
lean_ctor_set(v___x_33_, 2, v_v_37_);
lean_ctor_set(v___x_33_, 1, v_k_36_);
lean_ctor_set(v___x_33_, 0, v___x_48_);
v___x_57_ = v___x_33_;
goto v_reusejp_56_;
}
else
{
lean_object* v_reuseFailAlloc_58_; 
v_reuseFailAlloc_58_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_58_, 0, v___x_48_);
lean_ctor_set(v_reuseFailAlloc_58_, 1, v_k_36_);
lean_ctor_set(v_reuseFailAlloc_58_, 2, v_v_37_);
lean_ctor_set(v_reuseFailAlloc_58_, 3, v___y_51_);
lean_ctor_set(v_reuseFailAlloc_58_, 4, v___x_55_);
v___x_57_ = v_reuseFailAlloc_58_;
goto v_reusejp_56_;
}
v_reusejp_56_:
{
return v___x_57_;
}
}
}
v___jp_60_:
{
lean_object* v___x_62_; lean_object* v___x_64_; 
v___x_62_ = lean_nat_add(v___x_47_, v___y_61_);
lean_dec(v___y_61_);
lean_dec(v___x_47_);
if (v_isShared_11_ == 0)
{
lean_ctor_set(v___x_10_, 4, v_l_38_);
lean_ctor_set(v___x_10_, 0, v___x_62_);
v___x_64_ = v___x_10_;
goto v_reusejp_63_;
}
else
{
lean_object* v_reuseFailAlloc_68_; 
v_reuseFailAlloc_68_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_68_, 0, v___x_62_);
lean_ctor_set(v_reuseFailAlloc_68_, 1, v_k_5_);
lean_ctor_set(v_reuseFailAlloc_68_, 2, v_v_6_);
lean_ctor_set(v_reuseFailAlloc_68_, 3, v_l_7_);
lean_ctor_set(v_reuseFailAlloc_68_, 4, v_l_38_);
v___x_64_ = v_reuseFailAlloc_68_;
goto v_reusejp_63_;
}
v_reusejp_63_:
{
lean_object* v___x_65_; 
v___x_65_ = lean_nat_add(v___x_17_, v_size_40_);
if (!lean_is_scalar(v_r_39_))
{
lean_object* v_size_66_; 
v_size_66_ = lean_ctor_get(v_r_39_, 0);
lean_inc(v_size_66_);
v___y_50_ = v___x_65_;
v___y_51_ = v___x_64_;
v___y_52_ = v_size_66_;
goto v___jp_49_;
}
else
{
lean_object* v___x_67_; 
v___x_67_ = lean_unsigned_to_nat(0u);
v___y_50_ = v___x_65_;
v___y_51_ = v___x_64_;
v___y_52_ = v___x_67_;
goto v___jp_49_;
}
}
}
}
}
else
{
lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_81_; 
v___x_77_ = lean_nat_add(v___x_17_, v_size_18_);
v___x_78_ = lean_nat_add(v___x_77_, v_size_19_);
lean_dec(v_size_19_);
v___x_79_ = lean_nat_add(v___x_77_, v_size_35_);
lean_dec(v___x_77_);
if (v_isShared_34_ == 0)
{
lean_ctor_set(v___x_33_, 4, v_l_22_);
lean_ctor_set(v___x_33_, 3, v_l_7_);
lean_ctor_set(v___x_33_, 2, v_v_6_);
lean_ctor_set(v___x_33_, 1, v_k_5_);
lean_ctor_set(v___x_33_, 0, v___x_79_);
v___x_81_ = v___x_33_;
goto v_reusejp_80_;
}
else
{
lean_object* v_reuseFailAlloc_85_; 
v_reuseFailAlloc_85_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_85_, 0, v___x_79_);
lean_ctor_set(v_reuseFailAlloc_85_, 1, v_k_5_);
lean_ctor_set(v_reuseFailAlloc_85_, 2, v_v_6_);
lean_ctor_set(v_reuseFailAlloc_85_, 3, v_l_7_);
lean_ctor_set(v_reuseFailAlloc_85_, 4, v_l_22_);
v___x_81_ = v_reuseFailAlloc_85_;
goto v_reusejp_80_;
}
v_reusejp_80_:
{
lean_object* v___x_83_; 
if (v_isShared_11_ == 0)
{
lean_ctor_set(v___x_10_, 4, v_r_23_);
lean_ctor_set(v___x_10_, 3, v___x_81_);
lean_ctor_set(v___x_10_, 2, v_v_21_);
lean_ctor_set(v___x_10_, 1, v_k_20_);
lean_ctor_set(v___x_10_, 0, v___x_78_);
v___x_83_ = v___x_10_;
goto v_reusejp_82_;
}
else
{
lean_object* v_reuseFailAlloc_84_; 
v_reuseFailAlloc_84_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_84_, 0, v___x_78_);
lean_ctor_set(v_reuseFailAlloc_84_, 1, v_k_20_);
lean_ctor_set(v_reuseFailAlloc_84_, 2, v_v_21_);
lean_ctor_set(v_reuseFailAlloc_84_, 3, v___x_81_);
lean_ctor_set(v_reuseFailAlloc_84_, 4, v_r_23_);
v___x_83_ = v_reuseFailAlloc_84_;
goto v_reusejp_82_;
}
v_reusejp_82_:
{
return v___x_83_;
}
}
}
}
}
}
else
{
lean_object* v_l_92_; 
v_l_92_ = lean_ctor_get(v_impl_16_, 3);
lean_inc(v_l_92_);
if (!lean_is_scalar(v_l_92_))
{
lean_object* v_r_93_; lean_object* v_k_94_; lean_object* v_v_95_; lean_object* v___x_97_; uint8_t v_isShared_98_; uint8_t v_isSharedCheck_118_; 
v_r_93_ = lean_ctor_get(v_impl_16_, 4);
v_k_94_ = lean_ctor_get(v_impl_16_, 1);
v_v_95_ = lean_ctor_get(v_impl_16_, 2);
v_isSharedCheck_118_ = !lean_is_exclusive(v_impl_16_);
if (v_isSharedCheck_118_ == 0)
{
lean_object* v_unused_119_; lean_object* v_unused_120_; 
v_unused_119_ = lean_ctor_get(v_impl_16_, 3);
lean_dec(v_unused_119_);
v_unused_120_ = lean_ctor_get(v_impl_16_, 0);
lean_dec(v_unused_120_);
v___x_97_ = v_impl_16_;
v_isShared_98_ = v_isSharedCheck_118_;
goto v_resetjp_96_;
}
else
{
lean_inc(v_r_93_);
lean_inc(v_v_95_);
lean_inc(v_k_94_);
lean_dec(v_impl_16_);
v___x_97_ = lean_box(0);
v_isShared_98_ = v_isSharedCheck_118_;
goto v_resetjp_96_;
}
v_resetjp_96_:
{
lean_object* v_k_99_; lean_object* v_v_100_; lean_object* v___x_102_; uint8_t v_isShared_103_; uint8_t v_isSharedCheck_114_; 
v_k_99_ = lean_ctor_get(v_l_92_, 1);
v_v_100_ = lean_ctor_get(v_l_92_, 2);
v_isSharedCheck_114_ = !lean_is_exclusive(v_l_92_);
if (v_isSharedCheck_114_ == 0)
{
lean_object* v_unused_115_; lean_object* v_unused_116_; lean_object* v_unused_117_; 
v_unused_115_ = lean_ctor_get(v_l_92_, 4);
lean_dec(v_unused_115_);
v_unused_116_ = lean_ctor_get(v_l_92_, 3);
lean_dec(v_unused_116_);
v_unused_117_ = lean_ctor_get(v_l_92_, 0);
lean_dec(v_unused_117_);
v___x_102_ = v_l_92_;
v_isShared_103_ = v_isSharedCheck_114_;
goto v_resetjp_101_;
}
else
{
lean_inc(v_v_100_);
lean_inc(v_k_99_);
lean_dec(v_l_92_);
v___x_102_ = lean_box(0);
v_isShared_103_ = v_isSharedCheck_114_;
goto v_resetjp_101_;
}
v_resetjp_101_:
{
lean_object* v___x_104_; lean_object* v___x_106_; 
v___x_104_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_93_, 2);
if (v_isShared_103_ == 0)
{
lean_ctor_set(v___x_102_, 4, v_r_93_);
lean_ctor_set(v___x_102_, 3, v_r_93_);
lean_ctor_set(v___x_102_, 2, v_v_6_);
lean_ctor_set(v___x_102_, 1, v_k_5_);
lean_ctor_set(v___x_102_, 0, v___x_17_);
v___x_106_ = v___x_102_;
goto v_reusejp_105_;
}
else
{
lean_object* v_reuseFailAlloc_113_; 
v_reuseFailAlloc_113_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_113_, 0, v___x_17_);
lean_ctor_set(v_reuseFailAlloc_113_, 1, v_k_5_);
lean_ctor_set(v_reuseFailAlloc_113_, 2, v_v_6_);
lean_ctor_set(v_reuseFailAlloc_113_, 3, v_r_93_);
lean_ctor_set(v_reuseFailAlloc_113_, 4, v_r_93_);
v___x_106_ = v_reuseFailAlloc_113_;
goto v_reusejp_105_;
}
v_reusejp_105_:
{
lean_object* v___x_108_; 
lean_inc(v_r_93_);
if (v_isShared_98_ == 0)
{
lean_ctor_set(v___x_97_, 3, v_r_93_);
lean_ctor_set(v___x_97_, 0, v___x_17_);
v___x_108_ = v___x_97_;
goto v_reusejp_107_;
}
else
{
lean_object* v_reuseFailAlloc_112_; 
v_reuseFailAlloc_112_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_112_, 0, v___x_17_);
lean_ctor_set(v_reuseFailAlloc_112_, 1, v_k_94_);
lean_ctor_set(v_reuseFailAlloc_112_, 2, v_v_95_);
lean_ctor_set(v_reuseFailAlloc_112_, 3, v_r_93_);
lean_ctor_set(v_reuseFailAlloc_112_, 4, v_r_93_);
v___x_108_ = v_reuseFailAlloc_112_;
goto v_reusejp_107_;
}
v_reusejp_107_:
{
lean_object* v___x_110_; 
if (v_isShared_11_ == 0)
{
lean_ctor_set(v___x_10_, 4, v___x_108_);
lean_ctor_set(v___x_10_, 3, v___x_106_);
lean_ctor_set(v___x_10_, 2, v_v_100_);
lean_ctor_set(v___x_10_, 1, v_k_99_);
lean_ctor_set(v___x_10_, 0, v___x_104_);
v___x_110_ = v___x_10_;
goto v_reusejp_109_;
}
else
{
lean_object* v_reuseFailAlloc_111_; 
v_reuseFailAlloc_111_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_111_, 0, v___x_104_);
lean_ctor_set(v_reuseFailAlloc_111_, 1, v_k_99_);
lean_ctor_set(v_reuseFailAlloc_111_, 2, v_v_100_);
lean_ctor_set(v_reuseFailAlloc_111_, 3, v___x_106_);
lean_ctor_set(v_reuseFailAlloc_111_, 4, v___x_108_);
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
else
{
lean_object* v_r_121_; 
v_r_121_ = lean_ctor_get(v_impl_16_, 4);
lean_inc(v_r_121_);
if (!lean_is_scalar(v_r_121_))
{
lean_object* v_k_122_; lean_object* v_v_123_; lean_object* v___x_125_; uint8_t v_isShared_126_; uint8_t v_isSharedCheck_134_; 
v_k_122_ = lean_ctor_get(v_impl_16_, 1);
v_v_123_ = lean_ctor_get(v_impl_16_, 2);
v_isSharedCheck_134_ = !lean_is_exclusive(v_impl_16_);
if (v_isSharedCheck_134_ == 0)
{
lean_object* v_unused_135_; lean_object* v_unused_136_; lean_object* v_unused_137_; 
v_unused_135_ = lean_ctor_get(v_impl_16_, 4);
lean_dec(v_unused_135_);
v_unused_136_ = lean_ctor_get(v_impl_16_, 3);
lean_dec(v_unused_136_);
v_unused_137_ = lean_ctor_get(v_impl_16_, 0);
lean_dec(v_unused_137_);
v___x_125_ = v_impl_16_;
v_isShared_126_ = v_isSharedCheck_134_;
goto v_resetjp_124_;
}
else
{
lean_inc(v_v_123_);
lean_inc(v_k_122_);
lean_dec(v_impl_16_);
v___x_125_ = lean_box(0);
v_isShared_126_ = v_isSharedCheck_134_;
goto v_resetjp_124_;
}
v_resetjp_124_:
{
lean_object* v___x_127_; lean_object* v___x_129_; 
v___x_127_ = lean_unsigned_to_nat(3u);
if (v_isShared_126_ == 0)
{
lean_ctor_set(v___x_125_, 4, v_l_92_);
lean_ctor_set(v___x_125_, 2, v_v_6_);
lean_ctor_set(v___x_125_, 1, v_k_5_);
lean_ctor_set(v___x_125_, 0, v___x_17_);
v___x_129_ = v___x_125_;
goto v_reusejp_128_;
}
else
{
lean_object* v_reuseFailAlloc_133_; 
v_reuseFailAlloc_133_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_133_, 0, v___x_17_);
lean_ctor_set(v_reuseFailAlloc_133_, 1, v_k_5_);
lean_ctor_set(v_reuseFailAlloc_133_, 2, v_v_6_);
lean_ctor_set(v_reuseFailAlloc_133_, 3, v_l_92_);
lean_ctor_set(v_reuseFailAlloc_133_, 4, v_l_92_);
v___x_129_ = v_reuseFailAlloc_133_;
goto v_reusejp_128_;
}
v_reusejp_128_:
{
lean_object* v___x_131_; 
if (v_isShared_11_ == 0)
{
lean_ctor_set(v___x_10_, 4, v_r_121_);
lean_ctor_set(v___x_10_, 3, v___x_129_);
lean_ctor_set(v___x_10_, 2, v_v_123_);
lean_ctor_set(v___x_10_, 1, v_k_122_);
lean_ctor_set(v___x_10_, 0, v___x_127_);
v___x_131_ = v___x_10_;
goto v_reusejp_130_;
}
else
{
lean_object* v_reuseFailAlloc_132_; 
v_reuseFailAlloc_132_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_132_, 0, v___x_127_);
lean_ctor_set(v_reuseFailAlloc_132_, 1, v_k_122_);
lean_ctor_set(v_reuseFailAlloc_132_, 2, v_v_123_);
lean_ctor_set(v_reuseFailAlloc_132_, 3, v___x_129_);
lean_ctor_set(v_reuseFailAlloc_132_, 4, v_r_121_);
v___x_131_ = v_reuseFailAlloc_132_;
goto v_reusejp_130_;
}
v_reusejp_130_:
{
return v___x_131_;
}
}
}
}
else
{
lean_object* v___x_138_; lean_object* v___x_140_; 
v___x_138_ = lean_unsigned_to_nat(2u);
if (v_isShared_11_ == 0)
{
lean_ctor_set(v___x_10_, 4, v_impl_16_);
lean_ctor_set(v___x_10_, 3, v_r_121_);
lean_ctor_set(v___x_10_, 0, v___x_138_);
v___x_140_ = v___x_10_;
goto v_reusejp_139_;
}
else
{
lean_object* v_reuseFailAlloc_141_; 
v_reuseFailAlloc_141_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_141_, 0, v___x_138_);
lean_ctor_set(v_reuseFailAlloc_141_, 1, v_k_5_);
lean_ctor_set(v_reuseFailAlloc_141_, 2, v_v_6_);
lean_ctor_set(v_reuseFailAlloc_141_, 3, v_r_121_);
lean_ctor_set(v_reuseFailAlloc_141_, 4, v_impl_16_);
v___x_140_ = v_reuseFailAlloc_141_;
goto v_reusejp_139_;
}
v_reusejp_139_:
{
return v___x_140_;
}
}
}
}
}
else
{
lean_object* v___x_142_; lean_object* v___x_144_; 
lean_dec(v_v_6_);
lean_dec(v_k_5_);
v___x_142_ = lean_box_uint64(v_k_1_);
if (v_isShared_11_ == 0)
{
lean_ctor_set(v___x_10_, 2, v_v_2_);
lean_ctor_set(v___x_10_, 1, v___x_142_);
v___x_144_ = v___x_10_;
goto v_reusejp_143_;
}
else
{
lean_object* v_reuseFailAlloc_145_; 
v_reuseFailAlloc_145_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_145_, 0, v_size_4_);
lean_ctor_set(v_reuseFailAlloc_145_, 1, v___x_142_);
lean_ctor_set(v_reuseFailAlloc_145_, 2, v_v_2_);
lean_ctor_set(v_reuseFailAlloc_145_, 3, v_l_7_);
lean_ctor_set(v_reuseFailAlloc_145_, 4, v_r_8_);
v___x_144_ = v_reuseFailAlloc_145_;
goto v_reusejp_143_;
}
v_reusejp_143_:
{
return v___x_144_;
}
}
}
else
{
lean_object* v_impl_146_; lean_object* v___x_147_; 
lean_dec(v_size_4_);
v_impl_146_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Std_CancellationContext_new_spec__0___redArg(v_k_1_, v_v_2_, v_l_7_);
v___x_147_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_8_))
{
lean_object* v_size_148_; lean_object* v_size_149_; lean_object* v_k_150_; lean_object* v_v_151_; lean_object* v_l_152_; lean_object* v_r_153_; lean_object* v___x_154_; lean_object* v___x_155_; uint8_t v___x_156_; 
v_size_148_ = lean_ctor_get(v_r_8_, 0);
v_size_149_ = lean_ctor_get(v_impl_146_, 0);
v_k_150_ = lean_ctor_get(v_impl_146_, 1);
v_v_151_ = lean_ctor_get(v_impl_146_, 2);
v_l_152_ = lean_ctor_get(v_impl_146_, 3);
v_r_153_ = lean_ctor_get(v_impl_146_, 4);
lean_inc(v_r_153_);
v___x_154_ = lean_unsigned_to_nat(3u);
v___x_155_ = lean_nat_mul(v___x_154_, v_size_148_);
v___x_156_ = lean_nat_dec_lt(v___x_155_, v_size_149_);
lean_dec(v___x_155_);
if (v___x_156_ == 0)
{
lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_160_; 
lean_dec(v_r_153_);
v___x_157_ = lean_nat_add(v___x_147_, v_size_149_);
v___x_158_ = lean_nat_add(v___x_157_, v_size_148_);
lean_dec(v___x_157_);
if (v_isShared_11_ == 0)
{
lean_ctor_set(v___x_10_, 3, v_impl_146_);
lean_ctor_set(v___x_10_, 0, v___x_158_);
v___x_160_ = v___x_10_;
goto v_reusejp_159_;
}
else
{
lean_object* v_reuseFailAlloc_161_; 
v_reuseFailAlloc_161_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_161_, 0, v___x_158_);
lean_ctor_set(v_reuseFailAlloc_161_, 1, v_k_5_);
lean_ctor_set(v_reuseFailAlloc_161_, 2, v_v_6_);
lean_ctor_set(v_reuseFailAlloc_161_, 3, v_impl_146_);
lean_ctor_set(v_reuseFailAlloc_161_, 4, v_r_8_);
v___x_160_ = v_reuseFailAlloc_161_;
goto v_reusejp_159_;
}
v_reusejp_159_:
{
return v___x_160_;
}
}
else
{
lean_object* v___x_163_; uint8_t v_isShared_164_; uint8_t v_isSharedCheck_218_; 
lean_inc(v_l_152_);
lean_inc(v_v_151_);
lean_inc(v_k_150_);
lean_inc(v_size_149_);
v_isSharedCheck_218_ = !lean_is_exclusive(v_impl_146_);
if (v_isSharedCheck_218_ == 0)
{
lean_object* v_unused_219_; lean_object* v_unused_220_; lean_object* v_unused_221_; lean_object* v_unused_222_; lean_object* v_unused_223_; 
v_unused_219_ = lean_ctor_get(v_impl_146_, 4);
lean_dec(v_unused_219_);
v_unused_220_ = lean_ctor_get(v_impl_146_, 3);
lean_dec(v_unused_220_);
v_unused_221_ = lean_ctor_get(v_impl_146_, 2);
lean_dec(v_unused_221_);
v_unused_222_ = lean_ctor_get(v_impl_146_, 1);
lean_dec(v_unused_222_);
v_unused_223_ = lean_ctor_get(v_impl_146_, 0);
lean_dec(v_unused_223_);
v___x_163_ = v_impl_146_;
v_isShared_164_ = v_isSharedCheck_218_;
goto v_resetjp_162_;
}
else
{
lean_dec(v_impl_146_);
v___x_163_ = lean_box(0);
v_isShared_164_ = v_isSharedCheck_218_;
goto v_resetjp_162_;
}
v_resetjp_162_:
{
lean_object* v_size_165_; lean_object* v_size_166_; lean_object* v_k_167_; lean_object* v_v_168_; lean_object* v_l_169_; lean_object* v_r_170_; lean_object* v___x_171_; lean_object* v___x_172_; uint8_t v___x_173_; 
v_size_165_ = lean_ctor_get(v_l_152_, 0);
v_size_166_ = lean_ctor_get(v_r_153_, 0);
v_k_167_ = lean_ctor_get(v_r_153_, 1);
v_v_168_ = lean_ctor_get(v_r_153_, 2);
v_l_169_ = lean_ctor_get(v_r_153_, 3);
v_r_170_ = lean_ctor_get(v_r_153_, 4);
v___x_171_ = lean_unsigned_to_nat(2u);
v___x_172_ = lean_nat_mul(v___x_171_, v_size_165_);
v___x_173_ = lean_nat_dec_lt(v_size_166_, v___x_172_);
lean_dec(v___x_172_);
if (v___x_173_ == 0)
{
lean_object* v___x_175_; uint8_t v_isShared_176_; uint8_t v_isSharedCheck_202_; 
lean_inc(v_r_170_);
lean_inc(v_l_169_);
lean_inc(v_v_168_);
lean_inc(v_k_167_);
v_isSharedCheck_202_ = !lean_is_exclusive(v_r_153_);
if (v_isSharedCheck_202_ == 0)
{
lean_object* v_unused_203_; lean_object* v_unused_204_; lean_object* v_unused_205_; lean_object* v_unused_206_; lean_object* v_unused_207_; 
v_unused_203_ = lean_ctor_get(v_r_153_, 4);
lean_dec(v_unused_203_);
v_unused_204_ = lean_ctor_get(v_r_153_, 3);
lean_dec(v_unused_204_);
v_unused_205_ = lean_ctor_get(v_r_153_, 2);
lean_dec(v_unused_205_);
v_unused_206_ = lean_ctor_get(v_r_153_, 1);
lean_dec(v_unused_206_);
v_unused_207_ = lean_ctor_get(v_r_153_, 0);
lean_dec(v_unused_207_);
v___x_175_ = v_r_153_;
v_isShared_176_ = v_isSharedCheck_202_;
goto v_resetjp_174_;
}
else
{
lean_dec(v_r_153_);
v___x_175_ = lean_box(0);
v_isShared_176_ = v_isSharedCheck_202_;
goto v_resetjp_174_;
}
v_resetjp_174_:
{
lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___y_180_; lean_object* v___y_181_; lean_object* v___y_182_; lean_object* v___x_190_; lean_object* v___y_192_; 
v___x_177_ = lean_nat_add(v___x_147_, v_size_149_);
lean_dec(v_size_149_);
v___x_178_ = lean_nat_add(v___x_177_, v_size_148_);
lean_dec(v___x_177_);
v___x_190_ = lean_nat_add(v___x_147_, v_size_165_);
if (!lean_is_scalar(v_l_169_))
{
lean_object* v_size_200_; 
v_size_200_ = lean_ctor_get(v_l_169_, 0);
lean_inc(v_size_200_);
v___y_192_ = v_size_200_;
goto v___jp_191_;
}
else
{
lean_object* v___x_201_; 
v___x_201_ = lean_unsigned_to_nat(0u);
v___y_192_ = v___x_201_;
goto v___jp_191_;
}
v___jp_179_:
{
lean_object* v___x_183_; lean_object* v___x_185_; 
v___x_183_ = lean_nat_add(v___y_180_, v___y_182_);
lean_dec(v___y_182_);
lean_dec(v___y_180_);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v_r_8_);
lean_ctor_set(v___x_175_, 3, v_r_170_);
lean_ctor_set(v___x_175_, 2, v_v_6_);
lean_ctor_set(v___x_175_, 1, v_k_5_);
lean_ctor_set(v___x_175_, 0, v___x_183_);
v___x_185_ = v___x_175_;
goto v_reusejp_184_;
}
else
{
lean_object* v_reuseFailAlloc_189_; 
v_reuseFailAlloc_189_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_189_, 0, v___x_183_);
lean_ctor_set(v_reuseFailAlloc_189_, 1, v_k_5_);
lean_ctor_set(v_reuseFailAlloc_189_, 2, v_v_6_);
lean_ctor_set(v_reuseFailAlloc_189_, 3, v_r_170_);
lean_ctor_set(v_reuseFailAlloc_189_, 4, v_r_8_);
v___x_185_ = v_reuseFailAlloc_189_;
goto v_reusejp_184_;
}
v_reusejp_184_:
{
lean_object* v___x_187_; 
if (v_isShared_164_ == 0)
{
lean_ctor_set(v___x_163_, 4, v___x_185_);
lean_ctor_set(v___x_163_, 3, v___y_181_);
lean_ctor_set(v___x_163_, 2, v_v_168_);
lean_ctor_set(v___x_163_, 1, v_k_167_);
lean_ctor_set(v___x_163_, 0, v___x_178_);
v___x_187_ = v___x_163_;
goto v_reusejp_186_;
}
else
{
lean_object* v_reuseFailAlloc_188_; 
v_reuseFailAlloc_188_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_188_, 0, v___x_178_);
lean_ctor_set(v_reuseFailAlloc_188_, 1, v_k_167_);
lean_ctor_set(v_reuseFailAlloc_188_, 2, v_v_168_);
lean_ctor_set(v_reuseFailAlloc_188_, 3, v___y_181_);
lean_ctor_set(v_reuseFailAlloc_188_, 4, v___x_185_);
v___x_187_ = v_reuseFailAlloc_188_;
goto v_reusejp_186_;
}
v_reusejp_186_:
{
return v___x_187_;
}
}
}
v___jp_191_:
{
lean_object* v___x_193_; lean_object* v___x_195_; 
v___x_193_ = lean_nat_add(v___x_190_, v___y_192_);
lean_dec(v___y_192_);
lean_dec(v___x_190_);
if (v_isShared_11_ == 0)
{
lean_ctor_set(v___x_10_, 4, v_l_169_);
lean_ctor_set(v___x_10_, 3, v_l_152_);
lean_ctor_set(v___x_10_, 2, v_v_151_);
lean_ctor_set(v___x_10_, 1, v_k_150_);
lean_ctor_set(v___x_10_, 0, v___x_193_);
v___x_195_ = v___x_10_;
goto v_reusejp_194_;
}
else
{
lean_object* v_reuseFailAlloc_199_; 
v_reuseFailAlloc_199_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_199_, 0, v___x_193_);
lean_ctor_set(v_reuseFailAlloc_199_, 1, v_k_150_);
lean_ctor_set(v_reuseFailAlloc_199_, 2, v_v_151_);
lean_ctor_set(v_reuseFailAlloc_199_, 3, v_l_152_);
lean_ctor_set(v_reuseFailAlloc_199_, 4, v_l_169_);
v___x_195_ = v_reuseFailAlloc_199_;
goto v_reusejp_194_;
}
v_reusejp_194_:
{
lean_object* v___x_196_; 
v___x_196_ = lean_nat_add(v___x_147_, v_size_148_);
if (!lean_is_scalar(v_r_170_))
{
lean_object* v_size_197_; 
v_size_197_ = lean_ctor_get(v_r_170_, 0);
lean_inc(v_size_197_);
v___y_180_ = v___x_196_;
v___y_181_ = v___x_195_;
v___y_182_ = v_size_197_;
goto v___jp_179_;
}
else
{
lean_object* v___x_198_; 
v___x_198_ = lean_unsigned_to_nat(0u);
v___y_180_ = v___x_196_;
v___y_181_ = v___x_195_;
v___y_182_ = v___x_198_;
goto v___jp_179_;
}
}
}
}
}
else
{
lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_213_; 
v___x_208_ = lean_nat_add(v___x_147_, v_size_149_);
lean_dec(v_size_149_);
v___x_209_ = lean_nat_add(v___x_208_, v_size_148_);
lean_dec(v___x_208_);
v___x_210_ = lean_nat_add(v___x_147_, v_size_148_);
v___x_211_ = lean_nat_add(v___x_210_, v_size_166_);
lean_dec(v___x_210_);
if (v_isShared_164_ == 0)
{
lean_ctor_set(v___x_163_, 4, v_r_8_);
lean_ctor_set(v___x_163_, 3, v_r_153_);
lean_ctor_set(v___x_163_, 2, v_v_6_);
lean_ctor_set(v___x_163_, 1, v_k_5_);
lean_ctor_set(v___x_163_, 0, v___x_211_);
v___x_213_ = v___x_163_;
goto v_reusejp_212_;
}
else
{
lean_object* v_reuseFailAlloc_217_; 
v_reuseFailAlloc_217_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_217_, 0, v___x_211_);
lean_ctor_set(v_reuseFailAlloc_217_, 1, v_k_5_);
lean_ctor_set(v_reuseFailAlloc_217_, 2, v_v_6_);
lean_ctor_set(v_reuseFailAlloc_217_, 3, v_r_153_);
lean_ctor_set(v_reuseFailAlloc_217_, 4, v_r_8_);
v___x_213_ = v_reuseFailAlloc_217_;
goto v_reusejp_212_;
}
v_reusejp_212_:
{
lean_object* v___x_215_; 
if (v_isShared_11_ == 0)
{
lean_ctor_set(v___x_10_, 4, v___x_213_);
lean_ctor_set(v___x_10_, 3, v_l_152_);
lean_ctor_set(v___x_10_, 2, v_v_151_);
lean_ctor_set(v___x_10_, 1, v_k_150_);
lean_ctor_set(v___x_10_, 0, v___x_209_);
v___x_215_ = v___x_10_;
goto v_reusejp_214_;
}
else
{
lean_object* v_reuseFailAlloc_216_; 
v_reuseFailAlloc_216_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_216_, 0, v___x_209_);
lean_ctor_set(v_reuseFailAlloc_216_, 1, v_k_150_);
lean_ctor_set(v_reuseFailAlloc_216_, 2, v_v_151_);
lean_ctor_set(v_reuseFailAlloc_216_, 3, v_l_152_);
lean_ctor_set(v_reuseFailAlloc_216_, 4, v___x_213_);
v___x_215_ = v_reuseFailAlloc_216_;
goto v_reusejp_214_;
}
v_reusejp_214_:
{
return v___x_215_;
}
}
}
}
}
}
else
{
lean_object* v_l_224_; 
v_l_224_ = lean_ctor_get(v_impl_146_, 3);
if (!lean_is_scalar(v_l_224_))
{
lean_object* v_r_225_; lean_object* v_k_226_; lean_object* v_v_227_; lean_object* v___x_229_; uint8_t v_isShared_230_; uint8_t v_isSharedCheck_238_; 
lean_inc_ref(v_l_224_);
v_r_225_ = lean_ctor_get(v_impl_146_, 4);
v_k_226_ = lean_ctor_get(v_impl_146_, 1);
v_v_227_ = lean_ctor_get(v_impl_146_, 2);
v_isSharedCheck_238_ = !lean_is_exclusive(v_impl_146_);
if (v_isSharedCheck_238_ == 0)
{
lean_object* v_unused_239_; lean_object* v_unused_240_; 
v_unused_239_ = lean_ctor_get(v_impl_146_, 3);
lean_dec(v_unused_239_);
v_unused_240_ = lean_ctor_get(v_impl_146_, 0);
lean_dec(v_unused_240_);
v___x_229_ = v_impl_146_;
v_isShared_230_ = v_isSharedCheck_238_;
goto v_resetjp_228_;
}
else
{
lean_inc(v_r_225_);
lean_inc(v_v_227_);
lean_inc(v_k_226_);
lean_dec(v_impl_146_);
v___x_229_ = lean_box(0);
v_isShared_230_ = v_isSharedCheck_238_;
goto v_resetjp_228_;
}
v_resetjp_228_:
{
lean_object* v___x_231_; lean_object* v___x_233_; 
v___x_231_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_225_);
if (v_isShared_230_ == 0)
{
lean_ctor_set(v___x_229_, 3, v_r_225_);
lean_ctor_set(v___x_229_, 2, v_v_6_);
lean_ctor_set(v___x_229_, 1, v_k_5_);
lean_ctor_set(v___x_229_, 0, v___x_147_);
v___x_233_ = v___x_229_;
goto v_reusejp_232_;
}
else
{
lean_object* v_reuseFailAlloc_237_; 
v_reuseFailAlloc_237_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_237_, 0, v___x_147_);
lean_ctor_set(v_reuseFailAlloc_237_, 1, v_k_5_);
lean_ctor_set(v_reuseFailAlloc_237_, 2, v_v_6_);
lean_ctor_set(v_reuseFailAlloc_237_, 3, v_r_225_);
lean_ctor_set(v_reuseFailAlloc_237_, 4, v_r_225_);
v___x_233_ = v_reuseFailAlloc_237_;
goto v_reusejp_232_;
}
v_reusejp_232_:
{
lean_object* v___x_235_; 
if (v_isShared_11_ == 0)
{
lean_ctor_set(v___x_10_, 4, v___x_233_);
lean_ctor_set(v___x_10_, 3, v_l_224_);
lean_ctor_set(v___x_10_, 2, v_v_227_);
lean_ctor_set(v___x_10_, 1, v_k_226_);
lean_ctor_set(v___x_10_, 0, v___x_231_);
v___x_235_ = v___x_10_;
goto v_reusejp_234_;
}
else
{
lean_object* v_reuseFailAlloc_236_; 
v_reuseFailAlloc_236_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_236_, 0, v___x_231_);
lean_ctor_set(v_reuseFailAlloc_236_, 1, v_k_226_);
lean_ctor_set(v_reuseFailAlloc_236_, 2, v_v_227_);
lean_ctor_set(v_reuseFailAlloc_236_, 3, v_l_224_);
lean_ctor_set(v_reuseFailAlloc_236_, 4, v___x_233_);
v___x_235_ = v_reuseFailAlloc_236_;
goto v_reusejp_234_;
}
v_reusejp_234_:
{
return v___x_235_;
}
}
}
}
else
{
lean_object* v_r_241_; 
v_r_241_ = lean_ctor_get(v_impl_146_, 4);
lean_inc(v_r_241_);
if (!lean_is_scalar(v_r_241_))
{
lean_object* v_k_242_; lean_object* v_v_243_; lean_object* v___x_245_; uint8_t v_isShared_246_; uint8_t v_isSharedCheck_266_; 
lean_inc(v_l_224_);
v_k_242_ = lean_ctor_get(v_impl_146_, 1);
v_v_243_ = lean_ctor_get(v_impl_146_, 2);
v_isSharedCheck_266_ = !lean_is_exclusive(v_impl_146_);
if (v_isSharedCheck_266_ == 0)
{
lean_object* v_unused_267_; lean_object* v_unused_268_; lean_object* v_unused_269_; 
v_unused_267_ = lean_ctor_get(v_impl_146_, 4);
lean_dec(v_unused_267_);
v_unused_268_ = lean_ctor_get(v_impl_146_, 3);
lean_dec(v_unused_268_);
v_unused_269_ = lean_ctor_get(v_impl_146_, 0);
lean_dec(v_unused_269_);
v___x_245_ = v_impl_146_;
v_isShared_246_ = v_isSharedCheck_266_;
goto v_resetjp_244_;
}
else
{
lean_inc(v_v_243_);
lean_inc(v_k_242_);
lean_dec(v_impl_146_);
v___x_245_ = lean_box(0);
v_isShared_246_ = v_isSharedCheck_266_;
goto v_resetjp_244_;
}
v_resetjp_244_:
{
lean_object* v_k_247_; lean_object* v_v_248_; lean_object* v___x_250_; uint8_t v_isShared_251_; uint8_t v_isSharedCheck_262_; 
v_k_247_ = lean_ctor_get(v_r_241_, 1);
v_v_248_ = lean_ctor_get(v_r_241_, 2);
v_isSharedCheck_262_ = !lean_is_exclusive(v_r_241_);
if (v_isSharedCheck_262_ == 0)
{
lean_object* v_unused_263_; lean_object* v_unused_264_; lean_object* v_unused_265_; 
v_unused_263_ = lean_ctor_get(v_r_241_, 4);
lean_dec(v_unused_263_);
v_unused_264_ = lean_ctor_get(v_r_241_, 3);
lean_dec(v_unused_264_);
v_unused_265_ = lean_ctor_get(v_r_241_, 0);
lean_dec(v_unused_265_);
v___x_250_ = v_r_241_;
v_isShared_251_ = v_isSharedCheck_262_;
goto v_resetjp_249_;
}
else
{
lean_inc(v_v_248_);
lean_inc(v_k_247_);
lean_dec(v_r_241_);
v___x_250_ = lean_box(0);
v_isShared_251_ = v_isSharedCheck_262_;
goto v_resetjp_249_;
}
v_resetjp_249_:
{
lean_object* v___x_252_; lean_object* v___x_254_; 
v___x_252_ = lean_unsigned_to_nat(3u);
if (v_isShared_251_ == 0)
{
lean_ctor_set(v___x_250_, 4, v_l_224_);
lean_ctor_set(v___x_250_, 3, v_l_224_);
lean_ctor_set(v___x_250_, 2, v_v_243_);
lean_ctor_set(v___x_250_, 1, v_k_242_);
lean_ctor_set(v___x_250_, 0, v___x_147_);
v___x_254_ = v___x_250_;
goto v_reusejp_253_;
}
else
{
lean_object* v_reuseFailAlloc_261_; 
v_reuseFailAlloc_261_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_261_, 0, v___x_147_);
lean_ctor_set(v_reuseFailAlloc_261_, 1, v_k_242_);
lean_ctor_set(v_reuseFailAlloc_261_, 2, v_v_243_);
lean_ctor_set(v_reuseFailAlloc_261_, 3, v_l_224_);
lean_ctor_set(v_reuseFailAlloc_261_, 4, v_l_224_);
v___x_254_ = v_reuseFailAlloc_261_;
goto v_reusejp_253_;
}
v_reusejp_253_:
{
lean_object* v___x_256_; 
if (v_isShared_246_ == 0)
{
lean_ctor_set(v___x_245_, 4, v_l_224_);
lean_ctor_set(v___x_245_, 2, v_v_6_);
lean_ctor_set(v___x_245_, 1, v_k_5_);
lean_ctor_set(v___x_245_, 0, v___x_147_);
v___x_256_ = v___x_245_;
goto v_reusejp_255_;
}
else
{
lean_object* v_reuseFailAlloc_260_; 
v_reuseFailAlloc_260_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_260_, 0, v___x_147_);
lean_ctor_set(v_reuseFailAlloc_260_, 1, v_k_5_);
lean_ctor_set(v_reuseFailAlloc_260_, 2, v_v_6_);
lean_ctor_set(v_reuseFailAlloc_260_, 3, v_l_224_);
lean_ctor_set(v_reuseFailAlloc_260_, 4, v_l_224_);
v___x_256_ = v_reuseFailAlloc_260_;
goto v_reusejp_255_;
}
v_reusejp_255_:
{
lean_object* v___x_258_; 
if (v_isShared_11_ == 0)
{
lean_ctor_set(v___x_10_, 4, v___x_256_);
lean_ctor_set(v___x_10_, 3, v___x_254_);
lean_ctor_set(v___x_10_, 2, v_v_248_);
lean_ctor_set(v___x_10_, 1, v_k_247_);
lean_ctor_set(v___x_10_, 0, v___x_252_);
v___x_258_ = v___x_10_;
goto v_reusejp_257_;
}
else
{
lean_object* v_reuseFailAlloc_259_; 
v_reuseFailAlloc_259_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_259_, 0, v___x_252_);
lean_ctor_set(v_reuseFailAlloc_259_, 1, v_k_247_);
lean_ctor_set(v_reuseFailAlloc_259_, 2, v_v_248_);
lean_ctor_set(v_reuseFailAlloc_259_, 3, v___x_254_);
lean_ctor_set(v_reuseFailAlloc_259_, 4, v___x_256_);
v___x_258_ = v_reuseFailAlloc_259_;
goto v_reusejp_257_;
}
v_reusejp_257_:
{
return v___x_258_;
}
}
}
}
}
}
else
{
lean_object* v___x_270_; lean_object* v___x_272_; 
v___x_270_ = lean_unsigned_to_nat(2u);
if (v_isShared_11_ == 0)
{
lean_ctor_set(v___x_10_, 4, v_r_241_);
lean_ctor_set(v___x_10_, 3, v_impl_146_);
lean_ctor_set(v___x_10_, 0, v___x_270_);
v___x_272_ = v___x_10_;
goto v_reusejp_271_;
}
else
{
lean_object* v_reuseFailAlloc_273_; 
v_reuseFailAlloc_273_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_273_, 0, v___x_270_);
lean_ctor_set(v_reuseFailAlloc_273_, 1, v_k_5_);
lean_ctor_set(v_reuseFailAlloc_273_, 2, v_v_6_);
lean_ctor_set(v_reuseFailAlloc_273_, 3, v_impl_146_);
lean_ctor_set(v_reuseFailAlloc_273_, 4, v_r_241_);
v___x_272_ = v_reuseFailAlloc_273_;
goto v_reusejp_271_;
}
v_reusejp_271_:
{
return v___x_272_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; 
v___x_275_ = lean_unsigned_to_nat(1u);
v___x_276_ = lean_box_uint64(v_k_1_);
v___x_277_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_277_, 0, v___x_275_);
lean_ctor_set(v___x_277_, 1, v___x_276_);
lean_ctor_set(v___x_277_, 2, v_v_2_);
lean_ctor_set(v___x_277_, 3, v_t_3_);
lean_ctor_set(v___x_277_, 4, v_t_3_);
return v___x_277_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Std_CancellationContext_new_spec__0___redArg___boxed(lean_object* v_k_278_, lean_object* v_v_279_, lean_object* v_t_280_){
_start:
{
uint64_t v_k_boxed_281_; lean_object* v_res_282_; 
v_k_boxed_281_ = lean_unbox_uint64(v_k_278_);
lean_dec_ref(v_k_278_);
v_res_282_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Std_CancellationContext_new_spec__0___redArg(v_k_boxed_281_, v_v_279_, v_t_280_);
return v_res_282_;
}
}
LEAN_EXPORT lean_object* l_Std_CancellationContext_new(){
_start:
{
lean_object* v___x_284_; lean_object* v___x_285_; uint64_t v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; uint64_t v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; 
v___x_284_ = l_Std_CancellationToken_new();
v___x_285_ = lean_box(1);
v___x_286_ = 0ULL;
lean_inc_ref(v___x_284_);
v___x_287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_287_, 0, v___x_284_);
lean_ctor_set(v___x_287_, 1, v___x_285_);
v___x_288_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Std_CancellationContext_new_spec__0___redArg(v___x_286_, v___x_287_, v___x_285_);
v___x_289_ = 1ULL;
v___x_290_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_290_, 0, v___x_288_);
lean_ctor_set_uint64(v___x_290_, sizeof(void*)*1, v___x_289_);
v___x_291_ = l_Std_Mutex_new___redArg(v___x_290_);
v___x_292_ = lean_box(0);
v___x_293_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v___x_293_, 0, v___x_291_);
lean_ctor_set(v___x_293_, 1, v___x_284_);
lean_ctor_set(v___x_293_, 2, v___x_292_);
lean_ctor_set_uint64(v___x_293_, sizeof(void*)*3, v___x_286_);
return v___x_293_;
}
}
LEAN_EXPORT lean_object* l_Std_CancellationContext_new___boxed(lean_object* v_a_294_){
_start:
{
lean_object* v_res_295_; 
v_res_295_ = l_Std_CancellationContext_new();
return v_res_295_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Std_CancellationContext_new_spec__0(lean_object* v_00_u03b2_296_, uint64_t v_k_297_, lean_object* v_v_298_, lean_object* v_t_299_, lean_object* v_hl_300_){
_start:
{
lean_object* v___x_301_; 
v___x_301_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Std_CancellationContext_new_spec__0___redArg(v_k_297_, v_v_298_, v_t_299_);
return v___x_301_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Std_CancellationContext_new_spec__0___boxed(lean_object* v_00_u03b2_302_, lean_object* v_k_303_, lean_object* v_v_304_, lean_object* v_t_305_, lean_object* v_hl_306_){
_start:
{
uint64_t v_k_boxed_307_; lean_object* v_res_308_; 
v_k_boxed_307_ = lean_unbox_uint64(v_k_303_);
lean_dec_ref(v_k_303_);
v_res_308_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Std_CancellationContext_new_spec__0(v_00_u03b2_302_, v_k_boxed_307_, v_v_304_, v_t_305_, v_hl_306_);
return v_res_308_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_CancellationContext_fork_spec__2___redArg(lean_object* v_mutex_309_, lean_object* v_k_310_){
_start:
{
lean_object* v_ref_312_; lean_object* v_mutex_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; 
v_ref_312_ = lean_ctor_get(v_mutex_309_, 0);
lean_inc(v_ref_312_);
v_mutex_313_ = lean_ctor_get(v_mutex_309_, 1);
lean_inc(v_mutex_313_);
lean_dec_ref(v_mutex_309_);
v___x_314_ = lean_io_basemutex_lock(v_mutex_313_);
v___x_315_ = lean_apply_2(v_k_310_, v_ref_312_, lean_box(0));
v___x_316_ = lean_io_basemutex_unlock(v_mutex_313_);
lean_dec(v_mutex_313_);
return v___x_315_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_CancellationContext_fork_spec__2___redArg___boxed(lean_object* v_mutex_317_, lean_object* v_k_318_, lean_object* v___y_319_){
_start:
{
lean_object* v_res_320_; 
v_res_320_ = l_Std_Mutex_atomically___at___00Std_CancellationContext_fork_spec__2___redArg(v_mutex_317_, v_k_318_);
return v_res_320_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_CancellationContext_fork_spec__2(lean_object* v_00_u03b1_321_, lean_object* v_00_u03b2_322_, lean_object* v_mutex_323_, lean_object* v_k_324_){
_start:
{
lean_object* v___x_326_; 
v___x_326_ = l_Std_Mutex_atomically___at___00Std_CancellationContext_fork_spec__2___redArg(v_mutex_323_, v_k_324_);
return v___x_326_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Std_CancellationContext_fork_spec__2___boxed(lean_object* v_00_u03b1_327_, lean_object* v_00_u03b2_328_, lean_object* v_mutex_329_, lean_object* v_k_330_, lean_object* v___y_331_){
_start:
{
lean_object* v_res_332_; 
v_res_332_ = l_Std_Mutex_atomically___at___00Std_CancellationContext_fork_spec__2(v_00_u03b1_327_, v_00_u03b2_328_, v_mutex_329_, v_k_330_);
return v_res_332_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Std_CancellationContext_fork_spec__0___redArg(uint64_t v_k_333_, lean_object* v_t_334_){
_start:
{
if (!lean_is_scalar(v_t_334_))
{
lean_object* v_k_335_; lean_object* v_l_336_; lean_object* v_r_337_; uint64_t v___x_338_; uint8_t v___x_339_; 
v_k_335_ = lean_ctor_get(v_t_334_, 1);
v_l_336_ = lean_ctor_get(v_t_334_, 3);
v_r_337_ = lean_ctor_get(v_t_334_, 4);
v___x_338_ = lean_unbox_uint64(v_k_335_);
v___x_339_ = lean_uint64_dec_lt(v_k_333_, v___x_338_);
if (v___x_339_ == 0)
{
uint64_t v___x_340_; uint8_t v___x_341_; 
v___x_340_ = lean_unbox_uint64(v_k_335_);
v___x_341_ = lean_uint64_dec_eq(v_k_333_, v___x_340_);
if (v___x_341_ == 0)
{
v_t_334_ = v_r_337_;
goto _start;
}
else
{
return v___x_341_;
}
}
else
{
v_t_334_ = v_l_336_;
goto _start;
}
}
else
{
uint8_t v___x_344_; 
v___x_344_ = 0;
return v___x_344_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Std_CancellationContext_fork_spec__0___redArg___boxed(lean_object* v_k_345_, lean_object* v_t_346_){
_start:
{
uint64_t v_k_boxed_347_; uint8_t v_res_348_; lean_object* v_r_349_; 
v_k_boxed_347_ = lean_unbox_uint64(v_k_345_);
lean_dec_ref(v_k_345_);
v_res_348_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Std_CancellationContext_fork_spec__0___redArg(v_k_boxed_347_, v_t_346_);
lean_dec(v_t_346_);
v_r_349_ = lean_box(v_res_348_);
return v_r_349_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_fork_spec__1___lam__1(uint64_t v___x_350_, lean_object* v_x_351_){
_start:
{
uint8_t v___x_352_; 
v___x_352_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Std_CancellationContext_fork_spec__0___redArg(v___x_350_, v_x_351_);
if (v___x_352_ == 0)
{
lean_object* v___x_353_; lean_object* v___x_354_; 
v___x_353_ = lean_box(0);
v___x_354_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Std_CancellationContext_new_spec__0___redArg(v___x_350_, v___x_353_, v_x_351_);
return v___x_354_;
}
else
{
return v_x_351_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_fork_spec__1___lam__1___boxed(lean_object* v___x_355_, lean_object* v_x_356_){
_start:
{
uint64_t v___x_1455__boxed_357_; lean_object* v_res_358_; 
v___x_1455__boxed_357_ = lean_unbox_uint64(v___x_355_);
lean_dec_ref(v___x_355_);
v_res_358_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_fork_spec__1___lam__1(v___x_1455__boxed_357_, v_x_356_);
return v_res_358_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_fork_spec__1___lam__0(lean_object* v_x_359_){
_start:
{
lean_inc_ref(v_x_359_);
return v_x_359_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_fork_spec__1___lam__0___boxed(lean_object* v_x_360_){
_start:
{
lean_object* v_res_361_; 
v_res_361_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_fork_spec__1___lam__0(v_x_360_);
lean_dec_ref(v_x_360_);
return v_res_361_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_fork_spec__1(uint64_t v___x_363_, uint64_t v_k_364_, lean_object* v_t_365_){
_start:
{
if (!lean_is_scalar(v_t_365_))
{
lean_object* v_size_366_; lean_object* v_k_367_; lean_object* v_v_368_; lean_object* v_l_369_; lean_object* v_r_370_; lean_object* v___x_372_; uint8_t v_isShared_373_; uint8_t v_isSharedCheck_394_; 
v_size_366_ = lean_ctor_get(v_t_365_, 0);
v_k_367_ = lean_ctor_get(v_t_365_, 1);
v_v_368_ = lean_ctor_get(v_t_365_, 2);
v_l_369_ = lean_ctor_get(v_t_365_, 3);
v_r_370_ = lean_ctor_get(v_t_365_, 4);
v_isSharedCheck_394_ = !lean_is_exclusive(v_t_365_);
if (v_isSharedCheck_394_ == 0)
{
v___x_372_ = v_t_365_;
v_isShared_373_ = v_isSharedCheck_394_;
goto v_resetjp_371_;
}
else
{
lean_inc(v_r_370_);
lean_inc(v_l_369_);
lean_inc(v_v_368_);
lean_inc(v_k_367_);
lean_inc(v_size_366_);
lean_dec(v_t_365_);
v___x_372_ = lean_box(0);
v_isShared_373_ = v_isSharedCheck_394_;
goto v_resetjp_371_;
}
v_resetjp_371_:
{
uint64_t v___x_374_; uint8_t v___x_375_; 
v___x_374_ = lean_unbox_uint64(v_k_367_);
v___x_375_ = lean_uint64_dec_lt(v_k_364_, v___x_374_);
if (v___x_375_ == 0)
{
uint64_t v___x_376_; uint8_t v___x_377_; 
v___x_376_ = lean_unbox_uint64(v_k_367_);
v___x_377_ = lean_uint64_dec_eq(v_k_364_, v___x_376_);
if (v___x_377_ == 0)
{
lean_object* v___x_378_; lean_object* v___x_380_; 
v___x_378_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_fork_spec__1(v___x_363_, v_k_364_, v_r_370_);
if (v_isShared_373_ == 0)
{
lean_ctor_set(v___x_372_, 4, v___x_378_);
v___x_380_ = v___x_372_;
goto v_reusejp_379_;
}
else
{
lean_object* v_reuseFailAlloc_381_; 
v_reuseFailAlloc_381_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_381_, 0, v_size_366_);
lean_ctor_set(v_reuseFailAlloc_381_, 1, v_k_367_);
lean_ctor_set(v_reuseFailAlloc_381_, 2, v_v_368_);
lean_ctor_set(v_reuseFailAlloc_381_, 3, v_l_369_);
lean_ctor_set(v_reuseFailAlloc_381_, 4, v___x_378_);
v___x_380_ = v_reuseFailAlloc_381_;
goto v_reusejp_379_;
}
v_reusejp_379_:
{
return v___x_380_;
}
}
else
{
lean_object* v___f_382_; lean_object* v___x_383_; lean_object* v___f_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_388_; 
lean_dec(v_k_367_);
v___f_382_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_fork_spec__1___closed__0));
v___x_383_ = lean_box_uint64(v___x_363_);
v___f_384_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_fork_spec__1___lam__1___boxed), 2, 1);
lean_closure_set(v___f_384_, 0, v___x_383_);
v___x_385_ = l_Prod_map___redArg(v___f_382_, v___f_384_, v_v_368_);
v___x_386_ = lean_box_uint64(v_k_364_);
if (v_isShared_373_ == 0)
{
lean_ctor_set(v___x_372_, 2, v___x_385_);
lean_ctor_set(v___x_372_, 1, v___x_386_);
v___x_388_ = v___x_372_;
goto v_reusejp_387_;
}
else
{
lean_object* v_reuseFailAlloc_389_; 
v_reuseFailAlloc_389_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_389_, 0, v_size_366_);
lean_ctor_set(v_reuseFailAlloc_389_, 1, v___x_386_);
lean_ctor_set(v_reuseFailAlloc_389_, 2, v___x_385_);
lean_ctor_set(v_reuseFailAlloc_389_, 3, v_l_369_);
lean_ctor_set(v_reuseFailAlloc_389_, 4, v_r_370_);
v___x_388_ = v_reuseFailAlloc_389_;
goto v_reusejp_387_;
}
v_reusejp_387_:
{
return v___x_388_;
}
}
}
else
{
lean_object* v___x_390_; lean_object* v___x_392_; 
v___x_390_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_fork_spec__1(v___x_363_, v_k_364_, v_l_369_);
if (v_isShared_373_ == 0)
{
lean_ctor_set(v___x_372_, 3, v___x_390_);
v___x_392_ = v___x_372_;
goto v_reusejp_391_;
}
else
{
lean_object* v_reuseFailAlloc_393_; 
v_reuseFailAlloc_393_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_393_, 0, v_size_366_);
lean_ctor_set(v_reuseFailAlloc_393_, 1, v_k_367_);
lean_ctor_set(v_reuseFailAlloc_393_, 2, v_v_368_);
lean_ctor_set(v_reuseFailAlloc_393_, 3, v___x_390_);
lean_ctor_set(v_reuseFailAlloc_393_, 4, v_r_370_);
v___x_392_ = v_reuseFailAlloc_393_;
goto v_reusejp_391_;
}
v_reusejp_391_:
{
return v___x_392_;
}
}
}
}
else
{
return v_t_365_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_fork_spec__1___boxed(lean_object* v___x_395_, lean_object* v_k_396_, lean_object* v_t_397_){
_start:
{
uint64_t v___x_1472__boxed_398_; uint64_t v_k_boxed_399_; lean_object* v_res_400_; 
v___x_1472__boxed_398_ = lean_unbox_uint64(v___x_395_);
lean_dec_ref(v___x_395_);
v_k_boxed_399_ = lean_unbox_uint64(v_k_396_);
lean_dec_ref(v_k_396_);
v_res_400_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_fork_spec__1(v___x_1472__boxed_398_, v_k_boxed_399_, v_t_397_);
return v_res_400_;
}
}
LEAN_EXPORT lean_object* l_Std_CancellationContext_fork___lam__0(lean_object* v_token_401_, uint64_t v_id_402_, lean_object* v_state_403_, lean_object* v_root_404_, lean_object* v___y_405_){
_start:
{
uint8_t v___x_407_; 
v___x_407_ = l_Std_CancellationToken_isCancelled(v_token_401_);
if (v___x_407_ == 0)
{
lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v_tokens_410_; uint64_t v_id_411_; lean_object* v___x_413_; uint8_t v_isShared_414_; uint8_t v_isSharedCheck_428_; 
v___x_408_ = l_Std_CancellationToken_new();
v___x_409_ = lean_st_ref_get(v___y_405_);
v_tokens_410_ = lean_ctor_get(v___x_409_, 0);
v_id_411_ = lean_ctor_get_uint64(v___x_409_, sizeof(void*)*1);
v_isSharedCheck_428_ = !lean_is_exclusive(v___x_409_);
if (v_isSharedCheck_428_ == 0)
{
v___x_413_ = v___x_409_;
v_isShared_414_ = v_isSharedCheck_428_;
goto v_resetjp_412_;
}
else
{
lean_inc(v_tokens_410_);
lean_dec(v___x_409_);
v___x_413_ = lean_box(0);
v_isShared_414_ = v_isSharedCheck_428_;
goto v_resetjp_412_;
}
v_resetjp_412_:
{
lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; uint64_t v___x_419_; uint64_t v___x_420_; lean_object* v___x_422_; 
v___x_415_ = lean_box(1);
lean_inc_ref(v___x_408_);
v___x_416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_416_, 0, v___x_408_);
lean_ctor_set(v___x_416_, 1, v___x_415_);
v___x_417_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Std_CancellationContext_new_spec__0___redArg(v_id_411_, v___x_416_, v_tokens_410_);
v___x_418_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_fork_spec__1(v_id_411_, v_id_402_, v___x_417_);
v___x_419_ = 1ULL;
v___x_420_ = lean_uint64_add(v_id_411_, v___x_419_);
if (v_isShared_414_ == 0)
{
lean_ctor_set(v___x_413_, 0, v___x_418_);
v___x_422_ = v___x_413_;
goto v_reusejp_421_;
}
else
{
lean_object* v_reuseFailAlloc_427_; 
v_reuseFailAlloc_427_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_427_, 0, v___x_418_);
v___x_422_ = v_reuseFailAlloc_427_;
goto v_reusejp_421_;
}
v_reusejp_421_:
{
lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; 
lean_ctor_set_uint64(v___x_422_, sizeof(void*)*1, v___x_420_);
v___x_423_ = lean_st_ref_swap(v___y_405_, v___x_422_);
lean_dec(v___x_423_);
v___x_424_ = lean_box_uint64(v_id_402_);
v___x_425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_425_, 0, v___x_424_);
v___x_426_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v___x_426_, 0, v_state_403_);
lean_ctor_set(v___x_426_, 1, v___x_408_);
lean_ctor_set(v___x_426_, 2, v___x_425_);
lean_ctor_set_uint64(v___x_426_, sizeof(void*)*3, v_id_411_);
return v___x_426_;
}
}
}
else
{
lean_dec_ref(v_state_403_);
lean_inc_ref(v_root_404_);
return v_root_404_;
}
}
}
LEAN_EXPORT lean_object* l_Std_CancellationContext_fork___lam__0___boxed(lean_object* v_token_429_, lean_object* v_id_430_, lean_object* v_state_431_, lean_object* v_root_432_, lean_object* v___y_433_, lean_object* v___y_434_){
_start:
{
uint64_t v_id_boxed_435_; lean_object* v_res_436_; 
v_id_boxed_435_ = lean_unbox_uint64(v_id_430_);
lean_dec_ref(v_id_430_);
v_res_436_ = l_Std_CancellationContext_fork___lam__0(v_token_429_, v_id_boxed_435_, v_state_431_, v_root_432_, v___y_433_);
lean_dec(v___y_433_);
lean_dec_ref(v_root_432_);
return v_res_436_;
}
}
LEAN_EXPORT lean_object* l_Std_CancellationContext_fork(lean_object* v_root_437_){
_start:
{
lean_object* v_state_439_; lean_object* v_token_440_; uint64_t v_id_441_; lean_object* v___x_442_; lean_object* v___f_443_; lean_object* v___x_444_; 
v_state_439_ = lean_ctor_get(v_root_437_, 0);
lean_inc_ref_n(v_state_439_, 2);
v_token_440_ = lean_ctor_get(v_root_437_, 1);
lean_inc_ref(v_token_440_);
v_id_441_ = lean_ctor_get_uint64(v_root_437_, sizeof(void*)*3);
v___x_442_ = lean_box_uint64(v_id_441_);
v___f_443_ = lean_alloc_closure((void*)(l_Std_CancellationContext_fork___lam__0___boxed), 6, 4);
lean_closure_set(v___f_443_, 0, v_token_440_);
lean_closure_set(v___f_443_, 1, v___x_442_);
lean_closure_set(v___f_443_, 2, v_state_439_);
lean_closure_set(v___f_443_, 3, v_root_437_);
v___x_444_ = l_Std_Mutex_atomically___at___00Std_CancellationContext_fork_spec__2___redArg(v_state_439_, v___f_443_);
return v___x_444_;
}
}
LEAN_EXPORT lean_object* l_Std_CancellationContext_fork___boxed(lean_object* v_root_445_, lean_object* v_a_446_){
_start:
{
lean_object* v_res_447_; 
v_res_447_ = l_Std_CancellationContext_fork(v_root_445_);
return v_res_447_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Std_CancellationContext_fork_spec__0(lean_object* v_00_u03b2_448_, uint64_t v_k_449_, lean_object* v_t_450_){
_start:
{
uint8_t v___x_451_; 
v___x_451_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Std_CancellationContext_fork_spec__0___redArg(v_k_449_, v_t_450_);
return v___x_451_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Std_CancellationContext_fork_spec__0___boxed(lean_object* v_00_u03b2_452_, lean_object* v_k_453_, lean_object* v_t_454_){
_start:
{
uint64_t v_k_boxed_455_; uint8_t v_res_456_; lean_object* v_r_457_; 
v_k_boxed_455_ = lean_unbox_uint64(v_k_453_);
lean_dec_ref(v_k_453_);
v_res_456_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Std_CancellationContext_fork_spec__0(v_00_u03b2_452_, v_k_boxed_455_, v_t_454_);
lean_dec(v_t_454_);
v_r_457_ = lean_box(v_res_456_);
return v_r_457_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__1___redArg(uint64_t v_k_458_, lean_object* v_t_459_){
_start:
{
if (!lean_is_scalar(v_t_459_))
{
lean_object* v_k_460_; lean_object* v_v_461_; lean_object* v_l_462_; lean_object* v_r_463_; lean_object* v___x_465_; uint8_t v_isShared_466_; uint8_t v_isSharedCheck_1093_; 
v_k_460_ = lean_ctor_get(v_t_459_, 1);
v_v_461_ = lean_ctor_get(v_t_459_, 2);
v_l_462_ = lean_ctor_get(v_t_459_, 3);
v_r_463_ = lean_ctor_get(v_t_459_, 4);
v_isSharedCheck_1093_ = !lean_is_exclusive(v_t_459_);
if (v_isSharedCheck_1093_ == 0)
{
lean_object* v_unused_1094_; 
v_unused_1094_ = lean_ctor_get(v_t_459_, 0);
lean_dec(v_unused_1094_);
v___x_465_ = v_t_459_;
v_isShared_466_ = v_isSharedCheck_1093_;
goto v_resetjp_464_;
}
else
{
lean_inc(v_r_463_);
lean_inc(v_l_462_);
lean_inc(v_v_461_);
lean_inc(v_k_460_);
lean_dec(v_t_459_);
v___x_465_ = lean_box(0);
v_isShared_466_ = v_isSharedCheck_1093_;
goto v_resetjp_464_;
}
v_resetjp_464_:
{
uint64_t v___x_467_; uint8_t v___x_468_; 
v___x_467_ = lean_unbox_uint64(v_k_460_);
v___x_468_ = lean_uint64_dec_lt(v_k_458_, v___x_467_);
if (v___x_468_ == 0)
{
uint64_t v___x_469_; uint8_t v___x_470_; 
v___x_469_ = lean_unbox_uint64(v_k_460_);
v___x_470_ = lean_uint64_dec_eq(v_k_458_, v___x_469_);
if (v___x_470_ == 0)
{
lean_object* v_impl_471_; lean_object* v___x_472_; 
v_impl_471_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__1___redArg(v_k_458_, v_r_463_);
v___x_472_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_471_))
{
if (!lean_is_scalar(v_l_462_))
{
lean_object* v_size_473_; lean_object* v_size_474_; lean_object* v_k_475_; lean_object* v_v_476_; lean_object* v_l_477_; lean_object* v_r_478_; lean_object* v___x_479_; lean_object* v___x_480_; uint8_t v___x_481_; 
v_size_473_ = lean_ctor_get(v_impl_471_, 0);
v_size_474_ = lean_ctor_get(v_l_462_, 0);
v_k_475_ = lean_ctor_get(v_l_462_, 1);
v_v_476_ = lean_ctor_get(v_l_462_, 2);
v_l_477_ = lean_ctor_get(v_l_462_, 3);
v_r_478_ = lean_ctor_get(v_l_462_, 4);
lean_inc(v_r_478_);
v___x_479_ = lean_unsigned_to_nat(3u);
v___x_480_ = lean_nat_mul(v___x_479_, v_size_473_);
v___x_481_ = lean_nat_dec_lt(v___x_480_, v_size_474_);
lean_dec(v___x_480_);
if (v___x_481_ == 0)
{
lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_485_; 
lean_dec(v_r_478_);
v___x_482_ = lean_nat_add(v___x_472_, v_size_474_);
v___x_483_ = lean_nat_add(v___x_482_, v_size_473_);
lean_dec(v___x_482_);
if (v_isShared_466_ == 0)
{
lean_ctor_set(v___x_465_, 4, v_impl_471_);
lean_ctor_set(v___x_465_, 0, v___x_483_);
v___x_485_ = v___x_465_;
goto v_reusejp_484_;
}
else
{
lean_object* v_reuseFailAlloc_486_; 
v_reuseFailAlloc_486_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_486_, 0, v___x_483_);
lean_ctor_set(v_reuseFailAlloc_486_, 1, v_k_460_);
lean_ctor_set(v_reuseFailAlloc_486_, 2, v_v_461_);
lean_ctor_set(v_reuseFailAlloc_486_, 3, v_l_462_);
lean_ctor_set(v_reuseFailAlloc_486_, 4, v_impl_471_);
v___x_485_ = v_reuseFailAlloc_486_;
goto v_reusejp_484_;
}
v_reusejp_484_:
{
return v___x_485_;
}
}
else
{
lean_object* v___x_488_; uint8_t v_isShared_489_; uint8_t v_isSharedCheck_543_; 
lean_inc(v_l_477_);
lean_inc(v_v_476_);
lean_inc(v_k_475_);
lean_inc(v_size_474_);
v_isSharedCheck_543_ = !lean_is_exclusive(v_l_462_);
if (v_isSharedCheck_543_ == 0)
{
lean_object* v_unused_544_; lean_object* v_unused_545_; lean_object* v_unused_546_; lean_object* v_unused_547_; lean_object* v_unused_548_; 
v_unused_544_ = lean_ctor_get(v_l_462_, 4);
lean_dec(v_unused_544_);
v_unused_545_ = lean_ctor_get(v_l_462_, 3);
lean_dec(v_unused_545_);
v_unused_546_ = lean_ctor_get(v_l_462_, 2);
lean_dec(v_unused_546_);
v_unused_547_ = lean_ctor_get(v_l_462_, 1);
lean_dec(v_unused_547_);
v_unused_548_ = lean_ctor_get(v_l_462_, 0);
lean_dec(v_unused_548_);
v___x_488_ = v_l_462_;
v_isShared_489_ = v_isSharedCheck_543_;
goto v_resetjp_487_;
}
else
{
lean_dec(v_l_462_);
v___x_488_ = lean_box(0);
v_isShared_489_ = v_isSharedCheck_543_;
goto v_resetjp_487_;
}
v_resetjp_487_:
{
lean_object* v_size_490_; lean_object* v_size_491_; lean_object* v_k_492_; lean_object* v_v_493_; lean_object* v_l_494_; lean_object* v_r_495_; lean_object* v___x_496_; lean_object* v___x_497_; uint8_t v___x_498_; 
v_size_490_ = lean_ctor_get(v_l_477_, 0);
v_size_491_ = lean_ctor_get(v_r_478_, 0);
v_k_492_ = lean_ctor_get(v_r_478_, 1);
v_v_493_ = lean_ctor_get(v_r_478_, 2);
v_l_494_ = lean_ctor_get(v_r_478_, 3);
v_r_495_ = lean_ctor_get(v_r_478_, 4);
v___x_496_ = lean_unsigned_to_nat(2u);
v___x_497_ = lean_nat_mul(v___x_496_, v_size_490_);
v___x_498_ = lean_nat_dec_lt(v_size_491_, v___x_497_);
lean_dec(v___x_497_);
if (v___x_498_ == 0)
{
lean_object* v___x_500_; uint8_t v_isShared_501_; uint8_t v_isSharedCheck_527_; 
lean_inc(v_r_495_);
lean_inc(v_l_494_);
lean_inc(v_v_493_);
lean_inc(v_k_492_);
v_isSharedCheck_527_ = !lean_is_exclusive(v_r_478_);
if (v_isSharedCheck_527_ == 0)
{
lean_object* v_unused_528_; lean_object* v_unused_529_; lean_object* v_unused_530_; lean_object* v_unused_531_; lean_object* v_unused_532_; 
v_unused_528_ = lean_ctor_get(v_r_478_, 4);
lean_dec(v_unused_528_);
v_unused_529_ = lean_ctor_get(v_r_478_, 3);
lean_dec(v_unused_529_);
v_unused_530_ = lean_ctor_get(v_r_478_, 2);
lean_dec(v_unused_530_);
v_unused_531_ = lean_ctor_get(v_r_478_, 1);
lean_dec(v_unused_531_);
v_unused_532_ = lean_ctor_get(v_r_478_, 0);
lean_dec(v_unused_532_);
v___x_500_ = v_r_478_;
v_isShared_501_ = v_isSharedCheck_527_;
goto v_resetjp_499_;
}
else
{
lean_dec(v_r_478_);
v___x_500_ = lean_box(0);
v_isShared_501_ = v_isSharedCheck_527_;
goto v_resetjp_499_;
}
v_resetjp_499_:
{
lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___y_505_; lean_object* v___y_506_; lean_object* v___y_507_; lean_object* v___x_515_; lean_object* v___y_517_; 
v___x_502_ = lean_nat_add(v___x_472_, v_size_474_);
lean_dec(v_size_474_);
v___x_503_ = lean_nat_add(v___x_502_, v_size_473_);
lean_dec(v___x_502_);
v___x_515_ = lean_nat_add(v___x_472_, v_size_490_);
if (!lean_is_scalar(v_l_494_))
{
lean_object* v_size_525_; 
v_size_525_ = lean_ctor_get(v_l_494_, 0);
lean_inc(v_size_525_);
v___y_517_ = v_size_525_;
goto v___jp_516_;
}
else
{
lean_object* v___x_526_; 
v___x_526_ = lean_unsigned_to_nat(0u);
v___y_517_ = v___x_526_;
goto v___jp_516_;
}
v___jp_504_:
{
lean_object* v___x_508_; lean_object* v___x_510_; 
v___x_508_ = lean_nat_add(v___y_505_, v___y_507_);
lean_dec(v___y_507_);
lean_dec(v___y_505_);
if (v_isShared_501_ == 0)
{
lean_ctor_set(v___x_500_, 4, v_impl_471_);
lean_ctor_set(v___x_500_, 3, v_r_495_);
lean_ctor_set(v___x_500_, 2, v_v_461_);
lean_ctor_set(v___x_500_, 1, v_k_460_);
lean_ctor_set(v___x_500_, 0, v___x_508_);
v___x_510_ = v___x_500_;
goto v_reusejp_509_;
}
else
{
lean_object* v_reuseFailAlloc_514_; 
v_reuseFailAlloc_514_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_514_, 0, v___x_508_);
lean_ctor_set(v_reuseFailAlloc_514_, 1, v_k_460_);
lean_ctor_set(v_reuseFailAlloc_514_, 2, v_v_461_);
lean_ctor_set(v_reuseFailAlloc_514_, 3, v_r_495_);
lean_ctor_set(v_reuseFailAlloc_514_, 4, v_impl_471_);
v___x_510_ = v_reuseFailAlloc_514_;
goto v_reusejp_509_;
}
v_reusejp_509_:
{
lean_object* v___x_512_; 
if (v_isShared_489_ == 0)
{
lean_ctor_set(v___x_488_, 4, v___x_510_);
lean_ctor_set(v___x_488_, 3, v___y_506_);
lean_ctor_set(v___x_488_, 2, v_v_493_);
lean_ctor_set(v___x_488_, 1, v_k_492_);
lean_ctor_set(v___x_488_, 0, v___x_503_);
v___x_512_ = v___x_488_;
goto v_reusejp_511_;
}
else
{
lean_object* v_reuseFailAlloc_513_; 
v_reuseFailAlloc_513_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_513_, 0, v___x_503_);
lean_ctor_set(v_reuseFailAlloc_513_, 1, v_k_492_);
lean_ctor_set(v_reuseFailAlloc_513_, 2, v_v_493_);
lean_ctor_set(v_reuseFailAlloc_513_, 3, v___y_506_);
lean_ctor_set(v_reuseFailAlloc_513_, 4, v___x_510_);
v___x_512_ = v_reuseFailAlloc_513_;
goto v_reusejp_511_;
}
v_reusejp_511_:
{
return v___x_512_;
}
}
}
v___jp_516_:
{
lean_object* v___x_518_; lean_object* v___x_520_; 
v___x_518_ = lean_nat_add(v___x_515_, v___y_517_);
lean_dec(v___y_517_);
lean_dec(v___x_515_);
if (v_isShared_466_ == 0)
{
lean_ctor_set(v___x_465_, 4, v_l_494_);
lean_ctor_set(v___x_465_, 3, v_l_477_);
lean_ctor_set(v___x_465_, 2, v_v_476_);
lean_ctor_set(v___x_465_, 1, v_k_475_);
lean_ctor_set(v___x_465_, 0, v___x_518_);
v___x_520_ = v___x_465_;
goto v_reusejp_519_;
}
else
{
lean_object* v_reuseFailAlloc_524_; 
v_reuseFailAlloc_524_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_524_, 0, v___x_518_);
lean_ctor_set(v_reuseFailAlloc_524_, 1, v_k_475_);
lean_ctor_set(v_reuseFailAlloc_524_, 2, v_v_476_);
lean_ctor_set(v_reuseFailAlloc_524_, 3, v_l_477_);
lean_ctor_set(v_reuseFailAlloc_524_, 4, v_l_494_);
v___x_520_ = v_reuseFailAlloc_524_;
goto v_reusejp_519_;
}
v_reusejp_519_:
{
lean_object* v___x_521_; 
v___x_521_ = lean_nat_add(v___x_472_, v_size_473_);
if (!lean_is_scalar(v_r_495_))
{
lean_object* v_size_522_; 
v_size_522_ = lean_ctor_get(v_r_495_, 0);
lean_inc(v_size_522_);
v___y_505_ = v___x_521_;
v___y_506_ = v___x_520_;
v___y_507_ = v_size_522_;
goto v___jp_504_;
}
else
{
lean_object* v___x_523_; 
v___x_523_ = lean_unsigned_to_nat(0u);
v___y_505_ = v___x_521_;
v___y_506_ = v___x_520_;
v___y_507_ = v___x_523_;
goto v___jp_504_;
}
}
}
}
}
else
{
lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_538_; 
v___x_533_ = lean_nat_add(v___x_472_, v_size_474_);
lean_dec(v_size_474_);
v___x_534_ = lean_nat_add(v___x_533_, v_size_473_);
lean_dec(v___x_533_);
v___x_535_ = lean_nat_add(v___x_472_, v_size_473_);
v___x_536_ = lean_nat_add(v___x_535_, v_size_491_);
lean_dec(v___x_535_);
if (v_isShared_489_ == 0)
{
lean_ctor_set(v___x_488_, 4, v_impl_471_);
lean_ctor_set(v___x_488_, 3, v_r_478_);
lean_ctor_set(v___x_488_, 2, v_v_461_);
lean_ctor_set(v___x_488_, 1, v_k_460_);
lean_ctor_set(v___x_488_, 0, v___x_536_);
v___x_538_ = v___x_488_;
goto v_reusejp_537_;
}
else
{
lean_object* v_reuseFailAlloc_542_; 
v_reuseFailAlloc_542_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_542_, 0, v___x_536_);
lean_ctor_set(v_reuseFailAlloc_542_, 1, v_k_460_);
lean_ctor_set(v_reuseFailAlloc_542_, 2, v_v_461_);
lean_ctor_set(v_reuseFailAlloc_542_, 3, v_r_478_);
lean_ctor_set(v_reuseFailAlloc_542_, 4, v_impl_471_);
v___x_538_ = v_reuseFailAlloc_542_;
goto v_reusejp_537_;
}
v_reusejp_537_:
{
lean_object* v___x_540_; 
if (v_isShared_466_ == 0)
{
lean_ctor_set(v___x_465_, 4, v___x_538_);
lean_ctor_set(v___x_465_, 3, v_l_477_);
lean_ctor_set(v___x_465_, 2, v_v_476_);
lean_ctor_set(v___x_465_, 1, v_k_475_);
lean_ctor_set(v___x_465_, 0, v___x_534_);
v___x_540_ = v___x_465_;
goto v_reusejp_539_;
}
else
{
lean_object* v_reuseFailAlloc_541_; 
v_reuseFailAlloc_541_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_541_, 0, v___x_534_);
lean_ctor_set(v_reuseFailAlloc_541_, 1, v_k_475_);
lean_ctor_set(v_reuseFailAlloc_541_, 2, v_v_476_);
lean_ctor_set(v_reuseFailAlloc_541_, 3, v_l_477_);
lean_ctor_set(v_reuseFailAlloc_541_, 4, v___x_538_);
v___x_540_ = v_reuseFailAlloc_541_;
goto v_reusejp_539_;
}
v_reusejp_539_:
{
return v___x_540_;
}
}
}
}
}
}
else
{
lean_object* v_size_549_; lean_object* v___x_550_; lean_object* v___x_552_; 
v_size_549_ = lean_ctor_get(v_impl_471_, 0);
v___x_550_ = lean_nat_add(v___x_472_, v_size_549_);
if (v_isShared_466_ == 0)
{
lean_ctor_set(v___x_465_, 4, v_impl_471_);
lean_ctor_set(v___x_465_, 0, v___x_550_);
v___x_552_ = v___x_465_;
goto v_reusejp_551_;
}
else
{
lean_object* v_reuseFailAlloc_553_; 
v_reuseFailAlloc_553_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_553_, 0, v___x_550_);
lean_ctor_set(v_reuseFailAlloc_553_, 1, v_k_460_);
lean_ctor_set(v_reuseFailAlloc_553_, 2, v_v_461_);
lean_ctor_set(v_reuseFailAlloc_553_, 3, v_l_462_);
lean_ctor_set(v_reuseFailAlloc_553_, 4, v_impl_471_);
v___x_552_ = v_reuseFailAlloc_553_;
goto v_reusejp_551_;
}
v_reusejp_551_:
{
return v___x_552_;
}
}
}
else
{
if (!lean_is_scalar(v_l_462_))
{
lean_object* v_l_554_; 
v_l_554_ = lean_ctor_get(v_l_462_, 3);
if (!lean_is_scalar(v_l_554_))
{
lean_object* v_r_555_; 
lean_inc_ref(v_l_554_);
v_r_555_ = lean_ctor_get(v_l_462_, 4);
lean_inc(v_r_555_);
if (!lean_is_scalar(v_r_555_))
{
lean_object* v_size_556_; lean_object* v_k_557_; lean_object* v_v_558_; lean_object* v___x_560_; uint8_t v_isShared_561_; uint8_t v_isSharedCheck_571_; 
v_size_556_ = lean_ctor_get(v_l_462_, 0);
v_k_557_ = lean_ctor_get(v_l_462_, 1);
v_v_558_ = lean_ctor_get(v_l_462_, 2);
v_isSharedCheck_571_ = !lean_is_exclusive(v_l_462_);
if (v_isSharedCheck_571_ == 0)
{
lean_object* v_unused_572_; lean_object* v_unused_573_; 
v_unused_572_ = lean_ctor_get(v_l_462_, 4);
lean_dec(v_unused_572_);
v_unused_573_ = lean_ctor_get(v_l_462_, 3);
lean_dec(v_unused_573_);
v___x_560_ = v_l_462_;
v_isShared_561_ = v_isSharedCheck_571_;
goto v_resetjp_559_;
}
else
{
lean_inc(v_v_558_);
lean_inc(v_k_557_);
lean_inc(v_size_556_);
lean_dec(v_l_462_);
v___x_560_ = lean_box(0);
v_isShared_561_ = v_isSharedCheck_571_;
goto v_resetjp_559_;
}
v_resetjp_559_:
{
lean_object* v_size_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_566_; 
v_size_562_ = lean_ctor_get(v_r_555_, 0);
v___x_563_ = lean_nat_add(v___x_472_, v_size_556_);
lean_dec(v_size_556_);
v___x_564_ = lean_nat_add(v___x_472_, v_size_562_);
if (v_isShared_561_ == 0)
{
lean_ctor_set(v___x_560_, 4, v_impl_471_);
lean_ctor_set(v___x_560_, 3, v_r_555_);
lean_ctor_set(v___x_560_, 2, v_v_461_);
lean_ctor_set(v___x_560_, 1, v_k_460_);
lean_ctor_set(v___x_560_, 0, v___x_564_);
v___x_566_ = v___x_560_;
goto v_reusejp_565_;
}
else
{
lean_object* v_reuseFailAlloc_570_; 
v_reuseFailAlloc_570_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_570_, 0, v___x_564_);
lean_ctor_set(v_reuseFailAlloc_570_, 1, v_k_460_);
lean_ctor_set(v_reuseFailAlloc_570_, 2, v_v_461_);
lean_ctor_set(v_reuseFailAlloc_570_, 3, v_r_555_);
lean_ctor_set(v_reuseFailAlloc_570_, 4, v_impl_471_);
v___x_566_ = v_reuseFailAlloc_570_;
goto v_reusejp_565_;
}
v_reusejp_565_:
{
lean_object* v___x_568_; 
if (v_isShared_466_ == 0)
{
lean_ctor_set(v___x_465_, 4, v___x_566_);
lean_ctor_set(v___x_465_, 3, v_l_554_);
lean_ctor_set(v___x_465_, 2, v_v_558_);
lean_ctor_set(v___x_465_, 1, v_k_557_);
lean_ctor_set(v___x_465_, 0, v___x_563_);
v___x_568_ = v___x_465_;
goto v_reusejp_567_;
}
else
{
lean_object* v_reuseFailAlloc_569_; 
v_reuseFailAlloc_569_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_569_, 0, v___x_563_);
lean_ctor_set(v_reuseFailAlloc_569_, 1, v_k_557_);
lean_ctor_set(v_reuseFailAlloc_569_, 2, v_v_558_);
lean_ctor_set(v_reuseFailAlloc_569_, 3, v_l_554_);
lean_ctor_set(v_reuseFailAlloc_569_, 4, v___x_566_);
v___x_568_ = v_reuseFailAlloc_569_;
goto v_reusejp_567_;
}
v_reusejp_567_:
{
return v___x_568_;
}
}
}
}
else
{
lean_object* v_k_574_; lean_object* v_v_575_; lean_object* v___x_577_; uint8_t v_isShared_578_; uint8_t v_isSharedCheck_586_; 
v_k_574_ = lean_ctor_get(v_l_462_, 1);
v_v_575_ = lean_ctor_get(v_l_462_, 2);
v_isSharedCheck_586_ = !lean_is_exclusive(v_l_462_);
if (v_isSharedCheck_586_ == 0)
{
lean_object* v_unused_587_; lean_object* v_unused_588_; lean_object* v_unused_589_; 
v_unused_587_ = lean_ctor_get(v_l_462_, 4);
lean_dec(v_unused_587_);
v_unused_588_ = lean_ctor_get(v_l_462_, 3);
lean_dec(v_unused_588_);
v_unused_589_ = lean_ctor_get(v_l_462_, 0);
lean_dec(v_unused_589_);
v___x_577_ = v_l_462_;
v_isShared_578_ = v_isSharedCheck_586_;
goto v_resetjp_576_;
}
else
{
lean_inc(v_v_575_);
lean_inc(v_k_574_);
lean_dec(v_l_462_);
v___x_577_ = lean_box(0);
v_isShared_578_ = v_isSharedCheck_586_;
goto v_resetjp_576_;
}
v_resetjp_576_:
{
lean_object* v___x_579_; lean_object* v___x_581_; 
v___x_579_ = lean_unsigned_to_nat(3u);
if (v_isShared_578_ == 0)
{
lean_ctor_set(v___x_577_, 3, v_r_555_);
lean_ctor_set(v___x_577_, 2, v_v_461_);
lean_ctor_set(v___x_577_, 1, v_k_460_);
lean_ctor_set(v___x_577_, 0, v___x_472_);
v___x_581_ = v___x_577_;
goto v_reusejp_580_;
}
else
{
lean_object* v_reuseFailAlloc_585_; 
v_reuseFailAlloc_585_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_585_, 0, v___x_472_);
lean_ctor_set(v_reuseFailAlloc_585_, 1, v_k_460_);
lean_ctor_set(v_reuseFailAlloc_585_, 2, v_v_461_);
lean_ctor_set(v_reuseFailAlloc_585_, 3, v_r_555_);
lean_ctor_set(v_reuseFailAlloc_585_, 4, v_r_555_);
v___x_581_ = v_reuseFailAlloc_585_;
goto v_reusejp_580_;
}
v_reusejp_580_:
{
lean_object* v___x_583_; 
if (v_isShared_466_ == 0)
{
lean_ctor_set(v___x_465_, 4, v___x_581_);
lean_ctor_set(v___x_465_, 3, v_l_554_);
lean_ctor_set(v___x_465_, 2, v_v_575_);
lean_ctor_set(v___x_465_, 1, v_k_574_);
lean_ctor_set(v___x_465_, 0, v___x_579_);
v___x_583_ = v___x_465_;
goto v_reusejp_582_;
}
else
{
lean_object* v_reuseFailAlloc_584_; 
v_reuseFailAlloc_584_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_584_, 0, v___x_579_);
lean_ctor_set(v_reuseFailAlloc_584_, 1, v_k_574_);
lean_ctor_set(v_reuseFailAlloc_584_, 2, v_v_575_);
lean_ctor_set(v_reuseFailAlloc_584_, 3, v_l_554_);
lean_ctor_set(v_reuseFailAlloc_584_, 4, v___x_581_);
v___x_583_ = v_reuseFailAlloc_584_;
goto v_reusejp_582_;
}
v_reusejp_582_:
{
return v___x_583_;
}
}
}
}
}
else
{
lean_object* v_r_590_; 
v_r_590_ = lean_ctor_get(v_l_462_, 4);
lean_inc(v_r_590_);
if (!lean_is_scalar(v_r_590_))
{
lean_object* v_k_591_; lean_object* v_v_592_; lean_object* v___x_594_; uint8_t v_isShared_595_; uint8_t v_isSharedCheck_615_; 
lean_inc(v_l_554_);
v_k_591_ = lean_ctor_get(v_l_462_, 1);
v_v_592_ = lean_ctor_get(v_l_462_, 2);
v_isSharedCheck_615_ = !lean_is_exclusive(v_l_462_);
if (v_isSharedCheck_615_ == 0)
{
lean_object* v_unused_616_; lean_object* v_unused_617_; lean_object* v_unused_618_; 
v_unused_616_ = lean_ctor_get(v_l_462_, 4);
lean_dec(v_unused_616_);
v_unused_617_ = lean_ctor_get(v_l_462_, 3);
lean_dec(v_unused_617_);
v_unused_618_ = lean_ctor_get(v_l_462_, 0);
lean_dec(v_unused_618_);
v___x_594_ = v_l_462_;
v_isShared_595_ = v_isSharedCheck_615_;
goto v_resetjp_593_;
}
else
{
lean_inc(v_v_592_);
lean_inc(v_k_591_);
lean_dec(v_l_462_);
v___x_594_ = lean_box(0);
v_isShared_595_ = v_isSharedCheck_615_;
goto v_resetjp_593_;
}
v_resetjp_593_:
{
lean_object* v_k_596_; lean_object* v_v_597_; lean_object* v___x_599_; uint8_t v_isShared_600_; uint8_t v_isSharedCheck_611_; 
v_k_596_ = lean_ctor_get(v_r_590_, 1);
v_v_597_ = lean_ctor_get(v_r_590_, 2);
v_isSharedCheck_611_ = !lean_is_exclusive(v_r_590_);
if (v_isSharedCheck_611_ == 0)
{
lean_object* v_unused_612_; lean_object* v_unused_613_; lean_object* v_unused_614_; 
v_unused_612_ = lean_ctor_get(v_r_590_, 4);
lean_dec(v_unused_612_);
v_unused_613_ = lean_ctor_get(v_r_590_, 3);
lean_dec(v_unused_613_);
v_unused_614_ = lean_ctor_get(v_r_590_, 0);
lean_dec(v_unused_614_);
v___x_599_ = v_r_590_;
v_isShared_600_ = v_isSharedCheck_611_;
goto v_resetjp_598_;
}
else
{
lean_inc(v_v_597_);
lean_inc(v_k_596_);
lean_dec(v_r_590_);
v___x_599_ = lean_box(0);
v_isShared_600_ = v_isSharedCheck_611_;
goto v_resetjp_598_;
}
v_resetjp_598_:
{
lean_object* v___x_601_; lean_object* v___x_603_; 
v___x_601_ = lean_unsigned_to_nat(3u);
if (v_isShared_600_ == 0)
{
lean_ctor_set(v___x_599_, 4, v_l_554_);
lean_ctor_set(v___x_599_, 3, v_l_554_);
lean_ctor_set(v___x_599_, 2, v_v_592_);
lean_ctor_set(v___x_599_, 1, v_k_591_);
lean_ctor_set(v___x_599_, 0, v___x_472_);
v___x_603_ = v___x_599_;
goto v_reusejp_602_;
}
else
{
lean_object* v_reuseFailAlloc_610_; 
v_reuseFailAlloc_610_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_610_, 0, v___x_472_);
lean_ctor_set(v_reuseFailAlloc_610_, 1, v_k_591_);
lean_ctor_set(v_reuseFailAlloc_610_, 2, v_v_592_);
lean_ctor_set(v_reuseFailAlloc_610_, 3, v_l_554_);
lean_ctor_set(v_reuseFailAlloc_610_, 4, v_l_554_);
v___x_603_ = v_reuseFailAlloc_610_;
goto v_reusejp_602_;
}
v_reusejp_602_:
{
lean_object* v___x_605_; 
if (v_isShared_595_ == 0)
{
lean_ctor_set(v___x_594_, 4, v_l_554_);
lean_ctor_set(v___x_594_, 2, v_v_461_);
lean_ctor_set(v___x_594_, 1, v_k_460_);
lean_ctor_set(v___x_594_, 0, v___x_472_);
v___x_605_ = v___x_594_;
goto v_reusejp_604_;
}
else
{
lean_object* v_reuseFailAlloc_609_; 
v_reuseFailAlloc_609_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_609_, 0, v___x_472_);
lean_ctor_set(v_reuseFailAlloc_609_, 1, v_k_460_);
lean_ctor_set(v_reuseFailAlloc_609_, 2, v_v_461_);
lean_ctor_set(v_reuseFailAlloc_609_, 3, v_l_554_);
lean_ctor_set(v_reuseFailAlloc_609_, 4, v_l_554_);
v___x_605_ = v_reuseFailAlloc_609_;
goto v_reusejp_604_;
}
v_reusejp_604_:
{
lean_object* v___x_607_; 
if (v_isShared_466_ == 0)
{
lean_ctor_set(v___x_465_, 4, v___x_605_);
lean_ctor_set(v___x_465_, 3, v___x_603_);
lean_ctor_set(v___x_465_, 2, v_v_597_);
lean_ctor_set(v___x_465_, 1, v_k_596_);
lean_ctor_set(v___x_465_, 0, v___x_601_);
v___x_607_ = v___x_465_;
goto v_reusejp_606_;
}
else
{
lean_object* v_reuseFailAlloc_608_; 
v_reuseFailAlloc_608_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_608_, 0, v___x_601_);
lean_ctor_set(v_reuseFailAlloc_608_, 1, v_k_596_);
lean_ctor_set(v_reuseFailAlloc_608_, 2, v_v_597_);
lean_ctor_set(v_reuseFailAlloc_608_, 3, v___x_603_);
lean_ctor_set(v_reuseFailAlloc_608_, 4, v___x_605_);
v___x_607_ = v_reuseFailAlloc_608_;
goto v_reusejp_606_;
}
v_reusejp_606_:
{
return v___x_607_;
}
}
}
}
}
}
else
{
lean_object* v___x_619_; lean_object* v___x_621_; 
v___x_619_ = lean_unsigned_to_nat(2u);
if (v_isShared_466_ == 0)
{
lean_ctor_set(v___x_465_, 4, v_r_590_);
lean_ctor_set(v___x_465_, 0, v___x_619_);
v___x_621_ = v___x_465_;
goto v_reusejp_620_;
}
else
{
lean_object* v_reuseFailAlloc_622_; 
v_reuseFailAlloc_622_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_622_, 0, v___x_619_);
lean_ctor_set(v_reuseFailAlloc_622_, 1, v_k_460_);
lean_ctor_set(v_reuseFailAlloc_622_, 2, v_v_461_);
lean_ctor_set(v_reuseFailAlloc_622_, 3, v_l_462_);
lean_ctor_set(v_reuseFailAlloc_622_, 4, v_r_590_);
v___x_621_ = v_reuseFailAlloc_622_;
goto v_reusejp_620_;
}
v_reusejp_620_:
{
return v___x_621_;
}
}
}
}
else
{
lean_object* v___x_624_; 
if (v_isShared_466_ == 0)
{
lean_ctor_set(v___x_465_, 4, v_l_462_);
lean_ctor_set(v___x_465_, 0, v___x_472_);
v___x_624_ = v___x_465_;
goto v_reusejp_623_;
}
else
{
lean_object* v_reuseFailAlloc_625_; 
v_reuseFailAlloc_625_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_625_, 0, v___x_472_);
lean_ctor_set(v_reuseFailAlloc_625_, 1, v_k_460_);
lean_ctor_set(v_reuseFailAlloc_625_, 2, v_v_461_);
lean_ctor_set(v_reuseFailAlloc_625_, 3, v_l_462_);
lean_ctor_set(v_reuseFailAlloc_625_, 4, v_l_462_);
v___x_624_ = v_reuseFailAlloc_625_;
goto v_reusejp_623_;
}
v_reusejp_623_:
{
return v___x_624_;
}
}
}
}
else
{
lean_del_object(v___x_465_);
lean_dec(v_v_461_);
lean_dec(v_k_460_);
if (!lean_is_scalar(v_l_462_))
{
if (!lean_is_scalar(v_r_463_))
{
lean_object* v_size_626_; lean_object* v_k_627_; lean_object* v_v_628_; lean_object* v_l_629_; lean_object* v_r_630_; lean_object* v_size_631_; lean_object* v_k_632_; lean_object* v_v_633_; lean_object* v_l_634_; lean_object* v_r_635_; lean_object* v___x_636_; uint8_t v___x_637_; 
v_size_626_ = lean_ctor_get(v_l_462_, 0);
v_k_627_ = lean_ctor_get(v_l_462_, 1);
v_v_628_ = lean_ctor_get(v_l_462_, 2);
v_l_629_ = lean_ctor_get(v_l_462_, 3);
v_r_630_ = lean_ctor_get(v_l_462_, 4);
lean_inc(v_r_630_);
v_size_631_ = lean_ctor_get(v_r_463_, 0);
v_k_632_ = lean_ctor_get(v_r_463_, 1);
v_v_633_ = lean_ctor_get(v_r_463_, 2);
v_l_634_ = lean_ctor_get(v_r_463_, 3);
lean_inc(v_l_634_);
v_r_635_ = lean_ctor_get(v_r_463_, 4);
v___x_636_ = lean_unsigned_to_nat(1u);
v___x_637_ = lean_nat_dec_lt(v_size_626_, v_size_631_);
if (v___x_637_ == 0)
{
lean_object* v___x_639_; uint8_t v_isShared_640_; uint8_t v_isSharedCheck_773_; 
lean_inc(v_l_629_);
lean_inc(v_v_628_);
lean_inc(v_k_627_);
v_isSharedCheck_773_ = !lean_is_exclusive(v_l_462_);
if (v_isSharedCheck_773_ == 0)
{
lean_object* v_unused_774_; lean_object* v_unused_775_; lean_object* v_unused_776_; lean_object* v_unused_777_; lean_object* v_unused_778_; 
v_unused_774_ = lean_ctor_get(v_l_462_, 4);
lean_dec(v_unused_774_);
v_unused_775_ = lean_ctor_get(v_l_462_, 3);
lean_dec(v_unused_775_);
v_unused_776_ = lean_ctor_get(v_l_462_, 2);
lean_dec(v_unused_776_);
v_unused_777_ = lean_ctor_get(v_l_462_, 1);
lean_dec(v_unused_777_);
v_unused_778_ = lean_ctor_get(v_l_462_, 0);
lean_dec(v_unused_778_);
v___x_639_ = v_l_462_;
v_isShared_640_ = v_isSharedCheck_773_;
goto v_resetjp_638_;
}
else
{
lean_dec(v_l_462_);
v___x_639_ = lean_box(0);
v_isShared_640_ = v_isSharedCheck_773_;
goto v_resetjp_638_;
}
v_resetjp_638_:
{
lean_object* v___x_641_; lean_object* v_tree_642_; 
v___x_641_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_627_, v_v_628_, v_l_629_, v_r_630_);
v_tree_642_ = lean_ctor_get(v___x_641_, 2);
if (!lean_is_scalar(v_tree_642_))
{
lean_object* v_k_643_; lean_object* v_v_644_; lean_object* v_size_645_; lean_object* v___x_646_; lean_object* v___x_647_; uint8_t v___x_648_; 
lean_inc_ref(v_tree_642_);
v_k_643_ = lean_ctor_get(v___x_641_, 0);
lean_inc(v_k_643_);
v_v_644_ = lean_ctor_get(v___x_641_, 1);
lean_inc(v_v_644_);
lean_dec_ref(v___x_641_);
v_size_645_ = lean_ctor_get(v_tree_642_, 0);
v___x_646_ = lean_unsigned_to_nat(3u);
v___x_647_ = lean_nat_mul(v___x_646_, v_size_645_);
v___x_648_ = lean_nat_dec_lt(v___x_647_, v_size_631_);
lean_dec(v___x_647_);
if (v___x_648_ == 0)
{
lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_652_; 
lean_dec(v_l_634_);
v___x_649_ = lean_nat_add(v___x_636_, v_size_645_);
v___x_650_ = lean_nat_add(v___x_649_, v_size_631_);
lean_dec(v___x_649_);
if (v_isShared_640_ == 0)
{
lean_ctor_set(v___x_639_, 4, v_r_463_);
lean_ctor_set(v___x_639_, 3, v_tree_642_);
lean_ctor_set(v___x_639_, 2, v_v_644_);
lean_ctor_set(v___x_639_, 1, v_k_643_);
lean_ctor_set(v___x_639_, 0, v___x_650_);
v___x_652_ = v___x_639_;
goto v_reusejp_651_;
}
else
{
lean_object* v_reuseFailAlloc_653_; 
v_reuseFailAlloc_653_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_653_, 0, v___x_650_);
lean_ctor_set(v_reuseFailAlloc_653_, 1, v_k_643_);
lean_ctor_set(v_reuseFailAlloc_653_, 2, v_v_644_);
lean_ctor_set(v_reuseFailAlloc_653_, 3, v_tree_642_);
lean_ctor_set(v_reuseFailAlloc_653_, 4, v_r_463_);
v___x_652_ = v_reuseFailAlloc_653_;
goto v_reusejp_651_;
}
v_reusejp_651_:
{
return v___x_652_;
}
}
else
{
lean_object* v___x_655_; uint8_t v_isShared_656_; uint8_t v_isSharedCheck_708_; 
lean_inc(v_r_635_);
lean_inc(v_v_633_);
lean_inc(v_k_632_);
lean_inc(v_size_631_);
v_isSharedCheck_708_ = !lean_is_exclusive(v_r_463_);
if (v_isSharedCheck_708_ == 0)
{
lean_object* v_unused_709_; lean_object* v_unused_710_; lean_object* v_unused_711_; lean_object* v_unused_712_; lean_object* v_unused_713_; 
v_unused_709_ = lean_ctor_get(v_r_463_, 4);
lean_dec(v_unused_709_);
v_unused_710_ = lean_ctor_get(v_r_463_, 3);
lean_dec(v_unused_710_);
v_unused_711_ = lean_ctor_get(v_r_463_, 2);
lean_dec(v_unused_711_);
v_unused_712_ = lean_ctor_get(v_r_463_, 1);
lean_dec(v_unused_712_);
v_unused_713_ = lean_ctor_get(v_r_463_, 0);
lean_dec(v_unused_713_);
v___x_655_ = v_r_463_;
v_isShared_656_ = v_isSharedCheck_708_;
goto v_resetjp_654_;
}
else
{
lean_dec(v_r_463_);
v___x_655_ = lean_box(0);
v_isShared_656_ = v_isSharedCheck_708_;
goto v_resetjp_654_;
}
v_resetjp_654_:
{
lean_object* v_size_657_; lean_object* v_k_658_; lean_object* v_v_659_; lean_object* v_l_660_; lean_object* v_r_661_; lean_object* v_size_662_; lean_object* v___x_663_; lean_object* v___x_664_; uint8_t v___x_665_; 
v_size_657_ = lean_ctor_get(v_l_634_, 0);
v_k_658_ = lean_ctor_get(v_l_634_, 1);
v_v_659_ = lean_ctor_get(v_l_634_, 2);
v_l_660_ = lean_ctor_get(v_l_634_, 3);
v_r_661_ = lean_ctor_get(v_l_634_, 4);
v_size_662_ = lean_ctor_get(v_r_635_, 0);
v___x_663_ = lean_unsigned_to_nat(2u);
v___x_664_ = lean_nat_mul(v___x_663_, v_size_662_);
v___x_665_ = lean_nat_dec_lt(v_size_657_, v___x_664_);
lean_dec(v___x_664_);
if (v___x_665_ == 0)
{
lean_object* v___x_667_; uint8_t v_isShared_668_; uint8_t v_isSharedCheck_693_; 
lean_inc(v_r_661_);
lean_inc(v_l_660_);
lean_inc(v_v_659_);
lean_inc(v_k_658_);
v_isSharedCheck_693_ = !lean_is_exclusive(v_l_634_);
if (v_isSharedCheck_693_ == 0)
{
lean_object* v_unused_694_; lean_object* v_unused_695_; lean_object* v_unused_696_; lean_object* v_unused_697_; lean_object* v_unused_698_; 
v_unused_694_ = lean_ctor_get(v_l_634_, 4);
lean_dec(v_unused_694_);
v_unused_695_ = lean_ctor_get(v_l_634_, 3);
lean_dec(v_unused_695_);
v_unused_696_ = lean_ctor_get(v_l_634_, 2);
lean_dec(v_unused_696_);
v_unused_697_ = lean_ctor_get(v_l_634_, 1);
lean_dec(v_unused_697_);
v_unused_698_ = lean_ctor_get(v_l_634_, 0);
lean_dec(v_unused_698_);
v___x_667_ = v_l_634_;
v_isShared_668_ = v_isSharedCheck_693_;
goto v_resetjp_666_;
}
else
{
lean_dec(v_l_634_);
v___x_667_ = lean_box(0);
v_isShared_668_ = v_isSharedCheck_693_;
goto v_resetjp_666_;
}
v_resetjp_666_:
{
lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___y_672_; lean_object* v___y_673_; lean_object* v___y_674_; lean_object* v___y_683_; 
v___x_669_ = lean_nat_add(v___x_636_, v_size_645_);
v___x_670_ = lean_nat_add(v___x_669_, v_size_631_);
lean_dec(v_size_631_);
if (!lean_is_scalar(v_l_660_))
{
lean_object* v_size_691_; 
v_size_691_ = lean_ctor_get(v_l_660_, 0);
lean_inc(v_size_691_);
v___y_683_ = v_size_691_;
goto v___jp_682_;
}
else
{
lean_object* v___x_692_; 
v___x_692_ = lean_unsigned_to_nat(0u);
v___y_683_ = v___x_692_;
goto v___jp_682_;
}
v___jp_671_:
{
lean_object* v___x_675_; lean_object* v___x_677_; 
v___x_675_ = lean_nat_add(v___y_672_, v___y_674_);
lean_dec(v___y_674_);
lean_dec(v___y_672_);
if (v_isShared_668_ == 0)
{
lean_ctor_set(v___x_667_, 4, v_r_635_);
lean_ctor_set(v___x_667_, 3, v_r_661_);
lean_ctor_set(v___x_667_, 2, v_v_633_);
lean_ctor_set(v___x_667_, 1, v_k_632_);
lean_ctor_set(v___x_667_, 0, v___x_675_);
v___x_677_ = v___x_667_;
goto v_reusejp_676_;
}
else
{
lean_object* v_reuseFailAlloc_681_; 
v_reuseFailAlloc_681_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_681_, 0, v___x_675_);
lean_ctor_set(v_reuseFailAlloc_681_, 1, v_k_632_);
lean_ctor_set(v_reuseFailAlloc_681_, 2, v_v_633_);
lean_ctor_set(v_reuseFailAlloc_681_, 3, v_r_661_);
lean_ctor_set(v_reuseFailAlloc_681_, 4, v_r_635_);
v___x_677_ = v_reuseFailAlloc_681_;
goto v_reusejp_676_;
}
v_reusejp_676_:
{
lean_object* v___x_679_; 
if (v_isShared_656_ == 0)
{
lean_ctor_set(v___x_655_, 4, v___x_677_);
lean_ctor_set(v___x_655_, 3, v___y_673_);
lean_ctor_set(v___x_655_, 2, v_v_659_);
lean_ctor_set(v___x_655_, 1, v_k_658_);
lean_ctor_set(v___x_655_, 0, v___x_670_);
v___x_679_ = v___x_655_;
goto v_reusejp_678_;
}
else
{
lean_object* v_reuseFailAlloc_680_; 
v_reuseFailAlloc_680_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_680_, 0, v___x_670_);
lean_ctor_set(v_reuseFailAlloc_680_, 1, v_k_658_);
lean_ctor_set(v_reuseFailAlloc_680_, 2, v_v_659_);
lean_ctor_set(v_reuseFailAlloc_680_, 3, v___y_673_);
lean_ctor_set(v_reuseFailAlloc_680_, 4, v___x_677_);
v___x_679_ = v_reuseFailAlloc_680_;
goto v_reusejp_678_;
}
v_reusejp_678_:
{
return v___x_679_;
}
}
}
v___jp_682_:
{
lean_object* v___x_684_; lean_object* v___x_686_; 
v___x_684_ = lean_nat_add(v___x_669_, v___y_683_);
lean_dec(v___y_683_);
lean_dec(v___x_669_);
if (v_isShared_640_ == 0)
{
lean_ctor_set(v___x_639_, 4, v_l_660_);
lean_ctor_set(v___x_639_, 3, v_tree_642_);
lean_ctor_set(v___x_639_, 2, v_v_644_);
lean_ctor_set(v___x_639_, 1, v_k_643_);
lean_ctor_set(v___x_639_, 0, v___x_684_);
v___x_686_ = v___x_639_;
goto v_reusejp_685_;
}
else
{
lean_object* v_reuseFailAlloc_690_; 
v_reuseFailAlloc_690_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_690_, 0, v___x_684_);
lean_ctor_set(v_reuseFailAlloc_690_, 1, v_k_643_);
lean_ctor_set(v_reuseFailAlloc_690_, 2, v_v_644_);
lean_ctor_set(v_reuseFailAlloc_690_, 3, v_tree_642_);
lean_ctor_set(v_reuseFailAlloc_690_, 4, v_l_660_);
v___x_686_ = v_reuseFailAlloc_690_;
goto v_reusejp_685_;
}
v_reusejp_685_:
{
lean_object* v___x_687_; 
v___x_687_ = lean_nat_add(v___x_636_, v_size_662_);
if (!lean_is_scalar(v_r_661_))
{
lean_object* v_size_688_; 
v_size_688_ = lean_ctor_get(v_r_661_, 0);
lean_inc(v_size_688_);
v___y_672_ = v___x_687_;
v___y_673_ = v___x_686_;
v___y_674_ = v_size_688_;
goto v___jp_671_;
}
else
{
lean_object* v___x_689_; 
v___x_689_ = lean_unsigned_to_nat(0u);
v___y_672_ = v___x_687_;
v___y_673_ = v___x_686_;
v___y_674_ = v___x_689_;
goto v___jp_671_;
}
}
}
}
}
else
{
lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_703_; 
v___x_699_ = lean_nat_add(v___x_636_, v_size_645_);
v___x_700_ = lean_nat_add(v___x_699_, v_size_631_);
lean_dec(v_size_631_);
v___x_701_ = lean_nat_add(v___x_699_, v_size_657_);
lean_dec(v___x_699_);
if (v_isShared_656_ == 0)
{
lean_ctor_set(v___x_655_, 4, v_l_634_);
lean_ctor_set(v___x_655_, 3, v_tree_642_);
lean_ctor_set(v___x_655_, 2, v_v_644_);
lean_ctor_set(v___x_655_, 1, v_k_643_);
lean_ctor_set(v___x_655_, 0, v___x_701_);
v___x_703_ = v___x_655_;
goto v_reusejp_702_;
}
else
{
lean_object* v_reuseFailAlloc_707_; 
v_reuseFailAlloc_707_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_707_, 0, v___x_701_);
lean_ctor_set(v_reuseFailAlloc_707_, 1, v_k_643_);
lean_ctor_set(v_reuseFailAlloc_707_, 2, v_v_644_);
lean_ctor_set(v_reuseFailAlloc_707_, 3, v_tree_642_);
lean_ctor_set(v_reuseFailAlloc_707_, 4, v_l_634_);
v___x_703_ = v_reuseFailAlloc_707_;
goto v_reusejp_702_;
}
v_reusejp_702_:
{
lean_object* v___x_705_; 
if (v_isShared_640_ == 0)
{
lean_ctor_set(v___x_639_, 4, v_r_635_);
lean_ctor_set(v___x_639_, 3, v___x_703_);
lean_ctor_set(v___x_639_, 2, v_v_633_);
lean_ctor_set(v___x_639_, 1, v_k_632_);
lean_ctor_set(v___x_639_, 0, v___x_700_);
v___x_705_ = v___x_639_;
goto v_reusejp_704_;
}
else
{
lean_object* v_reuseFailAlloc_706_; 
v_reuseFailAlloc_706_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_706_, 0, v___x_700_);
lean_ctor_set(v_reuseFailAlloc_706_, 1, v_k_632_);
lean_ctor_set(v_reuseFailAlloc_706_, 2, v_v_633_);
lean_ctor_set(v_reuseFailAlloc_706_, 3, v___x_703_);
lean_ctor_set(v_reuseFailAlloc_706_, 4, v_r_635_);
v___x_705_ = v_reuseFailAlloc_706_;
goto v_reusejp_704_;
}
v_reusejp_704_:
{
return v___x_705_;
}
}
}
}
}
}
else
{
lean_object* v___x_715_; uint8_t v_isShared_716_; uint8_t v_isSharedCheck_767_; 
lean_inc(v_r_635_);
lean_inc(v_v_633_);
lean_inc(v_k_632_);
lean_inc(v_size_631_);
v_isSharedCheck_767_ = !lean_is_exclusive(v_r_463_);
if (v_isSharedCheck_767_ == 0)
{
lean_object* v_unused_768_; lean_object* v_unused_769_; lean_object* v_unused_770_; lean_object* v_unused_771_; lean_object* v_unused_772_; 
v_unused_768_ = lean_ctor_get(v_r_463_, 4);
lean_dec(v_unused_768_);
v_unused_769_ = lean_ctor_get(v_r_463_, 3);
lean_dec(v_unused_769_);
v_unused_770_ = lean_ctor_get(v_r_463_, 2);
lean_dec(v_unused_770_);
v_unused_771_ = lean_ctor_get(v_r_463_, 1);
lean_dec(v_unused_771_);
v_unused_772_ = lean_ctor_get(v_r_463_, 0);
lean_dec(v_unused_772_);
v___x_715_ = v_r_463_;
v_isShared_716_ = v_isSharedCheck_767_;
goto v_resetjp_714_;
}
else
{
lean_dec(v_r_463_);
v___x_715_ = lean_box(0);
v_isShared_716_ = v_isSharedCheck_767_;
goto v_resetjp_714_;
}
v_resetjp_714_:
{
if (!lean_is_scalar(v_l_634_))
{
if (!lean_is_scalar(v_r_635_))
{
lean_object* v_k_717_; lean_object* v_v_718_; lean_object* v_size_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_723_; 
lean_inc(v_tree_642_);
v_k_717_ = lean_ctor_get(v___x_641_, 0);
lean_inc(v_k_717_);
v_v_718_ = lean_ctor_get(v___x_641_, 1);
lean_inc(v_v_718_);
lean_dec_ref(v___x_641_);
v_size_719_ = lean_ctor_get(v_l_634_, 0);
v___x_720_ = lean_nat_add(v___x_636_, v_size_631_);
lean_dec(v_size_631_);
v___x_721_ = lean_nat_add(v___x_636_, v_size_719_);
if (v_isShared_716_ == 0)
{
lean_ctor_set(v___x_715_, 4, v_l_634_);
lean_ctor_set(v___x_715_, 3, v_tree_642_);
lean_ctor_set(v___x_715_, 2, v_v_718_);
lean_ctor_set(v___x_715_, 1, v_k_717_);
lean_ctor_set(v___x_715_, 0, v___x_721_);
v___x_723_ = v___x_715_;
goto v_reusejp_722_;
}
else
{
lean_object* v_reuseFailAlloc_727_; 
v_reuseFailAlloc_727_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_727_, 0, v___x_721_);
lean_ctor_set(v_reuseFailAlloc_727_, 1, v_k_717_);
lean_ctor_set(v_reuseFailAlloc_727_, 2, v_v_718_);
lean_ctor_set(v_reuseFailAlloc_727_, 3, v_tree_642_);
lean_ctor_set(v_reuseFailAlloc_727_, 4, v_l_634_);
v___x_723_ = v_reuseFailAlloc_727_;
goto v_reusejp_722_;
}
v_reusejp_722_:
{
lean_object* v___x_725_; 
if (v_isShared_640_ == 0)
{
lean_ctor_set(v___x_639_, 4, v_r_635_);
lean_ctor_set(v___x_639_, 3, v___x_723_);
lean_ctor_set(v___x_639_, 2, v_v_633_);
lean_ctor_set(v___x_639_, 1, v_k_632_);
lean_ctor_set(v___x_639_, 0, v___x_720_);
v___x_725_ = v___x_639_;
goto v_reusejp_724_;
}
else
{
lean_object* v_reuseFailAlloc_726_; 
v_reuseFailAlloc_726_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_726_, 0, v___x_720_);
lean_ctor_set(v_reuseFailAlloc_726_, 1, v_k_632_);
lean_ctor_set(v_reuseFailAlloc_726_, 2, v_v_633_);
lean_ctor_set(v_reuseFailAlloc_726_, 3, v___x_723_);
lean_ctor_set(v_reuseFailAlloc_726_, 4, v_r_635_);
v___x_725_ = v_reuseFailAlloc_726_;
goto v_reusejp_724_;
}
v_reusejp_724_:
{
return v___x_725_;
}
}
}
else
{
lean_object* v_k_728_; lean_object* v_v_729_; lean_object* v_k_730_; lean_object* v_v_731_; lean_object* v___x_733_; uint8_t v_isShared_734_; uint8_t v_isSharedCheck_745_; 
lean_dec(v_size_631_);
v_k_728_ = lean_ctor_get(v___x_641_, 0);
lean_inc(v_k_728_);
v_v_729_ = lean_ctor_get(v___x_641_, 1);
lean_inc(v_v_729_);
lean_dec_ref(v___x_641_);
v_k_730_ = lean_ctor_get(v_l_634_, 1);
v_v_731_ = lean_ctor_get(v_l_634_, 2);
v_isSharedCheck_745_ = !lean_is_exclusive(v_l_634_);
if (v_isSharedCheck_745_ == 0)
{
lean_object* v_unused_746_; lean_object* v_unused_747_; lean_object* v_unused_748_; 
v_unused_746_ = lean_ctor_get(v_l_634_, 4);
lean_dec(v_unused_746_);
v_unused_747_ = lean_ctor_get(v_l_634_, 3);
lean_dec(v_unused_747_);
v_unused_748_ = lean_ctor_get(v_l_634_, 0);
lean_dec(v_unused_748_);
v___x_733_ = v_l_634_;
v_isShared_734_ = v_isSharedCheck_745_;
goto v_resetjp_732_;
}
else
{
lean_inc(v_v_731_);
lean_inc(v_k_730_);
lean_dec(v_l_634_);
v___x_733_ = lean_box(0);
v_isShared_734_ = v_isSharedCheck_745_;
goto v_resetjp_732_;
}
v_resetjp_732_:
{
lean_object* v___x_735_; lean_object* v___x_737_; 
v___x_735_ = lean_unsigned_to_nat(3u);
if (v_isShared_734_ == 0)
{
lean_ctor_set(v___x_733_, 4, v_r_635_);
lean_ctor_set(v___x_733_, 3, v_r_635_);
lean_ctor_set(v___x_733_, 2, v_v_729_);
lean_ctor_set(v___x_733_, 1, v_k_728_);
lean_ctor_set(v___x_733_, 0, v___x_636_);
v___x_737_ = v___x_733_;
goto v_reusejp_736_;
}
else
{
lean_object* v_reuseFailAlloc_744_; 
v_reuseFailAlloc_744_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_744_, 0, v___x_636_);
lean_ctor_set(v_reuseFailAlloc_744_, 1, v_k_728_);
lean_ctor_set(v_reuseFailAlloc_744_, 2, v_v_729_);
lean_ctor_set(v_reuseFailAlloc_744_, 3, v_r_635_);
lean_ctor_set(v_reuseFailAlloc_744_, 4, v_r_635_);
v___x_737_ = v_reuseFailAlloc_744_;
goto v_reusejp_736_;
}
v_reusejp_736_:
{
lean_object* v___x_739_; 
if (v_isShared_716_ == 0)
{
lean_ctor_set(v___x_715_, 3, v_r_635_);
lean_ctor_set(v___x_715_, 0, v___x_636_);
v___x_739_ = v___x_715_;
goto v_reusejp_738_;
}
else
{
lean_object* v_reuseFailAlloc_743_; 
v_reuseFailAlloc_743_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_743_, 0, v___x_636_);
lean_ctor_set(v_reuseFailAlloc_743_, 1, v_k_632_);
lean_ctor_set(v_reuseFailAlloc_743_, 2, v_v_633_);
lean_ctor_set(v_reuseFailAlloc_743_, 3, v_r_635_);
lean_ctor_set(v_reuseFailAlloc_743_, 4, v_r_635_);
v___x_739_ = v_reuseFailAlloc_743_;
goto v_reusejp_738_;
}
v_reusejp_738_:
{
lean_object* v___x_741_; 
if (v_isShared_640_ == 0)
{
lean_ctor_set(v___x_639_, 4, v___x_739_);
lean_ctor_set(v___x_639_, 3, v___x_737_);
lean_ctor_set(v___x_639_, 2, v_v_731_);
lean_ctor_set(v___x_639_, 1, v_k_730_);
lean_ctor_set(v___x_639_, 0, v___x_735_);
v___x_741_ = v___x_639_;
goto v_reusejp_740_;
}
else
{
lean_object* v_reuseFailAlloc_742_; 
v_reuseFailAlloc_742_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_742_, 0, v___x_735_);
lean_ctor_set(v_reuseFailAlloc_742_, 1, v_k_730_);
lean_ctor_set(v_reuseFailAlloc_742_, 2, v_v_731_);
lean_ctor_set(v_reuseFailAlloc_742_, 3, v___x_737_);
lean_ctor_set(v_reuseFailAlloc_742_, 4, v___x_739_);
v___x_741_ = v_reuseFailAlloc_742_;
goto v_reusejp_740_;
}
v_reusejp_740_:
{
return v___x_741_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_635_))
{
lean_object* v_k_749_; lean_object* v_v_750_; lean_object* v___x_751_; lean_object* v___x_753_; 
lean_dec(v_size_631_);
v_k_749_ = lean_ctor_get(v___x_641_, 0);
lean_inc(v_k_749_);
v_v_750_ = lean_ctor_get(v___x_641_, 1);
lean_inc(v_v_750_);
lean_dec_ref(v___x_641_);
v___x_751_ = lean_unsigned_to_nat(3u);
if (v_isShared_716_ == 0)
{
lean_ctor_set(v___x_715_, 4, v_l_634_);
lean_ctor_set(v___x_715_, 2, v_v_750_);
lean_ctor_set(v___x_715_, 1, v_k_749_);
lean_ctor_set(v___x_715_, 0, v___x_636_);
v___x_753_ = v___x_715_;
goto v_reusejp_752_;
}
else
{
lean_object* v_reuseFailAlloc_757_; 
v_reuseFailAlloc_757_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_757_, 0, v___x_636_);
lean_ctor_set(v_reuseFailAlloc_757_, 1, v_k_749_);
lean_ctor_set(v_reuseFailAlloc_757_, 2, v_v_750_);
lean_ctor_set(v_reuseFailAlloc_757_, 3, v_l_634_);
lean_ctor_set(v_reuseFailAlloc_757_, 4, v_l_634_);
v___x_753_ = v_reuseFailAlloc_757_;
goto v_reusejp_752_;
}
v_reusejp_752_:
{
lean_object* v___x_755_; 
if (v_isShared_640_ == 0)
{
lean_ctor_set(v___x_639_, 4, v_r_635_);
lean_ctor_set(v___x_639_, 3, v___x_753_);
lean_ctor_set(v___x_639_, 2, v_v_633_);
lean_ctor_set(v___x_639_, 1, v_k_632_);
lean_ctor_set(v___x_639_, 0, v___x_751_);
v___x_755_ = v___x_639_;
goto v_reusejp_754_;
}
else
{
lean_object* v_reuseFailAlloc_756_; 
v_reuseFailAlloc_756_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_756_, 0, v___x_751_);
lean_ctor_set(v_reuseFailAlloc_756_, 1, v_k_632_);
lean_ctor_set(v_reuseFailAlloc_756_, 2, v_v_633_);
lean_ctor_set(v_reuseFailAlloc_756_, 3, v___x_753_);
lean_ctor_set(v_reuseFailAlloc_756_, 4, v_r_635_);
v___x_755_ = v_reuseFailAlloc_756_;
goto v_reusejp_754_;
}
v_reusejp_754_:
{
return v___x_755_;
}
}
}
else
{
lean_object* v_k_758_; lean_object* v_v_759_; lean_object* v___x_761_; 
v_k_758_ = lean_ctor_get(v___x_641_, 0);
lean_inc(v_k_758_);
v_v_759_ = lean_ctor_get(v___x_641_, 1);
lean_inc(v_v_759_);
lean_dec_ref(v___x_641_);
if (v_isShared_716_ == 0)
{
lean_ctor_set(v___x_715_, 3, v_r_635_);
v___x_761_ = v___x_715_;
goto v_reusejp_760_;
}
else
{
lean_object* v_reuseFailAlloc_766_; 
v_reuseFailAlloc_766_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_766_, 0, v_size_631_);
lean_ctor_set(v_reuseFailAlloc_766_, 1, v_k_632_);
lean_ctor_set(v_reuseFailAlloc_766_, 2, v_v_633_);
lean_ctor_set(v_reuseFailAlloc_766_, 3, v_r_635_);
lean_ctor_set(v_reuseFailAlloc_766_, 4, v_r_635_);
v___x_761_ = v_reuseFailAlloc_766_;
goto v_reusejp_760_;
}
v_reusejp_760_:
{
lean_object* v___x_762_; lean_object* v___x_764_; 
v___x_762_ = lean_unsigned_to_nat(2u);
if (v_isShared_640_ == 0)
{
lean_ctor_set(v___x_639_, 4, v___x_761_);
lean_ctor_set(v___x_639_, 3, v_r_635_);
lean_ctor_set(v___x_639_, 2, v_v_759_);
lean_ctor_set(v___x_639_, 1, v_k_758_);
lean_ctor_set(v___x_639_, 0, v___x_762_);
v___x_764_ = v___x_639_;
goto v_reusejp_763_;
}
else
{
lean_object* v_reuseFailAlloc_765_; 
v_reuseFailAlloc_765_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_765_, 0, v___x_762_);
lean_ctor_set(v_reuseFailAlloc_765_, 1, v_k_758_);
lean_ctor_set(v_reuseFailAlloc_765_, 2, v_v_759_);
lean_ctor_set(v_reuseFailAlloc_765_, 3, v_r_635_);
lean_ctor_set(v_reuseFailAlloc_765_, 4, v___x_761_);
v___x_764_ = v_reuseFailAlloc_765_;
goto v_reusejp_763_;
}
v_reusejp_763_:
{
return v___x_764_;
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_780_; uint8_t v_isShared_781_; uint8_t v_isSharedCheck_922_; 
lean_inc(v_r_635_);
lean_inc(v_v_633_);
lean_inc(v_k_632_);
v_isSharedCheck_922_ = !lean_is_exclusive(v_r_463_);
if (v_isSharedCheck_922_ == 0)
{
lean_object* v_unused_923_; lean_object* v_unused_924_; lean_object* v_unused_925_; lean_object* v_unused_926_; lean_object* v_unused_927_; 
v_unused_923_ = lean_ctor_get(v_r_463_, 4);
lean_dec(v_unused_923_);
v_unused_924_ = lean_ctor_get(v_r_463_, 3);
lean_dec(v_unused_924_);
v_unused_925_ = lean_ctor_get(v_r_463_, 2);
lean_dec(v_unused_925_);
v_unused_926_ = lean_ctor_get(v_r_463_, 1);
lean_dec(v_unused_926_);
v_unused_927_ = lean_ctor_get(v_r_463_, 0);
lean_dec(v_unused_927_);
v___x_780_ = v_r_463_;
v_isShared_781_ = v_isSharedCheck_922_;
goto v_resetjp_779_;
}
else
{
lean_dec(v_r_463_);
v___x_780_ = lean_box(0);
v_isShared_781_ = v_isSharedCheck_922_;
goto v_resetjp_779_;
}
v_resetjp_779_:
{
lean_object* v___x_782_; lean_object* v_tree_783_; 
v___x_782_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_632_, v_v_633_, v_l_634_, v_r_635_);
v_tree_783_ = lean_ctor_get(v___x_782_, 2);
if (!lean_is_scalar(v_tree_783_))
{
lean_object* v_k_784_; lean_object* v_v_785_; lean_object* v_size_786_; lean_object* v___x_787_; lean_object* v___x_788_; uint8_t v___x_789_; 
lean_inc_ref(v_tree_783_);
v_k_784_ = lean_ctor_get(v___x_782_, 0);
lean_inc(v_k_784_);
v_v_785_ = lean_ctor_get(v___x_782_, 1);
lean_inc(v_v_785_);
lean_dec_ref(v___x_782_);
v_size_786_ = lean_ctor_get(v_tree_783_, 0);
v___x_787_ = lean_unsigned_to_nat(3u);
v___x_788_ = lean_nat_mul(v___x_787_, v_size_786_);
v___x_789_ = lean_nat_dec_lt(v___x_788_, v_size_626_);
lean_dec(v___x_788_);
if (v___x_789_ == 0)
{
lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_793_; 
lean_dec(v_r_630_);
v___x_790_ = lean_nat_add(v___x_636_, v_size_626_);
v___x_791_ = lean_nat_add(v___x_790_, v_size_786_);
lean_dec(v___x_790_);
if (v_isShared_781_ == 0)
{
lean_ctor_set(v___x_780_, 4, v_tree_783_);
lean_ctor_set(v___x_780_, 3, v_l_462_);
lean_ctor_set(v___x_780_, 2, v_v_785_);
lean_ctor_set(v___x_780_, 1, v_k_784_);
lean_ctor_set(v___x_780_, 0, v___x_791_);
v___x_793_ = v___x_780_;
goto v_reusejp_792_;
}
else
{
lean_object* v_reuseFailAlloc_794_; 
v_reuseFailAlloc_794_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_794_, 0, v___x_791_);
lean_ctor_set(v_reuseFailAlloc_794_, 1, v_k_784_);
lean_ctor_set(v_reuseFailAlloc_794_, 2, v_v_785_);
lean_ctor_set(v_reuseFailAlloc_794_, 3, v_l_462_);
lean_ctor_set(v_reuseFailAlloc_794_, 4, v_tree_783_);
v___x_793_ = v_reuseFailAlloc_794_;
goto v_reusejp_792_;
}
v_reusejp_792_:
{
return v___x_793_;
}
}
else
{
lean_object* v___x_796_; uint8_t v_isShared_797_; uint8_t v_isSharedCheck_851_; 
lean_inc(v_l_629_);
lean_inc(v_v_628_);
lean_inc(v_k_627_);
lean_inc(v_size_626_);
v_isSharedCheck_851_ = !lean_is_exclusive(v_l_462_);
if (v_isSharedCheck_851_ == 0)
{
lean_object* v_unused_852_; lean_object* v_unused_853_; lean_object* v_unused_854_; lean_object* v_unused_855_; lean_object* v_unused_856_; 
v_unused_852_ = lean_ctor_get(v_l_462_, 4);
lean_dec(v_unused_852_);
v_unused_853_ = lean_ctor_get(v_l_462_, 3);
lean_dec(v_unused_853_);
v_unused_854_ = lean_ctor_get(v_l_462_, 2);
lean_dec(v_unused_854_);
v_unused_855_ = lean_ctor_get(v_l_462_, 1);
lean_dec(v_unused_855_);
v_unused_856_ = lean_ctor_get(v_l_462_, 0);
lean_dec(v_unused_856_);
v___x_796_ = v_l_462_;
v_isShared_797_ = v_isSharedCheck_851_;
goto v_resetjp_795_;
}
else
{
lean_dec(v_l_462_);
v___x_796_ = lean_box(0);
v_isShared_797_ = v_isSharedCheck_851_;
goto v_resetjp_795_;
}
v_resetjp_795_:
{
lean_object* v_size_798_; lean_object* v_size_799_; lean_object* v_k_800_; lean_object* v_v_801_; lean_object* v_l_802_; lean_object* v_r_803_; lean_object* v___x_804_; lean_object* v___x_805_; uint8_t v___x_806_; 
v_size_798_ = lean_ctor_get(v_l_629_, 0);
v_size_799_ = lean_ctor_get(v_r_630_, 0);
v_k_800_ = lean_ctor_get(v_r_630_, 1);
v_v_801_ = lean_ctor_get(v_r_630_, 2);
v_l_802_ = lean_ctor_get(v_r_630_, 3);
v_r_803_ = lean_ctor_get(v_r_630_, 4);
v___x_804_ = lean_unsigned_to_nat(2u);
v___x_805_ = lean_nat_mul(v___x_804_, v_size_798_);
v___x_806_ = lean_nat_dec_lt(v_size_799_, v___x_805_);
lean_dec(v___x_805_);
if (v___x_806_ == 0)
{
lean_object* v___x_808_; uint8_t v_isShared_809_; uint8_t v_isSharedCheck_835_; 
lean_inc(v_r_803_);
lean_inc(v_l_802_);
lean_inc(v_v_801_);
lean_inc(v_k_800_);
v_isSharedCheck_835_ = !lean_is_exclusive(v_r_630_);
if (v_isSharedCheck_835_ == 0)
{
lean_object* v_unused_836_; lean_object* v_unused_837_; lean_object* v_unused_838_; lean_object* v_unused_839_; lean_object* v_unused_840_; 
v_unused_836_ = lean_ctor_get(v_r_630_, 4);
lean_dec(v_unused_836_);
v_unused_837_ = lean_ctor_get(v_r_630_, 3);
lean_dec(v_unused_837_);
v_unused_838_ = lean_ctor_get(v_r_630_, 2);
lean_dec(v_unused_838_);
v_unused_839_ = lean_ctor_get(v_r_630_, 1);
lean_dec(v_unused_839_);
v_unused_840_ = lean_ctor_get(v_r_630_, 0);
lean_dec(v_unused_840_);
v___x_808_ = v_r_630_;
v_isShared_809_ = v_isSharedCheck_835_;
goto v_resetjp_807_;
}
else
{
lean_dec(v_r_630_);
v___x_808_ = lean_box(0);
v_isShared_809_ = v_isSharedCheck_835_;
goto v_resetjp_807_;
}
v_resetjp_807_:
{
lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___y_813_; lean_object* v___y_814_; lean_object* v___y_815_; lean_object* v___x_823_; lean_object* v___y_825_; 
v___x_810_ = lean_nat_add(v___x_636_, v_size_626_);
lean_dec(v_size_626_);
v___x_811_ = lean_nat_add(v___x_810_, v_size_786_);
lean_dec(v___x_810_);
v___x_823_ = lean_nat_add(v___x_636_, v_size_798_);
if (!lean_is_scalar(v_l_802_))
{
lean_object* v_size_833_; 
v_size_833_ = lean_ctor_get(v_l_802_, 0);
lean_inc(v_size_833_);
v___y_825_ = v_size_833_;
goto v___jp_824_;
}
else
{
lean_object* v___x_834_; 
v___x_834_ = lean_unsigned_to_nat(0u);
v___y_825_ = v___x_834_;
goto v___jp_824_;
}
v___jp_812_:
{
lean_object* v___x_816_; lean_object* v___x_818_; 
v___x_816_ = lean_nat_add(v___y_814_, v___y_815_);
lean_dec(v___y_815_);
lean_dec(v___y_814_);
if (v_isShared_809_ == 0)
{
lean_ctor_set(v___x_808_, 4, v_tree_783_);
lean_ctor_set(v___x_808_, 3, v_r_803_);
lean_ctor_set(v___x_808_, 2, v_v_785_);
lean_ctor_set(v___x_808_, 1, v_k_784_);
lean_ctor_set(v___x_808_, 0, v___x_816_);
v___x_818_ = v___x_808_;
goto v_reusejp_817_;
}
else
{
lean_object* v_reuseFailAlloc_822_; 
v_reuseFailAlloc_822_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_822_, 0, v___x_816_);
lean_ctor_set(v_reuseFailAlloc_822_, 1, v_k_784_);
lean_ctor_set(v_reuseFailAlloc_822_, 2, v_v_785_);
lean_ctor_set(v_reuseFailAlloc_822_, 3, v_r_803_);
lean_ctor_set(v_reuseFailAlloc_822_, 4, v_tree_783_);
v___x_818_ = v_reuseFailAlloc_822_;
goto v_reusejp_817_;
}
v_reusejp_817_:
{
lean_object* v___x_820_; 
if (v_isShared_781_ == 0)
{
lean_ctor_set(v___x_780_, 4, v___x_818_);
lean_ctor_set(v___x_780_, 3, v___y_813_);
lean_ctor_set(v___x_780_, 2, v_v_801_);
lean_ctor_set(v___x_780_, 1, v_k_800_);
lean_ctor_set(v___x_780_, 0, v___x_811_);
v___x_820_ = v___x_780_;
goto v_reusejp_819_;
}
else
{
lean_object* v_reuseFailAlloc_821_; 
v_reuseFailAlloc_821_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_821_, 0, v___x_811_);
lean_ctor_set(v_reuseFailAlloc_821_, 1, v_k_800_);
lean_ctor_set(v_reuseFailAlloc_821_, 2, v_v_801_);
lean_ctor_set(v_reuseFailAlloc_821_, 3, v___y_813_);
lean_ctor_set(v_reuseFailAlloc_821_, 4, v___x_818_);
v___x_820_ = v_reuseFailAlloc_821_;
goto v_reusejp_819_;
}
v_reusejp_819_:
{
return v___x_820_;
}
}
}
v___jp_824_:
{
lean_object* v___x_826_; lean_object* v___x_828_; 
v___x_826_ = lean_nat_add(v___x_823_, v___y_825_);
lean_dec(v___y_825_);
lean_dec(v___x_823_);
if (v_isShared_797_ == 0)
{
lean_ctor_set(v___x_796_, 4, v_l_802_);
lean_ctor_set(v___x_796_, 0, v___x_826_);
v___x_828_ = v___x_796_;
goto v_reusejp_827_;
}
else
{
lean_object* v_reuseFailAlloc_832_; 
v_reuseFailAlloc_832_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_832_, 0, v___x_826_);
lean_ctor_set(v_reuseFailAlloc_832_, 1, v_k_627_);
lean_ctor_set(v_reuseFailAlloc_832_, 2, v_v_628_);
lean_ctor_set(v_reuseFailAlloc_832_, 3, v_l_629_);
lean_ctor_set(v_reuseFailAlloc_832_, 4, v_l_802_);
v___x_828_ = v_reuseFailAlloc_832_;
goto v_reusejp_827_;
}
v_reusejp_827_:
{
lean_object* v___x_829_; 
v___x_829_ = lean_nat_add(v___x_636_, v_size_786_);
if (!lean_is_scalar(v_r_803_))
{
lean_object* v_size_830_; 
v_size_830_ = lean_ctor_get(v_r_803_, 0);
lean_inc(v_size_830_);
v___y_813_ = v___x_828_;
v___y_814_ = v___x_829_;
v___y_815_ = v_size_830_;
goto v___jp_812_;
}
else
{
lean_object* v___x_831_; 
v___x_831_ = lean_unsigned_to_nat(0u);
v___y_813_ = v___x_828_;
v___y_814_ = v___x_829_;
v___y_815_ = v___x_831_;
goto v___jp_812_;
}
}
}
}
}
else
{
lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_846_; 
v___x_841_ = lean_nat_add(v___x_636_, v_size_626_);
lean_dec(v_size_626_);
v___x_842_ = lean_nat_add(v___x_841_, v_size_786_);
lean_dec(v___x_841_);
v___x_843_ = lean_nat_add(v___x_636_, v_size_786_);
v___x_844_ = lean_nat_add(v___x_843_, v_size_799_);
lean_dec(v___x_843_);
if (v_isShared_781_ == 0)
{
lean_ctor_set(v___x_780_, 4, v_tree_783_);
lean_ctor_set(v___x_780_, 3, v_r_630_);
lean_ctor_set(v___x_780_, 2, v_v_785_);
lean_ctor_set(v___x_780_, 1, v_k_784_);
lean_ctor_set(v___x_780_, 0, v___x_844_);
v___x_846_ = v___x_780_;
goto v_reusejp_845_;
}
else
{
lean_object* v_reuseFailAlloc_850_; 
v_reuseFailAlloc_850_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_850_, 0, v___x_844_);
lean_ctor_set(v_reuseFailAlloc_850_, 1, v_k_784_);
lean_ctor_set(v_reuseFailAlloc_850_, 2, v_v_785_);
lean_ctor_set(v_reuseFailAlloc_850_, 3, v_r_630_);
lean_ctor_set(v_reuseFailAlloc_850_, 4, v_tree_783_);
v___x_846_ = v_reuseFailAlloc_850_;
goto v_reusejp_845_;
}
v_reusejp_845_:
{
lean_object* v___x_848_; 
if (v_isShared_797_ == 0)
{
lean_ctor_set(v___x_796_, 4, v___x_846_);
lean_ctor_set(v___x_796_, 0, v___x_842_);
v___x_848_ = v___x_796_;
goto v_reusejp_847_;
}
else
{
lean_object* v_reuseFailAlloc_849_; 
v_reuseFailAlloc_849_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_849_, 0, v___x_842_);
lean_ctor_set(v_reuseFailAlloc_849_, 1, v_k_627_);
lean_ctor_set(v_reuseFailAlloc_849_, 2, v_v_628_);
lean_ctor_set(v_reuseFailAlloc_849_, 3, v_l_629_);
lean_ctor_set(v_reuseFailAlloc_849_, 4, v___x_846_);
v___x_848_ = v_reuseFailAlloc_849_;
goto v_reusejp_847_;
}
v_reusejp_847_:
{
return v___x_848_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_l_629_))
{
lean_object* v___x_858_; uint8_t v_isShared_859_; uint8_t v_isSharedCheck_880_; 
lean_inc_ref(v_l_629_);
lean_inc(v_v_628_);
lean_inc(v_k_627_);
lean_inc(v_size_626_);
v_isSharedCheck_880_ = !lean_is_exclusive(v_l_462_);
if (v_isSharedCheck_880_ == 0)
{
lean_object* v_unused_881_; lean_object* v_unused_882_; lean_object* v_unused_883_; lean_object* v_unused_884_; lean_object* v_unused_885_; 
v_unused_881_ = lean_ctor_get(v_l_462_, 4);
lean_dec(v_unused_881_);
v_unused_882_ = lean_ctor_get(v_l_462_, 3);
lean_dec(v_unused_882_);
v_unused_883_ = lean_ctor_get(v_l_462_, 2);
lean_dec(v_unused_883_);
v_unused_884_ = lean_ctor_get(v_l_462_, 1);
lean_dec(v_unused_884_);
v_unused_885_ = lean_ctor_get(v_l_462_, 0);
lean_dec(v_unused_885_);
v___x_858_ = v_l_462_;
v_isShared_859_ = v_isSharedCheck_880_;
goto v_resetjp_857_;
}
else
{
lean_dec(v_l_462_);
v___x_858_ = lean_box(0);
v_isShared_859_ = v_isSharedCheck_880_;
goto v_resetjp_857_;
}
v_resetjp_857_:
{
if (!lean_is_scalar(v_r_630_))
{
lean_object* v_k_860_; lean_object* v_v_861_; lean_object* v_size_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_866_; 
lean_inc(v_tree_783_);
v_k_860_ = lean_ctor_get(v___x_782_, 0);
lean_inc(v_k_860_);
v_v_861_ = lean_ctor_get(v___x_782_, 1);
lean_inc(v_v_861_);
lean_dec_ref(v___x_782_);
v_size_862_ = lean_ctor_get(v_r_630_, 0);
v___x_863_ = lean_nat_add(v___x_636_, v_size_626_);
lean_dec(v_size_626_);
v___x_864_ = lean_nat_add(v___x_636_, v_size_862_);
if (v_isShared_781_ == 0)
{
lean_ctor_set(v___x_780_, 4, v_tree_783_);
lean_ctor_set(v___x_780_, 3, v_r_630_);
lean_ctor_set(v___x_780_, 2, v_v_861_);
lean_ctor_set(v___x_780_, 1, v_k_860_);
lean_ctor_set(v___x_780_, 0, v___x_864_);
v___x_866_ = v___x_780_;
goto v_reusejp_865_;
}
else
{
lean_object* v_reuseFailAlloc_870_; 
v_reuseFailAlloc_870_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_870_, 0, v___x_864_);
lean_ctor_set(v_reuseFailAlloc_870_, 1, v_k_860_);
lean_ctor_set(v_reuseFailAlloc_870_, 2, v_v_861_);
lean_ctor_set(v_reuseFailAlloc_870_, 3, v_r_630_);
lean_ctor_set(v_reuseFailAlloc_870_, 4, v_tree_783_);
v___x_866_ = v_reuseFailAlloc_870_;
goto v_reusejp_865_;
}
v_reusejp_865_:
{
lean_object* v___x_868_; 
if (v_isShared_859_ == 0)
{
lean_ctor_set(v___x_858_, 4, v___x_866_);
lean_ctor_set(v___x_858_, 0, v___x_863_);
v___x_868_ = v___x_858_;
goto v_reusejp_867_;
}
else
{
lean_object* v_reuseFailAlloc_869_; 
v_reuseFailAlloc_869_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_869_, 0, v___x_863_);
lean_ctor_set(v_reuseFailAlloc_869_, 1, v_k_627_);
lean_ctor_set(v_reuseFailAlloc_869_, 2, v_v_628_);
lean_ctor_set(v_reuseFailAlloc_869_, 3, v_l_629_);
lean_ctor_set(v_reuseFailAlloc_869_, 4, v___x_866_);
v___x_868_ = v_reuseFailAlloc_869_;
goto v_reusejp_867_;
}
v_reusejp_867_:
{
return v___x_868_;
}
}
}
else
{
lean_object* v_k_871_; lean_object* v_v_872_; lean_object* v___x_873_; lean_object* v___x_875_; 
lean_dec(v_size_626_);
v_k_871_ = lean_ctor_get(v___x_782_, 0);
lean_inc(v_k_871_);
v_v_872_ = lean_ctor_get(v___x_782_, 1);
lean_inc(v_v_872_);
lean_dec_ref(v___x_782_);
v___x_873_ = lean_unsigned_to_nat(3u);
if (v_isShared_781_ == 0)
{
lean_ctor_set(v___x_780_, 4, v_r_630_);
lean_ctor_set(v___x_780_, 3, v_r_630_);
lean_ctor_set(v___x_780_, 2, v_v_872_);
lean_ctor_set(v___x_780_, 1, v_k_871_);
lean_ctor_set(v___x_780_, 0, v___x_636_);
v___x_875_ = v___x_780_;
goto v_reusejp_874_;
}
else
{
lean_object* v_reuseFailAlloc_879_; 
v_reuseFailAlloc_879_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_879_, 0, v___x_636_);
lean_ctor_set(v_reuseFailAlloc_879_, 1, v_k_871_);
lean_ctor_set(v_reuseFailAlloc_879_, 2, v_v_872_);
lean_ctor_set(v_reuseFailAlloc_879_, 3, v_r_630_);
lean_ctor_set(v_reuseFailAlloc_879_, 4, v_r_630_);
v___x_875_ = v_reuseFailAlloc_879_;
goto v_reusejp_874_;
}
v_reusejp_874_:
{
lean_object* v___x_877_; 
if (v_isShared_859_ == 0)
{
lean_ctor_set(v___x_858_, 4, v___x_875_);
lean_ctor_set(v___x_858_, 0, v___x_873_);
v___x_877_ = v___x_858_;
goto v_reusejp_876_;
}
else
{
lean_object* v_reuseFailAlloc_878_; 
v_reuseFailAlloc_878_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_878_, 0, v___x_873_);
lean_ctor_set(v_reuseFailAlloc_878_, 1, v_k_627_);
lean_ctor_set(v_reuseFailAlloc_878_, 2, v_v_628_);
lean_ctor_set(v_reuseFailAlloc_878_, 3, v_l_629_);
lean_ctor_set(v_reuseFailAlloc_878_, 4, v___x_875_);
v___x_877_ = v_reuseFailAlloc_878_;
goto v_reusejp_876_;
}
v_reusejp_876_:
{
return v___x_877_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_630_))
{
lean_object* v___x_887_; uint8_t v_isShared_888_; uint8_t v_isSharedCheck_910_; 
lean_inc(v_l_629_);
lean_inc(v_v_628_);
lean_inc(v_k_627_);
v_isSharedCheck_910_ = !lean_is_exclusive(v_l_462_);
if (v_isSharedCheck_910_ == 0)
{
lean_object* v_unused_911_; lean_object* v_unused_912_; lean_object* v_unused_913_; lean_object* v_unused_914_; lean_object* v_unused_915_; 
v_unused_911_ = lean_ctor_get(v_l_462_, 4);
lean_dec(v_unused_911_);
v_unused_912_ = lean_ctor_get(v_l_462_, 3);
lean_dec(v_unused_912_);
v_unused_913_ = lean_ctor_get(v_l_462_, 2);
lean_dec(v_unused_913_);
v_unused_914_ = lean_ctor_get(v_l_462_, 1);
lean_dec(v_unused_914_);
v_unused_915_ = lean_ctor_get(v_l_462_, 0);
lean_dec(v_unused_915_);
v___x_887_ = v_l_462_;
v_isShared_888_ = v_isSharedCheck_910_;
goto v_resetjp_886_;
}
else
{
lean_dec(v_l_462_);
v___x_887_ = lean_box(0);
v_isShared_888_ = v_isSharedCheck_910_;
goto v_resetjp_886_;
}
v_resetjp_886_:
{
lean_object* v_k_889_; lean_object* v_v_890_; lean_object* v_k_891_; lean_object* v_v_892_; lean_object* v___x_894_; uint8_t v_isShared_895_; uint8_t v_isSharedCheck_906_; 
v_k_889_ = lean_ctor_get(v___x_782_, 0);
lean_inc(v_k_889_);
v_v_890_ = lean_ctor_get(v___x_782_, 1);
lean_inc(v_v_890_);
lean_dec_ref(v___x_782_);
v_k_891_ = lean_ctor_get(v_r_630_, 1);
v_v_892_ = lean_ctor_get(v_r_630_, 2);
v_isSharedCheck_906_ = !lean_is_exclusive(v_r_630_);
if (v_isSharedCheck_906_ == 0)
{
lean_object* v_unused_907_; lean_object* v_unused_908_; lean_object* v_unused_909_; 
v_unused_907_ = lean_ctor_get(v_r_630_, 4);
lean_dec(v_unused_907_);
v_unused_908_ = lean_ctor_get(v_r_630_, 3);
lean_dec(v_unused_908_);
v_unused_909_ = lean_ctor_get(v_r_630_, 0);
lean_dec(v_unused_909_);
v___x_894_ = v_r_630_;
v_isShared_895_ = v_isSharedCheck_906_;
goto v_resetjp_893_;
}
else
{
lean_inc(v_v_892_);
lean_inc(v_k_891_);
lean_dec(v_r_630_);
v___x_894_ = lean_box(0);
v_isShared_895_ = v_isSharedCheck_906_;
goto v_resetjp_893_;
}
v_resetjp_893_:
{
lean_object* v___x_896_; lean_object* v___x_898_; 
v___x_896_ = lean_unsigned_to_nat(3u);
if (v_isShared_895_ == 0)
{
lean_ctor_set(v___x_894_, 4, v_l_629_);
lean_ctor_set(v___x_894_, 3, v_l_629_);
lean_ctor_set(v___x_894_, 2, v_v_628_);
lean_ctor_set(v___x_894_, 1, v_k_627_);
lean_ctor_set(v___x_894_, 0, v___x_636_);
v___x_898_ = v___x_894_;
goto v_reusejp_897_;
}
else
{
lean_object* v_reuseFailAlloc_905_; 
v_reuseFailAlloc_905_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_905_, 0, v___x_636_);
lean_ctor_set(v_reuseFailAlloc_905_, 1, v_k_627_);
lean_ctor_set(v_reuseFailAlloc_905_, 2, v_v_628_);
lean_ctor_set(v_reuseFailAlloc_905_, 3, v_l_629_);
lean_ctor_set(v_reuseFailAlloc_905_, 4, v_l_629_);
v___x_898_ = v_reuseFailAlloc_905_;
goto v_reusejp_897_;
}
v_reusejp_897_:
{
lean_object* v___x_900_; 
if (v_isShared_781_ == 0)
{
lean_ctor_set(v___x_780_, 4, v_l_629_);
lean_ctor_set(v___x_780_, 3, v_l_629_);
lean_ctor_set(v___x_780_, 2, v_v_890_);
lean_ctor_set(v___x_780_, 1, v_k_889_);
lean_ctor_set(v___x_780_, 0, v___x_636_);
v___x_900_ = v___x_780_;
goto v_reusejp_899_;
}
else
{
lean_object* v_reuseFailAlloc_904_; 
v_reuseFailAlloc_904_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_904_, 0, v___x_636_);
lean_ctor_set(v_reuseFailAlloc_904_, 1, v_k_889_);
lean_ctor_set(v_reuseFailAlloc_904_, 2, v_v_890_);
lean_ctor_set(v_reuseFailAlloc_904_, 3, v_l_629_);
lean_ctor_set(v_reuseFailAlloc_904_, 4, v_l_629_);
v___x_900_ = v_reuseFailAlloc_904_;
goto v_reusejp_899_;
}
v_reusejp_899_:
{
lean_object* v___x_902_; 
if (v_isShared_888_ == 0)
{
lean_ctor_set(v___x_887_, 4, v___x_900_);
lean_ctor_set(v___x_887_, 3, v___x_898_);
lean_ctor_set(v___x_887_, 2, v_v_892_);
lean_ctor_set(v___x_887_, 1, v_k_891_);
lean_ctor_set(v___x_887_, 0, v___x_896_);
v___x_902_ = v___x_887_;
goto v_reusejp_901_;
}
else
{
lean_object* v_reuseFailAlloc_903_; 
v_reuseFailAlloc_903_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_903_, 0, v___x_896_);
lean_ctor_set(v_reuseFailAlloc_903_, 1, v_k_891_);
lean_ctor_set(v_reuseFailAlloc_903_, 2, v_v_892_);
lean_ctor_set(v_reuseFailAlloc_903_, 3, v___x_898_);
lean_ctor_set(v_reuseFailAlloc_903_, 4, v___x_900_);
v___x_902_ = v_reuseFailAlloc_903_;
goto v_reusejp_901_;
}
v_reusejp_901_:
{
return v___x_902_;
}
}
}
}
}
}
else
{
lean_object* v_k_916_; lean_object* v_v_917_; lean_object* v___x_918_; lean_object* v___x_920_; 
v_k_916_ = lean_ctor_get(v___x_782_, 0);
lean_inc(v_k_916_);
v_v_917_ = lean_ctor_get(v___x_782_, 1);
lean_inc(v_v_917_);
lean_dec_ref(v___x_782_);
v___x_918_ = lean_unsigned_to_nat(2u);
if (v_isShared_781_ == 0)
{
lean_ctor_set(v___x_780_, 4, v_r_630_);
lean_ctor_set(v___x_780_, 3, v_l_462_);
lean_ctor_set(v___x_780_, 2, v_v_917_);
lean_ctor_set(v___x_780_, 1, v_k_916_);
lean_ctor_set(v___x_780_, 0, v___x_918_);
v___x_920_ = v___x_780_;
goto v_reusejp_919_;
}
else
{
lean_object* v_reuseFailAlloc_921_; 
v_reuseFailAlloc_921_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_921_, 0, v___x_918_);
lean_ctor_set(v_reuseFailAlloc_921_, 1, v_k_916_);
lean_ctor_set(v_reuseFailAlloc_921_, 2, v_v_917_);
lean_ctor_set(v_reuseFailAlloc_921_, 3, v_l_462_);
lean_ctor_set(v_reuseFailAlloc_921_, 4, v_r_630_);
v___x_920_ = v_reuseFailAlloc_921_;
goto v_reusejp_919_;
}
v_reusejp_919_:
{
return v___x_920_;
}
}
}
}
}
}
}
else
{
return v_l_462_;
}
}
else
{
return v_r_463_;
}
}
}
else
{
lean_object* v_impl_928_; lean_object* v___x_929_; 
v_impl_928_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__1___redArg(v_k_458_, v_l_462_);
v___x_929_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_928_))
{
if (!lean_is_scalar(v_r_463_))
{
lean_object* v_size_930_; lean_object* v_size_931_; lean_object* v_k_932_; lean_object* v_v_933_; lean_object* v_l_934_; lean_object* v_r_935_; lean_object* v___x_936_; lean_object* v___x_937_; uint8_t v___x_938_; 
v_size_930_ = lean_ctor_get(v_impl_928_, 0);
v_size_931_ = lean_ctor_get(v_r_463_, 0);
v_k_932_ = lean_ctor_get(v_r_463_, 1);
v_v_933_ = lean_ctor_get(v_r_463_, 2);
v_l_934_ = lean_ctor_get(v_r_463_, 3);
lean_inc(v_l_934_);
v_r_935_ = lean_ctor_get(v_r_463_, 4);
v___x_936_ = lean_unsigned_to_nat(3u);
v___x_937_ = lean_nat_mul(v___x_936_, v_size_930_);
v___x_938_ = lean_nat_dec_lt(v___x_937_, v_size_931_);
lean_dec(v___x_937_);
if (v___x_938_ == 0)
{
lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_942_; 
lean_dec(v_l_934_);
v___x_939_ = lean_nat_add(v___x_929_, v_size_930_);
v___x_940_ = lean_nat_add(v___x_939_, v_size_931_);
lean_dec(v___x_939_);
if (v_isShared_466_ == 0)
{
lean_ctor_set(v___x_465_, 3, v_impl_928_);
lean_ctor_set(v___x_465_, 0, v___x_940_);
v___x_942_ = v___x_465_;
goto v_reusejp_941_;
}
else
{
lean_object* v_reuseFailAlloc_943_; 
v_reuseFailAlloc_943_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_943_, 0, v___x_940_);
lean_ctor_set(v_reuseFailAlloc_943_, 1, v_k_460_);
lean_ctor_set(v_reuseFailAlloc_943_, 2, v_v_461_);
lean_ctor_set(v_reuseFailAlloc_943_, 3, v_impl_928_);
lean_ctor_set(v_reuseFailAlloc_943_, 4, v_r_463_);
v___x_942_ = v_reuseFailAlloc_943_;
goto v_reusejp_941_;
}
v_reusejp_941_:
{
return v___x_942_;
}
}
else
{
lean_object* v___x_945_; uint8_t v_isShared_946_; uint8_t v_isSharedCheck_998_; 
lean_inc(v_r_935_);
lean_inc(v_v_933_);
lean_inc(v_k_932_);
lean_inc(v_size_931_);
v_isSharedCheck_998_ = !lean_is_exclusive(v_r_463_);
if (v_isSharedCheck_998_ == 0)
{
lean_object* v_unused_999_; lean_object* v_unused_1000_; lean_object* v_unused_1001_; lean_object* v_unused_1002_; lean_object* v_unused_1003_; 
v_unused_999_ = lean_ctor_get(v_r_463_, 4);
lean_dec(v_unused_999_);
v_unused_1000_ = lean_ctor_get(v_r_463_, 3);
lean_dec(v_unused_1000_);
v_unused_1001_ = lean_ctor_get(v_r_463_, 2);
lean_dec(v_unused_1001_);
v_unused_1002_ = lean_ctor_get(v_r_463_, 1);
lean_dec(v_unused_1002_);
v_unused_1003_ = lean_ctor_get(v_r_463_, 0);
lean_dec(v_unused_1003_);
v___x_945_ = v_r_463_;
v_isShared_946_ = v_isSharedCheck_998_;
goto v_resetjp_944_;
}
else
{
lean_dec(v_r_463_);
v___x_945_ = lean_box(0);
v_isShared_946_ = v_isSharedCheck_998_;
goto v_resetjp_944_;
}
v_resetjp_944_:
{
lean_object* v_size_947_; lean_object* v_k_948_; lean_object* v_v_949_; lean_object* v_l_950_; lean_object* v_r_951_; lean_object* v_size_952_; lean_object* v___x_953_; lean_object* v___x_954_; uint8_t v___x_955_; 
v_size_947_ = lean_ctor_get(v_l_934_, 0);
v_k_948_ = lean_ctor_get(v_l_934_, 1);
v_v_949_ = lean_ctor_get(v_l_934_, 2);
v_l_950_ = lean_ctor_get(v_l_934_, 3);
v_r_951_ = lean_ctor_get(v_l_934_, 4);
v_size_952_ = lean_ctor_get(v_r_935_, 0);
v___x_953_ = lean_unsigned_to_nat(2u);
v___x_954_ = lean_nat_mul(v___x_953_, v_size_952_);
v___x_955_ = lean_nat_dec_lt(v_size_947_, v___x_954_);
lean_dec(v___x_954_);
if (v___x_955_ == 0)
{
lean_object* v___x_957_; uint8_t v_isShared_958_; uint8_t v_isSharedCheck_983_; 
lean_inc(v_r_951_);
lean_inc(v_l_950_);
lean_inc(v_v_949_);
lean_inc(v_k_948_);
v_isSharedCheck_983_ = !lean_is_exclusive(v_l_934_);
if (v_isSharedCheck_983_ == 0)
{
lean_object* v_unused_984_; lean_object* v_unused_985_; lean_object* v_unused_986_; lean_object* v_unused_987_; lean_object* v_unused_988_; 
v_unused_984_ = lean_ctor_get(v_l_934_, 4);
lean_dec(v_unused_984_);
v_unused_985_ = lean_ctor_get(v_l_934_, 3);
lean_dec(v_unused_985_);
v_unused_986_ = lean_ctor_get(v_l_934_, 2);
lean_dec(v_unused_986_);
v_unused_987_ = lean_ctor_get(v_l_934_, 1);
lean_dec(v_unused_987_);
v_unused_988_ = lean_ctor_get(v_l_934_, 0);
lean_dec(v_unused_988_);
v___x_957_ = v_l_934_;
v_isShared_958_ = v_isSharedCheck_983_;
goto v_resetjp_956_;
}
else
{
lean_dec(v_l_934_);
v___x_957_ = lean_box(0);
v_isShared_958_ = v_isSharedCheck_983_;
goto v_resetjp_956_;
}
v_resetjp_956_:
{
lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___y_962_; lean_object* v___y_963_; lean_object* v___y_964_; lean_object* v___y_973_; 
v___x_959_ = lean_nat_add(v___x_929_, v_size_930_);
v___x_960_ = lean_nat_add(v___x_959_, v_size_931_);
lean_dec(v_size_931_);
if (!lean_is_scalar(v_l_950_))
{
lean_object* v_size_981_; 
v_size_981_ = lean_ctor_get(v_l_950_, 0);
lean_inc(v_size_981_);
v___y_973_ = v_size_981_;
goto v___jp_972_;
}
else
{
lean_object* v___x_982_; 
v___x_982_ = lean_unsigned_to_nat(0u);
v___y_973_ = v___x_982_;
goto v___jp_972_;
}
v___jp_961_:
{
lean_object* v___x_965_; lean_object* v___x_967_; 
v___x_965_ = lean_nat_add(v___y_962_, v___y_964_);
lean_dec(v___y_964_);
lean_dec(v___y_962_);
if (v_isShared_958_ == 0)
{
lean_ctor_set(v___x_957_, 4, v_r_935_);
lean_ctor_set(v___x_957_, 3, v_r_951_);
lean_ctor_set(v___x_957_, 2, v_v_933_);
lean_ctor_set(v___x_957_, 1, v_k_932_);
lean_ctor_set(v___x_957_, 0, v___x_965_);
v___x_967_ = v___x_957_;
goto v_reusejp_966_;
}
else
{
lean_object* v_reuseFailAlloc_971_; 
v_reuseFailAlloc_971_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_971_, 0, v___x_965_);
lean_ctor_set(v_reuseFailAlloc_971_, 1, v_k_932_);
lean_ctor_set(v_reuseFailAlloc_971_, 2, v_v_933_);
lean_ctor_set(v_reuseFailAlloc_971_, 3, v_r_951_);
lean_ctor_set(v_reuseFailAlloc_971_, 4, v_r_935_);
v___x_967_ = v_reuseFailAlloc_971_;
goto v_reusejp_966_;
}
v_reusejp_966_:
{
lean_object* v___x_969_; 
if (v_isShared_946_ == 0)
{
lean_ctor_set(v___x_945_, 4, v___x_967_);
lean_ctor_set(v___x_945_, 3, v___y_963_);
lean_ctor_set(v___x_945_, 2, v_v_949_);
lean_ctor_set(v___x_945_, 1, v_k_948_);
lean_ctor_set(v___x_945_, 0, v___x_960_);
v___x_969_ = v___x_945_;
goto v_reusejp_968_;
}
else
{
lean_object* v_reuseFailAlloc_970_; 
v_reuseFailAlloc_970_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_970_, 0, v___x_960_);
lean_ctor_set(v_reuseFailAlloc_970_, 1, v_k_948_);
lean_ctor_set(v_reuseFailAlloc_970_, 2, v_v_949_);
lean_ctor_set(v_reuseFailAlloc_970_, 3, v___y_963_);
lean_ctor_set(v_reuseFailAlloc_970_, 4, v___x_967_);
v___x_969_ = v_reuseFailAlloc_970_;
goto v_reusejp_968_;
}
v_reusejp_968_:
{
return v___x_969_;
}
}
}
v___jp_972_:
{
lean_object* v___x_974_; lean_object* v___x_976_; 
v___x_974_ = lean_nat_add(v___x_959_, v___y_973_);
lean_dec(v___y_973_);
lean_dec(v___x_959_);
if (v_isShared_466_ == 0)
{
lean_ctor_set(v___x_465_, 4, v_l_950_);
lean_ctor_set(v___x_465_, 3, v_impl_928_);
lean_ctor_set(v___x_465_, 0, v___x_974_);
v___x_976_ = v___x_465_;
goto v_reusejp_975_;
}
else
{
lean_object* v_reuseFailAlloc_980_; 
v_reuseFailAlloc_980_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_980_, 0, v___x_974_);
lean_ctor_set(v_reuseFailAlloc_980_, 1, v_k_460_);
lean_ctor_set(v_reuseFailAlloc_980_, 2, v_v_461_);
lean_ctor_set(v_reuseFailAlloc_980_, 3, v_impl_928_);
lean_ctor_set(v_reuseFailAlloc_980_, 4, v_l_950_);
v___x_976_ = v_reuseFailAlloc_980_;
goto v_reusejp_975_;
}
v_reusejp_975_:
{
lean_object* v___x_977_; 
v___x_977_ = lean_nat_add(v___x_929_, v_size_952_);
if (!lean_is_scalar(v_r_951_))
{
lean_object* v_size_978_; 
v_size_978_ = lean_ctor_get(v_r_951_, 0);
lean_inc(v_size_978_);
v___y_962_ = v___x_977_;
v___y_963_ = v___x_976_;
v___y_964_ = v_size_978_;
goto v___jp_961_;
}
else
{
lean_object* v___x_979_; 
v___x_979_ = lean_unsigned_to_nat(0u);
v___y_962_ = v___x_977_;
v___y_963_ = v___x_976_;
v___y_964_ = v___x_979_;
goto v___jp_961_;
}
}
}
}
}
else
{
lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_993_; 
v___x_989_ = lean_nat_add(v___x_929_, v_size_930_);
v___x_990_ = lean_nat_add(v___x_989_, v_size_931_);
lean_dec(v_size_931_);
v___x_991_ = lean_nat_add(v___x_989_, v_size_947_);
lean_dec(v___x_989_);
if (v_isShared_946_ == 0)
{
lean_ctor_set(v___x_945_, 4, v_l_934_);
lean_ctor_set(v___x_945_, 3, v_impl_928_);
lean_ctor_set(v___x_945_, 2, v_v_461_);
lean_ctor_set(v___x_945_, 1, v_k_460_);
lean_ctor_set(v___x_945_, 0, v___x_991_);
v___x_993_ = v___x_945_;
goto v_reusejp_992_;
}
else
{
lean_object* v_reuseFailAlloc_997_; 
v_reuseFailAlloc_997_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_997_, 0, v___x_991_);
lean_ctor_set(v_reuseFailAlloc_997_, 1, v_k_460_);
lean_ctor_set(v_reuseFailAlloc_997_, 2, v_v_461_);
lean_ctor_set(v_reuseFailAlloc_997_, 3, v_impl_928_);
lean_ctor_set(v_reuseFailAlloc_997_, 4, v_l_934_);
v___x_993_ = v_reuseFailAlloc_997_;
goto v_reusejp_992_;
}
v_reusejp_992_:
{
lean_object* v___x_995_; 
if (v_isShared_466_ == 0)
{
lean_ctor_set(v___x_465_, 4, v_r_935_);
lean_ctor_set(v___x_465_, 3, v___x_993_);
lean_ctor_set(v___x_465_, 2, v_v_933_);
lean_ctor_set(v___x_465_, 1, v_k_932_);
lean_ctor_set(v___x_465_, 0, v___x_990_);
v___x_995_ = v___x_465_;
goto v_reusejp_994_;
}
else
{
lean_object* v_reuseFailAlloc_996_; 
v_reuseFailAlloc_996_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_996_, 0, v___x_990_);
lean_ctor_set(v_reuseFailAlloc_996_, 1, v_k_932_);
lean_ctor_set(v_reuseFailAlloc_996_, 2, v_v_933_);
lean_ctor_set(v_reuseFailAlloc_996_, 3, v___x_993_);
lean_ctor_set(v_reuseFailAlloc_996_, 4, v_r_935_);
v___x_995_ = v_reuseFailAlloc_996_;
goto v_reusejp_994_;
}
v_reusejp_994_:
{
return v___x_995_;
}
}
}
}
}
}
else
{
lean_object* v_size_1004_; lean_object* v___x_1005_; lean_object* v___x_1007_; 
v_size_1004_ = lean_ctor_get(v_impl_928_, 0);
v___x_1005_ = lean_nat_add(v___x_929_, v_size_1004_);
if (v_isShared_466_ == 0)
{
lean_ctor_set(v___x_465_, 3, v_impl_928_);
lean_ctor_set(v___x_465_, 0, v___x_1005_);
v___x_1007_ = v___x_465_;
goto v_reusejp_1006_;
}
else
{
lean_object* v_reuseFailAlloc_1008_; 
v_reuseFailAlloc_1008_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1008_, 0, v___x_1005_);
lean_ctor_set(v_reuseFailAlloc_1008_, 1, v_k_460_);
lean_ctor_set(v_reuseFailAlloc_1008_, 2, v_v_461_);
lean_ctor_set(v_reuseFailAlloc_1008_, 3, v_impl_928_);
lean_ctor_set(v_reuseFailAlloc_1008_, 4, v_r_463_);
v___x_1007_ = v_reuseFailAlloc_1008_;
goto v_reusejp_1006_;
}
v_reusejp_1006_:
{
return v___x_1007_;
}
}
}
else
{
if (!lean_is_scalar(v_r_463_))
{
lean_object* v_l_1009_; 
v_l_1009_ = lean_ctor_get(v_r_463_, 3);
lean_inc(v_l_1009_);
if (!lean_is_scalar(v_l_1009_))
{
lean_object* v_r_1010_; 
v_r_1010_ = lean_ctor_get(v_r_463_, 4);
lean_inc(v_r_1010_);
if (!lean_is_scalar(v_r_1010_))
{
lean_object* v_size_1011_; lean_object* v_k_1012_; lean_object* v_v_1013_; lean_object* v___x_1015_; uint8_t v_isShared_1016_; uint8_t v_isSharedCheck_1026_; 
v_size_1011_ = lean_ctor_get(v_r_463_, 0);
v_k_1012_ = lean_ctor_get(v_r_463_, 1);
v_v_1013_ = lean_ctor_get(v_r_463_, 2);
v_isSharedCheck_1026_ = !lean_is_exclusive(v_r_463_);
if (v_isSharedCheck_1026_ == 0)
{
lean_object* v_unused_1027_; lean_object* v_unused_1028_; 
v_unused_1027_ = lean_ctor_get(v_r_463_, 4);
lean_dec(v_unused_1027_);
v_unused_1028_ = lean_ctor_get(v_r_463_, 3);
lean_dec(v_unused_1028_);
v___x_1015_ = v_r_463_;
v_isShared_1016_ = v_isSharedCheck_1026_;
goto v_resetjp_1014_;
}
else
{
lean_inc(v_v_1013_);
lean_inc(v_k_1012_);
lean_inc(v_size_1011_);
lean_dec(v_r_463_);
v___x_1015_ = lean_box(0);
v_isShared_1016_ = v_isSharedCheck_1026_;
goto v_resetjp_1014_;
}
v_resetjp_1014_:
{
lean_object* v_size_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1021_; 
v_size_1017_ = lean_ctor_get(v_l_1009_, 0);
v___x_1018_ = lean_nat_add(v___x_929_, v_size_1011_);
lean_dec(v_size_1011_);
v___x_1019_ = lean_nat_add(v___x_929_, v_size_1017_);
if (v_isShared_1016_ == 0)
{
lean_ctor_set(v___x_1015_, 4, v_l_1009_);
lean_ctor_set(v___x_1015_, 3, v_impl_928_);
lean_ctor_set(v___x_1015_, 2, v_v_461_);
lean_ctor_set(v___x_1015_, 1, v_k_460_);
lean_ctor_set(v___x_1015_, 0, v___x_1019_);
v___x_1021_ = v___x_1015_;
goto v_reusejp_1020_;
}
else
{
lean_object* v_reuseFailAlloc_1025_; 
v_reuseFailAlloc_1025_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1025_, 0, v___x_1019_);
lean_ctor_set(v_reuseFailAlloc_1025_, 1, v_k_460_);
lean_ctor_set(v_reuseFailAlloc_1025_, 2, v_v_461_);
lean_ctor_set(v_reuseFailAlloc_1025_, 3, v_impl_928_);
lean_ctor_set(v_reuseFailAlloc_1025_, 4, v_l_1009_);
v___x_1021_ = v_reuseFailAlloc_1025_;
goto v_reusejp_1020_;
}
v_reusejp_1020_:
{
lean_object* v___x_1023_; 
if (v_isShared_466_ == 0)
{
lean_ctor_set(v___x_465_, 4, v_r_1010_);
lean_ctor_set(v___x_465_, 3, v___x_1021_);
lean_ctor_set(v___x_465_, 2, v_v_1013_);
lean_ctor_set(v___x_465_, 1, v_k_1012_);
lean_ctor_set(v___x_465_, 0, v___x_1018_);
v___x_1023_ = v___x_465_;
goto v_reusejp_1022_;
}
else
{
lean_object* v_reuseFailAlloc_1024_; 
v_reuseFailAlloc_1024_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1024_, 0, v___x_1018_);
lean_ctor_set(v_reuseFailAlloc_1024_, 1, v_k_1012_);
lean_ctor_set(v_reuseFailAlloc_1024_, 2, v_v_1013_);
lean_ctor_set(v_reuseFailAlloc_1024_, 3, v___x_1021_);
lean_ctor_set(v_reuseFailAlloc_1024_, 4, v_r_1010_);
v___x_1023_ = v_reuseFailAlloc_1024_;
goto v_reusejp_1022_;
}
v_reusejp_1022_:
{
return v___x_1023_;
}
}
}
}
else
{
lean_object* v_k_1029_; lean_object* v_v_1030_; lean_object* v___x_1032_; uint8_t v_isShared_1033_; uint8_t v_isSharedCheck_1053_; 
v_k_1029_ = lean_ctor_get(v_r_463_, 1);
v_v_1030_ = lean_ctor_get(v_r_463_, 2);
v_isSharedCheck_1053_ = !lean_is_exclusive(v_r_463_);
if (v_isSharedCheck_1053_ == 0)
{
lean_object* v_unused_1054_; lean_object* v_unused_1055_; lean_object* v_unused_1056_; 
v_unused_1054_ = lean_ctor_get(v_r_463_, 4);
lean_dec(v_unused_1054_);
v_unused_1055_ = lean_ctor_get(v_r_463_, 3);
lean_dec(v_unused_1055_);
v_unused_1056_ = lean_ctor_get(v_r_463_, 0);
lean_dec(v_unused_1056_);
v___x_1032_ = v_r_463_;
v_isShared_1033_ = v_isSharedCheck_1053_;
goto v_resetjp_1031_;
}
else
{
lean_inc(v_v_1030_);
lean_inc(v_k_1029_);
lean_dec(v_r_463_);
v___x_1032_ = lean_box(0);
v_isShared_1033_ = v_isSharedCheck_1053_;
goto v_resetjp_1031_;
}
v_resetjp_1031_:
{
lean_object* v_k_1034_; lean_object* v_v_1035_; lean_object* v___x_1037_; uint8_t v_isShared_1038_; uint8_t v_isSharedCheck_1049_; 
v_k_1034_ = lean_ctor_get(v_l_1009_, 1);
v_v_1035_ = lean_ctor_get(v_l_1009_, 2);
v_isSharedCheck_1049_ = !lean_is_exclusive(v_l_1009_);
if (v_isSharedCheck_1049_ == 0)
{
lean_object* v_unused_1050_; lean_object* v_unused_1051_; lean_object* v_unused_1052_; 
v_unused_1050_ = lean_ctor_get(v_l_1009_, 4);
lean_dec(v_unused_1050_);
v_unused_1051_ = lean_ctor_get(v_l_1009_, 3);
lean_dec(v_unused_1051_);
v_unused_1052_ = lean_ctor_get(v_l_1009_, 0);
lean_dec(v_unused_1052_);
v___x_1037_ = v_l_1009_;
v_isShared_1038_ = v_isSharedCheck_1049_;
goto v_resetjp_1036_;
}
else
{
lean_inc(v_v_1035_);
lean_inc(v_k_1034_);
lean_dec(v_l_1009_);
v___x_1037_ = lean_box(0);
v_isShared_1038_ = v_isSharedCheck_1049_;
goto v_resetjp_1036_;
}
v_resetjp_1036_:
{
lean_object* v___x_1039_; lean_object* v___x_1041_; 
v___x_1039_ = lean_unsigned_to_nat(3u);
if (v_isShared_1038_ == 0)
{
lean_ctor_set(v___x_1037_, 4, v_r_1010_);
lean_ctor_set(v___x_1037_, 3, v_r_1010_);
lean_ctor_set(v___x_1037_, 2, v_v_461_);
lean_ctor_set(v___x_1037_, 1, v_k_460_);
lean_ctor_set(v___x_1037_, 0, v___x_929_);
v___x_1041_ = v___x_1037_;
goto v_reusejp_1040_;
}
else
{
lean_object* v_reuseFailAlloc_1048_; 
v_reuseFailAlloc_1048_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1048_, 0, v___x_929_);
lean_ctor_set(v_reuseFailAlloc_1048_, 1, v_k_460_);
lean_ctor_set(v_reuseFailAlloc_1048_, 2, v_v_461_);
lean_ctor_set(v_reuseFailAlloc_1048_, 3, v_r_1010_);
lean_ctor_set(v_reuseFailAlloc_1048_, 4, v_r_1010_);
v___x_1041_ = v_reuseFailAlloc_1048_;
goto v_reusejp_1040_;
}
v_reusejp_1040_:
{
lean_object* v___x_1043_; 
if (v_isShared_1033_ == 0)
{
lean_ctor_set(v___x_1032_, 3, v_r_1010_);
lean_ctor_set(v___x_1032_, 0, v___x_929_);
v___x_1043_ = v___x_1032_;
goto v_reusejp_1042_;
}
else
{
lean_object* v_reuseFailAlloc_1047_; 
v_reuseFailAlloc_1047_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1047_, 0, v___x_929_);
lean_ctor_set(v_reuseFailAlloc_1047_, 1, v_k_1029_);
lean_ctor_set(v_reuseFailAlloc_1047_, 2, v_v_1030_);
lean_ctor_set(v_reuseFailAlloc_1047_, 3, v_r_1010_);
lean_ctor_set(v_reuseFailAlloc_1047_, 4, v_r_1010_);
v___x_1043_ = v_reuseFailAlloc_1047_;
goto v_reusejp_1042_;
}
v_reusejp_1042_:
{
lean_object* v___x_1045_; 
if (v_isShared_466_ == 0)
{
lean_ctor_set(v___x_465_, 4, v___x_1043_);
lean_ctor_set(v___x_465_, 3, v___x_1041_);
lean_ctor_set(v___x_465_, 2, v_v_1035_);
lean_ctor_set(v___x_465_, 1, v_k_1034_);
lean_ctor_set(v___x_465_, 0, v___x_1039_);
v___x_1045_ = v___x_465_;
goto v_reusejp_1044_;
}
else
{
lean_object* v_reuseFailAlloc_1046_; 
v_reuseFailAlloc_1046_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1046_, 0, v___x_1039_);
lean_ctor_set(v_reuseFailAlloc_1046_, 1, v_k_1034_);
lean_ctor_set(v_reuseFailAlloc_1046_, 2, v_v_1035_);
lean_ctor_set(v_reuseFailAlloc_1046_, 3, v___x_1041_);
lean_ctor_set(v_reuseFailAlloc_1046_, 4, v___x_1043_);
v___x_1045_ = v_reuseFailAlloc_1046_;
goto v_reusejp_1044_;
}
v_reusejp_1044_:
{
return v___x_1045_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_1057_; 
v_r_1057_ = lean_ctor_get(v_r_463_, 4);
lean_inc(v_r_1057_);
if (!lean_is_scalar(v_r_1057_))
{
lean_object* v_k_1058_; lean_object* v_v_1059_; lean_object* v___x_1061_; uint8_t v_isShared_1062_; uint8_t v_isSharedCheck_1070_; 
v_k_1058_ = lean_ctor_get(v_r_463_, 1);
v_v_1059_ = lean_ctor_get(v_r_463_, 2);
v_isSharedCheck_1070_ = !lean_is_exclusive(v_r_463_);
if (v_isSharedCheck_1070_ == 0)
{
lean_object* v_unused_1071_; lean_object* v_unused_1072_; lean_object* v_unused_1073_; 
v_unused_1071_ = lean_ctor_get(v_r_463_, 4);
lean_dec(v_unused_1071_);
v_unused_1072_ = lean_ctor_get(v_r_463_, 3);
lean_dec(v_unused_1072_);
v_unused_1073_ = lean_ctor_get(v_r_463_, 0);
lean_dec(v_unused_1073_);
v___x_1061_ = v_r_463_;
v_isShared_1062_ = v_isSharedCheck_1070_;
goto v_resetjp_1060_;
}
else
{
lean_inc(v_v_1059_);
lean_inc(v_k_1058_);
lean_dec(v_r_463_);
v___x_1061_ = lean_box(0);
v_isShared_1062_ = v_isSharedCheck_1070_;
goto v_resetjp_1060_;
}
v_resetjp_1060_:
{
lean_object* v___x_1063_; lean_object* v___x_1065_; 
v___x_1063_ = lean_unsigned_to_nat(3u);
if (v_isShared_1062_ == 0)
{
lean_ctor_set(v___x_1061_, 4, v_l_1009_);
lean_ctor_set(v___x_1061_, 2, v_v_461_);
lean_ctor_set(v___x_1061_, 1, v_k_460_);
lean_ctor_set(v___x_1061_, 0, v___x_929_);
v___x_1065_ = v___x_1061_;
goto v_reusejp_1064_;
}
else
{
lean_object* v_reuseFailAlloc_1069_; 
v_reuseFailAlloc_1069_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1069_, 0, v___x_929_);
lean_ctor_set(v_reuseFailAlloc_1069_, 1, v_k_460_);
lean_ctor_set(v_reuseFailAlloc_1069_, 2, v_v_461_);
lean_ctor_set(v_reuseFailAlloc_1069_, 3, v_l_1009_);
lean_ctor_set(v_reuseFailAlloc_1069_, 4, v_l_1009_);
v___x_1065_ = v_reuseFailAlloc_1069_;
goto v_reusejp_1064_;
}
v_reusejp_1064_:
{
lean_object* v___x_1067_; 
if (v_isShared_466_ == 0)
{
lean_ctor_set(v___x_465_, 4, v_r_1057_);
lean_ctor_set(v___x_465_, 3, v___x_1065_);
lean_ctor_set(v___x_465_, 2, v_v_1059_);
lean_ctor_set(v___x_465_, 1, v_k_1058_);
lean_ctor_set(v___x_465_, 0, v___x_1063_);
v___x_1067_ = v___x_465_;
goto v_reusejp_1066_;
}
else
{
lean_object* v_reuseFailAlloc_1068_; 
v_reuseFailAlloc_1068_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1068_, 0, v___x_1063_);
lean_ctor_set(v_reuseFailAlloc_1068_, 1, v_k_1058_);
lean_ctor_set(v_reuseFailAlloc_1068_, 2, v_v_1059_);
lean_ctor_set(v_reuseFailAlloc_1068_, 3, v___x_1065_);
lean_ctor_set(v_reuseFailAlloc_1068_, 4, v_r_1057_);
v___x_1067_ = v_reuseFailAlloc_1068_;
goto v_reusejp_1066_;
}
v_reusejp_1066_:
{
return v___x_1067_;
}
}
}
}
else
{
lean_object* v_size_1074_; lean_object* v_k_1075_; lean_object* v_v_1076_; lean_object* v___x_1078_; uint8_t v_isShared_1079_; uint8_t v_isSharedCheck_1087_; 
v_size_1074_ = lean_ctor_get(v_r_463_, 0);
v_k_1075_ = lean_ctor_get(v_r_463_, 1);
v_v_1076_ = lean_ctor_get(v_r_463_, 2);
v_isSharedCheck_1087_ = !lean_is_exclusive(v_r_463_);
if (v_isSharedCheck_1087_ == 0)
{
lean_object* v_unused_1088_; lean_object* v_unused_1089_; 
v_unused_1088_ = lean_ctor_get(v_r_463_, 4);
lean_dec(v_unused_1088_);
v_unused_1089_ = lean_ctor_get(v_r_463_, 3);
lean_dec(v_unused_1089_);
v___x_1078_ = v_r_463_;
v_isShared_1079_ = v_isSharedCheck_1087_;
goto v_resetjp_1077_;
}
else
{
lean_inc(v_v_1076_);
lean_inc(v_k_1075_);
lean_inc(v_size_1074_);
lean_dec(v_r_463_);
v___x_1078_ = lean_box(0);
v_isShared_1079_ = v_isSharedCheck_1087_;
goto v_resetjp_1077_;
}
v_resetjp_1077_:
{
lean_object* v___x_1081_; 
if (v_isShared_1079_ == 0)
{
lean_ctor_set(v___x_1078_, 3, v_r_1057_);
v___x_1081_ = v___x_1078_;
goto v_reusejp_1080_;
}
else
{
lean_object* v_reuseFailAlloc_1086_; 
v_reuseFailAlloc_1086_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1086_, 0, v_size_1074_);
lean_ctor_set(v_reuseFailAlloc_1086_, 1, v_k_1075_);
lean_ctor_set(v_reuseFailAlloc_1086_, 2, v_v_1076_);
lean_ctor_set(v_reuseFailAlloc_1086_, 3, v_r_1057_);
lean_ctor_set(v_reuseFailAlloc_1086_, 4, v_r_1057_);
v___x_1081_ = v_reuseFailAlloc_1086_;
goto v_reusejp_1080_;
}
v_reusejp_1080_:
{
lean_object* v___x_1082_; lean_object* v___x_1084_; 
v___x_1082_ = lean_unsigned_to_nat(2u);
if (v_isShared_466_ == 0)
{
lean_ctor_set(v___x_465_, 4, v___x_1081_);
lean_ctor_set(v___x_465_, 3, v_r_1057_);
lean_ctor_set(v___x_465_, 0, v___x_1082_);
v___x_1084_ = v___x_465_;
goto v_reusejp_1083_;
}
else
{
lean_object* v_reuseFailAlloc_1085_; 
v_reuseFailAlloc_1085_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1085_, 0, v___x_1082_);
lean_ctor_set(v_reuseFailAlloc_1085_, 1, v_k_460_);
lean_ctor_set(v_reuseFailAlloc_1085_, 2, v_v_461_);
lean_ctor_set(v_reuseFailAlloc_1085_, 3, v_r_1057_);
lean_ctor_set(v_reuseFailAlloc_1085_, 4, v___x_1081_);
v___x_1084_ = v_reuseFailAlloc_1085_;
goto v_reusejp_1083_;
}
v_reusejp_1083_:
{
return v___x_1084_;
}
}
}
}
}
}
else
{
lean_object* v___x_1091_; 
if (v_isShared_466_ == 0)
{
lean_ctor_set(v___x_465_, 3, v_r_463_);
lean_ctor_set(v___x_465_, 0, v___x_929_);
v___x_1091_ = v___x_465_;
goto v_reusejp_1090_;
}
else
{
lean_object* v_reuseFailAlloc_1092_; 
v_reuseFailAlloc_1092_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1092_, 0, v___x_929_);
lean_ctor_set(v_reuseFailAlloc_1092_, 1, v_k_460_);
lean_ctor_set(v_reuseFailAlloc_1092_, 2, v_v_461_);
lean_ctor_set(v_reuseFailAlloc_1092_, 3, v_r_463_);
lean_ctor_set(v_reuseFailAlloc_1092_, 4, v_r_463_);
v___x_1091_ = v_reuseFailAlloc_1092_;
goto v_reusejp_1090_;
}
v_reusejp_1090_:
{
return v___x_1091_;
}
}
}
}
}
}
else
{
return v_t_459_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__1___redArg___boxed(lean_object* v_k_1095_, lean_object* v_t_1096_){
_start:
{
uint64_t v_k_boxed_1097_; lean_object* v_res_1098_; 
v_k_boxed_1097_ = lean_unbox_uint64(v_k_1095_);
lean_dec_ref(v_k_1095_);
v_res_1098_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__1___redArg(v_k_boxed_1097_, v_t_1096_);
return v_res_1098_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__0___redArg(lean_object* v_t_1099_, uint64_t v_k_1100_){
_start:
{
if (!lean_is_scalar(v_t_1099_))
{
lean_object* v_k_1101_; lean_object* v_v_1102_; lean_object* v_l_1103_; lean_object* v_r_1104_; uint64_t v___x_1105_; uint8_t v___x_1106_; 
v_k_1101_ = lean_ctor_get(v_t_1099_, 1);
v_v_1102_ = lean_ctor_get(v_t_1099_, 2);
v_l_1103_ = lean_ctor_get(v_t_1099_, 3);
v_r_1104_ = lean_ctor_get(v_t_1099_, 4);
v___x_1105_ = lean_unbox_uint64(v_k_1101_);
v___x_1106_ = lean_uint64_dec_lt(v_k_1100_, v___x_1105_);
if (v___x_1106_ == 0)
{
uint64_t v___x_1107_; uint8_t v___x_1108_; 
v___x_1107_ = lean_unbox_uint64(v_k_1101_);
v___x_1108_ = lean_uint64_dec_eq(v_k_1100_, v___x_1107_);
if (v___x_1108_ == 0)
{
v_t_1099_ = v_r_1104_;
goto _start;
}
else
{
lean_object* v___x_1110_; 
lean_inc(v_v_1102_);
v___x_1110_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1110_, 0, v_v_1102_);
return v___x_1110_;
}
}
else
{
v_t_1099_ = v_l_1103_;
goto _start;
}
}
else
{
lean_object* v___x_1112_; 
v___x_1112_ = lean_box(0);
return v___x_1112_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__0___redArg___boxed(lean_object* v_t_1113_, lean_object* v_k_1114_){
_start:
{
uint64_t v_k_boxed_1115_; lean_object* v_res_1116_; 
v_k_boxed_1115_ = lean_unbox_uint64(v_k_1114_);
lean_dec_ref(v_k_1114_);
v_res_1116_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__0___redArg(v_t_1113_, v_k_boxed_1115_);
lean_dec(v_t_1113_);
return v_res_1116_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren(lean_object* v_state_1117_, uint64_t v_id_1118_, lean_object* v_reason_1119_){
_start:
{
lean_object* v_tokens_1121_; lean_object* v___x_1122_; 
v_tokens_1121_ = lean_ctor_get(v_state_1117_, 0);
v___x_1122_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__0___redArg(v_tokens_1121_, v_id_1118_);
if (lean_obj_tag(v___x_1122_) == 1)
{
lean_object* v_val_1123_; lean_object* v_fst_1124_; lean_object* v_snd_1125_; lean_object* v_val_1127_; lean_object* v___x_1139_; lean_object* v_a_1140_; 
v_val_1123_ = lean_ctor_get(v___x_1122_, 0);
lean_inc(v_val_1123_);
lean_dec_ref_known(v___x_1122_, 1);
v_fst_1124_ = lean_ctor_get(v_val_1123_, 0);
lean_inc(v_fst_1124_);
v_snd_1125_ = lean_ctor_get(v_val_1123_, 1);
lean_inc(v_snd_1125_);
lean_dec(v_val_1123_);
lean_inc(v_reason_1119_);
v___x_1139_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__2(v_reason_1119_, v_state_1117_, v_snd_1125_);
lean_dec(v_snd_1125_);
v_a_1140_ = lean_ctor_get(v___x_1139_, 0);
lean_inc(v_a_1140_);
lean_dec_ref(v___x_1139_);
v_val_1127_ = v_a_1140_;
goto v___jp_1126_;
v___jp_1126_:
{
lean_object* v___x_1128_; lean_object* v_tokens_1129_; uint64_t v_id_1130_; lean_object* v___x_1132_; uint8_t v_isShared_1133_; uint8_t v_isSharedCheck_1138_; 
v___x_1128_ = l_Std_CancellationToken_cancel(v_fst_1124_, v_reason_1119_);
v_tokens_1129_ = lean_ctor_get(v_val_1127_, 0);
v_id_1130_ = lean_ctor_get_uint64(v_val_1127_, sizeof(void*)*1);
v_isSharedCheck_1138_ = !lean_is_exclusive(v_val_1127_);
if (v_isSharedCheck_1138_ == 0)
{
v___x_1132_ = v_val_1127_;
v_isShared_1133_ = v_isSharedCheck_1138_;
goto v_resetjp_1131_;
}
else
{
lean_inc(v_tokens_1129_);
lean_dec(v_val_1127_);
v___x_1132_ = lean_box(0);
v_isShared_1133_ = v_isSharedCheck_1138_;
goto v_resetjp_1131_;
}
v_resetjp_1131_:
{
lean_object* v___x_1134_; lean_object* v___x_1136_; 
v___x_1134_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__1___redArg(v_id_1118_, v_tokens_1129_);
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 0, v___x_1134_);
v___x_1136_ = v___x_1132_;
goto v_reusejp_1135_;
}
else
{
lean_object* v_reuseFailAlloc_1137_; 
v_reuseFailAlloc_1137_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1137_, 0, v___x_1134_);
lean_ctor_set_uint64(v_reuseFailAlloc_1137_, sizeof(void*)*1, v_id_1130_);
v___x_1136_ = v_reuseFailAlloc_1137_;
goto v_reusejp_1135_;
}
v_reusejp_1135_:
{
return v___x_1136_;
}
}
}
}
else
{
lean_dec(v___x_1122_);
lean_dec(v_reason_1119_);
return v_state_1117_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__2(lean_object* v_reason_1141_, lean_object* v_init_1142_, lean_object* v_x_1143_){
_start:
{
if (!lean_is_scalar(v_x_1143_))
{
lean_object* v_k_1145_; lean_object* v_l_1146_; lean_object* v_r_1147_; lean_object* v___x_1148_; lean_object* v_a_1149_; uint64_t v___x_1150_; lean_object* v___x_1151_; 
v_k_1145_ = lean_ctor_get(v_x_1143_, 1);
v_l_1146_ = lean_ctor_get(v_x_1143_, 3);
v_r_1147_ = lean_ctor_get(v_x_1143_, 4);
lean_inc_n(v_reason_1141_, 2);
v___x_1148_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__2(v_reason_1141_, v_init_1142_, v_l_1146_);
v_a_1149_ = lean_ctor_get(v___x_1148_, 0);
lean_inc(v_a_1149_);
lean_dec_ref(v___x_1148_);
v___x_1150_ = lean_unbox_uint64(v_k_1145_);
v___x_1151_ = l___private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren(v_a_1149_, v___x_1150_, v_reason_1141_);
v_init_1142_ = v___x_1151_;
v_x_1143_ = v_r_1147_;
goto _start;
}
else
{
lean_object* v___x_1153_; 
lean_dec(v_reason_1141_);
v___x_1153_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1153_, 0, v_init_1142_);
return v___x_1153_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__2___boxed(lean_object* v_reason_1154_, lean_object* v_init_1155_, lean_object* v_x_1156_, lean_object* v___y_1157_){
_start:
{
lean_object* v_res_1158_; 
v_res_1158_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__2(v_reason_1154_, v_init_1155_, v_x_1156_);
lean_dec(v_x_1156_);
return v_res_1158_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren___boxed(lean_object* v_state_1159_, lean_object* v_id_1160_, lean_object* v_reason_1161_, lean_object* v_a_1162_){
_start:
{
uint64_t v_id_boxed_1163_; lean_object* v_res_1164_; 
v_id_boxed_1163_ = lean_unbox_uint64(v_id_1160_);
lean_dec_ref(v_id_1160_);
v_res_1164_ = l___private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren(v_state_1159_, v_id_boxed_1163_, v_reason_1161_);
return v_res_1164_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__0(lean_object* v_00_u03b4_1165_, lean_object* v_t_1166_, uint64_t v_k_1167_){
_start:
{
lean_object* v___x_1168_; 
v___x_1168_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__0___redArg(v_t_1166_, v_k_1167_);
return v___x_1168_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__0___boxed(lean_object* v_00_u03b4_1169_, lean_object* v_t_1170_, lean_object* v_k_1171_){
_start:
{
uint64_t v_k_boxed_1172_; lean_object* v_res_1173_; 
v_k_boxed_1172_ = lean_unbox_uint64(v_k_1171_);
lean_dec_ref(v_k_1171_);
v_res_1173_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__0(v_00_u03b4_1169_, v_t_1170_, v_k_boxed_1172_);
lean_dec(v_t_1170_);
return v_res_1173_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__1(lean_object* v_00_u03b2_1174_, uint64_t v_k_1175_, lean_object* v_t_1176_, lean_object* v_h_1177_){
_start:
{
lean_object* v___x_1178_; 
v___x_1178_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__1___redArg(v_k_1175_, v_t_1176_);
return v___x_1178_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__1___boxed(lean_object* v_00_u03b2_1179_, lean_object* v_k_1180_, lean_object* v_t_1181_, lean_object* v_h_1182_){
_start:
{
uint64_t v_k_boxed_1183_; lean_object* v_res_1184_; 
v_k_boxed_1183_ = lean_unbox_uint64(v_k_1180_);
lean_dec_ref(v_k_1180_);
v_res_1184_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__1(v_00_u03b2_1179_, v_k_boxed_1183_, v_t_1181_, v_h_1182_);
return v_res_1184_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_cancel_spec__0___lam__1(uint64_t v___x_1185_, lean_object* v_x_1186_){
_start:
{
lean_object* v___x_1187_; 
v___x_1187_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__1___redArg(v___x_1185_, v_x_1186_);
return v___x_1187_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_cancel_spec__0___lam__1___boxed(lean_object* v___x_1188_, lean_object* v_x_1189_){
_start:
{
uint64_t v___x_593__boxed_1190_; lean_object* v_res_1191_; 
v___x_593__boxed_1190_ = lean_unbox_uint64(v___x_1188_);
lean_dec_ref(v___x_1188_);
v_res_1191_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_cancel_spec__0___lam__1(v___x_593__boxed_1190_, v_x_1189_);
return v_res_1191_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_cancel_spec__0(uint64_t v___x_1192_, uint64_t v_k_1193_, lean_object* v_t_1194_){
_start:
{
if (!lean_is_scalar(v_t_1194_))
{
lean_object* v_size_1195_; lean_object* v_k_1196_; lean_object* v_v_1197_; lean_object* v_l_1198_; lean_object* v_r_1199_; lean_object* v___x_1201_; uint8_t v_isShared_1202_; uint8_t v_isSharedCheck_1223_; 
v_size_1195_ = lean_ctor_get(v_t_1194_, 0);
v_k_1196_ = lean_ctor_get(v_t_1194_, 1);
v_v_1197_ = lean_ctor_get(v_t_1194_, 2);
v_l_1198_ = lean_ctor_get(v_t_1194_, 3);
v_r_1199_ = lean_ctor_get(v_t_1194_, 4);
v_isSharedCheck_1223_ = !lean_is_exclusive(v_t_1194_);
if (v_isSharedCheck_1223_ == 0)
{
v___x_1201_ = v_t_1194_;
v_isShared_1202_ = v_isSharedCheck_1223_;
goto v_resetjp_1200_;
}
else
{
lean_inc(v_r_1199_);
lean_inc(v_l_1198_);
lean_inc(v_v_1197_);
lean_inc(v_k_1196_);
lean_inc(v_size_1195_);
lean_dec(v_t_1194_);
v___x_1201_ = lean_box(0);
v_isShared_1202_ = v_isSharedCheck_1223_;
goto v_resetjp_1200_;
}
v_resetjp_1200_:
{
uint64_t v___x_1203_; uint8_t v___x_1204_; 
v___x_1203_ = lean_unbox_uint64(v_k_1196_);
v___x_1204_ = lean_uint64_dec_lt(v_k_1193_, v___x_1203_);
if (v___x_1204_ == 0)
{
uint64_t v___x_1205_; uint8_t v___x_1206_; 
v___x_1205_ = lean_unbox_uint64(v_k_1196_);
v___x_1206_ = lean_uint64_dec_eq(v_k_1193_, v___x_1205_);
if (v___x_1206_ == 0)
{
lean_object* v___x_1207_; lean_object* v___x_1209_; 
v___x_1207_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_cancel_spec__0(v___x_1192_, v_k_1193_, v_r_1199_);
if (v_isShared_1202_ == 0)
{
lean_ctor_set(v___x_1201_, 4, v___x_1207_);
v___x_1209_ = v___x_1201_;
goto v_reusejp_1208_;
}
else
{
lean_object* v_reuseFailAlloc_1210_; 
v_reuseFailAlloc_1210_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1210_, 0, v_size_1195_);
lean_ctor_set(v_reuseFailAlloc_1210_, 1, v_k_1196_);
lean_ctor_set(v_reuseFailAlloc_1210_, 2, v_v_1197_);
lean_ctor_set(v_reuseFailAlloc_1210_, 3, v_l_1198_);
lean_ctor_set(v_reuseFailAlloc_1210_, 4, v___x_1207_);
v___x_1209_ = v_reuseFailAlloc_1210_;
goto v_reusejp_1208_;
}
v_reusejp_1208_:
{
return v___x_1209_;
}
}
else
{
lean_object* v___f_1211_; lean_object* v___x_1212_; lean_object* v___f_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1217_; 
lean_dec(v_k_1196_);
v___f_1211_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_fork_spec__1___closed__0));
v___x_1212_ = lean_box_uint64(v___x_1192_);
v___f_1213_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_cancel_spec__0___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1213_, 0, v___x_1212_);
v___x_1214_ = l_Prod_map___redArg(v___f_1211_, v___f_1213_, v_v_1197_);
v___x_1215_ = lean_box_uint64(v_k_1193_);
if (v_isShared_1202_ == 0)
{
lean_ctor_set(v___x_1201_, 2, v___x_1214_);
lean_ctor_set(v___x_1201_, 1, v___x_1215_);
v___x_1217_ = v___x_1201_;
goto v_reusejp_1216_;
}
else
{
lean_object* v_reuseFailAlloc_1218_; 
v_reuseFailAlloc_1218_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1218_, 0, v_size_1195_);
lean_ctor_set(v_reuseFailAlloc_1218_, 1, v___x_1215_);
lean_ctor_set(v_reuseFailAlloc_1218_, 2, v___x_1214_);
lean_ctor_set(v_reuseFailAlloc_1218_, 3, v_l_1198_);
lean_ctor_set(v_reuseFailAlloc_1218_, 4, v_r_1199_);
v___x_1217_ = v_reuseFailAlloc_1218_;
goto v_reusejp_1216_;
}
v_reusejp_1216_:
{
return v___x_1217_;
}
}
}
else
{
lean_object* v___x_1219_; lean_object* v___x_1221_; 
v___x_1219_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_cancel_spec__0(v___x_1192_, v_k_1193_, v_l_1198_);
if (v_isShared_1202_ == 0)
{
lean_ctor_set(v___x_1201_, 3, v___x_1219_);
v___x_1221_ = v___x_1201_;
goto v_reusejp_1220_;
}
else
{
lean_object* v_reuseFailAlloc_1222_; 
v_reuseFailAlloc_1222_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1222_, 0, v_size_1195_);
lean_ctor_set(v_reuseFailAlloc_1222_, 1, v_k_1196_);
lean_ctor_set(v_reuseFailAlloc_1222_, 2, v_v_1197_);
lean_ctor_set(v_reuseFailAlloc_1222_, 3, v___x_1219_);
lean_ctor_set(v_reuseFailAlloc_1222_, 4, v_r_1199_);
v___x_1221_ = v_reuseFailAlloc_1222_;
goto v_reusejp_1220_;
}
v_reusejp_1220_:
{
return v___x_1221_;
}
}
}
}
else
{
return v_t_1194_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_cancel_spec__0___boxed(lean_object* v___x_1224_, lean_object* v_k_1225_, lean_object* v_t_1226_){
_start:
{
uint64_t v___x_602__boxed_1227_; uint64_t v_k_boxed_1228_; lean_object* v_res_1229_; 
v___x_602__boxed_1227_ = lean_unbox_uint64(v___x_1224_);
lean_dec_ref(v___x_1224_);
v_k_boxed_1228_ = lean_unbox_uint64(v_k_1225_);
lean_dec_ref(v_k_1225_);
v_res_1229_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_cancel_spec__0(v___x_602__boxed_1227_, v_k_boxed_1228_, v_t_1226_);
return v_res_1229_;
}
}
LEAN_EXPORT lean_object* l_Std_CancellationContext_cancel___lam__0(uint64_t v_id_1230_, lean_object* v_reason_1231_, lean_object* v_parent_x3f_1232_, lean_object* v___y_1233_){
_start:
{
lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___y_1238_; 
v___x_1235_ = lean_st_ref_get(v___y_1233_);
v___x_1236_ = l___private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren(v___x_1235_, v_id_1230_, v_reason_1231_);
if (!lean_is_scalar(v_parent_x3f_1232_))
{
lean_object* v_val_1241_; lean_object* v_tokens_1242_; uint64_t v_id_1243_; lean_object* v___x_1245_; uint8_t v_isShared_1246_; uint8_t v_isSharedCheck_1252_; 
v_val_1241_ = lean_ctor_get(v_parent_x3f_1232_, 0);
v_tokens_1242_ = lean_ctor_get(v___x_1236_, 0);
v_id_1243_ = lean_ctor_get_uint64(v___x_1236_, sizeof(void*)*1);
v_isSharedCheck_1252_ = !lean_is_exclusive(v___x_1236_);
if (v_isSharedCheck_1252_ == 0)
{
v___x_1245_ = v___x_1236_;
v_isShared_1246_ = v_isSharedCheck_1252_;
goto v_resetjp_1244_;
}
else
{
lean_inc(v_tokens_1242_);
lean_dec(v___x_1236_);
v___x_1245_ = lean_box(0);
v_isShared_1246_ = v_isSharedCheck_1252_;
goto v_resetjp_1244_;
}
v_resetjp_1244_:
{
uint64_t v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1250_; 
v___x_1247_ = lean_unbox_uint64(v_val_1241_);
v___x_1248_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Std_CancellationContext_cancel_spec__0(v_id_1230_, v___x_1247_, v_tokens_1242_);
if (v_isShared_1246_ == 0)
{
lean_ctor_set(v___x_1245_, 0, v___x_1248_);
v___x_1250_ = v___x_1245_;
goto v_reusejp_1249_;
}
else
{
lean_object* v_reuseFailAlloc_1251_; 
v_reuseFailAlloc_1251_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1251_, 0, v___x_1248_);
lean_ctor_set_uint64(v_reuseFailAlloc_1251_, sizeof(void*)*1, v_id_1243_);
v___x_1250_ = v_reuseFailAlloc_1251_;
goto v_reusejp_1249_;
}
v_reusejp_1249_:
{
v___y_1238_ = v___x_1250_;
goto v___jp_1237_;
}
}
}
else
{
v___y_1238_ = v___x_1236_;
goto v___jp_1237_;
}
v___jp_1237_:
{
lean_object* v___x_1239_; lean_object* v___x_1240_; 
v___x_1239_ = lean_box(0);
v___x_1240_ = lean_st_ref_swap(v___y_1233_, v___y_1238_);
lean_dec(v___x_1240_);
return v___x_1239_;
}
}
}
LEAN_EXPORT lean_object* l_Std_CancellationContext_cancel___lam__0___boxed(lean_object* v_id_1253_, lean_object* v_reason_1254_, lean_object* v_parent_x3f_1255_, lean_object* v___y_1256_, lean_object* v___y_1257_){
_start:
{
uint64_t v_id_boxed_1258_; lean_object* v_res_1259_; 
v_id_boxed_1258_ = lean_unbox_uint64(v_id_1253_);
lean_dec_ref(v_id_1253_);
v_res_1259_ = l_Std_CancellationContext_cancel___lam__0(v_id_boxed_1258_, v_reason_1254_, v_parent_x3f_1255_, v___y_1256_);
lean_dec(v___y_1256_);
lean_dec(v_parent_x3f_1255_);
return v_res_1259_;
}
}
LEAN_EXPORT lean_object* l_Std_CancellationContext_cancel(lean_object* v_x_1260_, lean_object* v_reason_1261_){
_start:
{
lean_object* v_state_1263_; uint64_t v_id_1264_; lean_object* v_parent_x3f_1265_; lean_object* v___x_1266_; lean_object* v___f_1267_; lean_object* v___x_1268_; 
v_state_1263_ = lean_ctor_get(v_x_1260_, 0);
lean_inc_ref(v_state_1263_);
v_id_1264_ = lean_ctor_get_uint64(v_x_1260_, sizeof(void*)*3);
v_parent_x3f_1265_ = lean_ctor_get(v_x_1260_, 2);
lean_inc(v_parent_x3f_1265_);
lean_dec_ref(v_x_1260_);
v___x_1266_ = lean_box_uint64(v_id_1264_);
v___f_1267_ = lean_alloc_closure((void*)(l_Std_CancellationContext_cancel___lam__0___boxed), 5, 3);
lean_closure_set(v___f_1267_, 0, v___x_1266_);
lean_closure_set(v___f_1267_, 1, v_reason_1261_);
lean_closure_set(v___f_1267_, 2, v_parent_x3f_1265_);
v___x_1268_ = l_Std_Mutex_atomically___at___00Std_CancellationContext_fork_spec__2___redArg(v_state_1263_, v___f_1267_);
return v___x_1268_;
}
}
LEAN_EXPORT lean_object* l_Std_CancellationContext_cancel___boxed(lean_object* v_x_1269_, lean_object* v_reason_1270_, lean_object* v_a_1271_){
_start:
{
lean_object* v_res_1272_; 
v_res_1272_ = l_Std_CancellationContext_cancel(v_x_1269_, v_reason_1270_);
return v_res_1272_;
}
}
LEAN_EXPORT uint8_t l_Std_CancellationContext_isCancelled(lean_object* v_x_1273_){
_start:
{
lean_object* v_token_1275_; uint8_t v___x_1276_; 
v_token_1275_ = lean_ctor_get(v_x_1273_, 1);
lean_inc_ref(v_token_1275_);
lean_dec_ref(v_x_1273_);
v___x_1276_ = l_Std_CancellationToken_isCancelled(v_token_1275_);
return v___x_1276_;
}
}
LEAN_EXPORT lean_object* l_Std_CancellationContext_isCancelled___boxed(lean_object* v_x_1277_, lean_object* v_a_1278_){
_start:
{
uint8_t v_res_1279_; lean_object* v_r_1280_; 
v_res_1279_ = l_Std_CancellationContext_isCancelled(v_x_1277_);
v_r_1280_ = lean_box(v_res_1279_);
return v_r_1280_;
}
}
LEAN_EXPORT lean_object* l_Std_CancellationContext_getCancellationReason(lean_object* v_x_1281_){
_start:
{
lean_object* v_token_1283_; lean_object* v___x_1284_; 
v_token_1283_ = lean_ctor_get(v_x_1281_, 1);
lean_inc_ref(v_token_1283_);
lean_dec_ref(v_x_1281_);
v___x_1284_ = l_Std_CancellationToken_getCancellationReason(v_token_1283_);
return v___x_1284_;
}
}
LEAN_EXPORT lean_object* l_Std_CancellationContext_getCancellationReason___boxed(lean_object* v_x_1285_, lean_object* v_a_1286_){
_start:
{
lean_object* v_res_1287_; 
v_res_1287_ = l_Std_CancellationContext_getCancellationReason(v_x_1285_);
return v_res_1287_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_CancellationContext_done(lean_object* v_x_1288_){
_start:
{
lean_object* v_token_1290_; 
v_token_1290_ = lean_ctor_get(v_x_1288_, 1);
lean_inc_ref(v_token_1290_);
lean_dec_ref(v_x_1288_);
return l_Std_CancellationToken_wait(v_token_1290_);
}
}
LEAN_EXPORT lean_object* l_Std_CancellationContext_done___boxed(lean_object* v_x_1293_, lean_object* v_a_1294_){
_start:
{
lean_object* v_res_1295_; 
{
struct lean_results_1 _res = l_Std_CancellationContext_done(v_x_1293_);
v_res_1295_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1295_, 0, _res.v0);
}
return v_res_1295_;
}
}
LEAN_EXPORT lean_object* l_Std_CancellationContext_doneSelector(lean_object* v_x_1296_){
_start:
{
lean_object* v_token_1297_; lean_object* v___x_1298_; 
v_token_1297_ = lean_ctor_get(v_x_1296_, 1);
lean_inc_ref(v_token_1297_);
lean_dec_ref(v_x_1296_);
v___x_1298_ = l_Std_CancellationToken_selector(v_token_1297_);
return v___x_1298_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_CancellationContext_0__Std_CancellationContext_countAliveTokensRec(lean_object* v_state_1299_, uint64_t v_id_1300_){
_start:
{
lean_object* v_tokens_1301_; lean_object* v___x_1302_; 
v_tokens_1301_ = lean_ctor_get(v_state_1299_, 0);
v___x_1302_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_cancelChildren_spec__0___redArg(v_tokens_1301_, v_id_1300_);
if (!lean_is_scalar(v___x_1302_))
{
lean_object* v_val_1304_; lean_object* v_snd_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; 
v_val_1304_ = lean_ctor_get(v___x_1302_, 0);
lean_inc(v_val_1304_);
lean_dec_ref_known(v___x_1302_, 1);
v_snd_1305_ = lean_ctor_get(v_val_1304_, 1);
lean_inc(v_snd_1305_);
lean_dec(v_val_1304_);
v___x_1306_ = lean_unsigned_to_nat(1u);
v___x_1307_ = lean_unsigned_to_nat(0u);
v___x_1308_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_countAliveTokensRec_spec__0_spec__0(v_state_1299_, v___x_1307_, v_snd_1305_);
lean_dec(v_snd_1305_);
v___x_1309_ = lean_nat_add(v___x_1306_, v___x_1308_);
lean_dec(v___x_1308_);
return v___x_1309_;
}
else
{
lean_object* v___x_1303_; 
v___x_1303_ = lean_unsigned_to_nat(0u);
return v___x_1303_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_countAliveTokensRec_spec__0_spec__0(lean_object* v_state_1310_, lean_object* v_init_1311_, lean_object* v_x_1312_){
_start:
{
if (!lean_is_scalar(v_x_1312_))
{
lean_object* v_k_1313_; lean_object* v_l_1314_; lean_object* v_r_1315_; lean_object* v___x_1316_; uint64_t v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; 
v_k_1313_ = lean_ctor_get(v_x_1312_, 1);
v_l_1314_ = lean_ctor_get(v_x_1312_, 3);
v_r_1315_ = lean_ctor_get(v_x_1312_, 4);
v___x_1316_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_countAliveTokensRec_spec__0_spec__0(v_state_1310_, v_init_1311_, v_l_1314_);
v___x_1317_ = lean_unbox_uint64(v_k_1313_);
v___x_1318_ = l___private_Std_Sync_CancellationContext_0__Std_CancellationContext_countAliveTokensRec(v_state_1310_, v___x_1317_);
v___x_1319_ = lean_nat_add(v___x_1316_, v___x_1318_);
lean_dec(v___x_1318_);
lean_dec(v___x_1316_);
v_init_1311_ = v___x_1319_;
v_x_1312_ = v_r_1315_;
goto _start;
}
else
{
return v_init_1311_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_countAliveTokensRec_spec__0_spec__0___boxed(lean_object* v_state_1321_, lean_object* v_init_1322_, lean_object* v_x_1323_){
_start:
{
lean_object* v_res_1324_; 
v_res_1324_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_countAliveTokensRec_spec__0_spec__0(v_state_1321_, v_init_1322_, v_x_1323_);
lean_dec(v_x_1323_);
lean_dec_ref(v_state_1321_);
return v_res_1324_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_CancellationContext_0__Std_CancellationContext_countAliveTokensRec___boxed(lean_object* v_state_1325_, lean_object* v_id_1326_){
_start:
{
uint64_t v_id_boxed_1327_; lean_object* v_res_1328_; 
v_id_boxed_1327_ = lean_unbox_uint64(v_id_1326_);
lean_dec_ref(v_id_1326_);
v_res_1328_ = l___private_Std_Sync_CancellationContext_0__Std_CancellationContext_countAliveTokensRec(v_state_1325_, v_id_boxed_1327_);
lean_dec_ref(v_state_1325_);
return v_res_1328_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_countAliveTokensRec_spec__0(lean_object* v_state_1329_, lean_object* v_init_1330_, lean_object* v_t_1331_){
_start:
{
lean_object* v___x_1332_; 
v___x_1332_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_countAliveTokensRec_spec__0_spec__0(v_state_1329_, v_init_1330_, v_t_1331_);
return v___x_1332_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_countAliveTokensRec_spec__0___boxed(lean_object* v_state_1333_, lean_object* v_init_1334_, lean_object* v_t_1335_){
_start:
{
lean_object* v_res_1336_; 
v_res_1336_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Std_Sync_CancellationContext_0__Std_CancellationContext_countAliveTokensRec_spec__0(v_state_1333_, v_init_1334_, v_t_1335_);
lean_dec(v_t_1335_);
lean_dec_ref(v_state_1333_);
return v_res_1336_;
}
}
LEAN_EXPORT lean_object* l_Std_CancellationContext_countAliveTokens___lam__0(uint64_t v_id_1337_, lean_object* v___y_1338_){
_start:
{
lean_object* v___x_1340_; lean_object* v___x_1341_; 
v___x_1340_ = lean_st_ref_get(v___y_1338_);
v___x_1341_ = l___private_Std_Sync_CancellationContext_0__Std_CancellationContext_countAliveTokensRec(v___x_1340_, v_id_1337_);
lean_dec(v___x_1340_);
return v___x_1341_;
}
}
LEAN_EXPORT lean_object* l_Std_CancellationContext_countAliveTokens___lam__0___boxed(lean_object* v_id_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_){
_start:
{
uint64_t v_id_boxed_1345_; lean_object* v_res_1346_; 
v_id_boxed_1345_ = lean_unbox_uint64(v_id_1342_);
lean_dec_ref(v_id_1342_);
v_res_1346_ = l_Std_CancellationContext_countAliveTokens___lam__0(v_id_boxed_1345_, v___y_1343_);
lean_dec(v___y_1343_);
return v_res_1346_;
}
}
LEAN_EXPORT lean_object* l_Std_CancellationContext_countAliveTokens(lean_object* v_x_1347_){
_start:
{
lean_object* v_state_1349_; uint64_t v_id_1350_; lean_object* v___x_1351_; lean_object* v___f_1352_; lean_object* v___x_1353_; 
v_state_1349_ = lean_ctor_get(v_x_1347_, 0);
lean_inc_ref(v_state_1349_);
v_id_1350_ = lean_ctor_get_uint64(v_x_1347_, sizeof(void*)*3);
lean_dec_ref(v_x_1347_);
v___x_1351_ = lean_box_uint64(v_id_1350_);
v___f_1352_ = lean_alloc_closure((void*)(l_Std_CancellationContext_countAliveTokens___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1352_, 0, v___x_1351_);
v___x_1353_ = l_Std_Mutex_atomically___at___00Std_CancellationContext_fork_spec__2___redArg(v_state_1349_, v___f_1352_);
return v___x_1353_;
}
}
LEAN_EXPORT lean_object* l_Std_CancellationContext_countAliveTokens___boxed(lean_object* v_x_1354_, lean_object* v_a_1355_){
_start:
{
lean_object* v_res_1356_; 
v_res_1356_ = l_Std_CancellationContext_countAliveTokens(v_x_1354_);
return v_res_1356_;
}
}
lean_object* runtime_initialize_Std_Sync_CancellationToken(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Ord_UInt(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Sync_CancellationContext(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Sync_CancellationToken(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Ord_UInt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Sync_CancellationContext(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Sync_CancellationToken(uint8_t builtin);
lean_object* initialize_Init_Data_Ord_UInt(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Sync_CancellationContext(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Sync_CancellationToken(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Ord_UInt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Sync_CancellationContext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Sync_CancellationContext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Sync_CancellationContext(builtin);
}
#ifdef __cplusplus
}
#endif
