// Lean compiler output
// Module: Std.Async.Watchdog
// Imports: public import Std.Time public import Std.Internal.UV.Timer public import Std.Sync.CancellationContext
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
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Std_CancellationContext_cancel(lean_object*, lean_object*);
lean_object* l_Std_CancellationToken_getCancellationReason(lean_object*);
uint8_t l_Std_instBEqCancellationReason_beq(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_io_promise_new();
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_io_promise_resolve(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Std_CancellationToken_wait(lean_object*);
lean_object* l_BaseIO_chainTask___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_IO_Error_isCanceled(lean_object*);
lean_object* lean_io_promise_result_opt(lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
uint8_t l_Std_CancellationToken_isCancelled(lean_object*);
lean_object* lean_io_mono_ms_now();
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint64_t l_UInt64_ofNatClamp(lean_object*);
lean_object* lean_uv_timer_mk(uint64_t, uint8_t);
struct lean_results_1 l_Std_Internal_UV_Timer_next(lean_object*);
lean_object* lean_uv_timer_stop(lean_object*);
lean_object* l_Int_toNat(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_stop_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_stop_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_fire_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_fire_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_park_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_park_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_sleep_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_sleep_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_State_next(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_State_next___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_fire(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_fire___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_round___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_round___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_round___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_round(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_round___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_round___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_new___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_new___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Async_Watchdog_new___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Std_Async_Watchdog_new___closed__0 = (const lean_object*)&l_Std_Async_Watchdog_new___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Std_Async_Watchdog_new(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_new___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_armUntilIf(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_armUntilIf___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_armUntil(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_armUntil___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_armAfter___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_armAfter___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_armAfter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_armAfter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_armAfter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_armAfter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_arm(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_arm___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Std_Async_Watchdog_0__Std_Async_Watchdog_settle_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Std_Async_Watchdog_0__Std_Async_Watchdog_settle_spec__0___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_settle___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_settle___closed__0 = (const lean_object*)&l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_settle___closed__0_value;
LEAN_EXPORT uint8_t l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_settle(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_settle___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Async_Watchdog_disarm(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_disarm___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Async_Watchdog_hasFired(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_hasFired___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_ctorIdx___impl(v_x_3_);
lean_dec(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
if (lean_obj_tag(v_t_5_) == 3)
{
lean_object* v_ms_7_; lean_object* v___x_8_; 
v_ms_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_ms_7_);
lean_dec_ref_known(v_t_5_, 1);
v___x_8_ = lean_apply_1(v_k_6_, v_ms_7_);
return v___x_8_;
}
else
{
lean_dec(v_t_5_);
return v_k_6_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_ctorElim(lean_object* v_motive_9_, lean_object* v_ctorIdx_10_, lean_object* v_t_11_, lean_object* v_h_12_, lean_object* v_k_13_){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_ctorElim___redArg(v_t_11_, v_k_13_);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
lean_object* v_res_20_; 
v_res_20_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_17_, v_h_18_, v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_20_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_stop_elim___redArg(lean_object* v_t_21_, lean_object* v_stop_22_){
_start:
{
lean_object* v___x_23_; 
v___x_23_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_ctorElim___redArg(v_t_21_, v_stop_22_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_stop_elim(lean_object* v_motive_24_, lean_object* v_t_25_, lean_object* v_h_26_, lean_object* v_stop_27_){
_start:
{
lean_object* v___x_28_; 
v___x_28_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_ctorElim___redArg(v_t_25_, v_stop_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_fire_elim___redArg(lean_object* v_t_29_, lean_object* v_fire_30_){
_start:
{
lean_object* v___x_31_; 
v___x_31_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_ctorElim___redArg(v_t_29_, v_fire_30_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_fire_elim(lean_object* v_motive_32_, lean_object* v_t_33_, lean_object* v_h_34_, lean_object* v_fire_35_){
_start:
{
lean_object* v___x_36_; 
v___x_36_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_ctorElim___redArg(v_t_33_, v_fire_35_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_park_elim___redArg(lean_object* v_t_37_, lean_object* v_park_38_){
_start:
{
lean_object* v___x_39_; 
v___x_39_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_ctorElim___redArg(v_t_37_, v_park_38_);
return v___x_39_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_park_elim(lean_object* v_motive_40_, lean_object* v_t_41_, lean_object* v_h_42_, lean_object* v_park_43_){
_start:
{
lean_object* v___x_44_; 
v___x_44_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_ctorElim___redArg(v_t_41_, v_park_43_);
return v___x_44_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_sleep_elim___redArg(lean_object* v_t_45_, lean_object* v_sleep_46_){
_start:
{
lean_object* v___x_47_; 
v___x_47_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_ctorElim___redArg(v_t_45_, v_sleep_46_);
return v___x_47_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_sleep_elim(lean_object* v_motive_48_, lean_object* v_t_49_, lean_object* v_h_50_, lean_object* v_sleep_51_){
_start:
{
lean_object* v___x_52_; 
v___x_52_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_Step_ctorElim___redArg(v_t_49_, v_sleep_51_);
return v___x_52_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_State_next(lean_object* v_now_53_, lean_object* v_s_54_){
_start:
{
uint8_t v_fired_55_; 
v_fired_55_ = lean_ctor_get_uint8(v_s_54_, sizeof(void*)*3 + 1);
if (v_fired_55_ == 0)
{
uint8_t v_waiting_56_; 
v_waiting_56_ = lean_ctor_get_uint8(v_s_54_, sizeof(void*)*3);
if (v_waiting_56_ == 0)
{
lean_object* v_deadline_57_; lean_object* v_epoch_58_; lean_object* v___x_60_; uint8_t v_isShared_61_; uint8_t v_isSharedCheck_68_; 
v_deadline_57_ = lean_ctor_get(v_s_54_, 0);
v_epoch_58_ = lean_ctor_get(v_s_54_, 2);
v_isSharedCheck_68_ = !lean_is_exclusive(v_s_54_);
if (v_isSharedCheck_68_ == 0)
{
lean_object* v_unused_69_; 
v_unused_69_ = lean_ctor_get(v_s_54_, 1);
lean_dec(v_unused_69_);
v___x_60_ = v_s_54_;
v_isShared_61_ = v_isSharedCheck_68_;
goto v_resetjp_59_;
}
else
{
lean_inc(v_epoch_58_);
lean_inc(v_deadline_57_);
lean_dec(v_s_54_);
v___x_60_ = lean_box(0);
v_isShared_61_ = v_isSharedCheck_68_;
goto v_resetjp_59_;
}
v_resetjp_59_:
{
lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_65_; 
v___x_62_ = lean_box(2);
v___x_63_ = lean_box(0);
if (v_isShared_61_ == 0)
{
lean_ctor_set(v___x_60_, 1, v___x_63_);
v___x_65_ = v___x_60_;
goto v_reusejp_64_;
}
else
{
lean_object* v_reuseFailAlloc_67_; 
v_reuseFailAlloc_67_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_67_, 0, v_deadline_57_);
lean_ctor_set(v_reuseFailAlloc_67_, 1, v___x_63_);
lean_ctor_set(v_reuseFailAlloc_67_, 2, v_epoch_58_);
lean_ctor_set_uint8(v_reuseFailAlloc_67_, sizeof(void*)*3, v_waiting_56_);
lean_ctor_set_uint8(v_reuseFailAlloc_67_, sizeof(void*)*3 + 1, v_fired_55_);
v___x_65_ = v_reuseFailAlloc_67_;
goto v_reusejp_64_;
}
v_reusejp_64_:
{
lean_object* v___x_66_; 
v___x_66_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_66_, 0, v___x_62_);
lean_ctor_set(v___x_66_, 1, v___x_65_);
return v___x_66_;
}
}
}
else
{
lean_object* v_deadline_70_; lean_object* v_epoch_71_; lean_object* v___x_73_; uint8_t v_isShared_74_; uint8_t v_isSharedCheck_89_; 
v_deadline_70_ = lean_ctor_get(v_s_54_, 0);
v_epoch_71_ = lean_ctor_get(v_s_54_, 2);
v_isSharedCheck_89_ = !lean_is_exclusive(v_s_54_);
if (v_isSharedCheck_89_ == 0)
{
lean_object* v_unused_90_; 
v_unused_90_ = lean_ctor_get(v_s_54_, 1);
lean_dec(v_unused_90_);
v___x_73_ = v_s_54_;
v_isShared_74_ = v_isSharedCheck_89_;
goto v_resetjp_72_;
}
else
{
lean_inc(v_epoch_71_);
lean_inc(v_deadline_70_);
lean_dec(v_s_54_);
v___x_73_ = lean_box(0);
v_isShared_74_ = v_isSharedCheck_89_;
goto v_resetjp_72_;
}
v_resetjp_72_:
{
uint8_t v___x_75_; 
v___x_75_ = lean_nat_dec_le(v_deadline_70_, v_now_53_);
if (v___x_75_ == 0)
{
lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_80_; 
v___x_76_ = lean_nat_sub(v_deadline_70_, v_now_53_);
v___x_77_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_77_, 0, v___x_76_);
lean_inc(v_deadline_70_);
v___x_78_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_78_, 0, v_deadline_70_);
if (v_isShared_74_ == 0)
{
lean_ctor_set(v___x_73_, 1, v___x_78_);
v___x_80_ = v___x_73_;
goto v_reusejp_79_;
}
else
{
lean_object* v_reuseFailAlloc_82_; 
v_reuseFailAlloc_82_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_82_, 0, v_deadline_70_);
lean_ctor_set(v_reuseFailAlloc_82_, 1, v___x_78_);
lean_ctor_set(v_reuseFailAlloc_82_, 2, v_epoch_71_);
lean_ctor_set_uint8(v_reuseFailAlloc_82_, sizeof(void*)*3, v_waiting_56_);
lean_ctor_set_uint8(v_reuseFailAlloc_82_, sizeof(void*)*3 + 1, v_fired_55_);
v___x_80_ = v_reuseFailAlloc_82_;
goto v_reusejp_79_;
}
v_reusejp_79_:
{
lean_object* v___x_81_; 
v___x_81_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_81_, 0, v___x_77_);
lean_ctor_set(v___x_81_, 1, v___x_80_);
return v___x_81_;
}
}
else
{
lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_86_; 
v___x_83_ = lean_box(1);
v___x_84_ = lean_box(0);
if (v_isShared_74_ == 0)
{
lean_ctor_set(v___x_73_, 1, v___x_84_);
v___x_86_ = v___x_73_;
goto v_reusejp_85_;
}
else
{
lean_object* v_reuseFailAlloc_88_; 
v_reuseFailAlloc_88_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_88_, 0, v_deadline_70_);
lean_ctor_set(v_reuseFailAlloc_88_, 1, v___x_84_);
lean_ctor_set(v_reuseFailAlloc_88_, 2, v_epoch_71_);
v___x_86_ = v_reuseFailAlloc_88_;
goto v_reusejp_85_;
}
v_reusejp_85_:
{
lean_object* v___x_87_; 
lean_ctor_set_uint8(v___x_86_, sizeof(void*)*3, v_fired_55_);
lean_ctor_set_uint8(v___x_86_, sizeof(void*)*3 + 1, v___x_75_);
v___x_87_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_87_, 0, v___x_83_);
lean_ctor_set(v___x_87_, 1, v___x_86_);
return v___x_87_;
}
}
}
}
}
else
{
lean_object* v___x_91_; lean_object* v___x_92_; 
v___x_91_ = lean_box(0);
v___x_92_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_92_, 0, v___x_91_);
lean_ctor_set(v___x_92_, 1, v_s_54_);
return v___x_92_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_State_next___boxed(lean_object* v_now_93_, lean_object* v_s_94_){
_start:
{
lean_object* v_res_95_; 
v_res_95_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_State_next(v_now_93_, v_s_94_);
lean_dec(v_now_93_);
return v_res_95_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_fire(lean_object* v_wd_96_){
_start:
{
lean_object* v_ctx_98_; lean_object* v_state_99_; lean_object* v___x_100_; lean_object* v_deadline_101_; lean_object* v_epoch_102_; lean_object* v___x_104_; uint8_t v_isShared_105_; uint8_t v_isSharedCheck_115_; 
v_ctx_98_ = lean_ctor_get(v_wd_96_, 0);
lean_inc_ref(v_ctx_98_);
v_state_99_ = lean_ctor_get(v_wd_96_, 1);
lean_inc(v_state_99_);
lean_dec_ref(v_wd_96_);
v___x_100_ = lean_st_ref_take(v_state_99_);
v_deadline_101_ = lean_ctor_get(v___x_100_, 0);
v_epoch_102_ = lean_ctor_get(v___x_100_, 2);
v_isSharedCheck_115_ = !lean_is_exclusive(v___x_100_);
if (v_isSharedCheck_115_ == 0)
{
lean_object* v_unused_116_; 
v_unused_116_ = lean_ctor_get(v___x_100_, 1);
lean_dec(v_unused_116_);
v___x_104_ = v___x_100_;
v_isShared_105_ = v_isSharedCheck_115_;
goto v_resetjp_103_;
}
else
{
lean_inc(v_epoch_102_);
lean_inc(v_deadline_101_);
lean_dec(v___x_100_);
v___x_104_ = lean_box(0);
v_isShared_105_ = v_isSharedCheck_115_;
goto v_resetjp_103_;
}
v_resetjp_103_:
{
uint8_t v___x_106_; uint8_t v___x_107_; lean_object* v___x_108_; lean_object* v___x_110_; 
v___x_106_ = 0;
v___x_107_ = 1;
v___x_108_ = lean_box(0);
if (v_isShared_105_ == 0)
{
lean_ctor_set(v___x_104_, 1, v___x_108_);
v___x_110_ = v___x_104_;
goto v_reusejp_109_;
}
else
{
lean_object* v_reuseFailAlloc_114_; 
v_reuseFailAlloc_114_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_114_, 0, v_deadline_101_);
lean_ctor_set(v_reuseFailAlloc_114_, 1, v___x_108_);
lean_ctor_set(v_reuseFailAlloc_114_, 2, v_epoch_102_);
v___x_110_ = v_reuseFailAlloc_114_;
goto v_reusejp_109_;
}
v_reusejp_109_:
{
lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; 
lean_ctor_set_uint8(v___x_110_, sizeof(void*)*3, v___x_106_);
lean_ctor_set_uint8(v___x_110_, sizeof(void*)*3 + 1, v___x_107_);
v___x_111_ = lean_st_ref_put(v_state_99_, v___x_110_);
lean_dec(v_state_99_);
v___x_112_ = lean_box(0);
v___x_113_ = l_Std_CancellationContext_cancel(v_ctx_98_, v___x_112_);
return v___x_113_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_fire___boxed(lean_object* v_wd_117_, lean_object* v_a_118_){
_start:
{
lean_object* v_res_119_; 
v_res_119_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_fire(v_wd_117_);
return v_res_119_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_round___lam__1(lean_object* v_val_120_, lean_object* v_x_121_){
_start:
{
lean_object* v___x_123_; lean_object* v___x_124_; 
v___x_123_ = lean_box(0);
v___x_124_ = lean_io_promise_resolve(v___x_123_, v_val_120_);
return v___x_124_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_round___lam__1___boxed(lean_object* v_val_125_, lean_object* v_x_126_, lean_object* v___y_127_){
_start:
{
lean_object* v_res_128_; 
v_res_128_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_round___lam__1(v_val_125_, v_x_126_);
lean_dec(v_x_126_);
lean_dec(v_val_125_);
return v_res_128_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_round___lam__0___boxed(lean_object* v_wd_129_, lean_object* v_x_130_, lean_object* v___y_131_){
_start:
{
lean_object* v_res_132_; 
v_res_132_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_round___lam__0(v_wd_129_, v_x_130_);
lean_dec(v_x_130_);
return v_res_132_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_round(lean_object* v_wd_133_){
_start:
{
lean_object* v_ctx_135_; lean_object* v_state_136_; lean_object* v_wake_137_; lean_object* v_timer_138_; lean_object* v_a_140_; lean_object* v___f_145_; lean_object* v___y_147_; uint8_t v___y_148_; lean_object* v___x_187_; lean_object* v___x_188_; 
v_ctx_135_ = lean_ctor_get(v_wd_133_, 0);
v_state_136_ = lean_ctor_get(v_wd_133_, 1);
v_wake_137_ = lean_ctor_get(v_wd_133_, 2);
v_timer_138_ = lean_ctor_get(v_wd_133_, 3);
lean_inc_ref(v_wd_133_);
v___f_145_ = lean_alloc_closure((void*)(l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_round___lam__0___boxed), 3, 1);
lean_closure_set(v___f_145_, 0, v_wd_133_);
v___x_187_ = lean_box(0);
v___x_188_ = lean_st_ref_swap(v_timer_138_, v___x_187_);
if (lean_obj_tag(v___x_188_) == 1)
{
lean_object* v_val_189_; lean_object* v___x_190_; 
v_val_189_ = lean_ctor_get(v___x_188_, 0);
lean_inc(v_val_189_);
lean_dec_ref_known(v___x_188_, 1);
v___x_190_ = lean_uv_timer_stop(v_val_189_);
lean_dec(v_val_189_);
lean_dec_ref(v___x_190_);
goto v___jp_152_;
}
else
{
lean_dec(v___x_188_);
goto v___jp_152_;
}
v___jp_139_:
{
uint8_t v___x_141_; 
v___x_141_ = l_IO_Error_isCanceled(v_a_140_);
lean_dec(v_a_140_);
if (v___x_141_ == 0)
{
lean_object* v___x_142_; 
v___x_142_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_fire(v_wd_133_);
return v___x_142_;
}
else
{
lean_object* v___x_143_; lean_object* v___x_144_; 
lean_inc_ref(v_ctx_135_);
lean_dec_ref(v_wd_133_);
v___x_143_ = lean_box(1);
v___x_144_ = l_Std_CancellationContext_cancel(v_ctx_135_, v___x_143_);
return v___x_144_;
}
}
v___jp_146_:
{
lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; 
v___x_149_ = lean_io_promise_result_opt(v___y_147_);
lean_dec(v___y_147_);
v___x_150_ = lean_unsigned_to_nat(0u);
v___x_151_ = l_BaseIO_chainTask___redArg(v___x_149_, v___f_145_, v___x_150_, v___y_148_);
return v___x_151_;
}
v___jp_152_:
{
lean_object* v___x_153_; lean_object* v___f_154_; lean_object* v___x_155_; lean_object* v_token_156_; uint8_t v___x_157_; 
v___x_153_ = lean_io_promise_new();
lean_inc_n(v___x_153_, 2);
v___f_154_ = lean_alloc_closure((void*)(l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_round___lam__1___boxed), 3, 1);
lean_closure_set(v___f_154_, 0, v___x_153_);
v___x_155_ = lean_st_ref_swap(v_wake_137_, v___x_153_);
lean_dec(v___x_155_);
v_token_156_ = lean_ctor_get(v_ctx_135_, 1);
lean_inc_ref(v_token_156_);
v___x_157_ = l_Std_CancellationToken_isCancelled(v_token_156_);
if (v___x_157_ == 0)
{
uint8_t v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v_fst_162_; lean_object* v_snd_163_; lean_object* v___x_164_; 
v___x_158_ = 1;
v___x_159_ = lean_io_mono_ms_now();
v___x_160_ = lean_st_ref_take(v_state_136_);
v___x_161_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_State_next(v___x_159_, v___x_160_);
lean_dec(v___x_159_);
v_fst_162_ = lean_ctor_get(v___x_161_, 0);
lean_inc(v_fst_162_);
v_snd_163_ = lean_ctor_get(v___x_161_, 1);
lean_inc(v_snd_163_);
lean_dec_ref(v___x_161_);
v___x_164_ = lean_st_ref_put(v_state_136_, v_snd_163_);
if (!lean_is_scalar(v_fst_162_))
{
lean_object* v_ms_168_; uint64_t v___x_169_; lean_object* v___x_170_; 
v_ms_168_ = lean_ctor_get(v_fst_162_, 0);
lean_inc(v_ms_168_);
lean_dec_ref_known(v_fst_162_, 1);
v___x_169_ = l_UInt64_ofNatClamp(v_ms_168_);
lean_dec(v_ms_168_);
v___x_170_ = lean_uv_timer_mk(v___x_169_, v___x_157_);
if (lean_ptr_tag(v___x_170_) == 0)
{
lean_object* v_a_171_; lean_object* v___x_173_; uint8_t v_isShared_174_; uint8_t v_isSharedCheck_184_; 
v_a_171_ = lean_ctor_get(v___x_170_, 0);
v_isSharedCheck_184_ = !lean_is_exclusive(v___x_170_);
if (v_isSharedCheck_184_ == 0)
{
v___x_173_ = v___x_170_;
v_isShared_174_ = v_isSharedCheck_184_;
goto v_resetjp_172_;
}
else
{
lean_inc(v_a_171_);
lean_dec(v___x_170_);
v___x_173_ = lean_box(0);
v_isShared_174_ = v_isSharedCheck_184_;
goto v_resetjp_172_;
}
v_resetjp_172_:
{
lean_object* v___y_175_; uint8_t v___y_176_; 
{
struct lean_results_1 _res = l_Std_Internal_UV_Timer_next(v_a_171_);
v___y_175_ = _res.v0;
v___y_176_ = _res.v1;
}
if (v___y_176_ == 0)
{
lean_object* v___x_178_; 
lean_inc(v_timer_138_);
lean_dec_ref(v_wd_133_);
if (v_isShared_174_ == 0)
{
lean_ctor_set_tag(v___x_173_, 1);
v___x_178_ = v___x_173_;
goto v_reusejp_177_;
}
else
{
lean_object* v_reuseFailAlloc_183_; 
v_reuseFailAlloc_183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_183_, 0, v_a_171_);
v___x_178_ = v_reuseFailAlloc_183_;
goto v_reusejp_177_;
}
v_reusejp_177_:
{
lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; 
v___x_179_ = lean_st_ref_swap(v_timer_138_, v___x_178_);
lean_dec(v_timer_138_);
lean_dec(v___x_179_);
v___x_180_ = lean_io_promise_result_opt(v___y_175_);
lean_dec(v___y_175_);
v___x_181_ = lean_unsigned_to_nat(0u);
v___x_182_ = l_BaseIO_chainTask___redArg(v___x_180_, v___f_154_, v___x_181_, v___x_158_);
v___y_147_ = v___x_153_;
v___y_148_ = v___x_157_;
goto v___jp_146_;
}
}
else
{
lean_del_object(v___x_173_);
lean_dec(v_a_171_);
lean_dec_ref(v___f_154_);
lean_dec(v___x_153_);
lean_dec_ref(v___f_145_);
v_a_140_ = v___y_175_;
goto v___jp_139_;
}
}
}
else
{
lean_object* v_a_185_; 
lean_dec_ref(v___f_154_);
lean_dec(v___x_153_);
lean_dec_ref(v___f_145_);
v_a_185_ = lean_ctor_get(v___x_170_, 0);
lean_inc(v_a_185_);
lean_dec_ref_known(v___x_170_, 1);
v_a_140_ = v_a_185_;
goto v___jp_139_;
}
}
else
switch(lean_unbox(v_fst_162_))
{
case 0:
{
lean_object* v___x_165_; 
lean_dec_ref(v___f_154_);
lean_dec(v___x_153_);
lean_dec_ref(v___f_145_);
lean_dec_ref(v_wd_133_);
v___x_165_ = lean_box(0);
return v___x_165_;
}
case 1:
{
lean_object* v___x_166_; lean_object* v___x_167_; 
lean_inc_ref(v_ctx_135_);
lean_dec_ref(v___f_154_);
lean_dec(v___x_153_);
lean_dec_ref(v___f_145_);
lean_dec_ref(v_wd_133_);
v___x_166_ = lean_box(0);
v___x_167_ = l_Std_CancellationContext_cancel(v_ctx_135_, v___x_166_);
return v___x_167_;
}
case 2:
{
lean_dec_ref(v___f_154_);
lean_dec_ref(v_wd_133_);
v___y_147_ = v___x_153_;
v___y_148_ = v___x_157_;
goto v___jp_146_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_186_; 
lean_dec_ref(v___f_154_);
lean_dec(v___x_153_);
lean_dec_ref(v___f_145_);
lean_dec_ref(v_wd_133_);
v___x_186_ = lean_box(0);
return v___x_186_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_round___lam__0(lean_object* v_wd_191_, lean_object* v_x_192_){
_start:
{
lean_object* v___x_194_; 
v___x_194_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_round(v_wd_191_);
return v___x_194_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_round___boxed(lean_object* v_wd_195_, lean_object* v_a_196_){
_start:
{
lean_object* v_res_197_; 
v_res_197_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_round(v_wd_195_);
return v_res_197_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_new___lam__0(lean_object* v_val_198_, lean_object* v_x_199_){
_start:
{
lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; 
v___x_201_ = lean_st_ref_get(v_val_198_);
v___x_202_ = lean_box(0);
v___x_203_ = lean_io_promise_resolve(v___x_202_, v___x_201_);
lean_dec(v___x_201_);
return v___x_203_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_new___lam__0___boxed(lean_object* v_val_204_, lean_object* v_x_205_, lean_object* v___y_206_){
_start:
{
lean_object* v_res_207_; 
v_res_207_ = l_Std_Async_Watchdog_new___lam__0(v_val_204_, v_x_205_);
lean_dec_ref(v_x_205_);
lean_dec(v_val_204_);
return v_res_207_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_Watchdog_new(lean_object* v_ctx_212_){
_start:
{
lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___f_220_; lean_object* v___x_221_; lean_object* v_token_222_; lean_object* v___x_223_; lean_object* v___y_224_; uint8_t v___y_225_; 
v___x_214_ = lean_unsigned_to_nat(0u);
v___x_215_ = lean_box(0);
v___x_216_ = ((lean_object*)(l_Std_Async_Watchdog_new___closed__0));
v___x_217_ = lean_st_mk_ref(v___x_216_);
v___x_218_ = lean_io_promise_new();
v___x_219_ = lean_st_mk_ref(v___x_218_);
lean_inc(v___x_219_);
v___f_220_ = lean_alloc_closure((void*)(l_Std_Async_Watchdog_new___lam__0___boxed), 3, 1);
lean_closure_set(v___f_220_, 0, v___x_219_);
v___x_221_ = lean_st_mk_ref(v___x_215_);
v_token_222_ = lean_ctor_get(v_ctx_212_, 1);
lean_inc_ref(v_token_222_);
v___x_223_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_223_, 0, v_ctx_212_);
lean_ctor_set(v___x_223_, 1, v___x_217_);
lean_ctor_set(v___x_223_, 2, v___x_219_);
lean_ctor_set(v___x_223_, 3, v___x_221_);
{
struct lean_results_1 _res = l_Std_CancellationToken_wait(v_token_222_);
v___y_224_ = _res.v0;
v___y_225_ = _res.v1;
}
if (v___y_225_ == 0)
{
uint8_t v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; uint8_t v_tag_229_; 
v___x_226_ = 1;
v___x_227_ = l_BaseIO_chainTask___redArg(v___y_224_, v___f_220_, v___x_214_, v___x_226_);
lean_inc_ref(v___x_223_);
v___x_228_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_round(v___x_223_);
v_tag_229_ = 0;
struct lean_results_1 _res = {v___x_223_, v_tag_229_};
return _res;
}
else
{
uint8_t v_tag_230_; 
lean_dec_ref_known(v___x_223_, 4);
lean_dec_ref(v___f_220_);
v_tag_230_ = 1;
struct lean_results_1 _res = {v___y_224_, v_tag_230_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_new___boxed(lean_object* v_ctx_231_, lean_object* v_a_232_){
_start:
{
lean_object* v_res_233_; 
{
struct lean_results_1 _res = l_Std_Async_Watchdog_new(v_ctx_231_);
v_res_233_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_233_, 0, _res.v0);
}
return v_res_233_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_armUntilIf(lean_object* v_wd_234_, lean_object* v_epoch_235_, lean_object* v_deadline_236_){
_start:
{
lean_object* v_state_238_; lean_object* v_wake_239_; lean_object* v___x_240_; uint8_t v_fst_242_; lean_object* v_snd_243_; uint8_t v_fired_251_; lean_object* v_scheduled_252_; lean_object* v_epoch_253_; uint8_t v___y_255_; uint8_t v___y_256_; 
v_state_238_ = lean_ctor_get(v_wd_234_, 1);
v_wake_239_ = lean_ctor_get(v_wd_234_, 2);
v___x_240_ = lean_st_ref_take(v_state_238_);
v_fired_251_ = lean_ctor_get_uint8(v___x_240_, sizeof(void*)*3 + 1);
v_scheduled_252_ = lean_ctor_get(v___x_240_, 1);
v_epoch_253_ = lean_ctor_get(v___x_240_, 2);
if (v_fired_251_ == 0)
{
if (!lean_is_scalar(v_epoch_235_))
{
lean_object* v_val_264_; uint8_t v___x_265_; 
v_val_264_ = lean_ctor_get(v_epoch_235_, 0);
v___x_265_ = lean_nat_dec_eq(v_val_264_, v_epoch_253_);
if (v___x_265_ == 0)
{
lean_dec(v_deadline_236_);
goto v___jp_249_;
}
else
{
lean_inc(v_epoch_253_);
lean_inc(v_scheduled_252_);
lean_dec(v___x_240_);
goto v___jp_260_;
}
}
else
{
lean_inc(v_epoch_253_);
lean_inc(v_scheduled_252_);
lean_dec(v___x_240_);
goto v___jp_260_;
}
}
else
{
lean_dec(v_deadline_236_);
goto v___jp_249_;
}
v___jp_241_:
{
lean_object* v___x_244_; 
v___x_244_ = lean_st_ref_put(v_state_238_, v_snd_243_);
if (v_fst_242_ == 0)
{
lean_object* v___x_245_; 
v___x_245_ = lean_box(0);
return v___x_245_;
}
else
{
lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; 
v___x_246_ = lean_st_ref_get(v_wake_239_);
v___x_247_ = lean_box(0);
v___x_248_ = lean_io_promise_resolve(v___x_247_, v___x_246_);
lean_dec(v___x_246_);
return v___x_248_;
}
}
v___jp_249_:
{
uint8_t v___x_250_; 
v___x_250_ = 0;
v_fst_242_ = v___x_250_;
v_snd_243_ = v___x_240_;
goto v___jp_241_;
}
v___jp_254_:
{
lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; 
v___x_257_ = lean_unsigned_to_nat(1u);
v___x_258_ = lean_nat_add(v_epoch_253_, v___x_257_);
lean_dec(v_epoch_253_);
v___x_259_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v___x_259_, 0, v_deadline_236_);
lean_ctor_set(v___x_259_, 1, v_scheduled_252_);
lean_ctor_set(v___x_259_, 2, v___x_258_);
lean_ctor_set_uint8(v___x_259_, sizeof(void*)*3, v___y_255_);
lean_ctor_set_uint8(v___x_259_, sizeof(void*)*3 + 1, v_fired_251_);
v_fst_242_ = v___y_256_;
v_snd_243_ = v___x_259_;
goto v___jp_241_;
}
v___jp_260_:
{
uint8_t v___x_261_; 
v___x_261_ = 1;
if (!lean_is_scalar(v_scheduled_252_))
{
lean_object* v_val_262_; uint8_t v___x_263_; 
v_val_262_ = lean_ctor_get(v_scheduled_252_, 0);
v___x_263_ = lean_nat_dec_lt(v_deadline_236_, v_val_262_);
v___y_255_ = v___x_261_;
v___y_256_ = v___x_263_;
goto v___jp_254_;
}
else
{
v___y_255_ = v___x_261_;
v___y_256_ = v___x_261_;
goto v___jp_254_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_armUntilIf___boxed(lean_object* v_wd_266_, lean_object* v_epoch_267_, lean_object* v_deadline_268_, lean_object* v_a_269_){
_start:
{
lean_object* v_res_270_; 
v_res_270_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_armUntilIf(v_wd_266_, v_epoch_267_, v_deadline_268_);
lean_dec(v_epoch_267_);
lean_dec_ref(v_wd_266_);
return v_res_270_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_armUntil(lean_object* v_wd_271_, lean_object* v_deadline_272_){
_start:
{
lean_object* v___x_274_; lean_object* v___x_275_; 
v___x_274_ = lean_box(0);
v___x_275_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_armUntilIf(v_wd_271_, v___x_274_, v_deadline_272_);
return v___x_275_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_armUntil___boxed(lean_object* v_wd_276_, lean_object* v_deadline_277_, lean_object* v_a_278_){
_start:
{
lean_object* v_res_279_; 
v_res_279_ = l_Std_Async_Watchdog_armUntil(v_wd_276_, v_deadline_277_);
lean_dec_ref(v_wd_276_);
return v_res_279_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_armAfter___redArg___lam__0(lean_object* v_fst_280_, lean_object* v_timeout_281_, lean_object* v_wd_282_, lean_object* v_x_283_){
_start:
{
lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; 
v___x_285_ = lean_io_mono_ms_now();
v___x_286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_286_, 0, v_fst_280_);
v___x_287_ = l_Int_toNat(v_timeout_281_);
v___x_288_ = lean_nat_add(v___x_285_, v___x_287_);
lean_dec(v___x_287_);
lean_dec(v___x_285_);
v___x_289_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_armUntilIf(v_wd_282_, v___x_286_, v___x_288_);
lean_dec_ref_known(v___x_286_, 1);
return v___x_289_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_armAfter___redArg___lam__0___boxed(lean_object* v_fst_290_, lean_object* v_timeout_291_, lean_object* v_wd_292_, lean_object* v_x_293_, lean_object* v___y_294_){
_start:
{
lean_object* v_res_295_; 
v_res_295_ = l_Std_Async_Watchdog_armAfter___redArg___lam__0(v_fst_290_, v_timeout_291_, v_wd_292_, v_x_293_);
lean_dec(v_x_293_);
lean_dec_ref(v_wd_292_);
lean_dec(v_timeout_291_);
return v_res_295_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_armAfter___redArg(lean_object* v_wd_296_, lean_object* v_task_297_, lean_object* v_timeout_298_){
_start:
{
lean_object* v_state_300_; lean_object* v___x_301_; lean_object* v_fst_303_; lean_object* v_snd_304_; uint8_t v_fired_310_; 
v_state_300_ = lean_ctor_get(v_wd_296_, 1);
lean_inc(v_state_300_);
v___x_301_ = lean_st_ref_take(v_state_300_);
v_fired_310_ = lean_ctor_get_uint8(v___x_301_, sizeof(void*)*3 + 1);
if (v_fired_310_ == 0)
{
lean_object* v_deadline_311_; lean_object* v_scheduled_312_; lean_object* v_epoch_313_; lean_object* v___x_315_; uint8_t v_isShared_316_; uint8_t v_isSharedCheck_322_; 
v_deadline_311_ = lean_ctor_get(v___x_301_, 0);
v_scheduled_312_ = lean_ctor_get(v___x_301_, 1);
v_epoch_313_ = lean_ctor_get(v___x_301_, 2);
v_isSharedCheck_322_ = !lean_is_exclusive(v___x_301_);
if (v_isSharedCheck_322_ == 0)
{
v___x_315_ = v___x_301_;
v_isShared_316_ = v_isSharedCheck_322_;
goto v_resetjp_314_;
}
else
{
lean_inc(v_epoch_313_);
lean_inc(v_scheduled_312_);
lean_inc(v_deadline_311_);
lean_dec(v___x_301_);
v___x_315_ = lean_box(0);
v_isShared_316_ = v_isSharedCheck_322_;
goto v_resetjp_314_;
}
v_resetjp_314_:
{
lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_320_; 
v___x_317_ = lean_unsigned_to_nat(1u);
v___x_318_ = lean_nat_add(v_epoch_313_, v___x_317_);
lean_dec(v_epoch_313_);
lean_inc(v___x_318_);
if (v_isShared_316_ == 0)
{
lean_ctor_set(v___x_315_, 2, v___x_318_);
v___x_320_ = v___x_315_;
goto v_reusejp_319_;
}
else
{
lean_object* v_reuseFailAlloc_321_; 
v_reuseFailAlloc_321_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_321_, 0, v_deadline_311_);
lean_ctor_set(v_reuseFailAlloc_321_, 1, v_scheduled_312_);
lean_ctor_set(v_reuseFailAlloc_321_, 2, v___x_318_);
lean_ctor_set_uint8(v_reuseFailAlloc_321_, sizeof(void*)*3 + 1, v_fired_310_);
v___x_320_ = v_reuseFailAlloc_321_;
goto v_reusejp_319_;
}
v_reusejp_319_:
{
lean_ctor_set_uint8(v___x_320_, sizeof(void*)*3, v_fired_310_);
v_fst_303_ = v___x_318_;
v_snd_304_ = v___x_320_;
goto v___jp_302_;
}
}
}
else
{
lean_object* v_epoch_323_; 
v_epoch_323_ = lean_ctor_get(v___x_301_, 2);
lean_inc(v_epoch_323_);
v_fst_303_ = v_epoch_323_;
v_snd_304_ = v___x_301_;
goto v___jp_302_;
}
v___jp_302_:
{
lean_object* v___f_305_; lean_object* v___x_306_; lean_object* v___x_307_; uint8_t v___x_308_; lean_object* v___x_309_; 
v___f_305_ = lean_alloc_closure((void*)(l_Std_Async_Watchdog_armAfter___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_305_, 0, v_fst_303_);
lean_closure_set(v___f_305_, 1, v_timeout_298_);
lean_closure_set(v___f_305_, 2, v_wd_296_);
v___x_306_ = lean_st_ref_put(v_state_300_, v_snd_304_);
lean_dec(v_state_300_);
v___x_307_ = lean_unsigned_to_nat(0u);
v___x_308_ = 1;
v___x_309_ = l_BaseIO_chainTask___redArg(v_task_297_, v___f_305_, v___x_307_, v___x_308_);
return v___x_309_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_armAfter___redArg___boxed(lean_object* v_wd_324_, lean_object* v_task_325_, lean_object* v_timeout_326_, lean_object* v_a_327_){
_start:
{
lean_object* v_res_328_; 
v_res_328_ = l_Std_Async_Watchdog_armAfter___redArg(v_wd_324_, v_task_325_, v_timeout_326_);
return v_res_328_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_armAfter(lean_object* v_00_u03b1_329_, lean_object* v_wd_330_, lean_object* v_task_331_, lean_object* v_timeout_332_){
_start:
{
lean_object* v___x_334_; 
v___x_334_ = l_Std_Async_Watchdog_armAfter___redArg(v_wd_330_, v_task_331_, v_timeout_332_);
return v___x_334_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_armAfter___boxed(lean_object* v_00_u03b1_335_, lean_object* v_wd_336_, lean_object* v_task_337_, lean_object* v_timeout_338_, lean_object* v_a_339_){
_start:
{
lean_object* v_res_340_; 
v_res_340_ = l_Std_Async_Watchdog_armAfter(v_00_u03b1_335_, v_wd_336_, v_task_337_, v_timeout_338_);
return v_res_340_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_arm(lean_object* v_wd_341_, lean_object* v_timeout_342_){
_start:
{
lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; 
v___x_344_ = lean_io_mono_ms_now();
v___x_345_ = l_Int_toNat(v_timeout_342_);
v___x_346_ = lean_nat_add(v___x_344_, v___x_345_);
lean_dec(v___x_345_);
lean_dec(v___x_344_);
v___x_347_ = l_Std_Async_Watchdog_armUntil(v_wd_341_, v___x_346_);
return v___x_347_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_arm___boxed(lean_object* v_wd_348_, lean_object* v_timeout_349_, lean_object* v_a_350_){
_start:
{
lean_object* v_res_351_; 
v_res_351_ = l_Std_Async_Watchdog_arm(v_wd_348_, v_timeout_349_);
lean_dec(v_timeout_349_);
lean_dec_ref(v_wd_348_);
return v_res_351_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Std_Async_Watchdog_0__Std_Async_Watchdog_settle_spec__0(lean_object* v_x_352_, lean_object* v_x_353_){
_start:
{
if (!lean_is_scalar(v_x_352_))
{
if (!lean_is_scalar(v_x_353_))
{
lean_object* v_val_357_; lean_object* v_val_358_; uint8_t v___x_359_; 
v_val_357_ = lean_ctor_get(v_x_352_, 0);
v_val_358_ = lean_ctor_get(v_x_353_, 0);
v___x_359_ = l_Std_instBEqCancellationReason_beq(v_val_357_, v_val_358_);
return v___x_359_;
}
else
{
uint8_t v___x_356_; 
v___x_356_ = 0;
return v___x_356_;
}
}
else
{
if (!lean_is_scalar(v_x_353_))
{
uint8_t v___x_355_; 
v___x_355_ = 0;
return v___x_355_;
}
else
{
uint8_t v___x_354_; 
v___x_354_ = 1;
return v___x_354_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Std_Async_Watchdog_0__Std_Async_Watchdog_settle_spec__0___boxed(lean_object* v_x_360_, lean_object* v_x_361_){
_start:
{
uint8_t v_res_362_; lean_object* v_r_363_; 
v_res_362_ = l_instBEqOption_beq___at___00__private_Std_Async_Watchdog_0__Std_Async_Watchdog_settle_spec__0(v_x_360_, v_x_361_);
lean_dec(v_x_361_);
lean_dec(v_x_360_);
v_r_363_ = lean_box(v_res_362_);
return v_r_363_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_settle(lean_object* v_wd_366_){
_start:
{
lean_object* v_ctx_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v_token_371_; lean_object* v___x_372_; lean_object* v___x_373_; uint8_t v___x_374_; 
v_ctx_368_ = lean_ctor_get(v_wd_366_, 0);
lean_inc_ref_n(v_ctx_368_, 2);
lean_dec_ref(v_wd_366_);
v___x_369_ = lean_box(0);
v___x_370_ = l_Std_CancellationContext_cancel(v_ctx_368_, v___x_369_);
v_token_371_ = lean_ctor_get(v_ctx_368_, 1);
lean_inc_ref(v_token_371_);
lean_dec_ref(v_ctx_368_);
v___x_372_ = l_Std_CancellationToken_getCancellationReason(v_token_371_);
v___x_373_ = ((lean_object*)(l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_settle___closed__0));
v___x_374_ = l_instBEqOption_beq___at___00__private_Std_Async_Watchdog_0__Std_Async_Watchdog_settle_spec__0(v___x_372_, v___x_373_);
lean_dec(v___x_372_);
return v___x_374_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_settle___boxed(lean_object* v_wd_375_, lean_object* v_a_376_){
_start:
{
uint8_t v_res_377_; lean_object* v_r_378_; 
v_res_377_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_settle(v_wd_375_);
v_r_378_ = lean_box(v_res_377_);
return v_r_378_;
}
}
LEAN_EXPORT uint8_t l_Std_Async_Watchdog_disarm(lean_object* v_wd_379_){
_start:
{
lean_object* v___x_381_; lean_object* v_state_382_; lean_object* v___x_383_; uint8_t v_fst_385_; lean_object* v_snd_386_; uint8_t v_waiting_389_; lean_object* v_deadline_390_; uint8_t v_fired_391_; lean_object* v_scheduled_392_; lean_object* v_epoch_393_; uint8_t v___y_395_; uint8_t v___x_399_; 
v___x_381_ = lean_io_mono_ms_now();
v_state_382_ = lean_ctor_get(v_wd_379_, 1);
v___x_383_ = lean_st_ref_take(v_state_382_);
v_waiting_389_ = lean_ctor_get_uint8(v___x_383_, sizeof(void*)*3);
v_deadline_390_ = lean_ctor_get(v___x_383_, 0);
v_fired_391_ = lean_ctor_get_uint8(v___x_383_, sizeof(void*)*3 + 1);
v_scheduled_392_ = lean_ctor_get(v___x_383_, 1);
v_epoch_393_ = lean_ctor_get(v___x_383_, 2);
v___x_399_ = 1;
if (v_fired_391_ == 0)
{
lean_object* v___x_401_; uint8_t v_isShared_402_; uint8_t v_isSharedCheck_408_; 
lean_inc(v_epoch_393_);
lean_inc(v_scheduled_392_);
lean_inc(v_deadline_390_);
v_isSharedCheck_408_ = !lean_is_exclusive(v___x_383_);
if (v_isSharedCheck_408_ == 0)
{
lean_object* v_unused_409_; lean_object* v_unused_410_; lean_object* v_unused_411_; 
v_unused_409_ = lean_ctor_get(v___x_383_, 2);
lean_dec(v_unused_409_);
v_unused_410_ = lean_ctor_get(v___x_383_, 1);
lean_dec(v_unused_410_);
v_unused_411_ = lean_ctor_get(v___x_383_, 0);
lean_dec(v_unused_411_);
v___x_401_ = v___x_383_;
v_isShared_402_ = v_isSharedCheck_408_;
goto v_resetjp_400_;
}
else
{
lean_dec(v___x_383_);
v___x_401_ = lean_box(0);
v_isShared_402_ = v_isSharedCheck_408_;
goto v_resetjp_400_;
}
v_resetjp_400_:
{
if (v_waiting_389_ == 0)
{
lean_del_object(v___x_401_);
lean_dec(v___x_381_);
v___y_395_ = v_fired_391_;
goto v___jp_394_;
}
else
{
uint8_t v___x_403_; 
v___x_403_ = lean_nat_dec_le(v_deadline_390_, v___x_381_);
lean_dec(v___x_381_);
if (v___x_403_ == 0)
{
lean_del_object(v___x_401_);
v___y_395_ = v___x_403_;
goto v___jp_394_;
}
else
{
lean_object* v___x_404_; lean_object* v___x_406_; 
lean_dec(v_scheduled_392_);
v___x_404_ = lean_box(0);
if (v_isShared_402_ == 0)
{
lean_ctor_set(v___x_401_, 1, v___x_404_);
v___x_406_ = v___x_401_;
goto v_reusejp_405_;
}
else
{
lean_object* v_reuseFailAlloc_407_; 
v_reuseFailAlloc_407_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_407_, 0, v_deadline_390_);
lean_ctor_set(v_reuseFailAlloc_407_, 1, v___x_404_);
lean_ctor_set(v_reuseFailAlloc_407_, 2, v_epoch_393_);
v___x_406_ = v_reuseFailAlloc_407_;
goto v_reusejp_405_;
}
v_reusejp_405_:
{
lean_ctor_set_uint8(v___x_406_, sizeof(void*)*3, v_fired_391_);
lean_ctor_set_uint8(v___x_406_, sizeof(void*)*3 + 1, v___x_399_);
v_fst_385_ = v___x_399_;
v_snd_386_ = v___x_406_;
goto v___jp_384_;
}
}
}
}
}
else
{
lean_dec(v___x_381_);
v_fst_385_ = v___x_399_;
v_snd_386_ = v___x_383_;
goto v___jp_384_;
}
v___jp_384_:
{
lean_object* v___x_387_; 
v___x_387_ = lean_st_ref_put(v_state_382_, v_snd_386_);
if (v_fst_385_ == 0)
{
lean_dec_ref(v_wd_379_);
return v_fst_385_;
}
else
{
uint8_t v___x_388_; 
v___x_388_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_settle(v_wd_379_);
return v___x_388_;
}
}
v___jp_394_:
{
lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; 
v___x_396_ = lean_unsigned_to_nat(1u);
v___x_397_ = lean_nat_add(v_epoch_393_, v___x_396_);
lean_dec(v_epoch_393_);
v___x_398_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v___x_398_, 0, v_deadline_390_);
lean_ctor_set(v___x_398_, 1, v_scheduled_392_);
lean_ctor_set(v___x_398_, 2, v___x_397_);
lean_ctor_set_uint8(v___x_398_, sizeof(void*)*3, v___y_395_);
lean_ctor_set_uint8(v___x_398_, sizeof(void*)*3 + 1, v_fired_391_);
v_fst_385_ = v___y_395_;
v_snd_386_ = v___x_398_;
goto v___jp_384_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_disarm___boxed(lean_object* v_wd_412_, lean_object* v_a_413_){
_start:
{
uint8_t v_res_414_; lean_object* v_r_415_; 
v_res_414_ = l_Std_Async_Watchdog_disarm(v_wd_412_);
v_r_415_ = lean_box(v_res_414_);
return v_r_415_;
}
}
LEAN_EXPORT uint8_t l_Std_Async_Watchdog_hasFired(lean_object* v_wd_416_){
_start:
{
lean_object* v_state_418_; lean_object* v___x_419_; uint8_t v_fired_420_; 
v_state_418_ = lean_ctor_get(v_wd_416_, 1);
v___x_419_ = lean_st_ref_get(v_state_418_);
v_fired_420_ = lean_ctor_get_uint8(v___x_419_, sizeof(void*)*3 + 1);
lean_dec(v___x_419_);
if (v_fired_420_ == 0)
{
lean_dec_ref(v_wd_416_);
return v_fired_420_;
}
else
{
uint8_t v___x_421_; 
v___x_421_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_settle(v_wd_416_);
return v___x_421_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_hasFired___boxed(lean_object* v_wd_422_, lean_object* v_a_423_){
_start:
{
uint8_t v_res_424_; lean_object* v_r_425_; 
v_res_424_ = l_Std_Async_Watchdog_hasFired(v_wd_422_);
v_r_425_ = lean_box(v_res_424_);
return v_r_425_;
}
}
lean_object* runtime_initialize_Std_Time(uint8_t builtin);
lean_object* runtime_initialize_Std_Internal_UV_Timer(uint8_t builtin);
lean_object* runtime_initialize_Std_Sync_CancellationContext(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Async_Watchdog(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Time(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Internal_UV_Timer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Sync_CancellationContext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Async_Watchdog(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Time(uint8_t builtin);
lean_object* initialize_Std_Internal_UV_Timer(uint8_t builtin);
lean_object* initialize_Std_Sync_CancellationContext(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Async_Watchdog(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Time(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Internal_UV_Timer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Sync_CancellationContext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Async_Watchdog(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Async_Watchdog(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Async_Watchdog(builtin);
}
#ifdef __cplusplus
}
#endif
