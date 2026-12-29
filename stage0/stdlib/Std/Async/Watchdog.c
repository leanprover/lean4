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
lean_object* l_Std_CancellationToken_wait(lean_object*);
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
lean_object* l_Std_Internal_UV_Timer_next(lean_object*);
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
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_new(lean_object*);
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
lean_object* v_ctx_135_; lean_object* v_state_136_; lean_object* v_wake_137_; lean_object* v_timer_138_; lean_object* v_a_140_; lean_object* v___f_145_; lean_object* v___y_147_; uint8_t v___y_148_; lean_object* v___x_188_; lean_object* v___x_189_; 
v_ctx_135_ = lean_ctor_get(v_wd_133_, 0);
v_state_136_ = lean_ctor_get(v_wd_133_, 1);
v_wake_137_ = lean_ctor_get(v_wd_133_, 2);
v_timer_138_ = lean_ctor_get(v_wd_133_, 3);
lean_inc_ref(v_wd_133_);
v___f_145_ = lean_alloc_closure((void*)(l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_round___lam__0___boxed), 3, 1);
lean_closure_set(v___f_145_, 0, v_wd_133_);
v___x_188_ = lean_box(0);
v___x_189_ = lean_st_ref_swap(v_timer_138_, v___x_188_);
if (lean_obj_tag(v___x_189_) == 1)
{
lean_object* v_val_190_; lean_object* v___x_191_; 
v_val_190_ = lean_ctor_get(v___x_189_, 0);
lean_inc(v_val_190_);
lean_dec_ref_known(v___x_189_, 1);
v___x_191_ = lean_uv_timer_stop(v_val_190_);
lean_dec(v_val_190_);
lean_dec_ref(v___x_191_);
goto v___jp_152_;
}
else
{
lean_dec(v___x_189_);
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
lean_object* v_a_171_; lean_object* v___x_172_; 
v_a_171_ = lean_ctor_get(v___x_170_, 0);
lean_inc(v_a_171_);
lean_dec_ref_known(v___x_170_, 1);
v___x_172_ = l_Std_Internal_UV_Timer_next(v_a_171_);
if (lean_ptr_tag(v___x_172_) == 0)
{
lean_object* v_a_173_; lean_object* v___x_175_; uint8_t v_isShared_176_; uint8_t v_isSharedCheck_184_; 
lean_inc(v_timer_138_);
lean_dec_ref(v_wd_133_);
v_a_173_ = lean_ctor_get(v___x_172_, 0);
v_isSharedCheck_184_ = !lean_is_exclusive(v___x_172_);
if (v_isSharedCheck_184_ == 0)
{
v___x_175_ = v___x_172_;
v_isShared_176_ = v_isSharedCheck_184_;
goto v_resetjp_174_;
}
else
{
lean_inc(v_a_173_);
lean_dec(v___x_172_);
v___x_175_ = lean_box(0);
v_isShared_176_ = v_isSharedCheck_184_;
goto v_resetjp_174_;
}
v_resetjp_174_:
{
lean_object* v___x_178_; 
if (v_isShared_176_ == 0)
{
lean_ctor_set_tag(v___x_175_, 1);
lean_ctor_set(v___x_175_, 0, v_a_171_);
v___x_178_ = v___x_175_;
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
v___x_180_ = lean_io_promise_result_opt(v_a_173_);
lean_dec(v_a_173_);
v___x_181_ = lean_unsigned_to_nat(0u);
v___x_182_ = l_BaseIO_chainTask___redArg(v___x_180_, v___f_154_, v___x_181_, v___x_158_);
v___y_147_ = v___x_153_;
v___y_148_ = v___x_157_;
goto v___jp_146_;
}
}
}
else
{
lean_object* v_a_185_; 
lean_dec(v_a_171_);
lean_dec_ref(v___f_154_);
lean_dec(v___x_153_);
lean_dec_ref(v___f_145_);
v_a_185_ = lean_ctor_get(v___x_172_, 0);
lean_inc(v_a_185_);
lean_dec_ref_known(v___x_172_, 1);
v_a_140_ = v_a_185_;
goto v___jp_139_;
}
}
else
{
lean_object* v_a_186_; 
lean_dec_ref(v___f_154_);
lean_dec(v___x_153_);
lean_dec_ref(v___f_145_);
v_a_186_ = lean_ctor_get(v___x_170_, 0);
lean_inc(v_a_186_);
lean_dec_ref_known(v___x_170_, 1);
v_a_140_ = v_a_186_;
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
lean_object* v___x_187_; 
lean_dec_ref(v___f_154_);
lean_dec(v___x_153_);
lean_dec_ref(v___f_145_);
lean_dec_ref(v_wd_133_);
v___x_187_ = lean_box(0);
return v___x_187_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_round___lam__0(lean_object* v_wd_192_, lean_object* v_x_193_){
_start:
{
lean_object* v___x_195_; 
v___x_195_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_round(v_wd_192_);
return v___x_195_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_round___boxed(lean_object* v_wd_196_, lean_object* v_a_197_){
_start:
{
lean_object* v_res_198_; 
v_res_198_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_round(v_wd_196_);
return v_res_198_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_new___lam__0(lean_object* v_val_199_, lean_object* v_x_200_){
_start:
{
lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; 
v___x_202_ = lean_st_ref_get(v_val_199_);
v___x_203_ = lean_box(0);
v___x_204_ = lean_io_promise_resolve(v___x_203_, v___x_202_);
lean_dec(v___x_202_);
return v___x_204_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_new___lam__0___boxed(lean_object* v_val_205_, lean_object* v_x_206_, lean_object* v___y_207_){
_start:
{
lean_object* v_res_208_; 
v_res_208_ = l_Std_Async_Watchdog_new___lam__0(v_val_205_, v_x_206_);
lean_dec_ref(v_x_206_);
lean_dec(v_val_205_);
return v_res_208_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_new(lean_object* v_ctx_213_){
_start:
{
lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___f_221_; lean_object* v___x_222_; lean_object* v_token_223_; lean_object* v___x_224_; lean_object* v___x_225_; 
v___x_215_ = lean_unsigned_to_nat(0u);
v___x_216_ = lean_box(0);
v___x_217_ = ((lean_object*)(l_Std_Async_Watchdog_new___closed__0));
v___x_218_ = lean_st_mk_ref(v___x_217_);
v___x_219_ = lean_io_promise_new();
v___x_220_ = lean_st_mk_ref(v___x_219_);
lean_inc(v___x_220_);
v___f_221_ = lean_alloc_closure((void*)(l_Std_Async_Watchdog_new___lam__0___boxed), 3, 1);
lean_closure_set(v___f_221_, 0, v___x_220_);
v___x_222_ = lean_st_mk_ref(v___x_216_);
v_token_223_ = lean_ctor_get(v_ctx_213_, 1);
lean_inc_ref(v_token_223_);
v___x_224_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_224_, 0, v_ctx_213_);
lean_ctor_set(v___x_224_, 1, v___x_218_);
lean_ctor_set(v___x_224_, 2, v___x_220_);
lean_ctor_set(v___x_224_, 3, v___x_222_);
v___x_225_ = l_Std_CancellationToken_wait(v_token_223_);
if (lean_ptr_tag(v___x_225_) == 0)
{
lean_object* v_a_226_; lean_object* v___x_228_; uint8_t v_isShared_229_; uint8_t v_isSharedCheck_236_; 
v_a_226_ = lean_ctor_get(v___x_225_, 0);
v_isSharedCheck_236_ = !lean_is_exclusive(v___x_225_);
if (v_isSharedCheck_236_ == 0)
{
v___x_228_ = v___x_225_;
v_isShared_229_ = v_isSharedCheck_236_;
goto v_resetjp_227_;
}
else
{
lean_inc(v_a_226_);
lean_dec(v___x_225_);
v___x_228_ = lean_box(0);
v_isShared_229_ = v_isSharedCheck_236_;
goto v_resetjp_227_;
}
v_resetjp_227_:
{
uint8_t v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_234_; 
v___x_230_ = 1;
v___x_231_ = l_BaseIO_chainTask___redArg(v_a_226_, v___f_221_, v___x_215_, v___x_230_);
lean_inc_ref(v___x_224_);
v___x_232_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_round(v___x_224_);
if (v_isShared_229_ == 0)
{
lean_ctor_set(v___x_228_, 0, v___x_224_);
v___x_234_ = v___x_228_;
goto v_reusejp_233_;
}
else
{
lean_object* v_reuseFailAlloc_235_; 
v_reuseFailAlloc_235_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_235_, 0, v___x_224_);
v___x_234_ = v_reuseFailAlloc_235_;
goto v_reusejp_233_;
}
v_reusejp_233_:
{
return v___x_234_;
}
}
}
else
{
lean_object* v_a_237_; lean_object* v___x_239_; uint8_t v_isShared_240_; uint8_t v_isSharedCheck_244_; 
lean_dec_ref_known(v___x_224_, 4);
lean_dec_ref(v___f_221_);
v_a_237_ = lean_ctor_get(v___x_225_, 0);
v_isSharedCheck_244_ = !lean_is_exclusive(v___x_225_);
if (v_isSharedCheck_244_ == 0)
{
v___x_239_ = v___x_225_;
v_isShared_240_ = v_isSharedCheck_244_;
goto v_resetjp_238_;
}
else
{
lean_inc(v_a_237_);
lean_dec(v___x_225_);
v___x_239_ = lean_box(0);
v_isShared_240_ = v_isSharedCheck_244_;
goto v_resetjp_238_;
}
v_resetjp_238_:
{
lean_object* v___x_242_; 
if (v_isShared_240_ == 0)
{
v___x_242_ = v___x_239_;
goto v_reusejp_241_;
}
else
{
lean_object* v_reuseFailAlloc_243_; 
v_reuseFailAlloc_243_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_243_, 0, v_a_237_);
v___x_242_ = v_reuseFailAlloc_243_;
goto v_reusejp_241_;
}
v_reusejp_241_:
{
return v___x_242_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_new___boxed(lean_object* v_ctx_245_, lean_object* v_a_246_){
_start:
{
lean_object* v_res_247_; 
v_res_247_ = l_Std_Async_Watchdog_new(v_ctx_245_);
return v_res_247_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_armUntilIf(lean_object* v_wd_248_, lean_object* v_epoch_249_, lean_object* v_deadline_250_){
_start:
{
lean_object* v_state_252_; lean_object* v_wake_253_; lean_object* v___x_254_; uint8_t v_fst_256_; lean_object* v_snd_257_; uint8_t v_fired_265_; lean_object* v_scheduled_266_; lean_object* v_epoch_267_; uint8_t v___y_269_; uint8_t v___y_270_; 
v_state_252_ = lean_ctor_get(v_wd_248_, 1);
v_wake_253_ = lean_ctor_get(v_wd_248_, 2);
v___x_254_ = lean_st_ref_take(v_state_252_);
v_fired_265_ = lean_ctor_get_uint8(v___x_254_, sizeof(void*)*3 + 1);
v_scheduled_266_ = lean_ctor_get(v___x_254_, 1);
v_epoch_267_ = lean_ctor_get(v___x_254_, 2);
if (v_fired_265_ == 0)
{
if (!lean_is_scalar(v_epoch_249_))
{
lean_object* v_val_278_; uint8_t v___x_279_; 
v_val_278_ = lean_ctor_get(v_epoch_249_, 0);
v___x_279_ = lean_nat_dec_eq(v_val_278_, v_epoch_267_);
if (v___x_279_ == 0)
{
lean_dec(v_deadline_250_);
goto v___jp_263_;
}
else
{
lean_inc(v_epoch_267_);
lean_inc(v_scheduled_266_);
lean_dec(v___x_254_);
goto v___jp_274_;
}
}
else
{
lean_inc(v_epoch_267_);
lean_inc(v_scheduled_266_);
lean_dec(v___x_254_);
goto v___jp_274_;
}
}
else
{
lean_dec(v_deadline_250_);
goto v___jp_263_;
}
v___jp_255_:
{
lean_object* v___x_258_; 
v___x_258_ = lean_st_ref_put(v_state_252_, v_snd_257_);
if (v_fst_256_ == 0)
{
lean_object* v___x_259_; 
v___x_259_ = lean_box(0);
return v___x_259_;
}
else
{
lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; 
v___x_260_ = lean_st_ref_get(v_wake_253_);
v___x_261_ = lean_box(0);
v___x_262_ = lean_io_promise_resolve(v___x_261_, v___x_260_);
lean_dec(v___x_260_);
return v___x_262_;
}
}
v___jp_263_:
{
uint8_t v___x_264_; 
v___x_264_ = 0;
v_fst_256_ = v___x_264_;
v_snd_257_ = v___x_254_;
goto v___jp_255_;
}
v___jp_268_:
{
lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; 
v___x_271_ = lean_unsigned_to_nat(1u);
v___x_272_ = lean_nat_add(v_epoch_267_, v___x_271_);
lean_dec(v_epoch_267_);
v___x_273_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v___x_273_, 0, v_deadline_250_);
lean_ctor_set(v___x_273_, 1, v_scheduled_266_);
lean_ctor_set(v___x_273_, 2, v___x_272_);
lean_ctor_set_uint8(v___x_273_, sizeof(void*)*3, v___y_269_);
lean_ctor_set_uint8(v___x_273_, sizeof(void*)*3 + 1, v_fired_265_);
v_fst_256_ = v___y_270_;
v_snd_257_ = v___x_273_;
goto v___jp_255_;
}
v___jp_274_:
{
uint8_t v___x_275_; 
v___x_275_ = 1;
if (!lean_is_scalar(v_scheduled_266_))
{
lean_object* v_val_276_; uint8_t v___x_277_; 
v_val_276_ = lean_ctor_get(v_scheduled_266_, 0);
v___x_277_ = lean_nat_dec_lt(v_deadline_250_, v_val_276_);
v___y_269_ = v___x_275_;
v___y_270_ = v___x_277_;
goto v___jp_268_;
}
else
{
v___y_269_ = v___x_275_;
v___y_270_ = v___x_275_;
goto v___jp_268_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_armUntilIf___boxed(lean_object* v_wd_280_, lean_object* v_epoch_281_, lean_object* v_deadline_282_, lean_object* v_a_283_){
_start:
{
lean_object* v_res_284_; 
v_res_284_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_armUntilIf(v_wd_280_, v_epoch_281_, v_deadline_282_);
lean_dec(v_epoch_281_);
lean_dec_ref(v_wd_280_);
return v_res_284_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_armUntil(lean_object* v_wd_285_, lean_object* v_deadline_286_){
_start:
{
lean_object* v___x_288_; lean_object* v___x_289_; 
v___x_288_ = lean_box(0);
v___x_289_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_armUntilIf(v_wd_285_, v___x_288_, v_deadline_286_);
return v___x_289_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_armUntil___boxed(lean_object* v_wd_290_, lean_object* v_deadline_291_, lean_object* v_a_292_){
_start:
{
lean_object* v_res_293_; 
v_res_293_ = l_Std_Async_Watchdog_armUntil(v_wd_290_, v_deadline_291_);
lean_dec_ref(v_wd_290_);
return v_res_293_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_armAfter___redArg___lam__0(lean_object* v_fst_294_, lean_object* v_timeout_295_, lean_object* v_wd_296_, lean_object* v_x_297_){
_start:
{
lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; 
v___x_299_ = lean_io_mono_ms_now();
v___x_300_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_300_, 0, v_fst_294_);
v___x_301_ = l_Int_toNat(v_timeout_295_);
v___x_302_ = lean_nat_add(v___x_299_, v___x_301_);
lean_dec(v___x_301_);
lean_dec(v___x_299_);
v___x_303_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_armUntilIf(v_wd_296_, v___x_300_, v___x_302_);
lean_dec_ref_known(v___x_300_, 1);
return v___x_303_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_armAfter___redArg___lam__0___boxed(lean_object* v_fst_304_, lean_object* v_timeout_305_, lean_object* v_wd_306_, lean_object* v_x_307_, lean_object* v___y_308_){
_start:
{
lean_object* v_res_309_; 
v_res_309_ = l_Std_Async_Watchdog_armAfter___redArg___lam__0(v_fst_304_, v_timeout_305_, v_wd_306_, v_x_307_);
lean_dec(v_x_307_);
lean_dec_ref(v_wd_306_);
lean_dec(v_timeout_305_);
return v_res_309_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_armAfter___redArg(lean_object* v_wd_310_, lean_object* v_task_311_, lean_object* v_timeout_312_){
_start:
{
lean_object* v_state_314_; lean_object* v___x_315_; lean_object* v_fst_317_; lean_object* v_snd_318_; uint8_t v_fired_324_; 
v_state_314_ = lean_ctor_get(v_wd_310_, 1);
lean_inc(v_state_314_);
v___x_315_ = lean_st_ref_take(v_state_314_);
v_fired_324_ = lean_ctor_get_uint8(v___x_315_, sizeof(void*)*3 + 1);
if (v_fired_324_ == 0)
{
lean_object* v_deadline_325_; lean_object* v_scheduled_326_; lean_object* v_epoch_327_; lean_object* v___x_329_; uint8_t v_isShared_330_; uint8_t v_isSharedCheck_336_; 
v_deadline_325_ = lean_ctor_get(v___x_315_, 0);
v_scheduled_326_ = lean_ctor_get(v___x_315_, 1);
v_epoch_327_ = lean_ctor_get(v___x_315_, 2);
v_isSharedCheck_336_ = !lean_is_exclusive(v___x_315_);
if (v_isSharedCheck_336_ == 0)
{
v___x_329_ = v___x_315_;
v_isShared_330_ = v_isSharedCheck_336_;
goto v_resetjp_328_;
}
else
{
lean_inc(v_epoch_327_);
lean_inc(v_scheduled_326_);
lean_inc(v_deadline_325_);
lean_dec(v___x_315_);
v___x_329_ = lean_box(0);
v_isShared_330_ = v_isSharedCheck_336_;
goto v_resetjp_328_;
}
v_resetjp_328_:
{
lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_334_; 
v___x_331_ = lean_unsigned_to_nat(1u);
v___x_332_ = lean_nat_add(v_epoch_327_, v___x_331_);
lean_dec(v_epoch_327_);
lean_inc(v___x_332_);
if (v_isShared_330_ == 0)
{
lean_ctor_set(v___x_329_, 2, v___x_332_);
v___x_334_ = v___x_329_;
goto v_reusejp_333_;
}
else
{
lean_object* v_reuseFailAlloc_335_; 
v_reuseFailAlloc_335_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_335_, 0, v_deadline_325_);
lean_ctor_set(v_reuseFailAlloc_335_, 1, v_scheduled_326_);
lean_ctor_set(v_reuseFailAlloc_335_, 2, v___x_332_);
lean_ctor_set_uint8(v_reuseFailAlloc_335_, sizeof(void*)*3 + 1, v_fired_324_);
v___x_334_ = v_reuseFailAlloc_335_;
goto v_reusejp_333_;
}
v_reusejp_333_:
{
lean_ctor_set_uint8(v___x_334_, sizeof(void*)*3, v_fired_324_);
v_fst_317_ = v___x_332_;
v_snd_318_ = v___x_334_;
goto v___jp_316_;
}
}
}
else
{
lean_object* v_epoch_337_; 
v_epoch_337_ = lean_ctor_get(v___x_315_, 2);
lean_inc(v_epoch_337_);
v_fst_317_ = v_epoch_337_;
v_snd_318_ = v___x_315_;
goto v___jp_316_;
}
v___jp_316_:
{
lean_object* v___f_319_; lean_object* v___x_320_; lean_object* v___x_321_; uint8_t v___x_322_; lean_object* v___x_323_; 
v___f_319_ = lean_alloc_closure((void*)(l_Std_Async_Watchdog_armAfter___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_319_, 0, v_fst_317_);
lean_closure_set(v___f_319_, 1, v_timeout_312_);
lean_closure_set(v___f_319_, 2, v_wd_310_);
v___x_320_ = lean_st_ref_put(v_state_314_, v_snd_318_);
lean_dec(v_state_314_);
v___x_321_ = lean_unsigned_to_nat(0u);
v___x_322_ = 1;
v___x_323_ = l_BaseIO_chainTask___redArg(v_task_311_, v___f_319_, v___x_321_, v___x_322_);
return v___x_323_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_armAfter___redArg___boxed(lean_object* v_wd_338_, lean_object* v_task_339_, lean_object* v_timeout_340_, lean_object* v_a_341_){
_start:
{
lean_object* v_res_342_; 
v_res_342_ = l_Std_Async_Watchdog_armAfter___redArg(v_wd_338_, v_task_339_, v_timeout_340_);
return v_res_342_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_armAfter(lean_object* v_00_u03b1_343_, lean_object* v_wd_344_, lean_object* v_task_345_, lean_object* v_timeout_346_){
_start:
{
lean_object* v___x_348_; 
v___x_348_ = l_Std_Async_Watchdog_armAfter___redArg(v_wd_344_, v_task_345_, v_timeout_346_);
return v___x_348_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_armAfter___boxed(lean_object* v_00_u03b1_349_, lean_object* v_wd_350_, lean_object* v_task_351_, lean_object* v_timeout_352_, lean_object* v_a_353_){
_start:
{
lean_object* v_res_354_; 
v_res_354_ = l_Std_Async_Watchdog_armAfter(v_00_u03b1_349_, v_wd_350_, v_task_351_, v_timeout_352_);
return v_res_354_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_arm(lean_object* v_wd_355_, lean_object* v_timeout_356_){
_start:
{
lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; 
v___x_358_ = lean_io_mono_ms_now();
v___x_359_ = l_Int_toNat(v_timeout_356_);
v___x_360_ = lean_nat_add(v___x_358_, v___x_359_);
lean_dec(v___x_359_);
lean_dec(v___x_358_);
v___x_361_ = l_Std_Async_Watchdog_armUntil(v_wd_355_, v___x_360_);
return v___x_361_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_arm___boxed(lean_object* v_wd_362_, lean_object* v_timeout_363_, lean_object* v_a_364_){
_start:
{
lean_object* v_res_365_; 
v_res_365_ = l_Std_Async_Watchdog_arm(v_wd_362_, v_timeout_363_);
lean_dec(v_timeout_363_);
lean_dec_ref(v_wd_362_);
return v_res_365_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Std_Async_Watchdog_0__Std_Async_Watchdog_settle_spec__0(lean_object* v_x_366_, lean_object* v_x_367_){
_start:
{
if (!lean_is_scalar(v_x_366_))
{
if (!lean_is_scalar(v_x_367_))
{
lean_object* v_val_371_; lean_object* v_val_372_; uint8_t v___x_373_; 
v_val_371_ = lean_ctor_get(v_x_366_, 0);
v_val_372_ = lean_ctor_get(v_x_367_, 0);
v___x_373_ = l_Std_instBEqCancellationReason_beq(v_val_371_, v_val_372_);
return v___x_373_;
}
else
{
uint8_t v___x_370_; 
v___x_370_ = 0;
return v___x_370_;
}
}
else
{
if (!lean_is_scalar(v_x_367_))
{
uint8_t v___x_369_; 
v___x_369_ = 0;
return v___x_369_;
}
else
{
uint8_t v___x_368_; 
v___x_368_ = 1;
return v___x_368_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Std_Async_Watchdog_0__Std_Async_Watchdog_settle_spec__0___boxed(lean_object* v_x_374_, lean_object* v_x_375_){
_start:
{
uint8_t v_res_376_; lean_object* v_r_377_; 
v_res_376_ = l_instBEqOption_beq___at___00__private_Std_Async_Watchdog_0__Std_Async_Watchdog_settle_spec__0(v_x_374_, v_x_375_);
lean_dec(v_x_375_);
lean_dec(v_x_374_);
v_r_377_ = lean_box(v_res_376_);
return v_r_377_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_settle(lean_object* v_wd_380_){
_start:
{
lean_object* v_ctx_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v_token_385_; lean_object* v___x_386_; lean_object* v___x_387_; uint8_t v___x_388_; 
v_ctx_382_ = lean_ctor_get(v_wd_380_, 0);
lean_inc_ref_n(v_ctx_382_, 2);
lean_dec_ref(v_wd_380_);
v___x_383_ = lean_box(0);
v___x_384_ = l_Std_CancellationContext_cancel(v_ctx_382_, v___x_383_);
v_token_385_ = lean_ctor_get(v_ctx_382_, 1);
lean_inc_ref(v_token_385_);
lean_dec_ref(v_ctx_382_);
v___x_386_ = l_Std_CancellationToken_getCancellationReason(v_token_385_);
v___x_387_ = ((lean_object*)(l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_settle___closed__0));
v___x_388_ = l_instBEqOption_beq___at___00__private_Std_Async_Watchdog_0__Std_Async_Watchdog_settle_spec__0(v___x_386_, v___x_387_);
lean_dec(v___x_386_);
return v___x_388_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_settle___boxed(lean_object* v_wd_389_, lean_object* v_a_390_){
_start:
{
uint8_t v_res_391_; lean_object* v_r_392_; 
v_res_391_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_settle(v_wd_389_);
v_r_392_ = lean_box(v_res_391_);
return v_r_392_;
}
}
LEAN_EXPORT uint8_t l_Std_Async_Watchdog_disarm(lean_object* v_wd_393_){
_start:
{
lean_object* v___x_395_; lean_object* v_state_396_; lean_object* v___x_397_; uint8_t v_fst_399_; lean_object* v_snd_400_; uint8_t v_waiting_403_; lean_object* v_deadline_404_; uint8_t v_fired_405_; lean_object* v_scheduled_406_; lean_object* v_epoch_407_; uint8_t v___y_409_; uint8_t v___x_413_; 
v___x_395_ = lean_io_mono_ms_now();
v_state_396_ = lean_ctor_get(v_wd_393_, 1);
v___x_397_ = lean_st_ref_take(v_state_396_);
v_waiting_403_ = lean_ctor_get_uint8(v___x_397_, sizeof(void*)*3);
v_deadline_404_ = lean_ctor_get(v___x_397_, 0);
v_fired_405_ = lean_ctor_get_uint8(v___x_397_, sizeof(void*)*3 + 1);
v_scheduled_406_ = lean_ctor_get(v___x_397_, 1);
v_epoch_407_ = lean_ctor_get(v___x_397_, 2);
v___x_413_ = 1;
if (v_fired_405_ == 0)
{
lean_object* v___x_415_; uint8_t v_isShared_416_; uint8_t v_isSharedCheck_422_; 
lean_inc(v_epoch_407_);
lean_inc(v_scheduled_406_);
lean_inc(v_deadline_404_);
v_isSharedCheck_422_ = !lean_is_exclusive(v___x_397_);
if (v_isSharedCheck_422_ == 0)
{
lean_object* v_unused_423_; lean_object* v_unused_424_; lean_object* v_unused_425_; 
v_unused_423_ = lean_ctor_get(v___x_397_, 2);
lean_dec(v_unused_423_);
v_unused_424_ = lean_ctor_get(v___x_397_, 1);
lean_dec(v_unused_424_);
v_unused_425_ = lean_ctor_get(v___x_397_, 0);
lean_dec(v_unused_425_);
v___x_415_ = v___x_397_;
v_isShared_416_ = v_isSharedCheck_422_;
goto v_resetjp_414_;
}
else
{
lean_dec(v___x_397_);
v___x_415_ = lean_box(0);
v_isShared_416_ = v_isSharedCheck_422_;
goto v_resetjp_414_;
}
v_resetjp_414_:
{
if (v_waiting_403_ == 0)
{
lean_del_object(v___x_415_);
lean_dec(v___x_395_);
v___y_409_ = v_fired_405_;
goto v___jp_408_;
}
else
{
uint8_t v___x_417_; 
v___x_417_ = lean_nat_dec_le(v_deadline_404_, v___x_395_);
lean_dec(v___x_395_);
if (v___x_417_ == 0)
{
lean_del_object(v___x_415_);
v___y_409_ = v___x_417_;
goto v___jp_408_;
}
else
{
lean_object* v___x_418_; lean_object* v___x_420_; 
lean_dec(v_scheduled_406_);
v___x_418_ = lean_box(0);
if (v_isShared_416_ == 0)
{
lean_ctor_set(v___x_415_, 1, v___x_418_);
v___x_420_ = v___x_415_;
goto v_reusejp_419_;
}
else
{
lean_object* v_reuseFailAlloc_421_; 
v_reuseFailAlloc_421_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v_reuseFailAlloc_421_, 0, v_deadline_404_);
lean_ctor_set(v_reuseFailAlloc_421_, 1, v___x_418_);
lean_ctor_set(v_reuseFailAlloc_421_, 2, v_epoch_407_);
v___x_420_ = v_reuseFailAlloc_421_;
goto v_reusejp_419_;
}
v_reusejp_419_:
{
lean_ctor_set_uint8(v___x_420_, sizeof(void*)*3, v_fired_405_);
lean_ctor_set_uint8(v___x_420_, sizeof(void*)*3 + 1, v___x_413_);
v_fst_399_ = v___x_413_;
v_snd_400_ = v___x_420_;
goto v___jp_398_;
}
}
}
}
}
else
{
lean_dec(v___x_395_);
v_fst_399_ = v___x_413_;
v_snd_400_ = v___x_397_;
goto v___jp_398_;
}
v___jp_398_:
{
lean_object* v___x_401_; 
v___x_401_ = lean_st_ref_put(v_state_396_, v_snd_400_);
if (v_fst_399_ == 0)
{
lean_dec_ref(v_wd_393_);
return v_fst_399_;
}
else
{
uint8_t v___x_402_; 
v___x_402_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_settle(v_wd_393_);
return v___x_402_;
}
}
v___jp_408_:
{
lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; 
v___x_410_ = lean_unsigned_to_nat(1u);
v___x_411_ = lean_nat_add(v_epoch_407_, v___x_410_);
lean_dec(v_epoch_407_);
v___x_412_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v___x_412_, 0, v_deadline_404_);
lean_ctor_set(v___x_412_, 1, v_scheduled_406_);
lean_ctor_set(v___x_412_, 2, v___x_411_);
lean_ctor_set_uint8(v___x_412_, sizeof(void*)*3, v___y_409_);
lean_ctor_set_uint8(v___x_412_, sizeof(void*)*3 + 1, v_fired_405_);
v_fst_399_ = v___y_409_;
v_snd_400_ = v___x_412_;
goto v___jp_398_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_disarm___boxed(lean_object* v_wd_426_, lean_object* v_a_427_){
_start:
{
uint8_t v_res_428_; lean_object* v_r_429_; 
v_res_428_ = l_Std_Async_Watchdog_disarm(v_wd_426_);
v_r_429_ = lean_box(v_res_428_);
return v_r_429_;
}
}
LEAN_EXPORT uint8_t l_Std_Async_Watchdog_hasFired(lean_object* v_wd_430_){
_start:
{
lean_object* v_state_432_; lean_object* v___x_433_; uint8_t v_fired_434_; 
v_state_432_ = lean_ctor_get(v_wd_430_, 1);
v___x_433_ = lean_st_ref_get(v_state_432_);
v_fired_434_ = lean_ctor_get_uint8(v___x_433_, sizeof(void*)*3 + 1);
lean_dec(v___x_433_);
if (v_fired_434_ == 0)
{
lean_dec_ref(v_wd_430_);
return v_fired_434_;
}
else
{
uint8_t v___x_435_; 
v___x_435_ = l___private_Std_Async_Watchdog_0__Std_Async_Watchdog_settle(v_wd_430_);
return v___x_435_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Watchdog_hasFired___boxed(lean_object* v_wd_436_, lean_object* v_a_437_){
_start:
{
uint8_t v_res_438_; lean_object* v_r_439_; 
v_res_438_ = l_Std_Async_Watchdog_hasFired(v_wd_436_);
v_r_439_ = lean_box(v_res_438_);
return v_r_439_;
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
