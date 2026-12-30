// Lean compiler output
// Module: Lean.Elab.Task
// Imports: public import Lean.Elab.Tactic.Basic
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
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_Elab_Term_TermElabM_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_IO_CancelToken_new();
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Core_wrapAsync___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_as_task(lean_object*, lean_object*);
lean_object* l_IO_CancelToken_set___boxed(lean_object*, lean_object*);
lean_object* lean_task_map(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_IO_CancelToken_onSet(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_asTask___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_asTask___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_asTask___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_asTask___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_asTask___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_asTask___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Core_CoreM_asTask___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_CoreM_asTask___redArg___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Core_CoreM_asTask___redArg___closed__0 = (const lean_object*)&l_Lean_Core_CoreM_asTask___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_asTask___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_asTask___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_asTask(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_asTask___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_asTask_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_asTask_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_asTask_x27(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_asTask_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_asTask___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_asTask___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_asTask___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_asTask___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_MetaM_asTask___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_MetaM_asTask___redArg___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_MetaM_asTask___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_MetaM_asTask___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_asTask___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_asTask___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_asTask(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_asTask___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_asTask_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_asTask_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_asTask_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_asTask_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_asTask___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_asTask___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Term_TermElabM_asTask___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Term_TermElabM_asTask___redArg___lam__0___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Term_TermElabM_asTask___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Term_TermElabM_asTask___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_asTask___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_asTask___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_asTask(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_asTask___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_asTask_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_asTask_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_asTask_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_asTask_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_asTask___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_asTask___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_asTask___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_asTask___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_TacticM_asTask___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_TacticM_asTask___redArg___lam__0___boxed, .m_arity = 10, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_TacticM_asTask___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_TacticM_asTask___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_asTask___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_asTask___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_asTask(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_asTask___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_asTask_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_asTask_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_asTask_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_asTask_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_asTask___redArg___lam__0(lean_object* v_result_1_, lean_object* v___y_2_, lean_object* v___y_3_){
_start:
{
if (lean_ptr_tag(v_result_1_) == 0)
{
lean_object* v_a_5_; uint8_t v_tag_6_; 
v_a_5_ = lean_ctor_get(v_result_1_, 0);
lean_inc(v_a_5_);
lean_dec_ref_known(v_result_1_, 1);
v_tag_6_ = 1;
struct lean_results_1 _res = {v_a_5_, v_tag_6_};
return _res;
}
else
{
lean_object* v_a_7_; lean_object* v_fst_8_; lean_object* v_snd_9_; lean_object* v___x_10_; uint8_t v_tag_11_; 
v_a_7_ = lean_ctor_get(v_result_1_, 0);
lean_inc(v_a_7_);
lean_dec_ref_known(v_result_1_, 1);
v_fst_8_ = lean_ctor_get(v_a_7_, 0);
lean_inc(v_fst_8_);
v_snd_9_ = lean_ctor_get(v_a_7_, 1);
lean_inc(v_snd_9_);
lean_dec(v_a_7_);
v___x_10_ = lean_st_ref_swap(v___y_3_, v_snd_9_);
lean_dec(v___x_10_);
v_tag_11_ = 0;
struct lean_results_1 _res = {v_fst_8_, v_tag_11_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_asTask___redArg___lam__0___boxed(lean_object* v_result_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_){
_start:
{
lean_object* v_res_16_; 
{
struct lean_results_1 _res = l_Lean_Core_CoreM_asTask___redArg___lam__0(v_result_12_, v___y_13_, v___y_14_);
v_res_16_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_16_, 0, _res.v0);
}
lean_dec(v___y_14_);
lean_dec_ref(v___y_13_);
return v_res_16_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_asTask___redArg___lam__1(lean_object* v_t_17_, lean_object* v_x_18_, lean_object* v___y_19_, lean_object* v___y_20_){
_start:
{
lean_object* v___x_22_; 
lean_inc(v___y_20_);
lean_inc_ref(v___y_19_);
v___x_22_ = lean_apply_3(v_t_17_, v___y_19_, v___y_20_, lean_box(0));
if (lean_ptr_tag(v___x_22_) == 0)
{
lean_object* v_a_23_; lean_object* v___x_24_; lean_object* v___x_25_; uint8_t v_tag_26_; 
v_a_23_ = lean_ctor_get(v___x_22_, 0);
lean_inc(v_a_23_);
lean_dec_ref_known(v___x_22_, 1);
v___x_24_ = lean_st_ref_get(v___y_20_);
v___x_25_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_25_, 0, v_a_23_);
lean_ctor_set(v___x_25_, 1, v___x_24_);
v_tag_26_ = 0;
struct lean_results_1 _res = {v___x_25_, v_tag_26_};
return _res;
}
else
{
lean_object* v_a_27_; uint8_t v_tag_28_; 
v_a_27_ = lean_ctor_get(v___x_22_, 0);
lean_inc(v_a_27_);
lean_dec_ref_known(v___x_22_, 1);
v_tag_28_ = 1;
struct lean_results_1 _res = {v_a_27_, v_tag_28_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_asTask___redArg___lam__1___boxed(lean_object* v_t_29_, lean_object* v_x_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_){
_start:
{
lean_object* v_res_34_; 
{
struct lean_results_1 _res = l_Lean_Core_CoreM_asTask___redArg___lam__1(v_t_29_, v_x_30_, v___y_31_, v___y_32_);
v_res_34_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_34_, 0, _res.v0);
}
lean_dec(v___y_32_);
lean_dec_ref(v___y_31_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_asTask___redArg___lam__2(lean_object* v_a_35_, lean_object* v___x_36_){
_start:
{
lean_object* v___x_38_; 
v___x_38_ = lean_apply_2(v_a_35_, v___x_36_, lean_box(0));
if (lean_ptr_tag(v___x_38_) == 0)
{
lean_object* v_a_39_; lean_object* v___x_41_; uint8_t v_isShared_42_; uint8_t v_isSharedCheck_46_; 
v_a_39_ = lean_ctor_get(v___x_38_, 0);
v_isSharedCheck_46_ = !lean_is_exclusive(v___x_38_);
if (v_isSharedCheck_46_ == 0)
{
v___x_41_ = v___x_38_;
v_isShared_42_ = v_isSharedCheck_46_;
goto v_resetjp_40_;
}
else
{
lean_inc(v_a_39_);
lean_dec(v___x_38_);
v___x_41_ = lean_box(0);
v_isShared_42_ = v_isSharedCheck_46_;
goto v_resetjp_40_;
}
v_resetjp_40_:
{
lean_object* v___x_44_; 
if (v_isShared_42_ == 0)
{
lean_ctor_set_tag(v___x_41_, 1);
v___x_44_ = v___x_41_;
goto v_reusejp_43_;
}
else
{
lean_object* v_reuseFailAlloc_45_; 
v_reuseFailAlloc_45_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_45_, 0, v_a_39_);
v___x_44_ = v_reuseFailAlloc_45_;
goto v_reusejp_43_;
}
v_reusejp_43_:
{
return v___x_44_;
}
}
}
else
{
lean_object* v_a_47_; lean_object* v___x_49_; uint8_t v_isShared_50_; uint8_t v_isSharedCheck_54_; 
v_a_47_ = lean_ctor_get(v___x_38_, 0);
v_isSharedCheck_54_ = !lean_is_exclusive(v___x_38_);
if (v_isSharedCheck_54_ == 0)
{
v___x_49_ = v___x_38_;
v_isShared_50_ = v_isSharedCheck_54_;
goto v_resetjp_48_;
}
else
{
lean_inc(v_a_47_);
lean_dec(v___x_38_);
v___x_49_ = lean_box(0);
v_isShared_50_ = v_isSharedCheck_54_;
goto v_resetjp_48_;
}
v_resetjp_48_:
{
lean_object* v___x_52_; 
if (v_isShared_50_ == 0)
{
lean_ctor_set_tag(v___x_49_, 0);
v___x_52_ = v___x_49_;
goto v_reusejp_51_;
}
else
{
lean_object* v_reuseFailAlloc_53_; 
v_reuseFailAlloc_53_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_53_, 0, v_a_47_);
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
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_asTask___redArg___lam__2___boxed(lean_object* v_a_55_, lean_object* v___x_56_, lean_object* v___y_57_){
_start:
{
lean_object* v_res_58_; 
v_res_58_ = l_Lean_Core_CoreM_asTask___redArg___lam__2(v_a_55_, v___x_56_);
return v_res_58_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_asTask___redArg(lean_object* v_t_60_, lean_object* v_a_61_, lean_object* v_a_62_){
_start:
{
lean_object* v___f_64_; lean_object* v___f_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___y_68_; uint8_t v___y_69_; 
v___f_64_ = ((lean_object*)(l_Lean_Core_CoreM_asTask___redArg___closed__0));
v___f_65_ = lean_alloc_closure((void*)(l_Lean_Core_CoreM_asTask___redArg___lam__1___boxed), 5, 1);
lean_closure_set(v___f_65_, 0, v_t_60_);
v___x_66_ = l_IO_CancelToken_new();
lean_inc_ref(v___x_66_);
v___x_67_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_67_, 0, v___x_66_);
{
struct lean_results_1 _res = l_Lean_Core_wrapAsync___redArg(v___f_65_, v___x_67_, v_a_61_, v_a_62_);
v___y_68_ = _res.v0;
v___y_69_ = _res.v1;
}
if (v___y_69_ == 0)
{
lean_object* v___x_70_; lean_object* v___f_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v_toCold_80_; lean_object* v_cancelTk_x3f_81_; 
v___x_70_ = lean_box(0);
v___f_71_ = lean_alloc_closure((void*)(l_Lean_Core_CoreM_asTask___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v___f_71_, 0, v___y_68_);
lean_closure_set(v___f_71_, 1, v___x_70_);
v___x_72_ = lean_unsigned_to_nat(0u);
v___x_73_ = lean_io_as_task(v___f_71_, v___x_72_);
v_toCold_80_ = lean_ctor_get(v_a_61_, 0);
v_cancelTk_x3f_81_ = lean_ctor_get(v_toCold_80_, 10);
if (lean_obj_tag(v_cancelTk_x3f_81_) == 1)
{
lean_object* v_val_82_; lean_object* v___x_83_; lean_object* v___x_84_; 
v_val_82_ = lean_ctor_get(v_cancelTk_x3f_81_, 0);
lean_inc_ref(v___x_66_);
v___x_83_ = lean_alloc_closure((void*)(l_IO_CancelToken_set___boxed), 2, 1);
lean_closure_set(v___x_83_, 0, v___x_66_);
v___x_84_ = l_IO_CancelToken_onSet(v_val_82_, v___x_83_);
goto v___jp_74_;
}
else
{
goto v___jp_74_;
}
v___jp_74_:
{
lean_object* v___x_75_; uint8_t v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; uint8_t v_tag_79_; 
v___x_75_ = lean_alloc_closure((void*)(l_IO_CancelToken_set___boxed), 2, 1);
lean_closure_set(v___x_75_, 0, v___x_66_);
v___x_76_ = 1;
v___x_77_ = lean_task_map(v___f_64_, v___x_73_, v___x_72_, v___x_76_);
v___x_78_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_78_, 0, v___x_75_);
lean_ctor_set(v___x_78_, 1, v___x_77_);
v_tag_79_ = 0;
struct lean_results_1 _res = {v___x_78_, v_tag_79_};
return _res;
}
}
else
{
uint8_t v_tag_85_; 
lean_dec_ref(v___x_66_);
v_tag_85_ = 1;
struct lean_results_1 _res = {v___y_68_, v_tag_85_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_asTask___redArg___boxed(lean_object* v_t_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_){
_start:
{
lean_object* v_res_90_; 
{
struct lean_results_1 _res = l_Lean_Core_CoreM_asTask___redArg(v_t_86_, v_a_87_, v_a_88_);
v_res_90_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_90_, 0, _res.v0);
}
lean_dec(v_a_88_);
lean_dec_ref(v_a_87_);
return v_res_90_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_asTask(lean_object* v_00_u03b1_91_, lean_object* v_t_92_, lean_object* v_a_93_, lean_object* v_a_94_){
_start:
{
return l_Lean_Core_CoreM_asTask___redArg(v_t_92_, v_a_93_, v_a_94_);
}
}
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_asTask___boxed(lean_object* v_00_u03b1_98_, lean_object* v_t_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_){
_start:
{
lean_object* v_res_103_; 
{
struct lean_results_1 _res = l_Lean_Core_CoreM_asTask(v_00_u03b1_98_, v_t_99_, v_a_100_, v_a_101_);
v_res_103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_103_, 0, _res.v0);
}
lean_dec(v_a_101_);
lean_dec_ref(v_a_100_);
return v_res_103_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_asTask_x27___redArg(lean_object* v_t_104_, lean_object* v_a_105_, lean_object* v_a_106_){
_start:
{
lean_object* v___y_108_; uint8_t v___y_109_; 
{
struct lean_results_1 _res = l_Lean_Core_CoreM_asTask___redArg(v_t_104_, v_a_105_, v_a_106_);
v___y_108_ = _res.v0;
v___y_109_ = _res.v1;
}
if (v___y_109_ == 0)
{
lean_object* v_snd_110_; uint8_t v_tag_111_; 
v_snd_110_ = lean_ctor_get(v___y_108_, 1);
lean_inc(v_snd_110_);
lean_dec(v___y_108_);
v_tag_111_ = 0;
struct lean_results_1 _res = {v_snd_110_, v_tag_111_};
return _res;
}
else
{
uint8_t v_tag_112_; 
v_tag_112_ = 1;
struct lean_results_1 _res = {v___y_108_, v_tag_112_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_asTask_x27___redArg___boxed(lean_object* v_t_113_, lean_object* v_a_114_, lean_object* v_a_115_, lean_object* v_a_116_){
_start:
{
lean_object* v_res_117_; 
{
struct lean_results_1 _res = l_Lean_Core_CoreM_asTask_x27___redArg(v_t_113_, v_a_114_, v_a_115_);
v_res_117_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_117_, 0, _res.v0);
}
lean_dec(v_a_115_);
lean_dec_ref(v_a_114_);
return v_res_117_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_asTask_x27(lean_object* v_00_u03b1_118_, lean_object* v_t_119_, lean_object* v_a_120_, lean_object* v_a_121_){
_start:
{
return l_Lean_Core_CoreM_asTask_x27___redArg(v_t_119_, v_a_120_, v_a_121_);
}
}
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_asTask_x27___boxed(lean_object* v_00_u03b1_125_, lean_object* v_t_126_, lean_object* v_a_127_, lean_object* v_a_128_, lean_object* v_a_129_){
_start:
{
lean_object* v_res_130_; 
{
struct lean_results_1 _res = l_Lean_Core_CoreM_asTask_x27(v_00_u03b1_125_, v_t_126_, v_a_127_, v_a_128_);
v_res_130_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_130_, 0, _res.v0);
}
lean_dec(v_a_128_);
lean_dec_ref(v_a_127_);
return v_res_130_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_asTask___redArg___lam__0(lean_object* v_c_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_){
_start:
{
lean_object* v___x_137_; 
lean_inc(v___y_135_);
lean_inc_ref(v___y_134_);
v___x_137_ = lean_apply_3(v_c_131_, v___y_134_, v___y_135_, lean_box(0));
if (lean_ptr_tag(v___x_137_) == 0)
{
lean_object* v_a_138_; lean_object* v_fst_139_; lean_object* v_snd_140_; lean_object* v___x_141_; uint8_t v_tag_142_; 
v_a_138_ = lean_ctor_get(v___x_137_, 0);
lean_inc(v_a_138_);
lean_dec_ref_known(v___x_137_, 1);
v_fst_139_ = lean_ctor_get(v_a_138_, 0);
lean_inc(v_fst_139_);
v_snd_140_ = lean_ctor_get(v_a_138_, 1);
lean_inc(v_snd_140_);
lean_dec(v_a_138_);
v___x_141_ = lean_st_ref_swap(v___y_133_, v_snd_140_);
lean_dec(v___x_141_);
v_tag_142_ = 0;
struct lean_results_1 _res = {v_fst_139_, v_tag_142_};
return _res;
}
else
{
lean_object* v_a_143_; uint8_t v_tag_144_; 
v_a_143_ = lean_ctor_get(v___x_137_, 0);
lean_inc(v_a_143_);
lean_dec_ref_known(v___x_137_, 1);
v_tag_144_ = 1;
struct lean_results_1 _res = {v_a_143_, v_tag_144_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_asTask___redArg___lam__0___boxed(lean_object* v_c_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_, lean_object* v___y_149_, lean_object* v___y_150_){
_start:
{
lean_object* v_res_151_; 
{
struct lean_results_1 _res = l_Lean_Meta_MetaM_asTask___redArg___lam__0(v_c_145_, v___y_146_, v___y_147_, v___y_148_, v___y_149_);
v_res_151_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_151_, 0, _res.v0);
}
lean_dec(v___y_149_);
lean_dec_ref(v___y_148_);
lean_dec(v___y_147_);
lean_dec_ref(v___y_146_);
return v_res_151_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_asTask___redArg___lam__1(lean_object* v_val_152_, lean_object* v_t_153_, lean_object* v_a_154_, lean_object* v___y_155_, lean_object* v___y_156_){
_start:
{
lean_object* v___x_158_; lean_object* v___x_159_; 
v___x_158_ = lean_st_mk_ref(v_val_152_);
lean_inc(v___x_158_);
lean_inc_ref(v_a_154_);
v___x_159_ = lean_apply_5(v_t_153_, v_a_154_, v___x_158_, v___y_155_, v___y_156_, lean_box(0));
if (lean_ptr_tag(v___x_159_) == 0)
{
lean_object* v_a_160_; lean_object* v___x_161_; lean_object* v___x_162_; uint8_t v_tag_163_; 
v_a_160_ = lean_ctor_get(v___x_159_, 0);
lean_inc(v_a_160_);
lean_dec_ref_known(v___x_159_, 1);
v___x_161_ = lean_st_ref_get(v___x_158_);
lean_dec(v___x_158_);
v___x_162_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_162_, 0, v_a_160_);
lean_ctor_set(v___x_162_, 1, v___x_161_);
v_tag_163_ = 0;
struct lean_results_1 _res = {v___x_162_, v_tag_163_};
return _res;
}
else
{
lean_object* v_a_164_; uint8_t v_tag_165_; 
lean_dec(v___x_158_);
v_a_164_ = lean_ctor_get(v___x_159_, 0);
lean_inc(v_a_164_);
lean_dec_ref_known(v___x_159_, 1);
v_tag_165_ = 1;
struct lean_results_1 _res = {v_a_164_, v_tag_165_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_asTask___redArg___lam__1___boxed(lean_object* v_val_166_, lean_object* v_t_167_, lean_object* v_a_168_, lean_object* v___y_169_, lean_object* v___y_170_, lean_object* v___y_171_){
_start:
{
lean_object* v_res_172_; 
{
struct lean_results_1 _res = l_Lean_Meta_MetaM_asTask___redArg___lam__1(v_val_166_, v_t_167_, v_a_168_, v___y_169_, v___y_170_);
v_res_172_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_172_, 0, _res.v0);
}
lean_dec_ref(v_a_168_);
return v_res_172_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_asTask___redArg(lean_object* v_t_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_){
_start:
{
lean_object* v___f_180_; lean_object* v___x_181_; lean_object* v___f_182_; lean_object* v___y_183_; uint8_t v___y_184_; 
v___f_180_ = ((lean_object*)(l_Lean_Meta_MetaM_asTask___redArg___closed__0));
v___x_181_ = lean_st_ref_get(v_a_176_);
lean_inc_ref(v_a_175_);
v___f_182_ = lean_alloc_closure((void*)(l_Lean_Meta_MetaM_asTask___redArg___lam__1___boxed), 6, 3);
lean_closure_set(v___f_182_, 0, v___x_181_);
lean_closure_set(v___f_182_, 1, v_t_174_);
lean_closure_set(v___f_182_, 2, v_a_175_);
{
struct lean_results_1 _res = l_Lean_Core_CoreM_asTask___redArg(v___f_182_, v_a_177_, v_a_178_);
v___y_183_ = _res.v0;
v___y_184_ = _res.v1;
}
if (v___y_184_ == 0)
{
lean_object* v_fst_185_; lean_object* v_snd_186_; lean_object* v___x_188_; uint8_t v_isShared_189_; uint8_t v_isSharedCheck_197_; 
v_fst_185_ = lean_ctor_get(v___y_183_, 0);
v_snd_186_ = lean_ctor_get(v___y_183_, 1);
v_isSharedCheck_197_ = !lean_is_exclusive(v___y_183_);
if (v_isSharedCheck_197_ == 0)
{
v___x_188_ = v___y_183_;
v_isShared_189_ = v_isSharedCheck_197_;
goto v_resetjp_187_;
}
else
{
lean_inc(v_snd_186_);
lean_inc(v_fst_185_);
lean_dec(v___y_183_);
v___x_188_ = lean_box(0);
v_isShared_189_ = v_isSharedCheck_197_;
goto v_resetjp_187_;
}
v_resetjp_187_:
{
lean_object* v___x_190_; uint8_t v___x_191_; lean_object* v___x_192_; lean_object* v___x_194_; 
v___x_190_ = lean_unsigned_to_nat(0u);
v___x_191_ = 1;
v___x_192_ = lean_task_map(v___f_180_, v_snd_186_, v___x_190_, v___x_191_);
if (v_isShared_189_ == 0)
{
lean_ctor_set(v___x_188_, 1, v___x_192_);
v___x_194_ = v___x_188_;
goto v_reusejp_193_;
}
else
{
lean_object* v_reuseFailAlloc_196_; 
v_reuseFailAlloc_196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_196_, 0, v_fst_185_);
lean_ctor_set(v_reuseFailAlloc_196_, 1, v___x_192_);
v___x_194_ = v_reuseFailAlloc_196_;
goto v_reusejp_193_;
}
v_reusejp_193_:
{
uint8_t v_tag_195_; 
v_tag_195_ = 0;
struct lean_results_1 _res = {v___x_194_, v_tag_195_};
return _res;
}
}
}
else
{
uint8_t v_tag_198_; 
v_tag_198_ = 1;
struct lean_results_1 _res = {v___y_183_, v_tag_198_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_asTask___redArg___boxed(lean_object* v_t_199_, lean_object* v_a_200_, lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_a_203_, lean_object* v_a_204_){
_start:
{
lean_object* v_res_205_; 
{
struct lean_results_1 _res = l_Lean_Meta_MetaM_asTask___redArg(v_t_199_, v_a_200_, v_a_201_, v_a_202_, v_a_203_);
v_res_205_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_205_, 0, _res.v0);
}
lean_dec(v_a_203_);
lean_dec_ref(v_a_202_);
lean_dec(v_a_201_);
lean_dec_ref(v_a_200_);
return v_res_205_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_asTask(lean_object* v_00_u03b1_206_, lean_object* v_t_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_){
_start:
{
return l_Lean_Meta_MetaM_asTask___redArg(v_t_207_, v_a_208_, v_a_209_, v_a_210_, v_a_211_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_asTask___boxed(lean_object* v_00_u03b1_215_, lean_object* v_t_216_, lean_object* v_a_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_){
_start:
{
lean_object* v_res_222_; 
{
struct lean_results_1 _res = l_Lean_Meta_MetaM_asTask(v_00_u03b1_215_, v_t_216_, v_a_217_, v_a_218_, v_a_219_, v_a_220_);
v_res_222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_222_, 0, _res.v0);
}
lean_dec(v_a_220_);
lean_dec_ref(v_a_219_);
lean_dec(v_a_218_);
lean_dec_ref(v_a_217_);
return v_res_222_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_asTask_x27___redArg(lean_object* v_t_223_, lean_object* v_a_224_, lean_object* v_a_225_, lean_object* v_a_226_, lean_object* v_a_227_){
_start:
{
lean_object* v___y_229_; uint8_t v___y_230_; 
{
struct lean_results_1 _res = l_Lean_Meta_MetaM_asTask___redArg(v_t_223_, v_a_224_, v_a_225_, v_a_226_, v_a_227_);
v___y_229_ = _res.v0;
v___y_230_ = _res.v1;
}
if (v___y_230_ == 0)
{
lean_object* v_snd_231_; uint8_t v_tag_232_; 
v_snd_231_ = lean_ctor_get(v___y_229_, 1);
lean_inc(v_snd_231_);
lean_dec(v___y_229_);
v_tag_232_ = 0;
struct lean_results_1 _res = {v_snd_231_, v_tag_232_};
return _res;
}
else
{
uint8_t v_tag_233_; 
v_tag_233_ = 1;
struct lean_results_1 _res = {v___y_229_, v_tag_233_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_asTask_x27___redArg___boxed(lean_object* v_t_234_, lean_object* v_a_235_, lean_object* v_a_236_, lean_object* v_a_237_, lean_object* v_a_238_, lean_object* v_a_239_){
_start:
{
lean_object* v_res_240_; 
{
struct lean_results_1 _res = l_Lean_Meta_MetaM_asTask_x27___redArg(v_t_234_, v_a_235_, v_a_236_, v_a_237_, v_a_238_);
v_res_240_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_240_, 0, _res.v0);
}
lean_dec(v_a_238_);
lean_dec_ref(v_a_237_);
lean_dec(v_a_236_);
lean_dec_ref(v_a_235_);
return v_res_240_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_asTask_x27(lean_object* v_00_u03b1_241_, lean_object* v_t_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_, lean_object* v_a_246_){
_start:
{
return l_Lean_Meta_MetaM_asTask_x27___redArg(v_t_242_, v_a_243_, v_a_244_, v_a_245_, v_a_246_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_asTask_x27___boxed(lean_object* v_00_u03b1_250_, lean_object* v_t_251_, lean_object* v_a_252_, lean_object* v_a_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_){
_start:
{
lean_object* v_res_257_; 
{
struct lean_results_1 _res = l_Lean_Meta_MetaM_asTask_x27(v_00_u03b1_250_, v_t_251_, v_a_252_, v_a_253_, v_a_254_, v_a_255_);
v_res_257_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_257_, 0, _res.v0);
}
lean_dec(v_a_255_);
lean_dec_ref(v_a_254_);
lean_dec(v_a_253_);
lean_dec_ref(v_a_252_);
return v_res_257_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_asTask___redArg___lam__0(lean_object* v_c_258_, lean_object* v___y_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_){
_start:
{
lean_object* v___x_266_; 
lean_inc(v___y_264_);
lean_inc_ref(v___y_263_);
lean_inc(v___y_262_);
lean_inc_ref(v___y_261_);
v___x_266_ = lean_apply_5(v_c_258_, v___y_261_, v___y_262_, v___y_263_, v___y_264_, lean_box(0));
if (lean_ptr_tag(v___x_266_) == 0)
{
lean_object* v_a_267_; lean_object* v_fst_268_; lean_object* v_snd_269_; lean_object* v___x_270_; uint8_t v_tag_271_; 
v_a_267_ = lean_ctor_get(v___x_266_, 0);
lean_inc(v_a_267_);
lean_dec_ref_known(v___x_266_, 1);
v_fst_268_ = lean_ctor_get(v_a_267_, 0);
lean_inc(v_fst_268_);
v_snd_269_ = lean_ctor_get(v_a_267_, 1);
lean_inc(v_snd_269_);
lean_dec(v_a_267_);
v___x_270_ = lean_st_ref_swap(v___y_260_, v_snd_269_);
lean_dec(v___x_270_);
v_tag_271_ = 0;
struct lean_results_1 _res = {v_fst_268_, v_tag_271_};
return _res;
}
else
{
lean_object* v_a_272_; uint8_t v_tag_273_; 
v_a_272_ = lean_ctor_get(v___x_266_, 0);
lean_inc(v_a_272_);
lean_dec_ref_known(v___x_266_, 1);
v_tag_273_ = 1;
struct lean_results_1 _res = {v_a_272_, v_tag_273_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_asTask___redArg___lam__0___boxed(lean_object* v_c_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_){
_start:
{
lean_object* v_res_282_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_asTask___redArg___lam__0(v_c_274_, v___y_275_, v___y_276_, v___y_277_, v___y_278_, v___y_279_, v___y_280_);
v_res_282_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_282_, 0, _res.v0);
}
lean_dec(v___y_280_);
lean_dec_ref(v___y_279_);
lean_dec(v___y_278_);
lean_dec_ref(v___y_277_);
lean_dec(v___y_276_);
lean_dec_ref(v___y_275_);
return v_res_282_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_asTask___redArg(lean_object* v_t_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_){
_start:
{
lean_object* v___f_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___y_295_; uint8_t v___y_296_; 
v___f_292_ = ((lean_object*)(l_Lean_Elab_Term_TermElabM_asTask___redArg___closed__0));
v___x_293_ = lean_st_ref_get(v_a_286_);
lean_inc_ref(v_a_285_);
v___x_294_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_TermElabM_run___boxed), 9, 4);
lean_closure_set(v___x_294_, 0, lean_box(0));
lean_closure_set(v___x_294_, 1, v_t_284_);
lean_closure_set(v___x_294_, 2, v_a_285_);
lean_closure_set(v___x_294_, 3, v___x_293_);
{
struct lean_results_1 _res = l_Lean_Meta_MetaM_asTask___redArg(v___x_294_, v_a_287_, v_a_288_, v_a_289_, v_a_290_);
v___y_295_ = _res.v0;
v___y_296_ = _res.v1;
}
if (v___y_296_ == 0)
{
lean_object* v_fst_297_; lean_object* v_snd_298_; lean_object* v___x_300_; uint8_t v_isShared_301_; uint8_t v_isSharedCheck_309_; 
v_fst_297_ = lean_ctor_get(v___y_295_, 0);
v_snd_298_ = lean_ctor_get(v___y_295_, 1);
v_isSharedCheck_309_ = !lean_is_exclusive(v___y_295_);
if (v_isSharedCheck_309_ == 0)
{
v___x_300_ = v___y_295_;
v_isShared_301_ = v_isSharedCheck_309_;
goto v_resetjp_299_;
}
else
{
lean_inc(v_snd_298_);
lean_inc(v_fst_297_);
lean_dec(v___y_295_);
v___x_300_ = lean_box(0);
v_isShared_301_ = v_isSharedCheck_309_;
goto v_resetjp_299_;
}
v_resetjp_299_:
{
lean_object* v___x_302_; uint8_t v___x_303_; lean_object* v___x_304_; lean_object* v___x_306_; 
v___x_302_ = lean_unsigned_to_nat(0u);
v___x_303_ = 1;
v___x_304_ = lean_task_map(v___f_292_, v_snd_298_, v___x_302_, v___x_303_);
if (v_isShared_301_ == 0)
{
lean_ctor_set(v___x_300_, 1, v___x_304_);
v___x_306_ = v___x_300_;
goto v_reusejp_305_;
}
else
{
lean_object* v_reuseFailAlloc_308_; 
v_reuseFailAlloc_308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_308_, 0, v_fst_297_);
lean_ctor_set(v_reuseFailAlloc_308_, 1, v___x_304_);
v___x_306_ = v_reuseFailAlloc_308_;
goto v_reusejp_305_;
}
v_reusejp_305_:
{
uint8_t v_tag_307_; 
v_tag_307_ = 0;
struct lean_results_1 _res = {v___x_306_, v_tag_307_};
return _res;
}
}
}
else
{
uint8_t v_tag_310_; 
v_tag_310_ = 1;
struct lean_results_1 _res = {v___y_295_, v_tag_310_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_asTask___redArg___boxed(lean_object* v_t_311_, lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_, lean_object* v_a_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_){
_start:
{
lean_object* v_res_319_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_asTask___redArg(v_t_311_, v_a_312_, v_a_313_, v_a_314_, v_a_315_, v_a_316_, v_a_317_);
v_res_319_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_319_, 0, _res.v0);
}
lean_dec(v_a_317_);
lean_dec_ref(v_a_316_);
lean_dec(v_a_315_);
lean_dec_ref(v_a_314_);
lean_dec(v_a_313_);
lean_dec_ref(v_a_312_);
return v_res_319_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_asTask(lean_object* v_00_u03b1_320_, lean_object* v_t_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_a_325_, lean_object* v_a_326_, lean_object* v_a_327_){
_start:
{
return l_Lean_Elab_Term_TermElabM_asTask___redArg(v_t_321_, v_a_322_, v_a_323_, v_a_324_, v_a_325_, v_a_326_, v_a_327_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_asTask___boxed(lean_object* v_00_u03b1_331_, lean_object* v_t_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_, lean_object* v_a_338_, lean_object* v_a_339_){
_start:
{
lean_object* v_res_340_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_asTask(v_00_u03b1_331_, v_t_332_, v_a_333_, v_a_334_, v_a_335_, v_a_336_, v_a_337_, v_a_338_);
v_res_340_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_340_, 0, _res.v0);
}
lean_dec(v_a_338_);
lean_dec_ref(v_a_337_);
lean_dec(v_a_336_);
lean_dec_ref(v_a_335_);
lean_dec(v_a_334_);
lean_dec_ref(v_a_333_);
return v_res_340_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_asTask_x27___redArg(lean_object* v_t_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_, lean_object* v_a_347_){
_start:
{
lean_object* v___y_349_; uint8_t v___y_350_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_asTask___redArg(v_t_341_, v_a_342_, v_a_343_, v_a_344_, v_a_345_, v_a_346_, v_a_347_);
v___y_349_ = _res.v0;
v___y_350_ = _res.v1;
}
if (v___y_350_ == 0)
{
lean_object* v_snd_351_; uint8_t v_tag_352_; 
v_snd_351_ = lean_ctor_get(v___y_349_, 1);
lean_inc(v_snd_351_);
lean_dec(v___y_349_);
v_tag_352_ = 0;
struct lean_results_1 _res = {v_snd_351_, v_tag_352_};
return _res;
}
else
{
uint8_t v_tag_353_; 
v_tag_353_ = 1;
struct lean_results_1 _res = {v___y_349_, v_tag_353_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_asTask_x27___redArg___boxed(lean_object* v_t_354_, lean_object* v_a_355_, lean_object* v_a_356_, lean_object* v_a_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_){
_start:
{
lean_object* v_res_362_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_asTask_x27___redArg(v_t_354_, v_a_355_, v_a_356_, v_a_357_, v_a_358_, v_a_359_, v_a_360_);
v_res_362_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_362_, 0, _res.v0);
}
lean_dec(v_a_360_);
lean_dec_ref(v_a_359_);
lean_dec(v_a_358_);
lean_dec_ref(v_a_357_);
lean_dec(v_a_356_);
lean_dec_ref(v_a_355_);
return v_res_362_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_asTask_x27(lean_object* v_00_u03b1_363_, lean_object* v_t_364_, lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_){
_start:
{
return l_Lean_Elab_Term_TermElabM_asTask_x27___redArg(v_t_364_, v_a_365_, v_a_366_, v_a_367_, v_a_368_, v_a_369_, v_a_370_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_asTask_x27___boxed(lean_object* v_00_u03b1_374_, lean_object* v_t_375_, lean_object* v_a_376_, lean_object* v_a_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_, lean_object* v_a_381_, lean_object* v_a_382_){
_start:
{
lean_object* v_res_383_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_asTask_x27(v_00_u03b1_374_, v_t_375_, v_a_376_, v_a_377_, v_a_378_, v_a_379_, v_a_380_, v_a_381_);
v_res_383_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_383_, 0, _res.v0);
}
lean_dec(v_a_381_);
lean_dec_ref(v_a_380_);
lean_dec(v_a_379_);
lean_dec_ref(v_a_378_);
lean_dec(v_a_377_);
lean_dec_ref(v_a_376_);
return v_res_383_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_asTask___redArg___lam__0(lean_object* v_c_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_){
_start:
{
lean_object* v___x_394_; 
lean_inc(v___y_392_);
lean_inc_ref(v___y_391_);
lean_inc(v___y_390_);
lean_inc_ref(v___y_389_);
lean_inc(v___y_388_);
lean_inc_ref(v___y_387_);
v___x_394_ = lean_apply_7(v_c_384_, v___y_387_, v___y_388_, v___y_389_, v___y_390_, v___y_391_, v___y_392_, lean_box(0));
if (lean_ptr_tag(v___x_394_) == 0)
{
lean_object* v_a_395_; lean_object* v_fst_396_; lean_object* v_snd_397_; lean_object* v___x_398_; uint8_t v_tag_399_; 
v_a_395_ = lean_ctor_get(v___x_394_, 0);
lean_inc(v_a_395_);
lean_dec_ref_known(v___x_394_, 1);
v_fst_396_ = lean_ctor_get(v_a_395_, 0);
lean_inc(v_fst_396_);
v_snd_397_ = lean_ctor_get(v_a_395_, 1);
lean_inc(v_snd_397_);
lean_dec(v_a_395_);
v___x_398_ = lean_st_ref_swap(v___y_386_, v_snd_397_);
lean_dec(v___x_398_);
v_tag_399_ = 0;
struct lean_results_1 _res = {v_fst_396_, v_tag_399_};
return _res;
}
else
{
lean_object* v_a_400_; uint8_t v_tag_401_; 
v_a_400_ = lean_ctor_get(v___x_394_, 0);
lean_inc(v_a_400_);
lean_dec_ref_known(v___x_394_, 1);
v_tag_401_ = 1;
struct lean_results_1 _res = {v_a_400_, v_tag_401_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_asTask___redArg___lam__0___boxed(lean_object* v_c_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_, lean_object* v___y_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_){
_start:
{
lean_object* v_res_412_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_TacticM_asTask___redArg___lam__0(v_c_402_, v___y_403_, v___y_404_, v___y_405_, v___y_406_, v___y_407_, v___y_408_, v___y_409_, v___y_410_);
v_res_412_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_412_, 0, _res.v0);
}
lean_dec(v___y_410_);
lean_dec_ref(v___y_409_);
lean_dec(v___y_408_);
lean_dec_ref(v___y_407_);
lean_dec(v___y_406_);
lean_dec_ref(v___y_405_);
lean_dec(v___y_404_);
lean_dec_ref(v___y_403_);
return v_res_412_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_asTask___redArg___lam__1(lean_object* v_val_413_, lean_object* v_t_414_, lean_object* v_a_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_){
_start:
{
lean_object* v___x_423_; lean_object* v___x_424_; 
v___x_423_ = lean_st_mk_ref(v_val_413_);
lean_inc(v___x_423_);
lean_inc_ref(v_a_415_);
v___x_424_ = lean_apply_9(v_t_414_, v_a_415_, v___x_423_, v___y_416_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_, lean_box(0));
if (lean_ptr_tag(v___x_424_) == 0)
{
lean_object* v_a_425_; lean_object* v___x_426_; lean_object* v___x_427_; uint8_t v_tag_428_; 
v_a_425_ = lean_ctor_get(v___x_424_, 0);
lean_inc(v_a_425_);
lean_dec_ref_known(v___x_424_, 1);
v___x_426_ = lean_st_ref_get(v___x_423_);
lean_dec(v___x_423_);
v___x_427_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_427_, 0, v_a_425_);
lean_ctor_set(v___x_427_, 1, v___x_426_);
v_tag_428_ = 0;
struct lean_results_1 _res = {v___x_427_, v_tag_428_};
return _res;
}
else
{
lean_object* v_a_429_; uint8_t v_tag_430_; 
lean_dec(v___x_423_);
v_a_429_ = lean_ctor_get(v___x_424_, 0);
lean_inc(v_a_429_);
lean_dec_ref_known(v___x_424_, 1);
v_tag_430_ = 1;
struct lean_results_1 _res = {v_a_429_, v_tag_430_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_asTask___redArg___lam__1___boxed(lean_object* v_val_431_, lean_object* v_t_432_, lean_object* v_a_433_, lean_object* v___y_434_, lean_object* v___y_435_, lean_object* v___y_436_, lean_object* v___y_437_, lean_object* v___y_438_, lean_object* v___y_439_, lean_object* v___y_440_){
_start:
{
lean_object* v_res_441_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_TacticM_asTask___redArg___lam__1(v_val_431_, v_t_432_, v_a_433_, v___y_434_, v___y_435_, v___y_436_, v___y_437_, v___y_438_, v___y_439_);
v_res_441_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_441_, 0, _res.v0);
}
lean_dec_ref(v_a_433_);
return v_res_441_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_asTask___redArg(lean_object* v_t_443_, lean_object* v_a_444_, lean_object* v_a_445_, lean_object* v_a_446_, lean_object* v_a_447_, lean_object* v_a_448_, lean_object* v_a_449_, lean_object* v_a_450_, lean_object* v_a_451_){
_start:
{
lean_object* v___f_453_; lean_object* v___x_454_; lean_object* v___f_455_; lean_object* v___y_456_; uint8_t v___y_457_; 
v___f_453_ = ((lean_object*)(l_Lean_Elab_Tactic_TacticM_asTask___redArg___closed__0));
v___x_454_ = lean_st_ref_get(v_a_445_);
lean_inc_ref(v_a_444_);
v___f_455_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_TacticM_asTask___redArg___lam__1___boxed), 10, 3);
lean_closure_set(v___f_455_, 0, v___x_454_);
lean_closure_set(v___f_455_, 1, v_t_443_);
lean_closure_set(v___f_455_, 2, v_a_444_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_asTask___redArg(v___f_455_, v_a_446_, v_a_447_, v_a_448_, v_a_449_, v_a_450_, v_a_451_);
v___y_456_ = _res.v0;
v___y_457_ = _res.v1;
}
if (v___y_457_ == 0)
{
lean_object* v_fst_458_; lean_object* v_snd_459_; lean_object* v___x_461_; uint8_t v_isShared_462_; uint8_t v_isSharedCheck_470_; 
v_fst_458_ = lean_ctor_get(v___y_456_, 0);
v_snd_459_ = lean_ctor_get(v___y_456_, 1);
v_isSharedCheck_470_ = !lean_is_exclusive(v___y_456_);
if (v_isSharedCheck_470_ == 0)
{
v___x_461_ = v___y_456_;
v_isShared_462_ = v_isSharedCheck_470_;
goto v_resetjp_460_;
}
else
{
lean_inc(v_snd_459_);
lean_inc(v_fst_458_);
lean_dec(v___y_456_);
v___x_461_ = lean_box(0);
v_isShared_462_ = v_isSharedCheck_470_;
goto v_resetjp_460_;
}
v_resetjp_460_:
{
lean_object* v___x_463_; uint8_t v___x_464_; lean_object* v___x_465_; lean_object* v___x_467_; 
v___x_463_ = lean_unsigned_to_nat(8u);
v___x_464_ = 0;
v___x_465_ = lean_task_map(v___f_453_, v_snd_459_, v___x_463_, v___x_464_);
if (v_isShared_462_ == 0)
{
lean_ctor_set(v___x_461_, 1, v___x_465_);
v___x_467_ = v___x_461_;
goto v_reusejp_466_;
}
else
{
lean_object* v_reuseFailAlloc_469_; 
v_reuseFailAlloc_469_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_469_, 0, v_fst_458_);
lean_ctor_set(v_reuseFailAlloc_469_, 1, v___x_465_);
v___x_467_ = v_reuseFailAlloc_469_;
goto v_reusejp_466_;
}
v_reusejp_466_:
{
uint8_t v_tag_468_; 
v_tag_468_ = 0;
struct lean_results_1 _res = {v___x_467_, v_tag_468_};
return _res;
}
}
}
else
{
uint8_t v_tag_471_; 
v_tag_471_ = 1;
struct lean_results_1 _res = {v___y_456_, v_tag_471_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_asTask___redArg___boxed(lean_object* v_t_472_, lean_object* v_a_473_, lean_object* v_a_474_, lean_object* v_a_475_, lean_object* v_a_476_, lean_object* v_a_477_, lean_object* v_a_478_, lean_object* v_a_479_, lean_object* v_a_480_, lean_object* v_a_481_){
_start:
{
lean_object* v_res_482_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_TacticM_asTask___redArg(v_t_472_, v_a_473_, v_a_474_, v_a_475_, v_a_476_, v_a_477_, v_a_478_, v_a_479_, v_a_480_);
v_res_482_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_482_, 0, _res.v0);
}
lean_dec(v_a_480_);
lean_dec_ref(v_a_479_);
lean_dec(v_a_478_);
lean_dec_ref(v_a_477_);
lean_dec(v_a_476_);
lean_dec_ref(v_a_475_);
lean_dec(v_a_474_);
lean_dec_ref(v_a_473_);
return v_res_482_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_asTask(lean_object* v_00_u03b1_483_, lean_object* v_t_484_, lean_object* v_a_485_, lean_object* v_a_486_, lean_object* v_a_487_, lean_object* v_a_488_, lean_object* v_a_489_, lean_object* v_a_490_, lean_object* v_a_491_, lean_object* v_a_492_){
_start:
{
return l_Lean_Elab_Tactic_TacticM_asTask___redArg(v_t_484_, v_a_485_, v_a_486_, v_a_487_, v_a_488_, v_a_489_, v_a_490_, v_a_491_, v_a_492_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_asTask___boxed(lean_object* v_00_u03b1_496_, lean_object* v_t_497_, lean_object* v_a_498_, lean_object* v_a_499_, lean_object* v_a_500_, lean_object* v_a_501_, lean_object* v_a_502_, lean_object* v_a_503_, lean_object* v_a_504_, lean_object* v_a_505_, lean_object* v_a_506_){
_start:
{
lean_object* v_res_507_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_TacticM_asTask(v_00_u03b1_496_, v_t_497_, v_a_498_, v_a_499_, v_a_500_, v_a_501_, v_a_502_, v_a_503_, v_a_504_, v_a_505_);
v_res_507_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_507_, 0, _res.v0);
}
lean_dec(v_a_505_);
lean_dec_ref(v_a_504_);
lean_dec(v_a_503_);
lean_dec_ref(v_a_502_);
lean_dec(v_a_501_);
lean_dec_ref(v_a_500_);
lean_dec(v_a_499_);
lean_dec_ref(v_a_498_);
return v_res_507_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_asTask_x27___redArg(lean_object* v_t_508_, lean_object* v_a_509_, lean_object* v_a_510_, lean_object* v_a_511_, lean_object* v_a_512_, lean_object* v_a_513_, lean_object* v_a_514_, lean_object* v_a_515_, lean_object* v_a_516_){
_start:
{
lean_object* v___y_518_; uint8_t v___y_519_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_TacticM_asTask___redArg(v_t_508_, v_a_509_, v_a_510_, v_a_511_, v_a_512_, v_a_513_, v_a_514_, v_a_515_, v_a_516_);
v___y_518_ = _res.v0;
v___y_519_ = _res.v1;
}
if (v___y_519_ == 0)
{
lean_object* v_snd_520_; uint8_t v_tag_521_; 
v_snd_520_ = lean_ctor_get(v___y_518_, 1);
lean_inc(v_snd_520_);
lean_dec(v___y_518_);
v_tag_521_ = 0;
struct lean_results_1 _res = {v_snd_520_, v_tag_521_};
return _res;
}
else
{
uint8_t v_tag_522_; 
v_tag_522_ = 1;
struct lean_results_1 _res = {v___y_518_, v_tag_522_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_asTask_x27___redArg___boxed(lean_object* v_t_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_, lean_object* v_a_529_, lean_object* v_a_530_, lean_object* v_a_531_, lean_object* v_a_532_){
_start:
{
lean_object* v_res_533_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_TacticM_asTask_x27___redArg(v_t_523_, v_a_524_, v_a_525_, v_a_526_, v_a_527_, v_a_528_, v_a_529_, v_a_530_, v_a_531_);
v_res_533_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_533_, 0, _res.v0);
}
lean_dec(v_a_531_);
lean_dec_ref(v_a_530_);
lean_dec(v_a_529_);
lean_dec_ref(v_a_528_);
lean_dec(v_a_527_);
lean_dec_ref(v_a_526_);
lean_dec(v_a_525_);
lean_dec_ref(v_a_524_);
return v_res_533_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_asTask_x27(lean_object* v_00_u03b1_534_, lean_object* v_t_535_, lean_object* v_a_536_, lean_object* v_a_537_, lean_object* v_a_538_, lean_object* v_a_539_, lean_object* v_a_540_, lean_object* v_a_541_, lean_object* v_a_542_, lean_object* v_a_543_){
_start:
{
return l_Lean_Elab_Tactic_TacticM_asTask_x27___redArg(v_t_535_, v_a_536_, v_a_537_, v_a_538_, v_a_539_, v_a_540_, v_a_541_, v_a_542_, v_a_543_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_asTask_x27___boxed(lean_object* v_00_u03b1_547_, lean_object* v_t_548_, lean_object* v_a_549_, lean_object* v_a_550_, lean_object* v_a_551_, lean_object* v_a_552_, lean_object* v_a_553_, lean_object* v_a_554_, lean_object* v_a_555_, lean_object* v_a_556_, lean_object* v_a_557_){
_start:
{
lean_object* v_res_558_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_TacticM_asTask_x27(v_00_u03b1_547_, v_t_548_, v_a_549_, v_a_550_, v_a_551_, v_a_552_, v_a_553_, v_a_554_, v_a_555_, v_a_556_);
v_res_558_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_558_, 0, _res.v0);
}
lean_dec(v_a_556_);
lean_dec_ref(v_a_555_);
lean_dec(v_a_554_);
lean_dec_ref(v_a_553_);
lean_dec(v_a_552_);
lean_dec_ref(v_a_551_);
lean_dec(v_a_550_);
lean_dec_ref(v_a_549_);
return v_res_558_;
}
}
lean_object* runtime_initialize_Lean_Elab_Tactic_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Task(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Tactic_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Task(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Tactic_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Task(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Tactic_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Task(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Task(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Task(builtin);
}
#ifdef __cplusplus
}
#endif
