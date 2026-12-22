// Lean compiler output
// Module: Lean.Meta.Tactic.Repeat
// Imports: public import Lean.Meta.Basic import Init.Data.Nat.Internal.Linear import Init.Omega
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
lean_object* l_Array_appendList(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_List_foldl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_MVarId_isAssigned___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_observing_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Bool_Internal_not___boxed(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Functor_mapRev___redArg(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Array_appendList, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___redArg___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___redArg___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_repeat_x27Core___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_repeat_x27Core___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_repeat_x27Core___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Bool_Internal_not___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_repeat_x27Core___redArg___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_repeat_x27Core___redArg___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_repeat_x27Core___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_repeat_x27Core___redArg___lam__2(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_repeat_x27Core___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_repeat_x27Core___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_repeat_x27Core___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_repeat_x27Core___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_repeat_x27Core___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_repeat_x27Core___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_repeat_x27Core___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_repeat_x27Core(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_repeat_x27___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_repeat_x27___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Meta_repeat_x27___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_repeat_x27___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_repeat_x27___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_repeat_x27___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_repeat_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_repeat_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_repeat1_x27___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "`repeat1'` made no progress"};
static const lean_object* l_Lean_Meta_repeat1_x27___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_repeat1_x27___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_repeat1_x27___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_repeat1_x27___redArg___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_repeat1_x27___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_repeat1_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_repeat1_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___redArg___lam__0___boxed(lean_object* v_a_2_, lean_object* v_head_3_, lean_object* v_inst_4_, lean_object* v_inst_5_, lean_object* v_inst_6_, lean_object* v_inst_7_, lean_object* v_f_8_, lean_object* v_n_9_, lean_object* v_a_10_, lean_object* v_tail_11_, lean_object* v_a_12_, lean_object* v___x_13_, lean_object* v_____do__lift_14_){
_start:
{
uint8_t v_a_219__boxed_15_; uint8_t v___x_222__boxed_16_; lean_object* v_res_17_; 
v_a_219__boxed_15_ = lean_unbox(v_a_10_);
v___x_222__boxed_16_ = lean_unbox(v___x_13_);
v_res_17_ = l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___redArg___lam__0(v_a_2_, v_head_3_, v_inst_4_, v_inst_5_, v_inst_6_, v_inst_7_, v_f_8_, v_n_9_, v_a_219__boxed_15_, v_tail_11_, v_a_12_, v___x_222__boxed_16_, v_____do__lift_14_);
return v_res_17_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___redArg___lam__1(lean_object* v_a_18_, lean_object* v_a_19_, lean_object* v_head_20_, lean_object* v_tail_21_, lean_object* v_a_22_, uint8_t v_a_23_, lean_object* v_toPure_24_, lean_object* v_inst_25_, lean_object* v_inst_26_, lean_object* v_inst_27_, lean_object* v_inst_28_, lean_object* v_f_29_, lean_object* v_toBind_30_, uint8_t v_____do__lift_31_){
_start:
{
if (v_____do__lift_31_ == 0)
{
lean_object* v_zero_32_; uint8_t v_isZero_33_; 
v_zero_32_ = lean_unsigned_to_nat(0u);
v_isZero_33_ = lean_nat_dec_eq(v_a_18_, v_zero_32_);
if (v_isZero_33_ == 1)
{
lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; 
lean_dec(v_toBind_30_);
lean_dec(v_f_29_);
lean_dec_ref(v_inst_28_);
lean_dec_ref(v_inst_27_);
lean_dec_ref(v_inst_26_);
lean_dec_ref(v_inst_25_);
lean_dec(v_a_18_);
v___x_34_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___redArg___lam__1___closed__0));
v___x_35_ = lean_array_push(v_a_19_, v_head_20_);
v___x_36_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v___x_35_, v_tail_21_);
v___x_37_ = l_List_foldl___redArg(v___x_34_, v___x_36_, v_a_22_);
v___x_38_ = lean_box(v_a_23_);
v___x_39_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_39_, 0, v___x_38_);
lean_ctor_set(v___x_39_, 1, v___x_37_);
v___x_40_ = lean_apply_2(v_toPure_24_, lean_box(0), v___x_39_);
return v___x_40_;
}
else
{
lean_object* v_one_41_; lean_object* v_n_42_; uint8_t v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___f_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; 
lean_dec(v_toPure_24_);
v_one_41_ = lean_unsigned_to_nat(1u);
v_n_42_ = lean_nat_sub(v_a_18_, v_one_41_);
lean_dec(v_a_18_);
v___x_43_ = 1;
v___x_44_ = lean_box(v_a_23_);
v___x_45_ = lean_box(v___x_43_);
lean_inc(v_f_29_);
lean_inc_ref(v_inst_27_);
lean_inc_ref(v_inst_26_);
lean_inc_ref(v_inst_25_);
lean_inc(v_head_20_);
v___f_46_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___redArg___lam__0___boxed), 13, 12);
lean_closure_set(v___f_46_, 0, v_a_19_);
lean_closure_set(v___f_46_, 1, v_head_20_);
lean_closure_set(v___f_46_, 2, v_inst_25_);
lean_closure_set(v___f_46_, 3, v_inst_26_);
lean_closure_set(v___f_46_, 4, v_inst_27_);
lean_closure_set(v___f_46_, 5, v_inst_28_);
lean_closure_set(v___f_46_, 6, v_f_29_);
lean_closure_set(v___f_46_, 7, v_n_42_);
lean_closure_set(v___f_46_, 8, v___x_44_);
lean_closure_set(v___f_46_, 9, v_tail_21_);
lean_closure_set(v___f_46_, 10, v_a_22_);
lean_closure_set(v___f_46_, 11, v___x_45_);
v___x_47_ = lean_apply_1(v_f_29_, v_head_20_);
v___x_48_ = l_Lean_observing_x3f___redArg(v_inst_25_, v_inst_27_, v_inst_26_, v___x_47_);
v___x_49_ = lean_apply_4(v_toBind_30_, lean_box(0), lean_box(0), v___x_48_, v___f_46_);
return v___x_49_;
}
}
else
{
lean_object* v___x_50_; 
lean_dec(v_toBind_30_);
lean_dec(v_toPure_24_);
lean_dec(v_head_20_);
v___x_50_ = l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___redArg(v_inst_25_, v_inst_26_, v_inst_27_, v_inst_28_, v_f_29_, v_a_18_, v_a_23_, v_tail_21_, v_a_22_, v_a_19_);
return v___x_50_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___redArg___lam__1___boxed(lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_head_53_, lean_object* v_tail_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_toPure_57_, lean_object* v_inst_58_, lean_object* v_inst_59_, lean_object* v_inst_60_, lean_object* v_inst_61_, lean_object* v_f_62_, lean_object* v_toBind_63_, lean_object* v_____do__lift_64_){
_start:
{
uint8_t v_a_254__boxed_65_; uint8_t v_____do__lift_259__boxed_66_; lean_object* v_res_67_; 
v_a_254__boxed_65_ = lean_unbox(v_a_56_);
v_____do__lift_259__boxed_66_ = lean_unbox(v_____do__lift_64_);
v_res_67_ = l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___redArg___lam__1(v_a_51_, v_a_52_, v_head_53_, v_tail_54_, v_a_55_, v_a_254__boxed_65_, v_toPure_57_, v_inst_58_, v_inst_59_, v_inst_60_, v_inst_61_, v_f_62_, v_toBind_63_, v_____do__lift_259__boxed_66_);
return v_res_67_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___redArg(lean_object* v_inst_68_, lean_object* v_inst_69_, lean_object* v_inst_70_, lean_object* v_inst_71_, lean_object* v_f_72_, lean_object* v_a_73_, uint8_t v_a_74_, lean_object* v_a_75_, lean_object* v_a_76_, lean_object* v_a_77_){
_start:
{
if (lean_obj_tag(v_a_75_) == 0)
{
if (lean_obj_tag(v_a_76_) == 0)
{
lean_object* v_toApplicative_78_; lean_object* v___x_80_; uint8_t v_isShared_81_; uint8_t v_isSharedCheck_88_; 
v_toApplicative_78_ = lean_ctor_get(v_inst_68_, 0);
lean_inc_ref(v_toApplicative_78_);
lean_dec(v_a_73_);
lean_dec(v_f_72_);
lean_dec_ref(v_inst_71_);
lean_dec_ref(v_inst_70_);
lean_dec_ref(v_inst_69_);
v_isSharedCheck_88_ = !lean_is_exclusive(v_inst_68_);
if (v_isSharedCheck_88_ == 0)
{
lean_object* v_unused_89_; lean_object* v_unused_90_; 
v_unused_89_ = lean_ctor_get(v_inst_68_, 1);
lean_dec(v_unused_89_);
v_unused_90_ = lean_ctor_get(v_inst_68_, 0);
lean_dec(v_unused_90_);
v___x_80_ = v_inst_68_;
v_isShared_81_ = v_isSharedCheck_88_;
goto v_resetjp_79_;
}
else
{
lean_dec(v_inst_68_);
v___x_80_ = lean_box(0);
v_isShared_81_ = v_isSharedCheck_88_;
goto v_resetjp_79_;
}
v_resetjp_79_:
{
lean_object* v_toPure_82_; lean_object* v___x_83_; lean_object* v___x_85_; 
v_toPure_82_ = lean_ctor_get(v_toApplicative_78_, 1);
lean_inc(v_toPure_82_);
lean_dec_ref(v_toApplicative_78_);
v___x_83_ = lean_box(v_a_74_);
if (v_isShared_81_ == 0)
{
lean_ctor_set(v___x_80_, 1, v_a_77_);
lean_ctor_set(v___x_80_, 0, v___x_83_);
v___x_85_ = v___x_80_;
goto v_reusejp_84_;
}
else
{
lean_object* v_reuseFailAlloc_87_; 
v_reuseFailAlloc_87_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_87_, 0, v___x_83_);
lean_ctor_set(v_reuseFailAlloc_87_, 1, v_a_77_);
v___x_85_ = v_reuseFailAlloc_87_;
goto v_reusejp_84_;
}
v_reusejp_84_:
{
lean_object* v___x_86_; 
v___x_86_ = lean_apply_2(v_toPure_82_, lean_box(0), v___x_85_);
return v___x_86_;
}
}
}
else
{
lean_object* v_head_91_; lean_object* v_tail_92_; 
v_head_91_ = lean_ctor_get(v_a_76_, 0);
lean_inc(v_head_91_);
v_tail_92_ = lean_ctor_get(v_a_76_, 1);
lean_inc(v_tail_92_);
lean_dec_ref_known(v_a_76_, 2);
v_a_75_ = v_head_91_;
v_a_76_ = v_tail_92_;
goto _start;
}
}
else
{
lean_object* v_toApplicative_94_; lean_object* v_toBind_95_; lean_object* v_toPure_96_; lean_object* v_head_97_; lean_object* v_tail_98_; lean_object* v___x_99_; lean_object* v___f_100_; lean_object* v___x_101_; lean_object* v___x_102_; 
v_toApplicative_94_ = lean_ctor_get(v_inst_68_, 0);
v_toBind_95_ = lean_ctor_get(v_inst_68_, 1);
lean_inc_n(v_toBind_95_, 2);
v_toPure_96_ = lean_ctor_get(v_toApplicative_94_, 1);
v_head_97_ = lean_ctor_get(v_a_75_, 0);
lean_inc_n(v_head_97_, 2);
v_tail_98_ = lean_ctor_get(v_a_75_, 1);
lean_inc(v_tail_98_);
lean_dec_ref_known(v_a_75_, 2);
v___x_99_ = lean_box(v_a_74_);
lean_inc_ref(v_inst_71_);
lean_inc_ref(v_inst_68_);
lean_inc(v_toPure_96_);
v___f_100_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___redArg___lam__1___boxed), 14, 13);
lean_closure_set(v___f_100_, 0, v_a_73_);
lean_closure_set(v___f_100_, 1, v_a_77_);
lean_closure_set(v___f_100_, 2, v_head_97_);
lean_closure_set(v___f_100_, 3, v_tail_98_);
lean_closure_set(v___f_100_, 4, v_a_76_);
lean_closure_set(v___f_100_, 5, v___x_99_);
lean_closure_set(v___f_100_, 6, v_toPure_96_);
lean_closure_set(v___f_100_, 7, v_inst_68_);
lean_closure_set(v___f_100_, 8, v_inst_69_);
lean_closure_set(v___f_100_, 9, v_inst_70_);
lean_closure_set(v___f_100_, 10, v_inst_71_);
lean_closure_set(v___f_100_, 11, v_f_72_);
lean_closure_set(v___f_100_, 12, v_toBind_95_);
v___x_101_ = l_Lean_MVarId_isAssigned___redArg(v_inst_68_, v_inst_71_, v_head_97_);
v___x_102_ = lean_apply_4(v_toBind_95_, lean_box(0), lean_box(0), v___x_101_, v___f_100_);
return v___x_102_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___redArg___lam__0(lean_object* v_a_103_, lean_object* v_head_104_, lean_object* v_inst_105_, lean_object* v_inst_106_, lean_object* v_inst_107_, lean_object* v_inst_108_, lean_object* v_f_109_, lean_object* v_n_110_, uint8_t v_a_111_, lean_object* v_tail_112_, lean_object* v_a_113_, uint8_t v___x_114_, lean_object* v_____do__lift_115_){
_start:
{
if (lean_obj_tag(v_____do__lift_115_) == 0)
{
lean_object* v___x_116_; lean_object* v___x_117_; 
v___x_116_ = lean_array_push(v_a_103_, v_head_104_);
v___x_117_ = l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___redArg(v_inst_105_, v_inst_106_, v_inst_107_, v_inst_108_, v_f_109_, v_n_110_, v_a_111_, v_tail_112_, v_a_113_, v___x_116_);
return v___x_117_;
}
else
{
lean_object* v_val_118_; lean_object* v___x_119_; lean_object* v___x_120_; 
lean_dec(v_head_104_);
v_val_118_ = lean_ctor_get(v_____do__lift_115_, 0);
lean_inc(v_val_118_);
lean_dec_ref_known(v_____do__lift_115_, 1);
v___x_119_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_119_, 0, v_tail_112_);
lean_ctor_set(v___x_119_, 1, v_a_113_);
v___x_120_ = l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___redArg(v_inst_105_, v_inst_106_, v_inst_107_, v_inst_108_, v_f_109_, v_n_110_, v___x_114_, v_val_118_, v___x_119_, v_a_103_);
return v___x_120_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___redArg___boxed(lean_object* v_inst_121_, lean_object* v_inst_122_, lean_object* v_inst_123_, lean_object* v_inst_124_, lean_object* v_f_125_, lean_object* v_a_126_, lean_object* v_a_127_, lean_object* v_a_128_, lean_object* v_a_129_, lean_object* v_a_130_){
_start:
{
uint8_t v_a_234__boxed_131_; lean_object* v_res_132_; 
v_a_234__boxed_131_ = lean_unbox(v_a_127_);
v_res_132_ = l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___redArg(v_inst_121_, v_inst_122_, v_inst_123_, v_inst_124_, v_f_125_, v_a_126_, v_a_234__boxed_131_, v_a_128_, v_a_129_, v_a_130_);
return v_res_132_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go(lean_object* v_m_133_, lean_object* v_00_u03b5_134_, lean_object* v_s_135_, lean_object* v_inst_136_, lean_object* v_inst_137_, lean_object* v_inst_138_, lean_object* v_inst_139_, lean_object* v_f_140_, lean_object* v_a_141_, uint8_t v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_){
_start:
{
lean_object* v___x_146_; 
v___x_146_ = l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___redArg(v_inst_136_, v_inst_137_, v_inst_138_, v_inst_139_, v_f_140_, v_a_141_, v_a_142_, v_a_143_, v_a_144_, v_a_145_);
return v___x_146_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___boxed(lean_object* v_m_147_, lean_object* v_00_u03b5_148_, lean_object* v_s_149_, lean_object* v_inst_150_, lean_object* v_inst_151_, lean_object* v_inst_152_, lean_object* v_inst_153_, lean_object* v_f_154_, lean_object* v_a_155_, lean_object* v_a_156_, lean_object* v_a_157_, lean_object* v_a_158_, lean_object* v_a_159_){
_start:
{
uint8_t v_a_397__boxed_160_; lean_object* v_res_161_; 
v_a_397__boxed_160_ = lean_unbox(v_a_156_);
v_res_161_ = l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go(v_m_147_, v_00_u03b5_148_, v_s_149_, v_inst_150_, v_inst_151_, v_inst_152_, v_inst_153_, v_f_154_, v_a_155_, v_a_397__boxed_160_, v_a_157_, v_a_158_, v_a_159_);
return v_res_161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_repeat_x27Core___redArg___lam__0(lean_object* v_toPure_162_, lean_object* v_acc_163_, lean_object* v_a_164_, uint8_t v_____do__lift_165_){
_start:
{
if (v_____do__lift_165_ == 0)
{
lean_object* v___x_166_; 
lean_dec(v_a_164_);
v___x_166_ = lean_apply_2(v_toPure_162_, lean_box(0), v_acc_163_);
return v___x_166_;
}
else
{
lean_object* v___x_167_; lean_object* v___x_168_; 
v___x_167_ = lean_array_push(v_acc_163_, v_a_164_);
v___x_168_ = lean_apply_2(v_toPure_162_, lean_box(0), v___x_167_);
return v___x_168_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_repeat_x27Core___redArg___lam__0___boxed(lean_object* v_toPure_169_, lean_object* v_acc_170_, lean_object* v_a_171_, lean_object* v_____do__lift_172_){
_start:
{
uint8_t v_____do__lift_177__boxed_173_; lean_object* v_res_174_; 
v_____do__lift_177__boxed_173_ = lean_unbox(v_____do__lift_172_);
v_res_174_ = l_Lean_Meta_repeat_x27Core___redArg___lam__0(v_toPure_169_, v_acc_170_, v_a_171_, v_____do__lift_177__boxed_173_);
return v_res_174_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_repeat_x27Core___redArg___lam__1(lean_object* v_toFunctor_176_, lean_object* v_toPure_177_, lean_object* v_inst_178_, lean_object* v_inst_179_, lean_object* v_toBind_180_, lean_object* v_acc_181_, lean_object* v_a_182_){
_start:
{
lean_object* v_map_183_; lean_object* v___f_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; 
v_map_183_ = lean_ctor_get(v_toFunctor_176_, 0);
lean_inc(v_map_183_);
lean_dec_ref(v_toFunctor_176_);
lean_inc(v_a_182_);
v___f_184_ = lean_alloc_closure((void*)(l_Lean_Meta_repeat_x27Core___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_184_, 0, v_toPure_177_);
lean_closure_set(v___f_184_, 1, v_acc_181_);
lean_closure_set(v___f_184_, 2, v_a_182_);
v___x_185_ = ((lean_object*)(l_Lean_Meta_repeat_x27Core___redArg___lam__1___closed__0));
v___x_186_ = l_Lean_MVarId_isAssigned___redArg(v_inst_178_, v_inst_179_, v_a_182_);
v___x_187_ = lean_apply_4(v_map_183_, lean_box(0), lean_box(0), v___x_185_, v___x_186_);
v___x_188_ = lean_apply_4(v_toBind_180_, lean_box(0), lean_box(0), v___x_187_, v___f_184_);
return v___x_188_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_repeat_x27Core___redArg___lam__2(uint8_t v_fst_189_, lean_object* v_toPure_190_, lean_object* v_____do__lift_191_){
_start:
{
lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; 
v___x_192_ = lean_array_to_list(v_____do__lift_191_);
v___x_193_ = lean_box(v_fst_189_);
v___x_194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_194_, 0, v___x_193_);
lean_ctor_set(v___x_194_, 1, v___x_192_);
v___x_195_ = lean_apply_2(v_toPure_190_, lean_box(0), v___x_194_);
return v___x_195_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_repeat_x27Core___redArg___lam__2___boxed(lean_object* v_fst_196_, lean_object* v_toPure_197_, lean_object* v_____do__lift_198_){
_start:
{
uint8_t v_fst_203__boxed_199_; lean_object* v_res_200_; 
v_fst_203__boxed_199_ = lean_unbox(v_fst_196_);
v_res_200_ = l_Lean_Meta_repeat_x27Core___redArg___lam__2(v_fst_203__boxed_199_, v_toPure_197_, v_____do__lift_198_);
return v_res_200_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_repeat_x27Core___redArg___lam__3(lean_object* v_toPure_201_, lean_object* v___x_202_, lean_object* v___x_203_, lean_object* v_toBind_204_, lean_object* v_inst_205_, lean_object* v___f_206_, lean_object* v_____x_207_){
_start:
{
lean_object* v_fst_208_; lean_object* v_snd_209_; lean_object* v___f_210_; lean_object* v___x_211_; uint8_t v___x_212_; 
v_fst_208_ = lean_ctor_get(v_____x_207_, 0);
lean_inc(v_fst_208_);
v_snd_209_ = lean_ctor_get(v_____x_207_, 1);
lean_inc(v_snd_209_);
lean_dec_ref(v_____x_207_);
lean_inc(v_toPure_201_);
v___f_210_ = lean_alloc_closure((void*)(l_Lean_Meta_repeat_x27Core___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v___f_210_, 0, v_fst_208_);
lean_closure_set(v___f_210_, 1, v_toPure_201_);
v___x_211_ = lean_array_get_size(v_snd_209_);
v___x_212_ = lean_nat_dec_lt(v___x_202_, v___x_211_);
if (v___x_212_ == 0)
{
lean_object* v___x_213_; lean_object* v___x_214_; 
lean_dec(v_snd_209_);
lean_dec(v___f_206_);
lean_dec_ref(v_inst_205_);
v___x_213_ = lean_apply_2(v_toPure_201_, lean_box(0), v___x_203_);
v___x_214_ = lean_apply_4(v_toBind_204_, lean_box(0), lean_box(0), v___x_213_, v___f_210_);
return v___x_214_;
}
else
{
size_t v___x_215_; size_t v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; 
lean_dec(v_toPure_201_);
v___x_215_ = ((size_t)0ULL);
v___x_216_ = lean_usize_of_nat(v___x_211_);
v___x_217_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_205_, v___f_206_, v_snd_209_, v___x_215_, v___x_216_, v___x_203_);
v___x_218_ = lean_apply_4(v_toBind_204_, lean_box(0), lean_box(0), v___x_217_, v___f_210_);
return v___x_218_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_repeat_x27Core___redArg___lam__3___boxed(lean_object* v_toPure_219_, lean_object* v___x_220_, lean_object* v___x_221_, lean_object* v_toBind_222_, lean_object* v_inst_223_, lean_object* v___f_224_, lean_object* v_____x_225_){
_start:
{
lean_object* v_res_226_; 
v_res_226_ = l_Lean_Meta_repeat_x27Core___redArg___lam__3(v_toPure_219_, v___x_220_, v___x_221_, v_toBind_222_, v_inst_223_, v___f_224_, v_____x_225_);
lean_dec(v___x_220_);
return v_res_226_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_repeat_x27Core___redArg(lean_object* v_inst_229_, lean_object* v_inst_230_, lean_object* v_inst_231_, lean_object* v_inst_232_, lean_object* v_f_233_, lean_object* v_goals_234_, lean_object* v_maxIters_235_){
_start:
{
lean_object* v_toApplicative_236_; lean_object* v_toBind_237_; lean_object* v_toFunctor_238_; lean_object* v_toPure_239_; uint8_t v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___f_245_; lean_object* v___f_246_; lean_object* v___x_247_; 
v_toApplicative_236_ = lean_ctor_get(v_inst_229_, 0);
v_toBind_237_ = lean_ctor_get(v_inst_229_, 1);
lean_inc_n(v_toBind_237_, 3);
v_toFunctor_238_ = lean_ctor_get(v_toApplicative_236_, 0);
v_toPure_239_ = lean_ctor_get(v_toApplicative_236_, 1);
lean_inc_n(v_toPure_239_, 2);
v___x_240_ = 0;
v___x_241_ = lean_box(0);
v___x_242_ = lean_unsigned_to_nat(0u);
v___x_243_ = ((lean_object*)(l_Lean_Meta_repeat_x27Core___redArg___closed__0));
lean_inc_ref(v_inst_232_);
lean_inc_ref_n(v_inst_229_, 2);
v___x_244_ = l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___redArg(v_inst_229_, v_inst_230_, v_inst_231_, v_inst_232_, v_f_233_, v_maxIters_235_, v___x_240_, v_goals_234_, v___x_241_, v___x_243_);
lean_inc_ref(v_toFunctor_238_);
v___f_245_ = lean_alloc_closure((void*)(l_Lean_Meta_repeat_x27Core___redArg___lam__1), 7, 5);
lean_closure_set(v___f_245_, 0, v_toFunctor_238_);
lean_closure_set(v___f_245_, 1, v_toPure_239_);
lean_closure_set(v___f_245_, 2, v_inst_229_);
lean_closure_set(v___f_245_, 3, v_inst_232_);
lean_closure_set(v___f_245_, 4, v_toBind_237_);
v___f_246_ = lean_alloc_closure((void*)(l_Lean_Meta_repeat_x27Core___redArg___lam__3___boxed), 7, 6);
lean_closure_set(v___f_246_, 0, v_toPure_239_);
lean_closure_set(v___f_246_, 1, v___x_242_);
lean_closure_set(v___f_246_, 2, v___x_243_);
lean_closure_set(v___f_246_, 3, v_toBind_237_);
lean_closure_set(v___f_246_, 4, v_inst_229_);
lean_closure_set(v___f_246_, 5, v___f_245_);
v___x_247_ = lean_apply_4(v_toBind_237_, lean_box(0), lean_box(0), v___x_244_, v___f_246_);
return v___x_247_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_repeat_x27Core(lean_object* v_m_248_, lean_object* v_00_u03b5_249_, lean_object* v_s_250_, lean_object* v_inst_251_, lean_object* v_inst_252_, lean_object* v_inst_253_, lean_object* v_inst_254_, lean_object* v_f_255_, lean_object* v_goals_256_, lean_object* v_maxIters_257_){
_start:
{
lean_object* v___x_258_; 
v___x_258_ = l_Lean_Meta_repeat_x27Core___redArg(v_inst_251_, v_inst_252_, v_inst_253_, v_inst_254_, v_f_255_, v_goals_256_, v_maxIters_257_);
return v___x_258_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_repeat_x27___redArg___lam__0(lean_object* v_x_259_){
_start:
{
lean_object* v_snd_260_; 
v_snd_260_ = lean_ctor_get(v_x_259_, 1);
lean_inc(v_snd_260_);
return v_snd_260_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_repeat_x27___redArg___lam__0___boxed(lean_object* v_x_261_){
_start:
{
lean_object* v_res_262_; 
v_res_262_ = l_Lean_Meta_repeat_x27___redArg___lam__0(v_x_261_);
lean_dec_ref(v_x_261_);
return v_res_262_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_repeat_x27___redArg(lean_object* v_inst_264_, lean_object* v_inst_265_, lean_object* v_inst_266_, lean_object* v_inst_267_, lean_object* v_f_268_, lean_object* v_goals_269_, lean_object* v_maxIters_270_){
_start:
{
lean_object* v_toApplicative_271_; lean_object* v_toFunctor_272_; lean_object* v___f_273_; lean_object* v___x_274_; lean_object* v___x_275_; 
v_toApplicative_271_ = lean_ctor_get(v_inst_264_, 0);
v_toFunctor_272_ = lean_ctor_get(v_toApplicative_271_, 0);
lean_inc_ref(v_toFunctor_272_);
v___f_273_ = ((lean_object*)(l_Lean_Meta_repeat_x27___redArg___closed__0));
v___x_274_ = l_Lean_Meta_repeat_x27Core___redArg(v_inst_264_, v_inst_265_, v_inst_266_, v_inst_267_, v_f_268_, v_goals_269_, v_maxIters_270_);
v___x_275_ = l_Functor_mapRev___redArg(v_toFunctor_272_, v___x_274_, v___f_273_);
return v___x_275_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_repeat_x27(lean_object* v_m_276_, lean_object* v_00_u03b5_277_, lean_object* v_s_278_, lean_object* v_inst_279_, lean_object* v_inst_280_, lean_object* v_inst_281_, lean_object* v_inst_282_, lean_object* v_f_283_, lean_object* v_goals_284_, lean_object* v_maxIters_285_){
_start:
{
lean_object* v___x_286_; 
v___x_286_ = l_Lean_Meta_repeat_x27___redArg(v_inst_279_, v_inst_280_, v_inst_281_, v_inst_282_, v_f_283_, v_goals_284_, v_maxIters_285_);
return v___x_286_;
}
}
static lean_object* _init_l_Lean_Meta_repeat1_x27___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_288_; lean_object* v___x_289_; 
v___x_288_ = ((lean_object*)(l_Lean_Meta_repeat1_x27___redArg___lam__0___closed__0));
v___x_289_ = l_Lean_stringToMessageData(v___x_288_);
return v___x_289_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_repeat1_x27___redArg___lam__0(lean_object* v_toPure_290_, lean_object* v_inst_291_, lean_object* v_inst_292_, lean_object* v_____x_293_){
_start:
{
lean_object* v_fst_294_; uint8_t v___x_295_; 
v_fst_294_ = lean_ctor_get(v_____x_293_, 0);
v___x_295_ = lean_unbox(v_fst_294_);
if (v___x_295_ == 1)
{
lean_object* v_snd_296_; lean_object* v___x_297_; 
lean_dec_ref(v_inst_292_);
lean_dec_ref(v_inst_291_);
v_snd_296_ = lean_ctor_get(v_____x_293_, 1);
lean_inc(v_snd_296_);
lean_dec_ref(v_____x_293_);
v___x_297_ = lean_apply_2(v_toPure_290_, lean_box(0), v_snd_296_);
return v___x_297_;
}
else
{
lean_object* v___x_298_; lean_object* v___x_299_; 
lean_dec_ref(v_____x_293_);
lean_dec(v_toPure_290_);
v___x_298_ = lean_obj_once(&l_Lean_Meta_repeat1_x27___redArg___lam__0___closed__1, &l_Lean_Meta_repeat1_x27___redArg___lam__0___closed__1_once, _init_l_Lean_Meta_repeat1_x27___redArg___lam__0___closed__1);
v___x_299_ = l_Lean_throwError___redArg(v_inst_291_, v_inst_292_, v___x_298_);
return v___x_299_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_repeat1_x27___redArg(lean_object* v_inst_300_, lean_object* v_inst_301_, lean_object* v_inst_302_, lean_object* v_inst_303_, lean_object* v_inst_304_, lean_object* v_f_305_, lean_object* v_goals_306_, lean_object* v_maxIters_307_){
_start:
{
lean_object* v_toApplicative_308_; lean_object* v_toBind_309_; lean_object* v_toPure_310_; lean_object* v___x_311_; lean_object* v___f_312_; lean_object* v___x_313_; 
v_toApplicative_308_ = lean_ctor_get(v_inst_300_, 0);
v_toBind_309_ = lean_ctor_get(v_inst_300_, 1);
lean_inc(v_toBind_309_);
v_toPure_310_ = lean_ctor_get(v_toApplicative_308_, 1);
lean_inc(v_toPure_310_);
lean_inc_ref(v_inst_300_);
v___x_311_ = l_Lean_Meta_repeat_x27Core___redArg(v_inst_300_, v_inst_302_, v_inst_303_, v_inst_304_, v_f_305_, v_goals_306_, v_maxIters_307_);
v___f_312_ = lean_alloc_closure((void*)(l_Lean_Meta_repeat1_x27___redArg___lam__0), 4, 3);
lean_closure_set(v___f_312_, 0, v_toPure_310_);
lean_closure_set(v___f_312_, 1, v_inst_300_);
lean_closure_set(v___f_312_, 2, v_inst_301_);
v___x_313_ = lean_apply_4(v_toBind_309_, lean_box(0), lean_box(0), v___x_311_, v___f_312_);
return v___x_313_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_repeat1_x27(lean_object* v_m_314_, lean_object* v_00_u03b5_315_, lean_object* v_s_316_, lean_object* v_inst_317_, lean_object* v_inst_318_, lean_object* v_inst_319_, lean_object* v_inst_320_, lean_object* v_inst_321_, lean_object* v_f_322_, lean_object* v_goals_323_, lean_object* v_maxIters_324_){
_start:
{
lean_object* v___x_325_; 
v___x_325_ = l_Lean_Meta_repeat1_x27___redArg(v_inst_317_, v_inst_318_, v_inst_319_, v_inst_320_, v_inst_321_, v_f_322_, v_goals_323_, v_maxIters_324_);
return v___x_325_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Repeat(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Internal_Linear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Repeat(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Repeat(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Internal_Linear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Repeat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Repeat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Repeat(builtin);
}
#ifdef __cplusplus
}
#endif
