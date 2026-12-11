// Lean compiler output
// Module: Lean.Util.OccursCheck
// Imports: public import Lean.MetavarContext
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
lean_object* lean_mk_array(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasExprMVar(lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_ExceptT_lift(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_lift(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instMonadMCtxOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_lift___redArg___lam__0(lean_object*);
lean_object* l_Lean_getDelayedMVarAssignment_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_getExprMVarAssignment_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_eqv___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_hash___boxed(lean_object*);
uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__5(lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__6___closed__0 = (const lean_object*)&l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__6___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ExceptT_lift___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___redArg___closed__0 = (const lean_object*)&l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___redArg___closed__1 = (const lean_object*)&l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_eqv___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___closed__0 = (const lean_object*)&l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___closed__0_value;
static const lean_closure_object l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___closed__1 = (const lean_object*)&l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_occursCheck___redArg___lam__0(lean_object*, uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_occursCheck___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_occursCheck___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_occursCheck___redArg___closed__0;
static lean_once_cell_t l_Lean_occursCheck___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_occursCheck___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_occursCheck___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_occursCheck(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__7(lean_object* v_toPure_1_, lean_object* v_____x_2_){
_start:
{
lean_object* v_fst_3_; lean_object* v_snd_4_; lean_object* v___x_6_; uint8_t v_isShared_7_; uint8_t v_isSharedCheck_13_; 
v_fst_3_ = lean_ctor_get(v_____x_2_, 0);
v_snd_4_ = lean_ctor_get(v_____x_2_, 1);
v_isSharedCheck_13_ = !lean_is_exclusive(v_____x_2_);
if (v_isSharedCheck_13_ == 0)
{
v___x_6_ = v_____x_2_;
v_isShared_7_ = v_isSharedCheck_13_;
goto v_resetjp_5_;
}
else
{
lean_inc(v_snd_4_);
lean_inc(v_fst_3_);
lean_dec(v_____x_2_);
v___x_6_ = lean_box(0);
v_isShared_7_ = v_isSharedCheck_13_;
goto v_resetjp_5_;
}
v_resetjp_5_:
{
lean_object* v___x_8_; lean_object* v___x_10_; 
v___x_8_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_8_, 0, v_fst_3_);
if (v_isShared_7_ == 0)
{
lean_ctor_set(v___x_6_, 0, v___x_8_);
v___x_10_ = v___x_6_;
goto v_reusejp_9_;
}
else
{
lean_object* v_reuseFailAlloc_12_; 
v_reuseFailAlloc_12_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_12_, 0, v___x_8_);
lean_ctor_set(v_reuseFailAlloc_12_, 1, v_snd_4_);
v___x_10_ = v_reuseFailAlloc_12_;
goto v_reusejp_9_;
}
v_reusejp_9_:
{
lean_object* v___x_11_; 
v___x_11_ = lean_apply_2(v_toPure_1_, lean_box(0), v___x_10_);
return v___x_11_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__5(lean_object* v_toPure_14_, lean_object* v_____x_15_){
_start:
{
lean_object* v_fst_16_; lean_object* v_snd_17_; lean_object* v___x_19_; uint8_t v_isShared_20_; uint8_t v_isSharedCheck_26_; 
v_fst_16_ = lean_ctor_get(v_____x_15_, 0);
v_snd_17_ = lean_ctor_get(v_____x_15_, 1);
v_isSharedCheck_26_ = !lean_is_exclusive(v_____x_15_);
if (v_isSharedCheck_26_ == 0)
{
v___x_19_ = v_____x_15_;
v_isShared_20_ = v_isSharedCheck_26_;
goto v_resetjp_18_;
}
else
{
lean_inc(v_snd_17_);
lean_inc(v_fst_16_);
lean_dec(v_____x_15_);
v___x_19_ = lean_box(0);
v_isShared_20_ = v_isSharedCheck_26_;
goto v_resetjp_18_;
}
v_resetjp_18_:
{
lean_object* v___x_21_; lean_object* v___x_23_; 
v___x_21_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_21_, 0, v_fst_16_);
if (v_isShared_20_ == 0)
{
lean_ctor_set(v___x_19_, 0, v___x_21_);
v___x_23_ = v___x_19_;
goto v_reusejp_22_;
}
else
{
lean_object* v_reuseFailAlloc_25_; 
v_reuseFailAlloc_25_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_25_, 0, v___x_21_);
lean_ctor_set(v_reuseFailAlloc_25_, 1, v_snd_17_);
v___x_23_ = v_reuseFailAlloc_25_;
goto v_reusejp_22_;
}
v_reusejp_22_:
{
lean_object* v___x_24_; 
v___x_24_ = lean_apply_2(v_toPure_14_, lean_box(0), v___x_23_);
return v___x_24_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__6(lean_object* v_toPure_29_, lean_object* v___x_30_, lean_object* v___x_31_, lean_object* v_e_32_, lean_object* v_toBind_33_, lean_object* v___f_34_, lean_object* v_____x_35_){
_start:
{
lean_object* v_fst_36_; 
v_fst_36_ = lean_ctor_get(v_____x_35_, 0);
lean_inc(v_fst_36_);
if (lean_obj_tag(v_fst_36_) == 0)
{
lean_object* v_snd_37_; lean_object* v___x_39_; uint8_t v_isShared_40_; uint8_t v_isSharedCheck_53_; 
lean_dec(v___f_34_);
lean_dec(v_toBind_33_);
lean_dec_ref(v_e_32_);
lean_dec_ref(v___x_31_);
lean_dec_ref(v___x_30_);
v_snd_37_ = lean_ctor_get(v_____x_35_, 1);
v_isSharedCheck_53_ = !lean_is_exclusive(v_____x_35_);
if (v_isSharedCheck_53_ == 0)
{
lean_object* v_unused_54_; 
v_unused_54_ = lean_ctor_get(v_____x_35_, 0);
lean_dec(v_unused_54_);
v___x_39_ = v_____x_35_;
v_isShared_40_ = v_isSharedCheck_53_;
goto v_resetjp_38_;
}
else
{
lean_inc(v_snd_37_);
lean_dec(v_____x_35_);
v___x_39_ = lean_box(0);
v_isShared_40_ = v_isSharedCheck_53_;
goto v_resetjp_38_;
}
v_resetjp_38_:
{
lean_object* v_a_41_; lean_object* v___x_43_; uint8_t v_isShared_44_; uint8_t v_isSharedCheck_52_; 
v_a_41_ = lean_ctor_get(v_fst_36_, 0);
v_isSharedCheck_52_ = !lean_is_exclusive(v_fst_36_);
if (v_isSharedCheck_52_ == 0)
{
v___x_43_ = v_fst_36_;
v_isShared_44_ = v_isSharedCheck_52_;
goto v_resetjp_42_;
}
else
{
lean_inc(v_a_41_);
lean_dec(v_fst_36_);
v___x_43_ = lean_box(0);
v_isShared_44_ = v_isSharedCheck_52_;
goto v_resetjp_42_;
}
v_resetjp_42_:
{
lean_object* v___x_46_; 
if (v_isShared_44_ == 0)
{
v___x_46_ = v___x_43_;
goto v_reusejp_45_;
}
else
{
lean_object* v_reuseFailAlloc_51_; 
v_reuseFailAlloc_51_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_51_, 0, v_a_41_);
v___x_46_ = v_reuseFailAlloc_51_;
goto v_reusejp_45_;
}
v_reusejp_45_:
{
lean_object* v___x_48_; 
if (v_isShared_40_ == 0)
{
lean_ctor_set(v___x_39_, 0, v___x_46_);
v___x_48_ = v___x_39_;
goto v_reusejp_47_;
}
else
{
lean_object* v_reuseFailAlloc_50_; 
v_reuseFailAlloc_50_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_50_, 0, v___x_46_);
lean_ctor_set(v_reuseFailAlloc_50_, 1, v_snd_37_);
v___x_48_ = v_reuseFailAlloc_50_;
goto v_reusejp_47_;
}
v_reusejp_47_:
{
lean_object* v___x_49_; 
v___x_49_ = lean_apply_2(v_toPure_29_, lean_box(0), v___x_48_);
return v___x_49_;
}
}
}
}
}
else
{
lean_object* v_snd_55_; lean_object* v___x_57_; uint8_t v_isShared_58_; uint8_t v_isSharedCheck_75_; 
v_snd_55_ = lean_ctor_get(v_____x_35_, 1);
v_isSharedCheck_75_ = !lean_is_exclusive(v_____x_35_);
if (v_isSharedCheck_75_ == 0)
{
lean_object* v_unused_76_; 
v_unused_76_ = lean_ctor_get(v_____x_35_, 0);
lean_dec(v_unused_76_);
v___x_57_ = v_____x_35_;
v_isShared_58_ = v_isSharedCheck_75_;
goto v_resetjp_56_;
}
else
{
lean_inc(v_snd_55_);
lean_dec(v_____x_35_);
v___x_57_ = lean_box(0);
v_isShared_58_ = v_isSharedCheck_75_;
goto v_resetjp_56_;
}
v_resetjp_56_:
{
lean_object* v_a_59_; uint8_t v___x_60_; 
v_a_59_ = lean_ctor_get(v_fst_36_, 0);
lean_inc(v_a_59_);
lean_dec_ref_known(v_fst_36_, 1);
lean_inc_ref(v_e_32_);
lean_inc_ref(v___x_31_);
lean_inc_ref(v___x_30_);
v___x_60_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_30_, v___x_31_, v_a_59_, v_e_32_);
lean_dec(v_a_59_);
if (v___x_60_ == 0)
{
lean_object* v___f_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_65_; 
lean_inc(v_toPure_29_);
v___f_61_ = lean_alloc_closure((void*)(l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__5), 2, 1);
lean_closure_set(v___f_61_, 0, v_toPure_29_);
v___x_62_ = lean_box(0);
v___x_63_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_30_, v___x_31_, v_snd_55_, v_e_32_, v___x_62_);
if (v_isShared_58_ == 0)
{
lean_ctor_set(v___x_57_, 1, v___x_63_);
lean_ctor_set(v___x_57_, 0, v___x_62_);
v___x_65_ = v___x_57_;
goto v_reusejp_64_;
}
else
{
lean_object* v_reuseFailAlloc_69_; 
v_reuseFailAlloc_69_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_69_, 0, v___x_62_);
lean_ctor_set(v_reuseFailAlloc_69_, 1, v___x_63_);
v___x_65_ = v_reuseFailAlloc_69_;
goto v_reusejp_64_;
}
v_reusejp_64_:
{
lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; 
v___x_66_ = lean_apply_2(v_toPure_29_, lean_box(0), v___x_65_);
lean_inc(v_toBind_33_);
v___x_67_ = lean_apply_4(v_toBind_33_, lean_box(0), lean_box(0), v___x_66_, v___f_61_);
v___x_68_ = lean_apply_4(v_toBind_33_, lean_box(0), lean_box(0), v___x_67_, v___f_34_);
return v___x_68_;
}
}
else
{
lean_object* v___x_70_; lean_object* v___x_72_; 
lean_dec(v___f_34_);
lean_dec(v_toBind_33_);
lean_dec_ref(v_e_32_);
lean_dec_ref(v___x_31_);
lean_dec_ref(v___x_30_);
v___x_70_ = ((lean_object*)(l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__6___closed__0));
if (v_isShared_58_ == 0)
{
lean_ctor_set(v___x_57_, 0, v___x_70_);
v___x_72_ = v___x_57_;
goto v_reusejp_71_;
}
else
{
lean_object* v_reuseFailAlloc_74_; 
v_reuseFailAlloc_74_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_74_, 0, v___x_70_);
lean_ctor_set(v_reuseFailAlloc_74_, 1, v_snd_55_);
v___x_72_ = v_reuseFailAlloc_74_;
goto v_reusejp_71_;
}
v_reusejp_71_:
{
lean_object* v___x_73_; 
v___x_73_ = lean_apply_2(v_toPure_29_, lean_box(0), v___x_72_);
return v___x_73_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___redArg___lam__0(lean_object* v_toApplicative_78_, lean_object* v_inst_79_, lean_object* v_inst_80_, lean_object* v_mvarId_81_, lean_object* v_____x_82_){
_start:
{
lean_object* v_fst_83_; 
v_fst_83_ = lean_ctor_get(v_____x_82_, 0);
lean_inc(v_fst_83_);
if (lean_obj_tag(v_fst_83_) == 0)
{
lean_object* v_snd_84_; lean_object* v___x_86_; uint8_t v_isShared_87_; uint8_t v_isSharedCheck_101_; 
lean_dec(v_mvarId_81_);
lean_dec_ref(v_inst_80_);
lean_dec_ref(v_inst_79_);
v_snd_84_ = lean_ctor_get(v_____x_82_, 1);
v_isSharedCheck_101_ = !lean_is_exclusive(v_____x_82_);
if (v_isSharedCheck_101_ == 0)
{
lean_object* v_unused_102_; 
v_unused_102_ = lean_ctor_get(v_____x_82_, 0);
lean_dec(v_unused_102_);
v___x_86_ = v_____x_82_;
v_isShared_87_ = v_isSharedCheck_101_;
goto v_resetjp_85_;
}
else
{
lean_inc(v_snd_84_);
lean_dec(v_____x_82_);
v___x_86_ = lean_box(0);
v_isShared_87_ = v_isSharedCheck_101_;
goto v_resetjp_85_;
}
v_resetjp_85_:
{
lean_object* v_a_88_; lean_object* v___x_90_; uint8_t v_isShared_91_; uint8_t v_isSharedCheck_100_; 
v_a_88_ = lean_ctor_get(v_fst_83_, 0);
v_isSharedCheck_100_ = !lean_is_exclusive(v_fst_83_);
if (v_isSharedCheck_100_ == 0)
{
v___x_90_ = v_fst_83_;
v_isShared_91_ = v_isSharedCheck_100_;
goto v_resetjp_89_;
}
else
{
lean_inc(v_a_88_);
lean_dec(v_fst_83_);
v___x_90_ = lean_box(0);
v_isShared_91_ = v_isSharedCheck_100_;
goto v_resetjp_89_;
}
v_resetjp_89_:
{
lean_object* v_toPure_92_; lean_object* v___x_94_; 
v_toPure_92_ = lean_ctor_get(v_toApplicative_78_, 1);
lean_inc(v_toPure_92_);
lean_dec_ref(v_toApplicative_78_);
if (v_isShared_91_ == 0)
{
v___x_94_ = v___x_90_;
goto v_reusejp_93_;
}
else
{
lean_object* v_reuseFailAlloc_99_; 
v_reuseFailAlloc_99_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_99_, 0, v_a_88_);
v___x_94_ = v_reuseFailAlloc_99_;
goto v_reusejp_93_;
}
v_reusejp_93_:
{
lean_object* v___x_96_; 
if (v_isShared_87_ == 0)
{
lean_ctor_set(v___x_86_, 0, v___x_94_);
v___x_96_ = v___x_86_;
goto v_reusejp_95_;
}
else
{
lean_object* v_reuseFailAlloc_98_; 
v_reuseFailAlloc_98_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_98_, 0, v___x_94_);
lean_ctor_set(v_reuseFailAlloc_98_, 1, v_snd_84_);
v___x_96_ = v_reuseFailAlloc_98_;
goto v_reusejp_95_;
}
v_reusejp_95_:
{
lean_object* v___x_97_; 
v___x_97_ = lean_apply_2(v_toPure_92_, lean_box(0), v___x_96_);
return v___x_97_;
}
}
}
}
}
else
{
lean_object* v_a_103_; 
v_a_103_ = lean_ctor_get(v_fst_83_, 0);
lean_inc(v_a_103_);
lean_dec_ref_known(v_fst_83_, 1);
if (lean_obj_tag(v_a_103_) == 0)
{
lean_object* v_snd_104_; lean_object* v___x_106_; uint8_t v_isShared_107_; uint8_t v_isSharedCheck_114_; 
lean_dec(v_mvarId_81_);
lean_dec_ref(v_inst_80_);
lean_dec_ref(v_inst_79_);
v_snd_104_ = lean_ctor_get(v_____x_82_, 1);
v_isSharedCheck_114_ = !lean_is_exclusive(v_____x_82_);
if (v_isSharedCheck_114_ == 0)
{
lean_object* v_unused_115_; 
v_unused_115_ = lean_ctor_get(v_____x_82_, 0);
lean_dec(v_unused_115_);
v___x_106_ = v_____x_82_;
v_isShared_107_ = v_isSharedCheck_114_;
goto v_resetjp_105_;
}
else
{
lean_inc(v_snd_104_);
lean_dec(v_____x_82_);
v___x_106_ = lean_box(0);
v_isShared_107_ = v_isSharedCheck_114_;
goto v_resetjp_105_;
}
v_resetjp_105_:
{
lean_object* v_toPure_108_; lean_object* v___x_109_; lean_object* v___x_111_; 
v_toPure_108_ = lean_ctor_get(v_toApplicative_78_, 1);
lean_inc(v_toPure_108_);
lean_dec_ref(v_toApplicative_78_);
v___x_109_ = ((lean_object*)(l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__6___closed__0));
if (v_isShared_107_ == 0)
{
lean_ctor_set(v___x_106_, 0, v___x_109_);
v___x_111_ = v___x_106_;
goto v_reusejp_110_;
}
else
{
lean_object* v_reuseFailAlloc_113_; 
v_reuseFailAlloc_113_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_113_, 0, v___x_109_);
lean_ctor_set(v_reuseFailAlloc_113_, 1, v_snd_104_);
v___x_111_ = v_reuseFailAlloc_113_;
goto v_reusejp_110_;
}
v_reusejp_110_:
{
lean_object* v___x_112_; 
v___x_112_ = lean_apply_2(v_toPure_108_, lean_box(0), v___x_111_);
return v___x_112_;
}
}
}
else
{
lean_object* v_val_116_; lean_object* v_snd_117_; lean_object* v_mvarIdPending_118_; lean_object* v___x_119_; 
lean_dec_ref(v_toApplicative_78_);
v_val_116_ = lean_ctor_get(v_a_103_, 0);
lean_inc(v_val_116_);
lean_dec_ref_known(v_a_103_, 1);
v_snd_117_ = lean_ctor_get(v_____x_82_, 1);
lean_inc(v_snd_117_);
lean_dec_ref(v_____x_82_);
v_mvarIdPending_118_ = lean_ctor_get(v_val_116_, 1);
lean_inc(v_mvarIdPending_118_);
lean_dec(v_val_116_);
v___x_119_ = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___redArg(v_inst_79_, v_inst_80_, v_mvarId_81_, v_mvarIdPending_118_, v_snd_117_);
return v___x_119_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___redArg___lam__1(lean_object* v_toApplicative_120_, lean_object* v___x_121_, lean_object* v___x_122_, lean_object* v_mvarId_x27_123_, lean_object* v_toBind_124_, lean_object* v___f_125_, lean_object* v_inst_126_, lean_object* v_inst_127_, lean_object* v_mvarId_128_, lean_object* v_____x_129_){
_start:
{
lean_object* v_fst_130_; 
v_fst_130_ = lean_ctor_get(v_____x_129_, 0);
lean_inc(v_fst_130_);
if (lean_obj_tag(v_fst_130_) == 0)
{
lean_object* v_snd_131_; lean_object* v___x_133_; uint8_t v_isShared_134_; uint8_t v_isSharedCheck_148_; 
lean_dec(v_mvarId_128_);
lean_dec_ref(v_inst_127_);
lean_dec_ref(v_inst_126_);
lean_dec(v___f_125_);
lean_dec(v_toBind_124_);
lean_dec(v_mvarId_x27_123_);
lean_dec_ref(v___x_122_);
lean_dec_ref(v___x_121_);
v_snd_131_ = lean_ctor_get(v_____x_129_, 1);
v_isSharedCheck_148_ = !lean_is_exclusive(v_____x_129_);
if (v_isSharedCheck_148_ == 0)
{
lean_object* v_unused_149_; 
v_unused_149_ = lean_ctor_get(v_____x_129_, 0);
lean_dec(v_unused_149_);
v___x_133_ = v_____x_129_;
v_isShared_134_ = v_isSharedCheck_148_;
goto v_resetjp_132_;
}
else
{
lean_inc(v_snd_131_);
lean_dec(v_____x_129_);
v___x_133_ = lean_box(0);
v_isShared_134_ = v_isSharedCheck_148_;
goto v_resetjp_132_;
}
v_resetjp_132_:
{
lean_object* v_a_135_; lean_object* v___x_137_; uint8_t v_isShared_138_; uint8_t v_isSharedCheck_147_; 
v_a_135_ = lean_ctor_get(v_fst_130_, 0);
v_isSharedCheck_147_ = !lean_is_exclusive(v_fst_130_);
if (v_isSharedCheck_147_ == 0)
{
v___x_137_ = v_fst_130_;
v_isShared_138_ = v_isSharedCheck_147_;
goto v_resetjp_136_;
}
else
{
lean_inc(v_a_135_);
lean_dec(v_fst_130_);
v___x_137_ = lean_box(0);
v_isShared_138_ = v_isSharedCheck_147_;
goto v_resetjp_136_;
}
v_resetjp_136_:
{
lean_object* v_toPure_139_; lean_object* v___x_141_; 
v_toPure_139_ = lean_ctor_get(v_toApplicative_120_, 1);
lean_inc(v_toPure_139_);
lean_dec_ref(v_toApplicative_120_);
if (v_isShared_138_ == 0)
{
v___x_141_ = v___x_137_;
goto v_reusejp_140_;
}
else
{
lean_object* v_reuseFailAlloc_146_; 
v_reuseFailAlloc_146_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_146_, 0, v_a_135_);
v___x_141_ = v_reuseFailAlloc_146_;
goto v_reusejp_140_;
}
v_reusejp_140_:
{
lean_object* v___x_143_; 
if (v_isShared_134_ == 0)
{
lean_ctor_set(v___x_133_, 0, v___x_141_);
v___x_143_ = v___x_133_;
goto v_reusejp_142_;
}
else
{
lean_object* v_reuseFailAlloc_145_; 
v_reuseFailAlloc_145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_145_, 0, v___x_141_);
lean_ctor_set(v_reuseFailAlloc_145_, 1, v_snd_131_);
v___x_143_ = v_reuseFailAlloc_145_;
goto v_reusejp_142_;
}
v_reusejp_142_:
{
lean_object* v___x_144_; 
v___x_144_ = lean_apply_2(v_toPure_139_, lean_box(0), v___x_143_);
return v___x_144_;
}
}
}
}
}
else
{
lean_object* v_a_150_; 
lean_dec_ref(v_toApplicative_120_);
v_a_150_ = lean_ctor_get(v_fst_130_, 0);
lean_inc(v_a_150_);
lean_dec_ref_known(v_fst_130_, 1);
if (lean_obj_tag(v_a_150_) == 0)
{
lean_object* v_snd_151_; lean_object* v___x_4651__overap_152_; lean_object* v___x_153_; lean_object* v___x_154_; 
lean_dec(v_mvarId_128_);
lean_dec_ref(v_inst_127_);
lean_dec_ref(v_inst_126_);
v_snd_151_ = lean_ctor_get(v_____x_129_, 1);
lean_inc(v_snd_151_);
lean_dec_ref(v_____x_129_);
v___x_4651__overap_152_ = l_Lean_getDelayedMVarAssignment_x3f___redArg(v___x_121_, v___x_122_, v_mvarId_x27_123_);
v___x_153_ = lean_apply_1(v___x_4651__overap_152_, v_snd_151_);
v___x_154_ = lean_apply_4(v_toBind_124_, lean_box(0), lean_box(0), v___x_153_, v___f_125_);
return v___x_154_;
}
else
{
lean_object* v_snd_155_; lean_object* v_val_156_; lean_object* v___x_157_; 
lean_dec(v___f_125_);
lean_dec(v_toBind_124_);
lean_dec(v_mvarId_x27_123_);
lean_dec_ref(v___x_122_);
lean_dec_ref(v___x_121_);
v_snd_155_ = lean_ctor_get(v_____x_129_, 1);
lean_inc(v_snd_155_);
lean_dec_ref(v_____x_129_);
v_val_156_ = lean_ctor_get(v_a_150_, 0);
lean_inc(v_val_156_);
lean_dec_ref_known(v_a_150_, 1);
v___x_157_ = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg(v_inst_126_, v_inst_127_, v_mvarId_128_, v_val_156_, v_snd_155_);
return v___x_157_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___redArg(lean_object* v_inst_160_, lean_object* v_inst_161_, lean_object* v_mvarId_162_, lean_object* v_mvarId_x27_163_, lean_object* v_a_164_){
_start:
{
lean_object* v___f_165_; lean_object* v___f_166_; lean_object* v___f_167_; lean_object* v___f_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___f_175_; lean_object* v___f_176_; lean_object* v___f_177_; lean_object* v___f_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v_getMCtx_185_; lean_object* v_modifyMCtx_186_; uint8_t v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___f_190_; lean_object* v___x_191_; lean_object* v___f_192_; lean_object* v___f_193_; lean_object* v___x_194_; lean_object* v___x_195_; 
lean_inc_ref_n(v_inst_160_, 10);
v___f_165_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_165_, 0, v_inst_160_);
v___f_166_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_166_, 0, v_inst_160_);
v___f_167_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_167_, 0, v_inst_160_);
v___f_168_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_168_, 0, v_inst_160_);
v___x_169_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_169_, 0, lean_box(0));
lean_closure_set(v___x_169_, 1, lean_box(0));
lean_closure_set(v___x_169_, 2, v_inst_160_);
v___x_170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_170_, 0, v___x_169_);
lean_ctor_set(v___x_170_, 1, v___f_165_);
v___x_171_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_171_, 0, lean_box(0));
lean_closure_set(v___x_171_, 1, lean_box(0));
lean_closure_set(v___x_171_, 2, v_inst_160_);
v___x_172_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_172_, 0, v___x_170_);
lean_ctor_set(v___x_172_, 1, v___x_171_);
lean_ctor_set(v___x_172_, 2, v___f_166_);
lean_ctor_set(v___x_172_, 3, v___f_167_);
lean_ctor_set(v___x_172_, 4, v___f_168_);
v___x_173_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_173_, 0, lean_box(0));
lean_closure_set(v___x_173_, 1, lean_box(0));
lean_closure_set(v___x_173_, 2, v_inst_160_);
v___x_174_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_174_, 0, v___x_172_);
lean_ctor_set(v___x_174_, 1, v___x_173_);
lean_inc_ref_n(v___x_174_, 7);
v___f_175_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_175_, 0, v___x_174_);
v___f_176_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__4), 5, 1);
lean_closure_set(v___f_176_, 0, v___x_174_);
v___f_177_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__7), 5, 1);
lean_closure_set(v___f_177_, 0, v___x_174_);
v___f_178_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__9), 5, 1);
lean_closure_set(v___f_178_, 0, v___x_174_);
v___x_179_ = lean_alloc_closure((void*)(l_ExceptT_map), 7, 3);
lean_closure_set(v___x_179_, 0, lean_box(0));
lean_closure_set(v___x_179_, 1, lean_box(0));
lean_closure_set(v___x_179_, 2, v___x_174_);
v___x_180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_180_, 0, v___x_179_);
lean_ctor_set(v___x_180_, 1, v___f_175_);
v___x_181_ = lean_alloc_closure((void*)(l_ExceptT_pure), 5, 3);
lean_closure_set(v___x_181_, 0, lean_box(0));
lean_closure_set(v___x_181_, 1, lean_box(0));
lean_closure_set(v___x_181_, 2, v___x_174_);
v___x_182_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_182_, 0, v___x_180_);
lean_ctor_set(v___x_182_, 1, v___x_181_);
lean_ctor_set(v___x_182_, 2, v___f_176_);
lean_ctor_set(v___x_182_, 3, v___f_177_);
lean_ctor_set(v___x_182_, 4, v___f_178_);
v___x_183_ = lean_alloc_closure((void*)(l_ExceptT_bind), 7, 3);
lean_closure_set(v___x_183_, 0, lean_box(0));
lean_closure_set(v___x_183_, 1, lean_box(0));
lean_closure_set(v___x_183_, 2, v___x_174_);
v___x_184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_184_, 0, v___x_182_);
lean_ctor_set(v___x_184_, 1, v___x_183_);
v_getMCtx_185_ = lean_ctor_get(v_inst_161_, 0);
v_modifyMCtx_186_ = lean_ctor_get(v_inst_161_, 1);
v___x_187_ = l_Lean_instBEqMVarId_beq(v_mvarId_162_, v_mvarId_x27_163_);
v___x_188_ = lean_alloc_closure((void*)(l_ExceptT_lift), 5, 3);
lean_closure_set(v___x_188_, 0, lean_box(0));
lean_closure_set(v___x_188_, 1, lean_box(0));
lean_closure_set(v___x_188_, 2, v___x_174_);
v___x_189_ = lean_alloc_closure((void*)(l_StateT_lift), 6, 3);
lean_closure_set(v___x_189_, 0, lean_box(0));
lean_closure_set(v___x_189_, 1, lean_box(0));
lean_closure_set(v___x_189_, 2, v_inst_160_);
lean_inc(v_modifyMCtx_186_);
v___f_190_ = lean_alloc_closure((void*)(l_Lean_instMonadMCtxOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_190_, 0, v_modifyMCtx_186_);
lean_closure_set(v___f_190_, 1, v___x_189_);
lean_inc(v_getMCtx_185_);
v___x_191_ = lean_alloc_closure((void*)(l_StateT_lift), 6, 5);
lean_closure_set(v___x_191_, 0, lean_box(0));
lean_closure_set(v___x_191_, 1, lean_box(0));
lean_closure_set(v___x_191_, 2, v_inst_160_);
lean_closure_set(v___x_191_, 3, lean_box(0));
lean_closure_set(v___x_191_, 4, v_getMCtx_185_);
v___f_192_ = lean_alloc_closure((void*)(l_Lean_instMonadMCtxOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_192_, 0, v___f_190_);
lean_closure_set(v___f_192_, 1, v___x_188_);
v___f_193_ = ((lean_object*)(l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___redArg___closed__0));
v___x_194_ = lean_alloc_closure((void*)(l_StateT_map), 8, 7);
lean_closure_set(v___x_194_, 0, lean_box(0));
lean_closure_set(v___x_194_, 1, lean_box(0));
lean_closure_set(v___x_194_, 2, v_inst_160_);
lean_closure_set(v___x_194_, 3, lean_box(0));
lean_closure_set(v___x_194_, 4, lean_box(0));
lean_closure_set(v___x_194_, 5, v___f_193_);
lean_closure_set(v___x_194_, 6, v___x_191_);
v___x_195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_195_, 0, v___x_194_);
lean_ctor_set(v___x_195_, 1, v___f_192_);
if (v___x_187_ == 0)
{
lean_object* v_toApplicative_196_; lean_object* v_toBind_197_; lean_object* v___f_198_; lean_object* v___f_199_; lean_object* v___x_4607__overap_200_; lean_object* v___x_201_; lean_object* v___x_202_; 
v_toApplicative_196_ = lean_ctor_get(v_inst_160_, 0);
lean_inc_ref_n(v_toApplicative_196_, 2);
v_toBind_197_ = lean_ctor_get(v_inst_160_, 1);
lean_inc_n(v_toBind_197_, 2);
lean_inc(v_mvarId_162_);
lean_inc_ref(v_inst_161_);
lean_inc_ref(v_inst_160_);
v___f_198_ = lean_alloc_closure((void*)(l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___redArg___lam__0), 5, 4);
lean_closure_set(v___f_198_, 0, v_toApplicative_196_);
lean_closure_set(v___f_198_, 1, v_inst_160_);
lean_closure_set(v___f_198_, 2, v_inst_161_);
lean_closure_set(v___f_198_, 3, v_mvarId_162_);
lean_inc(v_mvarId_x27_163_);
lean_inc_ref(v___x_195_);
lean_inc_ref(v___x_184_);
v___f_199_ = lean_alloc_closure((void*)(l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___redArg___lam__1), 10, 9);
lean_closure_set(v___f_199_, 0, v_toApplicative_196_);
lean_closure_set(v___f_199_, 1, v___x_184_);
lean_closure_set(v___f_199_, 2, v___x_195_);
lean_closure_set(v___f_199_, 3, v_mvarId_x27_163_);
lean_closure_set(v___f_199_, 4, v_toBind_197_);
lean_closure_set(v___f_199_, 5, v___f_198_);
lean_closure_set(v___f_199_, 6, v_inst_160_);
lean_closure_set(v___f_199_, 7, v_inst_161_);
lean_closure_set(v___f_199_, 8, v_mvarId_162_);
v___x_4607__overap_200_ = l_Lean_getExprMVarAssignment_x3f___redArg(v___x_184_, v___x_195_, v_mvarId_x27_163_);
v___x_201_ = lean_apply_1(v___x_4607__overap_200_, v_a_164_);
v___x_202_ = lean_apply_4(v_toBind_197_, lean_box(0), lean_box(0), v___x_201_, v___f_199_);
return v___x_202_;
}
else
{
lean_object* v_toApplicative_203_; lean_object* v___x_205_; uint8_t v_isShared_206_; uint8_t v_isSharedCheck_213_; 
lean_dec_ref_known(v___x_195_, 2);
lean_dec_ref_known(v___x_184_, 2);
lean_dec(v_mvarId_x27_163_);
lean_dec(v_mvarId_162_);
lean_dec_ref(v_inst_161_);
v_toApplicative_203_ = lean_ctor_get(v_inst_160_, 0);
v_isSharedCheck_213_ = !lean_is_exclusive(v_inst_160_);
if (v_isSharedCheck_213_ == 0)
{
lean_object* v_unused_214_; 
v_unused_214_ = lean_ctor_get(v_inst_160_, 1);
lean_dec(v_unused_214_);
v___x_205_ = v_inst_160_;
v_isShared_206_ = v_isSharedCheck_213_;
goto v_resetjp_204_;
}
else
{
lean_inc(v_toApplicative_203_);
lean_dec(v_inst_160_);
v___x_205_ = lean_box(0);
v_isShared_206_ = v_isSharedCheck_213_;
goto v_resetjp_204_;
}
v_resetjp_204_:
{
lean_object* v_toPure_207_; lean_object* v___x_208_; lean_object* v___x_210_; 
v_toPure_207_ = lean_ctor_get(v_toApplicative_203_, 1);
lean_inc(v_toPure_207_);
lean_dec_ref(v_toApplicative_203_);
v___x_208_ = ((lean_object*)(l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___redArg___closed__1));
if (v_isShared_206_ == 0)
{
lean_ctor_set(v___x_205_, 1, v_a_164_);
lean_ctor_set(v___x_205_, 0, v___x_208_);
v___x_210_ = v___x_205_;
goto v_reusejp_209_;
}
else
{
lean_object* v_reuseFailAlloc_212_; 
v_reuseFailAlloc_212_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_212_, 0, v___x_208_);
lean_ctor_set(v_reuseFailAlloc_212_, 1, v_a_164_);
v___x_210_ = v_reuseFailAlloc_212_;
goto v_reusejp_209_;
}
v_reusejp_209_:
{
lean_object* v___x_211_; 
v___x_211_ = lean_apply_2(v_toPure_207_, lean_box(0), v___x_210_);
return v___x_211_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__1(lean_object* v_toPure_215_, lean_object* v_inst_216_, lean_object* v_inst_217_, lean_object* v_mvarId_218_, lean_object* v_arg_219_, lean_object* v_____x_220_){
_start:
{
lean_object* v_fst_221_; 
v_fst_221_ = lean_ctor_get(v_____x_220_, 0);
if (lean_obj_tag(v_fst_221_) == 0)
{
lean_object* v___x_222_; 
lean_dec_ref(v_arg_219_);
lean_dec(v_mvarId_218_);
lean_dec_ref(v_inst_217_);
lean_dec_ref(v_inst_216_);
v___x_222_ = lean_apply_2(v_toPure_215_, lean_box(0), v_____x_220_);
return v___x_222_;
}
else
{
lean_object* v_snd_223_; lean_object* v___x_224_; 
lean_dec(v_toPure_215_);
v_snd_223_ = lean_ctor_get(v_____x_220_, 1);
lean_inc(v_snd_223_);
lean_dec_ref(v_____x_220_);
v___x_224_ = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg(v_inst_216_, v_inst_217_, v_mvarId_218_, v_arg_219_, v_snd_223_);
return v___x_224_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__2(lean_object* v_toPure_225_, lean_object* v_inst_226_, lean_object* v_inst_227_, lean_object* v_mvarId_228_, lean_object* v_body_229_, lean_object* v_____x_230_){
_start:
{
lean_object* v_fst_231_; 
v_fst_231_ = lean_ctor_get(v_____x_230_, 0);
if (lean_obj_tag(v_fst_231_) == 0)
{
lean_object* v___x_232_; 
lean_dec_ref(v_body_229_);
lean_dec(v_mvarId_228_);
lean_dec_ref(v_inst_227_);
lean_dec_ref(v_inst_226_);
v___x_232_ = lean_apply_2(v_toPure_225_, lean_box(0), v_____x_230_);
return v___x_232_;
}
else
{
lean_object* v_snd_233_; lean_object* v___x_234_; 
lean_dec(v_toPure_225_);
v_snd_233_ = lean_ctor_get(v_____x_230_, 1);
lean_inc(v_snd_233_);
lean_dec_ref(v_____x_230_);
v___x_234_ = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg(v_inst_226_, v_inst_227_, v_mvarId_228_, v_body_229_, v_snd_233_);
return v___x_234_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__3(lean_object* v_toPure_235_, lean_object* v_inst_236_, lean_object* v_inst_237_, lean_object* v_mvarId_238_, lean_object* v_value_239_, lean_object* v_toBind_240_, lean_object* v___f_241_, lean_object* v_____x_242_){
_start:
{
lean_object* v_fst_243_; 
v_fst_243_ = lean_ctor_get(v_____x_242_, 0);
if (lean_obj_tag(v_fst_243_) == 0)
{
lean_object* v___x_244_; 
lean_dec(v___f_241_);
lean_dec(v_toBind_240_);
lean_dec_ref(v_value_239_);
lean_dec(v_mvarId_238_);
lean_dec_ref(v_inst_237_);
lean_dec_ref(v_inst_236_);
v___x_244_ = lean_apply_2(v_toPure_235_, lean_box(0), v_____x_242_);
return v___x_244_;
}
else
{
lean_object* v_snd_245_; lean_object* v___x_246_; lean_object* v___x_247_; 
lean_dec(v_toPure_235_);
v_snd_245_ = lean_ctor_get(v_____x_242_, 1);
lean_inc(v_snd_245_);
lean_dec_ref(v_____x_242_);
v___x_246_ = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg(v_inst_236_, v_inst_237_, v_mvarId_238_, v_value_239_, v_snd_245_);
v___x_247_ = lean_apply_4(v_toBind_240_, lean_box(0), lean_box(0), v___x_246_, v___f_241_);
return v___x_247_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__4(lean_object* v_toPure_248_, lean_object* v_inst_249_, lean_object* v_inst_250_, lean_object* v_mvarId_251_, lean_object* v_toBind_252_, lean_object* v_e_253_, lean_object* v_____x_254_){
_start:
{
lean_object* v_d_256_; lean_object* v_b_257_; lean_object* v___y_258_; lean_object* v_fst_262_; 
v_fst_262_ = lean_ctor_get(v_____x_254_, 0);
if (lean_obj_tag(v_fst_262_) == 0)
{
lean_object* v___x_263_; 
lean_dec_ref(v_e_253_);
lean_dec(v_toBind_252_);
lean_dec(v_mvarId_251_);
lean_dec_ref(v_inst_250_);
lean_dec_ref(v_inst_249_);
v___x_263_ = lean_apply_2(v_toPure_248_, lean_box(0), v_____x_254_);
return v___x_263_;
}
else
{
switch(lean_obj_tag(v_e_253_))
{
case 2:
{
lean_object* v_snd_264_; lean_object* v_mvarId_265_; lean_object* v___x_266_; 
lean_dec(v_toBind_252_);
lean_dec(v_toPure_248_);
v_snd_264_ = lean_ctor_get(v_____x_254_, 1);
lean_inc(v_snd_264_);
lean_dec_ref(v_____x_254_);
v_mvarId_265_ = lean_ctor_get(v_e_253_, 0);
lean_inc(v_mvarId_265_);
lean_dec_ref_known(v_e_253_, 1);
v___x_266_ = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___redArg(v_inst_249_, v_inst_250_, v_mvarId_251_, v_mvarId_265_, v_snd_264_);
return v___x_266_;
}
case 5:
{
lean_object* v_snd_267_; lean_object* v_fn_268_; lean_object* v_arg_269_; lean_object* v___f_270_; lean_object* v___x_271_; lean_object* v___x_272_; 
v_snd_267_ = lean_ctor_get(v_____x_254_, 1);
lean_inc(v_snd_267_);
lean_dec_ref(v_____x_254_);
v_fn_268_ = lean_ctor_get(v_e_253_, 0);
lean_inc_ref(v_fn_268_);
v_arg_269_ = lean_ctor_get(v_e_253_, 1);
lean_inc_ref(v_arg_269_);
lean_dec_ref_known(v_e_253_, 2);
lean_inc(v_mvarId_251_);
lean_inc_ref(v_inst_250_);
lean_inc_ref(v_inst_249_);
v___f_270_ = lean_alloc_closure((void*)(l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__1), 6, 5);
lean_closure_set(v___f_270_, 0, v_toPure_248_);
lean_closure_set(v___f_270_, 1, v_inst_249_);
lean_closure_set(v___f_270_, 2, v_inst_250_);
lean_closure_set(v___f_270_, 3, v_mvarId_251_);
lean_closure_set(v___f_270_, 4, v_arg_269_);
v___x_271_ = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg(v_inst_249_, v_inst_250_, v_mvarId_251_, v_fn_268_, v_snd_267_);
v___x_272_ = lean_apply_4(v_toBind_252_, lean_box(0), lean_box(0), v___x_271_, v___f_270_);
return v___x_272_;
}
case 6:
{
lean_object* v_snd_273_; lean_object* v_binderType_274_; lean_object* v_body_275_; 
v_snd_273_ = lean_ctor_get(v_____x_254_, 1);
lean_inc(v_snd_273_);
lean_dec_ref(v_____x_254_);
v_binderType_274_ = lean_ctor_get(v_e_253_, 1);
lean_inc_ref(v_binderType_274_);
v_body_275_ = lean_ctor_get(v_e_253_, 2);
lean_inc_ref(v_body_275_);
lean_dec_ref_known(v_e_253_, 3);
v_d_256_ = v_binderType_274_;
v_b_257_ = v_body_275_;
v___y_258_ = v_snd_273_;
goto v___jp_255_;
}
case 7:
{
lean_object* v_snd_276_; lean_object* v_binderType_277_; lean_object* v_body_278_; 
v_snd_276_ = lean_ctor_get(v_____x_254_, 1);
lean_inc(v_snd_276_);
lean_dec_ref(v_____x_254_);
v_binderType_277_ = lean_ctor_get(v_e_253_, 1);
lean_inc_ref(v_binderType_277_);
v_body_278_ = lean_ctor_get(v_e_253_, 2);
lean_inc_ref(v_body_278_);
lean_dec_ref_known(v_e_253_, 3);
v_d_256_ = v_binderType_277_;
v_b_257_ = v_body_278_;
v___y_258_ = v_snd_276_;
goto v___jp_255_;
}
case 8:
{
lean_object* v_snd_279_; lean_object* v_type_280_; lean_object* v_value_281_; lean_object* v_body_282_; lean_object* v___f_283_; lean_object* v___f_284_; lean_object* v___x_285_; lean_object* v___x_286_; 
v_snd_279_ = lean_ctor_get(v_____x_254_, 1);
lean_inc(v_snd_279_);
lean_dec_ref(v_____x_254_);
v_type_280_ = lean_ctor_get(v_e_253_, 1);
lean_inc_ref(v_type_280_);
v_value_281_ = lean_ctor_get(v_e_253_, 2);
lean_inc_ref(v_value_281_);
v_body_282_ = lean_ctor_get(v_e_253_, 3);
lean_inc_ref(v_body_282_);
lean_dec_ref_known(v_e_253_, 4);
lean_inc_n(v_mvarId_251_, 2);
lean_inc_ref_n(v_inst_250_, 2);
lean_inc_ref_n(v_inst_249_, 2);
lean_inc(v_toPure_248_);
v___f_283_ = lean_alloc_closure((void*)(l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__2), 6, 5);
lean_closure_set(v___f_283_, 0, v_toPure_248_);
lean_closure_set(v___f_283_, 1, v_inst_249_);
lean_closure_set(v___f_283_, 2, v_inst_250_);
lean_closure_set(v___f_283_, 3, v_mvarId_251_);
lean_closure_set(v___f_283_, 4, v_body_282_);
lean_inc(v_toBind_252_);
v___f_284_ = lean_alloc_closure((void*)(l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__3), 8, 7);
lean_closure_set(v___f_284_, 0, v_toPure_248_);
lean_closure_set(v___f_284_, 1, v_inst_249_);
lean_closure_set(v___f_284_, 2, v_inst_250_);
lean_closure_set(v___f_284_, 3, v_mvarId_251_);
lean_closure_set(v___f_284_, 4, v_value_281_);
lean_closure_set(v___f_284_, 5, v_toBind_252_);
lean_closure_set(v___f_284_, 6, v___f_283_);
v___x_285_ = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg(v_inst_249_, v_inst_250_, v_mvarId_251_, v_type_280_, v_snd_279_);
v___x_286_ = lean_apply_4(v_toBind_252_, lean_box(0), lean_box(0), v___x_285_, v___f_284_);
return v___x_286_;
}
case 10:
{
lean_object* v_snd_287_; lean_object* v_expr_288_; lean_object* v___x_289_; 
lean_dec(v_toBind_252_);
lean_dec(v_toPure_248_);
v_snd_287_ = lean_ctor_get(v_____x_254_, 1);
lean_inc(v_snd_287_);
lean_dec_ref(v_____x_254_);
v_expr_288_ = lean_ctor_get(v_e_253_, 1);
lean_inc_ref(v_expr_288_);
lean_dec_ref_known(v_e_253_, 2);
v___x_289_ = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg(v_inst_249_, v_inst_250_, v_mvarId_251_, v_expr_288_, v_snd_287_);
return v___x_289_;
}
case 11:
{
lean_object* v_snd_290_; lean_object* v_struct_291_; lean_object* v___x_292_; 
lean_dec(v_toBind_252_);
lean_dec(v_toPure_248_);
v_snd_290_ = lean_ctor_get(v_____x_254_, 1);
lean_inc(v_snd_290_);
lean_dec_ref(v_____x_254_);
v_struct_291_ = lean_ctor_get(v_e_253_, 2);
lean_inc_ref(v_struct_291_);
lean_dec_ref_known(v_e_253_, 3);
v___x_292_ = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg(v_inst_249_, v_inst_250_, v_mvarId_251_, v_struct_291_, v_snd_290_);
return v___x_292_;
}
default: 
{
lean_object* v_snd_293_; lean_object* v___x_295_; uint8_t v_isShared_296_; uint8_t v_isSharedCheck_302_; 
lean_dec_ref(v_e_253_);
lean_dec(v_toBind_252_);
lean_dec(v_mvarId_251_);
lean_dec_ref(v_inst_250_);
lean_dec_ref(v_inst_249_);
v_snd_293_ = lean_ctor_get(v_____x_254_, 1);
v_isSharedCheck_302_ = !lean_is_exclusive(v_____x_254_);
if (v_isSharedCheck_302_ == 0)
{
lean_object* v_unused_303_; 
v_unused_303_ = lean_ctor_get(v_____x_254_, 0);
lean_dec(v_unused_303_);
v___x_295_ = v_____x_254_;
v_isShared_296_ = v_isSharedCheck_302_;
goto v_resetjp_294_;
}
else
{
lean_inc(v_snd_293_);
lean_dec(v_____x_254_);
v___x_295_ = lean_box(0);
v_isShared_296_ = v_isSharedCheck_302_;
goto v_resetjp_294_;
}
v_resetjp_294_:
{
lean_object* v___x_297_; lean_object* v___x_299_; 
v___x_297_ = ((lean_object*)(l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__6___closed__0));
if (v_isShared_296_ == 0)
{
lean_ctor_set(v___x_295_, 0, v___x_297_);
v___x_299_ = v___x_295_;
goto v_reusejp_298_;
}
else
{
lean_object* v_reuseFailAlloc_301_; 
v_reuseFailAlloc_301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_301_, 0, v___x_297_);
lean_ctor_set(v_reuseFailAlloc_301_, 1, v_snd_293_);
v___x_299_ = v_reuseFailAlloc_301_;
goto v_reusejp_298_;
}
v_reusejp_298_:
{
lean_object* v___x_300_; 
v___x_300_ = lean_apply_2(v_toPure_248_, lean_box(0), v___x_299_);
return v___x_300_;
}
}
}
}
}
v___jp_255_:
{
lean_object* v___f_259_; lean_object* v___x_260_; lean_object* v___x_261_; 
lean_inc(v_mvarId_251_);
lean_inc_ref(v_inst_250_);
lean_inc_ref(v_inst_249_);
v___f_259_ = lean_alloc_closure((void*)(l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__0), 6, 5);
lean_closure_set(v___f_259_, 0, v_toPure_248_);
lean_closure_set(v___f_259_, 1, v_inst_249_);
lean_closure_set(v___f_259_, 2, v_inst_250_);
lean_closure_set(v___f_259_, 3, v_mvarId_251_);
lean_closure_set(v___f_259_, 4, v_b_257_);
v___x_260_ = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg(v_inst_249_, v_inst_250_, v_mvarId_251_, v_d_256_, v___y_258_);
v___x_261_ = lean_apply_4(v_toBind_252_, lean_box(0), lean_box(0), v___x_260_, v___f_259_);
return v___x_261_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg(lean_object* v_inst_306_, lean_object* v_inst_307_, lean_object* v_mvarId_308_, lean_object* v_e_309_, lean_object* v_a_310_){
_start:
{
uint8_t v___x_311_; 
v___x_311_ = l_Lean_Expr_hasExprMVar(v_e_309_);
if (v___x_311_ == 0)
{
lean_object* v_toApplicative_312_; lean_object* v___x_314_; uint8_t v_isShared_315_; uint8_t v_isSharedCheck_322_; 
lean_dec_ref(v_e_309_);
lean_dec(v_mvarId_308_);
lean_dec_ref(v_inst_307_);
v_toApplicative_312_ = lean_ctor_get(v_inst_306_, 0);
v_isSharedCheck_322_ = !lean_is_exclusive(v_inst_306_);
if (v_isSharedCheck_322_ == 0)
{
lean_object* v_unused_323_; 
v_unused_323_ = lean_ctor_get(v_inst_306_, 1);
lean_dec(v_unused_323_);
v___x_314_ = v_inst_306_;
v_isShared_315_ = v_isSharedCheck_322_;
goto v_resetjp_313_;
}
else
{
lean_inc(v_toApplicative_312_);
lean_dec(v_inst_306_);
v___x_314_ = lean_box(0);
v_isShared_315_ = v_isSharedCheck_322_;
goto v_resetjp_313_;
}
v_resetjp_313_:
{
lean_object* v_toPure_316_; lean_object* v___x_317_; lean_object* v___x_319_; 
v_toPure_316_ = lean_ctor_get(v_toApplicative_312_, 1);
lean_inc(v_toPure_316_);
lean_dec_ref(v_toApplicative_312_);
v___x_317_ = ((lean_object*)(l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__6___closed__0));
if (v_isShared_315_ == 0)
{
lean_ctor_set(v___x_314_, 1, v_a_310_);
lean_ctor_set(v___x_314_, 0, v___x_317_);
v___x_319_ = v___x_314_;
goto v_reusejp_318_;
}
else
{
lean_object* v_reuseFailAlloc_321_; 
v_reuseFailAlloc_321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_321_, 0, v___x_317_);
lean_ctor_set(v_reuseFailAlloc_321_, 1, v_a_310_);
v___x_319_ = v_reuseFailAlloc_321_;
goto v_reusejp_318_;
}
v_reusejp_318_:
{
lean_object* v___x_320_; 
v___x_320_ = lean_apply_2(v_toPure_316_, lean_box(0), v___x_319_);
return v___x_320_;
}
}
}
else
{
lean_object* v_toApplicative_324_; lean_object* v_toBind_325_; lean_object* v_toPure_326_; lean_object* v___f_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___f_330_; lean_object* v___f_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; 
v_toApplicative_324_ = lean_ctor_get(v_inst_306_, 0);
v_toBind_325_ = lean_ctor_get(v_inst_306_, 1);
lean_inc_n(v_toBind_325_, 4);
v_toPure_326_ = lean_ctor_get(v_toApplicative_324_, 1);
lean_inc_n(v_toPure_326_, 4);
lean_inc_ref(v_e_309_);
v___f_327_ = lean_alloc_closure((void*)(l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__4), 7, 6);
lean_closure_set(v___f_327_, 0, v_toPure_326_);
lean_closure_set(v___f_327_, 1, v_inst_306_);
lean_closure_set(v___f_327_, 2, v_inst_307_);
lean_closure_set(v___f_327_, 3, v_mvarId_308_);
lean_closure_set(v___f_327_, 4, v_toBind_325_);
lean_closure_set(v___f_327_, 5, v_e_309_);
v___x_328_ = ((lean_object*)(l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___closed__0));
v___x_329_ = ((lean_object*)(l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___closed__1));
v___f_330_ = lean_alloc_closure((void*)(l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__6), 7, 6);
lean_closure_set(v___f_330_, 0, v_toPure_326_);
lean_closure_set(v___f_330_, 1, v___x_328_);
lean_closure_set(v___f_330_, 2, v___x_329_);
lean_closure_set(v___f_330_, 3, v_e_309_);
lean_closure_set(v___f_330_, 4, v_toBind_325_);
lean_closure_set(v___f_330_, 5, v___f_327_);
v___f_331_ = lean_alloc_closure((void*)(l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__7), 2, 1);
lean_closure_set(v___f_331_, 0, v_toPure_326_);
lean_inc_ref(v_a_310_);
v___x_332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_332_, 0, v_a_310_);
lean_ctor_set(v___x_332_, 1, v_a_310_);
v___x_333_ = lean_apply_2(v_toPure_326_, lean_box(0), v___x_332_);
v___x_334_ = lean_apply_4(v_toBind_325_, lean_box(0), lean_box(0), v___x_333_, v___f_331_);
v___x_335_ = lean_apply_4(v_toBind_325_, lean_box(0), lean_box(0), v___x_334_, v___f_330_);
return v___x_335_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg___lam__0(lean_object* v_toPure_336_, lean_object* v_inst_337_, lean_object* v_inst_338_, lean_object* v_mvarId_339_, lean_object* v_b_340_, lean_object* v_____x_341_){
_start:
{
lean_object* v_fst_342_; 
v_fst_342_ = lean_ctor_get(v_____x_341_, 0);
if (lean_obj_tag(v_fst_342_) == 0)
{
lean_object* v___x_343_; 
lean_dec_ref(v_b_340_);
lean_dec(v_mvarId_339_);
lean_dec_ref(v_inst_338_);
lean_dec_ref(v_inst_337_);
v___x_343_ = lean_apply_2(v_toPure_336_, lean_box(0), v_____x_341_);
return v___x_343_;
}
else
{
lean_object* v_snd_344_; lean_object* v___x_345_; 
lean_dec(v_toPure_336_);
v_snd_344_ = lean_ctor_get(v_____x_341_, 1);
lean_inc(v_snd_344_);
lean_dec_ref(v_____x_341_);
v___x_345_ = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg(v_inst_337_, v_inst_338_, v_mvarId_339_, v_b_340_, v_snd_344_);
return v___x_345_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar(lean_object* v_m_346_, lean_object* v_inst_347_, lean_object* v_inst_348_, lean_object* v_mvarId_349_, lean_object* v_mvarId_x27_350_, lean_object* v_a_351_){
_start:
{
lean_object* v___x_352_; 
v___x_352_ = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___redArg(v_inst_347_, v_inst_348_, v_mvarId_349_, v_mvarId_x27_350_, v_a_351_);
return v___x_352_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit(lean_object* v_m_353_, lean_object* v_inst_354_, lean_object* v_inst_355_, lean_object* v_mvarId_356_, lean_object* v_e_357_, lean_object* v_a_358_){
_start:
{
lean_object* v___x_359_; 
v___x_359_ = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg(v_inst_354_, v_inst_355_, v_mvarId_356_, v_e_357_, v_a_358_);
return v___x_359_;
}
}
LEAN_EXPORT lean_object* l_Lean_occursCheck___redArg___lam__0(lean_object* v_toPure_360_, uint8_t v___y_361_, uint8_t v___x_362_, lean_object* v_____do__lift_363_){
_start:
{
lean_object* v_fst_364_; 
v_fst_364_ = lean_ctor_get(v_____do__lift_363_, 0);
if (lean_obj_tag(v_fst_364_) == 0)
{
lean_object* v___x_365_; lean_object* v___x_366_; 
v___x_365_ = lean_box(v___y_361_);
v___x_366_ = lean_apply_2(v_toPure_360_, lean_box(0), v___x_365_);
return v___x_366_;
}
else
{
lean_object* v___x_367_; lean_object* v___x_368_; 
v___x_367_ = lean_box(v___x_362_);
v___x_368_ = lean_apply_2(v_toPure_360_, lean_box(0), v___x_367_);
return v___x_368_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_occursCheck___redArg___lam__0___boxed(lean_object* v_toPure_369_, lean_object* v___y_370_, lean_object* v___x_371_, lean_object* v_____do__lift_372_){
_start:
{
uint8_t v___y_88__boxed_373_; uint8_t v___x_89__boxed_374_; lean_object* v_res_375_; 
v___y_88__boxed_373_ = lean_unbox(v___y_370_);
v___x_89__boxed_374_ = lean_unbox(v___x_371_);
v_res_375_ = l_Lean_occursCheck___redArg___lam__0(v_toPure_369_, v___y_88__boxed_373_, v___x_89__boxed_374_, v_____do__lift_372_);
lean_dec_ref(v_____do__lift_372_);
return v_res_375_;
}
}
static lean_object* _init_l_Lean_occursCheck___redArg___closed__0(void){
_start:
{
lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; 
v___x_376_ = lean_box(0);
v___x_377_ = lean_unsigned_to_nat(16u);
v___x_378_ = lean_mk_array(v___x_377_, v___x_376_);
return v___x_378_;
}
}
static lean_object* _init_l_Lean_occursCheck___redArg___closed__1(void){
_start:
{
lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; 
v___x_379_ = lean_obj_once(&l_Lean_occursCheck___redArg___closed__0, &l_Lean_occursCheck___redArg___closed__0_once, _init_l_Lean_occursCheck___redArg___closed__0);
v___x_380_ = lean_unsigned_to_nat(0u);
v___x_381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_381_, 0, v___x_380_);
lean_ctor_set(v___x_381_, 1, v___x_379_);
return v___x_381_;
}
}
LEAN_EXPORT lean_object* l_Lean_occursCheck___redArg(lean_object* v_inst_382_, lean_object* v_inst_383_, lean_object* v_mvarId_384_, lean_object* v_e_385_){
_start:
{
uint8_t v___y_387_; uint8_t v___x_400_; 
v___x_400_ = l_Lean_Expr_hasExprMVar(v_e_385_);
if (v___x_400_ == 0)
{
uint8_t v___x_401_; 
v___x_401_ = 1;
v___y_387_ = v___x_401_;
goto v___jp_386_;
}
else
{
uint8_t v___x_402_; 
v___x_402_ = 0;
v___y_387_ = v___x_402_;
goto v___jp_386_;
}
v___jp_386_:
{
lean_object* v_toApplicative_388_; lean_object* v_toBind_389_; lean_object* v_toPure_390_; uint8_t v___x_391_; 
v_toApplicative_388_ = lean_ctor_get(v_inst_382_, 0);
v_toBind_389_ = lean_ctor_get(v_inst_382_, 1);
lean_inc(v_toBind_389_);
v_toPure_390_ = lean_ctor_get(v_toApplicative_388_, 1);
v___x_391_ = 1;
if (v___y_387_ == 0)
{
lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___f_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; 
v___x_392_ = lean_box(v___y_387_);
v___x_393_ = lean_box(v___x_391_);
lean_inc(v_toPure_390_);
v___f_394_ = lean_alloc_closure((void*)(l_Lean_occursCheck___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_394_, 0, v_toPure_390_);
lean_closure_set(v___f_394_, 1, v___x_392_);
lean_closure_set(v___f_394_, 2, v___x_393_);
v___x_395_ = lean_obj_once(&l_Lean_occursCheck___redArg___closed__1, &l_Lean_occursCheck___redArg___closed__1_once, _init_l_Lean_occursCheck___redArg___closed__1);
v___x_396_ = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___redArg(v_inst_382_, v_inst_383_, v_mvarId_384_, v_e_385_, v___x_395_);
v___x_397_ = lean_apply_4(v_toBind_389_, lean_box(0), lean_box(0), v___x_396_, v___f_394_);
return v___x_397_;
}
else
{
lean_object* v___x_398_; lean_object* v___x_399_; 
lean_inc(v_toPure_390_);
lean_dec(v_toBind_389_);
lean_dec_ref(v_e_385_);
lean_dec(v_mvarId_384_);
lean_dec_ref(v_inst_383_);
lean_dec_ref(v_inst_382_);
v___x_398_ = lean_box(v___x_391_);
v___x_399_ = lean_apply_2(v_toPure_390_, lean_box(0), v___x_398_);
return v___x_399_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_occursCheck(lean_object* v_m_403_, lean_object* v_inst_404_, lean_object* v_inst_405_, lean_object* v_mvarId_406_, lean_object* v_e_407_){
_start:
{
lean_object* v___x_408_; 
v___x_408_ = l_Lean_occursCheck___redArg(v_inst_404_, v_inst_405_, v_mvarId_406_, v_e_407_);
return v___x_408_;
}
}
lean_object* runtime_initialize_Lean_MetavarContext(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Util_OccursCheck(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_MetavarContext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Util_OccursCheck(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_MetavarContext(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Util_OccursCheck(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_MetavarContext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_OccursCheck(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Util_OccursCheck(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Util_OccursCheck(builtin);
}
#ifdef __cplusplus
}
#endif
