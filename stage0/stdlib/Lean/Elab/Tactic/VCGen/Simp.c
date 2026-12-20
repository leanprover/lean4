// Lean compiler output
// Module: Lean.Elab.Tactic.VCGen.Simp
// Imports: public import Lean.Elab.Tactic.VCGen.Context public import Lean.Meta.Sym.Simp.Goal import Lean.Meta.Sym.Simp.Result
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
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_SimpM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_SimpM_run_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_mkEqTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_Result_toSimpGoalResult(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__1;
static lean_once_cell_t l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___lam__0___boxed, .m_arity = 12, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSimp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSimp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSimp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSimp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_Scope_simpGoal___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_Scope_simpGoal___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_Scope_simpGoal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_Scope_simpGoal___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc_spec__0___redArg(lean_object* v_t_1_, lean_object* v_k_2_){
_start:
{
if (lean_obj_tag(v_t_1_) == 0)
{
lean_object* v_k_3_; lean_object* v_v_4_; lean_object* v_l_5_; lean_object* v_r_6_; uint8_t v___x_7_; 
v_k_3_ = lean_ctor_get(v_t_1_, 1);
v_v_4_ = lean_ctor_get(v_t_1_, 2);
v_l_5_ = lean_ctor_get(v_t_1_, 3);
v_r_6_ = lean_ctor_get(v_t_1_, 4);
v___x_7_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2_, v_k_3_);
switch(v___x_7_)
{
case 0:
{
v_t_1_ = v_l_5_;
goto _start;
}
case 1:
{
lean_object* v___x_9_; 
lean_inc(v_v_4_);
v___x_9_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_9_, 0, v_v_4_);
return v___x_9_;
}
default: 
{
v_t_1_ = v_r_6_;
goto _start;
}
}
}
else
{
lean_object* v___x_11_; 
v___x_11_ = lean_box(0);
return v___x_11_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc_spec__0___redArg___boxed(lean_object* v_t_12_, lean_object* v_k_13_){
_start:
{
lean_object* v_res_14_; 
v_res_14_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc_spec__0___redArg(v_t_12_, v_k_13_);
lean_dec(v_k_13_);
lean_dec(v_t_12_);
return v_res_14_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___redArg(lean_object* v_scope_17_, lean_object* v_e_18_){
_start:
{
if (lean_obj_tag(v_e_18_) == 1)
{
lean_object* v_fvarId_20_; lean_object* v_substs_21_; lean_object* v___x_22_; 
v_fvarId_20_ = lean_ctor_get(v_e_18_, 0);
v_substs_21_ = lean_ctor_get(v_scope_17_, 5);
v___x_22_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc_spec__0___redArg(v_substs_21_, v_fvarId_20_);
if (lean_obj_tag(v___x_22_) == 1)
{
lean_object* v_val_23_; lean_object* v___x_25_; uint8_t v_isShared_26_; uint8_t v_isSharedCheck_36_; 
v_val_23_ = lean_ctor_get(v___x_22_, 0);
v_isSharedCheck_36_ = !lean_is_exclusive(v___x_22_);
if (v_isSharedCheck_36_ == 0)
{
v___x_25_ = v___x_22_;
v_isShared_26_ = v_isSharedCheck_36_;
goto v_resetjp_24_;
}
else
{
lean_inc(v_val_23_);
lean_dec(v___x_22_);
v___x_25_ = lean_box(0);
v_isShared_26_ = v_isSharedCheck_36_;
goto v_resetjp_24_;
}
v_resetjp_24_:
{
lean_object* v_fst_27_; lean_object* v_snd_28_; lean_object* v___x_29_; uint8_t v___x_30_; uint8_t v___x_31_; lean_object* v___x_32_; lean_object* v___x_34_; 
v_fst_27_ = lean_ctor_get(v_val_23_, 0);
lean_inc(v_fst_27_);
v_snd_28_ = lean_ctor_get(v_val_23_, 1);
lean_inc(v_snd_28_);
lean_dec(v_val_23_);
v___x_29_ = l_Lean_mkFVar(v_snd_28_);
v___x_30_ = 0;
v___x_31_ = 1;
v___x_32_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_32_, 0, v_fst_27_);
lean_ctor_set(v___x_32_, 1, v___x_29_);
lean_ctor_set_uint8(v___x_32_, sizeof(void*)*2, v___x_30_);
lean_ctor_set_uint8(v___x_32_, sizeof(void*)*2 + 1, v___x_31_);
if (v_isShared_26_ == 0)
{
lean_ctor_set_tag(v___x_25_, 0);
lean_ctor_set(v___x_25_, 0, v___x_32_);
v___x_34_ = v___x_25_;
goto v_reusejp_33_;
}
else
{
lean_object* v_reuseFailAlloc_35_; 
v_reuseFailAlloc_35_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_35_, 0, v___x_32_);
v___x_34_ = v_reuseFailAlloc_35_;
goto v_reusejp_33_;
}
v_reusejp_33_:
{
return v___x_34_;
}
}
}
else
{
lean_object* v___x_37_; lean_object* v___x_38_; 
lean_dec(v___x_22_);
v___x_37_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___redArg___closed__0));
v___x_38_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_38_, 0, v___x_37_);
return v___x_38_;
}
}
else
{
lean_object* v___x_39_; lean_object* v___x_40_; 
v___x_39_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___redArg___closed__0));
v___x_40_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_40_, 0, v___x_39_);
return v___x_40_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___redArg___boxed(lean_object* v_scope_41_, lean_object* v_e_42_, lean_object* v_a_43_){
_start:
{
lean_object* v_res_44_; 
v_res_44_ = l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___redArg(v_scope_41_, v_e_42_);
lean_dec_ref(v_e_42_);
lean_dec_ref(v_scope_41_);
return v_res_44_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc(lean_object* v_scope_45_, lean_object* v_e_46_, lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_){
_start:
{
lean_object* v___x_57_; 
v___x_57_ = l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___redArg(v_scope_45_, v_e_46_);
return v___x_57_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___boxed(lean_object* v_scope_58_, lean_object* v_e_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_){
_start:
{
lean_object* v_res_70_; 
v_res_70_ = l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc(v_scope_58_, v_e_59_, v_a_60_, v_a_61_, v_a_62_, v_a_63_, v_a_64_, v_a_65_, v_a_66_, v_a_67_, v_a_68_);
lean_dec(v_a_68_);
lean_dec_ref(v_a_67_);
lean_dec(v_a_66_);
lean_dec_ref(v_a_65_);
lean_dec(v_a_64_);
lean_dec_ref(v_a_63_);
lean_dec(v_a_62_);
lean_dec_ref(v_a_61_);
lean_dec(v_a_60_);
lean_dec_ref(v_e_59_);
lean_dec_ref(v_scope_58_);
return v_res_70_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc_spec__0(lean_object* v_00_u03b4_71_, lean_object* v_t_72_, lean_object* v_k_73_){
_start:
{
lean_object* v___x_74_; 
v___x_74_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc_spec__0___redArg(v_t_72_, v_k_73_);
return v___x_74_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc_spec__0___boxed(lean_object* v_00_u03b4_75_, lean_object* v_t_76_, lean_object* v_k_77_){
_start:
{
lean_object* v_res_78_; 
v_res_78_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc_spec__0(v_00_u03b4_75_, v_t_76_, v_k_77_);
lean_dec(v_k_77_);
lean_dec(v_t_76_);
return v_res_78_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__0(void){
_start:
{
lean_object* v___x_79_; 
v___x_79_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_79_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__1(void){
_start:
{
lean_object* v___x_80_; lean_object* v___x_81_; 
v___x_80_ = lean_obj_once(&l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__0, &l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__0_once, _init_l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__0);
v___x_81_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_81_, 0, v___x_80_);
return v___x_81_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__2(void){
_start:
{
lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; 
v___x_82_ = lean_obj_once(&l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__1, &l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__1_once, _init_l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__1);
v___x_83_ = lean_unsigned_to_nat(0u);
v___x_84_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_84_, 0, v___x_83_);
lean_ctor_set(v___x_84_, 1, v___x_82_);
lean_ctor_set(v___x_84_, 2, v___x_82_);
lean_ctor_set(v___x_84_, 3, v___x_82_);
return v___x_84_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg(lean_object* v_methods_85_, lean_object* v_k_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_){
_start:
{
lean_object* v___x_96_; lean_object* v_specBackwardRuleCache_97_; lean_object* v_wpSplitBackwardRuleCache_98_; lean_object* v_assertionSplitBackwardRuleCache_99_; lean_object* v_latticeBackwardRuleCache_100_; lean_object* v_frameBackwardRuleCache_101_; lean_object* v_rintroBackwardRuleCache_102_; lean_object* v_frameDB_103_; lean_object* v_invariants_104_; lean_object* v_vcs_105_; lean_object* v_simpState_106_; lean_object* v_fuel_107_; lean_object* v_pendingJoinPoints_108_; lean_object* v___x_110_; uint8_t v_isShared_111_; uint8_t v_isSharedCheck_158_; 
v___x_96_ = lean_st_ref_take(v_a_88_);
v_specBackwardRuleCache_97_ = lean_ctor_get(v___x_96_, 0);
v_wpSplitBackwardRuleCache_98_ = lean_ctor_get(v___x_96_, 1);
v_assertionSplitBackwardRuleCache_99_ = lean_ctor_get(v___x_96_, 2);
v_latticeBackwardRuleCache_100_ = lean_ctor_get(v___x_96_, 3);
v_frameBackwardRuleCache_101_ = lean_ctor_get(v___x_96_, 4);
v_rintroBackwardRuleCache_102_ = lean_ctor_get(v___x_96_, 5);
v_frameDB_103_ = lean_ctor_get(v___x_96_, 6);
v_invariants_104_ = lean_ctor_get(v___x_96_, 7);
v_vcs_105_ = lean_ctor_get(v___x_96_, 8);
v_simpState_106_ = lean_ctor_get(v___x_96_, 9);
v_fuel_107_ = lean_ctor_get(v___x_96_, 10);
v_pendingJoinPoints_108_ = lean_ctor_get(v___x_96_, 11);
v_isSharedCheck_158_ = !lean_is_exclusive(v___x_96_);
if (v_isSharedCheck_158_ == 0)
{
v___x_110_ = v___x_96_;
v_isShared_111_ = v_isSharedCheck_158_;
goto v_resetjp_109_;
}
else
{
lean_inc(v_pendingJoinPoints_108_);
lean_inc(v_fuel_107_);
lean_inc(v_simpState_106_);
lean_inc(v_vcs_105_);
lean_inc(v_invariants_104_);
lean_inc(v_frameDB_103_);
lean_inc(v_rintroBackwardRuleCache_102_);
lean_inc(v_frameBackwardRuleCache_101_);
lean_inc(v_latticeBackwardRuleCache_100_);
lean_inc(v_assertionSplitBackwardRuleCache_99_);
lean_inc(v_wpSplitBackwardRuleCache_98_);
lean_inc(v_specBackwardRuleCache_97_);
lean_dec(v___x_96_);
v___x_110_ = lean_box(0);
v_isShared_111_ = v_isSharedCheck_158_;
goto v_resetjp_109_;
}
v_resetjp_109_:
{
lean_object* v___x_112_; lean_object* v___x_114_; 
v___x_112_ = lean_obj_once(&l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__2, &l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__2_once, _init_l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__2);
if (v_isShared_111_ == 0)
{
lean_ctor_set(v___x_110_, 9, v___x_112_);
v___x_114_ = v___x_110_;
goto v_reusejp_113_;
}
else
{
lean_object* v_reuseFailAlloc_157_; 
v_reuseFailAlloc_157_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_157_, 0, v_specBackwardRuleCache_97_);
lean_ctor_set(v_reuseFailAlloc_157_, 1, v_wpSplitBackwardRuleCache_98_);
lean_ctor_set(v_reuseFailAlloc_157_, 2, v_assertionSplitBackwardRuleCache_99_);
lean_ctor_set(v_reuseFailAlloc_157_, 3, v_latticeBackwardRuleCache_100_);
lean_ctor_set(v_reuseFailAlloc_157_, 4, v_frameBackwardRuleCache_101_);
lean_ctor_set(v_reuseFailAlloc_157_, 5, v_rintroBackwardRuleCache_102_);
lean_ctor_set(v_reuseFailAlloc_157_, 6, v_frameDB_103_);
lean_ctor_set(v_reuseFailAlloc_157_, 7, v_invariants_104_);
lean_ctor_set(v_reuseFailAlloc_157_, 8, v_vcs_105_);
lean_ctor_set(v_reuseFailAlloc_157_, 9, v___x_112_);
lean_ctor_set(v_reuseFailAlloc_157_, 10, v_fuel_107_);
lean_ctor_set(v_reuseFailAlloc_157_, 11, v_pendingJoinPoints_108_);
v___x_114_ = v_reuseFailAlloc_157_;
goto v_reusejp_113_;
}
v_reusejp_113_:
{
lean_object* v___x_115_; lean_object* v_simpConfig_116_; lean_object* v___x_117_; 
v___x_115_ = lean_st_ref_put(v_a_88_, v___x_114_);
v_simpConfig_116_ = lean_ctor_get(v_a_87_, 4);
lean_inc_ref(v_simpConfig_116_);
v___x_117_ = l_Lean_Meta_Sym_Simp_SimpM_run___redArg(v_k_86_, v_methods_85_, v_simpConfig_116_, v_simpState_106_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_, v_a_94_);
if (lean_obj_tag(v___x_117_) == 0)
{
lean_object* v_a_118_; lean_object* v___x_120_; uint8_t v_isShared_121_; uint8_t v_isSharedCheck_148_; 
v_a_118_ = lean_ctor_get(v___x_117_, 0);
v_isSharedCheck_148_ = !lean_is_exclusive(v___x_117_);
if (v_isSharedCheck_148_ == 0)
{
v___x_120_ = v___x_117_;
v_isShared_121_ = v_isSharedCheck_148_;
goto v_resetjp_119_;
}
else
{
lean_inc(v_a_118_);
lean_dec(v___x_117_);
v___x_120_ = lean_box(0);
v_isShared_121_ = v_isSharedCheck_148_;
goto v_resetjp_119_;
}
v_resetjp_119_:
{
lean_object* v_fst_122_; lean_object* v_snd_123_; lean_object* v___x_124_; lean_object* v_specBackwardRuleCache_125_; lean_object* v_wpSplitBackwardRuleCache_126_; lean_object* v_assertionSplitBackwardRuleCache_127_; lean_object* v_latticeBackwardRuleCache_128_; lean_object* v_frameBackwardRuleCache_129_; lean_object* v_rintroBackwardRuleCache_130_; lean_object* v_frameDB_131_; lean_object* v_invariants_132_; lean_object* v_vcs_133_; lean_object* v_fuel_134_; lean_object* v_pendingJoinPoints_135_; lean_object* v___x_137_; uint8_t v_isShared_138_; uint8_t v_isSharedCheck_146_; 
v_fst_122_ = lean_ctor_get(v_a_118_, 0);
lean_inc(v_fst_122_);
v_snd_123_ = lean_ctor_get(v_a_118_, 1);
lean_inc(v_snd_123_);
lean_dec(v_a_118_);
v___x_124_ = lean_st_ref_take(v_a_88_);
v_specBackwardRuleCache_125_ = lean_ctor_get(v___x_124_, 0);
v_wpSplitBackwardRuleCache_126_ = lean_ctor_get(v___x_124_, 1);
v_assertionSplitBackwardRuleCache_127_ = lean_ctor_get(v___x_124_, 2);
v_latticeBackwardRuleCache_128_ = lean_ctor_get(v___x_124_, 3);
v_frameBackwardRuleCache_129_ = lean_ctor_get(v___x_124_, 4);
v_rintroBackwardRuleCache_130_ = lean_ctor_get(v___x_124_, 5);
v_frameDB_131_ = lean_ctor_get(v___x_124_, 6);
v_invariants_132_ = lean_ctor_get(v___x_124_, 7);
v_vcs_133_ = lean_ctor_get(v___x_124_, 8);
v_fuel_134_ = lean_ctor_get(v___x_124_, 10);
v_pendingJoinPoints_135_ = lean_ctor_get(v___x_124_, 11);
v_isSharedCheck_146_ = !lean_is_exclusive(v___x_124_);
if (v_isSharedCheck_146_ == 0)
{
lean_object* v_unused_147_; 
v_unused_147_ = lean_ctor_get(v___x_124_, 9);
lean_dec(v_unused_147_);
v___x_137_ = v___x_124_;
v_isShared_138_ = v_isSharedCheck_146_;
goto v_resetjp_136_;
}
else
{
lean_inc(v_pendingJoinPoints_135_);
lean_inc(v_fuel_134_);
lean_inc(v_vcs_133_);
lean_inc(v_invariants_132_);
lean_inc(v_frameDB_131_);
lean_inc(v_rintroBackwardRuleCache_130_);
lean_inc(v_frameBackwardRuleCache_129_);
lean_inc(v_latticeBackwardRuleCache_128_);
lean_inc(v_assertionSplitBackwardRuleCache_127_);
lean_inc(v_wpSplitBackwardRuleCache_126_);
lean_inc(v_specBackwardRuleCache_125_);
lean_dec(v___x_124_);
v___x_137_ = lean_box(0);
v_isShared_138_ = v_isSharedCheck_146_;
goto v_resetjp_136_;
}
v_resetjp_136_:
{
lean_object* v___x_140_; 
if (v_isShared_138_ == 0)
{
lean_ctor_set(v___x_137_, 9, v_snd_123_);
v___x_140_ = v___x_137_;
goto v_reusejp_139_;
}
else
{
lean_object* v_reuseFailAlloc_145_; 
v_reuseFailAlloc_145_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_145_, 0, v_specBackwardRuleCache_125_);
lean_ctor_set(v_reuseFailAlloc_145_, 1, v_wpSplitBackwardRuleCache_126_);
lean_ctor_set(v_reuseFailAlloc_145_, 2, v_assertionSplitBackwardRuleCache_127_);
lean_ctor_set(v_reuseFailAlloc_145_, 3, v_latticeBackwardRuleCache_128_);
lean_ctor_set(v_reuseFailAlloc_145_, 4, v_frameBackwardRuleCache_129_);
lean_ctor_set(v_reuseFailAlloc_145_, 5, v_rintroBackwardRuleCache_130_);
lean_ctor_set(v_reuseFailAlloc_145_, 6, v_frameDB_131_);
lean_ctor_set(v_reuseFailAlloc_145_, 7, v_invariants_132_);
lean_ctor_set(v_reuseFailAlloc_145_, 8, v_vcs_133_);
lean_ctor_set(v_reuseFailAlloc_145_, 9, v_snd_123_);
lean_ctor_set(v_reuseFailAlloc_145_, 10, v_fuel_134_);
lean_ctor_set(v_reuseFailAlloc_145_, 11, v_pendingJoinPoints_135_);
v___x_140_ = v_reuseFailAlloc_145_;
goto v_reusejp_139_;
}
v_reusejp_139_:
{
lean_object* v___x_141_; lean_object* v___x_143_; 
v___x_141_ = lean_st_ref_put(v_a_88_, v___x_140_);
if (v_isShared_121_ == 0)
{
lean_ctor_set(v___x_120_, 0, v_fst_122_);
v___x_143_ = v___x_120_;
goto v_reusejp_142_;
}
else
{
lean_object* v_reuseFailAlloc_144_; 
v_reuseFailAlloc_144_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_144_, 0, v_fst_122_);
v___x_143_ = v_reuseFailAlloc_144_;
goto v_reusejp_142_;
}
v_reusejp_142_:
{
return v___x_143_;
}
}
}
}
}
else
{
lean_object* v_a_149_; lean_object* v___x_151_; uint8_t v_isShared_152_; uint8_t v_isSharedCheck_156_; 
v_a_149_ = lean_ctor_get(v___x_117_, 0);
v_isSharedCheck_156_ = !lean_is_exclusive(v___x_117_);
if (v_isSharedCheck_156_ == 0)
{
v___x_151_ = v___x_117_;
v_isShared_152_ = v_isSharedCheck_156_;
goto v_resetjp_150_;
}
else
{
lean_inc(v_a_149_);
lean_dec(v___x_117_);
v___x_151_ = lean_box(0);
v_isShared_152_ = v_isSharedCheck_156_;
goto v_resetjp_150_;
}
v_resetjp_150_:
{
lean_object* v___x_154_; 
if (v_isShared_152_ == 0)
{
v___x_154_ = v___x_151_;
goto v_reusejp_153_;
}
else
{
lean_object* v_reuseFailAlloc_155_; 
v_reuseFailAlloc_155_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_155_, 0, v_a_149_);
v___x_154_ = v_reuseFailAlloc_155_;
goto v_reusejp_153_;
}
v_reusejp_153_:
{
return v___x_154_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___boxed(lean_object* v_methods_159_, lean_object* v_k_160_, lean_object* v_a_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_, lean_object* v_a_167_, lean_object* v_a_168_, lean_object* v_a_169_){
_start:
{
lean_object* v_res_170_; 
v_res_170_ = l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg(v_methods_159_, v_k_160_, v_a_161_, v_a_162_, v_a_163_, v_a_164_, v_a_165_, v_a_166_, v_a_167_, v_a_168_);
lean_dec(v_a_168_);
lean_dec_ref(v_a_167_);
lean_dec(v_a_166_);
lean_dec_ref(v_a_165_);
lean_dec(v_a_164_);
lean_dec_ref(v_a_163_);
lean_dec(v_a_162_);
lean_dec_ref(v_a_161_);
return v_res_170_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp(lean_object* v_00_u03b1_171_, lean_object* v_methods_172_, lean_object* v_k_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_, lean_object* v_a_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_){
_start:
{
lean_object* v___x_186_; 
v___x_186_ = l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg(v_methods_172_, v_k_173_, v_a_174_, v_a_175_, v_a_179_, v_a_180_, v_a_181_, v_a_182_, v_a_183_, v_a_184_);
return v___x_186_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___boxed(lean_object* v_00_u03b1_187_, lean_object* v_methods_188_, lean_object* v_k_189_, lean_object* v_a_190_, lean_object* v_a_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_){
_start:
{
lean_object* v_res_202_; 
v_res_202_ = l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp(v_00_u03b1_187_, v_methods_188_, v_k_189_, v_a_190_, v_a_191_, v_a_192_, v_a_193_, v_a_194_, v_a_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_);
lean_dec(v_a_200_);
lean_dec_ref(v_a_199_);
lean_dec(v_a_198_);
lean_dec_ref(v_a_197_);
lean_dec(v_a_196_);
lean_dec_ref(v_a_195_);
lean_dec(v_a_194_);
lean_dec_ref(v_a_193_);
lean_dec(v_a_192_);
lean_dec(v_a_191_);
lean_dec_ref(v_a_190_);
return v_res_202_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___lam__0(uint8_t v___x_203_, lean_object* v_x_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_){
_start:
{
lean_object* v___x_215_; lean_object* v___x_216_; 
v___x_215_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_215_, 0, v___x_203_);
lean_ctor_set_uint8(v___x_215_, 1, v___x_203_);
v___x_216_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_216_, 0, v___x_215_);
return v___x_216_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___lam__0___boxed(lean_object* v___x_217_, lean_object* v_x_218_, lean_object* v___y_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_, lean_object* v___y_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_){
_start:
{
uint8_t v___x_3244__boxed_229_; lean_object* v_res_230_; 
v___x_3244__boxed_229_ = lean_unbox(v___x_217_);
v_res_230_ = l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___lam__0(v___x_3244__boxed_229_, v_x_218_, v___y_219_, v___y_220_, v___y_221_, v___y_222_, v___y_223_, v___y_224_, v___y_225_, v___y_226_, v___y_227_);
lean_dec(v___y_227_);
lean_dec_ref(v___y_226_);
lean_dec(v___y_225_);
lean_dec_ref(v___y_224_);
lean_dec(v___y_223_);
lean_dec_ref(v___y_222_);
lean_dec(v___y_221_);
lean_dec_ref(v___y_220_);
lean_dec(v___y_219_);
lean_dec_ref(v_x_218_);
return v_res_230_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0___redArg(lean_object* v_k_231_, lean_object* v_t_232_){
_start:
{
if (lean_obj_tag(v_t_232_) == 0)
{
lean_object* v_k_233_; lean_object* v_l_234_; lean_object* v_r_235_; uint8_t v___x_236_; 
v_k_233_ = lean_ctor_get(v_t_232_, 1);
v_l_234_ = lean_ctor_get(v_t_232_, 3);
v_r_235_ = lean_ctor_get(v_t_232_, 4);
v___x_236_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_231_, v_k_233_);
switch(v___x_236_)
{
case 0:
{
v_t_232_ = v_l_234_;
goto _start;
}
case 1:
{
uint8_t v___x_238_; 
v___x_238_ = 1;
return v___x_238_;
}
default: 
{
v_t_232_ = v_r_235_;
goto _start;
}
}
}
else
{
uint8_t v___x_240_; 
v___x_240_ = 0;
return v___x_240_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0___redArg___boxed(lean_object* v_k_241_, lean_object* v_t_242_){
_start:
{
uint8_t v_res_243_; lean_object* v_r_244_; 
v_res_243_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0___redArg(v_k_241_, v_t_242_);
lean_dec(v_t_242_);
lean_dec(v_k_241_);
v_r_244_ = lean_box(v_res_243_);
return v_r_244_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1(lean_object* v___x_245_, lean_object* v_e_246_){
_start:
{
uint8_t v___x_247_; lean_object* v_d_249_; lean_object* v_b_250_; 
v___x_247_ = l_Lean_Expr_hasFVar(v_e_246_);
if (v___x_247_ == 0)
{
return v___x_247_;
}
else
{
switch(lean_obj_tag(v_e_246_))
{
case 7:
{
lean_object* v_binderType_253_; lean_object* v_body_254_; 
v_binderType_253_ = lean_ctor_get(v_e_246_, 1);
v_body_254_ = lean_ctor_get(v_e_246_, 2);
v_d_249_ = v_binderType_253_;
v_b_250_ = v_body_254_;
goto v___jp_248_;
}
case 6:
{
lean_object* v_binderType_255_; lean_object* v_body_256_; 
v_binderType_255_ = lean_ctor_get(v_e_246_, 1);
v_body_256_ = lean_ctor_get(v_e_246_, 2);
v_d_249_ = v_binderType_255_;
v_b_250_ = v_body_256_;
goto v___jp_248_;
}
case 10:
{
lean_object* v_expr_257_; 
v_expr_257_ = lean_ctor_get(v_e_246_, 1);
v_e_246_ = v_expr_257_;
goto _start;
}
case 8:
{
lean_object* v_type_259_; lean_object* v_value_260_; lean_object* v_body_261_; uint8_t v___x_262_; 
v_type_259_ = lean_ctor_get(v_e_246_, 1);
v_value_260_ = lean_ctor_get(v_e_246_, 2);
v_body_261_ = lean_ctor_get(v_e_246_, 3);
v___x_262_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1(v___x_245_, v_type_259_);
if (v___x_262_ == 0)
{
uint8_t v___x_263_; 
v___x_263_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1(v___x_245_, v_value_260_);
if (v___x_263_ == 0)
{
v_e_246_ = v_body_261_;
goto _start;
}
else
{
return v___x_247_;
}
}
else
{
return v___x_247_;
}
}
case 5:
{
lean_object* v_fn_265_; lean_object* v_arg_266_; uint8_t v___x_267_; 
v_fn_265_ = lean_ctor_get(v_e_246_, 0);
v_arg_266_ = lean_ctor_get(v_e_246_, 1);
v___x_267_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1(v___x_245_, v_fn_265_);
if (v___x_267_ == 0)
{
v_e_246_ = v_arg_266_;
goto _start;
}
else
{
return v___x_247_;
}
}
case 11:
{
lean_object* v_struct_269_; 
v_struct_269_ = lean_ctor_get(v_e_246_, 2);
v_e_246_ = v_struct_269_;
goto _start;
}
case 1:
{
lean_object* v_fvarId_271_; uint8_t v___x_272_; 
v_fvarId_271_ = lean_ctor_get(v_e_246_, 0);
v___x_272_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0___redArg(v_fvarId_271_, v___x_245_);
return v___x_272_;
}
default: 
{
uint8_t v___x_273_; 
v___x_273_ = 0;
return v___x_273_;
}
}
}
v___jp_248_:
{
uint8_t v___x_251_; 
v___x_251_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1(v___x_245_, v_d_249_);
if (v___x_251_ == 0)
{
v_e_246_ = v_b_250_;
goto _start;
}
else
{
return v___x_247_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1___boxed(lean_object* v___x_274_, lean_object* v_e_275_){
_start:
{
uint8_t v_res_276_; lean_object* v_r_277_; 
v_res_276_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1(v___x_274_, v_e_275_);
lean_dec_ref(v_e_275_);
lean_dec(v___x_274_);
v_r_277_ = lean_box(v_res_276_);
return v_r_277_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts___redArg(lean_object* v_scope_281_, lean_object* v_k_282_, lean_object* v_e_283_, lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_){
_start:
{
lean_object* v_substs_295_; 
v_substs_295_ = lean_ctor_get(v_scope_281_, 5);
if (lean_obj_tag(v_substs_295_) == 0)
{
uint8_t v___x_296_; 
v___x_296_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1(v_substs_295_, v_e_283_);
if (v___x_296_ == 0)
{
lean_dec_ref(v_e_283_);
lean_dec_ref(v_k_282_);
lean_dec_ref(v_scope_281_);
goto v___jp_292_;
}
else
{
lean_object* v_simpConfig_297_; lean_object* v___f_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; 
v_simpConfig_297_ = lean_ctor_get(v_a_284_, 4);
v___f_298_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___closed__0));
v___x_299_ = lean_apply_1(v_k_282_, v_e_283_);
v___x_300_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___boxed), 12, 1);
lean_closure_set(v___x_300_, 0, v_scope_281_);
v___x_301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_301_, 0, v___x_300_);
lean_ctor_set(v___x_301_, 1, v___f_298_);
lean_inc_ref(v_simpConfig_297_);
v___x_302_ = l_Lean_Meta_Sym_Simp_SimpM_run_x27___redArg(v___x_299_, v___x_301_, v_simpConfig_297_, v_a_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_, v_a_290_);
return v___x_302_;
}
}
else
{
lean_dec_ref(v_e_283_);
lean_dec_ref(v_k_282_);
lean_dec_ref(v_scope_281_);
goto v___jp_292_;
}
v___jp_292_:
{
lean_object* v___x_293_; lean_object* v___x_294_; 
v___x_293_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___redArg___closed__0));
v___x_294_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_294_, 0, v___x_293_);
return v___x_294_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___boxed(lean_object* v_scope_303_, lean_object* v_k_304_, lean_object* v_e_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_){
_start:
{
lean_object* v_res_314_; 
v_res_314_ = l_Lean_Elab_Tactic_VCGen_runSubsts___redArg(v_scope_303_, v_k_304_, v_e_305_, v_a_306_, v_a_307_, v_a_308_, v_a_309_, v_a_310_, v_a_311_, v_a_312_);
lean_dec(v_a_312_);
lean_dec_ref(v_a_311_);
lean_dec(v_a_310_);
lean_dec_ref(v_a_309_);
lean_dec(v_a_308_);
lean_dec_ref(v_a_307_);
lean_dec_ref(v_a_306_);
return v_res_314_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts(lean_object* v_scope_315_, lean_object* v_k_316_, lean_object* v_e_317_, lean_object* v_a_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_a_325_, lean_object* v_a_326_, lean_object* v_a_327_, lean_object* v_a_328_){
_start:
{
lean_object* v___x_330_; 
v___x_330_ = l_Lean_Elab_Tactic_VCGen_runSubsts___redArg(v_scope_315_, v_k_316_, v_e_317_, v_a_318_, v_a_323_, v_a_324_, v_a_325_, v_a_326_, v_a_327_, v_a_328_);
return v___x_330_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts___boxed(lean_object* v_scope_331_, lean_object* v_k_332_, lean_object* v_e_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_, lean_object* v_a_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_){
_start:
{
lean_object* v_res_346_; 
v_res_346_ = l_Lean_Elab_Tactic_VCGen_runSubsts(v_scope_331_, v_k_332_, v_e_333_, v_a_334_, v_a_335_, v_a_336_, v_a_337_, v_a_338_, v_a_339_, v_a_340_, v_a_341_, v_a_342_, v_a_343_, v_a_344_);
lean_dec(v_a_344_);
lean_dec_ref(v_a_343_);
lean_dec(v_a_342_);
lean_dec_ref(v_a_341_);
lean_dec(v_a_340_);
lean_dec_ref(v_a_339_);
lean_dec(v_a_338_);
lean_dec_ref(v_a_337_);
lean_dec(v_a_336_);
lean_dec(v_a_335_);
lean_dec_ref(v_a_334_);
return v_res_346_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0(lean_object* v_00_u03b2_347_, lean_object* v_k_348_, lean_object* v_t_349_){
_start:
{
uint8_t v___x_350_; 
v___x_350_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0___redArg(v_k_348_, v_t_349_);
return v___x_350_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0___boxed(lean_object* v_00_u03b2_351_, lean_object* v_k_352_, lean_object* v_t_353_){
_start:
{
uint8_t v_res_354_; lean_object* v_r_355_; 
v_res_354_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0(v_00_u03b2_351_, v_k_352_, v_t_353_);
lean_dec(v_t_353_);
lean_dec(v_k_352_);
v_r_355_ = lean_box(v_res_354_);
return v_r_355_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSimp___redArg(lean_object* v_scope_356_, lean_object* v_k_357_, lean_object* v_e_358_, lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v_a_363_, lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_){
_start:
{
lean_object* v___x_368_; 
lean_inc_ref(v_e_358_);
lean_inc_ref(v_k_357_);
v___x_368_ = l_Lean_Elab_Tactic_VCGen_runSubsts___redArg(v_scope_356_, v_k_357_, v_e_358_, v_a_359_, v_a_361_, v_a_362_, v_a_363_, v_a_364_, v_a_365_, v_a_366_);
if (lean_obj_tag(v___x_368_) == 0)
{
lean_object* v_simpMethods_369_; 
v_simpMethods_369_ = lean_ctor_get(v_a_359_, 3);
if (lean_obj_tag(v_simpMethods_369_) == 1)
{
lean_object* v_a_370_; 
v_a_370_ = lean_ctor_get(v___x_368_, 0);
lean_inc(v_a_370_);
lean_dec_ref_known(v___x_368_, 1);
if (lean_obj_tag(v_a_370_) == 0)
{
lean_object* v_val_371_; lean_object* v___x_372_; lean_object* v___x_373_; 
lean_dec_ref_known(v_a_370_, 0);
v_val_371_ = lean_ctor_get(v_simpMethods_369_, 0);
v___x_372_ = lean_apply_1(v_k_357_, v_e_358_);
lean_inc(v_val_371_);
v___x_373_ = l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg(v_val_371_, v___x_372_, v_a_359_, v_a_360_, v_a_361_, v_a_362_, v_a_363_, v_a_364_, v_a_365_, v_a_366_);
return v___x_373_;
}
else
{
lean_object* v_val_374_; lean_object* v_e_x27_375_; lean_object* v_proof_376_; lean_object* v___x_378_; uint8_t v_isShared_379_; uint8_t v_isSharedCheck_423_; 
v_val_374_ = lean_ctor_get(v_simpMethods_369_, 0);
v_e_x27_375_ = lean_ctor_get(v_a_370_, 0);
v_proof_376_ = lean_ctor_get(v_a_370_, 1);
v_isSharedCheck_423_ = !lean_is_exclusive(v_a_370_);
if (v_isSharedCheck_423_ == 0)
{
v___x_378_ = v_a_370_;
v_isShared_379_ = v_isSharedCheck_423_;
goto v_resetjp_377_;
}
else
{
lean_inc(v_proof_376_);
lean_inc(v_e_x27_375_);
lean_dec(v_a_370_);
v___x_378_ = lean_box(0);
v_isShared_379_ = v_isSharedCheck_423_;
goto v_resetjp_377_;
}
v_resetjp_377_:
{
lean_object* v___x_380_; lean_object* v___x_381_; 
lean_inc_ref(v_e_x27_375_);
v___x_380_ = lean_apply_1(v_k_357_, v_e_x27_375_);
lean_inc(v_val_374_);
v___x_381_ = l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg(v_val_374_, v___x_380_, v_a_359_, v_a_360_, v_a_361_, v_a_362_, v_a_363_, v_a_364_, v_a_365_, v_a_366_);
if (lean_obj_tag(v___x_381_) == 0)
{
lean_object* v_a_382_; lean_object* v___x_384_; uint8_t v_isShared_385_; uint8_t v_isSharedCheck_422_; 
v_a_382_ = lean_ctor_get(v___x_381_, 0);
v_isSharedCheck_422_ = !lean_is_exclusive(v___x_381_);
if (v_isSharedCheck_422_ == 0)
{
v___x_384_ = v___x_381_;
v_isShared_385_ = v_isSharedCheck_422_;
goto v_resetjp_383_;
}
else
{
lean_inc(v_a_382_);
lean_dec(v___x_381_);
v___x_384_ = lean_box(0);
v_isShared_385_ = v_isSharedCheck_422_;
goto v_resetjp_383_;
}
v_resetjp_383_:
{
if (lean_obj_tag(v_a_382_) == 0)
{
uint8_t v_done_386_; uint8_t v_contextDependent_387_; lean_object* v___x_389_; 
lean_dec_ref(v_e_358_);
v_done_386_ = lean_ctor_get_uint8(v_a_382_, 0);
v_contextDependent_387_ = lean_ctor_get_uint8(v_a_382_, 1);
lean_dec_ref_known(v_a_382_, 0);
if (v_isShared_379_ == 0)
{
v___x_389_ = v___x_378_;
goto v_reusejp_388_;
}
else
{
lean_object* v_reuseFailAlloc_393_; 
v_reuseFailAlloc_393_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_393_, 0, v_e_x27_375_);
lean_ctor_set(v_reuseFailAlloc_393_, 1, v_proof_376_);
v___x_389_ = v_reuseFailAlloc_393_;
goto v_reusejp_388_;
}
v_reusejp_388_:
{
lean_object* v___x_391_; 
lean_ctor_set_uint8(v___x_389_, sizeof(void*)*2, v_done_386_);
lean_ctor_set_uint8(v___x_389_, sizeof(void*)*2 + 1, v_contextDependent_387_);
if (v_isShared_385_ == 0)
{
lean_ctor_set(v___x_384_, 0, v___x_389_);
v___x_391_ = v___x_384_;
goto v_reusejp_390_;
}
else
{
lean_object* v_reuseFailAlloc_392_; 
v_reuseFailAlloc_392_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_392_, 0, v___x_389_);
v___x_391_ = v_reuseFailAlloc_392_;
goto v_reusejp_390_;
}
v_reusejp_390_:
{
return v___x_391_;
}
}
}
else
{
lean_object* v_e_x27_394_; lean_object* v_proof_395_; uint8_t v_done_396_; uint8_t v_contextDependent_397_; lean_object* v___x_399_; uint8_t v_isShared_400_; uint8_t v_isSharedCheck_421_; 
lean_del_object(v___x_384_);
lean_del_object(v___x_378_);
v_e_x27_394_ = lean_ctor_get(v_a_382_, 0);
v_proof_395_ = lean_ctor_get(v_a_382_, 1);
v_done_396_ = lean_ctor_get_uint8(v_a_382_, sizeof(void*)*2);
v_contextDependent_397_ = lean_ctor_get_uint8(v_a_382_, sizeof(void*)*2 + 1);
v_isSharedCheck_421_ = !lean_is_exclusive(v_a_382_);
if (v_isSharedCheck_421_ == 0)
{
v___x_399_ = v_a_382_;
v_isShared_400_ = v_isSharedCheck_421_;
goto v_resetjp_398_;
}
else
{
lean_inc(v_proof_395_);
lean_inc(v_e_x27_394_);
lean_dec(v_a_382_);
v___x_399_ = lean_box(0);
v_isShared_400_ = v_isSharedCheck_421_;
goto v_resetjp_398_;
}
v_resetjp_398_:
{
lean_object* v___x_401_; 
lean_inc_ref(v_e_x27_394_);
v___x_401_ = l_Lean_Meta_Sym_Simp_mkEqTrans(v_e_358_, v_e_x27_375_, v_proof_376_, v_e_x27_394_, v_proof_395_, v_a_361_, v_a_362_, v_a_363_, v_a_364_, v_a_365_, v_a_366_);
if (lean_obj_tag(v___x_401_) == 0)
{
lean_object* v_a_402_; lean_object* v___x_404_; uint8_t v_isShared_405_; uint8_t v_isSharedCheck_412_; 
v_a_402_ = lean_ctor_get(v___x_401_, 0);
v_isSharedCheck_412_ = !lean_is_exclusive(v___x_401_);
if (v_isSharedCheck_412_ == 0)
{
v___x_404_ = v___x_401_;
v_isShared_405_ = v_isSharedCheck_412_;
goto v_resetjp_403_;
}
else
{
lean_inc(v_a_402_);
lean_dec(v___x_401_);
v___x_404_ = lean_box(0);
v_isShared_405_ = v_isSharedCheck_412_;
goto v_resetjp_403_;
}
v_resetjp_403_:
{
lean_object* v___x_407_; 
if (v_isShared_400_ == 0)
{
lean_ctor_set(v___x_399_, 1, v_a_402_);
v___x_407_ = v___x_399_;
goto v_reusejp_406_;
}
else
{
lean_object* v_reuseFailAlloc_411_; 
v_reuseFailAlloc_411_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_411_, 0, v_e_x27_394_);
lean_ctor_set(v_reuseFailAlloc_411_, 1, v_a_402_);
lean_ctor_set_uint8(v_reuseFailAlloc_411_, sizeof(void*)*2, v_done_396_);
lean_ctor_set_uint8(v_reuseFailAlloc_411_, sizeof(void*)*2 + 1, v_contextDependent_397_);
v___x_407_ = v_reuseFailAlloc_411_;
goto v_reusejp_406_;
}
v_reusejp_406_:
{
lean_object* v___x_409_; 
if (v_isShared_405_ == 0)
{
lean_ctor_set(v___x_404_, 0, v___x_407_);
v___x_409_ = v___x_404_;
goto v_reusejp_408_;
}
else
{
lean_object* v_reuseFailAlloc_410_; 
v_reuseFailAlloc_410_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_410_, 0, v___x_407_);
v___x_409_ = v_reuseFailAlloc_410_;
goto v_reusejp_408_;
}
v_reusejp_408_:
{
return v___x_409_;
}
}
}
}
else
{
lean_object* v_a_413_; lean_object* v___x_415_; uint8_t v_isShared_416_; uint8_t v_isSharedCheck_420_; 
lean_del_object(v___x_399_);
lean_dec_ref(v_e_x27_394_);
v_a_413_ = lean_ctor_get(v___x_401_, 0);
v_isSharedCheck_420_ = !lean_is_exclusive(v___x_401_);
if (v_isSharedCheck_420_ == 0)
{
v___x_415_ = v___x_401_;
v_isShared_416_ = v_isSharedCheck_420_;
goto v_resetjp_414_;
}
else
{
lean_inc(v_a_413_);
lean_dec(v___x_401_);
v___x_415_ = lean_box(0);
v_isShared_416_ = v_isSharedCheck_420_;
goto v_resetjp_414_;
}
v_resetjp_414_:
{
lean_object* v___x_418_; 
if (v_isShared_416_ == 0)
{
v___x_418_ = v___x_415_;
goto v_reusejp_417_;
}
else
{
lean_object* v_reuseFailAlloc_419_; 
v_reuseFailAlloc_419_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_419_, 0, v_a_413_);
v___x_418_ = v_reuseFailAlloc_419_;
goto v_reusejp_417_;
}
v_reusejp_417_:
{
return v___x_418_;
}
}
}
}
}
}
}
else
{
lean_del_object(v___x_378_);
lean_dec_ref(v_proof_376_);
lean_dec_ref(v_e_x27_375_);
lean_dec_ref(v_e_358_);
return v___x_381_;
}
}
}
}
else
{
lean_dec_ref(v_e_358_);
lean_dec_ref(v_k_357_);
return v___x_368_;
}
}
else
{
lean_dec_ref(v_e_358_);
lean_dec_ref(v_k_357_);
return v___x_368_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSimp___redArg___boxed(lean_object* v_scope_424_, lean_object* v_k_425_, lean_object* v_e_426_, lean_object* v_a_427_, lean_object* v_a_428_, lean_object* v_a_429_, lean_object* v_a_430_, lean_object* v_a_431_, lean_object* v_a_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_){
_start:
{
lean_object* v_res_436_; 
v_res_436_ = l_Lean_Elab_Tactic_VCGen_runSimp___redArg(v_scope_424_, v_k_425_, v_e_426_, v_a_427_, v_a_428_, v_a_429_, v_a_430_, v_a_431_, v_a_432_, v_a_433_, v_a_434_);
lean_dec(v_a_434_);
lean_dec_ref(v_a_433_);
lean_dec(v_a_432_);
lean_dec_ref(v_a_431_);
lean_dec(v_a_430_);
lean_dec_ref(v_a_429_);
lean_dec(v_a_428_);
lean_dec_ref(v_a_427_);
return v_res_436_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSimp(lean_object* v_scope_437_, lean_object* v_k_438_, lean_object* v_e_439_, lean_object* v_a_440_, lean_object* v_a_441_, lean_object* v_a_442_, lean_object* v_a_443_, lean_object* v_a_444_, lean_object* v_a_445_, lean_object* v_a_446_, lean_object* v_a_447_, lean_object* v_a_448_, lean_object* v_a_449_, lean_object* v_a_450_){
_start:
{
lean_object* v___x_452_; 
v___x_452_ = l_Lean_Elab_Tactic_VCGen_runSimp___redArg(v_scope_437_, v_k_438_, v_e_439_, v_a_440_, v_a_441_, v_a_445_, v_a_446_, v_a_447_, v_a_448_, v_a_449_, v_a_450_);
return v___x_452_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSimp___boxed(lean_object* v_scope_453_, lean_object* v_k_454_, lean_object* v_e_455_, lean_object* v_a_456_, lean_object* v_a_457_, lean_object* v_a_458_, lean_object* v_a_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_, lean_object* v_a_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_, lean_object* v_a_467_){
_start:
{
lean_object* v_res_468_; 
v_res_468_ = l_Lean_Elab_Tactic_VCGen_runSimp(v_scope_453_, v_k_454_, v_e_455_, v_a_456_, v_a_457_, v_a_458_, v_a_459_, v_a_460_, v_a_461_, v_a_462_, v_a_463_, v_a_464_, v_a_465_, v_a_466_);
lean_dec(v_a_466_);
lean_dec_ref(v_a_465_);
lean_dec(v_a_464_);
lean_dec_ref(v_a_463_);
lean_dec(v_a_462_);
lean_dec_ref(v_a_461_);
lean_dec(v_a_460_);
lean_dec_ref(v_a_459_);
lean_dec(v_a_458_);
lean_dec(v_a_457_);
lean_dec_ref(v_a_456_);
return v_res_468_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg___lam__0(lean_object* v_x_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_){
_start:
{
lean_object* v___x_482_; 
lean_inc(v___y_476_);
lean_inc_ref(v___y_475_);
lean_inc(v___y_474_);
lean_inc_ref(v___y_473_);
lean_inc(v___y_472_);
lean_inc(v___y_471_);
lean_inc_ref(v___y_470_);
v___x_482_ = lean_apply_12(v_x_469_, v___y_470_, v___y_471_, v___y_472_, v___y_473_, v___y_474_, v___y_475_, v___y_476_, v___y_477_, v___y_478_, v___y_479_, v___y_480_, lean_box(0));
return v___x_482_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg___lam__0___boxed(lean_object* v_x_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_, lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_){
_start:
{
lean_object* v_res_496_; 
v_res_496_ = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg___lam__0(v_x_483_, v___y_484_, v___y_485_, v___y_486_, v___y_487_, v___y_488_, v___y_489_, v___y_490_, v___y_491_, v___y_492_, v___y_493_, v___y_494_);
lean_dec(v___y_490_);
lean_dec_ref(v___y_489_);
lean_dec(v___y_488_);
lean_dec_ref(v___y_487_);
lean_dec(v___y_486_);
lean_dec(v___y_485_);
lean_dec_ref(v___y_484_);
return v_res_496_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg(lean_object* v_mvarId_497_, lean_object* v_x_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_, lean_object* v___y_503_, lean_object* v___y_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_, lean_object* v___y_508_, lean_object* v___y_509_){
_start:
{
lean_object* v___f_511_; lean_object* v___x_512_; 
lean_inc(v___y_505_);
lean_inc_ref(v___y_504_);
lean_inc(v___y_503_);
lean_inc_ref(v___y_502_);
lean_inc(v___y_501_);
lean_inc(v___y_500_);
lean_inc_ref(v___y_499_);
v___f_511_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg___lam__0___boxed), 13, 8);
lean_closure_set(v___f_511_, 0, v_x_498_);
lean_closure_set(v___f_511_, 1, v___y_499_);
lean_closure_set(v___f_511_, 2, v___y_500_);
lean_closure_set(v___f_511_, 3, v___y_501_);
lean_closure_set(v___f_511_, 4, v___y_502_);
lean_closure_set(v___f_511_, 5, v___y_503_);
lean_closure_set(v___f_511_, 6, v___y_504_);
lean_closure_set(v___f_511_, 7, v___y_505_);
v___x_512_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_497_, v___f_511_, v___y_506_, v___y_507_, v___y_508_, v___y_509_);
if (lean_obj_tag(v___x_512_) == 0)
{
return v___x_512_;
}
else
{
lean_object* v_a_513_; lean_object* v___x_515_; uint8_t v_isShared_516_; uint8_t v_isSharedCheck_520_; 
v_a_513_ = lean_ctor_get(v___x_512_, 0);
v_isSharedCheck_520_ = !lean_is_exclusive(v___x_512_);
if (v_isSharedCheck_520_ == 0)
{
v___x_515_ = v___x_512_;
v_isShared_516_ = v_isSharedCheck_520_;
goto v_resetjp_514_;
}
else
{
lean_inc(v_a_513_);
lean_dec(v___x_512_);
v___x_515_ = lean_box(0);
v_isShared_516_ = v_isSharedCheck_520_;
goto v_resetjp_514_;
}
v_resetjp_514_:
{
lean_object* v___x_518_; 
if (v_isShared_516_ == 0)
{
v___x_518_ = v___x_515_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_519_; 
v_reuseFailAlloc_519_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_519_, 0, v_a_513_);
v___x_518_ = v_reuseFailAlloc_519_;
goto v_reusejp_517_;
}
v_reusejp_517_:
{
return v___x_518_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg___boxed(lean_object* v_mvarId_521_, lean_object* v_x_522_, lean_object* v___y_523_, lean_object* v___y_524_, lean_object* v___y_525_, lean_object* v___y_526_, lean_object* v___y_527_, lean_object* v___y_528_, lean_object* v___y_529_, lean_object* v___y_530_, lean_object* v___y_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_){
_start:
{
lean_object* v_res_535_; 
v_res_535_ = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg(v_mvarId_521_, v_x_522_, v___y_523_, v___y_524_, v___y_525_, v___y_526_, v___y_527_, v___y_528_, v___y_529_, v___y_530_, v___y_531_, v___y_532_, v___y_533_);
lean_dec(v___y_533_);
lean_dec_ref(v___y_532_);
lean_dec(v___y_531_);
lean_dec_ref(v___y_530_);
lean_dec(v___y_529_);
lean_dec_ref(v___y_528_);
lean_dec(v___y_527_);
lean_dec_ref(v___y_526_);
lean_dec(v___y_525_);
lean_dec(v___y_524_);
lean_dec_ref(v___y_523_);
return v_res_535_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0(lean_object* v_00_u03b1_536_, lean_object* v_mvarId_537_, lean_object* v_x_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_, lean_object* v___y_546_, lean_object* v___y_547_, lean_object* v___y_548_, lean_object* v___y_549_){
_start:
{
lean_object* v___x_551_; 
v___x_551_ = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg(v_mvarId_537_, v_x_538_, v___y_539_, v___y_540_, v___y_541_, v___y_542_, v___y_543_, v___y_544_, v___y_545_, v___y_546_, v___y_547_, v___y_548_, v___y_549_);
return v___x_551_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___boxed(lean_object* v_00_u03b1_552_, lean_object* v_mvarId_553_, lean_object* v_x_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_, lean_object* v___y_563_, lean_object* v___y_564_, lean_object* v___y_565_, lean_object* v___y_566_){
_start:
{
lean_object* v_res_567_; 
v_res_567_ = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0(v_00_u03b1_552_, v_mvarId_553_, v_x_554_, v___y_555_, v___y_556_, v___y_557_, v___y_558_, v___y_559_, v___y_560_, v___y_561_, v___y_562_, v___y_563_, v___y_564_, v___y_565_);
lean_dec(v___y_565_);
lean_dec_ref(v___y_564_);
lean_dec(v___y_563_);
lean_dec_ref(v___y_562_);
lean_dec(v___y_561_);
lean_dec_ref(v___y_560_);
lean_dec(v___y_559_);
lean_dec_ref(v___y_558_);
lean_dec(v___y_557_);
lean_dec(v___y_556_);
lean_dec_ref(v___y_555_);
return v_res_567_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_Scope_simpGoal___lam__0(lean_object* v_goal_568_, lean_object* v_scope_569_, lean_object* v_k_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_, lean_object* v___y_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_){
_start:
{
lean_object* v___x_583_; 
lean_inc(v_goal_568_);
v___x_583_ = l_Lean_MVarId_getType(v_goal_568_, v___y_578_, v___y_579_, v___y_580_, v___y_581_);
if (lean_obj_tag(v___x_583_) == 0)
{
lean_object* v_a_584_; lean_object* v___x_585_; 
v_a_584_ = lean_ctor_get(v___x_583_, 0);
lean_inc(v_a_584_);
lean_dec_ref_known(v___x_583_, 1);
v___x_585_ = l_Lean_Elab_Tactic_VCGen_runSimp___redArg(v_scope_569_, v_k_570_, v_a_584_, v___y_571_, v___y_572_, v___y_576_, v___y_577_, v___y_578_, v___y_579_, v___y_580_, v___y_581_);
if (lean_obj_tag(v___x_585_) == 0)
{
lean_object* v_a_586_; lean_object* v___x_587_; 
v_a_586_ = lean_ctor_get(v___x_585_, 0);
lean_inc(v_a_586_);
lean_dec_ref_known(v___x_585_, 1);
v___x_587_ = l_Lean_Meta_Sym_Simp_Result_toSimpGoalResult(v_a_586_, v_goal_568_, v___y_576_, v___y_577_, v___y_578_, v___y_579_, v___y_580_, v___y_581_);
return v___x_587_;
}
else
{
lean_object* v_a_588_; lean_object* v___x_590_; uint8_t v_isShared_591_; uint8_t v_isSharedCheck_595_; 
lean_dec(v_goal_568_);
v_a_588_ = lean_ctor_get(v___x_585_, 0);
v_isSharedCheck_595_ = !lean_is_exclusive(v___x_585_);
if (v_isSharedCheck_595_ == 0)
{
v___x_590_ = v___x_585_;
v_isShared_591_ = v_isSharedCheck_595_;
goto v_resetjp_589_;
}
else
{
lean_inc(v_a_588_);
lean_dec(v___x_585_);
v___x_590_ = lean_box(0);
v_isShared_591_ = v_isSharedCheck_595_;
goto v_resetjp_589_;
}
v_resetjp_589_:
{
lean_object* v___x_593_; 
if (v_isShared_591_ == 0)
{
v___x_593_ = v___x_590_;
goto v_reusejp_592_;
}
else
{
lean_object* v_reuseFailAlloc_594_; 
v_reuseFailAlloc_594_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_594_, 0, v_a_588_);
v___x_593_ = v_reuseFailAlloc_594_;
goto v_reusejp_592_;
}
v_reusejp_592_:
{
return v___x_593_;
}
}
}
}
else
{
lean_object* v_a_596_; lean_object* v___x_598_; uint8_t v_isShared_599_; uint8_t v_isSharedCheck_603_; 
lean_dec_ref(v_k_570_);
lean_dec_ref(v_scope_569_);
lean_dec(v_goal_568_);
v_a_596_ = lean_ctor_get(v___x_583_, 0);
v_isSharedCheck_603_ = !lean_is_exclusive(v___x_583_);
if (v_isSharedCheck_603_ == 0)
{
v___x_598_ = v___x_583_;
v_isShared_599_ = v_isSharedCheck_603_;
goto v_resetjp_597_;
}
else
{
lean_inc(v_a_596_);
lean_dec(v___x_583_);
v___x_598_ = lean_box(0);
v_isShared_599_ = v_isSharedCheck_603_;
goto v_resetjp_597_;
}
v_resetjp_597_:
{
lean_object* v___x_601_; 
if (v_isShared_599_ == 0)
{
v___x_601_ = v___x_598_;
goto v_reusejp_600_;
}
else
{
lean_object* v_reuseFailAlloc_602_; 
v_reuseFailAlloc_602_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_602_, 0, v_a_596_);
v___x_601_ = v_reuseFailAlloc_602_;
goto v_reusejp_600_;
}
v_reusejp_600_:
{
return v___x_601_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_Scope_simpGoal___lam__0___boxed(lean_object* v_goal_604_, lean_object* v_scope_605_, lean_object* v_k_606_, lean_object* v___y_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_){
_start:
{
lean_object* v_res_619_; 
v_res_619_ = l_Lean_Elab_Tactic_VCGen_Scope_simpGoal___lam__0(v_goal_604_, v_scope_605_, v_k_606_, v___y_607_, v___y_608_, v___y_609_, v___y_610_, v___y_611_, v___y_612_, v___y_613_, v___y_614_, v___y_615_, v___y_616_, v___y_617_);
lean_dec(v___y_617_);
lean_dec_ref(v___y_616_);
lean_dec(v___y_615_);
lean_dec_ref(v___y_614_);
lean_dec(v___y_613_);
lean_dec_ref(v___y_612_);
lean_dec(v___y_611_);
lean_dec_ref(v___y_610_);
lean_dec(v___y_609_);
lean_dec(v___y_608_);
lean_dec_ref(v___y_607_);
return v_res_619_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_Scope_simpGoal(lean_object* v_scope_620_, lean_object* v_k_621_, lean_object* v_goal_622_, lean_object* v_a_623_, lean_object* v_a_624_, lean_object* v_a_625_, lean_object* v_a_626_, lean_object* v_a_627_, lean_object* v_a_628_, lean_object* v_a_629_, lean_object* v_a_630_, lean_object* v_a_631_, lean_object* v_a_632_, lean_object* v_a_633_){
_start:
{
lean_object* v___f_635_; lean_object* v___x_636_; 
lean_inc(v_goal_622_);
v___f_635_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_VCGen_Scope_simpGoal___lam__0___boxed), 15, 3);
lean_closure_set(v___f_635_, 0, v_goal_622_);
lean_closure_set(v___f_635_, 1, v_scope_620_);
lean_closure_set(v___f_635_, 2, v_k_621_);
v___x_636_ = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg(v_goal_622_, v___f_635_, v_a_623_, v_a_624_, v_a_625_, v_a_626_, v_a_627_, v_a_628_, v_a_629_, v_a_630_, v_a_631_, v_a_632_, v_a_633_);
return v___x_636_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_Scope_simpGoal___boxed(lean_object* v_scope_637_, lean_object* v_k_638_, lean_object* v_goal_639_, lean_object* v_a_640_, lean_object* v_a_641_, lean_object* v_a_642_, lean_object* v_a_643_, lean_object* v_a_644_, lean_object* v_a_645_, lean_object* v_a_646_, lean_object* v_a_647_, lean_object* v_a_648_, lean_object* v_a_649_, lean_object* v_a_650_, lean_object* v_a_651_){
_start:
{
lean_object* v_res_652_; 
v_res_652_ = l_Lean_Elab_Tactic_VCGen_Scope_simpGoal(v_scope_637_, v_k_638_, v_goal_639_, v_a_640_, v_a_641_, v_a_642_, v_a_643_, v_a_644_, v_a_645_, v_a_646_, v_a_647_, v_a_648_, v_a_649_, v_a_650_);
lean_dec(v_a_650_);
lean_dec_ref(v_a_649_);
lean_dec(v_a_648_);
lean_dec_ref(v_a_647_);
lean_dec(v_a_646_);
lean_dec_ref(v_a_645_);
lean_dec(v_a_644_);
lean_dec_ref(v_a_643_);
lean_dec(v_a_642_);
lean_dec(v_a_641_);
lean_dec_ref(v_a_640_);
return v_res_652_;
}
}
lean_object* runtime_initialize_Lean_Elab_Tactic_VCGen_Context(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Goal(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Result(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_VCGen_Simp(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Tactic_VCGen_Context(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Goal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Result(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_VCGen_Simp(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Tactic_VCGen_Context(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Goal(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Result(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_VCGen_Simp(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Tactic_VCGen_Context(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Goal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Result(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_VCGen_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_VCGen_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_VCGen_Simp(builtin);
}
#ifdef __cplusplus
}
#endif
