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
uint8_t l_Lean_Expr_hasFVar(lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_SimpM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_SimpM_run_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint32_t l_Lean_Expr_approxDepth(lean_object*);
uint8_t lean_uint32_dec_lt(uint32_t, uint32_t);
lean_object* lean_find_ext_expr(lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1___boxed(lean_object*, lean_object*);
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
if (!lean_is_scalar(v_t_1_))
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
case 2:
{
v_t_1_ = v_r_6_;
goto _start;
}
default: LEAN_UNREACHABLE();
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
if (lean_ptr_tag(v_e_18_) == 1)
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
if (lean_ptr_tag(v___x_117_) == 0)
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
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___lam__0(uint8_t v___y_203_, lean_object* v_x_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_){
_start:
{
lean_object* v___x_215_; lean_object* v___x_216_; 
v___x_215_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_215_, 0, v___y_203_);
lean_ctor_set_uint8(v___x_215_, 1, v___y_203_);
v___x_216_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_216_, 0, v___x_215_);
return v___x_216_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___lam__0___boxed(lean_object* v___y_217_, lean_object* v_x_218_, lean_object* v___y_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_, lean_object* v___y_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_){
_start:
{
uint8_t v___y_2137__boxed_229_; lean_object* v_res_230_; 
v___y_2137__boxed_229_ = lean_unbox(v___y_217_);
v_res_230_ = l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___lam__0(v___y_2137__boxed_229_, v_x_218_, v___y_219_, v___y_220_, v___y_221_, v___y_222_, v___y_223_, v___y_224_, v___y_225_, v___y_226_, v___y_227_);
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
if (!lean_is_scalar(v_t_232_))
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
case 2:
{
v_t_232_ = v_r_235_;
goto _start;
}
default: LEAN_UNREACHABLE();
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
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___lam__1(lean_object* v_substs_245_, lean_object* v_e_246_){
_start:
{
uint8_t v___x_247_; 
v___x_247_ = l_Lean_Expr_hasFVar(v_e_246_);
if (v___x_247_ == 0)
{
uint8_t v___x_248_; 
v___x_248_ = 2;
return v___x_248_;
}
else
{
if (lean_ptr_tag(v_e_246_) == 1)
{
lean_object* v_fvarId_249_; uint8_t v___x_250_; 
v_fvarId_249_ = lean_ctor_get(v_e_246_, 0);
v___x_250_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0___redArg(v_fvarId_249_, v_substs_245_);
if (v___x_250_ == 0)
{
uint8_t v___x_251_; 
v___x_251_ = 1;
return v___x_251_;
}
else
{
uint8_t v___x_252_; 
v___x_252_ = 0;
return v___x_252_;
}
}
else
{
uint8_t v___x_253_; 
v___x_253_ = 1;
return v___x_253_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___lam__1___boxed(lean_object* v_substs_254_, lean_object* v_e_255_){
_start:
{
uint8_t v_res_256_; lean_object* v_r_257_; 
v_res_256_ = l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___lam__1(v_substs_254_, v_e_255_);
lean_dec_ref(v_e_255_);
lean_dec(v_substs_254_);
v_r_257_ = lean_box(v_res_256_);
return v_r_257_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1(lean_object* v___x_258_, lean_object* v_e_259_){
_start:
{
uint8_t v___x_260_; lean_object* v_d_262_; lean_object* v_b_263_; 
v___x_260_ = l_Lean_Expr_hasFVar(v_e_259_);
if (v___x_260_ == 0)
{
return v___x_260_;
}
else
{
switch(lean_ptr_tag(v_e_259_))
{
case 7:
{
lean_object* v_binderType_266_; lean_object* v_body_267_; 
v_binderType_266_ = lean_ctor_get(v_e_259_, 1);
v_body_267_ = lean_ctor_get(v_e_259_, 2);
v_d_262_ = v_binderType_266_;
v_b_263_ = v_body_267_;
goto v___jp_261_;
}
case 6:
{
lean_object* v_binderType_268_; lean_object* v_body_269_; 
v_binderType_268_ = lean_ctor_get(v_e_259_, 1);
v_body_269_ = lean_ctor_get(v_e_259_, 2);
v_d_262_ = v_binderType_268_;
v_b_263_ = v_body_269_;
goto v___jp_261_;
}
case 10:
{
lean_object* v_expr_270_; 
v_expr_270_ = lean_ctor_get(v_e_259_, 1);
v_e_259_ = v_expr_270_;
goto _start;
}
case 11:
{
lean_object* v_struct_272_; 
v_struct_272_ = lean_ctor_get(v_e_259_, 2);
v_e_259_ = v_struct_272_;
goto _start;
}
case 8:
{
lean_object* v_type_274_; lean_object* v_value_275_; lean_object* v_body_276_; uint8_t v___x_277_; 
v_type_274_ = lean_ctor_get(v_e_259_, 1);
v_value_275_ = lean_ctor_get(v_e_259_, 2);
v_body_276_ = lean_ctor_get(v_e_259_, 3);
v___x_277_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1(v___x_258_, v_type_274_);
if (v___x_277_ == 0)
{
uint8_t v___x_278_; 
v___x_278_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1(v___x_258_, v_value_275_);
if (v___x_278_ == 0)
{
v_e_259_ = v_body_276_;
goto _start;
}
else
{
return v___x_260_;
}
}
else
{
return v___x_260_;
}
}
case 5:
{
lean_object* v_fn_280_; lean_object* v_arg_281_; uint8_t v___x_282_; 
v_fn_280_ = lean_ctor_get(v_e_259_, 0);
v_arg_281_ = lean_ctor_get(v_e_259_, 1);
v___x_282_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1(v___x_258_, v_fn_280_);
if (v___x_282_ == 0)
{
v_e_259_ = v_arg_281_;
goto _start;
}
else
{
return v___x_260_;
}
}
default: 
{
if (lean_ptr_tag(v_e_259_) == 1)
{
lean_object* v_fvarId_284_; uint8_t v___x_285_; 
v_fvarId_284_ = lean_ctor_get(v_e_259_, 0);
v___x_285_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0___redArg(v_fvarId_284_, v___x_258_);
return v___x_285_;
}
else
{
uint8_t v___x_286_; 
v___x_286_ = 0;
return v___x_286_;
}
}
}
}
v___jp_261_:
{
uint8_t v___x_264_; 
v___x_264_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1(v___x_258_, v_d_262_);
if (v___x_264_ == 0)
{
v_e_259_ = v_b_263_;
goto _start;
}
else
{
return v___x_260_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1___boxed(lean_object* v___x_287_, lean_object* v_e_288_){
_start:
{
uint8_t v_res_289_; lean_object* v_r_290_; 
v_res_289_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1(v___x_287_, v_e_288_);
lean_dec_ref(v_e_288_);
lean_dec(v___x_287_);
v_r_290_ = lean_box(v_res_289_);
return v_r_290_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts___redArg(lean_object* v_scope_291_, lean_object* v_k_292_, lean_object* v_e_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_, lean_object* v_a_297_, lean_object* v_a_298_, lean_object* v_a_299_, lean_object* v_a_300_){
_start:
{
uint8_t v___y_306_; lean_object* v_substs_314_; 
v_substs_314_ = lean_ctor_get(v_scope_291_, 5);
if (!lean_is_scalar(v_substs_314_))
{
uint8_t v___x_315_; 
v___x_315_ = l_Lean_Expr_hasFVar(v_e_293_);
if (v___x_315_ == 0)
{
lean_dec_ref(v_e_293_);
lean_dec_ref(v_k_292_);
lean_dec_ref(v_scope_291_);
goto v___jp_302_;
}
else
{
uint8_t v___x_316_; uint32_t v___x_317_; uint32_t v___x_318_; uint8_t v___x_319_; 
v___x_316_ = 0;
v___x_317_ = l_Lean_Expr_approxDepth(v_e_293_);
v___x_318_ = 6;
v___x_319_ = lean_uint32_dec_lt(v___x_317_, v___x_318_);
if (v___x_319_ == 0)
{
lean_object* v___f_320_; lean_object* v___x_321_; 
lean_inc_ref(v_substs_314_);
v___f_320_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_320_, 0, v_substs_314_);
v___x_321_ = lean_find_ext_expr(v___f_320_, v_e_293_);
lean_dec_ref(v___f_320_);
if (!lean_is_scalar(v___x_321_))
{
lean_dec_ref_known(v___x_321_, 1);
v___y_306_ = v___x_316_;
goto v___jp_305_;
}
else
{
lean_dec_ref(v_e_293_);
lean_dec_ref(v_k_292_);
lean_dec_ref(v_scope_291_);
goto v___jp_302_;
}
}
else
{
uint8_t v___x_322_; 
v___x_322_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1(v_substs_314_, v_e_293_);
if (v___x_322_ == 0)
{
lean_dec_ref(v_e_293_);
lean_dec_ref(v_k_292_);
lean_dec_ref(v_scope_291_);
goto v___jp_302_;
}
else
{
v___y_306_ = v___x_316_;
goto v___jp_305_;
}
}
}
}
else
{
lean_dec_ref(v_e_293_);
lean_dec_ref(v_k_292_);
lean_dec_ref(v_scope_291_);
goto v___jp_302_;
}
v___jp_302_:
{
lean_object* v___x_303_; lean_object* v___x_304_; 
v___x_303_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___redArg___closed__0));
v___x_304_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_304_, 0, v___x_303_);
return v___x_304_;
}
v___jp_305_:
{
lean_object* v_simpConfig_307_; lean_object* v___x_308_; lean_object* v___f_309_; lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; 
v_simpConfig_307_ = lean_ctor_get(v_a_294_, 4);
v___x_308_ = lean_box(v___y_306_);
v___f_309_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___lam__0___boxed), 12, 1);
lean_closure_set(v___f_309_, 0, v___x_308_);
v___x_310_ = lean_apply_1(v_k_292_, v_e_293_);
v___x_311_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___boxed), 12, 1);
lean_closure_set(v___x_311_, 0, v_scope_291_);
v___x_312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_312_, 0, v___x_311_);
lean_ctor_set(v___x_312_, 1, v___f_309_);
lean_inc_ref(v_simpConfig_307_);
v___x_313_ = l_Lean_Meta_Sym_Simp_SimpM_run_x27___redArg(v___x_310_, v___x_312_, v_simpConfig_307_, v_a_295_, v_a_296_, v_a_297_, v_a_298_, v_a_299_, v_a_300_);
return v___x_313_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___boxed(lean_object* v_scope_323_, lean_object* v_k_324_, lean_object* v_e_325_, lean_object* v_a_326_, lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_, lean_object* v_a_330_, lean_object* v_a_331_, lean_object* v_a_332_, lean_object* v_a_333_){
_start:
{
lean_object* v_res_334_; 
v_res_334_ = l_Lean_Elab_Tactic_VCGen_runSubsts___redArg(v_scope_323_, v_k_324_, v_e_325_, v_a_326_, v_a_327_, v_a_328_, v_a_329_, v_a_330_, v_a_331_, v_a_332_);
lean_dec(v_a_332_);
lean_dec_ref(v_a_331_);
lean_dec(v_a_330_);
lean_dec_ref(v_a_329_);
lean_dec(v_a_328_);
lean_dec_ref(v_a_327_);
lean_dec_ref(v_a_326_);
return v_res_334_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts(lean_object* v_scope_335_, lean_object* v_k_336_, lean_object* v_e_337_, lean_object* v_a_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_){
_start:
{
lean_object* v___x_350_; 
v___x_350_ = l_Lean_Elab_Tactic_VCGen_runSubsts___redArg(v_scope_335_, v_k_336_, v_e_337_, v_a_338_, v_a_343_, v_a_344_, v_a_345_, v_a_346_, v_a_347_, v_a_348_);
return v___x_350_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts___boxed(lean_object* v_scope_351_, lean_object* v_k_352_, lean_object* v_e_353_, lean_object* v_a_354_, lean_object* v_a_355_, lean_object* v_a_356_, lean_object* v_a_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v_a_363_, lean_object* v_a_364_, lean_object* v_a_365_){
_start:
{
lean_object* v_res_366_; 
v_res_366_ = l_Lean_Elab_Tactic_VCGen_runSubsts(v_scope_351_, v_k_352_, v_e_353_, v_a_354_, v_a_355_, v_a_356_, v_a_357_, v_a_358_, v_a_359_, v_a_360_, v_a_361_, v_a_362_, v_a_363_, v_a_364_);
lean_dec(v_a_364_);
lean_dec_ref(v_a_363_);
lean_dec(v_a_362_);
lean_dec_ref(v_a_361_);
lean_dec(v_a_360_);
lean_dec_ref(v_a_359_);
lean_dec(v_a_358_);
lean_dec_ref(v_a_357_);
lean_dec(v_a_356_);
lean_dec(v_a_355_);
lean_dec_ref(v_a_354_);
return v_res_366_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0(lean_object* v_00_u03b2_367_, lean_object* v_k_368_, lean_object* v_t_369_){
_start:
{
uint8_t v___x_370_; 
v___x_370_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0___redArg(v_k_368_, v_t_369_);
return v___x_370_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0___boxed(lean_object* v_00_u03b2_371_, lean_object* v_k_372_, lean_object* v_t_373_){
_start:
{
uint8_t v_res_374_; lean_object* v_r_375_; 
v_res_374_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0(v_00_u03b2_371_, v_k_372_, v_t_373_);
lean_dec(v_t_373_);
lean_dec(v_k_372_);
v_r_375_ = lean_box(v_res_374_);
return v_r_375_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSimp___redArg(lean_object* v_scope_376_, lean_object* v_k_377_, lean_object* v_e_378_, lean_object* v_a_379_, lean_object* v_a_380_, lean_object* v_a_381_, lean_object* v_a_382_, lean_object* v_a_383_, lean_object* v_a_384_, lean_object* v_a_385_, lean_object* v_a_386_){
_start:
{
lean_object* v___x_388_; 
lean_inc_ref(v_e_378_);
lean_inc_ref(v_k_377_);
v___x_388_ = l_Lean_Elab_Tactic_VCGen_runSubsts___redArg(v_scope_376_, v_k_377_, v_e_378_, v_a_379_, v_a_381_, v_a_382_, v_a_383_, v_a_384_, v_a_385_, v_a_386_);
if (lean_ptr_tag(v___x_388_) == 0)
{
lean_object* v_simpMethods_389_; 
v_simpMethods_389_ = lean_ctor_get(v_a_379_, 3);
if (lean_obj_tag(v_simpMethods_389_) == 1)
{
lean_object* v_a_390_; 
v_a_390_ = lean_ctor_get(v___x_388_, 0);
lean_inc(v_a_390_);
lean_dec_ref_known(v___x_388_, 1);
if (lean_obj_tag(v_a_390_) == 0)
{
lean_object* v_val_391_; lean_object* v___x_392_; lean_object* v___x_393_; 
lean_dec_ref_known(v_a_390_, 0);
v_val_391_ = lean_ctor_get(v_simpMethods_389_, 0);
v___x_392_ = lean_apply_1(v_k_377_, v_e_378_);
lean_inc(v_val_391_);
v___x_393_ = l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg(v_val_391_, v___x_392_, v_a_379_, v_a_380_, v_a_381_, v_a_382_, v_a_383_, v_a_384_, v_a_385_, v_a_386_);
return v___x_393_;
}
else
{
lean_object* v_val_394_; lean_object* v_e_x27_395_; lean_object* v_proof_396_; lean_object* v___x_398_; uint8_t v_isShared_399_; uint8_t v_isSharedCheck_443_; 
v_val_394_ = lean_ctor_get(v_simpMethods_389_, 0);
v_e_x27_395_ = lean_ctor_get(v_a_390_, 0);
v_proof_396_ = lean_ctor_get(v_a_390_, 1);
v_isSharedCheck_443_ = !lean_is_exclusive(v_a_390_);
if (v_isSharedCheck_443_ == 0)
{
v___x_398_ = v_a_390_;
v_isShared_399_ = v_isSharedCheck_443_;
goto v_resetjp_397_;
}
else
{
lean_inc(v_proof_396_);
lean_inc(v_e_x27_395_);
lean_dec(v_a_390_);
v___x_398_ = lean_box(0);
v_isShared_399_ = v_isSharedCheck_443_;
goto v_resetjp_397_;
}
v_resetjp_397_:
{
lean_object* v___x_400_; lean_object* v___x_401_; 
lean_inc_ref(v_e_x27_395_);
v___x_400_ = lean_apply_1(v_k_377_, v_e_x27_395_);
lean_inc(v_val_394_);
v___x_401_ = l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg(v_val_394_, v___x_400_, v_a_379_, v_a_380_, v_a_381_, v_a_382_, v_a_383_, v_a_384_, v_a_385_, v_a_386_);
if (lean_ptr_tag(v___x_401_) == 0)
{
lean_object* v_a_402_; lean_object* v___x_404_; uint8_t v_isShared_405_; uint8_t v_isSharedCheck_442_; 
v_a_402_ = lean_ctor_get(v___x_401_, 0);
v_isSharedCheck_442_ = !lean_is_exclusive(v___x_401_);
if (v_isSharedCheck_442_ == 0)
{
v___x_404_ = v___x_401_;
v_isShared_405_ = v_isSharedCheck_442_;
goto v_resetjp_403_;
}
else
{
lean_inc(v_a_402_);
lean_dec(v___x_401_);
v___x_404_ = lean_box(0);
v_isShared_405_ = v_isSharedCheck_442_;
goto v_resetjp_403_;
}
v_resetjp_403_:
{
if (lean_obj_tag(v_a_402_) == 0)
{
uint8_t v_done_406_; uint8_t v_contextDependent_407_; lean_object* v___x_409_; 
lean_dec_ref(v_e_378_);
v_done_406_ = lean_ctor_get_uint8(v_a_402_, 0);
v_contextDependent_407_ = lean_ctor_get_uint8(v_a_402_, 1);
lean_dec_ref_known(v_a_402_, 0);
if (v_isShared_399_ == 0)
{
v___x_409_ = v___x_398_;
goto v_reusejp_408_;
}
else
{
lean_object* v_reuseFailAlloc_413_; 
v_reuseFailAlloc_413_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_413_, 0, v_e_x27_395_);
lean_ctor_set(v_reuseFailAlloc_413_, 1, v_proof_396_);
v___x_409_ = v_reuseFailAlloc_413_;
goto v_reusejp_408_;
}
v_reusejp_408_:
{
lean_object* v___x_411_; 
lean_ctor_set_uint8(v___x_409_, sizeof(void*)*2, v_done_406_);
lean_ctor_set_uint8(v___x_409_, sizeof(void*)*2 + 1, v_contextDependent_407_);
if (v_isShared_405_ == 0)
{
lean_ctor_set(v___x_404_, 0, v___x_409_);
v___x_411_ = v___x_404_;
goto v_reusejp_410_;
}
else
{
lean_object* v_reuseFailAlloc_412_; 
v_reuseFailAlloc_412_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_412_, 0, v___x_409_);
v___x_411_ = v_reuseFailAlloc_412_;
goto v_reusejp_410_;
}
v_reusejp_410_:
{
return v___x_411_;
}
}
}
else
{
lean_object* v_e_x27_414_; lean_object* v_proof_415_; uint8_t v_done_416_; uint8_t v_contextDependent_417_; lean_object* v___x_419_; uint8_t v_isShared_420_; uint8_t v_isSharedCheck_441_; 
lean_del_object(v___x_404_);
lean_del_object(v___x_398_);
v_e_x27_414_ = lean_ctor_get(v_a_402_, 0);
v_proof_415_ = lean_ctor_get(v_a_402_, 1);
v_done_416_ = lean_ctor_get_uint8(v_a_402_, sizeof(void*)*2);
v_contextDependent_417_ = lean_ctor_get_uint8(v_a_402_, sizeof(void*)*2 + 1);
v_isSharedCheck_441_ = !lean_is_exclusive(v_a_402_);
if (v_isSharedCheck_441_ == 0)
{
v___x_419_ = v_a_402_;
v_isShared_420_ = v_isSharedCheck_441_;
goto v_resetjp_418_;
}
else
{
lean_inc(v_proof_415_);
lean_inc(v_e_x27_414_);
lean_dec(v_a_402_);
v___x_419_ = lean_box(0);
v_isShared_420_ = v_isSharedCheck_441_;
goto v_resetjp_418_;
}
v_resetjp_418_:
{
lean_object* v___x_421_; 
lean_inc_ref(v_e_x27_414_);
v___x_421_ = l_Lean_Meta_Sym_Simp_mkEqTrans(v_e_378_, v_e_x27_395_, v_proof_396_, v_e_x27_414_, v_proof_415_, v_a_381_, v_a_382_, v_a_383_, v_a_384_, v_a_385_, v_a_386_);
if (lean_ptr_tag(v___x_421_) == 0)
{
lean_object* v_a_422_; lean_object* v___x_424_; uint8_t v_isShared_425_; uint8_t v_isSharedCheck_432_; 
v_a_422_ = lean_ctor_get(v___x_421_, 0);
v_isSharedCheck_432_ = !lean_is_exclusive(v___x_421_);
if (v_isSharedCheck_432_ == 0)
{
v___x_424_ = v___x_421_;
v_isShared_425_ = v_isSharedCheck_432_;
goto v_resetjp_423_;
}
else
{
lean_inc(v_a_422_);
lean_dec(v___x_421_);
v___x_424_ = lean_box(0);
v_isShared_425_ = v_isSharedCheck_432_;
goto v_resetjp_423_;
}
v_resetjp_423_:
{
lean_object* v___x_427_; 
if (v_isShared_420_ == 0)
{
lean_ctor_set(v___x_419_, 1, v_a_422_);
v___x_427_ = v___x_419_;
goto v_reusejp_426_;
}
else
{
lean_object* v_reuseFailAlloc_431_; 
v_reuseFailAlloc_431_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_431_, 0, v_e_x27_414_);
lean_ctor_set(v_reuseFailAlloc_431_, 1, v_a_422_);
lean_ctor_set_uint8(v_reuseFailAlloc_431_, sizeof(void*)*2, v_done_416_);
lean_ctor_set_uint8(v_reuseFailAlloc_431_, sizeof(void*)*2 + 1, v_contextDependent_417_);
v___x_427_ = v_reuseFailAlloc_431_;
goto v_reusejp_426_;
}
v_reusejp_426_:
{
lean_object* v___x_429_; 
if (v_isShared_425_ == 0)
{
lean_ctor_set(v___x_424_, 0, v___x_427_);
v___x_429_ = v___x_424_;
goto v_reusejp_428_;
}
else
{
lean_object* v_reuseFailAlloc_430_; 
v_reuseFailAlloc_430_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_430_, 0, v___x_427_);
v___x_429_ = v_reuseFailAlloc_430_;
goto v_reusejp_428_;
}
v_reusejp_428_:
{
return v___x_429_;
}
}
}
}
else
{
lean_object* v_a_433_; lean_object* v___x_435_; uint8_t v_isShared_436_; uint8_t v_isSharedCheck_440_; 
lean_del_object(v___x_419_);
lean_dec_ref(v_e_x27_414_);
v_a_433_ = lean_ctor_get(v___x_421_, 0);
v_isSharedCheck_440_ = !lean_is_exclusive(v___x_421_);
if (v_isSharedCheck_440_ == 0)
{
v___x_435_ = v___x_421_;
v_isShared_436_ = v_isSharedCheck_440_;
goto v_resetjp_434_;
}
else
{
lean_inc(v_a_433_);
lean_dec(v___x_421_);
v___x_435_ = lean_box(0);
v_isShared_436_ = v_isSharedCheck_440_;
goto v_resetjp_434_;
}
v_resetjp_434_:
{
lean_object* v___x_438_; 
if (v_isShared_436_ == 0)
{
v___x_438_ = v___x_435_;
goto v_reusejp_437_;
}
else
{
lean_object* v_reuseFailAlloc_439_; 
v_reuseFailAlloc_439_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_439_, 0, v_a_433_);
v___x_438_ = v_reuseFailAlloc_439_;
goto v_reusejp_437_;
}
v_reusejp_437_:
{
return v___x_438_;
}
}
}
}
}
}
}
else
{
lean_del_object(v___x_398_);
lean_dec_ref(v_proof_396_);
lean_dec_ref(v_e_x27_395_);
lean_dec_ref(v_e_378_);
return v___x_401_;
}
}
}
}
else
{
lean_dec_ref(v_e_378_);
lean_dec_ref(v_k_377_);
return v___x_388_;
}
}
else
{
lean_dec_ref(v_e_378_);
lean_dec_ref(v_k_377_);
return v___x_388_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSimp___redArg___boxed(lean_object* v_scope_444_, lean_object* v_k_445_, lean_object* v_e_446_, lean_object* v_a_447_, lean_object* v_a_448_, lean_object* v_a_449_, lean_object* v_a_450_, lean_object* v_a_451_, lean_object* v_a_452_, lean_object* v_a_453_, lean_object* v_a_454_, lean_object* v_a_455_){
_start:
{
lean_object* v_res_456_; 
v_res_456_ = l_Lean_Elab_Tactic_VCGen_runSimp___redArg(v_scope_444_, v_k_445_, v_e_446_, v_a_447_, v_a_448_, v_a_449_, v_a_450_, v_a_451_, v_a_452_, v_a_453_, v_a_454_);
lean_dec(v_a_454_);
lean_dec_ref(v_a_453_);
lean_dec(v_a_452_);
lean_dec_ref(v_a_451_);
lean_dec(v_a_450_);
lean_dec_ref(v_a_449_);
lean_dec(v_a_448_);
lean_dec_ref(v_a_447_);
return v_res_456_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSimp(lean_object* v_scope_457_, lean_object* v_k_458_, lean_object* v_e_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_, lean_object* v_a_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_, lean_object* v_a_467_, lean_object* v_a_468_, lean_object* v_a_469_, lean_object* v_a_470_){
_start:
{
lean_object* v___x_472_; 
v___x_472_ = l_Lean_Elab_Tactic_VCGen_runSimp___redArg(v_scope_457_, v_k_458_, v_e_459_, v_a_460_, v_a_461_, v_a_465_, v_a_466_, v_a_467_, v_a_468_, v_a_469_, v_a_470_);
return v___x_472_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSimp___boxed(lean_object* v_scope_473_, lean_object* v_k_474_, lean_object* v_e_475_, lean_object* v_a_476_, lean_object* v_a_477_, lean_object* v_a_478_, lean_object* v_a_479_, lean_object* v_a_480_, lean_object* v_a_481_, lean_object* v_a_482_, lean_object* v_a_483_, lean_object* v_a_484_, lean_object* v_a_485_, lean_object* v_a_486_, lean_object* v_a_487_){
_start:
{
lean_object* v_res_488_; 
v_res_488_ = l_Lean_Elab_Tactic_VCGen_runSimp(v_scope_473_, v_k_474_, v_e_475_, v_a_476_, v_a_477_, v_a_478_, v_a_479_, v_a_480_, v_a_481_, v_a_482_, v_a_483_, v_a_484_, v_a_485_, v_a_486_);
lean_dec(v_a_486_);
lean_dec_ref(v_a_485_);
lean_dec(v_a_484_);
lean_dec_ref(v_a_483_);
lean_dec(v_a_482_);
lean_dec_ref(v_a_481_);
lean_dec(v_a_480_);
lean_dec_ref(v_a_479_);
lean_dec(v_a_478_);
lean_dec(v_a_477_);
lean_dec_ref(v_a_476_);
return v_res_488_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg___lam__0(lean_object* v_x_489_, lean_object* v___y_490_, lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_){
_start:
{
lean_object* v___x_502_; 
lean_inc(v___y_496_);
lean_inc_ref(v___y_495_);
lean_inc(v___y_494_);
lean_inc_ref(v___y_493_);
lean_inc(v___y_492_);
lean_inc(v___y_491_);
lean_inc_ref(v___y_490_);
v___x_502_ = lean_apply_12(v_x_489_, v___y_490_, v___y_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_, v___y_498_, v___y_499_, v___y_500_, lean_box(0));
return v___x_502_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg___lam__0___boxed(lean_object* v_x_503_, lean_object* v___y_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_){
_start:
{
lean_object* v_res_516_; 
v_res_516_ = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg___lam__0(v_x_503_, v___y_504_, v___y_505_, v___y_506_, v___y_507_, v___y_508_, v___y_509_, v___y_510_, v___y_511_, v___y_512_, v___y_513_, v___y_514_);
lean_dec(v___y_510_);
lean_dec_ref(v___y_509_);
lean_dec(v___y_508_);
lean_dec_ref(v___y_507_);
lean_dec(v___y_506_);
lean_dec(v___y_505_);
lean_dec_ref(v___y_504_);
return v_res_516_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg(lean_object* v_mvarId_517_, lean_object* v_x_518_, lean_object* v___y_519_, lean_object* v___y_520_, lean_object* v___y_521_, lean_object* v___y_522_, lean_object* v___y_523_, lean_object* v___y_524_, lean_object* v___y_525_, lean_object* v___y_526_, lean_object* v___y_527_, lean_object* v___y_528_, lean_object* v___y_529_){
_start:
{
lean_object* v___f_531_; lean_object* v___x_532_; 
lean_inc(v___y_525_);
lean_inc_ref(v___y_524_);
lean_inc(v___y_523_);
lean_inc_ref(v___y_522_);
lean_inc(v___y_521_);
lean_inc(v___y_520_);
lean_inc_ref(v___y_519_);
v___f_531_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg___lam__0___boxed), 13, 8);
lean_closure_set(v___f_531_, 0, v_x_518_);
lean_closure_set(v___f_531_, 1, v___y_519_);
lean_closure_set(v___f_531_, 2, v___y_520_);
lean_closure_set(v___f_531_, 3, v___y_521_);
lean_closure_set(v___f_531_, 4, v___y_522_);
lean_closure_set(v___f_531_, 5, v___y_523_);
lean_closure_set(v___f_531_, 6, v___y_524_);
lean_closure_set(v___f_531_, 7, v___y_525_);
v___x_532_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_517_, v___f_531_, v___y_526_, v___y_527_, v___y_528_, v___y_529_);
if (lean_ptr_tag(v___x_532_) == 0)
{
return v___x_532_;
}
else
{
lean_object* v_a_533_; lean_object* v___x_535_; uint8_t v_isShared_536_; uint8_t v_isSharedCheck_540_; 
v_a_533_ = lean_ctor_get(v___x_532_, 0);
v_isSharedCheck_540_ = !lean_is_exclusive(v___x_532_);
if (v_isSharedCheck_540_ == 0)
{
v___x_535_ = v___x_532_;
v_isShared_536_ = v_isSharedCheck_540_;
goto v_resetjp_534_;
}
else
{
lean_inc(v_a_533_);
lean_dec(v___x_532_);
v___x_535_ = lean_box(0);
v_isShared_536_ = v_isSharedCheck_540_;
goto v_resetjp_534_;
}
v_resetjp_534_:
{
lean_object* v___x_538_; 
if (v_isShared_536_ == 0)
{
v___x_538_ = v___x_535_;
goto v_reusejp_537_;
}
else
{
lean_object* v_reuseFailAlloc_539_; 
v_reuseFailAlloc_539_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_539_, 0, v_a_533_);
v___x_538_ = v_reuseFailAlloc_539_;
goto v_reusejp_537_;
}
v_reusejp_537_:
{
return v___x_538_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg___boxed(lean_object* v_mvarId_541_, lean_object* v_x_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_, lean_object* v___y_546_, lean_object* v___y_547_, lean_object* v___y_548_, lean_object* v___y_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_){
_start:
{
lean_object* v_res_555_; 
v_res_555_ = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg(v_mvarId_541_, v_x_542_, v___y_543_, v___y_544_, v___y_545_, v___y_546_, v___y_547_, v___y_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_, v___y_553_);
lean_dec(v___y_553_);
lean_dec_ref(v___y_552_);
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
lean_dec(v___y_549_);
lean_dec_ref(v___y_548_);
lean_dec(v___y_547_);
lean_dec_ref(v___y_546_);
lean_dec(v___y_545_);
lean_dec(v___y_544_);
lean_dec_ref(v___y_543_);
return v_res_555_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0(lean_object* v_00_u03b1_556_, lean_object* v_mvarId_557_, lean_object* v_x_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_, lean_object* v___y_563_, lean_object* v___y_564_, lean_object* v___y_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_){
_start:
{
lean_object* v___x_571_; 
v___x_571_ = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg(v_mvarId_557_, v_x_558_, v___y_559_, v___y_560_, v___y_561_, v___y_562_, v___y_563_, v___y_564_, v___y_565_, v___y_566_, v___y_567_, v___y_568_, v___y_569_);
return v___x_571_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___boxed(lean_object* v_00_u03b1_572_, lean_object* v_mvarId_573_, lean_object* v_x_574_, lean_object* v___y_575_, lean_object* v___y_576_, lean_object* v___y_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_){
_start:
{
lean_object* v_res_587_; 
v_res_587_ = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0(v_00_u03b1_572_, v_mvarId_573_, v_x_574_, v___y_575_, v___y_576_, v___y_577_, v___y_578_, v___y_579_, v___y_580_, v___y_581_, v___y_582_, v___y_583_, v___y_584_, v___y_585_);
lean_dec(v___y_585_);
lean_dec_ref(v___y_584_);
lean_dec(v___y_583_);
lean_dec_ref(v___y_582_);
lean_dec(v___y_581_);
lean_dec_ref(v___y_580_);
lean_dec(v___y_579_);
lean_dec_ref(v___y_578_);
lean_dec(v___y_577_);
lean_dec(v___y_576_);
lean_dec_ref(v___y_575_);
return v_res_587_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_Scope_simpGoal___lam__0(lean_object* v_goal_588_, lean_object* v_scope_589_, lean_object* v_k_590_, lean_object* v___y_591_, lean_object* v___y_592_, lean_object* v___y_593_, lean_object* v___y_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_){
_start:
{
lean_object* v___x_603_; 
lean_inc(v_goal_588_);
v___x_603_ = l_Lean_MVarId_getType(v_goal_588_, v___y_598_, v___y_599_, v___y_600_, v___y_601_);
if (lean_ptr_tag(v___x_603_) == 0)
{
lean_object* v_a_604_; lean_object* v___x_605_; 
v_a_604_ = lean_ctor_get(v___x_603_, 0);
lean_inc(v_a_604_);
lean_dec_ref_known(v___x_603_, 1);
v___x_605_ = l_Lean_Elab_Tactic_VCGen_runSimp___redArg(v_scope_589_, v_k_590_, v_a_604_, v___y_591_, v___y_592_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_);
if (lean_ptr_tag(v___x_605_) == 0)
{
lean_object* v_a_606_; lean_object* v___x_607_; 
v_a_606_ = lean_ctor_get(v___x_605_, 0);
lean_inc(v_a_606_);
lean_dec_ref_known(v___x_605_, 1);
v___x_607_ = l_Lean_Meta_Sym_Simp_Result_toSimpGoalResult(v_a_606_, v_goal_588_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_);
return v___x_607_;
}
else
{
lean_object* v_a_608_; lean_object* v___x_610_; uint8_t v_isShared_611_; uint8_t v_isSharedCheck_615_; 
lean_dec(v_goal_588_);
v_a_608_ = lean_ctor_get(v___x_605_, 0);
v_isSharedCheck_615_ = !lean_is_exclusive(v___x_605_);
if (v_isSharedCheck_615_ == 0)
{
v___x_610_ = v___x_605_;
v_isShared_611_ = v_isSharedCheck_615_;
goto v_resetjp_609_;
}
else
{
lean_inc(v_a_608_);
lean_dec(v___x_605_);
v___x_610_ = lean_box(0);
v_isShared_611_ = v_isSharedCheck_615_;
goto v_resetjp_609_;
}
v_resetjp_609_:
{
lean_object* v___x_613_; 
if (v_isShared_611_ == 0)
{
v___x_613_ = v___x_610_;
goto v_reusejp_612_;
}
else
{
lean_object* v_reuseFailAlloc_614_; 
v_reuseFailAlloc_614_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_614_, 0, v_a_608_);
v___x_613_ = v_reuseFailAlloc_614_;
goto v_reusejp_612_;
}
v_reusejp_612_:
{
return v___x_613_;
}
}
}
}
else
{
lean_object* v_a_616_; lean_object* v___x_618_; uint8_t v_isShared_619_; uint8_t v_isSharedCheck_623_; 
lean_dec_ref(v_k_590_);
lean_dec_ref(v_scope_589_);
lean_dec(v_goal_588_);
v_a_616_ = lean_ctor_get(v___x_603_, 0);
v_isSharedCheck_623_ = !lean_is_exclusive(v___x_603_);
if (v_isSharedCheck_623_ == 0)
{
v___x_618_ = v___x_603_;
v_isShared_619_ = v_isSharedCheck_623_;
goto v_resetjp_617_;
}
else
{
lean_inc(v_a_616_);
lean_dec(v___x_603_);
v___x_618_ = lean_box(0);
v_isShared_619_ = v_isSharedCheck_623_;
goto v_resetjp_617_;
}
v_resetjp_617_:
{
lean_object* v___x_621_; 
if (v_isShared_619_ == 0)
{
v___x_621_ = v___x_618_;
goto v_reusejp_620_;
}
else
{
lean_object* v_reuseFailAlloc_622_; 
v_reuseFailAlloc_622_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_622_, 0, v_a_616_);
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
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_Scope_simpGoal___lam__0___boxed(lean_object* v_goal_624_, lean_object* v_scope_625_, lean_object* v_k_626_, lean_object* v___y_627_, lean_object* v___y_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_, lean_object* v___y_632_, lean_object* v___y_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_){
_start:
{
lean_object* v_res_639_; 
v_res_639_ = l_Lean_Elab_Tactic_VCGen_Scope_simpGoal___lam__0(v_goal_624_, v_scope_625_, v_k_626_, v___y_627_, v___y_628_, v___y_629_, v___y_630_, v___y_631_, v___y_632_, v___y_633_, v___y_634_, v___y_635_, v___y_636_, v___y_637_);
lean_dec(v___y_637_);
lean_dec_ref(v___y_636_);
lean_dec(v___y_635_);
lean_dec_ref(v___y_634_);
lean_dec(v___y_633_);
lean_dec_ref(v___y_632_);
lean_dec(v___y_631_);
lean_dec_ref(v___y_630_);
lean_dec(v___y_629_);
lean_dec(v___y_628_);
lean_dec_ref(v___y_627_);
return v_res_639_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_Scope_simpGoal(lean_object* v_scope_640_, lean_object* v_k_641_, lean_object* v_goal_642_, lean_object* v_a_643_, lean_object* v_a_644_, lean_object* v_a_645_, lean_object* v_a_646_, lean_object* v_a_647_, lean_object* v_a_648_, lean_object* v_a_649_, lean_object* v_a_650_, lean_object* v_a_651_, lean_object* v_a_652_, lean_object* v_a_653_){
_start:
{
lean_object* v___f_655_; lean_object* v___x_656_; 
lean_inc(v_goal_642_);
v___f_655_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_VCGen_Scope_simpGoal___lam__0___boxed), 15, 3);
lean_closure_set(v___f_655_, 0, v_goal_642_);
lean_closure_set(v___f_655_, 1, v_scope_640_);
lean_closure_set(v___f_655_, 2, v_k_641_);
v___x_656_ = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg(v_goal_642_, v___f_655_, v_a_643_, v_a_644_, v_a_645_, v_a_646_, v_a_647_, v_a_648_, v_a_649_, v_a_650_, v_a_651_, v_a_652_, v_a_653_);
return v___x_656_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_Scope_simpGoal___boxed(lean_object* v_scope_657_, lean_object* v_k_658_, lean_object* v_goal_659_, lean_object* v_a_660_, lean_object* v_a_661_, lean_object* v_a_662_, lean_object* v_a_663_, lean_object* v_a_664_, lean_object* v_a_665_, lean_object* v_a_666_, lean_object* v_a_667_, lean_object* v_a_668_, lean_object* v_a_669_, lean_object* v_a_670_, lean_object* v_a_671_){
_start:
{
lean_object* v_res_672_; 
v_res_672_ = l_Lean_Elab_Tactic_VCGen_Scope_simpGoal(v_scope_657_, v_k_658_, v_goal_659_, v_a_660_, v_a_661_, v_a_662_, v_a_663_, v_a_664_, v_a_665_, v_a_666_, v_a_667_, v_a_668_, v_a_669_, v_a_670_);
lean_dec(v_a_670_);
lean_dec_ref(v_a_669_);
lean_dec(v_a_668_);
lean_dec_ref(v_a_667_);
lean_dec(v_a_666_);
lean_dec_ref(v_a_665_);
lean_dec(v_a_664_);
lean_dec_ref(v_a_663_);
lean_dec(v_a_662_);
lean_dec(v_a_661_);
lean_dec_ref(v_a_660_);
return v_res_672_;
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
