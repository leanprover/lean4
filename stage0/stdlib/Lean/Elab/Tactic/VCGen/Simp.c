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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_SimpM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_SimpM_run_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint32_t l_Lean_Expr_approxDepth(lean_object*);
uint8_t lean_uint32_dec_lt(uint32_t, uint32_t);
lean_object* lean_find_ext_expr(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_mkEqTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_Result_toSimpGoalResult(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__1;
static lean_once_cell_t l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_runSubsts___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_runSubsts(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_runSimp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSimp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_runSimp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSimp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_Scope_simpGoal___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_Scope_simpGoal___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_Scope_simpGoal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___redArg(lean_object* v_scope_17_, lean_object* v_e_18_){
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
lean_object* v_val_23_; lean_object* v_fst_24_; lean_object* v_snd_25_; lean_object* v___x_26_; uint8_t v___x_27_; uint8_t v___x_28_; lean_object* v___x_29_; uint8_t v_tag_30_; 
v_val_23_ = lean_ctor_get(v___x_22_, 0);
lean_inc(v_val_23_);
lean_dec_ref_known(v___x_22_, 1);
v_fst_24_ = lean_ctor_get(v_val_23_, 0);
lean_inc(v_fst_24_);
v_snd_25_ = lean_ctor_get(v_val_23_, 1);
lean_inc(v_snd_25_);
lean_dec(v_val_23_);
v___x_26_ = l_Lean_mkFVar(v_snd_25_);
v___x_27_ = 0;
v___x_28_ = 1;
v___x_29_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_29_, 0, v_fst_24_);
lean_ctor_set(v___x_29_, 1, v___x_26_);
lean_ctor_set_uint8(v___x_29_, sizeof(void*)*2, v___x_27_);
lean_ctor_set_uint8(v___x_29_, sizeof(void*)*2 + 1, v___x_28_);
v_tag_30_ = 0;
struct lean_results_1 _res = {v___x_29_, v_tag_30_};
return _res;
}
else
{
lean_object* v___x_31_; uint8_t v_tag_32_; 
lean_dec(v___x_22_);
v___x_31_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___redArg___closed__0));
v_tag_32_ = 0;
struct lean_results_1 _res = {v___x_31_, v_tag_32_};
return _res;
}
}
else
{
lean_object* v___x_33_; uint8_t v_tag_34_; 
v___x_33_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___redArg___closed__0));
v_tag_34_ = 0;
struct lean_results_1 _res = {v___x_33_, v_tag_34_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___redArg___boxed(lean_object* v_scope_35_, lean_object* v_e_36_, lean_object* v_a_37_){
_start:
{
lean_object* v_res_38_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___redArg(v_scope_35_, v_e_36_);
v_res_38_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_38_, 0, _res.v0);
}
lean_dec_ref(v_e_36_);
lean_dec_ref(v_scope_35_);
return v_res_38_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc(lean_object* v_scope_39_, lean_object* v_e_40_, lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_){
_start:
{
return l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___redArg(v_scope_39_, v_e_40_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___boxed(lean_object* v_scope_53_, lean_object* v_e_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_){
_start:
{
lean_object* v_res_65_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc(v_scope_53_, v_e_54_, v_a_55_, v_a_56_, v_a_57_, v_a_58_, v_a_59_, v_a_60_, v_a_61_, v_a_62_, v_a_63_);
v_res_65_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_65_, 0, _res.v0);
}
lean_dec(v_a_63_);
lean_dec_ref(v_a_62_);
lean_dec(v_a_61_);
lean_dec_ref(v_a_60_);
lean_dec(v_a_59_);
lean_dec_ref(v_a_58_);
lean_dec(v_a_57_);
lean_dec_ref(v_a_56_);
lean_dec(v_a_55_);
lean_dec_ref(v_e_54_);
lean_dec_ref(v_scope_53_);
return v_res_65_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc_spec__0(lean_object* v_00_u03b4_66_, lean_object* v_t_67_, lean_object* v_k_68_){
_start:
{
lean_object* v___x_69_; 
v___x_69_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc_spec__0___redArg(v_t_67_, v_k_68_);
return v___x_69_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc_spec__0___boxed(lean_object* v_00_u03b4_70_, lean_object* v_t_71_, lean_object* v_k_72_){
_start:
{
lean_object* v_res_73_; 
v_res_73_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc_spec__0(v_00_u03b4_70_, v_t_71_, v_k_72_);
lean_dec(v_k_72_);
lean_dec(v_t_71_);
return v_res_73_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__0(void){
_start:
{
lean_object* v___x_74_; 
v___x_74_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_74_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__1(void){
_start:
{
lean_object* v___x_75_; lean_object* v___x_76_; 
v___x_75_ = lean_obj_once(&l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__0, &l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__0_once, _init_l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__0);
v___x_76_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_76_, 0, v___x_75_);
return v___x_76_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__2(void){
_start:
{
lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; 
v___x_77_ = lean_obj_once(&l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__1, &l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__1_once, _init_l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__1);
v___x_78_ = lean_unsigned_to_nat(0u);
v___x_79_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_79_, 0, v___x_78_);
lean_ctor_set(v___x_79_, 1, v___x_77_);
lean_ctor_set(v___x_79_, 2, v___x_77_);
lean_ctor_set(v___x_79_, 3, v___x_77_);
return v___x_79_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg(lean_object* v_methods_80_, lean_object* v_k_81_, lean_object* v_a_82_, lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_){
_start:
{
lean_object* v___x_91_; lean_object* v_specBackwardRuleCache_92_; lean_object* v_wpSplitBackwardRuleCache_93_; lean_object* v_assertionSplitBackwardRuleCache_94_; lean_object* v_latticeBackwardRuleCache_95_; lean_object* v_frameBackwardRuleCache_96_; lean_object* v_rintroBackwardRuleCache_97_; lean_object* v_frameDB_98_; lean_object* v_invariants_99_; lean_object* v_vcs_100_; lean_object* v_simpState_101_; lean_object* v_fuel_102_; lean_object* v_pendingJoinPoints_103_; lean_object* v___x_105_; uint8_t v_isShared_106_; uint8_t v_isSharedCheck_140_; 
v___x_91_ = lean_st_ref_take(v_a_83_);
v_specBackwardRuleCache_92_ = lean_ctor_get(v___x_91_, 0);
v_wpSplitBackwardRuleCache_93_ = lean_ctor_get(v___x_91_, 1);
v_assertionSplitBackwardRuleCache_94_ = lean_ctor_get(v___x_91_, 2);
v_latticeBackwardRuleCache_95_ = lean_ctor_get(v___x_91_, 3);
v_frameBackwardRuleCache_96_ = lean_ctor_get(v___x_91_, 4);
v_rintroBackwardRuleCache_97_ = lean_ctor_get(v___x_91_, 5);
v_frameDB_98_ = lean_ctor_get(v___x_91_, 6);
v_invariants_99_ = lean_ctor_get(v___x_91_, 7);
v_vcs_100_ = lean_ctor_get(v___x_91_, 8);
v_simpState_101_ = lean_ctor_get(v___x_91_, 9);
v_fuel_102_ = lean_ctor_get(v___x_91_, 10);
v_pendingJoinPoints_103_ = lean_ctor_get(v___x_91_, 11);
v_isSharedCheck_140_ = !lean_is_exclusive(v___x_91_);
if (v_isSharedCheck_140_ == 0)
{
v___x_105_ = v___x_91_;
v_isShared_106_ = v_isSharedCheck_140_;
goto v_resetjp_104_;
}
else
{
lean_inc(v_pendingJoinPoints_103_);
lean_inc(v_fuel_102_);
lean_inc(v_simpState_101_);
lean_inc(v_vcs_100_);
lean_inc(v_invariants_99_);
lean_inc(v_frameDB_98_);
lean_inc(v_rintroBackwardRuleCache_97_);
lean_inc(v_frameBackwardRuleCache_96_);
lean_inc(v_latticeBackwardRuleCache_95_);
lean_inc(v_assertionSplitBackwardRuleCache_94_);
lean_inc(v_wpSplitBackwardRuleCache_93_);
lean_inc(v_specBackwardRuleCache_92_);
lean_dec(v___x_91_);
v___x_105_ = lean_box(0);
v_isShared_106_ = v_isSharedCheck_140_;
goto v_resetjp_104_;
}
v_resetjp_104_:
{
lean_object* v___x_107_; lean_object* v___x_109_; 
v___x_107_ = lean_obj_once(&l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__2, &l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__2_once, _init_l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___closed__2);
if (v_isShared_106_ == 0)
{
lean_ctor_set(v___x_105_, 9, v___x_107_);
v___x_109_ = v___x_105_;
goto v_reusejp_108_;
}
else
{
lean_object* v_reuseFailAlloc_139_; 
v_reuseFailAlloc_139_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_139_, 0, v_specBackwardRuleCache_92_);
lean_ctor_set(v_reuseFailAlloc_139_, 1, v_wpSplitBackwardRuleCache_93_);
lean_ctor_set(v_reuseFailAlloc_139_, 2, v_assertionSplitBackwardRuleCache_94_);
lean_ctor_set(v_reuseFailAlloc_139_, 3, v_latticeBackwardRuleCache_95_);
lean_ctor_set(v_reuseFailAlloc_139_, 4, v_frameBackwardRuleCache_96_);
lean_ctor_set(v_reuseFailAlloc_139_, 5, v_rintroBackwardRuleCache_97_);
lean_ctor_set(v_reuseFailAlloc_139_, 6, v_frameDB_98_);
lean_ctor_set(v_reuseFailAlloc_139_, 7, v_invariants_99_);
lean_ctor_set(v_reuseFailAlloc_139_, 8, v_vcs_100_);
lean_ctor_set(v_reuseFailAlloc_139_, 9, v___x_107_);
lean_ctor_set(v_reuseFailAlloc_139_, 10, v_fuel_102_);
lean_ctor_set(v_reuseFailAlloc_139_, 11, v_pendingJoinPoints_103_);
v___x_109_ = v_reuseFailAlloc_139_;
goto v_reusejp_108_;
}
v_reusejp_108_:
{
lean_object* v___x_110_; lean_object* v_simpConfig_111_; lean_object* v___y_112_; uint8_t v___y_113_; 
v___x_110_ = lean_st_ref_put(v_a_83_, v___x_109_);
v_simpConfig_111_ = lean_ctor_get(v_a_82_, 4);
lean_inc_ref(v_simpConfig_111_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_SimpM_run___redArg(v_k_81_, v_methods_80_, v_simpConfig_111_, v_simpState_101_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_);
v___y_112_ = _res.v0;
v___y_113_ = _res.v1;
}
if (v___y_113_ == 0)
{
lean_object* v_fst_114_; lean_object* v_snd_115_; lean_object* v___x_116_; lean_object* v_specBackwardRuleCache_117_; lean_object* v_wpSplitBackwardRuleCache_118_; lean_object* v_assertionSplitBackwardRuleCache_119_; lean_object* v_latticeBackwardRuleCache_120_; lean_object* v_frameBackwardRuleCache_121_; lean_object* v_rintroBackwardRuleCache_122_; lean_object* v_frameDB_123_; lean_object* v_invariants_124_; lean_object* v_vcs_125_; lean_object* v_fuel_126_; lean_object* v_pendingJoinPoints_127_; lean_object* v___x_129_; uint8_t v_isShared_130_; uint8_t v_isSharedCheck_136_; 
v_fst_114_ = lean_ctor_get(v___y_112_, 0);
lean_inc(v_fst_114_);
v_snd_115_ = lean_ctor_get(v___y_112_, 1);
lean_inc(v_snd_115_);
lean_dec(v___y_112_);
v___x_116_ = lean_st_ref_take(v_a_83_);
v_specBackwardRuleCache_117_ = lean_ctor_get(v___x_116_, 0);
v_wpSplitBackwardRuleCache_118_ = lean_ctor_get(v___x_116_, 1);
v_assertionSplitBackwardRuleCache_119_ = lean_ctor_get(v___x_116_, 2);
v_latticeBackwardRuleCache_120_ = lean_ctor_get(v___x_116_, 3);
v_frameBackwardRuleCache_121_ = lean_ctor_get(v___x_116_, 4);
v_rintroBackwardRuleCache_122_ = lean_ctor_get(v___x_116_, 5);
v_frameDB_123_ = lean_ctor_get(v___x_116_, 6);
v_invariants_124_ = lean_ctor_get(v___x_116_, 7);
v_vcs_125_ = lean_ctor_get(v___x_116_, 8);
v_fuel_126_ = lean_ctor_get(v___x_116_, 10);
v_pendingJoinPoints_127_ = lean_ctor_get(v___x_116_, 11);
v_isSharedCheck_136_ = !lean_is_exclusive(v___x_116_);
if (v_isSharedCheck_136_ == 0)
{
lean_object* v_unused_137_; 
v_unused_137_ = lean_ctor_get(v___x_116_, 9);
lean_dec(v_unused_137_);
v___x_129_ = v___x_116_;
v_isShared_130_ = v_isSharedCheck_136_;
goto v_resetjp_128_;
}
else
{
lean_inc(v_pendingJoinPoints_127_);
lean_inc(v_fuel_126_);
lean_inc(v_vcs_125_);
lean_inc(v_invariants_124_);
lean_inc(v_frameDB_123_);
lean_inc(v_rintroBackwardRuleCache_122_);
lean_inc(v_frameBackwardRuleCache_121_);
lean_inc(v_latticeBackwardRuleCache_120_);
lean_inc(v_assertionSplitBackwardRuleCache_119_);
lean_inc(v_wpSplitBackwardRuleCache_118_);
lean_inc(v_specBackwardRuleCache_117_);
lean_dec(v___x_116_);
v___x_129_ = lean_box(0);
v_isShared_130_ = v_isSharedCheck_136_;
goto v_resetjp_128_;
}
v_resetjp_128_:
{
lean_object* v___x_132_; 
if (v_isShared_130_ == 0)
{
lean_ctor_set(v___x_129_, 9, v_snd_115_);
v___x_132_ = v___x_129_;
goto v_reusejp_131_;
}
else
{
lean_object* v_reuseFailAlloc_135_; 
v_reuseFailAlloc_135_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_135_, 0, v_specBackwardRuleCache_117_);
lean_ctor_set(v_reuseFailAlloc_135_, 1, v_wpSplitBackwardRuleCache_118_);
lean_ctor_set(v_reuseFailAlloc_135_, 2, v_assertionSplitBackwardRuleCache_119_);
lean_ctor_set(v_reuseFailAlloc_135_, 3, v_latticeBackwardRuleCache_120_);
lean_ctor_set(v_reuseFailAlloc_135_, 4, v_frameBackwardRuleCache_121_);
lean_ctor_set(v_reuseFailAlloc_135_, 5, v_rintroBackwardRuleCache_122_);
lean_ctor_set(v_reuseFailAlloc_135_, 6, v_frameDB_123_);
lean_ctor_set(v_reuseFailAlloc_135_, 7, v_invariants_124_);
lean_ctor_set(v_reuseFailAlloc_135_, 8, v_vcs_125_);
lean_ctor_set(v_reuseFailAlloc_135_, 9, v_snd_115_);
lean_ctor_set(v_reuseFailAlloc_135_, 10, v_fuel_126_);
lean_ctor_set(v_reuseFailAlloc_135_, 11, v_pendingJoinPoints_127_);
v___x_132_ = v_reuseFailAlloc_135_;
goto v_reusejp_131_;
}
v_reusejp_131_:
{
lean_object* v___x_133_; uint8_t v_tag_134_; 
v___x_133_ = lean_st_ref_put(v_a_83_, v___x_132_);
v_tag_134_ = 0;
struct lean_results_1 _res = {v_fst_114_, v_tag_134_};
return _res;
}
}
}
else
{
uint8_t v_tag_138_; 
v_tag_138_ = 1;
struct lean_results_1 _res = {v___y_112_, v_tag_138_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg___boxed(lean_object* v_methods_141_, lean_object* v_k_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_, lean_object* v_a_146_, lean_object* v_a_147_, lean_object* v_a_148_, lean_object* v_a_149_, lean_object* v_a_150_, lean_object* v_a_151_){
_start:
{
lean_object* v_res_152_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg(v_methods_141_, v_k_142_, v_a_143_, v_a_144_, v_a_145_, v_a_146_, v_a_147_, v_a_148_, v_a_149_, v_a_150_);
v_res_152_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_152_, 0, _res.v0);
}
lean_dec(v_a_150_);
lean_dec_ref(v_a_149_);
lean_dec(v_a_148_);
lean_dec_ref(v_a_147_);
lean_dec(v_a_146_);
lean_dec_ref(v_a_145_);
lean_dec(v_a_144_);
lean_dec_ref(v_a_143_);
return v_res_152_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp(lean_object* v_00_u03b1_153_, lean_object* v_methods_154_, lean_object* v_k_155_, lean_object* v_a_156_, lean_object* v_a_157_, lean_object* v_a_158_, lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_){
_start:
{
return l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg(v_methods_154_, v_k_155_, v_a_156_, v_a_157_, v_a_161_, v_a_162_, v_a_163_, v_a_164_, v_a_165_, v_a_166_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___boxed(lean_object* v_00_u03b1_170_, lean_object* v_methods_171_, lean_object* v_k_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_, lean_object* v_a_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_){
_start:
{
lean_object* v_res_185_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp(v_00_u03b1_170_, v_methods_171_, v_k_172_, v_a_173_, v_a_174_, v_a_175_, v_a_176_, v_a_177_, v_a_178_, v_a_179_, v_a_180_, v_a_181_, v_a_182_, v_a_183_);
v_res_185_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_185_, 0, _res.v0);
}
lean_dec(v_a_183_);
lean_dec_ref(v_a_182_);
lean_dec(v_a_181_);
lean_dec_ref(v_a_180_);
lean_dec(v_a_179_);
lean_dec_ref(v_a_178_);
lean_dec(v_a_177_);
lean_dec_ref(v_a_176_);
lean_dec(v_a_175_);
lean_dec(v_a_174_);
lean_dec_ref(v_a_173_);
return v_res_185_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___lam__0(uint8_t v___y_186_, lean_object* v_x_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_){
_start:
{
lean_object* v___x_198_; uint8_t v_tag_199_; 
v___x_198_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_198_, 0, v___y_186_);
lean_ctor_set_uint8(v___x_198_, 1, v___y_186_);
v_tag_199_ = 0;
struct lean_results_1 _res = {v___x_198_, v_tag_199_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___lam__0___boxed(lean_object* v___y_200_, lean_object* v_x_201_, lean_object* v___y_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_){
_start:
{
uint8_t v___y_2138__boxed_212_; lean_object* v_res_213_; 
v___y_2138__boxed_212_ = lean_unbox(v___y_200_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___lam__0(v___y_2138__boxed_212_, v_x_201_, v___y_202_, v___y_203_, v___y_204_, v___y_205_, v___y_206_, v___y_207_, v___y_208_, v___y_209_, v___y_210_);
v_res_213_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_213_, 0, _res.v0);
}
lean_dec(v___y_210_);
lean_dec_ref(v___y_209_);
lean_dec(v___y_208_);
lean_dec_ref(v___y_207_);
lean_dec(v___y_206_);
lean_dec_ref(v___y_205_);
lean_dec(v___y_204_);
lean_dec_ref(v___y_203_);
lean_dec(v___y_202_);
lean_dec_ref(v_x_201_);
return v_res_213_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0___redArg(lean_object* v_k_214_, lean_object* v_t_215_){
_start:
{
if (!lean_is_scalar(v_t_215_))
{
lean_object* v_k_216_; lean_object* v_l_217_; lean_object* v_r_218_; uint8_t v___x_219_; 
v_k_216_ = lean_ctor_get(v_t_215_, 1);
v_l_217_ = lean_ctor_get(v_t_215_, 3);
v_r_218_ = lean_ctor_get(v_t_215_, 4);
v___x_219_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_214_, v_k_216_);
switch(v___x_219_)
{
case 0:
{
v_t_215_ = v_l_217_;
goto _start;
}
case 1:
{
uint8_t v___x_221_; 
v___x_221_ = 1;
return v___x_221_;
}
case 2:
{
v_t_215_ = v_r_218_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_223_; 
v___x_223_ = 0;
return v___x_223_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0___redArg___boxed(lean_object* v_k_224_, lean_object* v_t_225_){
_start:
{
uint8_t v_res_226_; lean_object* v_r_227_; 
v_res_226_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0___redArg(v_k_224_, v_t_225_);
lean_dec(v_t_225_);
lean_dec(v_k_224_);
v_r_227_ = lean_box(v_res_226_);
return v_r_227_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___lam__1(lean_object* v_substs_228_, lean_object* v_e_229_){
_start:
{
uint8_t v___x_230_; 
v___x_230_ = l_Lean_Expr_hasFVar(v_e_229_);
if (v___x_230_ == 0)
{
uint8_t v___x_231_; 
v___x_231_ = 2;
return v___x_231_;
}
else
{
if (lean_ptr_tag(v_e_229_) == 1)
{
lean_object* v_fvarId_232_; uint8_t v___x_233_; 
v_fvarId_232_ = lean_ctor_get(v_e_229_, 0);
v___x_233_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0___redArg(v_fvarId_232_, v_substs_228_);
if (v___x_233_ == 0)
{
uint8_t v___x_234_; 
v___x_234_ = 1;
return v___x_234_;
}
else
{
uint8_t v___x_235_; 
v___x_235_ = 0;
return v___x_235_;
}
}
else
{
uint8_t v___x_236_; 
v___x_236_ = 1;
return v___x_236_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___lam__1___boxed(lean_object* v_substs_237_, lean_object* v_e_238_){
_start:
{
uint8_t v_res_239_; lean_object* v_r_240_; 
v_res_239_ = l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___lam__1(v_substs_237_, v_e_238_);
lean_dec_ref(v_e_238_);
lean_dec(v_substs_237_);
v_r_240_ = lean_box(v_res_239_);
return v_r_240_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1(lean_object* v___x_241_, lean_object* v_e_242_){
_start:
{
uint8_t v___x_243_; lean_object* v_d_245_; lean_object* v_b_246_; 
v___x_243_ = l_Lean_Expr_hasFVar(v_e_242_);
if (v___x_243_ == 0)
{
return v___x_243_;
}
else
{
switch(lean_ptr_tag(v_e_242_))
{
case 7:
{
lean_object* v_binderType_249_; lean_object* v_body_250_; 
v_binderType_249_ = lean_ctor_get(v_e_242_, 1);
v_body_250_ = lean_ctor_get(v_e_242_, 2);
v_d_245_ = v_binderType_249_;
v_b_246_ = v_body_250_;
goto v___jp_244_;
}
case 6:
{
lean_object* v_binderType_251_; lean_object* v_body_252_; 
v_binderType_251_ = lean_ctor_get(v_e_242_, 1);
v_body_252_ = lean_ctor_get(v_e_242_, 2);
v_d_245_ = v_binderType_251_;
v_b_246_ = v_body_252_;
goto v___jp_244_;
}
case 10:
{
lean_object* v_expr_253_; 
v_expr_253_ = lean_ctor_get(v_e_242_, 1);
v_e_242_ = v_expr_253_;
goto _start;
}
case 11:
{
lean_object* v_struct_255_; 
v_struct_255_ = lean_ctor_get(v_e_242_, 2);
v_e_242_ = v_struct_255_;
goto _start;
}
case 8:
{
lean_object* v_type_257_; lean_object* v_value_258_; lean_object* v_body_259_; uint8_t v___x_260_; 
v_type_257_ = lean_ctor_get(v_e_242_, 1);
v_value_258_ = lean_ctor_get(v_e_242_, 2);
v_body_259_ = lean_ctor_get(v_e_242_, 3);
v___x_260_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1(v___x_241_, v_type_257_);
if (v___x_260_ == 0)
{
uint8_t v___x_261_; 
v___x_261_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1(v___x_241_, v_value_258_);
if (v___x_261_ == 0)
{
v_e_242_ = v_body_259_;
goto _start;
}
else
{
return v___x_243_;
}
}
else
{
return v___x_243_;
}
}
case 5:
{
lean_object* v_fn_263_; lean_object* v_arg_264_; uint8_t v___x_265_; 
v_fn_263_ = lean_ctor_get(v_e_242_, 0);
v_arg_264_ = lean_ctor_get(v_e_242_, 1);
v___x_265_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1(v___x_241_, v_fn_263_);
if (v___x_265_ == 0)
{
v_e_242_ = v_arg_264_;
goto _start;
}
else
{
return v___x_243_;
}
}
default: 
{
if (lean_ptr_tag(v_e_242_) == 1)
{
lean_object* v_fvarId_267_; uint8_t v___x_268_; 
v_fvarId_267_ = lean_ctor_get(v_e_242_, 0);
v___x_268_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0___redArg(v_fvarId_267_, v___x_241_);
return v___x_268_;
}
else
{
uint8_t v___x_269_; 
v___x_269_ = 0;
return v___x_269_;
}
}
}
}
v___jp_244_:
{
uint8_t v___x_247_; 
v___x_247_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1(v___x_241_, v_d_245_);
if (v___x_247_ == 0)
{
v_e_242_ = v_b_246_;
goto _start;
}
else
{
return v___x_243_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1___boxed(lean_object* v___x_270_, lean_object* v_e_271_){
_start:
{
uint8_t v_res_272_; lean_object* v_r_273_; 
v_res_272_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1(v___x_270_, v_e_271_);
lean_dec_ref(v_e_271_);
lean_dec(v___x_270_);
v_r_273_ = lean_box(v_res_272_);
return v_r_273_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_runSubsts___redArg(lean_object* v_scope_274_, lean_object* v_k_275_, lean_object* v_e_276_, lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_, lean_object* v_a_280_, lean_object* v_a_281_, lean_object* v_a_282_, lean_object* v_a_283_){
_start:
{
uint8_t v___y_289_; lean_object* v_substs_298_; 
v_substs_298_ = lean_ctor_get(v_scope_274_, 5);
if (!lean_is_scalar(v_substs_298_))
{
uint8_t v___x_299_; 
v___x_299_ = l_Lean_Expr_hasFVar(v_e_276_);
if (v___x_299_ == 0)
{
lean_dec_ref(v_e_276_);
lean_dec_ref(v_k_275_);
lean_dec_ref(v_scope_274_);
goto v___jp_285_;
}
else
{
uint8_t v___x_300_; uint32_t v___x_301_; uint32_t v___x_302_; uint8_t v___x_303_; 
v___x_300_ = 0;
v___x_301_ = l_Lean_Expr_approxDepth(v_e_276_);
v___x_302_ = 6;
v___x_303_ = lean_uint32_dec_lt(v___x_301_, v___x_302_);
if (v___x_303_ == 0)
{
lean_object* v___f_304_; lean_object* v___x_305_; 
lean_inc_ref(v_substs_298_);
v___f_304_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_304_, 0, v_substs_298_);
v___x_305_ = lean_find_ext_expr(v___f_304_, v_e_276_);
lean_dec_ref(v___f_304_);
if (!lean_is_scalar(v___x_305_))
{
lean_dec_ref_known(v___x_305_, 1);
v___y_289_ = v___x_300_;
goto v___jp_288_;
}
else
{
lean_dec_ref(v_e_276_);
lean_dec_ref(v_k_275_);
lean_dec_ref(v_scope_274_);
goto v___jp_285_;
}
}
else
{
uint8_t v___x_306_; 
v___x_306_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__1(v_substs_298_, v_e_276_);
if (v___x_306_ == 0)
{
lean_dec_ref(v_e_276_);
lean_dec_ref(v_k_275_);
lean_dec_ref(v_scope_274_);
goto v___jp_285_;
}
else
{
v___y_289_ = v___x_300_;
goto v___jp_288_;
}
}
}
}
else
{
lean_dec_ref(v_e_276_);
lean_dec_ref(v_k_275_);
lean_dec_ref(v_scope_274_);
goto v___jp_285_;
}
v___jp_285_:
{
lean_object* v___x_286_; uint8_t v_tag_287_; 
v___x_286_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___redArg___closed__0));
v_tag_287_ = 0;
struct lean_results_1 _res = {v___x_286_, v_tag_287_};
return _res;
}
v___jp_288_:
{
lean_object* v_simpConfig_290_; lean_object* v___x_291_; lean_object* v___f_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; 
v_simpConfig_290_ = lean_ctor_get(v_a_277_, 4);
v___x_291_ = lean_box(v___y_289_);
v___f_292_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___lam__0___boxed), 12, 1);
lean_closure_set(v___f_292_, 0, v___x_291_);
v___x_293_ = lean_apply_1(v_k_275_, v_e_276_);
v___x_294_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_eqsSimproc___boxed), 12, 1);
lean_closure_set(v___x_294_, 0, v_scope_274_);
v___x_295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_295_, 0, v___x_294_);
lean_ctor_set(v___x_295_, 1, v___f_292_);
lean_inc_ref(v_simpConfig_290_);
return l_Lean_Meta_Sym_Simp_SimpM_run_x27___redArg(v___x_293_, v___x_295_, v_simpConfig_290_, v_a_278_, v_a_279_, v_a_280_, v_a_281_, v_a_282_, v_a_283_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts___redArg___boxed(lean_object* v_scope_307_, lean_object* v_k_308_, lean_object* v_e_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_, lean_object* v_a_315_, lean_object* v_a_316_, lean_object* v_a_317_){
_start:
{
lean_object* v_res_318_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_runSubsts___redArg(v_scope_307_, v_k_308_, v_e_309_, v_a_310_, v_a_311_, v_a_312_, v_a_313_, v_a_314_, v_a_315_, v_a_316_);
v_res_318_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_318_, 0, _res.v0);
}
lean_dec(v_a_316_);
lean_dec_ref(v_a_315_);
lean_dec(v_a_314_);
lean_dec_ref(v_a_313_);
lean_dec(v_a_312_);
lean_dec_ref(v_a_311_);
lean_dec_ref(v_a_310_);
return v_res_318_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_runSubsts(lean_object* v_scope_319_, lean_object* v_k_320_, lean_object* v_e_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_a_325_, lean_object* v_a_326_, lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_, lean_object* v_a_330_, lean_object* v_a_331_, lean_object* v_a_332_){
_start:
{
return l_Lean_Elab_Tactic_VCGen_runSubsts___redArg(v_scope_319_, v_k_320_, v_e_321_, v_a_322_, v_a_327_, v_a_328_, v_a_329_, v_a_330_, v_a_331_, v_a_332_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSubsts___boxed(lean_object* v_scope_336_, lean_object* v_k_337_, lean_object* v_e_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_, lean_object* v_a_349_, lean_object* v_a_350_){
_start:
{
lean_object* v_res_351_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_runSubsts(v_scope_336_, v_k_337_, v_e_338_, v_a_339_, v_a_340_, v_a_341_, v_a_342_, v_a_343_, v_a_344_, v_a_345_, v_a_346_, v_a_347_, v_a_348_, v_a_349_);
v_res_351_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_351_, 0, _res.v0);
}
lean_dec(v_a_349_);
lean_dec_ref(v_a_348_);
lean_dec(v_a_347_);
lean_dec_ref(v_a_346_);
lean_dec(v_a_345_);
lean_dec_ref(v_a_344_);
lean_dec(v_a_343_);
lean_dec_ref(v_a_342_);
lean_dec(v_a_341_);
lean_dec(v_a_340_);
lean_dec_ref(v_a_339_);
return v_res_351_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0(lean_object* v_00_u03b2_352_, lean_object* v_k_353_, lean_object* v_t_354_){
_start:
{
uint8_t v___x_355_; 
v___x_355_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0___redArg(v_k_353_, v_t_354_);
return v___x_355_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0___boxed(lean_object* v_00_u03b2_356_, lean_object* v_k_357_, lean_object* v_t_358_){
_start:
{
uint8_t v_res_359_; lean_object* v_r_360_; 
v_res_359_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Elab_Tactic_VCGen_runSubsts_spec__0(v_00_u03b2_356_, v_k_357_, v_t_358_);
lean_dec(v_t_358_);
lean_dec(v_k_357_);
v_r_360_ = lean_box(v_res_359_);
return v_r_360_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_runSimp___redArg(lean_object* v_scope_361_, lean_object* v_k_362_, lean_object* v_e_363_, lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_, lean_object* v_a_371_){
_start:
{
lean_object* v___y_373_; uint8_t v___y_374_; 
lean_inc_ref(v_e_363_);
lean_inc_ref(v_k_362_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_runSubsts___redArg(v_scope_361_, v_k_362_, v_e_363_, v_a_364_, v_a_366_, v_a_367_, v_a_368_, v_a_369_, v_a_370_, v_a_371_);
v___y_373_ = _res.v0;
v___y_374_ = _res.v1;
}
if (v___y_374_ == 0)
{
lean_object* v_simpMethods_375_; 
v_simpMethods_375_ = lean_ctor_get(v_a_364_, 3);
if (lean_obj_tag(v_simpMethods_375_) == 1)
{
if (lean_obj_tag(v___y_373_) == 0)
{
lean_object* v_val_376_; lean_object* v___x_377_; 
lean_dec_ref_known(v___y_373_, 0);
v_val_376_ = lean_ctor_get(v_simpMethods_375_, 0);
v___x_377_ = lean_apply_1(v_k_362_, v_e_363_);
lean_inc(v_val_376_);
return l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg(v_val_376_, v___x_377_, v_a_364_, v_a_365_, v_a_366_, v_a_367_, v_a_368_, v_a_369_, v_a_370_, v_a_371_);
}
else
{
lean_object* v_val_380_; lean_object* v_e_x27_381_; lean_object* v_proof_382_; lean_object* v___x_384_; uint8_t v_isShared_385_; uint8_t v_isSharedCheck_410_; 
v_val_380_ = lean_ctor_get(v_simpMethods_375_, 0);
v_e_x27_381_ = lean_ctor_get(v___y_373_, 0);
v_proof_382_ = lean_ctor_get(v___y_373_, 1);
v_isSharedCheck_410_ = !lean_is_exclusive(v___y_373_);
if (v_isSharedCheck_410_ == 0)
{
v___x_384_ = v___y_373_;
v_isShared_385_ = v_isSharedCheck_410_;
goto v_resetjp_383_;
}
else
{
lean_inc(v_proof_382_);
lean_inc(v_e_x27_381_);
lean_dec(v___y_373_);
v___x_384_ = lean_box(0);
v_isShared_385_ = v_isSharedCheck_410_;
goto v_resetjp_383_;
}
v_resetjp_383_:
{
lean_object* v___x_386_; lean_object* v___y_387_; uint8_t v___y_388_; 
lean_inc_ref(v_e_x27_381_);
v___x_386_ = lean_apply_1(v_k_362_, v_e_x27_381_);
lean_inc(v_val_380_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_VCGen_Simp_0__Lean_Elab_Tactic_VCGen_runCachedSimp___redArg(v_val_380_, v___x_386_, v_a_364_, v_a_365_, v_a_366_, v_a_367_, v_a_368_, v_a_369_, v_a_370_, v_a_371_);
v___y_387_ = _res.v0;
v___y_388_ = _res.v1;
}
if (v___y_388_ == 0)
{
if (lean_obj_tag(v___y_387_) == 0)
{
uint8_t v_done_389_; uint8_t v_contextDependent_390_; lean_object* v___x_392_; 
lean_dec_ref(v_e_363_);
v_done_389_ = lean_ctor_get_uint8(v___y_387_, 0);
v_contextDependent_390_ = lean_ctor_get_uint8(v___y_387_, 1);
lean_dec_ref_known(v___y_387_, 0);
if (v_isShared_385_ == 0)
{
v___x_392_ = v___x_384_;
goto v_reusejp_391_;
}
else
{
lean_object* v_reuseFailAlloc_394_; 
v_reuseFailAlloc_394_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_394_, 0, v_e_x27_381_);
lean_ctor_set(v_reuseFailAlloc_394_, 1, v_proof_382_);
v___x_392_ = v_reuseFailAlloc_394_;
goto v_reusejp_391_;
}
v_reusejp_391_:
{
uint8_t v_tag_393_; 
lean_ctor_set_uint8(v___x_392_, sizeof(void*)*2, v_done_389_);
lean_ctor_set_uint8(v___x_392_, sizeof(void*)*2 + 1, v_contextDependent_390_);
v_tag_393_ = 0;
struct lean_results_1 _res = {v___x_392_, v_tag_393_};
return _res;
}
}
else
{
lean_object* v_e_x27_395_; lean_object* v_proof_396_; uint8_t v_done_397_; uint8_t v_contextDependent_398_; lean_object* v___x_400_; uint8_t v_isShared_401_; uint8_t v_isSharedCheck_409_; 
lean_del_object(v___x_384_);
v_e_x27_395_ = lean_ctor_get(v___y_387_, 0);
v_proof_396_ = lean_ctor_get(v___y_387_, 1);
v_done_397_ = lean_ctor_get_uint8(v___y_387_, sizeof(void*)*2);
v_contextDependent_398_ = lean_ctor_get_uint8(v___y_387_, sizeof(void*)*2 + 1);
v_isSharedCheck_409_ = !lean_is_exclusive(v___y_387_);
if (v_isSharedCheck_409_ == 0)
{
v___x_400_ = v___y_387_;
v_isShared_401_ = v_isSharedCheck_409_;
goto v_resetjp_399_;
}
else
{
lean_inc(v_proof_396_);
lean_inc(v_e_x27_395_);
lean_dec(v___y_387_);
v___x_400_ = lean_box(0);
v_isShared_401_ = v_isSharedCheck_409_;
goto v_resetjp_399_;
}
v_resetjp_399_:
{
lean_object* v___y_402_; uint8_t v___y_403_; 
lean_inc_ref(v_e_x27_395_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v_e_363_, v_e_x27_381_, v_proof_382_, v_e_x27_395_, v_proof_396_, v_a_366_, v_a_367_, v_a_368_, v_a_369_, v_a_370_, v_a_371_);
v___y_402_ = _res.v0;
v___y_403_ = _res.v1;
}
if (v___y_403_ == 0)
{
lean_object* v___x_405_; 
if (v_isShared_401_ == 0)
{
lean_ctor_set(v___x_400_, 1, v___y_402_);
v___x_405_ = v___x_400_;
goto v_reusejp_404_;
}
else
{
lean_object* v_reuseFailAlloc_407_; 
v_reuseFailAlloc_407_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_407_, 0, v_e_x27_395_);
lean_ctor_set(v_reuseFailAlloc_407_, 1, v___y_402_);
lean_ctor_set_uint8(v_reuseFailAlloc_407_, sizeof(void*)*2, v_done_397_);
lean_ctor_set_uint8(v_reuseFailAlloc_407_, sizeof(void*)*2 + 1, v_contextDependent_398_);
v___x_405_ = v_reuseFailAlloc_407_;
goto v_reusejp_404_;
}
v_reusejp_404_:
{
uint8_t v_tag_406_; 
v_tag_406_ = 0;
struct lean_results_1 _res = {v___x_405_, v_tag_406_};
return _res;
}
}
else
{
uint8_t v_tag_408_; 
lean_del_object(v___x_400_);
lean_dec_ref(v_e_x27_395_);
v_tag_408_ = 1;
struct lean_results_1 _res = {v___y_402_, v_tag_408_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_384_);
lean_dec_ref(v_proof_382_);
lean_dec_ref(v_e_x27_381_);
lean_dec_ref(v_e_363_);
struct lean_results_1 _res = {v___y_387_, v___y_388_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_e_363_);
lean_dec_ref(v_k_362_);
struct lean_results_1 _res = {v___y_373_, v___y_374_};
return _res;
}
}
else
{
lean_dec_ref(v_e_363_);
lean_dec_ref(v_k_362_);
struct lean_results_1 _res = {v___y_373_, v___y_374_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSimp___redArg___boxed(lean_object* v_scope_411_, lean_object* v_k_412_, lean_object* v_e_413_, lean_object* v_a_414_, lean_object* v_a_415_, lean_object* v_a_416_, lean_object* v_a_417_, lean_object* v_a_418_, lean_object* v_a_419_, lean_object* v_a_420_, lean_object* v_a_421_, lean_object* v_a_422_){
_start:
{
lean_object* v_res_423_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_runSimp___redArg(v_scope_411_, v_k_412_, v_e_413_, v_a_414_, v_a_415_, v_a_416_, v_a_417_, v_a_418_, v_a_419_, v_a_420_, v_a_421_);
v_res_423_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_423_, 0, _res.v0);
}
lean_dec(v_a_421_);
lean_dec_ref(v_a_420_);
lean_dec(v_a_419_);
lean_dec_ref(v_a_418_);
lean_dec(v_a_417_);
lean_dec_ref(v_a_416_);
lean_dec(v_a_415_);
lean_dec_ref(v_a_414_);
return v_res_423_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_runSimp(lean_object* v_scope_424_, lean_object* v_k_425_, lean_object* v_e_426_, lean_object* v_a_427_, lean_object* v_a_428_, lean_object* v_a_429_, lean_object* v_a_430_, lean_object* v_a_431_, lean_object* v_a_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_, lean_object* v_a_436_, lean_object* v_a_437_){
_start:
{
return l_Lean_Elab_Tactic_VCGen_runSimp___redArg(v_scope_424_, v_k_425_, v_e_426_, v_a_427_, v_a_428_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_runSimp___boxed(lean_object* v_scope_441_, lean_object* v_k_442_, lean_object* v_e_443_, lean_object* v_a_444_, lean_object* v_a_445_, lean_object* v_a_446_, lean_object* v_a_447_, lean_object* v_a_448_, lean_object* v_a_449_, lean_object* v_a_450_, lean_object* v_a_451_, lean_object* v_a_452_, lean_object* v_a_453_, lean_object* v_a_454_, lean_object* v_a_455_){
_start:
{
lean_object* v_res_456_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_runSimp(v_scope_441_, v_k_442_, v_e_443_, v_a_444_, v_a_445_, v_a_446_, v_a_447_, v_a_448_, v_a_449_, v_a_450_, v_a_451_, v_a_452_, v_a_453_, v_a_454_);
v_res_456_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_456_, 0, _res.v0);
}
lean_dec(v_a_454_);
lean_dec_ref(v_a_453_);
lean_dec(v_a_452_);
lean_dec_ref(v_a_451_);
lean_dec(v_a_450_);
lean_dec_ref(v_a_449_);
lean_dec(v_a_448_);
lean_dec_ref(v_a_447_);
lean_dec(v_a_446_);
lean_dec(v_a_445_);
lean_dec_ref(v_a_444_);
return v_res_456_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg___lam__0(lean_object* v_x_457_, lean_object* v___y_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_, lean_object* v___y_468_){
_start:
{
lean_object* v___x_470_; 
lean_inc(v___y_464_);
lean_inc_ref(v___y_463_);
lean_inc(v___y_462_);
lean_inc_ref(v___y_461_);
lean_inc(v___y_460_);
lean_inc(v___y_459_);
lean_inc_ref(v___y_458_);
v___x_470_ = lean_apply_12(v_x_457_, v___y_458_, v___y_459_, v___y_460_, v___y_461_, v___y_462_, v___y_463_, v___y_464_, v___y_465_, v___y_466_, v___y_467_, v___y_468_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_470_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_470_);
lean_dec_ref(v___x_470_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg___lam__0___boxed(lean_object* v_x_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_){
_start:
{
lean_object* v_res_484_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg___lam__0(v_x_471_, v___y_472_, v___y_473_, v___y_474_, v___y_475_, v___y_476_, v___y_477_, v___y_478_, v___y_479_, v___y_480_, v___y_481_, v___y_482_);
v_res_484_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_484_, 0, _res.v0);
}
lean_dec(v___y_478_);
lean_dec_ref(v___y_477_);
lean_dec(v___y_476_);
lean_dec_ref(v___y_475_);
lean_dec(v___y_474_);
lean_dec(v___y_473_);
lean_dec_ref(v___y_472_);
return v_res_484_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg(lean_object* v_mvarId_485_, lean_object* v_x_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_, lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_){
_start:
{
lean_object* v___f_499_; lean_object* v___y_500_; uint8_t v___y_501_; 
lean_inc(v___y_493_);
lean_inc_ref(v___y_492_);
lean_inc(v___y_491_);
lean_inc_ref(v___y_490_);
lean_inc(v___y_489_);
lean_inc(v___y_488_);
lean_inc_ref(v___y_487_);
v___f_499_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg___lam__0___boxed), 13, 8);
lean_closure_set(v___f_499_, 0, v_x_486_);
lean_closure_set(v___f_499_, 1, v___y_487_);
lean_closure_set(v___f_499_, 2, v___y_488_);
lean_closure_set(v___f_499_, 3, v___y_489_);
lean_closure_set(v___f_499_, 4, v___y_490_);
lean_closure_set(v___f_499_, 5, v___y_491_);
lean_closure_set(v___f_499_, 6, v___y_492_);
lean_closure_set(v___f_499_, 7, v___y_493_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_485_, v___f_499_, v___y_494_, v___y_495_, v___y_496_, v___y_497_);
v___y_500_ = _res.v0;
v___y_501_ = _res.v1;
}
if (v___y_501_ == 0)
{
struct lean_results_1 _res = {v___y_500_, v___y_501_};
return _res;
}
else
{
uint8_t v_tag_502_; 
v_tag_502_ = 1;
struct lean_results_1 _res = {v___y_500_, v_tag_502_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg___boxed(lean_object* v_mvarId_503_, lean_object* v_x_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_){
_start:
{
lean_object* v_res_517_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg(v_mvarId_503_, v_x_504_, v___y_505_, v___y_506_, v___y_507_, v___y_508_, v___y_509_, v___y_510_, v___y_511_, v___y_512_, v___y_513_, v___y_514_, v___y_515_);
v_res_517_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_517_, 0, _res.v0);
}
lean_dec(v___y_515_);
lean_dec_ref(v___y_514_);
lean_dec(v___y_513_);
lean_dec_ref(v___y_512_);
lean_dec(v___y_511_);
lean_dec_ref(v___y_510_);
lean_dec(v___y_509_);
lean_dec_ref(v___y_508_);
lean_dec(v___y_507_);
lean_dec(v___y_506_);
lean_dec_ref(v___y_505_);
return v_res_517_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0(lean_object* v_00_u03b1_518_, lean_object* v_mvarId_519_, lean_object* v_x_520_, lean_object* v___y_521_, lean_object* v___y_522_, lean_object* v___y_523_, lean_object* v___y_524_, lean_object* v___y_525_, lean_object* v___y_526_, lean_object* v___y_527_, lean_object* v___y_528_, lean_object* v___y_529_, lean_object* v___y_530_, lean_object* v___y_531_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg(v_mvarId_519_, v_x_520_, v___y_521_, v___y_522_, v___y_523_, v___y_524_, v___y_525_, v___y_526_, v___y_527_, v___y_528_, v___y_529_, v___y_530_, v___y_531_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___boxed(lean_object* v_00_u03b1_535_, lean_object* v_mvarId_536_, lean_object* v_x_537_, lean_object* v___y_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_, lean_object* v___y_546_, lean_object* v___y_547_, lean_object* v___y_548_, lean_object* v___y_549_){
_start:
{
lean_object* v_res_550_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0(v_00_u03b1_535_, v_mvarId_536_, v_x_537_, v___y_538_, v___y_539_, v___y_540_, v___y_541_, v___y_542_, v___y_543_, v___y_544_, v___y_545_, v___y_546_, v___y_547_, v___y_548_);
v_res_550_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_550_, 0, _res.v0);
}
lean_dec(v___y_548_);
lean_dec_ref(v___y_547_);
lean_dec(v___y_546_);
lean_dec_ref(v___y_545_);
lean_dec(v___y_544_);
lean_dec_ref(v___y_543_);
lean_dec(v___y_542_);
lean_dec_ref(v___y_541_);
lean_dec(v___y_540_);
lean_dec(v___y_539_);
lean_dec_ref(v___y_538_);
return v_res_550_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_Scope_simpGoal___lam__0(lean_object* v_goal_551_, lean_object* v_scope_552_, lean_object* v_k_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_, lean_object* v___y_563_, lean_object* v___y_564_){
_start:
{
lean_object* v___y_566_; uint8_t v___y_567_; 
lean_inc(v_goal_551_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_goal_551_, v___y_561_, v___y_562_, v___y_563_, v___y_564_);
v___y_566_ = _res.v0;
v___y_567_ = _res.v1;
}
if (v___y_567_ == 0)
{
lean_object* v___y_568_; uint8_t v___y_569_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_runSimp___redArg(v_scope_552_, v_k_553_, v___y_566_, v___y_554_, v___y_555_, v___y_559_, v___y_560_, v___y_561_, v___y_562_, v___y_563_, v___y_564_);
v___y_568_ = _res.v0;
v___y_569_ = _res.v1;
}
if (v___y_569_ == 0)
{
return l_Lean_Meta_Sym_Simp_Result_toSimpGoalResult(v___y_568_, v_goal_551_, v___y_559_, v___y_560_, v___y_561_, v___y_562_, v___y_563_, v___y_564_);
}
else
{
uint8_t v_tag_572_; 
lean_dec(v_goal_551_);
v_tag_572_ = 1;
struct lean_results_1 _res = {v___y_568_, v_tag_572_};
return _res;
}
}
else
{
uint8_t v_tag_573_; 
lean_dec_ref(v_k_553_);
lean_dec_ref(v_scope_552_);
lean_dec(v_goal_551_);
v_tag_573_ = 1;
struct lean_results_1 _res = {v___y_566_, v_tag_573_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_Scope_simpGoal___lam__0___boxed(lean_object* v_goal_574_, lean_object* v_scope_575_, lean_object* v_k_576_, lean_object* v___y_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_){
_start:
{
lean_object* v_res_589_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_Scope_simpGoal___lam__0(v_goal_574_, v_scope_575_, v_k_576_, v___y_577_, v___y_578_, v___y_579_, v___y_580_, v___y_581_, v___y_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_);
v_res_589_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_589_, 0, _res.v0);
}
lean_dec(v___y_587_);
lean_dec_ref(v___y_586_);
lean_dec(v___y_585_);
lean_dec_ref(v___y_584_);
lean_dec(v___y_583_);
lean_dec_ref(v___y_582_);
lean_dec(v___y_581_);
lean_dec_ref(v___y_580_);
lean_dec(v___y_579_);
lean_dec(v___y_578_);
lean_dec_ref(v___y_577_);
return v_res_589_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_Scope_simpGoal(lean_object* v_scope_590_, lean_object* v_k_591_, lean_object* v_goal_592_, lean_object* v_a_593_, lean_object* v_a_594_, lean_object* v_a_595_, lean_object* v_a_596_, lean_object* v_a_597_, lean_object* v_a_598_, lean_object* v_a_599_, lean_object* v_a_600_, lean_object* v_a_601_, lean_object* v_a_602_, lean_object* v_a_603_){
_start:
{
lean_object* v___f_605_; 
lean_inc(v_goal_592_);
v___f_605_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_VCGen_Scope_simpGoal___lam__0___boxed), 15, 3);
lean_closure_set(v___f_605_, 0, v_goal_592_);
lean_closure_set(v___f_605_, 1, v_scope_590_);
lean_closure_set(v___f_605_, 2, v_k_591_);
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_Scope_simpGoal_spec__0___redArg(v_goal_592_, v___f_605_, v_a_593_, v_a_594_, v_a_595_, v_a_596_, v_a_597_, v_a_598_, v_a_599_, v_a_600_, v_a_601_, v_a_602_, v_a_603_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_Scope_simpGoal___boxed(lean_object* v_scope_608_, lean_object* v_k_609_, lean_object* v_goal_610_, lean_object* v_a_611_, lean_object* v_a_612_, lean_object* v_a_613_, lean_object* v_a_614_, lean_object* v_a_615_, lean_object* v_a_616_, lean_object* v_a_617_, lean_object* v_a_618_, lean_object* v_a_619_, lean_object* v_a_620_, lean_object* v_a_621_, lean_object* v_a_622_){
_start:
{
lean_object* v_res_623_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_Scope_simpGoal(v_scope_608_, v_k_609_, v_goal_610_, v_a_611_, v_a_612_, v_a_613_, v_a_614_, v_a_615_, v_a_616_, v_a_617_, v_a_618_, v_a_619_, v_a_620_, v_a_621_);
v_res_623_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_623_, 0, _res.v0);
}
lean_dec(v_a_621_);
lean_dec_ref(v_a_620_);
lean_dec(v_a_619_);
lean_dec_ref(v_a_618_);
lean_dec(v_a_617_);
lean_dec_ref(v_a_616_);
lean_dec(v_a_615_);
lean_dec_ref(v_a_614_);
lean_dec(v_a_613_);
lean_dec(v_a_612_);
lean_dec_ref(v_a_611_);
return v_res_623_;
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
