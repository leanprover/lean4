// Lean compiler output
// Module: Lean.Meta.Sym.Grind
// Imports: public import Lean.Meta.Tactic.Grind.Types public import Lean.Meta.Sym.Simp.SimpM public import Lean.Meta.Sym.Apply public import Lean.Meta.Sym.Simp.Discharger import Lean.Meta.Tactic.Grind.Main import Lean.Meta.Sym.Simp.Goal import Lean.Meta.Sym.Intro import Lean.Meta.Sym.Util import Lean.Meta.Sym.InstantiateMVarsS import Lean.Meta.Tactic.Grind.Solve import Lean.Meta.Tactic.Assumption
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_solve(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_preprocessMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkGoalCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_instantiateMVarsS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getIssues___redArg(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_processHypotheses(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_BackwardRule_apply(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
struct lean_results_1 l_Lean_MVarId_assumptionCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_simpGoal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_introN(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_intros(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkGoal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkGoal___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_IntrosResult_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_IntrosResult_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_IntrosResult_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_IntrosResult_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_IntrosResult_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_IntrosResult_failed_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_IntrosResult_failed_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_IntrosResult_goal_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_IntrosResult_goal_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_introN(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_introN___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_intros(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_intros___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ApplyResult_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ApplyResult_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ApplyResult_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ApplyResult_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ApplyResult_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ApplyResult_failed_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ApplyResult_failed_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ApplyResult_goals_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ApplyResult_goals_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Goal_apply_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Goal_apply_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_apply(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_apply___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SimpGoalResult_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SimpGoalResult_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SimpGoalResult_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SimpGoalResult_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SimpGoalResult_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SimpGoalResult_noProgress_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SimpGoalResult_noProgress_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SimpGoalResult_closed_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SimpGoalResult_closed_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SimpGoalResult_goal_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SimpGoalResult_goal_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_simp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_simp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_simpIgnoringNoProgress(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_simpIgnoringNoProgress___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_internalize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_internalizeAll(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_internalizeAll___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_GrindResult_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_GrindResult_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_GrindResult_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_GrindResult_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_GrindResult_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_GrindResult_failed_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_GrindResult_failed_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_GrindResult_closed_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_GrindResult_closed_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_grind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_grind___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_assumption(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_assumption___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_mkSymSimpDischarger___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_mkSymSimpDischarger___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_mkSymSimpDischarger(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_mkSymSimpDischarger___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_mkSymSimpDischarger___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_mkSymSimpDischarger___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_mkSymSimpDischarger(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_mkSymSimpDischarger___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkGoal(lean_object* v_mvarId_1_, lean_object* v_a_2_, lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_, lean_object* v_a_6_, lean_object* v_a_7_, lean_object* v_a_8_, lean_object* v_a_9_, lean_object* v_a_10_){
_start:
{
lean_object* v___y_12_; uint8_t v___y_13_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_preprocessMVar(v_mvarId_1_, v_a_5_, v_a_6_, v_a_7_, v_a_8_, v_a_9_, v_a_10_);
v___y_12_ = _res.v0;
v___y_13_ = _res.v1;
}
if (v___y_13_ == 0)
{
return l_Lean_Meta_Grind_mkGoalCore(v___y_12_, v_a_2_, v_a_3_, v_a_4_, v_a_5_, v_a_6_, v_a_7_, v_a_8_, v_a_9_, v_a_10_);
}
else
{
uint8_t v_tag_16_; 
v_tag_16_ = 1;
struct lean_results_1 _res = {v___y_12_, v_tag_16_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkGoal___boxed(lean_object* v_mvarId_17_, lean_object* v_a_18_, lean_object* v_a_19_, lean_object* v_a_20_, lean_object* v_a_21_, lean_object* v_a_22_, lean_object* v_a_23_, lean_object* v_a_24_, lean_object* v_a_25_, lean_object* v_a_26_, lean_object* v_a_27_){
_start:
{
lean_object* v_res_28_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkGoal(v_mvarId_17_, v_a_18_, v_a_19_, v_a_20_, v_a_21_, v_a_22_, v_a_23_, v_a_24_, v_a_25_, v_a_26_);
v_res_28_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_28_, 0, _res.v0);
}
lean_dec(v_a_26_);
lean_dec_ref(v_a_25_);
lean_dec(v_a_24_);
lean_dec_ref(v_a_23_);
lean_dec(v_a_22_);
lean_dec_ref(v_a_21_);
lean_dec(v_a_20_);
lean_dec_ref(v_a_19_);
lean_dec(v_a_18_);
return v_res_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_IntrosResult_ctorIdx___impl(lean_object* v_x_29_){
_start:
{
lean_object* v___x_30_; 
v___x_30_ = lean_obj_tag_nat(v_x_29_);
return v___x_30_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_IntrosResult_ctorIdx___impl___boxed(lean_object* v_x_31_){
_start:
{
lean_object* v_res_32_; 
v_res_32_ = l_Lean_Meta_Grind_IntrosResult_ctorIdx___impl(v_x_31_);
lean_dec(v_x_31_);
return v_res_32_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_IntrosResult_ctorElim___redArg(lean_object* v_t_33_, lean_object* v_k_34_){
_start:
{
if (!lean_is_scalar(v_t_33_))
{
lean_object* v_newDecls_35_; lean_object* v_goal_36_; lean_object* v___x_37_; 
v_newDecls_35_ = lean_ctor_get(v_t_33_, 0);
lean_inc_ref(v_newDecls_35_);
v_goal_36_ = lean_ctor_get(v_t_33_, 1);
lean_inc_ref(v_goal_36_);
lean_dec_ref_known(v_t_33_, 2);
v___x_37_ = lean_apply_2(v_k_34_, v_newDecls_35_, v_goal_36_);
return v___x_37_;
}
else
{
return v_k_34_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_IntrosResult_ctorElim(lean_object* v_motive_38_, lean_object* v_ctorIdx_39_, lean_object* v_t_40_, lean_object* v_h_41_, lean_object* v_k_42_){
_start:
{
lean_object* v___x_43_; 
v___x_43_ = l_Lean_Meta_Grind_IntrosResult_ctorElim___redArg(v_t_40_, v_k_42_);
return v___x_43_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_IntrosResult_ctorElim___boxed(lean_object* v_motive_44_, lean_object* v_ctorIdx_45_, lean_object* v_t_46_, lean_object* v_h_47_, lean_object* v_k_48_){
_start:
{
lean_object* v_res_49_; 
v_res_49_ = l_Lean_Meta_Grind_IntrosResult_ctorElim(v_motive_44_, v_ctorIdx_45_, v_t_46_, v_h_47_, v_k_48_);
lean_dec(v_ctorIdx_45_);
return v_res_49_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_IntrosResult_failed_elim___redArg(lean_object* v_t_50_, lean_object* v_failed_51_){
_start:
{
lean_object* v___x_52_; 
v___x_52_ = l_Lean_Meta_Grind_IntrosResult_ctorElim___redArg(v_t_50_, v_failed_51_);
return v___x_52_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_IntrosResult_failed_elim(lean_object* v_motive_53_, lean_object* v_t_54_, lean_object* v_h_55_, lean_object* v_failed_56_){
_start:
{
lean_object* v___x_57_; 
v___x_57_ = l_Lean_Meta_Grind_IntrosResult_ctorElim___redArg(v_t_54_, v_failed_56_);
return v___x_57_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_IntrosResult_goal_elim___redArg(lean_object* v_t_58_, lean_object* v_goal_59_){
_start:
{
lean_object* v___x_60_; 
v___x_60_ = l_Lean_Meta_Grind_IntrosResult_ctorElim___redArg(v_t_58_, v_goal_59_);
return v___x_60_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_IntrosResult_goal_elim(lean_object* v_motive_61_, lean_object* v_t_62_, lean_object* v_h_63_, lean_object* v_goal_64_){
_start:
{
lean_object* v___x_65_; 
v___x_65_ = l_Lean_Meta_Grind_IntrosResult_ctorElim___redArg(v_t_62_, v_goal_64_);
return v___x_65_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_introN(lean_object* v_goal_66_, lean_object* v_num_67_, uint8_t v_hygienic_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_, lean_object* v_a_74_){
_start:
{
lean_object* v_toGoalState_76_; lean_object* v_mvarId_77_; lean_object* v___x_79_; uint8_t v_isShared_80_; uint8_t v_isSharedCheck_99_; 
v_toGoalState_76_ = lean_ctor_get(v_goal_66_, 0);
v_mvarId_77_ = lean_ctor_get(v_goal_66_, 1);
v_isSharedCheck_99_ = !lean_is_exclusive(v_goal_66_);
if (v_isSharedCheck_99_ == 0)
{
v___x_79_ = v_goal_66_;
v_isShared_80_ = v_isSharedCheck_99_;
goto v_resetjp_78_;
}
else
{
lean_inc(v_mvarId_77_);
lean_inc(v_toGoalState_76_);
lean_dec(v_goal_66_);
v___x_79_ = lean_box(0);
v_isShared_80_ = v_isSharedCheck_99_;
goto v_resetjp_78_;
}
v_resetjp_78_:
{
lean_object* v___y_81_; uint8_t v___y_82_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_introN(v_mvarId_77_, v_num_67_, v_hygienic_68_, v_a_69_, v_a_70_, v_a_71_, v_a_72_, v_a_73_, v_a_74_);
v___y_81_ = _res.v0;
v___y_82_ = _res.v1;
}
if (v___y_82_ == 0)
{
if (lean_obj_tag(v___y_81_) == 1)
{
lean_object* v_newDecls_83_; lean_object* v_mvarId_84_; lean_object* v___x_86_; uint8_t v_isShared_87_; uint8_t v_isSharedCheck_95_; 
v_newDecls_83_ = lean_ctor_get(v___y_81_, 0);
v_mvarId_84_ = lean_ctor_get(v___y_81_, 1);
v_isSharedCheck_95_ = !lean_is_exclusive(v___y_81_);
if (v_isSharedCheck_95_ == 0)
{
v___x_86_ = v___y_81_;
v_isShared_87_ = v_isSharedCheck_95_;
goto v_resetjp_85_;
}
else
{
lean_inc(v_mvarId_84_);
lean_inc(v_newDecls_83_);
lean_dec(v___y_81_);
v___x_86_ = lean_box(0);
v_isShared_87_ = v_isSharedCheck_95_;
goto v_resetjp_85_;
}
v_resetjp_85_:
{
lean_object* v___x_89_; 
if (v_isShared_80_ == 0)
{
lean_ctor_set(v___x_79_, 1, v_mvarId_84_);
v___x_89_ = v___x_79_;
goto v_reusejp_88_;
}
else
{
lean_object* v_reuseFailAlloc_94_; 
v_reuseFailAlloc_94_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_94_, 0, v_toGoalState_76_);
lean_ctor_set(v_reuseFailAlloc_94_, 1, v_mvarId_84_);
v___x_89_ = v_reuseFailAlloc_94_;
goto v_reusejp_88_;
}
v_reusejp_88_:
{
lean_object* v___x_91_; 
if (v_isShared_87_ == 0)
{
lean_ctor_set(v___x_86_, 1, v___x_89_);
v___x_91_ = v___x_86_;
goto v_reusejp_90_;
}
else
{
lean_object* v_reuseFailAlloc_93_; 
v_reuseFailAlloc_93_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_93_, 0, v_newDecls_83_);
lean_ctor_set(v_reuseFailAlloc_93_, 1, v___x_89_);
v___x_91_ = v_reuseFailAlloc_93_;
goto v_reusejp_90_;
}
v_reusejp_90_:
{
uint8_t v_tag_92_; 
v_tag_92_ = 0;
struct lean_results_1 _res = {v___x_91_, v_tag_92_};
return _res;
}
}
}
}
else
{
lean_object* v___x_96_; uint8_t v_tag_97_; 
lean_dec(v___y_81_);
lean_del_object(v___x_79_);
lean_dec_ref(v_toGoalState_76_);
v___x_96_ = lean_box(0);
v_tag_97_ = 0;
struct lean_results_1 _res = {v___x_96_, v_tag_97_};
return _res;
}
}
else
{
uint8_t v_tag_98_; 
lean_del_object(v___x_79_);
lean_dec_ref(v_toGoalState_76_);
v_tag_98_ = 1;
struct lean_results_1 _res = {v___y_81_, v_tag_98_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_introN___boxed(lean_object* v_goal_100_, lean_object* v_num_101_, lean_object* v_hygienic_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_){
_start:
{
uint8_t v_hygienic_boxed_110_; lean_object* v_res_111_; 
v_hygienic_boxed_110_ = lean_unbox(v_hygienic_102_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_introN(v_goal_100_, v_num_101_, v_hygienic_boxed_110_, v_a_103_, v_a_104_, v_a_105_, v_a_106_, v_a_107_, v_a_108_);
v_res_111_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_111_, 0, _res.v0);
}
lean_dec(v_a_108_);
lean_dec_ref(v_a_107_);
lean_dec(v_a_106_);
lean_dec_ref(v_a_105_);
lean_dec(v_a_104_);
lean_dec_ref(v_a_103_);
return v_res_111_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_intros(lean_object* v_goal_112_, lean_object* v_names_113_, uint8_t v_hygienic_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_, lean_object* v_a_120_){
_start:
{
lean_object* v_toGoalState_122_; lean_object* v_mvarId_123_; lean_object* v___x_125_; uint8_t v_isShared_126_; uint8_t v_isSharedCheck_145_; 
v_toGoalState_122_ = lean_ctor_get(v_goal_112_, 0);
v_mvarId_123_ = lean_ctor_get(v_goal_112_, 1);
v_isSharedCheck_145_ = !lean_is_exclusive(v_goal_112_);
if (v_isSharedCheck_145_ == 0)
{
v___x_125_ = v_goal_112_;
v_isShared_126_ = v_isSharedCheck_145_;
goto v_resetjp_124_;
}
else
{
lean_inc(v_mvarId_123_);
lean_inc(v_toGoalState_122_);
lean_dec(v_goal_112_);
v___x_125_ = lean_box(0);
v_isShared_126_ = v_isSharedCheck_145_;
goto v_resetjp_124_;
}
v_resetjp_124_:
{
lean_object* v___y_127_; uint8_t v___y_128_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_intros(v_mvarId_123_, v_names_113_, v_hygienic_114_, v_a_115_, v_a_116_, v_a_117_, v_a_118_, v_a_119_, v_a_120_);
v___y_127_ = _res.v0;
v___y_128_ = _res.v1;
}
if (v___y_128_ == 0)
{
if (lean_obj_tag(v___y_127_) == 1)
{
lean_object* v_newDecls_129_; lean_object* v_mvarId_130_; lean_object* v___x_132_; uint8_t v_isShared_133_; uint8_t v_isSharedCheck_141_; 
v_newDecls_129_ = lean_ctor_get(v___y_127_, 0);
v_mvarId_130_ = lean_ctor_get(v___y_127_, 1);
v_isSharedCheck_141_ = !lean_is_exclusive(v___y_127_);
if (v_isSharedCheck_141_ == 0)
{
v___x_132_ = v___y_127_;
v_isShared_133_ = v_isSharedCheck_141_;
goto v_resetjp_131_;
}
else
{
lean_inc(v_mvarId_130_);
lean_inc(v_newDecls_129_);
lean_dec(v___y_127_);
v___x_132_ = lean_box(0);
v_isShared_133_ = v_isSharedCheck_141_;
goto v_resetjp_131_;
}
v_resetjp_131_:
{
lean_object* v___x_135_; 
if (v_isShared_126_ == 0)
{
lean_ctor_set(v___x_125_, 1, v_mvarId_130_);
v___x_135_ = v___x_125_;
goto v_reusejp_134_;
}
else
{
lean_object* v_reuseFailAlloc_140_; 
v_reuseFailAlloc_140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_140_, 0, v_toGoalState_122_);
lean_ctor_set(v_reuseFailAlloc_140_, 1, v_mvarId_130_);
v___x_135_ = v_reuseFailAlloc_140_;
goto v_reusejp_134_;
}
v_reusejp_134_:
{
lean_object* v___x_137_; 
if (v_isShared_133_ == 0)
{
lean_ctor_set(v___x_132_, 1, v___x_135_);
v___x_137_ = v___x_132_;
goto v_reusejp_136_;
}
else
{
lean_object* v_reuseFailAlloc_139_; 
v_reuseFailAlloc_139_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_139_, 0, v_newDecls_129_);
lean_ctor_set(v_reuseFailAlloc_139_, 1, v___x_135_);
v___x_137_ = v_reuseFailAlloc_139_;
goto v_reusejp_136_;
}
v_reusejp_136_:
{
uint8_t v_tag_138_; 
v_tag_138_ = 0;
struct lean_results_1 _res = {v___x_137_, v_tag_138_};
return _res;
}
}
}
}
else
{
lean_object* v___x_142_; uint8_t v_tag_143_; 
lean_dec(v___y_127_);
lean_del_object(v___x_125_);
lean_dec_ref(v_toGoalState_122_);
v___x_142_ = lean_box(0);
v_tag_143_ = 0;
struct lean_results_1 _res = {v___x_142_, v_tag_143_};
return _res;
}
}
else
{
uint8_t v_tag_144_; 
lean_del_object(v___x_125_);
lean_dec_ref(v_toGoalState_122_);
v_tag_144_ = 1;
struct lean_results_1 _res = {v___y_127_, v_tag_144_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_intros___boxed(lean_object* v_goal_146_, lean_object* v_names_147_, lean_object* v_hygienic_148_, lean_object* v_a_149_, lean_object* v_a_150_, lean_object* v_a_151_, lean_object* v_a_152_, lean_object* v_a_153_, lean_object* v_a_154_, lean_object* v_a_155_){
_start:
{
uint8_t v_hygienic_boxed_156_; lean_object* v_res_157_; 
v_hygienic_boxed_156_ = lean_unbox(v_hygienic_148_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_intros(v_goal_146_, v_names_147_, v_hygienic_boxed_156_, v_a_149_, v_a_150_, v_a_151_, v_a_152_, v_a_153_, v_a_154_);
v_res_157_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_157_, 0, _res.v0);
}
lean_dec(v_a_154_);
lean_dec_ref(v_a_153_);
lean_dec(v_a_152_);
lean_dec_ref(v_a_151_);
lean_dec(v_a_150_);
lean_dec_ref(v_a_149_);
return v_res_157_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ApplyResult_ctorIdx___impl(lean_object* v_x_158_){
_start:
{
lean_object* v___x_159_; 
v___x_159_ = lean_obj_tag_nat(v_x_158_);
return v___x_159_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ApplyResult_ctorIdx___impl___boxed(lean_object* v_x_160_){
_start:
{
lean_object* v_res_161_; 
v_res_161_ = l_Lean_Meta_Grind_ApplyResult_ctorIdx___impl(v_x_160_);
lean_dec(v_x_160_);
return v_res_161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ApplyResult_ctorElim___redArg(lean_object* v_t_162_, lean_object* v_k_163_){
_start:
{
if (!lean_is_scalar(v_t_162_))
{
lean_object* v_subgoals_164_; lean_object* v___x_165_; 
v_subgoals_164_ = lean_ctor_get(v_t_162_, 0);
lean_inc(v_subgoals_164_);
lean_dec_ref_known(v_t_162_, 1);
v___x_165_ = lean_apply_1(v_k_163_, v_subgoals_164_);
return v___x_165_;
}
else
{
return v_k_163_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ApplyResult_ctorElim(lean_object* v_motive_166_, lean_object* v_ctorIdx_167_, lean_object* v_t_168_, lean_object* v_h_169_, lean_object* v_k_170_){
_start:
{
lean_object* v___x_171_; 
v___x_171_ = l_Lean_Meta_Grind_ApplyResult_ctorElim___redArg(v_t_168_, v_k_170_);
return v___x_171_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ApplyResult_ctorElim___boxed(lean_object* v_motive_172_, lean_object* v_ctorIdx_173_, lean_object* v_t_174_, lean_object* v_h_175_, lean_object* v_k_176_){
_start:
{
lean_object* v_res_177_; 
v_res_177_ = l_Lean_Meta_Grind_ApplyResult_ctorElim(v_motive_172_, v_ctorIdx_173_, v_t_174_, v_h_175_, v_k_176_);
lean_dec(v_ctorIdx_173_);
return v_res_177_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ApplyResult_failed_elim___redArg(lean_object* v_t_178_, lean_object* v_failed_179_){
_start:
{
lean_object* v___x_180_; 
v___x_180_ = l_Lean_Meta_Grind_ApplyResult_ctorElim___redArg(v_t_178_, v_failed_179_);
return v___x_180_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ApplyResult_failed_elim(lean_object* v_motive_181_, lean_object* v_t_182_, lean_object* v_h_183_, lean_object* v_failed_184_){
_start:
{
lean_object* v___x_185_; 
v___x_185_ = l_Lean_Meta_Grind_ApplyResult_ctorElim___redArg(v_t_182_, v_failed_184_);
return v___x_185_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ApplyResult_goals_elim___redArg(lean_object* v_t_186_, lean_object* v_goals_187_){
_start:
{
lean_object* v___x_188_; 
v___x_188_ = l_Lean_Meta_Grind_ApplyResult_ctorElim___redArg(v_t_186_, v_goals_187_);
return v___x_188_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ApplyResult_goals_elim(lean_object* v_motive_189_, lean_object* v_t_190_, lean_object* v_h_191_, lean_object* v_goals_192_){
_start:
{
lean_object* v___x_193_; 
v___x_193_ = l_Lean_Meta_Grind_ApplyResult_ctorElim___redArg(v_t_190_, v_goals_192_);
return v___x_193_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Goal_apply_spec__0(lean_object* v_goal_194_, lean_object* v_a_195_, lean_object* v_a_196_){
_start:
{
if (!lean_is_scalar(v_a_195_))
{
lean_object* v_head_198_; lean_object* v_tail_199_; lean_object* v___x_201_; uint8_t v_isShared_202_; uint8_t v_isSharedCheck_209_; 
v_head_198_ = lean_ctor_get(v_a_195_, 0);
v_tail_199_ = lean_ctor_get(v_a_195_, 1);
v_isSharedCheck_209_ = !lean_is_exclusive(v_a_195_);
if (v_isSharedCheck_209_ == 0)
{
v___x_201_ = v_a_195_;
v_isShared_202_ = v_isSharedCheck_209_;
goto v_resetjp_200_;
}
else
{
lean_inc(v_tail_199_);
lean_inc(v_head_198_);
lean_dec(v_a_195_);
v___x_201_ = lean_box(0);
v_isShared_202_ = v_isSharedCheck_209_;
goto v_resetjp_200_;
}
v_resetjp_200_:
{
lean_object* v_toGoalState_203_; lean_object* v___x_204_; lean_object* v___x_206_; 
v_toGoalState_203_ = lean_ctor_get(v_goal_194_, 0);
lean_inc_ref(v_toGoalState_203_);
v___x_204_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_204_, 0, v_toGoalState_203_);
lean_ctor_set(v___x_204_, 1, v_head_198_);
if (v_isShared_202_ == 0)
{
lean_ctor_set(v___x_201_, 1, v_a_196_);
lean_ctor_set(v___x_201_, 0, v___x_204_);
v___x_206_ = v___x_201_;
goto v_reusejp_205_;
}
else
{
lean_object* v_reuseFailAlloc_208_; 
v_reuseFailAlloc_208_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_208_, 0, v___x_204_);
lean_ctor_set(v_reuseFailAlloc_208_, 1, v_a_196_);
v___x_206_ = v_reuseFailAlloc_208_;
goto v_reusejp_205_;
}
v_reusejp_205_:
{
v_a_195_ = v_tail_199_;
v_a_196_ = v___x_206_;
goto _start;
}
}
}
else
{
lean_object* v___x_197_; 
v___x_197_ = l_List_reverse___redArg(v_a_196_);
return v___x_197_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Goal_apply_spec__0___boxed(lean_object* v_goal_210_, lean_object* v_a_211_, lean_object* v_a_212_){
_start:
{
lean_object* v_res_213_; 
v_res_213_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Goal_apply_spec__0(v_goal_210_, v_a_211_, v_a_212_);
lean_dec_ref(v_goal_210_);
return v_res_213_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_apply(lean_object* v_goal_214_, lean_object* v_rule_215_, lean_object* v_a_216_, lean_object* v_a_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_){
_start:
{
lean_object* v_mvarId_223_; lean_object* v___y_224_; uint8_t v___y_225_; 
v_mvarId_223_ = lean_ctor_get(v_goal_214_, 1);
lean_inc(v_mvarId_223_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_BackwardRule_apply(v_mvarId_223_, v_rule_215_, v_a_216_, v_a_217_, v_a_218_, v_a_219_, v_a_220_, v_a_221_);
v___y_224_ = _res.v0;
v___y_225_ = _res.v1;
}
if (v___y_225_ == 0)
{
if (lean_obj_tag(v___y_224_) == 1)
{
lean_object* v_mvarIds_226_; lean_object* v___x_228_; uint8_t v_isShared_229_; uint8_t v_isSharedCheck_236_; 
v_mvarIds_226_ = lean_ctor_get(v___y_224_, 0);
v_isSharedCheck_236_ = !lean_is_exclusive(v___y_224_);
if (v_isSharedCheck_236_ == 0)
{
v___x_228_ = v___y_224_;
v_isShared_229_ = v_isSharedCheck_236_;
goto v_resetjp_227_;
}
else
{
lean_inc(v_mvarIds_226_);
lean_dec(v___y_224_);
v___x_228_ = lean_box(0);
v_isShared_229_ = v_isSharedCheck_236_;
goto v_resetjp_227_;
}
v_resetjp_227_:
{
lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_233_; 
v___x_230_ = lean_box(0);
v___x_231_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Goal_apply_spec__0(v_goal_214_, v_mvarIds_226_, v___x_230_);
lean_dec_ref(v_goal_214_);
if (v_isShared_229_ == 0)
{
lean_ctor_set(v___x_228_, 0, v___x_231_);
v___x_233_ = v___x_228_;
goto v_reusejp_232_;
}
else
{
lean_object* v_reuseFailAlloc_235_; 
v_reuseFailAlloc_235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_235_, 0, v___x_231_);
v___x_233_ = v_reuseFailAlloc_235_;
goto v_reusejp_232_;
}
v_reusejp_232_:
{
uint8_t v_tag_234_; 
v_tag_234_ = 0;
struct lean_results_1 _res = {v___x_233_, v_tag_234_};
return _res;
}
}
}
else
{
lean_object* v___x_237_; uint8_t v_tag_238_; 
lean_dec(v___y_224_);
lean_dec_ref(v_goal_214_);
v___x_237_ = lean_box(0);
v_tag_238_ = 0;
struct lean_results_1 _res = {v___x_237_, v_tag_238_};
return _res;
}
}
else
{
uint8_t v_tag_239_; 
lean_dec_ref(v_goal_214_);
v_tag_239_ = 1;
struct lean_results_1 _res = {v___y_224_, v_tag_239_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_apply___boxed(lean_object* v_goal_240_, lean_object* v_rule_241_, lean_object* v_a_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_, lean_object* v_a_246_, lean_object* v_a_247_, lean_object* v_a_248_){
_start:
{
lean_object* v_res_249_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_apply(v_goal_240_, v_rule_241_, v_a_242_, v_a_243_, v_a_244_, v_a_245_, v_a_246_, v_a_247_);
v_res_249_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_249_, 0, _res.v0);
}
lean_dec(v_a_247_);
lean_dec_ref(v_a_246_);
lean_dec(v_a_245_);
lean_dec_ref(v_a_244_);
lean_dec(v_a_243_);
lean_dec_ref(v_a_242_);
return v_res_249_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SimpGoalResult_ctorIdx___impl(lean_object* v_x_250_){
_start:
{
lean_object* v___x_251_; 
v___x_251_ = lean_obj_tag_nat(v_x_250_);
return v___x_251_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SimpGoalResult_ctorIdx___impl___boxed(lean_object* v_x_252_){
_start:
{
lean_object* v_res_253_; 
v_res_253_ = l_Lean_Meta_Grind_SimpGoalResult_ctorIdx___impl(v_x_252_);
lean_dec(v_x_252_);
return v_res_253_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SimpGoalResult_ctorElim___redArg(lean_object* v_t_254_, lean_object* v_k_255_){
_start:
{
if (lean_obj_tag(v_t_254_) == 2)
{
lean_object* v_goal_256_; lean_object* v___x_257_; 
v_goal_256_ = lean_ctor_get(v_t_254_, 0);
lean_inc_ref(v_goal_256_);
lean_dec_ref_known(v_t_254_, 1);
v___x_257_ = lean_apply_1(v_k_255_, v_goal_256_);
return v___x_257_;
}
else
{
lean_dec(v_t_254_);
return v_k_255_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SimpGoalResult_ctorElim(lean_object* v_motive_258_, lean_object* v_ctorIdx_259_, lean_object* v_t_260_, lean_object* v_h_261_, lean_object* v_k_262_){
_start:
{
lean_object* v___x_263_; 
v___x_263_ = l_Lean_Meta_Grind_SimpGoalResult_ctorElim___redArg(v_t_260_, v_k_262_);
return v___x_263_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SimpGoalResult_ctorElim___boxed(lean_object* v_motive_264_, lean_object* v_ctorIdx_265_, lean_object* v_t_266_, lean_object* v_h_267_, lean_object* v_k_268_){
_start:
{
lean_object* v_res_269_; 
v_res_269_ = l_Lean_Meta_Grind_SimpGoalResult_ctorElim(v_motive_264_, v_ctorIdx_265_, v_t_266_, v_h_267_, v_k_268_);
lean_dec(v_ctorIdx_265_);
return v_res_269_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SimpGoalResult_noProgress_elim___redArg(lean_object* v_t_270_, lean_object* v_noProgress_271_){
_start:
{
lean_object* v___x_272_; 
v___x_272_ = l_Lean_Meta_Grind_SimpGoalResult_ctorElim___redArg(v_t_270_, v_noProgress_271_);
return v___x_272_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SimpGoalResult_noProgress_elim(lean_object* v_motive_273_, lean_object* v_t_274_, lean_object* v_h_275_, lean_object* v_noProgress_276_){
_start:
{
lean_object* v___x_277_; 
v___x_277_ = l_Lean_Meta_Grind_SimpGoalResult_ctorElim___redArg(v_t_274_, v_noProgress_276_);
return v___x_277_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SimpGoalResult_closed_elim___redArg(lean_object* v_t_278_, lean_object* v_closed_279_){
_start:
{
lean_object* v___x_280_; 
v___x_280_ = l_Lean_Meta_Grind_SimpGoalResult_ctorElim___redArg(v_t_278_, v_closed_279_);
return v___x_280_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SimpGoalResult_closed_elim(lean_object* v_motive_281_, lean_object* v_t_282_, lean_object* v_h_283_, lean_object* v_closed_284_){
_start:
{
lean_object* v___x_285_; 
v___x_285_ = l_Lean_Meta_Grind_SimpGoalResult_ctorElim___redArg(v_t_282_, v_closed_284_);
return v___x_285_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SimpGoalResult_goal_elim___redArg(lean_object* v_t_286_, lean_object* v_goal_287_){
_start:
{
lean_object* v___x_288_; 
v___x_288_ = l_Lean_Meta_Grind_SimpGoalResult_ctorElim___redArg(v_t_286_, v_goal_287_);
return v___x_288_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SimpGoalResult_goal_elim(lean_object* v_motive_289_, lean_object* v_t_290_, lean_object* v_h_291_, lean_object* v_goal_292_){
_start:
{
lean_object* v___x_293_; 
v___x_293_ = l_Lean_Meta_Grind_SimpGoalResult_ctorElim___redArg(v_t_290_, v_goal_292_);
return v___x_293_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_simp(lean_object* v_goal_294_, lean_object* v_methods_295_, lean_object* v_config_296_, lean_object* v_a_297_, lean_object* v_a_298_, lean_object* v_a_299_, lean_object* v_a_300_, lean_object* v_a_301_, lean_object* v_a_302_){
_start:
{
lean_object* v_toGoalState_304_; lean_object* v_mvarId_305_; lean_object* v___x_307_; uint8_t v_isShared_308_; uint8_t v_isSharedCheck_328_; 
v_toGoalState_304_ = lean_ctor_get(v_goal_294_, 0);
v_mvarId_305_ = lean_ctor_get(v_goal_294_, 1);
v_isSharedCheck_328_ = !lean_is_exclusive(v_goal_294_);
if (v_isSharedCheck_328_ == 0)
{
v___x_307_ = v_goal_294_;
v_isShared_308_ = v_isSharedCheck_328_;
goto v_resetjp_306_;
}
else
{
lean_inc(v_mvarId_305_);
lean_inc(v_toGoalState_304_);
lean_dec(v_goal_294_);
v___x_307_ = lean_box(0);
v_isShared_308_ = v_isSharedCheck_328_;
goto v_resetjp_306_;
}
v_resetjp_306_:
{
lean_object* v___y_309_; uint8_t v___y_310_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_simpGoal(v_mvarId_305_, v_methods_295_, v_config_296_, v_a_297_, v_a_298_, v_a_299_, v_a_300_, v_a_301_, v_a_302_);
v___y_309_ = _res.v0;
v___y_310_ = _res.v1;
}
if (v___y_310_ == 0)
{
if (!lean_is_scalar(v___y_309_))
{
lean_object* v_mvarId_315_; lean_object* v___x_317_; uint8_t v_isShared_318_; uint8_t v_isSharedCheck_326_; 
v_mvarId_315_ = lean_ctor_get(v___y_309_, 0);
v_isSharedCheck_326_ = !lean_is_exclusive(v___y_309_);
if (v_isSharedCheck_326_ == 0)
{
v___x_317_ = v___y_309_;
v_isShared_318_ = v_isSharedCheck_326_;
goto v_resetjp_316_;
}
else
{
lean_inc(v_mvarId_315_);
lean_dec(v___y_309_);
v___x_317_ = lean_box(0);
v_isShared_318_ = v_isSharedCheck_326_;
goto v_resetjp_316_;
}
v_resetjp_316_:
{
lean_object* v___x_320_; 
if (v_isShared_308_ == 0)
{
lean_ctor_set(v___x_307_, 1, v_mvarId_315_);
v___x_320_ = v___x_307_;
goto v_reusejp_319_;
}
else
{
lean_object* v_reuseFailAlloc_325_; 
v_reuseFailAlloc_325_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_325_, 0, v_toGoalState_304_);
lean_ctor_set(v_reuseFailAlloc_325_, 1, v_mvarId_315_);
v___x_320_ = v_reuseFailAlloc_325_;
goto v_reusejp_319_;
}
v_reusejp_319_:
{
lean_object* v___x_322_; 
if (v_isShared_318_ == 0)
{
lean_ctor_set(v___x_317_, 0, v___x_320_);
v___x_322_ = v___x_317_;
goto v_reusejp_321_;
}
else
{
lean_object* v_reuseFailAlloc_324_; 
v_reuseFailAlloc_324_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_324_, 0, v___x_320_);
v___x_322_ = v_reuseFailAlloc_324_;
goto v_reusejp_321_;
}
v_reusejp_321_:
{
uint8_t v_tag_323_; 
v_tag_323_ = 0;
struct lean_results_1 _res = {v___x_322_, v_tag_323_};
return _res;
}
}
}
}
else
switch(lean_unbox(v___y_309_))
{
case 0:
{
lean_object* v___x_311_; uint8_t v_tag_312_; 
lean_del_object(v___x_307_);
lean_dec_ref(v_toGoalState_304_);
v___x_311_ = lean_box(0);
v_tag_312_ = 0;
struct lean_results_1 _res = {v___x_311_, v_tag_312_};
return _res;
}
case 1:
{
lean_object* v___x_313_; uint8_t v_tag_314_; 
lean_del_object(v___x_307_);
lean_dec_ref(v_toGoalState_304_);
v___x_313_ = lean_box(1);
v_tag_314_ = 0;
struct lean_results_1 _res = {v___x_313_, v_tag_314_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_327_; 
lean_del_object(v___x_307_);
lean_dec_ref(v_toGoalState_304_);
v_tag_327_ = 1;
struct lean_results_1 _res = {v___y_309_, v_tag_327_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_simp___boxed(lean_object* v_goal_329_, lean_object* v_methods_330_, lean_object* v_config_331_, lean_object* v_a_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_, lean_object* v_a_338_){
_start:
{
lean_object* v_res_339_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_simp(v_goal_329_, v_methods_330_, v_config_331_, v_a_332_, v_a_333_, v_a_334_, v_a_335_, v_a_336_, v_a_337_);
v_res_339_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_339_, 0, _res.v0);
}
lean_dec(v_a_337_);
lean_dec_ref(v_a_336_);
lean_dec(v_a_335_);
lean_dec_ref(v_a_334_);
lean_dec(v_a_333_);
lean_dec_ref(v_a_332_);
return v_res_339_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_simpIgnoringNoProgress(lean_object* v_goal_340_, lean_object* v_methods_341_, lean_object* v_config_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_){
_start:
{
lean_object* v_toGoalState_350_; lean_object* v_mvarId_351_; lean_object* v___y_352_; uint8_t v___y_353_; 
v_toGoalState_350_ = lean_ctor_get(v_goal_340_, 0);
v_mvarId_351_ = lean_ctor_get(v_goal_340_, 1);
lean_inc(v_mvarId_351_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_simpGoal(v_mvarId_351_, v_methods_341_, v_config_342_, v_a_343_, v_a_344_, v_a_345_, v_a_346_, v_a_347_, v_a_348_);
v___y_352_ = _res.v0;
v___y_353_ = _res.v1;
}
if (v___y_353_ == 0)
{
if (!lean_is_scalar(v___y_352_))
{
lean_object* v___x_359_; uint8_t v_isShared_360_; uint8_t v_isSharedCheck_373_; 
lean_inc_ref(v_toGoalState_350_);
v_isSharedCheck_373_ = !lean_is_exclusive(v_goal_340_);
if (v_isSharedCheck_373_ == 0)
{
lean_object* v_unused_374_; lean_object* v_unused_375_; 
v_unused_374_ = lean_ctor_get(v_goal_340_, 1);
lean_dec(v_unused_374_);
v_unused_375_ = lean_ctor_get(v_goal_340_, 0);
lean_dec(v_unused_375_);
v___x_359_ = v_goal_340_;
v_isShared_360_ = v_isSharedCheck_373_;
goto v_resetjp_358_;
}
else
{
lean_dec(v_goal_340_);
v___x_359_ = lean_box(0);
v_isShared_360_ = v_isSharedCheck_373_;
goto v_resetjp_358_;
}
v_resetjp_358_:
{
lean_object* v_mvarId_361_; lean_object* v___x_363_; uint8_t v_isShared_364_; uint8_t v_isSharedCheck_372_; 
v_mvarId_361_ = lean_ctor_get(v___y_352_, 0);
v_isSharedCheck_372_ = !lean_is_exclusive(v___y_352_);
if (v_isSharedCheck_372_ == 0)
{
v___x_363_ = v___y_352_;
v_isShared_364_ = v_isSharedCheck_372_;
goto v_resetjp_362_;
}
else
{
lean_inc(v_mvarId_361_);
lean_dec(v___y_352_);
v___x_363_ = lean_box(0);
v_isShared_364_ = v_isSharedCheck_372_;
goto v_resetjp_362_;
}
v_resetjp_362_:
{
lean_object* v___x_366_; 
if (v_isShared_360_ == 0)
{
lean_ctor_set(v___x_359_, 1, v_mvarId_361_);
v___x_366_ = v___x_359_;
goto v_reusejp_365_;
}
else
{
lean_object* v_reuseFailAlloc_371_; 
v_reuseFailAlloc_371_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_371_, 0, v_toGoalState_350_);
lean_ctor_set(v_reuseFailAlloc_371_, 1, v_mvarId_361_);
v___x_366_ = v_reuseFailAlloc_371_;
goto v_reusejp_365_;
}
v_reusejp_365_:
{
lean_object* v___x_368_; 
if (v_isShared_364_ == 0)
{
lean_ctor_set(v___x_363_, 0, v___x_366_);
v___x_368_ = v___x_363_;
goto v_reusejp_367_;
}
else
{
lean_object* v_reuseFailAlloc_370_; 
v_reuseFailAlloc_370_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_370_, 0, v___x_366_);
v___x_368_ = v_reuseFailAlloc_370_;
goto v_reusejp_367_;
}
v_reusejp_367_:
{
uint8_t v_tag_369_; 
v_tag_369_ = 0;
struct lean_results_1 _res = {v___x_368_, v_tag_369_};
return _res;
}
}
}
}
}
else
switch(lean_unbox(v___y_352_))
{
case 0:
{
lean_object* v___x_354_; uint8_t v_tag_355_; 
v___x_354_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_354_, 0, v_goal_340_);
v_tag_355_ = 0;
struct lean_results_1 _res = {v___x_354_, v_tag_355_};
return _res;
}
case 1:
{
lean_object* v___x_356_; uint8_t v_tag_357_; 
lean_dec_ref(v_goal_340_);
v___x_356_ = lean_box(1);
v_tag_357_ = 0;
struct lean_results_1 _res = {v___x_356_, v_tag_357_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_376_; 
lean_dec_ref(v_goal_340_);
v_tag_376_ = 1;
struct lean_results_1 _res = {v___y_352_, v_tag_376_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_simpIgnoringNoProgress___boxed(lean_object* v_goal_377_, lean_object* v_methods_378_, lean_object* v_config_379_, lean_object* v_a_380_, lean_object* v_a_381_, lean_object* v_a_382_, lean_object* v_a_383_, lean_object* v_a_384_, lean_object* v_a_385_, lean_object* v_a_386_){
_start:
{
lean_object* v_res_387_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_simpIgnoringNoProgress(v_goal_377_, v_methods_378_, v_config_379_, v_a_380_, v_a_381_, v_a_382_, v_a_383_, v_a_384_, v_a_385_);
v_res_387_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_387_, 0, _res.v0);
}
lean_dec(v_a_385_);
lean_dec_ref(v_a_384_);
lean_dec(v_a_383_);
lean_dec_ref(v_a_382_);
lean_dec(v_a_381_);
lean_dec_ref(v_a_380_);
return v_res_387_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_internalize(lean_object* v_goal_388_, lean_object* v_num_389_, lean_object* v_a_390_, lean_object* v_a_391_, lean_object* v_a_392_, lean_object* v_a_393_, lean_object* v_a_394_, lean_object* v_a_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_){
_start:
{
lean_object* v___x_400_; 
v___x_400_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_400_, 0, v_num_389_);
return l_Lean_Meta_Grind_processHypotheses(v_goal_388_, v___x_400_, v_a_390_, v_a_391_, v_a_392_, v_a_393_, v_a_394_, v_a_395_, v_a_396_, v_a_397_, v_a_398_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_internalize___boxed(lean_object* v_goal_403_, lean_object* v_num_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_, lean_object* v_a_408_, lean_object* v_a_409_, lean_object* v_a_410_, lean_object* v_a_411_, lean_object* v_a_412_, lean_object* v_a_413_, lean_object* v_a_414_){
_start:
{
lean_object* v_res_415_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_internalize(v_goal_403_, v_num_404_, v_a_405_, v_a_406_, v_a_407_, v_a_408_, v_a_409_, v_a_410_, v_a_411_, v_a_412_, v_a_413_);
v_res_415_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_415_, 0, _res.v0);
}
lean_dec(v_a_413_);
lean_dec_ref(v_a_412_);
lean_dec(v_a_411_);
lean_dec_ref(v_a_410_);
lean_dec(v_a_409_);
lean_dec_ref(v_a_408_);
lean_dec(v_a_407_);
lean_dec_ref(v_a_406_);
lean_dec(v_a_405_);
return v_res_415_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_internalizeAll(lean_object* v_goal_416_, lean_object* v_a_417_, lean_object* v_a_418_, lean_object* v_a_419_, lean_object* v_a_420_, lean_object* v_a_421_, lean_object* v_a_422_, lean_object* v_a_423_, lean_object* v_a_424_, lean_object* v_a_425_){
_start:
{
lean_object* v___x_427_; 
v___x_427_ = lean_box(0);
return l_Lean_Meta_Grind_processHypotheses(v_goal_416_, v___x_427_, v_a_417_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_, v_a_424_, v_a_425_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_internalizeAll___boxed(lean_object* v_goal_430_, lean_object* v_a_431_, lean_object* v_a_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_, lean_object* v_a_436_, lean_object* v_a_437_, lean_object* v_a_438_, lean_object* v_a_439_, lean_object* v_a_440_){
_start:
{
lean_object* v_res_441_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_internalizeAll(v_goal_430_, v_a_431_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_, v_a_438_, v_a_439_);
v_res_441_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_441_, 0, _res.v0);
}
lean_dec(v_a_439_);
lean_dec_ref(v_a_438_);
lean_dec(v_a_437_);
lean_dec_ref(v_a_436_);
lean_dec(v_a_435_);
lean_dec_ref(v_a_434_);
lean_dec(v_a_433_);
lean_dec_ref(v_a_432_);
lean_dec(v_a_431_);
return v_res_441_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_GrindResult_ctorIdx___impl(lean_object* v_x_442_){
_start:
{
lean_object* v___x_443_; 
v___x_443_ = lean_obj_tag_nat(v_x_442_);
return v___x_443_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_GrindResult_ctorIdx___impl___boxed(lean_object* v_x_444_){
_start:
{
lean_object* v_res_445_; 
v_res_445_ = l_Lean_Meta_Grind_GrindResult_ctorIdx___impl(v_x_444_);
lean_dec(v_x_444_);
return v_res_445_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_GrindResult_ctorElim___redArg(lean_object* v_t_446_, lean_object* v_k_447_){
_start:
{
if (!lean_is_scalar(v_t_446_))
{
lean_object* v_goal_448_; lean_object* v___x_449_; 
v_goal_448_ = lean_ctor_get(v_t_446_, 0);
lean_inc_ref(v_goal_448_);
lean_dec_ref_known(v_t_446_, 1);
v___x_449_ = lean_apply_1(v_k_447_, v_goal_448_);
return v___x_449_;
}
else
{
return v_k_447_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_GrindResult_ctorElim(lean_object* v_motive_450_, lean_object* v_ctorIdx_451_, lean_object* v_t_452_, lean_object* v_h_453_, lean_object* v_k_454_){
_start:
{
lean_object* v___x_455_; 
v___x_455_ = l_Lean_Meta_Grind_GrindResult_ctorElim___redArg(v_t_452_, v_k_454_);
return v___x_455_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_GrindResult_ctorElim___boxed(lean_object* v_motive_456_, lean_object* v_ctorIdx_457_, lean_object* v_t_458_, lean_object* v_h_459_, lean_object* v_k_460_){
_start:
{
lean_object* v_res_461_; 
v_res_461_ = l_Lean_Meta_Grind_GrindResult_ctorElim(v_motive_456_, v_ctorIdx_457_, v_t_458_, v_h_459_, v_k_460_);
lean_dec(v_ctorIdx_457_);
return v_res_461_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_GrindResult_failed_elim___redArg(lean_object* v_t_462_, lean_object* v_failed_463_){
_start:
{
lean_object* v___x_464_; 
v___x_464_ = l_Lean_Meta_Grind_GrindResult_ctorElim___redArg(v_t_462_, v_failed_463_);
return v___x_464_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_GrindResult_failed_elim(lean_object* v_motive_465_, lean_object* v_t_466_, lean_object* v_h_467_, lean_object* v_failed_468_){
_start:
{
lean_object* v___x_469_; 
v___x_469_ = l_Lean_Meta_Grind_GrindResult_ctorElim___redArg(v_t_466_, v_failed_468_);
return v___x_469_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_GrindResult_closed_elim___redArg(lean_object* v_t_470_, lean_object* v_closed_471_){
_start:
{
lean_object* v___x_472_; 
v___x_472_ = l_Lean_Meta_Grind_GrindResult_ctorElim___redArg(v_t_470_, v_closed_471_);
return v___x_472_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_GrindResult_closed_elim(lean_object* v_motive_473_, lean_object* v_t_474_, lean_object* v_h_475_, lean_object* v_closed_476_){
_start:
{
lean_object* v___x_477_; 
v___x_477_ = l_Lean_Meta_Grind_GrindResult_ctorElim___redArg(v_t_474_, v_closed_476_);
return v___x_477_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_grind(lean_object* v_goal_478_, lean_object* v_a_479_, lean_object* v_a_480_, lean_object* v_a_481_, lean_object* v_a_482_, lean_object* v_a_483_, lean_object* v_a_484_, lean_object* v_a_485_, lean_object* v_a_486_, lean_object* v_a_487_){
_start:
{
lean_object* v___y_489_; uint8_t v___y_490_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_solve(v_goal_478_, v_a_479_, v_a_480_, v_a_481_, v_a_482_, v_a_483_, v_a_484_, v_a_485_, v_a_486_, v_a_487_);
v___y_489_ = _res.v0;
v___y_490_ = _res.v1;
}
if (v___y_490_ == 0)
{
if (lean_obj_tag(v___y_489_) == 1)
{
lean_object* v_val_491_; lean_object* v___x_493_; uint8_t v_isShared_494_; uint8_t v_isSharedCheck_499_; 
v_val_491_ = lean_ctor_get(v___y_489_, 0);
v_isSharedCheck_499_ = !lean_is_exclusive(v___y_489_);
if (v_isSharedCheck_499_ == 0)
{
v___x_493_ = v___y_489_;
v_isShared_494_ = v_isSharedCheck_499_;
goto v_resetjp_492_;
}
else
{
lean_inc(v_val_491_);
lean_dec(v___y_489_);
v___x_493_ = lean_box(0);
v_isShared_494_ = v_isSharedCheck_499_;
goto v_resetjp_492_;
}
v_resetjp_492_:
{
lean_object* v___x_496_; 
if (v_isShared_494_ == 0)
{
lean_ctor_set_tag(v___x_493_, 0);
v___x_496_ = v___x_493_;
goto v_reusejp_495_;
}
else
{
lean_object* v_reuseFailAlloc_498_; 
v_reuseFailAlloc_498_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_498_, 0, v_val_491_);
v___x_496_ = v_reuseFailAlloc_498_;
goto v_reusejp_495_;
}
v_reusejp_495_:
{
uint8_t v_tag_497_; 
v_tag_497_ = 0;
struct lean_results_1 _res = {v___x_496_, v_tag_497_};
return _res;
}
}
}
else
{
lean_object* v___x_500_; uint8_t v_tag_501_; 
lean_dec(v___y_489_);
v___x_500_ = lean_box(1);
v_tag_501_ = 0;
struct lean_results_1 _res = {v___x_500_, v_tag_501_};
return _res;
}
}
else
{
uint8_t v_tag_502_; 
v_tag_502_ = 1;
struct lean_results_1 _res = {v___y_489_, v_tag_502_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_grind___boxed(lean_object* v_goal_503_, lean_object* v_a_504_, lean_object* v_a_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_, lean_object* v_a_509_, lean_object* v_a_510_, lean_object* v_a_511_, lean_object* v_a_512_, lean_object* v_a_513_){
_start:
{
lean_object* v_res_514_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_grind(v_goal_503_, v_a_504_, v_a_505_, v_a_506_, v_a_507_, v_a_508_, v_a_509_, v_a_510_, v_a_511_, v_a_512_);
v_res_514_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_514_, 0, _res.v0);
}
lean_dec(v_a_512_);
lean_dec_ref(v_a_511_);
lean_dec(v_a_510_);
lean_dec_ref(v_a_509_);
lean_dec(v_a_508_);
lean_dec_ref(v_a_507_);
lean_dec(v_a_506_);
lean_dec_ref(v_a_505_);
lean_dec(v_a_504_);
return v_res_514_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_assumption(lean_object* v_goal_515_, lean_object* v_a_516_, lean_object* v_a_517_, lean_object* v_a_518_, lean_object* v_a_519_){
_start:
{
lean_object* v_mvarId_521_; 
v_mvarId_521_ = lean_ctor_get(v_goal_515_, 1);
lean_inc(v_mvarId_521_);
lean_dec_ref(v_goal_515_);
return l_Lean_MVarId_assumptionCore(v_mvarId_521_, v_a_516_, v_a_517_, v_a_518_, v_a_519_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_assumption___boxed(lean_object* v_goal_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_, lean_object* v_a_529_){
_start:
{
lean_object* v_res_530_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_assumption(v_goal_524_, v_a_525_, v_a_526_, v_a_527_, v_a_528_);
v_res_530_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_530_, 0, _res.v0);
}
lean_dec(v_a_528_);
lean_dec_ref(v_a_527_);
lean_dec(v_a_526_);
lean_dec_ref(v_a_525_);
return v_res_530_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp_spec__0___redArg(lean_object* v_e_531_, lean_object* v___y_532_){
_start:
{
uint8_t v___x_534_; 
v___x_534_ = l_Lean_Expr_hasMVar(v_e_531_);
if (v___x_534_ == 0)
{
uint8_t v_tag_535_; 
v_tag_535_ = 0;
struct lean_results_1 _res = {v_e_531_, v_tag_535_};
return _res;
}
else
{
lean_object* v___x_536_; lean_object* v_mctx_537_; lean_object* v___x_538_; lean_object* v_fst_539_; lean_object* v_snd_540_; lean_object* v___x_541_; lean_object* v_cache_542_; lean_object* v_zetaDeltaFVarIds_543_; lean_object* v_postponed_544_; lean_object* v_diag_545_; lean_object* v___x_547_; uint8_t v_isShared_548_; uint8_t v_isSharedCheck_554_; 
v___x_536_ = lean_st_ref_get(v___y_532_);
v_mctx_537_ = lean_ctor_get(v___x_536_, 0);
lean_inc_ref(v_mctx_537_);
lean_dec(v___x_536_);
v___x_538_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_531_, v_mctx_537_);
v_fst_539_ = lean_ctor_get(v___x_538_, 0);
lean_inc(v_fst_539_);
v_snd_540_ = lean_ctor_get(v___x_538_, 1);
lean_inc(v_snd_540_);
lean_dec_ref(v___x_538_);
v___x_541_ = lean_st_ref_take(v___y_532_);
v_cache_542_ = lean_ctor_get(v___x_541_, 1);
v_zetaDeltaFVarIds_543_ = lean_ctor_get(v___x_541_, 2);
v_postponed_544_ = lean_ctor_get(v___x_541_, 3);
v_diag_545_ = lean_ctor_get(v___x_541_, 4);
v_isSharedCheck_554_ = !lean_is_exclusive(v___x_541_);
if (v_isSharedCheck_554_ == 0)
{
lean_object* v_unused_555_; 
v_unused_555_ = lean_ctor_get(v___x_541_, 0);
lean_dec(v_unused_555_);
v___x_547_ = v___x_541_;
v_isShared_548_ = v_isSharedCheck_554_;
goto v_resetjp_546_;
}
else
{
lean_inc(v_diag_545_);
lean_inc(v_postponed_544_);
lean_inc(v_zetaDeltaFVarIds_543_);
lean_inc(v_cache_542_);
lean_dec(v___x_541_);
v___x_547_ = lean_box(0);
v_isShared_548_ = v_isSharedCheck_554_;
goto v_resetjp_546_;
}
v_resetjp_546_:
{
lean_object* v___x_550_; 
if (v_isShared_548_ == 0)
{
lean_ctor_set(v___x_547_, 0, v_snd_540_);
v___x_550_ = v___x_547_;
goto v_reusejp_549_;
}
else
{
lean_object* v_reuseFailAlloc_553_; 
v_reuseFailAlloc_553_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_553_, 0, v_snd_540_);
lean_ctor_set(v_reuseFailAlloc_553_, 1, v_cache_542_);
lean_ctor_set(v_reuseFailAlloc_553_, 2, v_zetaDeltaFVarIds_543_);
lean_ctor_set(v_reuseFailAlloc_553_, 3, v_postponed_544_);
lean_ctor_set(v_reuseFailAlloc_553_, 4, v_diag_545_);
v___x_550_ = v_reuseFailAlloc_553_;
goto v_reusejp_549_;
}
v_reusejp_549_:
{
lean_object* v___x_551_; uint8_t v_tag_552_; 
v___x_551_ = lean_st_ref_put(v___y_532_, v___x_550_);
v_tag_552_ = 0;
struct lean_results_1 _res = {v_fst_539_, v_tag_552_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp_spec__0___redArg___boxed(lean_object* v_e_556_, lean_object* v___y_557_, lean_object* v___y_558_){
_start:
{
lean_object* v_res_559_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp_spec__0___redArg(v_e_556_, v___y_557_);
v_res_559_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_559_, 0, _res.v0);
}
lean_dec(v___y_557_);
return v_res_559_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp_spec__0(lean_object* v_e_560_, lean_object* v___y_561_, lean_object* v___y_562_, lean_object* v___y_563_, lean_object* v___y_564_, lean_object* v___y_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp_spec__0___redArg(v_e_560_, v___y_567_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp_spec__0___boxed(lean_object* v_e_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_, lean_object* v___y_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_){
_start:
{
lean_object* v_res_584_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp_spec__0(v_e_573_, v___y_574_, v___y_575_, v___y_576_, v___y_577_, v___y_578_, v___y_579_, v___y_580_, v___y_581_, v___y_582_);
v_res_584_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_584_, 0, _res.v0);
}
lean_dec(v___y_582_);
lean_dec_ref(v___y_581_);
lean_dec(v___y_580_);
lean_dec_ref(v___y_579_);
lean_dec(v___y_578_);
lean_dec_ref(v___y_577_);
lean_dec(v___y_576_);
lean_dec_ref(v___y_575_);
lean_dec(v___y_574_);
return v_res_584_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp___lam__0(lean_object* v_a_585_, lean_object* v_a_586_, lean_object* v_a_x3f_587_){
_start:
{
lean_object* v___x_589_; lean_object* v_share_590_; lean_object* v_maxFVar_591_; lean_object* v_proofInstInfo_592_; lean_object* v_proofInstInfoFVar_593_; lean_object* v_letValue_594_; lean_object* v_inferType_595_; lean_object* v_getLevel_596_; lean_object* v_congrInfo_597_; lean_object* v_defEqI_598_; lean_object* v_extensions_599_; lean_object* v_canon_600_; lean_object* v_instanceOverrides_601_; uint8_t v_debug_602_; lean_object* v___x_604_; uint8_t v_isShared_605_; uint8_t v_isSharedCheck_612_; 
v___x_589_ = lean_st_ref_take(v_a_585_);
v_share_590_ = lean_ctor_get(v___x_589_, 0);
v_maxFVar_591_ = lean_ctor_get(v___x_589_, 1);
v_proofInstInfo_592_ = lean_ctor_get(v___x_589_, 2);
v_proofInstInfoFVar_593_ = lean_ctor_get(v___x_589_, 3);
v_letValue_594_ = lean_ctor_get(v___x_589_, 4);
v_inferType_595_ = lean_ctor_get(v___x_589_, 5);
v_getLevel_596_ = lean_ctor_get(v___x_589_, 6);
v_congrInfo_597_ = lean_ctor_get(v___x_589_, 7);
v_defEqI_598_ = lean_ctor_get(v___x_589_, 8);
v_extensions_599_ = lean_ctor_get(v___x_589_, 9);
v_canon_600_ = lean_ctor_get(v___x_589_, 11);
v_instanceOverrides_601_ = lean_ctor_get(v___x_589_, 12);
v_debug_602_ = lean_ctor_get_uint8(v___x_589_, sizeof(void*)*13);
v_isSharedCheck_612_ = !lean_is_exclusive(v___x_589_);
if (v_isSharedCheck_612_ == 0)
{
lean_object* v_unused_613_; 
v_unused_613_ = lean_ctor_get(v___x_589_, 10);
lean_dec(v_unused_613_);
v___x_604_ = v___x_589_;
v_isShared_605_ = v_isSharedCheck_612_;
goto v_resetjp_603_;
}
else
{
lean_inc(v_instanceOverrides_601_);
lean_inc(v_canon_600_);
lean_inc(v_extensions_599_);
lean_inc(v_defEqI_598_);
lean_inc(v_congrInfo_597_);
lean_inc(v_getLevel_596_);
lean_inc(v_inferType_595_);
lean_inc(v_letValue_594_);
lean_inc(v_proofInstInfoFVar_593_);
lean_inc(v_proofInstInfo_592_);
lean_inc(v_maxFVar_591_);
lean_inc(v_share_590_);
lean_dec(v___x_589_);
v___x_604_ = lean_box(0);
v_isShared_605_ = v_isSharedCheck_612_;
goto v_resetjp_603_;
}
v_resetjp_603_:
{
lean_object* v___x_606_; lean_object* v___x_608_; 
v___x_606_ = lean_box(0);
if (v_isShared_605_ == 0)
{
lean_ctor_set(v___x_604_, 10, v_a_586_);
v___x_608_ = v___x_604_;
goto v_reusejp_607_;
}
else
{
lean_object* v_reuseFailAlloc_611_; 
v_reuseFailAlloc_611_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_611_, 0, v_share_590_);
lean_ctor_set(v_reuseFailAlloc_611_, 1, v_maxFVar_591_);
lean_ctor_set(v_reuseFailAlloc_611_, 2, v_proofInstInfo_592_);
lean_ctor_set(v_reuseFailAlloc_611_, 3, v_proofInstInfoFVar_593_);
lean_ctor_set(v_reuseFailAlloc_611_, 4, v_letValue_594_);
lean_ctor_set(v_reuseFailAlloc_611_, 5, v_inferType_595_);
lean_ctor_set(v_reuseFailAlloc_611_, 6, v_getLevel_596_);
lean_ctor_set(v_reuseFailAlloc_611_, 7, v_congrInfo_597_);
lean_ctor_set(v_reuseFailAlloc_611_, 8, v_defEqI_598_);
lean_ctor_set(v_reuseFailAlloc_611_, 9, v_extensions_599_);
lean_ctor_set(v_reuseFailAlloc_611_, 10, v_a_586_);
lean_ctor_set(v_reuseFailAlloc_611_, 11, v_canon_600_);
lean_ctor_set(v_reuseFailAlloc_611_, 12, v_instanceOverrides_601_);
lean_ctor_set_uint8(v_reuseFailAlloc_611_, sizeof(void*)*13, v_debug_602_);
v___x_608_ = v_reuseFailAlloc_611_;
goto v_reusejp_607_;
}
v_reusejp_607_:
{
lean_object* v___x_609_; uint8_t v_tag_610_; 
v___x_609_ = lean_st_ref_put(v_a_585_, v___x_608_);
v_tag_610_ = 0;
struct lean_results_1 _res = {v___x_606_, v_tag_610_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp___lam__0___boxed(lean_object* v_a_614_, lean_object* v_a_615_, lean_object* v_a_x3f_616_, lean_object* v___y_617_){
_start:
{
lean_object* v_res_618_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp___lam__0(v_a_614_, v_a_615_, v_a_x3f_616_);
v_res_618_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_618_, 0, _res.v0);
}
lean_dec(v_a_x3f_616_);
lean_dec(v_a_614_);
return v_res_618_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp(lean_object* v_goal_623_, lean_object* v_e_624_, lean_object* v_a_625_, lean_object* v_a_626_, lean_object* v_a_627_, lean_object* v_a_628_, lean_object* v_a_629_, lean_object* v_a_630_, lean_object* v_a_631_, lean_object* v_a_632_, lean_object* v_a_633_){
_start:
{
lean_object* v___y_635_; uint8_t v___y_636_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateMVarsS(v_e_624_, v_a_628_, v_a_629_, v_a_630_, v_a_631_, v_a_632_, v_a_633_);
v___y_635_ = _res.v0;
v___y_636_ = _res.v1;
}
if (v___y_636_ == 0)
{
lean_object* v___y_637_; uint8_t v___y_638_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getIssues___redArg(v_a_629_);
v___y_637_ = _res.v0;
v___y_638_ = _res.v1;
}
if (v___y_638_ == 0)
{
lean_object* v_a_640_; lean_object* v_a_646_; lean_object* v___x_652_; lean_object* v___y_653_; uint8_t v___y_654_; 
v___x_652_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_635_, v___x_652_, v_a_630_, v_a_631_, v_a_632_, v_a_633_);
v___y_653_ = _res.v0;
v___y_654_ = _res.v1;
}
if (v___y_654_ == 0)
{
lean_object* v_toGoalState_655_; lean_object* v___x_657_; uint8_t v_isShared_658_; uint8_t v_isSharedCheck_674_; 
v_toGoalState_655_ = lean_ctor_get(v_goal_623_, 0);
v_isSharedCheck_674_ = !lean_is_exclusive(v_goal_623_);
if (v_isSharedCheck_674_ == 0)
{
lean_object* v_unused_675_; 
v_unused_675_ = lean_ctor_get(v_goal_623_, 1);
lean_dec(v_unused_675_);
v___x_657_ = v_goal_623_;
v_isShared_658_ = v_isSharedCheck_674_;
goto v_resetjp_656_;
}
else
{
lean_inc(v_toGoalState_655_);
lean_dec(v_goal_623_);
v___x_657_ = lean_box(0);
v_isShared_658_ = v_isSharedCheck_674_;
goto v_resetjp_656_;
}
v_resetjp_656_:
{
lean_object* v___x_659_; lean_object* v___x_661_; 
v___x_659_ = l_Lean_Expr_mvarId_x21(v___y_653_);
if (v_isShared_658_ == 0)
{
lean_ctor_set(v___x_657_, 1, v___x_659_);
v___x_661_ = v___x_657_;
goto v_reusejp_660_;
}
else
{
lean_object* v_reuseFailAlloc_673_; 
v_reuseFailAlloc_673_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_673_, 0, v_toGoalState_655_);
lean_ctor_set(v_reuseFailAlloc_673_, 1, v___x_659_);
v___x_661_ = v_reuseFailAlloc_673_;
goto v_reusejp_660_;
}
v_reusejp_660_:
{
lean_object* v___x_662_; lean_object* v___y_663_; uint8_t v___y_664_; 
v___x_662_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_processHypotheses(v___x_661_, v___x_662_, v_a_625_, v_a_626_, v_a_627_, v_a_628_, v_a_629_, v_a_630_, v_a_631_, v_a_632_, v_a_633_);
v___y_663_ = _res.v0;
v___y_664_ = _res.v1;
}
if (v___y_664_ == 0)
{
lean_object* v___y_665_; uint8_t v___y_666_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_solve(v___y_663_, v_a_625_, v_a_626_, v_a_627_, v_a_628_, v_a_629_, v_a_630_, v_a_631_, v_a_632_, v_a_633_);
v___y_665_ = _res.v0;
v___y_666_ = _res.v1;
}
if (v___y_666_ == 0)
{
if (!lean_is_scalar(v___y_665_))
{
lean_object* v___x_672_; 
lean_dec_ref_known(v___y_665_, 1);
lean_dec(v___y_653_);
v___x_672_ = ((lean_object*)(l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp___closed__1));
v_a_646_ = v___x_672_;
goto v___jp_645_;
}
else
{
uint8_t v___x_667_; lean_object* v___y_668_; uint8_t v___y_669_; lean_object* v___x_670_; lean_object* v___x_671_; 
v___x_667_ = 1;
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp_spec__0___redArg(v___y_653_, v_a_631_);
v___y_668_ = _res.v0;
v___y_669_ = _res.v1;
}
v___x_670_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_670_, 0, v___y_668_);
lean_ctor_set_uint8(v___x_670_, sizeof(void*)*1, v___x_667_);
v___x_671_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_671_, 0, v___x_670_);
v_a_646_ = v___x_671_;
goto v___jp_645_;
}
}
else
{
lean_dec(v___y_653_);
v_a_640_ = v___y_665_;
goto v___jp_639_;
}
}
else
{
lean_dec(v___y_653_);
v_a_640_ = v___y_663_;
goto v___jp_639_;
}
}
}
}
else
{
lean_dec_ref(v_goal_623_);
v_a_640_ = v___y_653_;
goto v___jp_639_;
}
v___jp_639_:
{
lean_object* v___x_641_; lean_object* v___y_642_; uint8_t v___y_643_; uint8_t v_tag_644_; 
v___x_641_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp___lam__0(v_a_629_, v___y_637_, v___x_641_);
v___y_642_ = _res.v0;
v___y_643_ = _res.v1;
}
lean_dec(v___y_642_);
v_tag_644_ = 1;
struct lean_results_1 _res = {v_a_640_, v_tag_644_};
return _res;
}
v___jp_645_:
{
lean_object* v___x_647_; lean_object* v___y_648_; uint8_t v___y_649_; lean_object* v_a_650_; uint8_t v_tag_651_; 
lean_inc_ref(v_a_646_);
v___x_647_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_647_, 0, v_a_646_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp___lam__0(v_a_629_, v___y_637_, v___x_647_);
v___y_648_ = _res.v0;
v___y_649_ = _res.v1;
}
lean_dec_ref_known(v___x_647_, 1);
lean_dec(v___y_648_);
v_a_650_ = lean_ctor_get(v_a_646_, 0);
lean_inc(v_a_650_);
lean_dec_ref(v_a_646_);
v_tag_651_ = 0;
struct lean_results_1 _res = {v_a_650_, v_tag_651_};
return _res;
}
}
else
{
uint8_t v_tag_676_; 
lean_dec(v___y_635_);
lean_dec_ref(v_goal_623_);
v_tag_676_ = 1;
struct lean_results_1 _res = {v___y_637_, v_tag_676_};
return _res;
}
}
else
{
uint8_t v_tag_677_; 
lean_dec_ref(v_goal_623_);
v_tag_677_ = 1;
struct lean_results_1 _res = {v___y_635_, v_tag_677_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp___boxed(lean_object* v_goal_678_, lean_object* v_e_679_, lean_object* v_a_680_, lean_object* v_a_681_, lean_object* v_a_682_, lean_object* v_a_683_, lean_object* v_a_684_, lean_object* v_a_685_, lean_object* v_a_686_, lean_object* v_a_687_, lean_object* v_a_688_, lean_object* v_a_689_){
_start:
{
lean_object* v_res_690_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp(v_goal_678_, v_e_679_, v_a_680_, v_a_681_, v_a_682_, v_a_683_, v_a_684_, v_a_685_, v_a_686_, v_a_687_, v_a_688_);
v_res_690_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_690_, 0, _res.v0);
}
lean_dec(v_a_688_);
lean_dec_ref(v_a_687_);
lean_dec(v_a_686_);
lean_dec_ref(v_a_685_);
lean_dec(v_a_684_);
lean_dec_ref(v_a_683_);
lean_dec(v_a_682_);
lean_dec_ref(v_a_681_);
lean_dec(v_a_680_);
return v_res_690_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_mkSymSimpDischarger___redArg(lean_object* v_goal_691_, lean_object* v_methods_692_, lean_object* v_ctx_693_, lean_object* v_s_694_, lean_object* v_e_695_, lean_object* v_a_696_, lean_object* v_a_697_, lean_object* v_a_698_, lean_object* v_a_699_, lean_object* v_a_700_, lean_object* v_a_701_){
_start:
{
lean_object* v___x_703_; lean_object* v___y_704_; uint8_t v___y_705_; 
v___x_703_ = lean_st_mk_ref(v_s_694_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_Goal_dischargeSymSimp(v_goal_691_, v_e_695_, v_methods_692_, v_ctx_693_, v___x_703_, v_a_696_, v_a_697_, v_a_698_, v_a_699_, v_a_700_, v_a_701_);
v___y_704_ = _res.v0;
v___y_705_ = _res.v1;
}
if (v___y_705_ == 0)
{
lean_object* v___x_706_; uint8_t v_tag_707_; 
v___x_706_ = lean_st_ref_get(v___x_703_);
lean_dec(v___x_703_);
lean_dec(v___x_706_);
v_tag_707_ = 0;
struct lean_results_1 _res = {v___y_704_, v_tag_707_};
return _res;
}
else
{
lean_dec(v___x_703_);
struct lean_results_1 _res = {v___y_704_, v___y_705_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_mkSymSimpDischarger___redArg___boxed(lean_object* v_goal_708_, lean_object* v_methods_709_, lean_object* v_ctx_710_, lean_object* v_s_711_, lean_object* v_e_712_, lean_object* v_a_713_, lean_object* v_a_714_, lean_object* v_a_715_, lean_object* v_a_716_, lean_object* v_a_717_, lean_object* v_a_718_, lean_object* v_a_719_){
_start:
{
lean_object* v_res_720_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_mkSymSimpDischarger___redArg(v_goal_708_, v_methods_709_, v_ctx_710_, v_s_711_, v_e_712_, v_a_713_, v_a_714_, v_a_715_, v_a_716_, v_a_717_, v_a_718_);
v_res_720_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_720_, 0, _res.v0);
}
lean_dec(v_a_718_);
lean_dec_ref(v_a_717_);
lean_dec(v_a_716_);
lean_dec_ref(v_a_715_);
lean_dec(v_a_714_);
lean_dec_ref(v_a_713_);
lean_dec_ref(v_ctx_710_);
lean_dec(v_methods_709_);
return v_res_720_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_mkSymSimpDischarger(lean_object* v_goal_721_, lean_object* v_methods_722_, lean_object* v_ctx_723_, lean_object* v_s_724_, lean_object* v_e_725_, lean_object* v_a_726_, lean_object* v_a_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_, lean_object* v_a_733_, lean_object* v_a_734_){
_start:
{
return l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_mkSymSimpDischarger___redArg(v_goal_721_, v_methods_722_, v_ctx_723_, v_s_724_, v_e_725_, v_a_729_, v_a_730_, v_a_731_, v_a_732_, v_a_733_, v_a_734_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_mkSymSimpDischarger___boxed(lean_object* v_goal_738_, lean_object* v_methods_739_, lean_object* v_ctx_740_, lean_object* v_s_741_, lean_object* v_e_742_, lean_object* v_a_743_, lean_object* v_a_744_, lean_object* v_a_745_, lean_object* v_a_746_, lean_object* v_a_747_, lean_object* v_a_748_, lean_object* v_a_749_, lean_object* v_a_750_, lean_object* v_a_751_, lean_object* v_a_752_){
_start:
{
lean_object* v_res_753_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_mkSymSimpDischarger(v_goal_738_, v_methods_739_, v_ctx_740_, v_s_741_, v_e_742_, v_a_743_, v_a_744_, v_a_745_, v_a_746_, v_a_747_, v_a_748_, v_a_749_, v_a_750_, v_a_751_);
v_res_753_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_753_, 0, _res.v0);
}
lean_dec(v_a_751_);
lean_dec_ref(v_a_750_);
lean_dec(v_a_749_);
lean_dec_ref(v_a_748_);
lean_dec(v_a_747_);
lean_dec_ref(v_a_746_);
lean_dec(v_a_745_);
lean_dec_ref(v_a_744_);
lean_dec(v_a_743_);
lean_dec_ref(v_ctx_740_);
lean_dec(v_methods_739_);
return v_res_753_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_mkSymSimpDischarger___redArg(lean_object* v_goal_754_, lean_object* v_a_755_, lean_object* v_a_756_, lean_object* v_a_757_){
_start:
{
lean_object* v___x_759_; lean_object* v___x_760_; uint8_t v_tag_761_; 
v___x_759_ = lean_st_ref_get(v_a_757_);
lean_inc_ref(v_a_756_);
lean_inc(v_a_755_);
v___x_760_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_mkSymSimpDischarger___boxed), 15, 4);
lean_closure_set(v___x_760_, 0, v_goal_754_);
lean_closure_set(v___x_760_, 1, v_a_755_);
lean_closure_set(v___x_760_, 2, v_a_756_);
lean_closure_set(v___x_760_, 3, v___x_759_);
v_tag_761_ = 0;
struct lean_results_1 _res = {v___x_760_, v_tag_761_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_mkSymSimpDischarger___redArg___boxed(lean_object* v_goal_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_, lean_object* v_a_766_){
_start:
{
lean_object* v_res_767_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_mkSymSimpDischarger___redArg(v_goal_762_, v_a_763_, v_a_764_, v_a_765_);
v_res_767_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_767_, 0, _res.v0);
}
lean_dec(v_a_765_);
lean_dec_ref(v_a_764_);
lean_dec(v_a_763_);
return v_res_767_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_mkSymSimpDischarger(lean_object* v_goal_768_, lean_object* v_a_769_, lean_object* v_a_770_, lean_object* v_a_771_, lean_object* v_a_772_, lean_object* v_a_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_, lean_object* v_a_777_){
_start:
{
return l_Lean_Meta_Grind_Goal_mkSymSimpDischarger___redArg(v_goal_768_, v_a_769_, v_a_770_, v_a_771_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_mkSymSimpDischarger___boxed(lean_object* v_goal_781_, lean_object* v_a_782_, lean_object* v_a_783_, lean_object* v_a_784_, lean_object* v_a_785_, lean_object* v_a_786_, lean_object* v_a_787_, lean_object* v_a_788_, lean_object* v_a_789_, lean_object* v_a_790_, lean_object* v_a_791_){
_start:
{
lean_object* v_res_792_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_mkSymSimpDischarger(v_goal_781_, v_a_782_, v_a_783_, v_a_784_, v_a_785_, v_a_786_, v_a_787_, v_a_788_, v_a_789_, v_a_790_);
v_res_792_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_792_, 0, _res.v0);
}
lean_dec(v_a_790_);
lean_dec_ref(v_a_789_);
lean_dec(v_a_788_);
lean_dec_ref(v_a_787_);
lean_dec(v_a_786_);
lean_dec_ref(v_a_785_);
lean_dec(v_a_784_);
lean_dec_ref(v_a_783_);
lean_dec(v_a_782_);
return v_res_792_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Apply(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Discharger(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Main(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Goal(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Intro(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InstantiateMVarsS(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Solve(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Assumption(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Grind(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Apply(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Discharger(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Goal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InstantiateMVarsS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Solve(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Assumption(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Grind(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Apply(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Discharger(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Main(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Goal(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Intro(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InstantiateMVarsS(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Solve(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Assumption(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Grind(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Apply(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Discharger(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Goal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InstantiateMVarsS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Solve(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Assumption(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Grind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Grind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Grind(builtin);
}
#ifdef __cplusplus
}
#endif
