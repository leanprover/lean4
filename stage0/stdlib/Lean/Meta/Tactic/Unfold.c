// Lean compiler output
// Module: Lean.Meta.Tactic.Unfold
// Imports: public import Lean.Meta.Tactic.Delta public import Lean.Meta.Tactic.Simp.Main import Lean.Meta.WHNF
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
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_getUnfoldEqnFor_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getSimpCongrTheorems___redArg(lean_object*);
extern lean_object* l_Lean_Meta_Simp_neutralConfig;
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_Options_empty;
struct lean_results_1 l_Lean_Meta_Simp_mkContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Meta_reduceMatcher_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isRflTheorem(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isBackwardRflTheorem(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_tryTheorem_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_main(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_deltaExpand(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_getType___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_applySimpResultToLocalDecl(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_zetaDeltaFVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_replaceLocalDeclDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvar___override(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_applySimpResultToTarget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_replaceTargetDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Unfold_0__Lean_Meta_getSimpUnfoldContext___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Unfold_0__Lean_Meta_getSimpUnfoldContext___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Unfold_0__Lean_Meta_getSimpUnfoldContext___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Unfold_0__Lean_Meta_getSimpUnfoldContext___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Unfold_0__Lean_Meta_getSimpUnfoldContext___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Unfold_0__Lean_Meta_getSimpUnfoldContext(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Unfold_0__Lean_Meta_getSimpUnfoldContext___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Unfold_0__Lean_Meta_unfold_pre___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Unfold_0__Lean_Meta_unfold_pre___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Unfold_0__Lean_Meta_unfold_pre___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Unfold_0__Lean_Meta_unfold_pre(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Unfold_0__Lean_Meta_unfold_pre___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfold___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unfold___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_unfold___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_unfold___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_unfold___lam__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfold___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unfold___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfold___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unfold___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfold___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unfold___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_unfold___lam__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unfold___lam__4___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_unfold___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_unfold___lam__0___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_unfold___closed__0 = (const lean_object*)&l_Lean_Meta_unfold___closed__0_value;
static const lean_closure_object l_Lean_Meta_unfold___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_unfold___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_unfold___closed__1 = (const lean_object*)&l_Lean_Meta_unfold___closed__1_value;
static const lean_closure_object l_Lean_Meta_unfold___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_unfold___lam__2___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_unfold___closed__2 = (const lean_object*)&l_Lean_Meta_unfold___closed__2_value;
static const lean_closure_object l_Lean_Meta_unfold___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_unfold___lam__3___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_unfold___closed__3 = (const lean_object*)&l_Lean_Meta_unfold___closed__3_value;
static lean_once_cell_t l_Lean_Meta_unfold___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_unfold___closed__4;
static lean_once_cell_t l_Lean_Meta_unfold___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_unfold___closed__5;
static lean_once_cell_t l_Lean_Meta_unfold___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_unfold___closed__6;
static lean_once_cell_t l_Lean_Meta_unfold___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_unfold___closed__7;
static lean_once_cell_t l_Lean_Meta_unfold___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_unfold___closed__8;
static lean_once_cell_t l_Lean_Meta_unfold___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_unfold___closed__9;
static lean_once_cell_t l_Lean_Meta_unfold___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_unfold___closed__10;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unfold___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_unfoldTarget_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_unfoldTarget_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_unfoldTarget_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_unfoldTarget_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_unfoldTarget_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_unfoldTarget_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_unfoldTarget_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_unfoldTarget_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_unfoldTarget_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_unfoldTarget_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_unfoldTarget_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_unfoldTarget_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_unfoldTarget___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Tactic `unfold` failed to unfold `"};
static const lean_object* l_Lean_Meta_unfoldTarget___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_unfoldTarget___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_unfoldTarget___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_unfoldTarget___lam__0___closed__1;
static const lean_string_object l_Lean_Meta_unfoldTarget___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "` in"};
static const lean_object* l_Lean_Meta_unfoldTarget___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_unfoldTarget___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_Meta_unfoldTarget___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_unfoldTarget___lam__0___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfoldTarget___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldTarget___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfoldTarget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldTarget___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_unfoldTarget_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_unfoldTarget_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00Lean_Meta_unfoldLocalDecl_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_unfoldLocalDecl_spec__0___closed__0 = (const lean_object*)&l_panic___at___00Lean_Meta_unfoldLocalDecl_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_unfoldLocalDecl_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_unfoldLocalDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_unfoldLocalDecl___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Meta.Tactic.Unfold"};
static const lean_object* l_Lean_Meta_unfoldLocalDecl___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_unfoldLocalDecl___lam__0___closed__0_value;
static const lean_string_object l_Lean_Meta_unfoldLocalDecl___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Lean.Meta.unfoldLocalDecl"};
static const lean_object* l_Lean_Meta_unfoldLocalDecl___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_unfoldLocalDecl___lam__0___closed__1_value;
static const lean_string_object l_Lean_Meta_unfoldLocalDecl___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_Meta_unfoldLocalDecl___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_unfoldLocalDecl___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_Meta_unfoldLocalDecl___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_unfoldLocalDecl___lam__0___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfoldLocalDecl___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldLocalDecl___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfoldLocalDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldLocalDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_zetaDeltaTarget___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaDeltaTarget___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_zetaDeltaTarget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaDeltaTarget___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_zetaDeltaLocalDecl___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaDeltaLocalDecl___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_zetaDeltaLocalDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaDeltaLocalDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Unfold_0__Lean_Meta_getSimpUnfoldContext___redArg(lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_){
_start:
{
lean_object* v___y_7_; uint8_t v___y_8_; 
{
struct lean_results_1 _res = l_Lean_Meta_getSimpCongrTheorems___redArg(v_a_5_);
v___y_7_ = _res.v0;
v___y_8_ = _res.v1;
}
if (v___y_8_ == 0)
{
lean_object* v___x_9_; lean_object* v_maxSteps_10_; lean_object* v_maxDischargeDepth_11_; uint8_t v_contextual_12_; uint8_t v_memoize_13_; uint8_t v_singlePass_14_; uint8_t v_zeta_15_; uint8_t v_beta_16_; uint8_t v_eta_17_; uint8_t v_etaStruct_18_; uint8_t v_iota_19_; uint8_t v_proj_20_; uint8_t v_decide_21_; uint8_t v_arith_22_; uint8_t v_autoUnfold_23_; uint8_t v_dsimp_24_; uint8_t v_failIfUnchanged_25_; uint8_t v_ground_26_; uint8_t v_unfoldPartialApp_27_; uint8_t v_zetaDelta_28_; uint8_t v_index_29_; uint8_t v_implicitDefEqProofs_30_; uint8_t v_zetaUnused_31_; uint8_t v_catchRuntime_32_; uint8_t v_zetaHave_33_; uint8_t v_congrConsts_34_; uint8_t v_bitVecOfNat_35_; uint8_t v_warnExponents_36_; uint8_t v_suggestions_37_; lean_object* v_maxSuggestions_38_; uint8_t v_locals_39_; uint8_t v_instances_40_; uint8_t v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; 
v___x_9_ = l_Lean_Meta_Simp_neutralConfig;
v_maxSteps_10_ = lean_ctor_get(v___x_9_, 0);
v_maxDischargeDepth_11_ = lean_ctor_get(v___x_9_, 1);
v_contextual_12_ = lean_ctor_get_uint8(v___x_9_, sizeof(void*)*3);
v_memoize_13_ = lean_ctor_get_uint8(v___x_9_, sizeof(void*)*3 + 1);
v_singlePass_14_ = lean_ctor_get_uint8(v___x_9_, sizeof(void*)*3 + 2);
v_zeta_15_ = lean_ctor_get_uint8(v___x_9_, sizeof(void*)*3 + 3);
v_beta_16_ = lean_ctor_get_uint8(v___x_9_, sizeof(void*)*3 + 4);
v_eta_17_ = lean_ctor_get_uint8(v___x_9_, sizeof(void*)*3 + 5);
v_etaStruct_18_ = lean_ctor_get_uint8(v___x_9_, sizeof(void*)*3 + 6);
v_iota_19_ = lean_ctor_get_uint8(v___x_9_, sizeof(void*)*3 + 7);
v_proj_20_ = lean_ctor_get_uint8(v___x_9_, sizeof(void*)*3 + 8);
v_decide_21_ = lean_ctor_get_uint8(v___x_9_, sizeof(void*)*3 + 9);
v_arith_22_ = lean_ctor_get_uint8(v___x_9_, sizeof(void*)*3 + 10);
v_autoUnfold_23_ = lean_ctor_get_uint8(v___x_9_, sizeof(void*)*3 + 11);
v_dsimp_24_ = lean_ctor_get_uint8(v___x_9_, sizeof(void*)*3 + 12);
v_failIfUnchanged_25_ = lean_ctor_get_uint8(v___x_9_, sizeof(void*)*3 + 13);
v_ground_26_ = lean_ctor_get_uint8(v___x_9_, sizeof(void*)*3 + 14);
v_unfoldPartialApp_27_ = lean_ctor_get_uint8(v___x_9_, sizeof(void*)*3 + 15);
v_zetaDelta_28_ = lean_ctor_get_uint8(v___x_9_, sizeof(void*)*3 + 16);
v_index_29_ = lean_ctor_get_uint8(v___x_9_, sizeof(void*)*3 + 17);
v_implicitDefEqProofs_30_ = lean_ctor_get_uint8(v___x_9_, sizeof(void*)*3 + 18);
v_zetaUnused_31_ = lean_ctor_get_uint8(v___x_9_, sizeof(void*)*3 + 19);
v_catchRuntime_32_ = lean_ctor_get_uint8(v___x_9_, sizeof(void*)*3 + 20);
v_zetaHave_33_ = lean_ctor_get_uint8(v___x_9_, sizeof(void*)*3 + 21);
v_congrConsts_34_ = lean_ctor_get_uint8(v___x_9_, sizeof(void*)*3 + 23);
v_bitVecOfNat_35_ = lean_ctor_get_uint8(v___x_9_, sizeof(void*)*3 + 24);
v_warnExponents_36_ = lean_ctor_get_uint8(v___x_9_, sizeof(void*)*3 + 25);
v_suggestions_37_ = lean_ctor_get_uint8(v___x_9_, sizeof(void*)*3 + 26);
v_maxSuggestions_38_ = lean_ctor_get(v___x_9_, 2);
v_locals_39_ = lean_ctor_get_uint8(v___x_9_, sizeof(void*)*3 + 27);
v_instances_40_ = lean_ctor_get_uint8(v___x_9_, sizeof(void*)*3 + 28);
v___x_41_ = 1;
lean_inc(v_maxSuggestions_38_);
lean_inc(v_maxDischargeDepth_11_);
lean_inc(v_maxSteps_10_);
v___x_42_ = lean_alloc_ctor(0, 3, 29);
lean_ctor_set(v___x_42_, 0, v_maxSteps_10_);
lean_ctor_set(v___x_42_, 1, v_maxDischargeDepth_11_);
lean_ctor_set(v___x_42_, 2, v_maxSuggestions_38_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3, v_contextual_12_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3 + 1, v_memoize_13_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3 + 2, v_singlePass_14_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3 + 3, v_zeta_15_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3 + 4, v_beta_16_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3 + 5, v_eta_17_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3 + 6, v_etaStruct_18_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3 + 7, v_iota_19_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3 + 8, v_proj_20_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3 + 9, v_decide_21_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3 + 10, v_arith_22_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3 + 11, v_autoUnfold_23_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3 + 12, v_dsimp_24_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3 + 13, v_failIfUnchanged_25_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3 + 14, v_ground_26_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3 + 15, v_unfoldPartialApp_27_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3 + 16, v_zetaDelta_28_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3 + 17, v_index_29_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3 + 18, v_implicitDefEqProofs_30_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3 + 19, v_zetaUnused_31_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3 + 20, v_catchRuntime_32_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3 + 21, v_zetaHave_33_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3 + 22, v___x_41_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3 + 23, v_congrConsts_34_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3 + 24, v_bitVecOfNat_35_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3 + 25, v_warnExponents_36_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3 + 26, v_suggestions_37_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3 + 27, v_locals_39_);
lean_ctor_set_uint8(v___x_42_, sizeof(void*)*3 + 28, v_instances_40_);
v___x_43_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Unfold_0__Lean_Meta_getSimpUnfoldContext___redArg___closed__0));
v___x_44_ = l_Lean_Options_empty;
return l_Lean_Meta_Simp_mkContext___redArg(v___x_42_, v___x_43_, v___y_7_, v___x_44_, v_a_3_, v_a_4_, v_a_5_);
}
else
{
uint8_t v_tag_47_; 
v_tag_47_ = 1;
struct lean_results_1 _res = {v___y_7_, v_tag_47_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Unfold_0__Lean_Meta_getSimpUnfoldContext___redArg___boxed(lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_){
_start:
{
lean_object* v_res_52_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Unfold_0__Lean_Meta_getSimpUnfoldContext___redArg(v_a_48_, v_a_49_, v_a_50_);
v_res_52_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_52_, 0, _res.v0);
}
lean_dec(v_a_50_);
lean_dec_ref(v_a_49_);
lean_dec_ref(v_a_48_);
return v_res_52_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Unfold_0__Lean_Meta_getSimpUnfoldContext(lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_){
_start:
{
return l___private_Lean_Meta_Tactic_Unfold_0__Lean_Meta_getSimpUnfoldContext___redArg(v_a_53_, v_a_55_, v_a_56_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Unfold_0__Lean_Meta_getSimpUnfoldContext___boxed(lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_){
_start:
{
lean_object* v_res_65_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Unfold_0__Lean_Meta_getSimpUnfoldContext(v_a_60_, v_a_61_, v_a_62_, v_a_63_);
v_res_65_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_65_, 0, _res.v0);
}
lean_dec(v_a_63_);
lean_dec_ref(v_a_62_);
lean_dec(v_a_61_);
lean_dec_ref(v_a_60_);
return v_res_65_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Unfold_0__Lean_Meta_unfold_pre(lean_object* v_unfoldThm_68_, lean_object* v_e_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_, lean_object* v_a_74_, lean_object* v_a_75_, lean_object* v_a_76_){
_start:
{
lean_object* v___y_79_; lean_object* v___y_124_; uint8_t v___y_125_; 
lean_inc(v_unfoldThm_68_);
{
struct lean_results_1 _res = l_Lean_Meta_isRflTheorem(v_unfoldThm_68_, v_a_75_, v_a_76_);
v___y_124_ = _res.v0;
v___y_125_ = _res.v1;
}
if (v___y_125_ == 0)
{
lean_object* v___y_126_; uint8_t v___y_127_; 
lean_inc(v_unfoldThm_68_);
{
struct lean_results_1 _res = l_Lean_Meta_isBackwardRflTheorem(v_unfoldThm_68_, v_a_75_, v_a_76_);
v___y_126_ = _res.v0;
v___y_127_ = _res.v1;
}
if (v___y_127_ == 0)
{
lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; uint8_t v_transparency_131_; uint8_t v___x_132_; uint8_t v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; uint8_t v___x_138_; uint8_t v___x_139_; uint8_t v___x_140_; uint8_t v___x_141_; 
v___x_128_ = lean_box(0);
lean_inc(v_unfoldThm_68_);
v___x_129_ = l_Lean_mkConst(v_unfoldThm_68_, v___x_128_);
v___x_130_ = l_Lean_Meta_Context_config(v_a_73_);
v_transparency_131_ = lean_ctor_get_uint8(v___x_130_, 9);
lean_dec_ref(v___x_130_);
v___x_132_ = 1;
v___x_133_ = 0;
v___x_134_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_134_, 0, v_unfoldThm_68_);
lean_ctor_set_uint8(v___x_134_, sizeof(void*)*1, v___x_132_);
lean_ctor_set_uint8(v___x_134_, sizeof(void*)*1 + 1, v___x_133_);
v___x_135_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Unfold_0__Lean_Meta_unfold_pre___closed__0));
v___x_136_ = lean_unsigned_to_nat(1000u);
v___x_137_ = lean_alloc_ctor(0, 5, 4);
lean_ctor_set(v___x_137_, 0, v___x_135_);
lean_ctor_set(v___x_137_, 1, v___x_135_);
lean_ctor_set(v___x_137_, 2, v___x_129_);
lean_ctor_set(v___x_137_, 3, v___x_136_);
lean_ctor_set(v___x_137_, 4, v___x_134_);
lean_ctor_set_uint8(v___x_137_, sizeof(void*)*5, v___x_132_);
lean_ctor_set_uint8(v___x_137_, sizeof(void*)*5 + 1, v___x_133_);
v___x_138_ = lean_unbox(v___y_124_);
lean_dec(v___y_124_);
lean_ctor_set_uint8(v___x_137_, sizeof(void*)*5 + 2, v___x_138_);
v___x_139_ = lean_unbox(v___y_126_);
lean_dec(v___y_126_);
lean_ctor_set_uint8(v___x_137_, sizeof(void*)*5 + 3, v___x_139_);
v___x_140_ = 2;
v___x_141_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_131_, v___x_140_);
if (v___x_141_ == 0)
{
lean_object* v_keyedConfig_142_; uint8_t v_trackZetaDelta_143_; lean_object* v_zetaDeltaSet_144_; lean_object* v_lctx_145_; lean_object* v_localInstances_146_; lean_object* v_defEqCtx_x3f_147_; lean_object* v_synthPendingDepth_148_; lean_object* v_customCanUnfoldPredicate_x3f_149_; uint8_t v_univApprox_150_; uint8_t v_inTypeClassResolution_151_; uint8_t v_cacheInferType_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; 
v_keyedConfig_142_ = lean_ctor_get(v_a_73_, 0);
v_trackZetaDelta_143_ = lean_ctor_get_uint8(v_a_73_, sizeof(void*)*7);
v_zetaDeltaSet_144_ = lean_ctor_get(v_a_73_, 1);
v_lctx_145_ = lean_ctor_get(v_a_73_, 2);
v_localInstances_146_ = lean_ctor_get(v_a_73_, 3);
v_defEqCtx_x3f_147_ = lean_ctor_get(v_a_73_, 4);
v_synthPendingDepth_148_ = lean_ctor_get(v_a_73_, 5);
v_customCanUnfoldPredicate_x3f_149_ = lean_ctor_get(v_a_73_, 6);
v_univApprox_150_ = lean_ctor_get_uint8(v_a_73_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_151_ = lean_ctor_get_uint8(v_a_73_, sizeof(void*)*7 + 2);
v_cacheInferType_152_ = lean_ctor_get_uint8(v_a_73_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_142_);
v___x_153_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_140_, v_keyedConfig_142_);
lean_inc(v_customCanUnfoldPredicate_x3f_149_);
lean_inc(v_synthPendingDepth_148_);
lean_inc(v_defEqCtx_x3f_147_);
lean_inc_ref(v_localInstances_146_);
lean_inc_ref(v_lctx_145_);
lean_inc(v_zetaDeltaSet_144_);
v___x_154_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_154_, 0, v___x_153_);
lean_ctor_set(v___x_154_, 1, v_zetaDeltaSet_144_);
lean_ctor_set(v___x_154_, 2, v_lctx_145_);
lean_ctor_set(v___x_154_, 3, v_localInstances_146_);
lean_ctor_set(v___x_154_, 4, v_defEqCtx_x3f_147_);
lean_ctor_set(v___x_154_, 5, v_synthPendingDepth_148_);
lean_ctor_set(v___x_154_, 6, v_customCanUnfoldPredicate_x3f_149_);
lean_ctor_set_uint8(v___x_154_, sizeof(void*)*7, v_trackZetaDelta_143_);
lean_ctor_set_uint8(v___x_154_, sizeof(void*)*7 + 1, v_univApprox_150_);
lean_ctor_set_uint8(v___x_154_, sizeof(void*)*7 + 2, v_inTypeClassResolution_151_);
lean_ctor_set_uint8(v___x_154_, sizeof(void*)*7 + 3, v_cacheInferType_152_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_tryTheorem_x3f(v_e_69_, v___x_137_, v_a_70_, v_a_71_, v_a_72_, v___x_154_, v_a_74_, v_a_75_, v_a_76_);
v___x_155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_155_, 0, _res.v0);
}
lean_dec_ref_known(v___x_154_, 7);
v___y_79_ = v___x_155_;
goto v___jp_78_;
}
else
{
lean_object* v___x_156_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_tryTheorem_x3f(v_e_69_, v___x_137_, v_a_70_, v_a_71_, v_a_72_, v_a_73_, v_a_74_, v_a_75_, v_a_76_);
v___x_156_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_156_, 0, _res.v0);
}
v___y_79_ = v___x_156_;
goto v___jp_78_;
}
}
else
{
uint8_t v_tag_157_; 
lean_dec(v___y_124_);
lean_dec_ref(v_e_69_);
lean_dec(v_unfoldThm_68_);
v_tag_157_ = 1;
struct lean_results_1 _res = {v___y_126_, v_tag_157_};
return _res;
}
}
else
{
uint8_t v_tag_158_; 
lean_dec_ref(v_e_69_);
lean_dec(v_unfoldThm_68_);
v_tag_158_ = 1;
struct lean_results_1 _res = {v___y_124_, v_tag_158_};
return _res;
}
v___jp_78_:
{
if (lean_ptr_tag(v___y_79_) == 0)
{
lean_object* v_a_80_; lean_object* v___x_82_; uint8_t v_isShared_83_; uint8_t v_isSharedCheck_121_; 
v_a_80_ = lean_ctor_get(v___y_79_, 0);
v_isSharedCheck_121_ = !lean_is_exclusive(v___y_79_);
if (v_isSharedCheck_121_ == 0)
{
v___x_82_ = v___y_79_;
v_isShared_83_ = v_isSharedCheck_121_;
goto v_resetjp_81_;
}
else
{
lean_inc(v_a_80_);
lean_dec(v___y_79_);
v___x_82_ = lean_box(0);
v_isShared_83_ = v_isSharedCheck_121_;
goto v_resetjp_81_;
}
v_resetjp_81_:
{
if (!lean_is_scalar(v_a_80_))
{
lean_object* v_val_88_; lean_object* v___x_90_; uint8_t v_isShared_91_; uint8_t v_isSharedCheck_120_; 
lean_del_object(v___x_82_);
v_val_88_ = lean_ctor_get(v_a_80_, 0);
v_isSharedCheck_120_ = !lean_is_exclusive(v_a_80_);
if (v_isSharedCheck_120_ == 0)
{
v___x_90_ = v_a_80_;
v_isShared_91_ = v_isSharedCheck_120_;
goto v_resetjp_89_;
}
else
{
lean_inc(v_val_88_);
lean_dec(v_a_80_);
v___x_90_ = lean_box(0);
v_isShared_91_ = v_isSharedCheck_120_;
goto v_resetjp_89_;
}
v_resetjp_89_:
{
lean_object* v_expr_92_; lean_object* v_proof_x3f_93_; uint8_t v_cache_94_; lean_object* v___y_95_; uint8_t v___y_96_; 
v_expr_92_ = lean_ctor_get(v_val_88_, 0);
v_proof_x3f_93_ = lean_ctor_get(v_val_88_, 1);
v_cache_94_ = lean_ctor_get_uint8(v_val_88_, sizeof(void*)*2);
{
struct lean_results_1 _res = l_Lean_Meta_reduceMatcher_x3f(v_expr_92_, v_a_73_, v_a_74_, v_a_75_, v_a_76_);
v___y_95_ = _res.v0;
v___y_96_ = _res.v1;
}
if (v___y_96_ == 0)
{
if (lean_obj_tag(v___y_95_) == 0)
{
lean_object* v___x_98_; uint8_t v_isShared_99_; uint8_t v_isSharedCheck_112_; 
lean_inc(v_proof_x3f_93_);
lean_del_object(v___x_90_);
v_isSharedCheck_112_ = !lean_is_exclusive(v_val_88_);
if (v_isSharedCheck_112_ == 0)
{
lean_object* v_unused_113_; lean_object* v_unused_114_; 
v_unused_113_ = lean_ctor_get(v_val_88_, 1);
lean_dec(v_unused_113_);
v_unused_114_ = lean_ctor_get(v_val_88_, 0);
lean_dec(v_unused_114_);
v___x_98_ = v_val_88_;
v_isShared_99_ = v_isSharedCheck_112_;
goto v_resetjp_97_;
}
else
{
lean_dec(v_val_88_);
v___x_98_ = lean_box(0);
v_isShared_99_ = v_isSharedCheck_112_;
goto v_resetjp_97_;
}
v_resetjp_97_:
{
lean_object* v_val_100_; lean_object* v___x_102_; uint8_t v_isShared_103_; uint8_t v_isSharedCheck_111_; 
v_val_100_ = lean_ctor_get(v___y_95_, 0);
v_isSharedCheck_111_ = !lean_is_exclusive(v___y_95_);
if (v_isSharedCheck_111_ == 0)
{
v___x_102_ = v___y_95_;
v_isShared_103_ = v_isSharedCheck_111_;
goto v_resetjp_101_;
}
else
{
lean_inc(v_val_100_);
lean_dec(v___y_95_);
v___x_102_ = lean_box(0);
v_isShared_103_ = v_isSharedCheck_111_;
goto v_resetjp_101_;
}
v_resetjp_101_:
{
lean_object* v___x_105_; 
if (v_isShared_99_ == 0)
{
lean_ctor_set(v___x_98_, 0, v_val_100_);
v___x_105_ = v___x_98_;
goto v_reusejp_104_;
}
else
{
lean_object* v_reuseFailAlloc_110_; 
v_reuseFailAlloc_110_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_110_, 0, v_val_100_);
lean_ctor_set(v_reuseFailAlloc_110_, 1, v_proof_x3f_93_);
lean_ctor_set_uint8(v_reuseFailAlloc_110_, sizeof(void*)*2, v_cache_94_);
v___x_105_ = v_reuseFailAlloc_110_;
goto v_reusejp_104_;
}
v_reusejp_104_:
{
lean_object* v___x_107_; 
if (v_isShared_103_ == 0)
{
lean_ctor_set(v___x_102_, 0, v___x_105_);
v___x_107_ = v___x_102_;
goto v_reusejp_106_;
}
else
{
lean_object* v_reuseFailAlloc_109_; 
v_reuseFailAlloc_109_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_109_, 0, v___x_105_);
v___x_107_ = v_reuseFailAlloc_109_;
goto v_reusejp_106_;
}
v_reusejp_106_:
{
uint8_t v_tag_108_; 
v_tag_108_ = 0;
struct lean_results_1 _res = {v___x_107_, v_tag_108_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_116_; 
lean_dec(v___y_95_);
if (v_isShared_91_ == 0)
{
lean_ctor_set_tag(v___x_90_, 0);
v___x_116_ = v___x_90_;
goto v_reusejp_115_;
}
else
{
lean_object* v_reuseFailAlloc_118_; 
v_reuseFailAlloc_118_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_118_, 0, v_val_88_);
v___x_116_ = v_reuseFailAlloc_118_;
goto v_reusejp_115_;
}
v_reusejp_115_:
{
uint8_t v_tag_117_; 
v_tag_117_ = 0;
struct lean_results_1 _res = {v___x_116_, v_tag_117_};
return _res;
}
}
}
else
{
uint8_t v_tag_119_; 
lean_del_object(v___x_90_);
lean_dec(v_val_88_);
v_tag_119_ = 1;
struct lean_results_1 _res = {v___y_95_, v_tag_119_};
return _res;
}
}
}
else
{
lean_object* v___x_85_; 
if (v_isShared_83_ == 0)
{
lean_ctor_set_tag(v___x_82_, 2);
v___x_85_ = v___x_82_;
goto v_reusejp_84_;
}
else
{
lean_object* v_reuseFailAlloc_87_; 
v_reuseFailAlloc_87_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_87_, 0, v_a_80_);
v___x_85_ = v_reuseFailAlloc_87_;
goto v_reusejp_84_;
}
v_reusejp_84_:
{
uint8_t v_tag_86_; 
v_tag_86_ = 0;
struct lean_results_1 _res = {v___x_85_, v_tag_86_};
return _res;
}
}
}
}
else
{
lean_object* v_a_122_; uint8_t v_tag_123_; 
v_a_122_ = lean_ctor_get(v___y_79_, 0);
lean_inc(v_a_122_);
lean_dec_ref_known(v___y_79_, 1);
v_tag_123_ = 1;
struct lean_results_1 _res = {v_a_122_, v_tag_123_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Unfold_0__Lean_Meta_unfold_pre___boxed(lean_object* v_unfoldThm_159_, lean_object* v_e_160_, lean_object* v_a_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_, lean_object* v_a_167_, lean_object* v_a_168_){
_start:
{
lean_object* v_res_169_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Unfold_0__Lean_Meta_unfold_pre(v_unfoldThm_159_, v_e_160_, v_a_161_, v_a_162_, v_a_163_, v_a_164_, v_a_165_, v_a_166_, v_a_167_);
v_res_169_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_169_, 0, _res.v0);
}
lean_dec(v_a_167_);
lean_dec_ref(v_a_166_);
lean_dec(v_a_165_);
lean_dec_ref(v_a_164_);
lean_dec(v_a_163_);
lean_dec_ref(v_a_162_);
lean_dec(v_a_161_);
return v_res_169_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfold___lam__0(lean_object* v_e_170_, lean_object* v___y_171_, lean_object* v___y_172_, lean_object* v___y_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_){
_start:
{
lean_object* v___x_179_; uint8_t v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; uint8_t v_tag_183_; 
v___x_179_ = lean_box(0);
v___x_180_ = 1;
v___x_181_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_181_, 0, v_e_170_);
lean_ctor_set(v___x_181_, 1, v___x_179_);
lean_ctor_set_uint8(v___x_181_, sizeof(void*)*2, v___x_180_);
v___x_182_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_182_, 0, v___x_181_);
v_tag_183_ = 0;
struct lean_results_1 _res = {v___x_182_, v_tag_183_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfold___lam__0___boxed(lean_object* v_e_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_){
_start:
{
lean_object* v_res_193_; 
{
struct lean_results_1 _res = l_Lean_Meta_unfold___lam__0(v_e_184_, v___y_185_, v___y_186_, v___y_187_, v___y_188_, v___y_189_, v___y_190_, v___y_191_);
v_res_193_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_193_, 0, _res.v0);
}
lean_dec(v___y_191_);
lean_dec_ref(v___y_190_);
lean_dec(v___y_189_);
lean_dec_ref(v___y_188_);
lean_dec(v___y_187_);
lean_dec_ref(v___y_186_);
lean_dec(v___y_185_);
return v_res_193_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfold___lam__1(lean_object* v_x_196_, lean_object* v___y_197_, lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v___y_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_){
_start:
{
lean_object* v___x_205_; uint8_t v_tag_206_; 
v___x_205_ = ((lean_object*)(l_Lean_Meta_unfold___lam__1___closed__0));
v_tag_206_ = 0;
struct lean_results_1 _res = {v___x_205_, v_tag_206_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfold___lam__1___boxed(lean_object* v_x_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_, lean_object* v___y_215_){
_start:
{
lean_object* v_res_216_; 
{
struct lean_results_1 _res = l_Lean_Meta_unfold___lam__1(v_x_207_, v___y_208_, v___y_209_, v___y_210_, v___y_211_, v___y_212_, v___y_213_, v___y_214_);
v_res_216_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_216_, 0, _res.v0);
}
lean_dec(v___y_214_);
lean_dec_ref(v___y_213_);
lean_dec(v___y_212_);
lean_dec_ref(v___y_211_);
lean_dec(v___y_210_);
lean_dec_ref(v___y_209_);
lean_dec(v___y_208_);
lean_dec_ref(v_x_207_);
return v_res_216_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfold___lam__2(lean_object* v_e_217_, lean_object* v___y_218_, lean_object* v___y_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_, lean_object* v___y_224_){
_start:
{
lean_object* v___x_226_; uint8_t v_tag_227_; 
v___x_226_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_226_, 0, v_e_217_);
v_tag_227_ = 0;
struct lean_results_1 _res = {v___x_226_, v_tag_227_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfold___lam__2___boxed(lean_object* v_e_228_, lean_object* v___y_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_, lean_object* v___y_236_){
_start:
{
lean_object* v_res_237_; 
{
struct lean_results_1 _res = l_Lean_Meta_unfold___lam__2(v_e_228_, v___y_229_, v___y_230_, v___y_231_, v___y_232_, v___y_233_, v___y_234_, v___y_235_);
v_res_237_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_237_, 0, _res.v0);
}
lean_dec(v___y_235_);
lean_dec_ref(v___y_234_);
lean_dec(v___y_233_);
lean_dec_ref(v___y_232_);
lean_dec(v___y_231_);
lean_dec_ref(v___y_230_);
lean_dec(v___y_229_);
return v_res_237_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfold___lam__3(lean_object* v_x_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_){
_start:
{
lean_object* v___x_247_; uint8_t v_tag_248_; 
v___x_247_ = lean_box(0);
v_tag_248_ = 0;
struct lean_results_1 _res = {v___x_247_, v_tag_248_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfold___lam__3___boxed(lean_object* v_x_249_, lean_object* v___y_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_, lean_object* v___y_257_){
_start:
{
lean_object* v_res_258_; 
{
struct lean_results_1 _res = l_Lean_Meta_unfold___lam__3(v_x_249_, v___y_250_, v___y_251_, v___y_252_, v___y_253_, v___y_254_, v___y_255_, v___y_256_);
v_res_258_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_258_, 0, _res.v0);
}
lean_dec(v___y_256_);
lean_dec_ref(v___y_255_);
lean_dec(v___y_254_);
lean_dec_ref(v___y_253_);
lean_dec(v___y_252_);
lean_dec_ref(v___y_251_);
lean_dec(v___y_250_);
lean_dec_ref(v_x_249_);
return v_res_258_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_unfold___lam__4(lean_object* v_declName_259_, lean_object* v_x_260_){
_start:
{
uint8_t v___x_261_; 
v___x_261_ = lean_name_eq(v_x_260_, v_declName_259_);
return v___x_261_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfold___lam__4___boxed(lean_object* v_declName_262_, lean_object* v_x_263_){
_start:
{
uint8_t v_res_264_; lean_object* v_r_265_; 
v_res_264_ = l_Lean_Meta_unfold___lam__4(v_declName_262_, v_x_263_);
lean_dec(v_x_263_);
lean_dec(v_declName_262_);
v_r_265_ = lean_box(v_res_264_);
return v_r_265_;
}
}
static lean_object* _init_l_Lean_Meta_unfold___closed__4(void){
_start:
{
lean_object* v___x_270_; 
v___x_270_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_270_;
}
}
static lean_object* _init_l_Lean_Meta_unfold___closed__5(void){
_start:
{
lean_object* v___x_271_; lean_object* v___x_272_; 
v___x_271_ = lean_obj_once(&l_Lean_Meta_unfold___closed__4, &l_Lean_Meta_unfold___closed__4_once, _init_l_Lean_Meta_unfold___closed__4);
v___x_272_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_272_, 0, v___x_271_);
return v___x_272_;
}
}
static lean_object* _init_l_Lean_Meta_unfold___closed__6(void){
_start:
{
lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; 
v___x_273_ = lean_unsigned_to_nat(0u);
v___x_274_ = lean_obj_once(&l_Lean_Meta_unfold___closed__5, &l_Lean_Meta_unfold___closed__5_once, _init_l_Lean_Meta_unfold___closed__5);
v___x_275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_275_, 0, v___x_274_);
lean_ctor_set(v___x_275_, 1, v___x_273_);
return v___x_275_;
}
}
static lean_object* _init_l_Lean_Meta_unfold___closed__7(void){
_start:
{
lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; 
v___x_276_ = lean_unsigned_to_nat(32u);
v___x_277_ = lean_mk_empty_array_with_capacity(v___x_276_);
v___x_278_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_278_, 0, v___x_277_);
return v___x_278_;
}
}
static lean_object* _init_l_Lean_Meta_unfold___closed__8(void){
_start:
{
size_t v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; 
v___x_279_ = ((size_t)5ULL);
v___x_280_ = lean_unsigned_to_nat(0u);
v___x_281_ = lean_unsigned_to_nat(32u);
v___x_282_ = lean_mk_empty_array_with_capacity(v___x_281_);
v___x_283_ = lean_obj_once(&l_Lean_Meta_unfold___closed__7, &l_Lean_Meta_unfold___closed__7_once, _init_l_Lean_Meta_unfold___closed__7);
v___x_284_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_284_, 0, v___x_283_);
lean_ctor_set(v___x_284_, 1, v___x_282_);
lean_ctor_set(v___x_284_, 2, v___x_280_);
lean_ctor_set(v___x_284_, 3, v___x_280_);
lean_ctor_set_usize(v___x_284_, 4, v___x_279_);
return v___x_284_;
}
}
static lean_object* _init_l_Lean_Meta_unfold___closed__9(void){
_start:
{
lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; 
v___x_285_ = lean_obj_once(&l_Lean_Meta_unfold___closed__8, &l_Lean_Meta_unfold___closed__8_once, _init_l_Lean_Meta_unfold___closed__8);
v___x_286_ = lean_obj_once(&l_Lean_Meta_unfold___closed__5, &l_Lean_Meta_unfold___closed__5_once, _init_l_Lean_Meta_unfold___closed__5);
v___x_287_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_287_, 0, v___x_286_);
lean_ctor_set(v___x_287_, 1, v___x_286_);
lean_ctor_set(v___x_287_, 2, v___x_286_);
lean_ctor_set(v___x_287_, 3, v___x_285_);
return v___x_287_;
}
}
static lean_object* _init_l_Lean_Meta_unfold___closed__10(void){
_start:
{
lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; 
v___x_288_ = lean_obj_once(&l_Lean_Meta_unfold___closed__9, &l_Lean_Meta_unfold___closed__9_once, _init_l_Lean_Meta_unfold___closed__9);
v___x_289_ = lean_obj_once(&l_Lean_Meta_unfold___closed__6, &l_Lean_Meta_unfold___closed__6_once, _init_l_Lean_Meta_unfold___closed__6);
v___x_290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_290_, 0, v___x_289_);
lean_ctor_set(v___x_290_, 1, v___x_288_);
return v___x_290_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfold(lean_object* v_e_291_, lean_object* v_declName_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_){
_start:
{
lean_object* v___f_298_; lean_object* v___f_299_; lean_object* v___f_300_; lean_object* v___f_301_; lean_object* v___f_302_; uint8_t v___x_303_; lean_object* v___y_304_; uint8_t v___y_305_; 
v___f_298_ = ((lean_object*)(l_Lean_Meta_unfold___closed__0));
v___f_299_ = ((lean_object*)(l_Lean_Meta_unfold___closed__1));
v___f_300_ = ((lean_object*)(l_Lean_Meta_unfold___closed__2));
v___f_301_ = ((lean_object*)(l_Lean_Meta_unfold___closed__3));
lean_inc(v_declName_292_);
v___f_302_ = lean_alloc_closure((void*)(l_Lean_Meta_unfold___lam__4___boxed), 2, 1);
lean_closure_set(v___f_302_, 0, v_declName_292_);
v___x_303_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_getUnfoldEqnFor_x3f(v_declName_292_, v___x_303_, v_a_293_, v_a_294_, v_a_295_, v_a_296_);
v___y_304_ = _res.v0;
v___y_305_ = _res.v1;
}
if (v___y_305_ == 0)
{
if (lean_obj_tag(v___y_304_) == 1)
{
lean_object* v_val_306_; lean_object* v___y_307_; uint8_t v___y_308_; 
lean_dec_ref(v___f_302_);
v_val_306_ = lean_ctor_get(v___y_304_, 0);
lean_inc(v_val_306_);
lean_dec_ref_known(v___y_304_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Unfold_0__Lean_Meta_getSimpUnfoldContext___redArg(v_a_293_, v_a_295_, v_a_296_);
v___y_307_ = _res.v0;
v___y_308_ = _res.v1;
}
if (v___y_308_ == 0)
{
lean_object* v___x_309_; lean_object* v___x_310_; uint8_t v___x_311_; lean_object* v___x_312_; lean_object* v___y_313_; uint8_t v___y_314_; 
v___x_309_ = lean_obj_once(&l_Lean_Meta_unfold___closed__10, &l_Lean_Meta_unfold___closed__10_once, _init_l_Lean_Meta_unfold___closed__10);
v___x_310_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Unfold_0__Lean_Meta_unfold_pre___boxed), 10, 1);
lean_closure_set(v___x_310_, 0, v_val_306_);
v___x_311_ = 1;
v___x_312_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_312_, 0, v___x_310_);
lean_ctor_set(v___x_312_, 1, v___f_298_);
lean_ctor_set(v___x_312_, 2, v___f_299_);
lean_ctor_set(v___x_312_, 3, v___f_300_);
lean_ctor_set(v___x_312_, 4, v___f_301_);
lean_ctor_set_uint8(v___x_312_, sizeof(void*)*5, v___x_311_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_main(v_e_291_, v___y_307_, v___x_309_, v___x_312_, v_a_293_, v_a_294_, v_a_295_, v_a_296_);
v___y_313_ = _res.v0;
v___y_314_ = _res.v1;
}
if (v___y_314_ == 0)
{
lean_object* v_fst_315_; uint8_t v_tag_316_; 
v_fst_315_ = lean_ctor_get(v___y_313_, 0);
lean_inc(v_fst_315_);
lean_dec(v___y_313_);
v_tag_316_ = 0;
struct lean_results_1 _res = {v_fst_315_, v_tag_316_};
return _res;
}
else
{
uint8_t v_tag_317_; 
v_tag_317_ = 1;
struct lean_results_1 _res = {v___y_313_, v_tag_317_};
return _res;
}
}
else
{
uint8_t v_tag_318_; 
lean_dec(v_val_306_);
lean_dec_ref(v_e_291_);
v_tag_318_ = 1;
struct lean_results_1 _res = {v___y_307_, v_tag_318_};
return _res;
}
}
else
{
lean_object* v___y_319_; uint8_t v___y_320_; 
lean_dec(v___y_304_);
{
struct lean_results_1 _res = l_Lean_Meta_deltaExpand(v_e_291_, v___f_302_, v___x_303_, v_a_295_, v_a_296_);
v___y_319_ = _res.v0;
v___y_320_ = _res.v1;
}
if (v___y_320_ == 0)
{
lean_object* v___x_321_; uint8_t v___x_322_; lean_object* v___x_323_; uint8_t v_tag_324_; 
v___x_321_ = lean_box(0);
v___x_322_ = 1;
v___x_323_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_323_, 0, v___y_319_);
lean_ctor_set(v___x_323_, 1, v___x_321_);
lean_ctor_set_uint8(v___x_323_, sizeof(void*)*2, v___x_322_);
v_tag_324_ = 0;
struct lean_results_1 _res = {v___x_323_, v_tag_324_};
return _res;
}
else
{
uint8_t v_tag_325_; 
v_tag_325_ = 1;
struct lean_results_1 _res = {v___y_319_, v_tag_325_};
return _res;
}
}
}
else
{
uint8_t v_tag_326_; 
lean_dec_ref(v___f_302_);
lean_dec_ref(v_e_291_);
v_tag_326_ = 1;
struct lean_results_1 _res = {v___y_304_, v_tag_326_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfold___boxed(lean_object* v_e_327_, lean_object* v_declName_328_, lean_object* v_a_329_, lean_object* v_a_330_, lean_object* v_a_331_, lean_object* v_a_332_, lean_object* v_a_333_){
_start:
{
lean_object* v_res_334_; 
{
struct lean_results_1 _res = l_Lean_Meta_unfold(v_e_327_, v_declName_328_, v_a_329_, v_a_330_, v_a_331_, v_a_332_);
v_res_334_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_334_, 0, _res.v0);
}
lean_dec(v_a_332_);
lean_dec_ref(v_a_331_);
lean_dec(v_a_330_);
lean_dec_ref(v_a_329_);
return v_res_334_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_unfoldTarget_spec__0___redArg(lean_object* v_e_335_, lean_object* v___y_336_){
_start:
{
uint8_t v___x_338_; 
v___x_338_ = l_Lean_Expr_hasMVar(v_e_335_);
if (v___x_338_ == 0)
{
uint8_t v_tag_339_; 
v_tag_339_ = 0;
struct lean_results_1 _res = {v_e_335_, v_tag_339_};
return _res;
}
else
{
lean_object* v___x_340_; lean_object* v_mctx_341_; lean_object* v___x_342_; lean_object* v_fst_343_; lean_object* v_snd_344_; lean_object* v___x_345_; lean_object* v_cache_346_; lean_object* v_zetaDeltaFVarIds_347_; lean_object* v_postponed_348_; lean_object* v_diag_349_; lean_object* v___x_351_; uint8_t v_isShared_352_; uint8_t v_isSharedCheck_358_; 
v___x_340_ = lean_st_ref_get(v___y_336_);
v_mctx_341_ = lean_ctor_get(v___x_340_, 0);
lean_inc_ref(v_mctx_341_);
lean_dec(v___x_340_);
v___x_342_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_335_, v_mctx_341_);
v_fst_343_ = lean_ctor_get(v___x_342_, 0);
lean_inc(v_fst_343_);
v_snd_344_ = lean_ctor_get(v___x_342_, 1);
lean_inc(v_snd_344_);
lean_dec_ref(v___x_342_);
v___x_345_ = lean_st_ref_take(v___y_336_);
v_cache_346_ = lean_ctor_get(v___x_345_, 1);
v_zetaDeltaFVarIds_347_ = lean_ctor_get(v___x_345_, 2);
v_postponed_348_ = lean_ctor_get(v___x_345_, 3);
v_diag_349_ = lean_ctor_get(v___x_345_, 4);
v_isSharedCheck_358_ = !lean_is_exclusive(v___x_345_);
if (v_isSharedCheck_358_ == 0)
{
lean_object* v_unused_359_; 
v_unused_359_ = lean_ctor_get(v___x_345_, 0);
lean_dec(v_unused_359_);
v___x_351_ = v___x_345_;
v_isShared_352_ = v_isSharedCheck_358_;
goto v_resetjp_350_;
}
else
{
lean_inc(v_diag_349_);
lean_inc(v_postponed_348_);
lean_inc(v_zetaDeltaFVarIds_347_);
lean_inc(v_cache_346_);
lean_dec(v___x_345_);
v___x_351_ = lean_box(0);
v_isShared_352_ = v_isSharedCheck_358_;
goto v_resetjp_350_;
}
v_resetjp_350_:
{
lean_object* v___x_354_; 
if (v_isShared_352_ == 0)
{
lean_ctor_set(v___x_351_, 0, v_snd_344_);
v___x_354_ = v___x_351_;
goto v_reusejp_353_;
}
else
{
lean_object* v_reuseFailAlloc_357_; 
v_reuseFailAlloc_357_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_357_, 0, v_snd_344_);
lean_ctor_set(v_reuseFailAlloc_357_, 1, v_cache_346_);
lean_ctor_set(v_reuseFailAlloc_357_, 2, v_zetaDeltaFVarIds_347_);
lean_ctor_set(v_reuseFailAlloc_357_, 3, v_postponed_348_);
lean_ctor_set(v_reuseFailAlloc_357_, 4, v_diag_349_);
v___x_354_ = v_reuseFailAlloc_357_;
goto v_reusejp_353_;
}
v_reusejp_353_:
{
lean_object* v___x_355_; uint8_t v_tag_356_; 
v___x_355_ = lean_st_ref_put(v___y_336_, v___x_354_);
v_tag_356_ = 0;
struct lean_results_1 _res = {v_fst_343_, v_tag_356_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_unfoldTarget_spec__0___redArg___boxed(lean_object* v_e_360_, lean_object* v___y_361_, lean_object* v___y_362_){
_start:
{
lean_object* v_res_363_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_unfoldTarget_spec__0___redArg(v_e_360_, v___y_361_);
v_res_363_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_363_, 0, _res.v0);
}
lean_dec(v___y_361_);
return v_res_363_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_unfoldTarget_spec__0(lean_object* v_e_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_unfoldTarget_spec__0___redArg(v_e_364_, v___y_366_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_unfoldTarget_spec__0___boxed(lean_object* v_e_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_, lean_object* v___y_376_, lean_object* v___y_377_){
_start:
{
lean_object* v_res_378_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_unfoldTarget_spec__0(v_e_372_, v___y_373_, v___y_374_, v___y_375_, v___y_376_);
v_res_378_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_378_, 0, _res.v0);
}
lean_dec(v___y_376_);
lean_dec_ref(v___y_375_);
lean_dec(v___y_374_);
lean_dec_ref(v___y_373_);
return v_res_378_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_unfoldTarget_spec__2___redArg(lean_object* v_mvarId_379_, lean_object* v_x_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_){
_start:
{
lean_object* v___y_386_; uint8_t v___y_387_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_379_, v_x_380_, v___y_381_, v___y_382_, v___y_383_, v___y_384_);
v___y_386_ = _res.v0;
v___y_387_ = _res.v1;
}
if (v___y_387_ == 0)
{
uint8_t v_tag_388_; 
v_tag_388_ = 0;
struct lean_results_1 _res = {v___y_386_, v_tag_388_};
return _res;
}
else
{
uint8_t v_tag_389_; 
v_tag_389_ = 1;
struct lean_results_1 _res = {v___y_386_, v_tag_389_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_unfoldTarget_spec__2___redArg___boxed(lean_object* v_mvarId_390_, lean_object* v_x_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_){
_start:
{
lean_object* v_res_397_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_unfoldTarget_spec__2___redArg(v_mvarId_390_, v_x_391_, v___y_392_, v___y_393_, v___y_394_, v___y_395_);
v_res_397_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_397_, 0, _res.v0);
}
lean_dec(v___y_395_);
lean_dec_ref(v___y_394_);
lean_dec(v___y_393_);
lean_dec_ref(v___y_392_);
return v_res_397_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_unfoldTarget_spec__2(lean_object* v_00_u03b1_398_, lean_object* v_mvarId_399_, lean_object* v_x_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_unfoldTarget_spec__2___redArg(v_mvarId_399_, v_x_400_, v___y_401_, v___y_402_, v___y_403_, v___y_404_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_unfoldTarget_spec__2___boxed(lean_object* v_00_u03b1_408_, lean_object* v_mvarId_409_, lean_object* v_x_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_){
_start:
{
lean_object* v_res_416_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_unfoldTarget_spec__2(v_00_u03b1_408_, v_mvarId_409_, v_x_410_, v___y_411_, v___y_412_, v___y_413_, v___y_414_);
v_res_416_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_416_, 0, _res.v0);
}
lean_dec(v___y_414_);
lean_dec_ref(v___y_413_);
lean_dec(v___y_412_);
lean_dec_ref(v___y_411_);
return v_res_416_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_unfoldTarget_spec__1_spec__1(lean_object* v_msgData_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_){
_start:
{
lean_object* v___x_423_; lean_object* v_env_424_; uint8_t v___x_425_; lean_object* v_env_426_; lean_object* v___x_427_; lean_object* v_toCold_428_; lean_object* v_mctx_429_; lean_object* v_lctx_430_; lean_object* v_options_431_; lean_object* v___x_432_; lean_object* v___x_433_; uint8_t v_tag_434_; 
v___x_423_ = lean_st_ref_get(v___y_421_);
v_env_424_ = lean_ctor_get(v___x_423_, 0);
lean_inc_ref(v_env_424_);
lean_dec(v___x_423_);
v___x_425_ = 0;
v_env_426_ = l_Lean_Environment_setRecordingDeps(v_env_424_, v___x_425_);
v___x_427_ = lean_st_ref_get(v___y_419_);
v_toCold_428_ = lean_ctor_get(v___y_420_, 0);
v_mctx_429_ = lean_ctor_get(v___x_427_, 0);
lean_inc_ref(v_mctx_429_);
lean_dec(v___x_427_);
v_lctx_430_ = lean_ctor_get(v___y_418_, 2);
v_options_431_ = lean_ctor_get(v_toCold_428_, 2);
lean_inc_ref(v_options_431_);
lean_inc_ref(v_lctx_430_);
v___x_432_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_432_, 0, v_env_426_);
lean_ctor_set(v___x_432_, 1, v_mctx_429_);
lean_ctor_set(v___x_432_, 2, v_lctx_430_);
lean_ctor_set(v___x_432_, 3, v_options_431_);
v___x_433_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_433_, 0, v___x_432_);
lean_ctor_set(v___x_433_, 1, v_msgData_417_);
v_tag_434_ = 0;
struct lean_results_1 _res = {v___x_433_, v_tag_434_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_unfoldTarget_spec__1_spec__1___boxed(lean_object* v_msgData_435_, lean_object* v___y_436_, lean_object* v___y_437_, lean_object* v___y_438_, lean_object* v___y_439_, lean_object* v___y_440_){
_start:
{
lean_object* v_res_441_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_unfoldTarget_spec__1_spec__1(v_msgData_435_, v___y_436_, v___y_437_, v___y_438_, v___y_439_);
v_res_441_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_441_, 0, _res.v0);
}
lean_dec(v___y_439_);
lean_dec_ref(v___y_438_);
lean_dec(v___y_437_);
lean_dec_ref(v___y_436_);
return v_res_441_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_unfoldTarget_spec__1___redArg(lean_object* v_msg_442_, lean_object* v___y_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_){
_start:
{
lean_object* v_ref_448_; lean_object* v___y_449_; uint8_t v___y_450_; lean_object* v___x_451_; uint8_t v_tag_452_; 
v_ref_448_ = lean_ctor_get(v___y_445_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_unfoldTarget_spec__1_spec__1(v_msg_442_, v___y_443_, v___y_444_, v___y_445_, v___y_446_);
v___y_449_ = _res.v0;
v___y_450_ = _res.v1;
}
lean_inc(v_ref_448_);
v___x_451_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_451_, 0, v_ref_448_);
lean_ctor_set(v___x_451_, 1, v___y_449_);
v_tag_452_ = 1;
struct lean_results_1 _res = {v___x_451_, v_tag_452_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_unfoldTarget_spec__1___redArg___boxed(lean_object* v_msg_453_, lean_object* v___y_454_, lean_object* v___y_455_, lean_object* v___y_456_, lean_object* v___y_457_, lean_object* v___y_458_){
_start:
{
lean_object* v_res_459_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_unfoldTarget_spec__1___redArg(v_msg_453_, v___y_454_, v___y_455_, v___y_456_, v___y_457_);
v_res_459_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_459_, 0, _res.v0);
}
lean_dec(v___y_457_);
lean_dec_ref(v___y_456_);
lean_dec(v___y_455_);
lean_dec_ref(v___y_454_);
return v_res_459_;
}
}
static lean_object* _init_l_Lean_Meta_unfoldTarget___lam__0___closed__1(void){
_start:
{
lean_object* v___x_461_; lean_object* v___x_462_; 
v___x_461_ = ((lean_object*)(l_Lean_Meta_unfoldTarget___lam__0___closed__0));
v___x_462_ = l_Lean_stringToMessageData(v___x_461_);
return v___x_462_;
}
}
static lean_object* _init_l_Lean_Meta_unfoldTarget___lam__0___closed__3(void){
_start:
{
lean_object* v___x_464_; lean_object* v___x_465_; 
v___x_464_ = ((lean_object*)(l_Lean_Meta_unfoldTarget___lam__0___closed__2));
v___x_465_ = l_Lean_stringToMessageData(v___x_464_);
return v___x_465_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfoldTarget___lam__0(lean_object* v_mvarId_466_, lean_object* v_declName_467_, lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_){
_start:
{
lean_object* v___y_473_; uint8_t v___y_474_; 
lean_inc(v_mvarId_466_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_466_, v___y_468_, v___y_469_, v___y_470_, v___y_471_);
v___y_473_ = _res.v0;
v___y_474_ = _res.v1;
}
if (v___y_474_ == 0)
{
lean_object* v___y_475_; uint8_t v___y_476_; lean_object* v___y_477_; uint8_t v___y_478_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_unfoldTarget_spec__0___redArg(v___y_473_, v___y_469_);
v___y_475_ = _res.v0;
v___y_476_ = _res.v1;
}
lean_inc(v_declName_467_);
lean_inc(v___y_475_);
{
struct lean_results_1 _res = l_Lean_Meta_unfold(v___y_475_, v_declName_467_, v___y_468_, v___y_469_, v___y_470_, v___y_471_);
v___y_477_ = _res.v0;
v___y_478_ = _res.v1;
}
if (v___y_478_ == 0)
{
lean_object* v_expr_479_; uint8_t v___x_480_; 
v_expr_479_ = lean_ctor_get(v___y_477_, 0);
v___x_480_ = lean_expr_eqv(v_expr_479_, v___y_475_);
if (v___x_480_ == 0)
{
lean_object* v___y_481_; uint8_t v___y_482_; 
lean_dec(v_declName_467_);
{
struct lean_results_1 _res = l_Lean_Meta_applySimpResultToTarget(v_mvarId_466_, v___y_475_, v___y_477_, v___y_468_, v___y_469_, v___y_470_, v___y_471_);
v___y_481_ = _res.v0;
v___y_482_ = _res.v1;
}
lean_dec(v___y_475_);
struct lean_results_1 _res = {v___y_481_, v___y_482_};
return _res;
}
else
{
lean_object* v___x_483_; uint8_t v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___y_491_; uint8_t v___y_492_; uint8_t v_tag_493_; 
lean_dec(v___y_477_);
lean_dec(v_mvarId_466_);
v___x_483_ = lean_obj_once(&l_Lean_Meta_unfoldTarget___lam__0___closed__1, &l_Lean_Meta_unfoldTarget___lam__0___closed__1_once, _init_l_Lean_Meta_unfoldTarget___lam__0___closed__1);
v___x_484_ = 0;
v___x_485_ = l_Lean_MessageData_ofConstName(v_declName_467_, v___x_484_);
v___x_486_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_486_, 0, v___x_483_);
lean_ctor_set(v___x_486_, 1, v___x_485_);
v___x_487_ = lean_obj_once(&l_Lean_Meta_unfoldTarget___lam__0___closed__3, &l_Lean_Meta_unfoldTarget___lam__0___closed__3_once, _init_l_Lean_Meta_unfoldTarget___lam__0___closed__3);
v___x_488_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_488_, 0, v___x_486_);
lean_ctor_set(v___x_488_, 1, v___x_487_);
v___x_489_ = l_Lean_indentExpr(v___y_475_);
v___x_490_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_490_, 0, v___x_488_);
lean_ctor_set(v___x_490_, 1, v___x_489_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_unfoldTarget_spec__1___redArg(v___x_490_, v___y_468_, v___y_469_, v___y_470_, v___y_471_);
v___y_491_ = _res.v0;
v___y_492_ = _res.v1;
}
v_tag_493_ = 1;
struct lean_results_1 _res = {v___y_491_, v_tag_493_};
return _res;
}
}
else
{
uint8_t v_tag_494_; 
lean_dec(v___y_475_);
lean_dec(v_declName_467_);
lean_dec(v_mvarId_466_);
v_tag_494_ = 1;
struct lean_results_1 _res = {v___y_477_, v_tag_494_};
return _res;
}
}
else
{
uint8_t v_tag_495_; 
lean_dec(v_declName_467_);
lean_dec(v_mvarId_466_);
v_tag_495_ = 1;
struct lean_results_1 _res = {v___y_473_, v_tag_495_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldTarget___lam__0___boxed(lean_object* v_mvarId_496_, lean_object* v_declName_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_){
_start:
{
lean_object* v_res_503_; 
{
struct lean_results_1 _res = l_Lean_Meta_unfoldTarget___lam__0(v_mvarId_496_, v_declName_497_, v___y_498_, v___y_499_, v___y_500_, v___y_501_);
v_res_503_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_503_, 0, _res.v0);
}
lean_dec(v___y_501_);
lean_dec_ref(v___y_500_);
lean_dec(v___y_499_);
lean_dec_ref(v___y_498_);
return v_res_503_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfoldTarget(lean_object* v_mvarId_504_, lean_object* v_declName_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_, lean_object* v_a_509_){
_start:
{
lean_object* v___f_511_; 
lean_inc(v_mvarId_504_);
v___f_511_ = lean_alloc_closure((void*)(l_Lean_Meta_unfoldTarget___lam__0___boxed), 7, 2);
lean_closure_set(v___f_511_, 0, v_mvarId_504_);
lean_closure_set(v___f_511_, 1, v_declName_505_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_unfoldTarget_spec__2___redArg(v_mvarId_504_, v___f_511_, v_a_506_, v_a_507_, v_a_508_, v_a_509_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldTarget___boxed(lean_object* v_mvarId_514_, lean_object* v_declName_515_, lean_object* v_a_516_, lean_object* v_a_517_, lean_object* v_a_518_, lean_object* v_a_519_, lean_object* v_a_520_){
_start:
{
lean_object* v_res_521_; 
{
struct lean_results_1 _res = l_Lean_Meta_unfoldTarget(v_mvarId_514_, v_declName_515_, v_a_516_, v_a_517_, v_a_518_, v_a_519_);
v_res_521_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_521_, 0, _res.v0);
}
lean_dec(v_a_519_);
lean_dec_ref(v_a_518_);
lean_dec(v_a_517_);
lean_dec_ref(v_a_516_);
return v_res_521_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_unfoldTarget_spec__1(lean_object* v_00_u03b1_522_, lean_object* v_msg_523_, lean_object* v___y_524_, lean_object* v___y_525_, lean_object* v___y_526_, lean_object* v___y_527_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_unfoldTarget_spec__1___redArg(v_msg_523_, v___y_524_, v___y_525_, v___y_526_, v___y_527_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_unfoldTarget_spec__1___boxed(lean_object* v_00_u03b1_531_, lean_object* v_msg_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_){
_start:
{
lean_object* v_res_538_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_unfoldTarget_spec__1(v_00_u03b1_531_, v_msg_532_, v___y_533_, v___y_534_, v___y_535_, v___y_536_);
v_res_538_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_538_, 0, _res.v0);
}
lean_dec(v___y_536_);
lean_dec_ref(v___y_535_);
lean_dec(v___y_534_);
lean_dec_ref(v___y_533_);
return v_res_538_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_unfoldLocalDecl_spec__0(lean_object* v_msg_540_, lean_object* v___y_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_){
_start:
{
lean_object* v___f_546_; lean_object* v___x_694__overap_547_; lean_object* v___x_548_; 
v___f_546_ = ((lean_object*)(l_panic___at___00Lean_Meta_unfoldLocalDecl_spec__0___closed__0));
v___x_694__overap_547_ = lean_panic_fn_borrowed(v___f_546_, v_msg_540_);
lean_inc(v___y_544_);
lean_inc_ref(v___y_543_);
lean_inc(v___y_542_);
lean_inc_ref(v___y_541_);
v___x_548_ = lean_apply_5(v___x_694__overap_547_, v___y_541_, v___y_542_, v___y_543_, v___y_544_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_548_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_548_);
lean_dec_ref(v___x_548_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_unfoldLocalDecl_spec__0___boxed(lean_object* v_msg_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_){
_start:
{
lean_object* v_res_555_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_unfoldLocalDecl_spec__0(v_msg_549_, v___y_550_, v___y_551_, v___y_552_, v___y_553_);
v_res_555_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_555_, 0, _res.v0);
}
lean_dec(v___y_553_);
lean_dec_ref(v___y_552_);
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
return v_res_555_;
}
}
static lean_object* _init_l_Lean_Meta_unfoldLocalDecl___lam__0___closed__3(void){
_start:
{
lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; 
v___x_559_ = ((lean_object*)(l_Lean_Meta_unfoldLocalDecl___lam__0___closed__2));
v___x_560_ = lean_unsigned_to_nat(94u);
v___x_561_ = lean_unsigned_to_nat(43u);
v___x_562_ = ((lean_object*)(l_Lean_Meta_unfoldLocalDecl___lam__0___closed__1));
v___x_563_ = ((lean_object*)(l_Lean_Meta_unfoldLocalDecl___lam__0___closed__0));
v___x_564_ = l_mkPanicMessageWithDecl(v___x_563_, v___x_562_, v___x_561_, v___x_560_, v___x_559_);
return v___x_564_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfoldLocalDecl___lam__0(lean_object* v_fvarId_565_, lean_object* v_declName_566_, lean_object* v_mvarId_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_){
_start:
{
lean_object* v___y_573_; uint8_t v___y_574_; 
lean_inc(v_fvarId_565_);
{
struct lean_results_1 _res = l_Lean_FVarId_getType___redArg(v_fvarId_565_, v___y_568_, v___y_570_, v___y_571_);
v___y_573_ = _res.v0;
v___y_574_ = _res.v1;
}
if (v___y_574_ == 0)
{
lean_object* v___y_575_; uint8_t v___y_576_; lean_object* v___y_577_; uint8_t v___y_578_; 
lean_inc(v___y_573_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_unfoldTarget_spec__0___redArg(v___y_573_, v___y_569_);
v___y_575_ = _res.v0;
v___y_576_ = _res.v1;
}
lean_inc(v_declName_566_);
{
struct lean_results_1 _res = l_Lean_Meta_unfold(v___y_575_, v_declName_566_, v___y_568_, v___y_569_, v___y_570_, v___y_571_);
v___y_577_ = _res.v0;
v___y_578_ = _res.v1;
}
if (v___y_578_ == 0)
{
lean_object* v___y_580_; lean_object* v___y_581_; lean_object* v___y_582_; lean_object* v___y_583_; lean_object* v_expr_594_; uint8_t v___x_595_; 
v_expr_594_ = lean_ctor_get(v___y_577_, 0);
v___x_595_ = lean_expr_eqv(v_expr_594_, v___y_573_);
if (v___x_595_ == 0)
{
lean_dec(v___y_573_);
lean_dec(v_declName_566_);
v___y_580_ = v___y_568_;
v___y_581_ = v___y_569_;
v___y_582_ = v___y_570_;
v___y_583_ = v___y_571_;
goto v___jp_579_;
}
else
{
lean_object* v___x_596_; uint8_t v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___y_604_; uint8_t v___y_605_; uint8_t v_tag_606_; 
lean_dec(v___y_577_);
lean_dec(v_mvarId_567_);
lean_dec(v_fvarId_565_);
v___x_596_ = lean_obj_once(&l_Lean_Meta_unfoldTarget___lam__0___closed__1, &l_Lean_Meta_unfoldTarget___lam__0___closed__1_once, _init_l_Lean_Meta_unfoldTarget___lam__0___closed__1);
v___x_597_ = 0;
v___x_598_ = l_Lean_MessageData_ofConstName(v_declName_566_, v___x_597_);
v___x_599_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_599_, 0, v___x_596_);
lean_ctor_set(v___x_599_, 1, v___x_598_);
v___x_600_ = lean_obj_once(&l_Lean_Meta_unfoldTarget___lam__0___closed__3, &l_Lean_Meta_unfoldTarget___lam__0___closed__3_once, _init_l_Lean_Meta_unfoldTarget___lam__0___closed__3);
v___x_601_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_601_, 0, v___x_599_);
lean_ctor_set(v___x_601_, 1, v___x_600_);
v___x_602_ = l_Lean_indentExpr(v___y_573_);
v___x_603_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_603_, 0, v___x_601_);
lean_ctor_set(v___x_603_, 1, v___x_602_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_unfoldTarget_spec__1___redArg(v___x_603_, v___y_568_, v___y_569_, v___y_570_, v___y_571_);
v___y_604_ = _res.v0;
v___y_605_ = _res.v1;
}
v_tag_606_ = 1;
struct lean_results_1 _res = {v___y_604_, v_tag_606_};
return _res;
}
v___jp_579_:
{
uint8_t v___x_584_; lean_object* v___y_585_; uint8_t v___y_586_; 
v___x_584_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_applySimpResultToLocalDecl(v_mvarId_567_, v_fvarId_565_, v___y_577_, v___x_584_, v___y_580_, v___y_581_, v___y_582_, v___y_583_);
v___y_585_ = _res.v0;
v___y_586_ = _res.v1;
}
if (v___y_586_ == 0)
{
if (lean_obj_tag(v___y_585_) == 1)
{
lean_object* v_val_587_; lean_object* v_snd_588_; uint8_t v_tag_589_; 
v_val_587_ = lean_ctor_get(v___y_585_, 0);
lean_inc(v_val_587_);
lean_dec_ref_known(v___y_585_, 1);
v_snd_588_ = lean_ctor_get(v_val_587_, 1);
lean_inc(v_snd_588_);
lean_dec(v_val_587_);
v_tag_589_ = 0;
struct lean_results_1 _res = {v_snd_588_, v_tag_589_};
return _res;
}
else
{
lean_object* v___x_590_; 
lean_dec(v___y_585_);
v___x_590_ = lean_obj_once(&l_Lean_Meta_unfoldLocalDecl___lam__0___closed__3, &l_Lean_Meta_unfoldLocalDecl___lam__0___closed__3_once, _init_l_Lean_Meta_unfoldLocalDecl___lam__0___closed__3);
return l_panic___at___00Lean_Meta_unfoldLocalDecl_spec__0(v___x_590_, v___y_580_, v___y_581_, v___y_582_, v___y_583_);
}
}
else
{
uint8_t v_tag_593_; 
v_tag_593_ = 1;
struct lean_results_1 _res = {v___y_585_, v_tag_593_};
return _res;
}
}
}
else
{
uint8_t v_tag_607_; 
lean_dec(v___y_573_);
lean_dec(v_mvarId_567_);
lean_dec(v_declName_566_);
lean_dec(v_fvarId_565_);
v_tag_607_ = 1;
struct lean_results_1 _res = {v___y_577_, v_tag_607_};
return _res;
}
}
else
{
uint8_t v_tag_608_; 
lean_dec(v_mvarId_567_);
lean_dec(v_declName_566_);
lean_dec(v_fvarId_565_);
v_tag_608_ = 1;
struct lean_results_1 _res = {v___y_573_, v_tag_608_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldLocalDecl___lam__0___boxed(lean_object* v_fvarId_609_, lean_object* v_declName_610_, lean_object* v_mvarId_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_){
_start:
{
lean_object* v_res_617_; 
{
struct lean_results_1 _res = l_Lean_Meta_unfoldLocalDecl___lam__0(v_fvarId_609_, v_declName_610_, v_mvarId_611_, v___y_612_, v___y_613_, v___y_614_, v___y_615_);
v_res_617_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_617_, 0, _res.v0);
}
lean_dec(v___y_615_);
lean_dec_ref(v___y_614_);
lean_dec(v___y_613_);
lean_dec_ref(v___y_612_);
return v_res_617_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfoldLocalDecl(lean_object* v_mvarId_618_, lean_object* v_fvarId_619_, lean_object* v_declName_620_, lean_object* v_a_621_, lean_object* v_a_622_, lean_object* v_a_623_, lean_object* v_a_624_){
_start:
{
lean_object* v___f_626_; 
lean_inc(v_mvarId_618_);
v___f_626_ = lean_alloc_closure((void*)(l_Lean_Meta_unfoldLocalDecl___lam__0___boxed), 8, 3);
lean_closure_set(v___f_626_, 0, v_fvarId_619_);
lean_closure_set(v___f_626_, 1, v_declName_620_);
lean_closure_set(v___f_626_, 2, v_mvarId_618_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_unfoldTarget_spec__2___redArg(v_mvarId_618_, v___f_626_, v_a_621_, v_a_622_, v_a_623_, v_a_624_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldLocalDecl___boxed(lean_object* v_mvarId_629_, lean_object* v_fvarId_630_, lean_object* v_declName_631_, lean_object* v_a_632_, lean_object* v_a_633_, lean_object* v_a_634_, lean_object* v_a_635_, lean_object* v_a_636_){
_start:
{
lean_object* v_res_637_; 
{
struct lean_results_1 _res = l_Lean_Meta_unfoldLocalDecl(v_mvarId_629_, v_fvarId_630_, v_declName_631_, v_a_632_, v_a_633_, v_a_634_, v_a_635_);
v_res_637_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_637_, 0, _res.v0);
}
lean_dec(v_a_635_);
lean_dec_ref(v_a_634_);
lean_dec(v_a_633_);
lean_dec_ref(v_a_632_);
return v_res_637_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_zetaDeltaTarget___lam__0(lean_object* v_mvarId_638_, lean_object* v_declFVarId_639_, lean_object* v___y_640_, lean_object* v___y_641_, lean_object* v___y_642_, lean_object* v___y_643_){
_start:
{
lean_object* v___y_645_; uint8_t v___y_646_; 
lean_inc(v_mvarId_638_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_638_, v___y_640_, v___y_641_, v___y_642_, v___y_643_);
v___y_645_ = _res.v0;
v___y_646_ = _res.v1;
}
if (v___y_646_ == 0)
{
lean_object* v___y_647_; uint8_t v___y_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___y_652_; uint8_t v___y_653_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_unfoldTarget_spec__0___redArg(v___y_645_, v___y_641_);
v___y_647_ = _res.v0;
v___y_648_ = _res.v1;
}
v___x_649_ = lean_unsigned_to_nat(1u);
v___x_650_ = lean_mk_empty_array_with_capacity(v___x_649_);
lean_inc(v_declFVarId_639_);
v___x_651_ = lean_array_push(v___x_650_, v_declFVarId_639_);
lean_inc(v___y_647_);
{
struct lean_results_1 _res = l_Lean_Meta_zetaDeltaFVars(v___y_647_, v___x_651_, v___y_640_, v___y_641_, v___y_642_, v___y_643_);
v___y_652_ = _res.v0;
v___y_653_ = _res.v1;
}
if (v___y_653_ == 0)
{
uint8_t v___x_654_; 
v___x_654_ = lean_expr_eqv(v___y_652_, v___y_647_);
if (v___x_654_ == 0)
{
lean_dec(v___y_647_);
lean_dec(v_declFVarId_639_);
return l_Lean_MVarId_replaceTargetDefEq(v_mvarId_638_, v___y_652_, v___y_640_, v___y_641_, v___y_642_, v___y_643_);
}
else
{
lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___y_665_; uint8_t v___y_666_; uint8_t v_tag_667_; 
lean_dec(v___y_652_);
lean_dec(v_mvarId_638_);
v___x_657_ = lean_obj_once(&l_Lean_Meta_unfoldTarget___lam__0___closed__1, &l_Lean_Meta_unfoldTarget___lam__0___closed__1_once, _init_l_Lean_Meta_unfoldTarget___lam__0___closed__1);
v___x_658_ = l_Lean_Expr_fvar___override(v_declFVarId_639_);
v___x_659_ = l_Lean_MessageData_ofExpr(v___x_658_);
v___x_660_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_660_, 0, v___x_657_);
lean_ctor_set(v___x_660_, 1, v___x_659_);
v___x_661_ = lean_obj_once(&l_Lean_Meta_unfoldTarget___lam__0___closed__3, &l_Lean_Meta_unfoldTarget___lam__0___closed__3_once, _init_l_Lean_Meta_unfoldTarget___lam__0___closed__3);
v___x_662_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_662_, 0, v___x_660_);
lean_ctor_set(v___x_662_, 1, v___x_661_);
v___x_663_ = l_Lean_indentExpr(v___y_647_);
v___x_664_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_664_, 0, v___x_662_);
lean_ctor_set(v___x_664_, 1, v___x_663_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_unfoldTarget_spec__1___redArg(v___x_664_, v___y_640_, v___y_641_, v___y_642_, v___y_643_);
v___y_665_ = _res.v0;
v___y_666_ = _res.v1;
}
v_tag_667_ = 1;
struct lean_results_1 _res = {v___y_665_, v_tag_667_};
return _res;
}
}
else
{
uint8_t v_tag_668_; 
lean_dec(v___y_647_);
lean_dec(v_declFVarId_639_);
lean_dec(v_mvarId_638_);
v_tag_668_ = 1;
struct lean_results_1 _res = {v___y_652_, v_tag_668_};
return _res;
}
}
else
{
uint8_t v_tag_669_; 
lean_dec(v_declFVarId_639_);
lean_dec(v_mvarId_638_);
v_tag_669_ = 1;
struct lean_results_1 _res = {v___y_645_, v_tag_669_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaDeltaTarget___lam__0___boxed(lean_object* v_mvarId_670_, lean_object* v_declFVarId_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_){
_start:
{
lean_object* v_res_677_; 
{
struct lean_results_1 _res = l_Lean_Meta_zetaDeltaTarget___lam__0(v_mvarId_670_, v_declFVarId_671_, v___y_672_, v___y_673_, v___y_674_, v___y_675_);
v_res_677_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_677_, 0, _res.v0);
}
lean_dec(v___y_675_);
lean_dec_ref(v___y_674_);
lean_dec(v___y_673_);
lean_dec_ref(v___y_672_);
return v_res_677_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_zetaDeltaTarget(lean_object* v_mvarId_678_, lean_object* v_declFVarId_679_, lean_object* v_a_680_, lean_object* v_a_681_, lean_object* v_a_682_, lean_object* v_a_683_){
_start:
{
lean_object* v___f_685_; 
lean_inc(v_mvarId_678_);
v___f_685_ = lean_alloc_closure((void*)(l_Lean_Meta_zetaDeltaTarget___lam__0___boxed), 7, 2);
lean_closure_set(v___f_685_, 0, v_mvarId_678_);
lean_closure_set(v___f_685_, 1, v_declFVarId_679_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_unfoldTarget_spec__2___redArg(v_mvarId_678_, v___f_685_, v_a_680_, v_a_681_, v_a_682_, v_a_683_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaDeltaTarget___boxed(lean_object* v_mvarId_688_, lean_object* v_declFVarId_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_, lean_object* v_a_693_, lean_object* v_a_694_){
_start:
{
lean_object* v_res_695_; 
{
struct lean_results_1 _res = l_Lean_Meta_zetaDeltaTarget(v_mvarId_688_, v_declFVarId_689_, v_a_690_, v_a_691_, v_a_692_, v_a_693_);
v_res_695_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_695_, 0, _res.v0);
}
lean_dec(v_a_693_);
lean_dec_ref(v_a_692_);
lean_dec(v_a_691_);
lean_dec_ref(v_a_690_);
return v_res_695_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_zetaDeltaLocalDecl___lam__0(lean_object* v_fvarId_696_, lean_object* v_declFVarId_697_, lean_object* v_mvarId_698_, lean_object* v___y_699_, lean_object* v___y_700_, lean_object* v___y_701_, lean_object* v___y_702_){
_start:
{
lean_object* v___y_704_; uint8_t v___y_705_; 
lean_inc(v_fvarId_696_);
{
struct lean_results_1 _res = l_Lean_FVarId_getType___redArg(v_fvarId_696_, v___y_699_, v___y_701_, v___y_702_);
v___y_704_ = _res.v0;
v___y_705_ = _res.v1;
}
if (v___y_705_ == 0)
{
lean_object* v___y_706_; uint8_t v___y_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___y_711_; uint8_t v___y_712_; 
lean_inc(v___y_704_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_unfoldTarget_spec__0___redArg(v___y_704_, v___y_700_);
v___y_706_ = _res.v0;
v___y_707_ = _res.v1;
}
v___x_708_ = lean_unsigned_to_nat(1u);
v___x_709_ = lean_mk_empty_array_with_capacity(v___x_708_);
v___x_710_ = lean_array_push(v___x_709_, v_declFVarId_697_);
{
struct lean_results_1 _res = l_Lean_Meta_zetaDeltaFVars(v___y_706_, v___x_710_, v___y_699_, v___y_700_, v___y_701_, v___y_702_);
v___y_711_ = _res.v0;
v___y_712_ = _res.v1;
}
if (v___y_712_ == 0)
{
uint8_t v___x_713_; 
v___x_713_ = lean_expr_eqv(v___y_711_, v___y_704_);
if (v___x_713_ == 0)
{
lean_dec(v___y_704_);
return l_Lean_MVarId_replaceLocalDeclDefEq(v_mvarId_698_, v_fvarId_696_, v___y_711_, v___y_699_, v___y_700_, v___y_701_, v___y_702_);
}
else
{
lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___y_724_; uint8_t v___y_725_; uint8_t v_tag_726_; 
lean_dec(v___y_711_);
lean_dec(v_mvarId_698_);
v___x_716_ = lean_obj_once(&l_Lean_Meta_unfoldTarget___lam__0___closed__1, &l_Lean_Meta_unfoldTarget___lam__0___closed__1_once, _init_l_Lean_Meta_unfoldTarget___lam__0___closed__1);
v___x_717_ = l_Lean_Expr_fvar___override(v_fvarId_696_);
v___x_718_ = l_Lean_MessageData_ofExpr(v___x_717_);
v___x_719_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_719_, 0, v___x_716_);
lean_ctor_set(v___x_719_, 1, v___x_718_);
v___x_720_ = lean_obj_once(&l_Lean_Meta_unfoldTarget___lam__0___closed__3, &l_Lean_Meta_unfoldTarget___lam__0___closed__3_once, _init_l_Lean_Meta_unfoldTarget___lam__0___closed__3);
v___x_721_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_721_, 0, v___x_719_);
lean_ctor_set(v___x_721_, 1, v___x_720_);
v___x_722_ = l_Lean_indentExpr(v___y_704_);
v___x_723_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_723_, 0, v___x_721_);
lean_ctor_set(v___x_723_, 1, v___x_722_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_unfoldTarget_spec__1___redArg(v___x_723_, v___y_699_, v___y_700_, v___y_701_, v___y_702_);
v___y_724_ = _res.v0;
v___y_725_ = _res.v1;
}
v_tag_726_ = 1;
struct lean_results_1 _res = {v___y_724_, v_tag_726_};
return _res;
}
}
else
{
uint8_t v_tag_727_; 
lean_dec(v___y_704_);
lean_dec(v_mvarId_698_);
lean_dec(v_fvarId_696_);
v_tag_727_ = 1;
struct lean_results_1 _res = {v___y_711_, v_tag_727_};
return _res;
}
}
else
{
uint8_t v_tag_728_; 
lean_dec(v_mvarId_698_);
lean_dec(v_declFVarId_697_);
lean_dec(v_fvarId_696_);
v_tag_728_ = 1;
struct lean_results_1 _res = {v___y_704_, v_tag_728_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaDeltaLocalDecl___lam__0___boxed(lean_object* v_fvarId_729_, lean_object* v_declFVarId_730_, lean_object* v_mvarId_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_){
_start:
{
lean_object* v_res_737_; 
{
struct lean_results_1 _res = l_Lean_Meta_zetaDeltaLocalDecl___lam__0(v_fvarId_729_, v_declFVarId_730_, v_mvarId_731_, v___y_732_, v___y_733_, v___y_734_, v___y_735_);
v_res_737_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_737_, 0, _res.v0);
}
lean_dec(v___y_735_);
lean_dec_ref(v___y_734_);
lean_dec(v___y_733_);
lean_dec_ref(v___y_732_);
return v_res_737_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_zetaDeltaLocalDecl(lean_object* v_mvarId_738_, lean_object* v_fvarId_739_, lean_object* v_declFVarId_740_, lean_object* v_a_741_, lean_object* v_a_742_, lean_object* v_a_743_, lean_object* v_a_744_){
_start:
{
lean_object* v___f_746_; 
lean_inc(v_mvarId_738_);
v___f_746_ = lean_alloc_closure((void*)(l_Lean_Meta_zetaDeltaLocalDecl___lam__0___boxed), 8, 3);
lean_closure_set(v___f_746_, 0, v_fvarId_739_);
lean_closure_set(v___f_746_, 1, v_declFVarId_740_);
lean_closure_set(v___f_746_, 2, v_mvarId_738_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_unfoldTarget_spec__2___redArg(v_mvarId_738_, v___f_746_, v_a_741_, v_a_742_, v_a_743_, v_a_744_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaDeltaLocalDecl___boxed(lean_object* v_mvarId_749_, lean_object* v_fvarId_750_, lean_object* v_declFVarId_751_, lean_object* v_a_752_, lean_object* v_a_753_, lean_object* v_a_754_, lean_object* v_a_755_, lean_object* v_a_756_){
_start:
{
lean_object* v_res_757_; 
{
struct lean_results_1 _res = l_Lean_Meta_zetaDeltaLocalDecl(v_mvarId_749_, v_fvarId_750_, v_declFVarId_751_, v_a_752_, v_a_753_, v_a_754_, v_a_755_);
v_res_757_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_757_, 0, _res.v0);
}
lean_dec(v_a_755_);
lean_dec_ref(v_a_754_);
lean_dec(v_a_753_);
lean_dec_ref(v_a_752_);
return v_res_757_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Delta(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Main(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_WHNF(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Unfold(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Delta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Unfold(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Delta(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Simp_Main(uint8_t builtin);
lean_object* initialize_Lean_Meta_WHNF(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Unfold(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Delta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Simp_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Unfold(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Unfold(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Unfold(builtin);
}
#ifdef __cplusplus
}
#endif
