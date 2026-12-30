// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Lookahead
// Imports: public import Lean.Meta.Tactic.Grind.Types import Lean.Meta.Tactic.Grind.Split import Lean.Meta.Tactic.Grind.EMatchAction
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
struct lean_results_1 l_Lean_Meta_Grind_Action_orElse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getFalseExpr___redArg(lean_object*);
lean_object* l_Lean_mkNot(lean_object*);
struct lean_results_1 l_Lean_mkArrow(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Action_instantiate___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Action_splitNext___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Solvers_mkAction();
struct lean_results_1 l_Lean_Meta_Grind_Action_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Action_assertAll___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Action_andThen(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Action_intros___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Action_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isInconsistent___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_checkSplitStatus(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_SplitInfo_getExpr(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_pushEqTrue___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_process_to_do(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_updateLastTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getConfig___redArg(lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_maxIterations;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Action_splitNext___boxed, .m_arity = 15, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Action_assertAll___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__3___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__3___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Action_instantiate___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__0___boxed, .m_arity = 14, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___closed__0_value)} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withoutModifyingMCtx___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withoutModifyingMCtx___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withoutModifyingMCtx___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withoutModifyingMCtx___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withoutModifyingMCtx___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withoutModifyingMCtx___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__2___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__2___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__2___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "of_lookahead"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__2_value),LEAN_SCALAR_PTR_LITERAL(214, 178, 46, 74, 114, 9, 243, 105)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__4;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "lookahead"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__6_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "assert"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__5_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__6_value),LEAN_SCALAR_PTR_LITERAL(12, 254, 220, 45, 238, 117, 220, 189)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__8_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__7_value),LEAN_SCALAR_PTR_LITERAL(194, 159, 125, 127, 17, 128, 107, 57)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__8_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__9_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__9_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__10_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__11;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "try"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__12_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__5_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__13_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__6_value),LEAN_SCALAR_PTR_LITERAL(12, 254, 220, 45, 238, 117, 220, 189)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__13_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__12_value),LEAN_SCALAR_PTR_LITERAL(132, 37, 244, 19, 72, 39, 101, 115)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__13_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__14;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_lookahead_spec__0___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_lookahead_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_lookahead(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_lookahead___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_lookahead_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_lookahead_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_maxIterations(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = lean_unsigned_to_nat(10000u);
return v___x_1_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__0(lean_object* v___f_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_, lean_object* v___y_10_, lean_object* v___y_11_, lean_object* v___y_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_){
_start:
{
lean_object* v___x_20_; 
v___x_20_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__0___closed__0));
return l_Lean_Meta_Grind_Action_orElse(v___x_20_, v___f_6_, v___y_7_, v___y_8_, v___y_9_, v___y_10_, v___y_11_, v___y_12_, v___y_13_, v___y_14_, v___y_15_, v___y_16_, v___y_17_, v___y_18_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__0___boxed(lean_object* v___f_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_){
_start:
{
lean_object* v_res_37_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__0(v___f_23_, v___y_24_, v___y_25_, v___y_26_, v___y_27_, v___y_28_, v___y_29_, v___y_30_, v___y_31_, v___y_32_, v___y_33_, v___y_34_, v___y_35_);
v_res_37_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_37_, 0, _res.v0);
}
lean_dec(v___y_35_);
lean_dec_ref(v___y_34_);
lean_dec(v___y_33_);
lean_dec_ref(v___y_32_);
lean_dec(v___y_31_);
lean_dec_ref(v___y_30_);
lean_dec(v___y_29_);
lean_dec_ref(v___y_28_);
lean_dec(v___y_27_);
return v_res_37_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__1(lean_object* v_a_38_, lean_object* v___f_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_){
_start:
{
return l_Lean_Meta_Grind_Action_orElse(v_a_38_, v___f_39_, v___y_40_, v___y_41_, v___y_42_, v___y_43_, v___y_44_, v___y_45_, v___y_46_, v___y_47_, v___y_48_, v___y_49_, v___y_50_, v___y_51_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__1___boxed(lean_object* v_a_55_, lean_object* v___f_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_){
_start:
{
lean_object* v_res_70_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__1(v_a_55_, v___f_56_, v___y_57_, v___y_58_, v___y_59_, v___y_60_, v___y_61_, v___y_62_, v___y_63_, v___y_64_, v___y_65_, v___y_66_, v___y_67_, v___y_68_);
v_res_70_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_70_, 0, _res.v0);
}
lean_dec(v___y_68_);
lean_dec_ref(v___y_67_);
lean_dec(v___y_66_);
lean_dec_ref(v___y_65_);
lean_dec(v___y_64_);
lean_dec_ref(v___y_63_);
lean_dec(v___y_62_);
lean_dec_ref(v___y_61_);
lean_dec(v___y_60_);
return v_res_70_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__2(lean_object* v___f_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_, lean_object* v___y_82_, lean_object* v___y_83_){
_start:
{
lean_object* v___x_85_; 
v___x_85_ = lean_unsigned_to_nat(10000u);
return l_Lean_Meta_Grind_Action_loop___redArg(v___x_85_, v___f_71_, v___y_72_, v___y_74_, v___y_75_, v___y_76_, v___y_77_, v___y_78_, v___y_79_, v___y_80_, v___y_81_, v___y_82_, v___y_83_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__2___boxed(lean_object* v___f_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_){
_start:
{
lean_object* v_res_102_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__2(v___f_88_, v___y_89_, v___y_90_, v___y_91_, v___y_92_, v___y_93_, v___y_94_, v___y_95_, v___y_96_, v___y_97_, v___y_98_, v___y_99_, v___y_100_);
v_res_102_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_102_, 0, _res.v0);
}
lean_dec(v___y_100_);
lean_dec_ref(v___y_99_);
lean_dec(v___y_98_);
lean_dec_ref(v___y_97_);
lean_dec(v___y_96_);
lean_dec_ref(v___y_95_);
lean_dec(v___y_94_);
lean_dec_ref(v___y_93_);
lean_dec(v___y_92_);
lean_dec_ref(v___y_90_);
return v_res_102_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__3(lean_object* v___f_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_){
_start:
{
lean_object* v___x_118_; 
v___x_118_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__3___closed__0));
return l_Lean_Meta_Grind_Action_andThen(v___x_118_, v___f_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_, v___y_110_, v___y_111_, v___y_112_, v___y_113_, v___y_114_, v___y_115_, v___y_116_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__3___boxed(lean_object* v___f_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_){
_start:
{
lean_object* v_res_135_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__3(v___f_121_, v___y_122_, v___y_123_, v___y_124_, v___y_125_, v___y_126_, v___y_127_, v___y_128_, v___y_129_, v___y_130_, v___y_131_, v___y_132_, v___y_133_);
v_res_135_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_135_, 0, _res.v0);
}
lean_dec(v___y_133_);
lean_dec_ref(v___y_132_);
lean_dec(v___y_131_);
lean_dec_ref(v___y_130_);
lean_dec(v___y_129_);
lean_dec_ref(v___y_128_);
lean_dec(v___y_127_);
lean_dec_ref(v___y_126_);
lean_dec(v___y_125_);
return v_res_135_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__4(lean_object* v___x_136_, lean_object* v___f_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_, lean_object* v___y_149_){
_start:
{
return l_Lean_Meta_Grind_Action_andThen(v___x_136_, v___f_137_, v___y_138_, v___y_139_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_, v___y_145_, v___y_146_, v___y_147_, v___y_148_, v___y_149_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__4___boxed(lean_object* v___x_153_, lean_object* v___f_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_){
_start:
{
lean_object* v_res_168_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__4(v___x_153_, v___f_154_, v___y_155_, v___y_156_, v___y_157_, v___y_158_, v___y_159_, v___y_160_, v___y_161_, v___y_162_, v___y_163_, v___y_164_, v___y_165_, v___y_166_);
v_res_168_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_168_, 0, _res.v0);
}
lean_dec(v___y_166_);
lean_dec_ref(v___y_165_);
lean_dec(v___y_164_);
lean_dec_ref(v___y_163_);
lean_dec(v___y_162_);
lean_dec_ref(v___y_161_);
lean_dec(v___y_160_);
lean_dec_ref(v___y_159_);
lean_dec(v___y_158_);
return v_res_168_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve(lean_object* v_goal_172_, lean_object* v_generation_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_, lean_object* v_a_181_, lean_object* v_a_182_){
_start:
{
lean_object* v_ref_184_; lean_object* v___f_185_; lean_object* v___y_186_; uint8_t v___y_187_; 
v_ref_184_ = lean_ctor_get(v_a_181_, 2);
v___f_185_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___closed__1));
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Solvers_mkAction();
v___y_186_ = _res.v0;
v___y_187_ = _res.v1;
}
if (v___y_187_ == 0)
{
lean_object* v___f_188_; lean_object* v___f_189_; lean_object* v___f_190_; lean_object* v___x_191_; lean_object* v___f_192_; lean_object* v___y_193_; uint8_t v___y_194_; 
v___f_188_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__1___boxed), 15, 2);
lean_closure_set(v___f_188_, 0, v___y_186_);
lean_closure_set(v___f_188_, 1, v___f_185_);
v___f_189_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__2___boxed), 14, 1);
lean_closure_set(v___f_189_, 0, v___f_188_);
v___f_190_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__3___boxed), 14, 1);
lean_closure_set(v___f_190_, 0, v___f_189_);
v___x_191_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Action_intros___boxed), 14, 1);
lean_closure_set(v___x_191_, 0, v_generation_173_);
v___f_192_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___lam__4___boxed), 15, 2);
lean_closure_set(v___f_192_, 0, v___x_191_);
lean_closure_set(v___f_192_, 1, v___f_190_);
lean_inc_ref(v_goal_172_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_run(v_goal_172_, v___f_192_, v_a_174_, v_a_175_, v_a_176_, v_a_177_, v_a_178_, v_a_179_, v_a_180_, v_a_181_, v_a_182_);
v___y_193_ = _res.v0;
v___y_194_ = _res.v1;
}
if (v___y_194_ == 0)
{
if (lean_obj_tag(v___y_193_) == 0)
{
lean_object* v___x_195_; uint8_t v_tag_196_; 
lean_dec_ref_known(v___y_193_, 1);
lean_dec_ref(v_goal_172_);
v___x_195_ = lean_box(0);
v_tag_196_ = 0;
struct lean_results_1 _res = {v___x_195_, v_tag_196_};
return _res;
}
else
{
lean_object* v_gs_197_; lean_object* v___x_199_; uint8_t v_isShared_200_; uint8_t v_isSharedCheck_210_; 
v_gs_197_ = lean_ctor_get(v___y_193_, 0);
v_isSharedCheck_210_ = !lean_is_exclusive(v___y_193_);
if (v_isSharedCheck_210_ == 0)
{
v___x_199_ = v___y_193_;
v_isShared_200_ = v_isSharedCheck_210_;
goto v_resetjp_198_;
}
else
{
lean_inc(v_gs_197_);
lean_dec(v___y_193_);
v___x_199_ = lean_box(0);
v_isShared_200_ = v_isSharedCheck_210_;
goto v_resetjp_198_;
}
v_resetjp_198_:
{
if (lean_obj_tag(v_gs_197_) == 1)
{
lean_object* v_head_201_; lean_object* v___x_203_; 
lean_dec_ref(v_goal_172_);
v_head_201_ = lean_ctor_get(v_gs_197_, 0);
lean_inc(v_head_201_);
lean_dec_ref_known(v_gs_197_, 2);
if (v_isShared_200_ == 0)
{
lean_ctor_set(v___x_199_, 0, v_head_201_);
v___x_203_ = v___x_199_;
goto v_reusejp_202_;
}
else
{
lean_object* v_reuseFailAlloc_205_; 
v_reuseFailAlloc_205_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_205_, 0, v_head_201_);
v___x_203_ = v_reuseFailAlloc_205_;
goto v_reusejp_202_;
}
v_reusejp_202_:
{
uint8_t v_tag_204_; 
v_tag_204_ = 0;
struct lean_results_1 _res = {v___x_203_, v_tag_204_};
return _res;
}
}
else
{
lean_object* v___x_207_; 
lean_dec(v_gs_197_);
if (v_isShared_200_ == 0)
{
lean_ctor_set(v___x_199_, 0, v_goal_172_);
v___x_207_ = v___x_199_;
goto v_reusejp_206_;
}
else
{
lean_object* v_reuseFailAlloc_209_; 
v_reuseFailAlloc_209_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_209_, 0, v_goal_172_);
v___x_207_ = v_reuseFailAlloc_209_;
goto v_reusejp_206_;
}
v_reusejp_206_:
{
uint8_t v_tag_208_; 
v_tag_208_ = 0;
struct lean_results_1 _res = {v___x_207_, v_tag_208_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_211_; 
lean_dec_ref(v_goal_172_);
v_tag_211_ = 1;
struct lean_results_1 _res = {v___y_193_, v_tag_211_};
return _res;
}
}
else
{
lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; uint8_t v_tag_216_; 
lean_dec(v_generation_173_);
lean_dec_ref(v_goal_172_);
v___x_212_ = lean_io_error_to_string(v___y_186_);
v___x_213_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_213_, 0, v___x_212_);
v___x_214_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_214_, 0, v___x_213_);
lean_inc(v_ref_184_);
v___x_215_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_215_, 0, v_ref_184_);
lean_ctor_set(v___x_215_, 1, v___x_214_);
v_tag_216_ = 1;
struct lean_results_1 _res = {v___x_215_, v_tag_216_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve___boxed(lean_object* v_goal_217_, lean_object* v_generation_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_, lean_object* v_a_223_, lean_object* v_a_224_, lean_object* v_a_225_, lean_object* v_a_226_, lean_object* v_a_227_, lean_object* v_a_228_){
_start:
{
lean_object* v_res_229_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve(v_goal_217_, v_generation_218_, v_a_219_, v_a_220_, v_a_221_, v_a_222_, v_a_223_, v_a_224_, v_a_225_, v_a_226_, v_a_227_);
v_res_229_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_229_, 0, _res.v0);
}
lean_dec(v_a_227_);
lean_dec_ref(v_a_226_);
lean_dec(v_a_225_);
lean_dec_ref(v_a_224_);
lean_dec(v_a_223_);
lean_dec_ref(v_a_222_);
lean_dec(v_a_221_);
lean_dec_ref(v_a_220_);
lean_dec(v_a_219_);
return v_res_229_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__0___redArg(lean_object* v_e_230_, lean_object* v___y_231_){
_start:
{
uint8_t v___x_233_; 
v___x_233_ = l_Lean_Expr_hasMVar(v_e_230_);
if (v___x_233_ == 0)
{
uint8_t v_tag_234_; 
v_tag_234_ = 0;
struct lean_results_1 _res = {v_e_230_, v_tag_234_};
return _res;
}
else
{
lean_object* v___x_235_; lean_object* v_mctx_236_; lean_object* v___x_237_; lean_object* v_fst_238_; lean_object* v_snd_239_; lean_object* v___x_240_; lean_object* v_cache_241_; lean_object* v_zetaDeltaFVarIds_242_; lean_object* v_postponed_243_; lean_object* v_diag_244_; lean_object* v___x_246_; uint8_t v_isShared_247_; uint8_t v_isSharedCheck_253_; 
v___x_235_ = lean_st_ref_get(v___y_231_);
v_mctx_236_ = lean_ctor_get(v___x_235_, 0);
lean_inc_ref(v_mctx_236_);
lean_dec(v___x_235_);
v___x_237_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_230_, v_mctx_236_);
v_fst_238_ = lean_ctor_get(v___x_237_, 0);
lean_inc(v_fst_238_);
v_snd_239_ = lean_ctor_get(v___x_237_, 1);
lean_inc(v_snd_239_);
lean_dec_ref(v___x_237_);
v___x_240_ = lean_st_ref_take(v___y_231_);
v_cache_241_ = lean_ctor_get(v___x_240_, 1);
v_zetaDeltaFVarIds_242_ = lean_ctor_get(v___x_240_, 2);
v_postponed_243_ = lean_ctor_get(v___x_240_, 3);
v_diag_244_ = lean_ctor_get(v___x_240_, 4);
v_isSharedCheck_253_ = !lean_is_exclusive(v___x_240_);
if (v_isSharedCheck_253_ == 0)
{
lean_object* v_unused_254_; 
v_unused_254_ = lean_ctor_get(v___x_240_, 0);
lean_dec(v_unused_254_);
v___x_246_ = v___x_240_;
v_isShared_247_ = v_isSharedCheck_253_;
goto v_resetjp_245_;
}
else
{
lean_inc(v_diag_244_);
lean_inc(v_postponed_243_);
lean_inc(v_zetaDeltaFVarIds_242_);
lean_inc(v_cache_241_);
lean_dec(v___x_240_);
v___x_246_ = lean_box(0);
v_isShared_247_ = v_isSharedCheck_253_;
goto v_resetjp_245_;
}
v_resetjp_245_:
{
lean_object* v___x_249_; 
if (v_isShared_247_ == 0)
{
lean_ctor_set(v___x_246_, 0, v_snd_239_);
v___x_249_ = v___x_246_;
goto v_reusejp_248_;
}
else
{
lean_object* v_reuseFailAlloc_252_; 
v_reuseFailAlloc_252_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_252_, 0, v_snd_239_);
lean_ctor_set(v_reuseFailAlloc_252_, 1, v_cache_241_);
lean_ctor_set(v_reuseFailAlloc_252_, 2, v_zetaDeltaFVarIds_242_);
lean_ctor_set(v_reuseFailAlloc_252_, 3, v_postponed_243_);
lean_ctor_set(v_reuseFailAlloc_252_, 4, v_diag_244_);
v___x_249_ = v_reuseFailAlloc_252_;
goto v_reusejp_248_;
}
v_reusejp_248_:
{
lean_object* v___x_250_; uint8_t v_tag_251_; 
v___x_250_ = lean_st_ref_put(v___y_231_, v___x_249_);
v_tag_251_ = 0;
struct lean_results_1 _res = {v_fst_238_, v_tag_251_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__0___redArg___boxed(lean_object* v_e_255_, lean_object* v___y_256_, lean_object* v___y_257_){
_start:
{
lean_object* v_res_258_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__0___redArg(v_e_255_, v___y_256_);
v_res_258_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_258_, 0, _res.v0);
}
lean_dec(v___y_256_);
return v_res_258_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__0(lean_object* v_e_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_, lean_object* v___y_267_, lean_object* v___y_268_, lean_object* v___y_269_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__0___redArg(v_e_259_, v___y_267_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__0___boxed(lean_object* v_e_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_, lean_object* v___y_282_, lean_object* v___y_283_, lean_object* v___y_284_){
_start:
{
lean_object* v_res_285_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__0(v_e_273_, v___y_274_, v___y_275_, v___y_276_, v___y_277_, v___y_278_, v___y_279_, v___y_280_, v___y_281_, v___y_282_, v___y_283_);
v_res_285_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_285_, 0, _res.v0);
}
lean_dec(v___y_283_);
lean_dec_ref(v___y_282_);
lean_dec(v___y_281_);
lean_dec_ref(v___y_280_);
lean_dec(v___y_279_);
lean_dec_ref(v___y_278_);
lean_dec(v___y_277_);
lean_dec_ref(v___y_276_);
lean_dec(v___y_275_);
lean_dec(v___y_274_);
return v_res_285_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withoutModifyingMCtx___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__1___redArg___lam__0(lean_object* v___y_286_, lean_object* v_mctx_287_, lean_object* v_cache_288_, lean_object* v_a_x3f_289_){
_start:
{
lean_object* v___x_291_; lean_object* v_zetaDeltaFVarIds_292_; lean_object* v_postponed_293_; lean_object* v_diag_294_; lean_object* v___x_296_; uint8_t v_isShared_297_; uint8_t v_isSharedCheck_304_; 
v___x_291_ = lean_st_ref_take(v___y_286_);
v_zetaDeltaFVarIds_292_ = lean_ctor_get(v___x_291_, 2);
v_postponed_293_ = lean_ctor_get(v___x_291_, 3);
v_diag_294_ = lean_ctor_get(v___x_291_, 4);
v_isSharedCheck_304_ = !lean_is_exclusive(v___x_291_);
if (v_isSharedCheck_304_ == 0)
{
lean_object* v_unused_305_; lean_object* v_unused_306_; 
v_unused_305_ = lean_ctor_get(v___x_291_, 1);
lean_dec(v_unused_305_);
v_unused_306_ = lean_ctor_get(v___x_291_, 0);
lean_dec(v_unused_306_);
v___x_296_ = v___x_291_;
v_isShared_297_ = v_isSharedCheck_304_;
goto v_resetjp_295_;
}
else
{
lean_inc(v_diag_294_);
lean_inc(v_postponed_293_);
lean_inc(v_zetaDeltaFVarIds_292_);
lean_dec(v___x_291_);
v___x_296_ = lean_box(0);
v_isShared_297_ = v_isSharedCheck_304_;
goto v_resetjp_295_;
}
v_resetjp_295_:
{
lean_object* v___x_298_; lean_object* v___x_300_; 
v___x_298_ = lean_box(0);
if (v_isShared_297_ == 0)
{
lean_ctor_set(v___x_296_, 1, v_cache_288_);
lean_ctor_set(v___x_296_, 0, v_mctx_287_);
v___x_300_ = v___x_296_;
goto v_reusejp_299_;
}
else
{
lean_object* v_reuseFailAlloc_303_; 
v_reuseFailAlloc_303_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_303_, 0, v_mctx_287_);
lean_ctor_set(v_reuseFailAlloc_303_, 1, v_cache_288_);
lean_ctor_set(v_reuseFailAlloc_303_, 2, v_zetaDeltaFVarIds_292_);
lean_ctor_set(v_reuseFailAlloc_303_, 3, v_postponed_293_);
lean_ctor_set(v_reuseFailAlloc_303_, 4, v_diag_294_);
v___x_300_ = v_reuseFailAlloc_303_;
goto v_reusejp_299_;
}
v_reusejp_299_:
{
lean_object* v___x_301_; uint8_t v_tag_302_; 
v___x_301_ = lean_st_ref_put(v___y_286_, v___x_300_);
v_tag_302_ = 0;
struct lean_results_1 _res = {v___x_298_, v_tag_302_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withoutModifyingMCtx___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__1___redArg___lam__0___boxed(lean_object* v___y_307_, lean_object* v_mctx_308_, lean_object* v_cache_309_, lean_object* v_a_x3f_310_, lean_object* v___y_311_){
_start:
{
lean_object* v_res_312_; 
{
struct lean_results_1 _res = l_Lean_Meta_withoutModifyingMCtx___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__1___redArg___lam__0(v___y_307_, v_mctx_308_, v_cache_309_, v_a_x3f_310_);
v_res_312_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_312_, 0, _res.v0);
}
lean_dec(v_a_x3f_310_);
lean_dec(v___y_307_);
return v_res_312_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withoutModifyingMCtx___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__1___redArg(lean_object* v_x_313_, lean_object* v___y_314_, lean_object* v___y_315_, lean_object* v___y_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_){
_start:
{
lean_object* v___x_325_; lean_object* v_mctx_326_; lean_object* v___x_327_; lean_object* v_cache_328_; lean_object* v___x_329_; 
v___x_325_ = lean_st_ref_get(v___y_321_);
v_mctx_326_ = lean_ctor_get(v___x_325_, 0);
lean_inc_ref(v_mctx_326_);
lean_dec(v___x_325_);
v___x_327_ = lean_st_ref_get(v___y_321_);
v_cache_328_ = lean_ctor_get(v___x_327_, 1);
lean_inc_ref(v_cache_328_);
lean_dec(v___x_327_);
lean_inc(v___y_323_);
lean_inc_ref(v___y_322_);
lean_inc(v___y_321_);
lean_inc_ref(v___y_320_);
lean_inc(v___y_319_);
lean_inc_ref(v___y_318_);
lean_inc(v___y_317_);
lean_inc_ref(v___y_316_);
lean_inc(v___y_315_);
lean_inc(v___y_314_);
v___x_329_ = lean_apply_11(v_x_313_, v___y_314_, v___y_315_, v___y_316_, v___y_317_, v___y_318_, v___y_319_, v___y_320_, v___y_321_, v___y_322_, v___y_323_, lean_box(0));
if (lean_ptr_tag(v___x_329_) == 0)
{
lean_object* v_a_330_; lean_object* v___x_332_; uint8_t v_isShared_333_; uint8_t v_isSharedCheck_340_; 
v_a_330_ = lean_ctor_get(v___x_329_, 0);
v_isSharedCheck_340_ = !lean_is_exclusive(v___x_329_);
if (v_isSharedCheck_340_ == 0)
{
v___x_332_ = v___x_329_;
v_isShared_333_ = v_isSharedCheck_340_;
goto v_resetjp_331_;
}
else
{
lean_inc(v_a_330_);
lean_dec(v___x_329_);
v___x_332_ = lean_box(0);
v_isShared_333_ = v_isSharedCheck_340_;
goto v_resetjp_331_;
}
v_resetjp_331_:
{
lean_object* v___x_335_; 
lean_inc(v_a_330_);
if (v_isShared_333_ == 0)
{
lean_ctor_set_tag(v___x_332_, 1);
v___x_335_ = v___x_332_;
goto v_reusejp_334_;
}
else
{
lean_object* v_reuseFailAlloc_339_; 
v_reuseFailAlloc_339_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_339_, 0, v_a_330_);
v___x_335_ = v_reuseFailAlloc_339_;
goto v_reusejp_334_;
}
v_reusejp_334_:
{
lean_object* v___y_336_; uint8_t v___y_337_; uint8_t v_tag_338_; 
{
struct lean_results_1 _res = l_Lean_Meta_withoutModifyingMCtx___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__1___redArg___lam__0(v___y_321_, v_mctx_326_, v_cache_328_, v___x_335_);
v___y_336_ = _res.v0;
v___y_337_ = _res.v1;
}
lean_dec_ref(v___x_335_);
lean_dec(v___y_336_);
v_tag_338_ = 0;
struct lean_results_1 _res = {v_a_330_, v_tag_338_};
return _res;
}
}
}
else
{
lean_object* v_a_341_; lean_object* v___x_342_; lean_object* v___y_343_; uint8_t v___y_344_; uint8_t v_tag_345_; 
v_a_341_ = lean_ctor_get(v___x_329_, 0);
lean_inc(v_a_341_);
lean_dec_ref_known(v___x_329_, 1);
v___x_342_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_withoutModifyingMCtx___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__1___redArg___lam__0(v___y_321_, v_mctx_326_, v_cache_328_, v___x_342_);
v___y_343_ = _res.v0;
v___y_344_ = _res.v1;
}
lean_dec(v___y_343_);
v_tag_345_ = 1;
struct lean_results_1 _res = {v_a_341_, v_tag_345_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withoutModifyingMCtx___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__1___redArg___boxed(lean_object* v_x_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_, lean_object* v___y_356_, lean_object* v___y_357_){
_start:
{
lean_object* v_res_358_; 
{
struct lean_results_1 _res = l_Lean_Meta_withoutModifyingMCtx___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__1___redArg(v_x_346_, v___y_347_, v___y_348_, v___y_349_, v___y_350_, v___y_351_, v___y_352_, v___y_353_, v___y_354_, v___y_355_, v___y_356_);
v_res_358_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_358_, 0, _res.v0);
}
lean_dec(v___y_356_);
lean_dec_ref(v___y_355_);
lean_dec(v___y_354_);
lean_dec_ref(v___y_353_);
lean_dec(v___y_352_);
lean_dec_ref(v___y_351_);
lean_dec(v___y_350_);
lean_dec_ref(v___y_349_);
lean_dec(v___y_348_);
lean_dec(v___y_347_);
return v_res_358_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withoutModifyingMCtx___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__1(lean_object* v_00_u03b1_359_, lean_object* v_x_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_){
_start:
{
return l_Lean_Meta_withoutModifyingMCtx___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__1___redArg(v_x_360_, v___y_361_, v___y_362_, v___y_363_, v___y_364_, v___y_365_, v___y_366_, v___y_367_, v___y_368_, v___y_369_, v___y_370_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withoutModifyingMCtx___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__1___boxed(lean_object* v_00_u03b1_374_, lean_object* v_x_375_, lean_object* v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_){
_start:
{
lean_object* v_res_387_; 
{
struct lean_results_1 _res = l_Lean_Meta_withoutModifyingMCtx___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__1(v_00_u03b1_374_, v_x_375_, v___y_376_, v___y_377_, v___y_378_, v___y_379_, v___y_380_, v___y_381_, v___y_382_, v___y_383_, v___y_384_, v___y_385_);
v_res_387_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_387_, 0, _res.v0);
}
lean_dec(v___y_385_);
lean_dec_ref(v___y_384_);
lean_dec(v___y_383_);
lean_dec_ref(v___y_382_);
lean_dec(v___y_381_);
lean_dec_ref(v___y_380_);
lean_dec(v___y_379_);
lean_dec_ref(v___y_378_);
lean_dec(v___y_377_);
lean_dec(v___y_376_);
return v_res_387_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___lam__0(lean_object* v_mvarId_390_, lean_object* v_e_391_, lean_object* v_toGoalState_392_, lean_object* v___y_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_){
_start:
{
lean_object* v___y_404_; uint8_t v___y_405_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_390_, v___y_399_, v___y_400_, v___y_401_, v___y_402_);
v___y_404_ = _res.v0;
v___y_405_ = _res.v1;
}
if (v___y_405_ == 0)
{
lean_object* v___y_406_; uint8_t v___y_407_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getFalseExpr___redArg(v___y_397_);
v___y_406_ = _res.v0;
v___y_407_ = _res.v1;
}
if (v___y_407_ == 0)
{
lean_object* v___x_408_; lean_object* v___y_409_; uint8_t v___y_410_; 
lean_inc_ref(v_e_391_);
v___x_408_ = l_Lean_mkNot(v_e_391_);
{
struct lean_results_1 _res = l_Lean_mkArrow(v___x_408_, v___y_406_, v___y_401_, v___y_402_);
v___y_409_ = _res.v0;
v___y_410_ = _res.v1;
}
if (v___y_410_ == 0)
{
lean_object* v___y_411_; uint8_t v___y_412_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_409_, v___y_404_, v___y_399_, v___y_400_, v___y_401_, v___y_402_);
v___y_411_ = _res.v0;
v___y_412_ = _res.v1;
}
if (v___y_412_ == 0)
{
lean_object* v_nextDeclIdx_413_; lean_object* v_enodeMap_414_; lean_object* v_exprs_415_; lean_object* v_parents_416_; lean_object* v_congrTable_417_; lean_object* v_appMap_418_; lean_object* v_indicesFound_419_; lean_object* v_internalizing_420_; uint8_t v_inconsistent_421_; lean_object* v_nextIdx_422_; lean_object* v_newRawFacts_423_; lean_object* v_facts_424_; lean_object* v_extThms_425_; lean_object* v_numExtInstances_426_; lean_object* v_ematch_427_; lean_object* v_inj_428_; lean_object* v_split_429_; lean_object* v_clean_430_; lean_object* v_sstates_431_; lean_object* v_goalStack_432_; uint64_t v_introBase_433_; lean_object* v_numIntros_434_; lean_object* v_relevance_435_; lean_object* v___x_437_; uint8_t v_isShared_438_; uint8_t v_isSharedCheck_457_; 
v_nextDeclIdx_413_ = lean_ctor_get(v_toGoalState_392_, 0);
v_enodeMap_414_ = lean_ctor_get(v_toGoalState_392_, 1);
v_exprs_415_ = lean_ctor_get(v_toGoalState_392_, 2);
v_parents_416_ = lean_ctor_get(v_toGoalState_392_, 3);
v_congrTable_417_ = lean_ctor_get(v_toGoalState_392_, 4);
v_appMap_418_ = lean_ctor_get(v_toGoalState_392_, 5);
v_indicesFound_419_ = lean_ctor_get(v_toGoalState_392_, 6);
v_internalizing_420_ = lean_ctor_get(v_toGoalState_392_, 8);
v_inconsistent_421_ = lean_ctor_get_uint8(v_toGoalState_392_, sizeof(void*)*22 + 8);
v_nextIdx_422_ = lean_ctor_get(v_toGoalState_392_, 9);
v_newRawFacts_423_ = lean_ctor_get(v_toGoalState_392_, 10);
v_facts_424_ = lean_ctor_get(v_toGoalState_392_, 11);
v_extThms_425_ = lean_ctor_get(v_toGoalState_392_, 12);
v_numExtInstances_426_ = lean_ctor_get(v_toGoalState_392_, 13);
v_ematch_427_ = lean_ctor_get(v_toGoalState_392_, 14);
v_inj_428_ = lean_ctor_get(v_toGoalState_392_, 15);
v_split_429_ = lean_ctor_get(v_toGoalState_392_, 16);
v_clean_430_ = lean_ctor_get(v_toGoalState_392_, 17);
v_sstates_431_ = lean_ctor_get(v_toGoalState_392_, 18);
v_goalStack_432_ = lean_ctor_get(v_toGoalState_392_, 19);
v_introBase_433_ = lean_ctor_get_uint64(v_toGoalState_392_, sizeof(void*)*22);
v_numIntros_434_ = lean_ctor_get(v_toGoalState_392_, 20);
v_relevance_435_ = lean_ctor_get(v_toGoalState_392_, 21);
v_isSharedCheck_457_ = !lean_is_exclusive(v_toGoalState_392_);
if (v_isSharedCheck_457_ == 0)
{
lean_object* v_unused_458_; 
v_unused_458_ = lean_ctor_get(v_toGoalState_392_, 7);
lean_dec(v_unused_458_);
v___x_437_ = v_toGoalState_392_;
v_isShared_438_ = v_isSharedCheck_457_;
goto v_resetjp_436_;
}
else
{
lean_inc(v_relevance_435_);
lean_inc(v_numIntros_434_);
lean_inc(v_goalStack_432_);
lean_inc(v_sstates_431_);
lean_inc(v_clean_430_);
lean_inc(v_split_429_);
lean_inc(v_inj_428_);
lean_inc(v_ematch_427_);
lean_inc(v_numExtInstances_426_);
lean_inc(v_extThms_425_);
lean_inc(v_facts_424_);
lean_inc(v_newRawFacts_423_);
lean_inc(v_nextIdx_422_);
lean_inc(v_internalizing_420_);
lean_inc(v_indicesFound_419_);
lean_inc(v_appMap_418_);
lean_inc(v_congrTable_417_);
lean_inc(v_parents_416_);
lean_inc(v_exprs_415_);
lean_inc(v_enodeMap_414_);
lean_inc(v_nextDeclIdx_413_);
lean_dec(v_toGoalState_392_);
v___x_437_ = lean_box(0);
v_isShared_438_ = v_isSharedCheck_457_;
goto v_resetjp_436_;
}
v_resetjp_436_:
{
lean_object* v___x_439_; lean_object* v___x_441_; 
v___x_439_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___lam__0___closed__0));
if (v_isShared_438_ == 0)
{
lean_ctor_set(v___x_437_, 7, v___x_439_);
v___x_441_ = v___x_437_;
goto v_reusejp_440_;
}
else
{
lean_object* v_reuseFailAlloc_456_; 
v_reuseFailAlloc_456_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_456_, 0, v_nextDeclIdx_413_);
lean_ctor_set(v_reuseFailAlloc_456_, 1, v_enodeMap_414_);
lean_ctor_set(v_reuseFailAlloc_456_, 2, v_exprs_415_);
lean_ctor_set(v_reuseFailAlloc_456_, 3, v_parents_416_);
lean_ctor_set(v_reuseFailAlloc_456_, 4, v_congrTable_417_);
lean_ctor_set(v_reuseFailAlloc_456_, 5, v_appMap_418_);
lean_ctor_set(v_reuseFailAlloc_456_, 6, v_indicesFound_419_);
lean_ctor_set(v_reuseFailAlloc_456_, 7, v___x_439_);
lean_ctor_set(v_reuseFailAlloc_456_, 8, v_internalizing_420_);
lean_ctor_set(v_reuseFailAlloc_456_, 9, v_nextIdx_422_);
lean_ctor_set(v_reuseFailAlloc_456_, 10, v_newRawFacts_423_);
lean_ctor_set(v_reuseFailAlloc_456_, 11, v_facts_424_);
lean_ctor_set(v_reuseFailAlloc_456_, 12, v_extThms_425_);
lean_ctor_set(v_reuseFailAlloc_456_, 13, v_numExtInstances_426_);
lean_ctor_set(v_reuseFailAlloc_456_, 14, v_ematch_427_);
lean_ctor_set(v_reuseFailAlloc_456_, 15, v_inj_428_);
lean_ctor_set(v_reuseFailAlloc_456_, 16, v_split_429_);
lean_ctor_set(v_reuseFailAlloc_456_, 17, v_clean_430_);
lean_ctor_set(v_reuseFailAlloc_456_, 18, v_sstates_431_);
lean_ctor_set(v_reuseFailAlloc_456_, 19, v_goalStack_432_);
lean_ctor_set(v_reuseFailAlloc_456_, 20, v_numIntros_434_);
lean_ctor_set(v_reuseFailAlloc_456_, 21, v_relevance_435_);
lean_ctor_set_uint8(v_reuseFailAlloc_456_, sizeof(void*)*22 + 8, v_inconsistent_421_);
lean_ctor_set_uint64(v_reuseFailAlloc_456_, sizeof(void*)*22, v_introBase_433_);
v___x_441_ = v_reuseFailAlloc_456_;
goto v_reusejp_440_;
}
v_reusejp_440_:
{
lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___y_444_; uint8_t v___y_445_; 
v___x_442_ = l_Lean_Expr_mvarId_x21(v___y_411_);
v___x_443_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_443_, 0, v___x_441_);
lean_ctor_set(v___x_443_, 1, v___x_442_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_e_391_, v___y_393_);
v___y_444_ = _res.v0;
v___y_445_ = _res.v1;
}
lean_dec_ref(v_e_391_);
if (v___y_445_ == 0)
{
lean_object* v___y_446_; uint8_t v___y_447_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_solve(v___x_443_, v___y_444_, v___y_394_, v___y_395_, v___y_396_, v___y_397_, v___y_398_, v___y_399_, v___y_400_, v___y_401_, v___y_402_);
v___y_446_ = _res.v0;
v___y_447_ = _res.v1;
}
if (v___y_447_ == 0)
{
if (!lean_is_scalar(v___y_446_))
{
lean_object* v___x_452_; uint8_t v_tag_453_; 
lean_dec_ref_known(v___y_446_, 1);
lean_dec(v___y_411_);
v___x_452_ = lean_box(0);
v_tag_453_ = 0;
struct lean_results_1 _res = {v___x_452_, v_tag_453_};
return _res;
}
else
{
lean_object* v___y_448_; uint8_t v___y_449_; lean_object* v___x_450_; uint8_t v_tag_451_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__0___redArg(v___y_411_, v___y_400_);
v___y_448_ = _res.v0;
v___y_449_ = _res.v1;
}
v___x_450_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_450_, 0, v___y_448_);
v_tag_451_ = 0;
struct lean_results_1 _res = {v___x_450_, v_tag_451_};
return _res;
}
}
else
{
uint8_t v_tag_454_; 
lean_dec(v___y_411_);
v_tag_454_ = 1;
struct lean_results_1 _res = {v___y_446_, v_tag_454_};
return _res;
}
}
else
{
uint8_t v_tag_455_; 
lean_dec_ref_known(v___x_443_, 2);
lean_dec(v___y_411_);
v_tag_455_ = 1;
struct lean_results_1 _res = {v___y_444_, v_tag_455_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_459_; 
lean_dec_ref(v_toGoalState_392_);
lean_dec_ref(v_e_391_);
v_tag_459_ = 1;
struct lean_results_1 _res = {v___y_411_, v_tag_459_};
return _res;
}
}
else
{
uint8_t v_tag_460_; 
lean_dec(v___y_404_);
lean_dec_ref(v_toGoalState_392_);
lean_dec_ref(v_e_391_);
v_tag_460_ = 1;
struct lean_results_1 _res = {v___y_409_, v_tag_460_};
return _res;
}
}
else
{
uint8_t v_tag_461_; 
lean_dec(v___y_404_);
lean_dec_ref(v_toGoalState_392_);
lean_dec_ref(v_e_391_);
v_tag_461_ = 1;
struct lean_results_1 _res = {v___y_406_, v_tag_461_};
return _res;
}
}
else
{
uint8_t v_tag_462_; 
lean_dec_ref(v_toGoalState_392_);
lean_dec_ref(v_e_391_);
v_tag_462_ = 1;
struct lean_results_1 _res = {v___y_404_, v_tag_462_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___lam__0___boxed(lean_object* v_mvarId_463_, lean_object* v_e_464_, lean_object* v_toGoalState_465_, lean_object* v___y_466_, lean_object* v___y_467_, lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_){
_start:
{
lean_object* v_res_477_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___lam__0(v_mvarId_463_, v_e_464_, v_toGoalState_465_, v___y_466_, v___y_467_, v___y_468_, v___y_469_, v___y_470_, v___y_471_, v___y_472_, v___y_473_, v___y_474_, v___y_475_);
v_res_477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_477_, 0, _res.v0);
}
lean_dec(v___y_475_);
lean_dec_ref(v___y_474_);
lean_dec(v___y_473_);
lean_dec_ref(v___y_472_);
lean_dec(v___y_471_);
lean_dec_ref(v___y_470_);
lean_dec(v___y_469_);
lean_dec_ref(v___y_468_);
lean_dec(v___y_467_);
lean_dec(v___y_466_);
return v_res_477_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__2_spec__2(lean_object* v_msgData_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_){
_start:
{
lean_object* v___x_484_; lean_object* v_env_485_; uint8_t v___x_486_; lean_object* v_env_487_; lean_object* v___x_488_; lean_object* v_toCold_489_; lean_object* v_mctx_490_; lean_object* v_lctx_491_; lean_object* v_options_492_; lean_object* v___x_493_; lean_object* v___x_494_; uint8_t v_tag_495_; 
v___x_484_ = lean_st_ref_get(v___y_482_);
v_env_485_ = lean_ctor_get(v___x_484_, 0);
lean_inc_ref(v_env_485_);
lean_dec(v___x_484_);
v___x_486_ = 0;
v_env_487_ = l_Lean_Environment_setRecordingDeps(v_env_485_, v___x_486_);
v___x_488_ = lean_st_ref_get(v___y_480_);
v_toCold_489_ = lean_ctor_get(v___y_481_, 0);
v_mctx_490_ = lean_ctor_get(v___x_488_, 0);
lean_inc_ref(v_mctx_490_);
lean_dec(v___x_488_);
v_lctx_491_ = lean_ctor_get(v___y_479_, 2);
v_options_492_ = lean_ctor_get(v_toCold_489_, 2);
lean_inc_ref(v_options_492_);
lean_inc_ref(v_lctx_491_);
v___x_493_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_493_, 0, v_env_487_);
lean_ctor_set(v___x_493_, 1, v_mctx_490_);
lean_ctor_set(v___x_493_, 2, v_lctx_491_);
lean_ctor_set(v___x_493_, 3, v_options_492_);
v___x_494_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_494_, 0, v___x_493_);
lean_ctor_set(v___x_494_, 1, v_msgData_478_);
v_tag_495_ = 0;
struct lean_results_1 _res = {v___x_494_, v_tag_495_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__2_spec__2___boxed(lean_object* v_msgData_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_){
_start:
{
lean_object* v_res_502_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__2_spec__2(v_msgData_496_, v___y_497_, v___y_498_, v___y_499_, v___y_500_);
v_res_502_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_502_, 0, _res.v0);
}
lean_dec(v___y_500_);
lean_dec_ref(v___y_499_);
lean_dec(v___y_498_);
lean_dec_ref(v___y_497_);
return v_res_502_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__2___redArg(lean_object* v_cls_506_, lean_object* v_msg_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_, lean_object* v___y_511_){
_start:
{
lean_object* v_ref_513_; lean_object* v___y_514_; uint8_t v___y_515_; lean_object* v___x_516_; lean_object* v_traceState_517_; lean_object* v_env_518_; lean_object* v_nextMacroScope_519_; lean_object* v_ngen_520_; lean_object* v_auxDeclNGen_521_; lean_object* v_cache_522_; lean_object* v_recordedDeps_523_; lean_object* v_messages_524_; lean_object* v_infoState_525_; lean_object* v_snapshotTasks_526_; lean_object* v___x_528_; uint8_t v_isShared_529_; uint8_t v_isSharedCheck_554_; 
v_ref_513_ = lean_ctor_get(v___y_510_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__2_spec__2(v_msg_507_, v___y_508_, v___y_509_, v___y_510_, v___y_511_);
v___y_514_ = _res.v0;
v___y_515_ = _res.v1;
}
v___x_516_ = lean_st_ref_take(v___y_511_);
v_traceState_517_ = lean_ctor_get(v___x_516_, 4);
v_env_518_ = lean_ctor_get(v___x_516_, 0);
v_nextMacroScope_519_ = lean_ctor_get(v___x_516_, 1);
v_ngen_520_ = lean_ctor_get(v___x_516_, 2);
v_auxDeclNGen_521_ = lean_ctor_get(v___x_516_, 3);
v_cache_522_ = lean_ctor_get(v___x_516_, 5);
v_recordedDeps_523_ = lean_ctor_get(v___x_516_, 6);
v_messages_524_ = lean_ctor_get(v___x_516_, 7);
v_infoState_525_ = lean_ctor_get(v___x_516_, 8);
v_snapshotTasks_526_ = lean_ctor_get(v___x_516_, 9);
v_isSharedCheck_554_ = !lean_is_exclusive(v___x_516_);
if (v_isSharedCheck_554_ == 0)
{
v___x_528_ = v___x_516_;
v_isShared_529_ = v_isSharedCheck_554_;
goto v_resetjp_527_;
}
else
{
lean_inc(v_snapshotTasks_526_);
lean_inc(v_infoState_525_);
lean_inc(v_messages_524_);
lean_inc(v_recordedDeps_523_);
lean_inc(v_cache_522_);
lean_inc(v_traceState_517_);
lean_inc(v_auxDeclNGen_521_);
lean_inc(v_ngen_520_);
lean_inc(v_nextMacroScope_519_);
lean_inc(v_env_518_);
lean_dec(v___x_516_);
v___x_528_ = lean_box(0);
v_isShared_529_ = v_isSharedCheck_554_;
goto v_resetjp_527_;
}
v_resetjp_527_:
{
uint64_t v_tid_530_; lean_object* v_traces_531_; lean_object* v___x_533_; uint8_t v_isShared_534_; uint8_t v_isSharedCheck_553_; 
v_tid_530_ = lean_ctor_get_uint64(v_traceState_517_, sizeof(void*)*1);
v_traces_531_ = lean_ctor_get(v_traceState_517_, 0);
v_isSharedCheck_553_ = !lean_is_exclusive(v_traceState_517_);
if (v_isSharedCheck_553_ == 0)
{
v___x_533_ = v_traceState_517_;
v_isShared_534_ = v_isSharedCheck_553_;
goto v_resetjp_532_;
}
else
{
lean_inc(v_traces_531_);
lean_dec(v_traceState_517_);
v___x_533_ = lean_box(0);
v_isShared_534_ = v_isSharedCheck_553_;
goto v_resetjp_532_;
}
v_resetjp_532_:
{
lean_object* v___x_535_; lean_object* v___x_536_; double v___x_537_; uint8_t v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_546_; 
v___x_535_ = lean_box(0);
v___x_536_ = lean_box(0);
v___x_537_ = lean_float_of_bits(0ULL);
v___x_538_ = 0;
v___x_539_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__2___redArg___closed__0));
v___x_540_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_540_, 0, v_cls_506_);
lean_ctor_set(v___x_540_, 1, v___x_536_);
lean_ctor_set(v___x_540_, 2, v___x_539_);
lean_ctor_set_float(v___x_540_, sizeof(void*)*3, v___x_537_);
lean_ctor_set_float(v___x_540_, sizeof(void*)*3 + 8, v___x_537_);
lean_ctor_set_uint8(v___x_540_, sizeof(void*)*3 + 16, v___x_538_);
v___x_541_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__2___redArg___closed__1));
v___x_542_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_542_, 0, v___x_540_);
lean_ctor_set(v___x_542_, 1, v___y_514_);
lean_ctor_set(v___x_542_, 2, v___x_541_);
lean_inc(v_ref_513_);
v___x_543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_543_, 0, v_ref_513_);
lean_ctor_set(v___x_543_, 1, v___x_542_);
v___x_544_ = l_Lean_PersistentArray_push___redArg(v_traces_531_, v___x_543_);
if (v_isShared_534_ == 0)
{
lean_ctor_set(v___x_533_, 0, v___x_544_);
v___x_546_ = v___x_533_;
goto v_reusejp_545_;
}
else
{
lean_object* v_reuseFailAlloc_552_; 
v_reuseFailAlloc_552_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_552_, 0, v___x_544_);
lean_ctor_set_uint64(v_reuseFailAlloc_552_, sizeof(void*)*1, v_tid_530_);
v___x_546_ = v_reuseFailAlloc_552_;
goto v_reusejp_545_;
}
v_reusejp_545_:
{
lean_object* v___x_548_; 
if (v_isShared_529_ == 0)
{
lean_ctor_set(v___x_528_, 4, v___x_546_);
v___x_548_ = v___x_528_;
goto v_reusejp_547_;
}
else
{
lean_object* v_reuseFailAlloc_551_; 
v_reuseFailAlloc_551_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_551_, 0, v_env_518_);
lean_ctor_set(v_reuseFailAlloc_551_, 1, v_nextMacroScope_519_);
lean_ctor_set(v_reuseFailAlloc_551_, 2, v_ngen_520_);
lean_ctor_set(v_reuseFailAlloc_551_, 3, v_auxDeclNGen_521_);
lean_ctor_set(v_reuseFailAlloc_551_, 4, v___x_546_);
lean_ctor_set(v_reuseFailAlloc_551_, 5, v_cache_522_);
lean_ctor_set(v_reuseFailAlloc_551_, 6, v_recordedDeps_523_);
lean_ctor_set(v_reuseFailAlloc_551_, 7, v_messages_524_);
lean_ctor_set(v_reuseFailAlloc_551_, 8, v_infoState_525_);
lean_ctor_set(v_reuseFailAlloc_551_, 9, v_snapshotTasks_526_);
v___x_548_ = v_reuseFailAlloc_551_;
goto v_reusejp_547_;
}
v_reusejp_547_:
{
lean_object* v___x_549_; uint8_t v_tag_550_; 
v___x_549_ = lean_st_ref_put(v___y_511_, v___x_548_);
v_tag_550_ = 0;
struct lean_results_1 _res = {v___x_535_, v_tag_550_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__2___redArg___boxed(lean_object* v_cls_555_, lean_object* v_msg_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_){
_start:
{
lean_object* v_res_562_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__2___redArg(v_cls_555_, v_msg_556_, v___y_557_, v___y_558_, v___y_559_, v___y_560_);
v_res_562_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_562_, 0, _res.v0);
}
lean_dec(v___y_560_);
lean_dec_ref(v___y_559_);
lean_dec(v___y_558_);
lean_dec_ref(v___y_557_);
return v_res_562_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__4(void){
_start:
{
lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; 
v___x_570_ = lean_box(0);
v___x_571_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__3));
v___x_572_ = l_Lean_mkConst(v___x_571_, v___x_570_);
return v___x_572_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__11(void){
_start:
{
lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; 
v___x_583_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__8));
v___x_584_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__10));
v___x_585_ = l_Lean_Name_append(v___x_584_, v___x_583_);
return v___x_585_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__14(void){
_start:
{
lean_object* v_cls_591_; lean_object* v___x_592_; lean_object* v___x_593_; 
v_cls_591_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__13));
v___x_592_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__10));
v___x_593_ = l_Lean_Name_append(v___x_592_, v_cls_591_);
return v___x_593_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead(lean_object* v_e_594_, lean_object* v_a_595_, lean_object* v_a_596_, lean_object* v_a_597_, lean_object* v_a_598_, lean_object* v_a_599_, lean_object* v_a_600_, lean_object* v_a_601_, lean_object* v_a_602_, lean_object* v_a_603_, lean_object* v_a_604_){
_start:
{
lean_object* v___y_607_; lean_object* v___y_608_; lean_object* v___y_609_; lean_object* v___y_610_; lean_object* v___y_611_; lean_object* v___y_612_; lean_object* v___y_613_; lean_object* v___y_614_; lean_object* v___y_615_; lean_object* v___y_616_; lean_object* v___y_617_; lean_object* v_config_629_; lean_object* v_toCold_630_; lean_object* v_options_631_; lean_object* v_simp_632_; lean_object* v_simpMethods_633_; lean_object* v_symSimpMethods_634_; lean_object* v_symDSimpMethods_635_; lean_object* v_identity_636_; lean_object* v_activeSolvers_637_; uint8_t v_filterFacts_638_; lean_object* v_relevantSymbols_639_; lean_object* v_anchorRefs_x3f_640_; uint8_t v_anchors_641_; uint8_t v_reportMVarIssue_642_; lean_object* v_splitSource_643_; lean_object* v_ematchDiagSource_644_; lean_object* v_symPrios_645_; lean_object* v_extensions_646_; uint8_t v_debug_647_; uint8_t v_ematchDiag_648_; uint8_t v_trace_649_; uint8_t v_markInstances_650_; uint8_t v_lax_651_; uint8_t v_suggestions_652_; uint8_t v_locals_653_; lean_object* v_branches_654_; lean_object* v_splits_655_; lean_object* v_ematch_656_; lean_object* v_gen_657_; lean_object* v_genLocal_658_; lean_object* v_instances_659_; uint8_t v_matchEqs_660_; uint8_t v_splitMatch_661_; uint8_t v_splitIte_662_; uint8_t v_splitIndPred_663_; uint8_t v_splitImp_664_; uint8_t v_filterFacts_665_; lean_object* v_canonHeartbeats_666_; uint8_t v_ext_667_; uint8_t v_extAll_668_; lean_object* v_extInstances_669_; uint8_t v_etaStruct_670_; uint8_t v_funext_671_; uint8_t v_lookahead_672_; uint8_t v_verbose_673_; uint8_t v_clean_674_; uint8_t v_mbtc_675_; uint8_t v_zetaDelta_676_; uint8_t v_zeta_677_; uint8_t v_distrib_678_; lean_object* v_maxChar_679_; uint8_t v_ring_680_; lean_object* v_ringSteps_681_; lean_object* v_ringMaxDegree_682_; uint8_t v_linarith_683_; uint8_t v_lia_684_; lean_object* v_liaSteps_685_; lean_object* v_liaReorders_686_; lean_object* v_liaReorderCases_687_; uint8_t v_hom_688_; uint8_t v_ac_689_; lean_object* v_acSteps_690_; lean_object* v_exp_691_; uint8_t v_abstractProof_692_; uint8_t v_inj_693_; uint8_t v_order_694_; lean_object* v_min_695_; lean_object* v_detailed_696_; uint8_t v_useSorry_697_; uint8_t v_revert_698_; uint8_t v_funCC_699_; uint8_t v_reducible_700_; lean_object* v_maxSuggestions_701_; lean_object* v_inheritedTraceOptions_702_; uint8_t v_hasTrace_703_; uint8_t v___x_704_; lean_object* v___x_705_; lean_object* v___y_707_; lean_object* v___y_708_; lean_object* v___y_709_; lean_object* v___y_710_; lean_object* v___y_711_; lean_object* v___y_712_; lean_object* v___y_713_; lean_object* v___y_714_; lean_object* v___y_715_; lean_object* v___y_716_; lean_object* v___x_740_; 
v_config_629_ = lean_ctor_get(v_a_597_, 4);
v_toCold_630_ = lean_ctor_get(v_a_603_, 0);
v_options_631_ = lean_ctor_get(v_toCold_630_, 2);
v_simp_632_ = lean_ctor_get(v_a_597_, 0);
v_simpMethods_633_ = lean_ctor_get(v_a_597_, 1);
v_symSimpMethods_634_ = lean_ctor_get(v_a_597_, 2);
v_symDSimpMethods_635_ = lean_ctor_get(v_a_597_, 3);
v_identity_636_ = lean_ctor_get(v_a_597_, 5);
v_activeSolvers_637_ = lean_ctor_get(v_a_597_, 6);
v_filterFacts_638_ = lean_ctor_get_uint8(v_a_597_, sizeof(void*)*13);
v_relevantSymbols_639_ = lean_ctor_get(v_a_597_, 7);
v_anchorRefs_x3f_640_ = lean_ctor_get(v_a_597_, 8);
v_anchors_641_ = lean_ctor_get_uint8(v_a_597_, sizeof(void*)*13 + 1);
v_reportMVarIssue_642_ = lean_ctor_get_uint8(v_a_597_, sizeof(void*)*13 + 3);
v_splitSource_643_ = lean_ctor_get(v_a_597_, 9);
v_ematchDiagSource_644_ = lean_ctor_get(v_a_597_, 10);
v_symPrios_645_ = lean_ctor_get(v_a_597_, 11);
v_extensions_646_ = lean_ctor_get(v_a_597_, 12);
v_debug_647_ = lean_ctor_get_uint8(v_a_597_, sizeof(void*)*13 + 4);
v_ematchDiag_648_ = lean_ctor_get_uint8(v_a_597_, sizeof(void*)*13 + 5);
v_trace_649_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19);
v_markInstances_650_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 1);
v_lax_651_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 2);
v_suggestions_652_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 3);
v_locals_653_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 4);
v_branches_654_ = lean_ctor_get(v_config_629_, 0);
v_splits_655_ = lean_ctor_get(v_config_629_, 1);
v_ematch_656_ = lean_ctor_get(v_config_629_, 2);
v_gen_657_ = lean_ctor_get(v_config_629_, 3);
v_genLocal_658_ = lean_ctor_get(v_config_629_, 4);
v_instances_659_ = lean_ctor_get(v_config_629_, 5);
v_matchEqs_660_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 5);
v_splitMatch_661_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 6);
v_splitIte_662_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 7);
v_splitIndPred_663_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 8);
v_splitImp_664_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 9);
v_filterFacts_665_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 10);
v_canonHeartbeats_666_ = lean_ctor_get(v_config_629_, 6);
v_ext_667_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 11);
v_extAll_668_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 12);
v_extInstances_669_ = lean_ctor_get(v_config_629_, 7);
v_etaStruct_670_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 13);
v_funext_671_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 14);
v_lookahead_672_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 15);
v_verbose_673_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 16);
v_clean_674_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 17);
v_mbtc_675_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 19);
v_zetaDelta_676_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 20);
v_zeta_677_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 21);
v_distrib_678_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 22);
v_maxChar_679_ = lean_ctor_get(v_config_629_, 8);
v_ring_680_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 23);
v_ringSteps_681_ = lean_ctor_get(v_config_629_, 9);
v_ringMaxDegree_682_ = lean_ctor_get(v_config_629_, 10);
v_linarith_683_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 24);
v_lia_684_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 25);
v_liaSteps_685_ = lean_ctor_get(v_config_629_, 11);
v_liaReorders_686_ = lean_ctor_get(v_config_629_, 12);
v_liaReorderCases_687_ = lean_ctor_get(v_config_629_, 13);
v_hom_688_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 26);
v_ac_689_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 27);
v_acSteps_690_ = lean_ctor_get(v_config_629_, 14);
v_exp_691_ = lean_ctor_get(v_config_629_, 15);
v_abstractProof_692_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 28);
v_inj_693_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 29);
v_order_694_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 30);
v_min_695_ = lean_ctor_get(v_config_629_, 16);
v_detailed_696_ = lean_ctor_get(v_config_629_, 17);
v_useSorry_697_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 31);
v_revert_698_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 32);
v_funCC_699_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 33);
v_reducible_700_ = lean_ctor_get_uint8(v_config_629_, sizeof(void*)*19 + 34);
v_maxSuggestions_701_ = lean_ctor_get(v_config_629_, 18);
v_inheritedTraceOptions_702_ = lean_ctor_get(v_toCold_630_, 11);
v_hasTrace_703_ = lean_ctor_get_uint8(v_options_631_, sizeof(void*)*1);
v___x_704_ = 1;
lean_inc(v_maxSuggestions_701_);
lean_inc(v_detailed_696_);
lean_inc(v_min_695_);
lean_inc(v_exp_691_);
lean_inc(v_acSteps_690_);
lean_inc(v_liaReorderCases_687_);
lean_inc(v_liaReorders_686_);
lean_inc(v_liaSteps_685_);
lean_inc(v_ringMaxDegree_682_);
lean_inc(v_ringSteps_681_);
lean_inc(v_maxChar_679_);
lean_inc(v_extInstances_669_);
lean_inc(v_canonHeartbeats_666_);
lean_inc(v_instances_659_);
lean_inc(v_genLocal_658_);
lean_inc(v_gen_657_);
lean_inc(v_ematch_656_);
lean_inc(v_splits_655_);
lean_inc(v_branches_654_);
v___x_705_ = lean_alloc_ctor(0, 19, 35);
lean_ctor_set(v___x_705_, 0, v_branches_654_);
lean_ctor_set(v___x_705_, 1, v_splits_655_);
lean_ctor_set(v___x_705_, 2, v_ematch_656_);
lean_ctor_set(v___x_705_, 3, v_gen_657_);
lean_ctor_set(v___x_705_, 4, v_genLocal_658_);
lean_ctor_set(v___x_705_, 5, v_instances_659_);
lean_ctor_set(v___x_705_, 6, v_canonHeartbeats_666_);
lean_ctor_set(v___x_705_, 7, v_extInstances_669_);
lean_ctor_set(v___x_705_, 8, v_maxChar_679_);
lean_ctor_set(v___x_705_, 9, v_ringSteps_681_);
lean_ctor_set(v___x_705_, 10, v_ringMaxDegree_682_);
lean_ctor_set(v___x_705_, 11, v_liaSteps_685_);
lean_ctor_set(v___x_705_, 12, v_liaReorders_686_);
lean_ctor_set(v___x_705_, 13, v_liaReorderCases_687_);
lean_ctor_set(v___x_705_, 14, v_acSteps_690_);
lean_ctor_set(v___x_705_, 15, v_exp_691_);
lean_ctor_set(v___x_705_, 16, v_min_695_);
lean_ctor_set(v___x_705_, 17, v_detailed_696_);
lean_ctor_set(v___x_705_, 18, v_maxSuggestions_701_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19, v_trace_649_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 1, v_markInstances_650_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 2, v_lax_651_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 3, v_suggestions_652_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 4, v_locals_653_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 5, v_matchEqs_660_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 6, v_splitMatch_661_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 7, v_splitIte_662_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 8, v_splitIndPred_663_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 9, v_splitImp_664_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 10, v_filterFacts_665_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 11, v_ext_667_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 12, v_extAll_668_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 13, v_etaStruct_670_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 14, v_funext_671_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 15, v_lookahead_672_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 16, v_verbose_673_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 17, v_clean_674_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 18, v___x_704_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 19, v_mbtc_675_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 20, v_zetaDelta_676_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 21, v_zeta_677_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 22, v_distrib_678_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 23, v_ring_680_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 24, v_linarith_683_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 25, v_lia_684_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 26, v_hom_688_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 27, v_ac_689_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 28, v_abstractProof_692_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 29, v_inj_693_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 30, v_order_694_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 31, v_useSorry_697_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 32, v_revert_698_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 33, v_funCC_699_);
lean_ctor_set_uint8(v___x_705_, sizeof(void*)*19 + 34, v_reducible_700_);
lean_inc_ref(v_extensions_646_);
lean_inc_ref(v_symPrios_645_);
lean_inc(v_ematchDiagSource_644_);
lean_inc(v_splitSource_643_);
lean_inc(v_anchorRefs_x3f_640_);
lean_inc(v_relevantSymbols_639_);
lean_inc_ref(v_activeSolvers_637_);
lean_inc(v_identity_636_);
lean_inc_ref(v_symDSimpMethods_635_);
lean_inc_ref(v_symSimpMethods_634_);
lean_inc_ref(v_simpMethods_633_);
lean_inc_ref(v_simp_632_);
v___x_740_ = lean_alloc_ctor(0, 13, 6);
lean_ctor_set(v___x_740_, 0, v_simp_632_);
lean_ctor_set(v___x_740_, 1, v_simpMethods_633_);
lean_ctor_set(v___x_740_, 2, v_symSimpMethods_634_);
lean_ctor_set(v___x_740_, 3, v_symDSimpMethods_635_);
lean_ctor_set(v___x_740_, 4, v___x_705_);
lean_ctor_set(v___x_740_, 5, v_identity_636_);
lean_ctor_set(v___x_740_, 6, v_activeSolvers_637_);
lean_ctor_set(v___x_740_, 7, v_relevantSymbols_639_);
lean_ctor_set(v___x_740_, 8, v_anchorRefs_x3f_640_);
lean_ctor_set(v___x_740_, 9, v_splitSource_643_);
lean_ctor_set(v___x_740_, 10, v_ematchDiagSource_644_);
lean_ctor_set(v___x_740_, 11, v_symPrios_645_);
lean_ctor_set(v___x_740_, 12, v_extensions_646_);
lean_ctor_set_uint8(v___x_740_, sizeof(void*)*13, v_filterFacts_638_);
lean_ctor_set_uint8(v___x_740_, sizeof(void*)*13 + 1, v_anchors_641_);
lean_ctor_set_uint8(v___x_740_, sizeof(void*)*13 + 2, v___x_704_);
lean_ctor_set_uint8(v___x_740_, sizeof(void*)*13 + 3, v_reportMVarIssue_642_);
lean_ctor_set_uint8(v___x_740_, sizeof(void*)*13 + 4, v_debug_647_);
lean_ctor_set_uint8(v___x_740_, sizeof(void*)*13 + 5, v_ematchDiag_648_);
if (v_hasTrace_703_ == 0)
{
v___y_707_ = v_a_595_;
v___y_708_ = v_a_596_;
v___y_709_ = v___x_740_;
v___y_710_ = v_a_598_;
v___y_711_ = v_a_599_;
v___y_712_ = v_a_600_;
v___y_713_ = v_a_601_;
v___y_714_ = v_a_602_;
v___y_715_ = v_a_603_;
v___y_716_ = v_a_604_;
goto v___jp_706_;
}
else
{
lean_object* v_cls_741_; lean_object* v___x_742_; uint8_t v___x_743_; 
v_cls_741_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__13));
v___x_742_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__14, &l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__14_once, _init_l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__14);
v___x_743_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_702_, v_options_631_, v___x_742_);
if (v___x_743_ == 0)
{
v___y_707_ = v_a_595_;
v___y_708_ = v_a_596_;
v___y_709_ = v___x_740_;
v___y_710_ = v_a_598_;
v___y_711_ = v_a_599_;
v___y_712_ = v_a_600_;
v___y_713_ = v_a_601_;
v___y_714_ = v_a_602_;
v___y_715_ = v_a_603_;
v___y_716_ = v_a_604_;
goto v___jp_706_;
}
else
{
lean_object* v___y_744_; uint8_t v___y_745_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v_a_595_, v_a_596_, v___x_740_, v_a_598_, v_a_599_, v_a_600_, v_a_601_, v_a_602_, v_a_603_, v_a_604_);
v___y_744_ = _res.v0;
v___y_745_ = _res.v1;
}
if (v___y_745_ == 0)
{
lean_object* v___x_746_; lean_object* v___y_747_; uint8_t v___y_748_; 
lean_dec(v___y_744_);
lean_inc_ref(v_e_594_);
v___x_746_ = l_Lean_MessageData_ofExpr(v_e_594_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__2___redArg(v_cls_741_, v___x_746_, v_a_601_, v_a_602_, v_a_603_, v_a_604_);
v___y_747_ = _res.v0;
v___y_748_ = _res.v1;
}
if (v___y_748_ == 0)
{
lean_dec(v___y_747_);
v___y_707_ = v_a_595_;
v___y_708_ = v_a_596_;
v___y_709_ = v___x_740_;
v___y_710_ = v_a_598_;
v___y_711_ = v_a_599_;
v___y_712_ = v_a_600_;
v___y_713_ = v_a_601_;
v___y_714_ = v_a_602_;
v___y_715_ = v_a_603_;
v___y_716_ = v_a_604_;
goto v___jp_706_;
}
else
{
uint8_t v_tag_749_; 
lean_dec_ref_known(v___x_740_, 13);
lean_dec_ref(v_e_594_);
v_tag_749_ = 1;
struct lean_results_1 _res = {v___y_747_, v_tag_749_};
return _res;
}
}
else
{
uint8_t v_tag_750_; 
lean_dec_ref_known(v___x_740_, 13);
lean_dec_ref(v_e_594_);
v_tag_750_ = 1;
struct lean_results_1 _res = {v___y_744_, v_tag_750_};
return _res;
}
}
}
v___jp_606_:
{
lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___y_620_; uint8_t v___y_621_; 
v___x_618_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__4, &l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__4);
lean_inc_ref(v_e_594_);
v___x_619_ = l_Lean_mkAppB(v___x_618_, v_e_594_, v___y_607_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_pushEqTrue___redArg(v_e_594_, v___x_619_, v___y_608_, v___y_610_, v___y_612_, v___y_614_, v___y_615_, v___y_616_, v___y_617_);
v___y_620_ = _res.v0;
v___y_621_ = _res.v1;
}
if (v___y_621_ == 0)
{
lean_object* v___x_622_; 
lean_dec(v___y_620_);
v___x_622_ = lean_grind_process_to_do(v___y_608_, v___y_609_, v___y_610_, v___y_611_, v___y_612_, v___y_613_, v___y_614_, v___y_615_, v___y_616_, v___y_617_);
lean_dec_ref(v___y_610_);
if (lean_ptr_tag(v___x_622_) == 0)
{
uint8_t v___x_623_; uint8_t v_tag_624_; lean_object* v___x_625_; 
lean_dec_ref_known(v___x_622_, 1);
v___x_623_ = 1;
v_tag_624_ = 0;
v___x_625_ = lean_box(v___x_623_);
struct lean_results_1 _res = {v___x_625_, v_tag_624_};
return _res;
}
else
{
lean_object* v_a_626_; uint8_t v_tag_627_; 
v_a_626_ = lean_ctor_get(v___x_622_, 0);
lean_inc(v_a_626_);
lean_dec_ref_known(v___x_622_, 1);
v_tag_627_ = 1;
struct lean_results_1 _res = {v_a_626_, v_tag_627_};
return _res;
}
}
else
{
uint8_t v_tag_628_; 
lean_dec_ref(v___y_610_);
v_tag_628_ = 1;
struct lean_results_1 _res = {v___y_620_, v_tag_628_};
return _res;
}
}
v___jp_706_:
{
lean_object* v___x_717_; lean_object* v_toGoalState_718_; lean_object* v_mvarId_719_; lean_object* v___f_720_; lean_object* v___y_721_; uint8_t v___y_722_; 
v___x_717_ = lean_st_ref_get(v___y_707_);
v_toGoalState_718_ = lean_ctor_get(v___x_717_, 0);
lean_inc_ref(v_toGoalState_718_);
v_mvarId_719_ = lean_ctor_get(v___x_717_, 1);
lean_inc(v_mvarId_719_);
lean_dec(v___x_717_);
lean_inc_ref(v_e_594_);
v___f_720_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___lam__0___boxed), 14, 3);
lean_closure_set(v___f_720_, 0, v_mvarId_719_);
lean_closure_set(v___f_720_, 1, v_e_594_);
lean_closure_set(v___f_720_, 2, v_toGoalState_718_);
{
struct lean_results_1 _res = l_Lean_Meta_withoutModifyingMCtx___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__1___redArg(v___f_720_, v___y_707_, v___y_708_, v___y_709_, v___y_710_, v___y_711_, v___y_712_, v___y_713_, v___y_714_, v___y_715_, v___y_716_);
v___y_721_ = _res.v0;
v___y_722_ = _res.v1;
}
if (v___y_722_ == 0)
{
if (lean_obj_tag(v___y_721_) == 1)
{
lean_object* v_toCold_723_; lean_object* v_options_724_; uint8_t v_hasTrace_725_; 
v_toCold_723_ = lean_ctor_get(v___y_715_, 0);
v_options_724_ = lean_ctor_get(v_toCold_723_, 2);
v_hasTrace_725_ = lean_ctor_get_uint8(v_options_724_, sizeof(void*)*1);
if (v_hasTrace_725_ == 0)
{
lean_object* v_val_726_; 
v_val_726_ = lean_ctor_get(v___y_721_, 0);
lean_inc(v_val_726_);
lean_dec_ref_known(v___y_721_, 1);
v___y_607_ = v_val_726_;
v___y_608_ = v___y_707_;
v___y_609_ = v___y_708_;
v___y_610_ = v___y_709_;
v___y_611_ = v___y_710_;
v___y_612_ = v___y_711_;
v___y_613_ = v___y_712_;
v___y_614_ = v___y_713_;
v___y_615_ = v___y_714_;
v___y_616_ = v___y_715_;
v___y_617_ = v___y_716_;
goto v___jp_606_;
}
else
{
lean_object* v_val_727_; lean_object* v_inheritedTraceOptions_728_; lean_object* v___x_729_; lean_object* v___x_730_; uint8_t v___x_731_; 
v_val_727_ = lean_ctor_get(v___y_721_, 0);
lean_inc(v_val_727_);
lean_dec_ref_known(v___y_721_, 1);
v_inheritedTraceOptions_728_ = lean_ctor_get(v_toCold_723_, 11);
v___x_729_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__8));
v___x_730_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__11, &l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__11_once, _init_l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___closed__11);
v___x_731_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_728_, v_options_724_, v___x_730_);
if (v___x_731_ == 0)
{
v___y_607_ = v_val_727_;
v___y_608_ = v___y_707_;
v___y_609_ = v___y_708_;
v___y_610_ = v___y_709_;
v___y_611_ = v___y_710_;
v___y_612_ = v___y_711_;
v___y_613_ = v___y_712_;
v___y_614_ = v___y_713_;
v___y_615_ = v___y_714_;
v___y_616_ = v___y_715_;
v___y_617_ = v___y_716_;
goto v___jp_606_;
}
else
{
lean_object* v___x_732_; lean_object* v___y_733_; uint8_t v___y_734_; 
lean_inc_ref(v_e_594_);
v___x_732_ = l_Lean_MessageData_ofExpr(v_e_594_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__2___redArg(v___x_729_, v___x_732_, v___y_713_, v___y_714_, v___y_715_, v___y_716_);
v___y_733_ = _res.v0;
v___y_734_ = _res.v1;
}
if (v___y_734_ == 0)
{
lean_dec(v___y_733_);
v___y_607_ = v_val_727_;
v___y_608_ = v___y_707_;
v___y_609_ = v___y_708_;
v___y_610_ = v___y_709_;
v___y_611_ = v___y_710_;
v___y_612_ = v___y_711_;
v___y_613_ = v___y_712_;
v___y_614_ = v___y_713_;
v___y_615_ = v___y_714_;
v___y_616_ = v___y_715_;
v___y_617_ = v___y_716_;
goto v___jp_606_;
}
else
{
uint8_t v_tag_735_; 
lean_dec(v_val_727_);
lean_dec_ref(v___y_709_);
lean_dec_ref(v_e_594_);
v_tag_735_ = 1;
struct lean_results_1 _res = {v___y_733_, v_tag_735_};
return _res;
}
}
}
}
else
{
uint8_t v___x_736_; uint8_t v_tag_737_; lean_object* v___x_738_; 
lean_dec(v___y_721_);
lean_dec_ref(v___y_709_);
lean_dec_ref(v_e_594_);
v___x_736_ = 0;
v_tag_737_ = 0;
v___x_738_ = lean_box(v___x_736_);
struct lean_results_1 _res = {v___x_738_, v_tag_737_};
return _res;
}
}
else
{
uint8_t v_tag_739_; 
lean_dec_ref(v___y_709_);
lean_dec_ref(v_e_594_);
v_tag_739_ = 1;
struct lean_results_1 _res = {v___y_721_, v_tag_739_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead___boxed(lean_object* v_e_751_, lean_object* v_a_752_, lean_object* v_a_753_, lean_object* v_a_754_, lean_object* v_a_755_, lean_object* v_a_756_, lean_object* v_a_757_, lean_object* v_a_758_, lean_object* v_a_759_, lean_object* v_a_760_, lean_object* v_a_761_, lean_object* v_a_762_){
_start:
{
lean_object* v_res_763_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead(v_e_751_, v_a_752_, v_a_753_, v_a_754_, v_a_755_, v_a_756_, v_a_757_, v_a_758_, v_a_759_, v_a_760_, v_a_761_);
v_res_763_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_763_, 0, _res.v0);
}
lean_dec(v_a_761_);
lean_dec_ref(v_a_760_);
lean_dec(v_a_759_);
lean_dec_ref(v_a_758_);
lean_dec(v_a_757_);
lean_dec_ref(v_a_756_);
lean_dec(v_a_755_);
lean_dec_ref(v_a_754_);
lean_dec(v_a_753_);
lean_dec(v_a_752_);
return v_res_763_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__2(lean_object* v_cls_764_, lean_object* v_msg_765_, lean_object* v___y_766_, lean_object* v___y_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_, lean_object* v___y_774_, lean_object* v___y_775_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__2___redArg(v_cls_764_, v_msg_765_, v___y_772_, v___y_773_, v___y_774_, v___y_775_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__2___boxed(lean_object* v_cls_779_, lean_object* v_msg_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_){
_start:
{
lean_object* v_res_792_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead_spec__2(v_cls_779_, v_msg_780_, v___y_781_, v___y_782_, v___y_783_, v___y_784_, v___y_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_, v___y_790_);
v_res_792_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_792_, 0, _res.v0);
}
lean_dec(v___y_790_);
lean_dec_ref(v___y_789_);
lean_dec(v___y_788_);
lean_dec_ref(v___y_787_);
lean_dec(v___y_786_);
lean_dec_ref(v___y_785_);
lean_dec(v___y_784_);
lean_dec_ref(v___y_783_);
lean_dec(v___y_782_);
lean_dec(v___y_781_);
return v_res_792_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_lookahead_spec__0___redArg(uint8_t v___x_793_, lean_object* v_as_x27_794_, lean_object* v_b_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_){
_start:
{
if (!lean_is_scalar(v_as_x27_794_))
{
lean_object* v_snd_808_; lean_object* v___x_810_; uint8_t v_isShared_811_; uint8_t v_isSharedCheck_888_; 
v_snd_808_ = lean_ctor_get(v_b_795_, 1);
v_isSharedCheck_888_ = !lean_is_exclusive(v_b_795_);
if (v_isSharedCheck_888_ == 0)
{
lean_object* v_unused_889_; 
v_unused_889_ = lean_ctor_get(v_b_795_, 0);
lean_dec(v_unused_889_);
v___x_810_ = v_b_795_;
v_isShared_811_ = v_isSharedCheck_888_;
goto v_resetjp_809_;
}
else
{
lean_inc(v_snd_808_);
lean_dec(v_b_795_);
v___x_810_ = lean_box(0);
v_isShared_811_ = v_isSharedCheck_888_;
goto v_resetjp_809_;
}
v_resetjp_809_:
{
lean_object* v_head_812_; lean_object* v_tail_813_; lean_object* v_fst_814_; lean_object* v_snd_815_; lean_object* v___x_817_; uint8_t v_isShared_818_; uint8_t v_isSharedCheck_887_; 
v_head_812_ = lean_ctor_get(v_as_x27_794_, 0);
v_tail_813_ = lean_ctor_get(v_as_x27_794_, 1);
v_fst_814_ = lean_ctor_get(v_snd_808_, 0);
v_snd_815_ = lean_ctor_get(v_snd_808_, 1);
v_isSharedCheck_887_ = !lean_is_exclusive(v_snd_808_);
if (v_isSharedCheck_887_ == 0)
{
v___x_817_ = v_snd_808_;
v_isShared_818_ = v_isSharedCheck_887_;
goto v_resetjp_816_;
}
else
{
lean_inc(v_snd_815_);
lean_inc(v_fst_814_);
lean_dec(v_snd_808_);
v___x_817_ = lean_box(0);
v_isShared_818_ = v_isSharedCheck_887_;
goto v_resetjp_816_;
}
v_resetjp_816_:
{
lean_object* v___x_819_; lean_object* v___y_820_; uint8_t v___y_821_; 
v___x_819_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isInconsistent___redArg(v___y_796_);
v___y_820_ = _res.v0;
v___y_821_ = _res.v1;
}
if (v___y_821_ == 0)
{
uint8_t v___x_822_; 
v___x_822_ = lean_unbox(v___y_820_);
lean_dec(v___y_820_);
if (v___x_822_ == 0)
{
lean_object* v___y_823_; uint8_t v___y_824_; 
lean_inc(v_head_812_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_checkSplitStatus(v_head_812_, v___y_796_, v___y_797_, v___y_798_, v___y_799_, v___y_800_, v___y_801_, v___y_802_, v___y_803_, v___y_804_, v___y_805_);
v___y_823_ = _res.v0;
v___y_824_ = _res.v1;
}
if (v___y_824_ == 0)
{
if (!lean_is_scalar(v___y_823_))
{
uint8_t v_tryPostpone_843_; 
v_tryPostpone_843_ = lean_ctor_get_uint8(v___y_823_, sizeof(void*)*1 + 1);
lean_dec_ref_known(v___y_823_, 1);
if (v_tryPostpone_843_ == 0)
{
lean_object* v___x_844_; lean_object* v___y_845_; uint8_t v___y_846_; 
v___x_844_ = l_Lean_Meta_Grind_SplitInfo_getExpr(v_head_812_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_tryLookahead(v___x_844_, v___y_796_, v___y_797_, v___y_798_, v___y_799_, v___y_800_, v___y_801_, v___y_802_, v___y_803_, v___y_804_, v___y_805_);
v___y_845_ = _res.v0;
v___y_846_ = _res.v1;
}
if (v___y_846_ == 0)
{
uint8_t v___x_847_; 
v___x_847_ = lean_unbox(v___y_845_);
lean_dec(v___y_845_);
if (v___x_847_ == 0)
{
lean_object* v___x_848_; lean_object* v___x_850_; 
lean_inc(v_head_812_);
v___x_848_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_848_, 0, v_head_812_);
lean_ctor_set(v___x_848_, 1, v_fst_814_);
if (v_isShared_818_ == 0)
{
lean_ctor_set(v___x_817_, 0, v___x_848_);
v___x_850_ = v___x_817_;
goto v_reusejp_849_;
}
else
{
lean_object* v_reuseFailAlloc_856_; 
v_reuseFailAlloc_856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_856_, 0, v___x_848_);
lean_ctor_set(v_reuseFailAlloc_856_, 1, v_snd_815_);
v___x_850_ = v_reuseFailAlloc_856_;
goto v_reusejp_849_;
}
v_reusejp_849_:
{
lean_object* v___x_852_; 
if (v_isShared_811_ == 0)
{
lean_ctor_set(v___x_810_, 1, v___x_850_);
lean_ctor_set(v___x_810_, 0, v___x_819_);
v___x_852_ = v___x_810_;
goto v_reusejp_851_;
}
else
{
lean_object* v_reuseFailAlloc_855_; 
v_reuseFailAlloc_855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_855_, 0, v___x_819_);
lean_ctor_set(v_reuseFailAlloc_855_, 1, v___x_850_);
v___x_852_ = v_reuseFailAlloc_855_;
goto v_reusejp_851_;
}
v_reusejp_851_:
{
v_as_x27_794_ = v_tail_813_;
v_b_795_ = v___x_852_;
goto _start;
}
}
}
else
{
lean_object* v___x_857_; lean_object* v___x_859_; 
lean_dec(v_snd_815_);
v___x_857_ = lean_box(v___x_793_);
if (v_isShared_818_ == 0)
{
lean_ctor_set(v___x_817_, 1, v___x_857_);
v___x_859_ = v___x_817_;
goto v_reusejp_858_;
}
else
{
lean_object* v_reuseFailAlloc_865_; 
v_reuseFailAlloc_865_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_865_, 0, v_fst_814_);
lean_ctor_set(v_reuseFailAlloc_865_, 1, v___x_857_);
v___x_859_ = v_reuseFailAlloc_865_;
goto v_reusejp_858_;
}
v_reusejp_858_:
{
lean_object* v___x_861_; 
if (v_isShared_811_ == 0)
{
lean_ctor_set(v___x_810_, 1, v___x_859_);
lean_ctor_set(v___x_810_, 0, v___x_819_);
v___x_861_ = v___x_810_;
goto v_reusejp_860_;
}
else
{
lean_object* v_reuseFailAlloc_864_; 
v_reuseFailAlloc_864_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_864_, 0, v___x_819_);
lean_ctor_set(v_reuseFailAlloc_864_, 1, v___x_859_);
v___x_861_ = v_reuseFailAlloc_864_;
goto v_reusejp_860_;
}
v_reusejp_860_:
{
v_as_x27_794_ = v_tail_813_;
v_b_795_ = v___x_861_;
goto _start;
}
}
}
}
else
{
uint8_t v_tag_866_; 
lean_del_object(v___x_817_);
lean_dec(v_snd_815_);
lean_dec(v_fst_814_);
lean_del_object(v___x_810_);
v_tag_866_ = 1;
struct lean_results_1 _res = {v___y_845_, v_tag_866_};
return _res;
}
}
else
{
lean_object* v___x_867_; lean_object* v___x_869_; 
lean_inc(v_head_812_);
v___x_867_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_867_, 0, v_head_812_);
lean_ctor_set(v___x_867_, 1, v_fst_814_);
if (v_isShared_818_ == 0)
{
lean_ctor_set(v___x_817_, 0, v___x_867_);
v___x_869_ = v___x_817_;
goto v_reusejp_868_;
}
else
{
lean_object* v_reuseFailAlloc_875_; 
v_reuseFailAlloc_875_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_875_, 0, v___x_867_);
lean_ctor_set(v_reuseFailAlloc_875_, 1, v_snd_815_);
v___x_869_ = v_reuseFailAlloc_875_;
goto v_reusejp_868_;
}
v_reusejp_868_:
{
lean_object* v___x_871_; 
if (v_isShared_811_ == 0)
{
lean_ctor_set(v___x_810_, 1, v___x_869_);
lean_ctor_set(v___x_810_, 0, v___x_819_);
v___x_871_ = v___x_810_;
goto v_reusejp_870_;
}
else
{
lean_object* v_reuseFailAlloc_874_; 
v_reuseFailAlloc_874_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_874_, 0, v___x_819_);
lean_ctor_set(v_reuseFailAlloc_874_, 1, v___x_869_);
v___x_871_ = v_reuseFailAlloc_874_;
goto v_reusejp_870_;
}
v_reusejp_870_:
{
v_as_x27_794_ = v_tail_813_;
v_b_795_ = v___x_871_;
goto _start;
}
}
}
}
else
switch(lean_unbox(v___y_823_))
{
case 0:
{
lean_object* v___x_825_; lean_object* v___x_827_; 
lean_dec(v_snd_815_);
v___x_825_ = lean_box(v___x_793_);
if (v_isShared_818_ == 0)
{
lean_ctor_set(v___x_817_, 1, v___x_825_);
v___x_827_ = v___x_817_;
goto v_reusejp_826_;
}
else
{
lean_object* v_reuseFailAlloc_833_; 
v_reuseFailAlloc_833_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_833_, 0, v_fst_814_);
lean_ctor_set(v_reuseFailAlloc_833_, 1, v___x_825_);
v___x_827_ = v_reuseFailAlloc_833_;
goto v_reusejp_826_;
}
v_reusejp_826_:
{
lean_object* v___x_829_; 
if (v_isShared_811_ == 0)
{
lean_ctor_set(v___x_810_, 1, v___x_827_);
lean_ctor_set(v___x_810_, 0, v___x_819_);
v___x_829_ = v___x_810_;
goto v_reusejp_828_;
}
else
{
lean_object* v_reuseFailAlloc_832_; 
v_reuseFailAlloc_832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_832_, 0, v___x_819_);
lean_ctor_set(v_reuseFailAlloc_832_, 1, v___x_827_);
v___x_829_ = v_reuseFailAlloc_832_;
goto v_reusejp_828_;
}
v_reusejp_828_:
{
v_as_x27_794_ = v_tail_813_;
v_b_795_ = v___x_829_;
goto _start;
}
}
}
case 1:
{
lean_object* v___x_834_; lean_object* v___x_836_; 
lean_inc(v_head_812_);
v___x_834_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_834_, 0, v_head_812_);
lean_ctor_set(v___x_834_, 1, v_fst_814_);
if (v_isShared_818_ == 0)
{
lean_ctor_set(v___x_817_, 0, v___x_834_);
v___x_836_ = v___x_817_;
goto v_reusejp_835_;
}
else
{
lean_object* v_reuseFailAlloc_842_; 
v_reuseFailAlloc_842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_842_, 0, v___x_834_);
lean_ctor_set(v_reuseFailAlloc_842_, 1, v_snd_815_);
v___x_836_ = v_reuseFailAlloc_842_;
goto v_reusejp_835_;
}
v_reusejp_835_:
{
lean_object* v___x_838_; 
if (v_isShared_811_ == 0)
{
lean_ctor_set(v___x_810_, 1, v___x_836_);
lean_ctor_set(v___x_810_, 0, v___x_819_);
v___x_838_ = v___x_810_;
goto v_reusejp_837_;
}
else
{
lean_object* v_reuseFailAlloc_841_; 
v_reuseFailAlloc_841_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_841_, 0, v___x_819_);
lean_ctor_set(v_reuseFailAlloc_841_, 1, v___x_836_);
v___x_838_ = v_reuseFailAlloc_841_;
goto v_reusejp_837_;
}
v_reusejp_837_:
{
v_as_x27_794_ = v_tail_813_;
v_b_795_ = v___x_838_;
goto _start;
}
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_876_; 
lean_del_object(v___x_817_);
lean_dec(v_snd_815_);
lean_dec(v_fst_814_);
lean_del_object(v___x_810_);
v_tag_876_ = 1;
struct lean_results_1 _res = {v___y_823_, v_tag_876_};
return _res;
}
}
else
{
lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_880_; 
v___x_877_ = lean_box(v___x_793_);
v___x_878_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_878_, 0, v___x_877_);
if (v_isShared_818_ == 0)
{
v___x_880_ = v___x_817_;
goto v_reusejp_879_;
}
else
{
lean_object* v_reuseFailAlloc_885_; 
v_reuseFailAlloc_885_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_885_, 0, v_fst_814_);
lean_ctor_set(v_reuseFailAlloc_885_, 1, v_snd_815_);
v___x_880_ = v_reuseFailAlloc_885_;
goto v_reusejp_879_;
}
v_reusejp_879_:
{
lean_object* v___x_882_; 
if (v_isShared_811_ == 0)
{
lean_ctor_set(v___x_810_, 1, v___x_880_);
lean_ctor_set(v___x_810_, 0, v___x_878_);
v___x_882_ = v___x_810_;
goto v_reusejp_881_;
}
else
{
lean_object* v_reuseFailAlloc_884_; 
v_reuseFailAlloc_884_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_884_, 0, v___x_878_);
lean_ctor_set(v_reuseFailAlloc_884_, 1, v___x_880_);
v___x_882_ = v_reuseFailAlloc_884_;
goto v_reusejp_881_;
}
v_reusejp_881_:
{
uint8_t v_tag_883_; 
v_tag_883_ = 0;
struct lean_results_1 _res = {v___x_882_, v_tag_883_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_886_; 
lean_del_object(v___x_817_);
lean_dec(v_snd_815_);
lean_dec(v_fst_814_);
lean_del_object(v___x_810_);
v_tag_886_ = 1;
struct lean_results_1 _res = {v___y_820_, v_tag_886_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_807_; 
v_tag_807_ = 0;
struct lean_results_1 _res = {v_b_795_, v_tag_807_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_lookahead_spec__0___redArg___boxed(lean_object* v___x_890_, lean_object* v_as_x27_891_, lean_object* v_b_892_, lean_object* v___y_893_, lean_object* v___y_894_, lean_object* v___y_895_, lean_object* v___y_896_, lean_object* v___y_897_, lean_object* v___y_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_, lean_object* v___y_902_, lean_object* v___y_903_){
_start:
{
uint8_t v___x_31092__boxed_904_; lean_object* v_res_905_; 
v___x_31092__boxed_904_ = lean_unbox(v___x_890_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_lookahead_spec__0___redArg(v___x_31092__boxed_904_, v_as_x27_891_, v_b_892_, v___y_893_, v___y_894_, v___y_895_, v___y_896_, v___y_897_, v___y_898_, v___y_899_, v___y_900_, v___y_901_, v___y_902_);
v_res_905_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_905_, 0, _res.v0);
}
lean_dec(v___y_902_);
lean_dec_ref(v___y_901_);
lean_dec(v___y_900_);
lean_dec_ref(v___y_899_);
lean_dec(v___y_898_);
lean_dec_ref(v___y_897_);
lean_dec(v___y_896_);
lean_dec_ref(v___y_895_);
lean_dec(v___y_894_);
lean_dec(v___y_893_);
lean_dec(v_as_x27_891_);
return v_res_905_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_lookahead(lean_object* v_a_906_, lean_object* v_a_907_, lean_object* v_a_908_, lean_object* v_a_909_, lean_object* v_a_910_, lean_object* v_a_911_, lean_object* v_a_912_, lean_object* v_a_913_, lean_object* v_a_914_, lean_object* v_a_915_){
_start:
{
lean_object* v___y_917_; uint8_t v___y_918_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_908_);
v___y_917_ = _res.v0;
v___y_918_ = _res.v1;
}
if (v___y_918_ == 0)
{
uint8_t v_lookahead_919_; 
v_lookahead_919_ = lean_ctor_get_uint8(v___y_917_, sizeof(void*)*19 + 15);
lean_dec(v___y_917_);
if (v_lookahead_919_ == 0)
{
uint8_t v_tag_920_; lean_object* v___x_921_; 
v_tag_920_ = 0;
v___x_921_ = lean_box(v_lookahead_919_);
struct lean_results_1 _res = {v___x_921_, v_tag_920_};
return _res;
}
else
{
lean_object* v___x_922_; lean_object* v_toGoalState_923_; lean_object* v___x_925_; uint8_t v_isShared_926_; uint8_t v_isSharedCheck_1083_; 
v___x_922_ = lean_st_ref_get(v_a_906_);
v_toGoalState_923_ = lean_ctor_get(v___x_922_, 0);
v_isSharedCheck_1083_ = !lean_is_exclusive(v___x_922_);
if (v_isSharedCheck_1083_ == 0)
{
lean_object* v_unused_1084_; 
v_unused_1084_ = lean_ctor_get(v___x_922_, 1);
lean_dec(v_unused_1084_);
v___x_925_ = v___x_922_;
v_isShared_926_ = v_isSharedCheck_1083_;
goto v_resetjp_924_;
}
else
{
lean_inc(v_toGoalState_923_);
lean_dec(v___x_922_);
v___x_925_ = lean_box(0);
v_isShared_926_ = v_isSharedCheck_1083_;
goto v_resetjp_924_;
}
v_resetjp_924_:
{
lean_object* v_split_927_; lean_object* v_lookaheads_928_; uint8_t v___x_929_; 
v_split_927_ = lean_ctor_get(v_toGoalState_923_, 16);
lean_inc_ref(v_split_927_);
lean_dec_ref(v_toGoalState_923_);
v_lookaheads_928_ = lean_ctor_get(v_split_927_, 4);
lean_inc(v_lookaheads_928_);
lean_dec_ref(v_split_927_);
v___x_929_ = l_List_isEmpty___redArg(v_lookaheads_928_);
lean_dec(v_lookaheads_928_);
if (v___x_929_ == 0)
{
lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v_toGoalState_932_; lean_object* v___x_934_; uint8_t v_isShared_935_; uint8_t v_isSharedCheck_1078_; 
v___x_930_ = lean_box(0);
v___x_931_ = lean_st_ref_get(v_a_906_);
v_toGoalState_932_ = lean_ctor_get(v___x_931_, 0);
v_isSharedCheck_1078_ = !lean_is_exclusive(v___x_931_);
if (v_isSharedCheck_1078_ == 0)
{
lean_object* v_unused_1079_; 
v_unused_1079_ = lean_ctor_get(v___x_931_, 1);
lean_dec(v_unused_1079_);
v___x_934_ = v___x_931_;
v_isShared_935_ = v_isSharedCheck_1078_;
goto v_resetjp_933_;
}
else
{
lean_inc(v_toGoalState_932_);
lean_dec(v___x_931_);
v___x_934_ = lean_box(0);
v_isShared_935_ = v_isSharedCheck_1078_;
goto v_resetjp_933_;
}
v_resetjp_933_:
{
lean_object* v_split_936_; lean_object* v_lookaheads_937_; lean_object* v___x_938_; lean_object* v_toGoalState_939_; lean_object* v_split_940_; lean_object* v_mvarId_941_; lean_object* v___x_943_; uint8_t v_isShared_944_; uint8_t v_isSharedCheck_1076_; 
v_split_936_ = lean_ctor_get(v_toGoalState_932_, 16);
lean_inc_ref(v_split_936_);
lean_dec_ref(v_toGoalState_932_);
v_lookaheads_937_ = lean_ctor_get(v_split_936_, 4);
lean_inc(v_lookaheads_937_);
lean_dec_ref(v_split_936_);
v___x_938_ = lean_st_ref_take(v_a_906_);
v_toGoalState_939_ = lean_ctor_get(v___x_938_, 0);
lean_inc_ref(v_toGoalState_939_);
v_split_940_ = lean_ctor_get(v_toGoalState_939_, 16);
lean_inc_ref(v_split_940_);
v_mvarId_941_ = lean_ctor_get(v___x_938_, 1);
v_isSharedCheck_1076_ = !lean_is_exclusive(v___x_938_);
if (v_isSharedCheck_1076_ == 0)
{
lean_object* v_unused_1077_; 
v_unused_1077_ = lean_ctor_get(v___x_938_, 0);
lean_dec(v_unused_1077_);
v___x_943_ = v___x_938_;
v_isShared_944_ = v_isSharedCheck_1076_;
goto v_resetjp_942_;
}
else
{
lean_inc(v_mvarId_941_);
lean_dec(v___x_938_);
v___x_943_ = lean_box(0);
v_isShared_944_ = v_isSharedCheck_1076_;
goto v_resetjp_942_;
}
v_resetjp_942_:
{
lean_object* v_nextDeclIdx_945_; lean_object* v_enodeMap_946_; lean_object* v_exprs_947_; lean_object* v_parents_948_; lean_object* v_congrTable_949_; lean_object* v_appMap_950_; lean_object* v_indicesFound_951_; lean_object* v_toProcess_952_; lean_object* v_internalizing_953_; uint8_t v_inconsistent_954_; lean_object* v_nextIdx_955_; lean_object* v_newRawFacts_956_; lean_object* v_facts_957_; lean_object* v_extThms_958_; lean_object* v_numExtInstances_959_; lean_object* v_ematch_960_; lean_object* v_inj_961_; lean_object* v_clean_962_; lean_object* v_sstates_963_; lean_object* v_goalStack_964_; uint64_t v_introBase_965_; lean_object* v_numIntros_966_; lean_object* v_relevance_967_; lean_object* v___x_969_; uint8_t v_isShared_970_; uint8_t v_isSharedCheck_1074_; 
v_nextDeclIdx_945_ = lean_ctor_get(v_toGoalState_939_, 0);
v_enodeMap_946_ = lean_ctor_get(v_toGoalState_939_, 1);
v_exprs_947_ = lean_ctor_get(v_toGoalState_939_, 2);
v_parents_948_ = lean_ctor_get(v_toGoalState_939_, 3);
v_congrTable_949_ = lean_ctor_get(v_toGoalState_939_, 4);
v_appMap_950_ = lean_ctor_get(v_toGoalState_939_, 5);
v_indicesFound_951_ = lean_ctor_get(v_toGoalState_939_, 6);
v_toProcess_952_ = lean_ctor_get(v_toGoalState_939_, 7);
v_internalizing_953_ = lean_ctor_get(v_toGoalState_939_, 8);
v_inconsistent_954_ = lean_ctor_get_uint8(v_toGoalState_939_, sizeof(void*)*22 + 8);
v_nextIdx_955_ = lean_ctor_get(v_toGoalState_939_, 9);
v_newRawFacts_956_ = lean_ctor_get(v_toGoalState_939_, 10);
v_facts_957_ = lean_ctor_get(v_toGoalState_939_, 11);
v_extThms_958_ = lean_ctor_get(v_toGoalState_939_, 12);
v_numExtInstances_959_ = lean_ctor_get(v_toGoalState_939_, 13);
v_ematch_960_ = lean_ctor_get(v_toGoalState_939_, 14);
v_inj_961_ = lean_ctor_get(v_toGoalState_939_, 15);
v_clean_962_ = lean_ctor_get(v_toGoalState_939_, 17);
v_sstates_963_ = lean_ctor_get(v_toGoalState_939_, 18);
v_goalStack_964_ = lean_ctor_get(v_toGoalState_939_, 19);
v_introBase_965_ = lean_ctor_get_uint64(v_toGoalState_939_, sizeof(void*)*22);
v_numIntros_966_ = lean_ctor_get(v_toGoalState_939_, 20);
v_relevance_967_ = lean_ctor_get(v_toGoalState_939_, 21);
v_isSharedCheck_1074_ = !lean_is_exclusive(v_toGoalState_939_);
if (v_isSharedCheck_1074_ == 0)
{
lean_object* v_unused_1075_; 
v_unused_1075_ = lean_ctor_get(v_toGoalState_939_, 16);
lean_dec(v_unused_1075_);
v___x_969_ = v_toGoalState_939_;
v_isShared_970_ = v_isSharedCheck_1074_;
goto v_resetjp_968_;
}
else
{
lean_inc(v_relevance_967_);
lean_inc(v_numIntros_966_);
lean_inc(v_goalStack_964_);
lean_inc(v_sstates_963_);
lean_inc(v_clean_962_);
lean_inc(v_inj_961_);
lean_inc(v_ematch_960_);
lean_inc(v_numExtInstances_959_);
lean_inc(v_extThms_958_);
lean_inc(v_facts_957_);
lean_inc(v_newRawFacts_956_);
lean_inc(v_nextIdx_955_);
lean_inc(v_internalizing_953_);
lean_inc(v_toProcess_952_);
lean_inc(v_indicesFound_951_);
lean_inc(v_appMap_950_);
lean_inc(v_congrTable_949_);
lean_inc(v_parents_948_);
lean_inc(v_exprs_947_);
lean_inc(v_enodeMap_946_);
lean_inc(v_nextDeclIdx_945_);
lean_dec(v_toGoalState_939_);
v___x_969_ = lean_box(0);
v_isShared_970_ = v_isSharedCheck_1074_;
goto v_resetjp_968_;
}
v_resetjp_968_:
{
lean_object* v_candidates_971_; lean_object* v_added_972_; lean_object* v_resolved_973_; lean_object* v_trace_974_; lean_object* v_argPosMap_975_; lean_object* v_argsAt_976_; lean_object* v___x_978_; uint8_t v_isShared_979_; uint8_t v_isSharedCheck_1072_; 
v_candidates_971_ = lean_ctor_get(v_split_940_, 0);
v_added_972_ = lean_ctor_get(v_split_940_, 1);
v_resolved_973_ = lean_ctor_get(v_split_940_, 2);
v_trace_974_ = lean_ctor_get(v_split_940_, 3);
v_argPosMap_975_ = lean_ctor_get(v_split_940_, 5);
v_argsAt_976_ = lean_ctor_get(v_split_940_, 6);
v_isSharedCheck_1072_ = !lean_is_exclusive(v_split_940_);
if (v_isSharedCheck_1072_ == 0)
{
lean_object* v_unused_1073_; 
v_unused_1073_ = lean_ctor_get(v_split_940_, 4);
lean_dec(v_unused_1073_);
v___x_978_ = v_split_940_;
v_isShared_979_ = v_isSharedCheck_1072_;
goto v_resetjp_977_;
}
else
{
lean_inc(v_argsAt_976_);
lean_inc(v_argPosMap_975_);
lean_inc(v_trace_974_);
lean_inc(v_resolved_973_);
lean_inc(v_added_972_);
lean_inc(v_candidates_971_);
lean_dec(v_split_940_);
v___x_978_ = lean_box(0);
v_isShared_979_ = v_isSharedCheck_1072_;
goto v_resetjp_977_;
}
v_resetjp_977_:
{
lean_object* v___x_981_; 
if (v_isShared_979_ == 0)
{
lean_ctor_set(v___x_978_, 4, v___x_930_);
v___x_981_ = v___x_978_;
goto v_reusejp_980_;
}
else
{
lean_object* v_reuseFailAlloc_1071_; 
v_reuseFailAlloc_1071_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_1071_, 0, v_candidates_971_);
lean_ctor_set(v_reuseFailAlloc_1071_, 1, v_added_972_);
lean_ctor_set(v_reuseFailAlloc_1071_, 2, v_resolved_973_);
lean_ctor_set(v_reuseFailAlloc_1071_, 3, v_trace_974_);
lean_ctor_set(v_reuseFailAlloc_1071_, 4, v___x_930_);
lean_ctor_set(v_reuseFailAlloc_1071_, 5, v_argPosMap_975_);
lean_ctor_set(v_reuseFailAlloc_1071_, 6, v_argsAt_976_);
v___x_981_ = v_reuseFailAlloc_1071_;
goto v_reusejp_980_;
}
v_reusejp_980_:
{
lean_object* v___x_983_; 
if (v_isShared_970_ == 0)
{
lean_ctor_set(v___x_969_, 16, v___x_981_);
v___x_983_ = v___x_969_;
goto v_reusejp_982_;
}
else
{
lean_object* v_reuseFailAlloc_1070_; 
v_reuseFailAlloc_1070_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_1070_, 0, v_nextDeclIdx_945_);
lean_ctor_set(v_reuseFailAlloc_1070_, 1, v_enodeMap_946_);
lean_ctor_set(v_reuseFailAlloc_1070_, 2, v_exprs_947_);
lean_ctor_set(v_reuseFailAlloc_1070_, 3, v_parents_948_);
lean_ctor_set(v_reuseFailAlloc_1070_, 4, v_congrTable_949_);
lean_ctor_set(v_reuseFailAlloc_1070_, 5, v_appMap_950_);
lean_ctor_set(v_reuseFailAlloc_1070_, 6, v_indicesFound_951_);
lean_ctor_set(v_reuseFailAlloc_1070_, 7, v_toProcess_952_);
lean_ctor_set(v_reuseFailAlloc_1070_, 8, v_internalizing_953_);
lean_ctor_set(v_reuseFailAlloc_1070_, 9, v_nextIdx_955_);
lean_ctor_set(v_reuseFailAlloc_1070_, 10, v_newRawFacts_956_);
lean_ctor_set(v_reuseFailAlloc_1070_, 11, v_facts_957_);
lean_ctor_set(v_reuseFailAlloc_1070_, 12, v_extThms_958_);
lean_ctor_set(v_reuseFailAlloc_1070_, 13, v_numExtInstances_959_);
lean_ctor_set(v_reuseFailAlloc_1070_, 14, v_ematch_960_);
lean_ctor_set(v_reuseFailAlloc_1070_, 15, v_inj_961_);
lean_ctor_set(v_reuseFailAlloc_1070_, 16, v___x_981_);
lean_ctor_set(v_reuseFailAlloc_1070_, 17, v_clean_962_);
lean_ctor_set(v_reuseFailAlloc_1070_, 18, v_sstates_963_);
lean_ctor_set(v_reuseFailAlloc_1070_, 19, v_goalStack_964_);
lean_ctor_set(v_reuseFailAlloc_1070_, 20, v_numIntros_966_);
lean_ctor_set(v_reuseFailAlloc_1070_, 21, v_relevance_967_);
lean_ctor_set_uint8(v_reuseFailAlloc_1070_, sizeof(void*)*22 + 8, v_inconsistent_954_);
lean_ctor_set_uint64(v_reuseFailAlloc_1070_, sizeof(void*)*22, v_introBase_965_);
v___x_983_ = v_reuseFailAlloc_1070_;
goto v_reusejp_982_;
}
v_reusejp_982_:
{
lean_object* v___x_985_; 
if (v_isShared_944_ == 0)
{
lean_ctor_set(v___x_943_, 0, v___x_983_);
v___x_985_ = v___x_943_;
goto v_reusejp_984_;
}
else
{
lean_object* v_reuseFailAlloc_1069_; 
v_reuseFailAlloc_1069_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1069_, 0, v___x_983_);
lean_ctor_set(v_reuseFailAlloc_1069_, 1, v_mvarId_941_);
v___x_985_ = v_reuseFailAlloc_1069_;
goto v_reusejp_984_;
}
v_reusejp_984_:
{
lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_990_; 
v___x_986_ = lean_st_ref_put(v_a_906_, v___x_985_);
v___x_987_ = lean_box(0);
v___x_988_ = lean_box(v___x_929_);
if (v_isShared_935_ == 0)
{
lean_ctor_set(v___x_934_, 1, v___x_988_);
lean_ctor_set(v___x_934_, 0, v___x_930_);
v___x_990_ = v___x_934_;
goto v_reusejp_989_;
}
else
{
lean_object* v_reuseFailAlloc_1068_; 
v_reuseFailAlloc_1068_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1068_, 0, v___x_930_);
lean_ctor_set(v_reuseFailAlloc_1068_, 1, v___x_988_);
v___x_990_ = v_reuseFailAlloc_1068_;
goto v_reusejp_989_;
}
v_reusejp_989_:
{
lean_object* v___x_992_; 
if (v_isShared_926_ == 0)
{
lean_ctor_set(v___x_925_, 1, v___x_990_);
lean_ctor_set(v___x_925_, 0, v___x_987_);
v___x_992_ = v___x_925_;
goto v_reusejp_991_;
}
else
{
lean_object* v_reuseFailAlloc_1067_; 
v_reuseFailAlloc_1067_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1067_, 0, v___x_987_);
lean_ctor_set(v_reuseFailAlloc_1067_, 1, v___x_990_);
v___x_992_ = v_reuseFailAlloc_1067_;
goto v_reusejp_991_;
}
v_reusejp_991_:
{
lean_object* v___y_993_; uint8_t v___y_994_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_lookahead_spec__0___redArg(v_lookahead_919_, v_lookaheads_937_, v___x_992_, v_a_906_, v_a_907_, v_a_908_, v_a_909_, v_a_910_, v_a_911_, v_a_912_, v_a_913_, v_a_914_, v_a_915_);
v___y_993_ = _res.v0;
v___y_994_ = _res.v1;
}
lean_dec(v_lookaheads_937_);
if (v___y_994_ == 0)
{
lean_object* v_fst_995_; 
v_fst_995_ = lean_ctor_get(v___y_993_, 0);
if (!lean_is_scalar(v_fst_995_))
{
lean_object* v_val_1064_; uint8_t v_tag_1065_; 
lean_inc_ref(v_fst_995_);
lean_dec(v___y_993_);
v_val_1064_ = lean_ctor_get(v_fst_995_, 0);
lean_inc(v_val_1064_);
lean_dec_ref_known(v_fst_995_, 1);
v_tag_1065_ = 0;
struct lean_results_1 _res = {v_val_1064_, v_tag_1065_};
return _res;
}
else
{
lean_object* v_snd_996_; lean_object* v_snd_997_; uint8_t v___x_998_; 
v_snd_996_ = lean_ctor_get(v___y_993_, 1);
lean_inc(v_snd_996_);
lean_dec(v___y_993_);
v_snd_997_ = lean_ctor_get(v_snd_996_, 1);
v___x_998_ = lean_unbox(v_snd_997_);
if (v___x_998_ == 0)
{
uint8_t v_tag_999_; lean_object* v___x_1000_; 
lean_dec(v_snd_996_);
v_tag_999_ = 0;
v___x_1000_ = lean_box(v___x_929_);
struct lean_results_1 _res = {v___x_1000_, v_tag_999_};
return _res;
}
else
{
lean_object* v_fst_1001_; lean_object* v___x_1002_; lean_object* v_toGoalState_1003_; lean_object* v_split_1004_; lean_object* v_mvarId_1005_; lean_object* v___x_1007_; uint8_t v_isShared_1008_; uint8_t v_isSharedCheck_1062_; 
v_fst_1001_ = lean_ctor_get(v_snd_996_, 0);
lean_inc(v_fst_1001_);
lean_dec(v_snd_996_);
v___x_1002_ = lean_st_ref_take(v_a_906_);
v_toGoalState_1003_ = lean_ctor_get(v___x_1002_, 0);
lean_inc_ref(v_toGoalState_1003_);
v_split_1004_ = lean_ctor_get(v_toGoalState_1003_, 16);
lean_inc_ref(v_split_1004_);
v_mvarId_1005_ = lean_ctor_get(v___x_1002_, 1);
v_isSharedCheck_1062_ = !lean_is_exclusive(v___x_1002_);
if (v_isSharedCheck_1062_ == 0)
{
lean_object* v_unused_1063_; 
v_unused_1063_ = lean_ctor_get(v___x_1002_, 0);
lean_dec(v_unused_1063_);
v___x_1007_ = v___x_1002_;
v_isShared_1008_ = v_isSharedCheck_1062_;
goto v_resetjp_1006_;
}
else
{
lean_inc(v_mvarId_1005_);
lean_dec(v___x_1002_);
v___x_1007_ = lean_box(0);
v_isShared_1008_ = v_isSharedCheck_1062_;
goto v_resetjp_1006_;
}
v_resetjp_1006_:
{
lean_object* v_nextDeclIdx_1009_; lean_object* v_enodeMap_1010_; lean_object* v_exprs_1011_; lean_object* v_parents_1012_; lean_object* v_congrTable_1013_; lean_object* v_appMap_1014_; lean_object* v_indicesFound_1015_; lean_object* v_toProcess_1016_; lean_object* v_internalizing_1017_; uint8_t v_inconsistent_1018_; lean_object* v_nextIdx_1019_; lean_object* v_newRawFacts_1020_; lean_object* v_facts_1021_; lean_object* v_extThms_1022_; lean_object* v_numExtInstances_1023_; lean_object* v_ematch_1024_; lean_object* v_inj_1025_; lean_object* v_clean_1026_; lean_object* v_sstates_1027_; lean_object* v_goalStack_1028_; uint64_t v_introBase_1029_; lean_object* v_numIntros_1030_; lean_object* v_relevance_1031_; lean_object* v___x_1033_; uint8_t v_isShared_1034_; uint8_t v_isSharedCheck_1060_; 
v_nextDeclIdx_1009_ = lean_ctor_get(v_toGoalState_1003_, 0);
v_enodeMap_1010_ = lean_ctor_get(v_toGoalState_1003_, 1);
v_exprs_1011_ = lean_ctor_get(v_toGoalState_1003_, 2);
v_parents_1012_ = lean_ctor_get(v_toGoalState_1003_, 3);
v_congrTable_1013_ = lean_ctor_get(v_toGoalState_1003_, 4);
v_appMap_1014_ = lean_ctor_get(v_toGoalState_1003_, 5);
v_indicesFound_1015_ = lean_ctor_get(v_toGoalState_1003_, 6);
v_toProcess_1016_ = lean_ctor_get(v_toGoalState_1003_, 7);
v_internalizing_1017_ = lean_ctor_get(v_toGoalState_1003_, 8);
v_inconsistent_1018_ = lean_ctor_get_uint8(v_toGoalState_1003_, sizeof(void*)*22 + 8);
v_nextIdx_1019_ = lean_ctor_get(v_toGoalState_1003_, 9);
v_newRawFacts_1020_ = lean_ctor_get(v_toGoalState_1003_, 10);
v_facts_1021_ = lean_ctor_get(v_toGoalState_1003_, 11);
v_extThms_1022_ = lean_ctor_get(v_toGoalState_1003_, 12);
v_numExtInstances_1023_ = lean_ctor_get(v_toGoalState_1003_, 13);
v_ematch_1024_ = lean_ctor_get(v_toGoalState_1003_, 14);
v_inj_1025_ = lean_ctor_get(v_toGoalState_1003_, 15);
v_clean_1026_ = lean_ctor_get(v_toGoalState_1003_, 17);
v_sstates_1027_ = lean_ctor_get(v_toGoalState_1003_, 18);
v_goalStack_1028_ = lean_ctor_get(v_toGoalState_1003_, 19);
v_introBase_1029_ = lean_ctor_get_uint64(v_toGoalState_1003_, sizeof(void*)*22);
v_numIntros_1030_ = lean_ctor_get(v_toGoalState_1003_, 20);
v_relevance_1031_ = lean_ctor_get(v_toGoalState_1003_, 21);
v_isSharedCheck_1060_ = !lean_is_exclusive(v_toGoalState_1003_);
if (v_isSharedCheck_1060_ == 0)
{
lean_object* v_unused_1061_; 
v_unused_1061_ = lean_ctor_get(v_toGoalState_1003_, 16);
lean_dec(v_unused_1061_);
v___x_1033_ = v_toGoalState_1003_;
v_isShared_1034_ = v_isSharedCheck_1060_;
goto v_resetjp_1032_;
}
else
{
lean_inc(v_relevance_1031_);
lean_inc(v_numIntros_1030_);
lean_inc(v_goalStack_1028_);
lean_inc(v_sstates_1027_);
lean_inc(v_clean_1026_);
lean_inc(v_inj_1025_);
lean_inc(v_ematch_1024_);
lean_inc(v_numExtInstances_1023_);
lean_inc(v_extThms_1022_);
lean_inc(v_facts_1021_);
lean_inc(v_newRawFacts_1020_);
lean_inc(v_nextIdx_1019_);
lean_inc(v_internalizing_1017_);
lean_inc(v_toProcess_1016_);
lean_inc(v_indicesFound_1015_);
lean_inc(v_appMap_1014_);
lean_inc(v_congrTable_1013_);
lean_inc(v_parents_1012_);
lean_inc(v_exprs_1011_);
lean_inc(v_enodeMap_1010_);
lean_inc(v_nextDeclIdx_1009_);
lean_dec(v_toGoalState_1003_);
v___x_1033_ = lean_box(0);
v_isShared_1034_ = v_isSharedCheck_1060_;
goto v_resetjp_1032_;
}
v_resetjp_1032_:
{
lean_object* v_candidates_1035_; lean_object* v_added_1036_; lean_object* v_resolved_1037_; lean_object* v_trace_1038_; lean_object* v_lookaheads_1039_; lean_object* v_argPosMap_1040_; lean_object* v_argsAt_1041_; lean_object* v___x_1043_; uint8_t v_isShared_1044_; uint8_t v_isSharedCheck_1059_; 
v_candidates_1035_ = lean_ctor_get(v_split_1004_, 0);
v_added_1036_ = lean_ctor_get(v_split_1004_, 1);
v_resolved_1037_ = lean_ctor_get(v_split_1004_, 2);
v_trace_1038_ = lean_ctor_get(v_split_1004_, 3);
v_lookaheads_1039_ = lean_ctor_get(v_split_1004_, 4);
v_argPosMap_1040_ = lean_ctor_get(v_split_1004_, 5);
v_argsAt_1041_ = lean_ctor_get(v_split_1004_, 6);
v_isSharedCheck_1059_ = !lean_is_exclusive(v_split_1004_);
if (v_isSharedCheck_1059_ == 0)
{
v___x_1043_ = v_split_1004_;
v_isShared_1044_ = v_isSharedCheck_1059_;
goto v_resetjp_1042_;
}
else
{
lean_inc(v_argsAt_1041_);
lean_inc(v_argPosMap_1040_);
lean_inc(v_lookaheads_1039_);
lean_inc(v_trace_1038_);
lean_inc(v_resolved_1037_);
lean_inc(v_added_1036_);
lean_inc(v_candidates_1035_);
lean_dec(v_split_1004_);
v___x_1043_ = lean_box(0);
v_isShared_1044_ = v_isSharedCheck_1059_;
goto v_resetjp_1042_;
}
v_resetjp_1042_:
{
lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1048_; 
v___x_1045_ = l_List_reverse___redArg(v_fst_1001_);
v___x_1046_ = l_List_appendTR___redArg(v_lookaheads_1039_, v___x_1045_);
if (v_isShared_1044_ == 0)
{
lean_ctor_set(v___x_1043_, 4, v___x_1046_);
v___x_1048_ = v___x_1043_;
goto v_reusejp_1047_;
}
else
{
lean_object* v_reuseFailAlloc_1058_; 
v_reuseFailAlloc_1058_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_1058_, 0, v_candidates_1035_);
lean_ctor_set(v_reuseFailAlloc_1058_, 1, v_added_1036_);
lean_ctor_set(v_reuseFailAlloc_1058_, 2, v_resolved_1037_);
lean_ctor_set(v_reuseFailAlloc_1058_, 3, v_trace_1038_);
lean_ctor_set(v_reuseFailAlloc_1058_, 4, v___x_1046_);
lean_ctor_set(v_reuseFailAlloc_1058_, 5, v_argPosMap_1040_);
lean_ctor_set(v_reuseFailAlloc_1058_, 6, v_argsAt_1041_);
v___x_1048_ = v_reuseFailAlloc_1058_;
goto v_reusejp_1047_;
}
v_reusejp_1047_:
{
lean_object* v___x_1050_; 
if (v_isShared_1034_ == 0)
{
lean_ctor_set(v___x_1033_, 16, v___x_1048_);
v___x_1050_ = v___x_1033_;
goto v_reusejp_1049_;
}
else
{
lean_object* v_reuseFailAlloc_1057_; 
v_reuseFailAlloc_1057_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_1057_, 0, v_nextDeclIdx_1009_);
lean_ctor_set(v_reuseFailAlloc_1057_, 1, v_enodeMap_1010_);
lean_ctor_set(v_reuseFailAlloc_1057_, 2, v_exprs_1011_);
lean_ctor_set(v_reuseFailAlloc_1057_, 3, v_parents_1012_);
lean_ctor_set(v_reuseFailAlloc_1057_, 4, v_congrTable_1013_);
lean_ctor_set(v_reuseFailAlloc_1057_, 5, v_appMap_1014_);
lean_ctor_set(v_reuseFailAlloc_1057_, 6, v_indicesFound_1015_);
lean_ctor_set(v_reuseFailAlloc_1057_, 7, v_toProcess_1016_);
lean_ctor_set(v_reuseFailAlloc_1057_, 8, v_internalizing_1017_);
lean_ctor_set(v_reuseFailAlloc_1057_, 9, v_nextIdx_1019_);
lean_ctor_set(v_reuseFailAlloc_1057_, 10, v_newRawFacts_1020_);
lean_ctor_set(v_reuseFailAlloc_1057_, 11, v_facts_1021_);
lean_ctor_set(v_reuseFailAlloc_1057_, 12, v_extThms_1022_);
lean_ctor_set(v_reuseFailAlloc_1057_, 13, v_numExtInstances_1023_);
lean_ctor_set(v_reuseFailAlloc_1057_, 14, v_ematch_1024_);
lean_ctor_set(v_reuseFailAlloc_1057_, 15, v_inj_1025_);
lean_ctor_set(v_reuseFailAlloc_1057_, 16, v___x_1048_);
lean_ctor_set(v_reuseFailAlloc_1057_, 17, v_clean_1026_);
lean_ctor_set(v_reuseFailAlloc_1057_, 18, v_sstates_1027_);
lean_ctor_set(v_reuseFailAlloc_1057_, 19, v_goalStack_1028_);
lean_ctor_set(v_reuseFailAlloc_1057_, 20, v_numIntros_1030_);
lean_ctor_set(v_reuseFailAlloc_1057_, 21, v_relevance_1031_);
lean_ctor_set_uint8(v_reuseFailAlloc_1057_, sizeof(void*)*22 + 8, v_inconsistent_1018_);
lean_ctor_set_uint64(v_reuseFailAlloc_1057_, sizeof(void*)*22, v_introBase_1029_);
v___x_1050_ = v_reuseFailAlloc_1057_;
goto v_reusejp_1049_;
}
v_reusejp_1049_:
{
lean_object* v___x_1052_; 
if (v_isShared_1008_ == 0)
{
lean_ctor_set(v___x_1007_, 0, v___x_1050_);
v___x_1052_ = v___x_1007_;
goto v_reusejp_1051_;
}
else
{
lean_object* v_reuseFailAlloc_1056_; 
v_reuseFailAlloc_1056_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1056_, 0, v___x_1050_);
lean_ctor_set(v_reuseFailAlloc_1056_, 1, v_mvarId_1005_);
v___x_1052_ = v_reuseFailAlloc_1056_;
goto v_reusejp_1051_;
}
v_reusejp_1051_:
{
lean_object* v___x_1053_; uint8_t v_tag_1054_; lean_object* v___x_1055_; 
v___x_1053_ = lean_st_ref_put(v_a_906_, v___x_1052_);
v_tag_1054_ = 0;
v___x_1055_ = lean_box(v_lookahead_919_);
struct lean_results_1 _res = {v___x_1055_, v_tag_1054_};
return _res;
}
}
}
}
}
}
}
}
}
else
{
uint8_t v_tag_1066_; 
v_tag_1066_ = 1;
struct lean_results_1 _res = {v___y_993_, v_tag_1066_};
return _res;
}
}
}
}
}
}
}
}
}
}
}
else
{
uint8_t v___x_1080_; uint8_t v_tag_1081_; lean_object* v___x_1082_; 
lean_del_object(v___x_925_);
v___x_1080_ = 0;
v_tag_1081_ = 0;
v___x_1082_ = lean_box(v___x_1080_);
struct lean_results_1 _res = {v___x_1082_, v_tag_1081_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1085_; 
v_tag_1085_ = 1;
struct lean_results_1 _res = {v___y_917_, v_tag_1085_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_lookahead___boxed(lean_object* v_a_1086_, lean_object* v_a_1087_, lean_object* v_a_1088_, lean_object* v_a_1089_, lean_object* v_a_1090_, lean_object* v_a_1091_, lean_object* v_a_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_){
_start:
{
lean_object* v_res_1097_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_lookahead(v_a_1086_, v_a_1087_, v_a_1088_, v_a_1089_, v_a_1090_, v_a_1091_, v_a_1092_, v_a_1093_, v_a_1094_, v_a_1095_);
v_res_1097_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1097_, 0, _res.v0);
}
lean_dec(v_a_1095_);
lean_dec_ref(v_a_1094_);
lean_dec(v_a_1093_);
lean_dec_ref(v_a_1092_);
lean_dec(v_a_1091_);
lean_dec_ref(v_a_1090_);
lean_dec(v_a_1089_);
lean_dec_ref(v_a_1088_);
lean_dec(v_a_1087_);
lean_dec(v_a_1086_);
return v_res_1097_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_lookahead_spec__0(uint8_t v___x_1098_, lean_object* v_as_1099_, lean_object* v_as_x27_1100_, lean_object* v_b_1101_, lean_object* v_a_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Meta_Grind_lookahead_spec__0___redArg(v___x_1098_, v_as_x27_1100_, v_b_1101_, v___y_1103_, v___y_1104_, v___y_1105_, v___y_1106_, v___y_1107_, v___y_1108_, v___y_1109_, v___y_1110_, v___y_1111_, v___y_1112_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_lookahead_spec__0___boxed(lean_object* v___x_1116_, lean_object* v_as_1117_, lean_object* v_as_x27_1118_, lean_object* v_b_1119_, lean_object* v_a_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_){
_start:
{
uint8_t v___x_31490__boxed_1132_; lean_object* v_res_1133_; 
v___x_31490__boxed_1132_ = lean_unbox(v___x_1116_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_lookahead_spec__0(v___x_31490__boxed_1132_, v_as_1117_, v_as_x27_1118_, v_b_1119_, v_a_1120_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_, v___y_1130_);
v_res_1133_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1133_, 0, _res.v0);
}
lean_dec(v___y_1130_);
lean_dec_ref(v___y_1129_);
lean_dec(v___y_1128_);
lean_dec_ref(v___y_1127_);
lean_dec(v___y_1126_);
lean_dec_ref(v___y_1125_);
lean_dec(v___y_1124_);
lean_dec_ref(v___y_1123_);
lean_dec(v___y_1122_);
lean_dec(v___y_1121_);
lean_dec(v_as_x27_1118_);
lean_dec(v_as_1117_);
return v_res_1133_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Split(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_EMatchAction(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Lookahead(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Split(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_EMatchAction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_maxIterations = _init_l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_maxIterations();
lean_mark_persistent(l___private_Lean_Meta_Tactic_Grind_Lookahead_0__Lean_Meta_Grind_maxIterations);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Lookahead(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Split(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_EMatchAction(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Lookahead(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Split(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_EMatchAction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Lookahead(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Lookahead(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Lookahead(builtin);
}
#ifdef __cplusplus
}
#endif
