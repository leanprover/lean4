// Lean compiler output
// Module: Lean.Meta.Match.SimpH
// Imports: public import Lean.Meta.Basic import Lean.Meta.Tactic.Contradiction import Lean.Meta.Tactic.Cleanup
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
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_Meta_FVarSubst_apply(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_revert(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 l_Lean_Meta_injection(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_matchHEq_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_heqToEq(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_substVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_injections(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_contradictionCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_matchEq_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_closeIfDistinctFloatLits(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_substCore(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_sub(size_t, size_t);
struct lean_results_1 l_Lean_MVarId_clear(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_introNCore(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_applySubst_spec__0(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_applySubst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_applySubst___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_applySubst___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_applySubst(lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__1___closed__0;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__1___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__1___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__1___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__1___closed__2_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__1___closed__3 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__1___closed__3_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__1___closed__4 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_List_Impl_0__List_eraseTR_go___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__2_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_List_Impl_0__List_eraseTR_go___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseTR_go___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseTR_go___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Meta.Match.SimpH"};
static const lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 64, .m_capacity = 64, .m_length = 63, .m_data = "_private.Lean.Meta.Match.SimpH.0.Lean.Meta.Match.SimpH.substRHS"};
static const lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS___closed__1 = (const lean_object*)&l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 108, .m_capacity = 108, .m_length = 107, .m_data = "assertion violation: ( __do_lift._@.Lean.Meta.Match.SimpH.2345676235._hygCtx._hyg.10.0 ).xs.contains rhs\n  "};
static const lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS___closed__2 = (const lean_object*)&l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_isDone___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_isDone___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_isDone(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_isDone___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_contradiction___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(16) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_contradiction___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_contradiction___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_contradiction(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_contradiction___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_commitWhen___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_trySubstVarsAndContradiction_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_commitWhen___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_trySubstVarsAndContradiction_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_trySubstVarsAndContradiction___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_trySubstVarsAndContradiction___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_trySubstVarsAndContradiction(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_trySubstVarsAndContradiction___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Meta_Match_simpH_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_Match_simpH_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Meta_Match_simpH_spec__0___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_Match_simpH_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Meta_Match_simpH_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_Match_simpH_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___lam__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___closed__0_value;
static lean_once_cell_t l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___closed__1;
static lean_once_cell_t l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Match_simpH_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Match_simpH_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Match_simpH_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Match_simpH_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_simpH___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_simpH___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Match_simpH_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Match_simpH_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_simpH___lam__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_simpH___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_simpH___lam__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_simpH___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_simpH___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_simpH___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_simpH(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_simpH___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_simpH_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_simpH_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_applySubst_spec__0(lean_object* v_s_1_, lean_object* v_a_2_, lean_object* v_a_3_){
_start:
{
if (!lean_is_scalar(v_a_2_))
{
lean_object* v_head_5_; lean_object* v_tail_6_; lean_object* v___x_7_; lean_object* v___x_8_; 
v_head_5_ = lean_ctor_get(v_a_2_, 0);
lean_inc(v_head_5_);
v_tail_6_ = lean_ctor_get(v_a_2_, 1);
lean_inc(v_tail_6_);
lean_dec_ref_known(v_a_2_, 2);
v___x_7_ = l_Lean_mkFVar(v_head_5_);
lean_inc(v_s_1_);
v___x_8_ = l_Lean_Meta_FVarSubst_apply(v_s_1_, v___x_7_);
lean_dec_ref(v___x_7_);
if (lean_ptr_tag(v___x_8_) == 1)
{
lean_object* v_fvarId_9_; lean_object* v___x_10_; 
v_fvarId_9_ = lean_ctor_get(v___x_8_, 0);
lean_inc(v_fvarId_9_);
lean_dec_ref_known(v___x_8_, 1);
v___x_10_ = lean_array_push(v_a_3_, v_fvarId_9_);
v_a_2_ = v_tail_6_;
v_a_3_ = v___x_10_;
goto _start;
}
else
{
lean_dec_ref(v___x_8_);
v_a_2_ = v_tail_6_;
goto _start;
}
}
else
{
lean_object* v___x_4_; 
lean_dec(v_s_1_);
v___x_4_ = lean_array_to_list(v_a_3_);
return v___x_4_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_applySubst(lean_object* v_s_15_, lean_object* v_fvarIds_16_){
_start:
{
lean_object* v___x_17_; lean_object* v___x_18_; 
v___x_17_ = ((lean_object*)(l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_applySubst___closed__0));
v___x_18_ = l_List_filterMapTR_go___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_applySubst_spec__0(v_s_15_, v_fvarIds_16_, v___x_17_);
return v___x_18_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__1___closed__0(void){
_start:
{
lean_object* v___x_19_; 
v___x_19_ = l_instMonadEIO___redArg();
return v___x_19_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__1(lean_object* v_msg_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_){
_start:
{
lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v_toApplicative_33_; lean_object* v___x_35_; uint8_t v_isShared_36_; uint8_t v_isSharedCheck_95_; 
v___x_31_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__1___closed__0, &l_panic___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__1___closed__0);
v___x_32_ = l_StateRefT_x27_instMonad___redArg(v___x_31_);
v_toApplicative_33_ = lean_ctor_get(v___x_32_, 0);
v_isSharedCheck_95_ = !lean_is_exclusive(v___x_32_);
if (v_isSharedCheck_95_ == 0)
{
lean_object* v_unused_96_; 
v_unused_96_ = lean_ctor_get(v___x_32_, 1);
lean_dec(v_unused_96_);
v___x_35_ = v___x_32_;
v_isShared_36_ = v_isSharedCheck_95_;
goto v_resetjp_34_;
}
else
{
lean_inc(v_toApplicative_33_);
lean_dec(v___x_32_);
v___x_35_ = lean_box(0);
v_isShared_36_ = v_isSharedCheck_95_;
goto v_resetjp_34_;
}
v_resetjp_34_:
{
lean_object* v_toFunctor_37_; lean_object* v_toSeq_38_; lean_object* v_toSeqLeft_39_; lean_object* v_toSeqRight_40_; lean_object* v___x_42_; uint8_t v_isShared_43_; uint8_t v_isSharedCheck_93_; 
v_toFunctor_37_ = lean_ctor_get(v_toApplicative_33_, 0);
v_toSeq_38_ = lean_ctor_get(v_toApplicative_33_, 2);
v_toSeqLeft_39_ = lean_ctor_get(v_toApplicative_33_, 3);
v_toSeqRight_40_ = lean_ctor_get(v_toApplicative_33_, 4);
v_isSharedCheck_93_ = !lean_is_exclusive(v_toApplicative_33_);
if (v_isSharedCheck_93_ == 0)
{
lean_object* v_unused_94_; 
v_unused_94_ = lean_ctor_get(v_toApplicative_33_, 1);
lean_dec(v_unused_94_);
v___x_42_ = v_toApplicative_33_;
v_isShared_43_ = v_isSharedCheck_93_;
goto v_resetjp_41_;
}
else
{
lean_inc(v_toSeqRight_40_);
lean_inc(v_toSeqLeft_39_);
lean_inc(v_toSeq_38_);
lean_inc(v_toFunctor_37_);
lean_dec(v_toApplicative_33_);
v___x_42_ = lean_box(0);
v_isShared_43_ = v_isSharedCheck_93_;
goto v_resetjp_41_;
}
v_resetjp_41_:
{
lean_object* v___f_44_; lean_object* v___f_45_; lean_object* v___f_46_; lean_object* v___f_47_; lean_object* v___x_48_; lean_object* v___f_49_; lean_object* v___f_50_; lean_object* v___f_51_; lean_object* v___x_53_; 
v___f_44_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__1___closed__1));
v___f_45_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__1___closed__2));
lean_inc_ref(v_toFunctor_37_);
v___f_46_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_46_, 0, v_toFunctor_37_);
v___f_47_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_47_, 0, v_toFunctor_37_);
v___x_48_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_48_, 0, v___f_46_);
lean_ctor_set(v___x_48_, 1, v___f_47_);
v___f_49_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_49_, 0, v_toSeqRight_40_);
v___f_50_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_50_, 0, v_toSeqLeft_39_);
v___f_51_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_51_, 0, v_toSeq_38_);
if (v_isShared_43_ == 0)
{
lean_ctor_set(v___x_42_, 4, v___f_49_);
lean_ctor_set(v___x_42_, 3, v___f_50_);
lean_ctor_set(v___x_42_, 2, v___f_51_);
lean_ctor_set(v___x_42_, 1, v___f_44_);
lean_ctor_set(v___x_42_, 0, v___x_48_);
v___x_53_ = v___x_42_;
goto v_reusejp_52_;
}
else
{
lean_object* v_reuseFailAlloc_92_; 
v_reuseFailAlloc_92_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_92_, 0, v___x_48_);
lean_ctor_set(v_reuseFailAlloc_92_, 1, v___f_44_);
lean_ctor_set(v_reuseFailAlloc_92_, 2, v___f_51_);
lean_ctor_set(v_reuseFailAlloc_92_, 3, v___f_50_);
lean_ctor_set(v_reuseFailAlloc_92_, 4, v___f_49_);
v___x_53_ = v_reuseFailAlloc_92_;
goto v_reusejp_52_;
}
v_reusejp_52_:
{
lean_object* v___x_55_; 
if (v_isShared_36_ == 0)
{
lean_ctor_set(v___x_35_, 1, v___f_45_);
lean_ctor_set(v___x_35_, 0, v___x_53_);
v___x_55_ = v___x_35_;
goto v_reusejp_54_;
}
else
{
lean_object* v_reuseFailAlloc_91_; 
v_reuseFailAlloc_91_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_91_, 0, v___x_53_);
lean_ctor_set(v_reuseFailAlloc_91_, 1, v___f_45_);
v___x_55_ = v_reuseFailAlloc_91_;
goto v_reusejp_54_;
}
v_reusejp_54_:
{
lean_object* v___x_56_; lean_object* v_toApplicative_57_; lean_object* v___x_59_; uint8_t v_isShared_60_; uint8_t v_isSharedCheck_89_; 
v___x_56_ = l_StateRefT_x27_instMonad___redArg(v___x_55_);
v_toApplicative_57_ = lean_ctor_get(v___x_56_, 0);
v_isSharedCheck_89_ = !lean_is_exclusive(v___x_56_);
if (v_isSharedCheck_89_ == 0)
{
lean_object* v_unused_90_; 
v_unused_90_ = lean_ctor_get(v___x_56_, 1);
lean_dec(v_unused_90_);
v___x_59_ = v___x_56_;
v_isShared_60_ = v_isSharedCheck_89_;
goto v_resetjp_58_;
}
else
{
lean_inc(v_toApplicative_57_);
lean_dec(v___x_56_);
v___x_59_ = lean_box(0);
v_isShared_60_ = v_isSharedCheck_89_;
goto v_resetjp_58_;
}
v_resetjp_58_:
{
lean_object* v_toFunctor_61_; lean_object* v_toSeq_62_; lean_object* v_toSeqLeft_63_; lean_object* v_toSeqRight_64_; lean_object* v___x_66_; uint8_t v_isShared_67_; uint8_t v_isSharedCheck_87_; 
v_toFunctor_61_ = lean_ctor_get(v_toApplicative_57_, 0);
v_toSeq_62_ = lean_ctor_get(v_toApplicative_57_, 2);
v_toSeqLeft_63_ = lean_ctor_get(v_toApplicative_57_, 3);
v_toSeqRight_64_ = lean_ctor_get(v_toApplicative_57_, 4);
v_isSharedCheck_87_ = !lean_is_exclusive(v_toApplicative_57_);
if (v_isSharedCheck_87_ == 0)
{
lean_object* v_unused_88_; 
v_unused_88_ = lean_ctor_get(v_toApplicative_57_, 1);
lean_dec(v_unused_88_);
v___x_66_ = v_toApplicative_57_;
v_isShared_67_ = v_isSharedCheck_87_;
goto v_resetjp_65_;
}
else
{
lean_inc(v_toSeqRight_64_);
lean_inc(v_toSeqLeft_63_);
lean_inc(v_toSeq_62_);
lean_inc(v_toFunctor_61_);
lean_dec(v_toApplicative_57_);
v___x_66_ = lean_box(0);
v_isShared_67_ = v_isSharedCheck_87_;
goto v_resetjp_65_;
}
v_resetjp_65_:
{
lean_object* v___f_68_; lean_object* v___f_69_; lean_object* v___f_70_; lean_object* v___f_71_; lean_object* v___x_72_; lean_object* v___f_73_; lean_object* v___f_74_; lean_object* v___f_75_; lean_object* v___x_77_; 
v___f_68_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__1___closed__3));
v___f_69_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__1___closed__4));
lean_inc_ref(v_toFunctor_61_);
v___f_70_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_70_, 0, v_toFunctor_61_);
v___f_71_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_71_, 0, v_toFunctor_61_);
v___x_72_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_72_, 0, v___f_70_);
lean_ctor_set(v___x_72_, 1, v___f_71_);
v___f_73_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_73_, 0, v_toSeqRight_64_);
v___f_74_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_74_, 0, v_toSeqLeft_63_);
v___f_75_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_75_, 0, v_toSeq_62_);
if (v_isShared_67_ == 0)
{
lean_ctor_set(v___x_66_, 4, v___f_73_);
lean_ctor_set(v___x_66_, 3, v___f_74_);
lean_ctor_set(v___x_66_, 2, v___f_75_);
lean_ctor_set(v___x_66_, 1, v___f_68_);
lean_ctor_set(v___x_66_, 0, v___x_72_);
v___x_77_ = v___x_66_;
goto v_reusejp_76_;
}
else
{
lean_object* v_reuseFailAlloc_86_; 
v_reuseFailAlloc_86_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_86_, 0, v___x_72_);
lean_ctor_set(v_reuseFailAlloc_86_, 1, v___f_68_);
lean_ctor_set(v_reuseFailAlloc_86_, 2, v___f_75_);
lean_ctor_set(v_reuseFailAlloc_86_, 3, v___f_74_);
lean_ctor_set(v_reuseFailAlloc_86_, 4, v___f_73_);
v___x_77_ = v_reuseFailAlloc_86_;
goto v_reusejp_76_;
}
v_reusejp_76_:
{
lean_object* v___x_79_; 
if (v_isShared_60_ == 0)
{
lean_ctor_set(v___x_59_, 1, v___f_69_);
lean_ctor_set(v___x_59_, 0, v___x_77_);
v___x_79_ = v___x_59_;
goto v_reusejp_78_;
}
else
{
lean_object* v_reuseFailAlloc_85_; 
v_reuseFailAlloc_85_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_85_, 0, v___x_77_);
lean_ctor_set(v_reuseFailAlloc_85_, 1, v___f_69_);
v___x_79_ = v_reuseFailAlloc_85_;
goto v_reusejp_78_;
}
v_reusejp_78_:
{
lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_1417__overap_83_; lean_object* v___x_84_; 
v___x_80_ = l_StateRefT_x27_instMonad___redArg(v___x_79_);
v___x_81_ = lean_box(0);
v___x_82_ = l_instInhabitedOfMonad___redArg(v___x_80_, v___x_81_);
v___x_1417__overap_83_ = lean_panic_fn_borrowed(v___x_82_, v_msg_24_);
lean_dec(v___x_82_);
lean_inc(v___y_29_);
lean_inc_ref(v___y_28_);
lean_inc(v___y_27_);
lean_inc_ref(v___y_26_);
lean_inc(v___y_25_);
v___x_84_ = lean_apply_6(v___x_1417__overap_83_, v___y_25_, v___y_26_, v___y_27_, v___y_28_, v___y_29_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_84_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_84_);
lean_dec_ref(v___x_84_);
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__1___boxed(lean_object* v_msg_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_, lean_object* v___y_102_, lean_object* v___y_103_){
_start:
{
lean_object* v_res_104_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__1(v_msg_97_, v___y_98_, v___y_99_, v___y_100_, v___y_101_, v___y_102_);
v_res_104_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_104_, 0, _res.v0);
}
lean_dec(v___y_102_);
lean_dec_ref(v___y_101_);
lean_dec(v___y_100_);
lean_dec_ref(v___y_99_);
lean_dec(v___y_98_);
return v_res_104_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__0(lean_object* v_a_105_, lean_object* v_x_106_){
_start:
{
if (!lean_is_scalar(v_x_106_))
{
lean_object* v_head_108_; lean_object* v_tail_109_; uint8_t v___x_110_; 
v_head_108_ = lean_ctor_get(v_x_106_, 0);
v_tail_109_ = lean_ctor_get(v_x_106_, 1);
v___x_110_ = l_Lean_instBEqFVarId_beq(v_a_105_, v_head_108_);
if (v___x_110_ == 0)
{
v_x_106_ = v_tail_109_;
goto _start;
}
else
{
return v___x_110_;
}
}
else
{
uint8_t v___x_107_; 
v___x_107_ = 0;
return v___x_107_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__0___boxed(lean_object* v_a_112_, lean_object* v_x_113_){
_start:
{
uint8_t v_res_114_; lean_object* v_r_115_; 
v_res_114_ = l_List_elem___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__0(v_a_112_, v_x_113_);
lean_dec(v_x_113_);
lean_dec(v_a_112_);
v_r_115_ = lean_box(v_res_114_);
return v_r_115_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_List_Impl_0__List_eraseTR_go___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__2_spec__2(lean_object* v_as_116_, size_t v_i_117_, size_t v_stop_118_, lean_object* v_b_119_){
_start:
{
uint8_t v___x_120_; 
v___x_120_ = lean_usize_dec_eq(v_i_117_, v_stop_118_);
if (v___x_120_ == 0)
{
size_t v___x_121_; size_t v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; 
v___x_121_ = ((size_t)1ULL);
v___x_122_ = lean_usize_sub(v_i_117_, v___x_121_);
v___x_123_ = lean_array_uget_borrowed(v_as_116_, v___x_122_);
lean_inc(v___x_123_);
v___x_124_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_124_, 0, v___x_123_);
lean_ctor_set(v___x_124_, 1, v_b_119_);
v_i_117_ = v___x_122_;
v_b_119_ = v___x_124_;
goto _start;
}
else
{
return v_b_119_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_List_Impl_0__List_eraseTR_go___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__2_spec__2___boxed(lean_object* v_as_126_, lean_object* v_i_127_, lean_object* v_stop_128_, lean_object* v_b_129_){
_start:
{
size_t v_i_boxed_130_; size_t v_stop_boxed_131_; lean_object* v_res_132_; 
v_i_boxed_130_ = lean_unbox_usize(v_i_127_);
lean_dec(v_i_127_);
v_stop_boxed_131_ = lean_unbox_usize(v_stop_128_);
lean_dec(v_stop_128_);
v_res_132_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_List_Impl_0__List_eraseTR_go___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__2_spec__2(v_as_126_, v_i_boxed_130_, v_stop_boxed_131_, v_b_129_);
lean_dec_ref(v_as_126_);
return v_res_132_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseTR_go___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__2(lean_object* v_l_133_, lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_){
_start:
{
if (!lean_is_scalar(v_a_135_))
{
lean_object* v_head_137_; lean_object* v_tail_138_; uint8_t v___x_139_; 
v_head_137_ = lean_ctor_get(v_a_135_, 0);
lean_inc(v_head_137_);
v_tail_138_ = lean_ctor_get(v_a_135_, 1);
lean_inc(v_tail_138_);
lean_dec_ref_known(v_a_135_, 2);
v___x_139_ = l_Lean_instBEqFVarId_beq(v_head_137_, v_a_134_);
if (v___x_139_ == 0)
{
lean_object* v___x_140_; 
v___x_140_ = lean_array_push(v_a_136_, v_head_137_);
v_a_135_ = v_tail_138_;
v_a_136_ = v___x_140_;
goto _start;
}
else
{
lean_object* v___x_142_; lean_object* v___x_143_; uint8_t v___x_144_; 
lean_dec(v_head_137_);
v___x_142_ = lean_array_get_size(v_a_136_);
v___x_143_ = lean_unsigned_to_nat(0u);
v___x_144_ = lean_nat_dec_lt(v___x_143_, v___x_142_);
if (v___x_144_ == 0)
{
lean_dec_ref(v_a_136_);
return v_tail_138_;
}
else
{
size_t v___x_145_; size_t v___x_146_; lean_object* v___x_147_; 
v___x_145_ = lean_usize_of_nat(v___x_142_);
v___x_146_ = ((size_t)0ULL);
v___x_147_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_List_Impl_0__List_eraseTR_go___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__2_spec__2(v_a_136_, v___x_145_, v___x_146_, v_tail_138_);
lean_dec_ref(v_a_136_);
return v___x_147_;
}
}
}
else
{
lean_dec_ref(v_a_136_);
lean_inc(v_l_133_);
return v_l_133_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_eraseTR_go___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__2___boxed(lean_object* v_l_148_, lean_object* v_a_149_, lean_object* v_a_150_, lean_object* v_a_151_){
_start:
{
lean_object* v_res_152_; 
v_res_152_ = l___private_Init_Data_List_Impl_0__List_eraseTR_go___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__2(v_l_148_, v_a_149_, v_a_150_, v_a_151_);
lean_dec(v_a_149_);
lean_dec(v_l_148_);
return v_res_152_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS___closed__3(void){
_start:
{
lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; 
v___x_156_ = ((lean_object*)(l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS___closed__2));
v___x_157_ = lean_unsigned_to_nat(2u);
v___x_158_ = lean_unsigned_to_nat(47u);
v___x_159_ = ((lean_object*)(l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS___closed__1));
v___x_160_ = ((lean_object*)(l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS___closed__0));
v___x_161_ = l_mkPanicMessageWithDecl(v___x_160_, v___x_159_, v___x_158_, v___x_157_, v___x_156_);
return v___x_161_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS(lean_object* v_eq_162_, lean_object* v_rhs_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_, lean_object* v_a_167_, lean_object* v_a_168_){
_start:
{
lean_object* v___x_170_; lean_object* v_xs_171_; uint8_t v___x_172_; 
v___x_170_ = lean_st_ref_get(v_a_164_);
v_xs_171_ = lean_ctor_get(v___x_170_, 1);
lean_inc(v_xs_171_);
lean_dec(v___x_170_);
v___x_172_ = l_List_elem___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__0(v_rhs_163_, v_xs_171_);
lean_dec(v_xs_171_);
if (v___x_172_ == 0)
{
lean_object* v___x_173_; 
lean_dec(v_eq_162_);
v___x_173_ = lean_obj_once(&l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS___closed__3, &l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS___closed__3_once, _init_l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS___closed__3);
return l_panic___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__1(v___x_173_, v_a_164_, v_a_165_, v_a_166_, v_a_167_, v_a_168_);
}
else
{
lean_object* v___x_176_; lean_object* v_mvarId_177_; lean_object* v___x_178_; uint8_t v___x_179_; lean_object* v___y_180_; uint8_t v___y_181_; 
v___x_176_ = lean_st_ref_get(v_a_164_);
v_mvarId_177_ = lean_ctor_get(v___x_176_, 0);
lean_inc(v_mvarId_177_);
lean_dec(v___x_176_);
v___x_178_ = lean_box(0);
v___x_179_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_substCore(v_mvarId_177_, v_eq_162_, v___x_172_, v___x_178_, v___x_172_, v___x_179_, v_a_165_, v_a_166_, v_a_167_, v_a_168_);
v___y_180_ = _res.v0;
v___y_181_ = _res.v1;
}
if (v___y_181_ == 0)
{
lean_object* v_fst_182_; lean_object* v_snd_183_; lean_object* v___x_184_; lean_object* v_xs_185_; lean_object* v_eqs_186_; lean_object* v_eqsNew_187_; lean_object* v___x_189_; uint8_t v_isShared_190_; uint8_t v_isSharedCheck_202_; 
v_fst_182_ = lean_ctor_get(v___y_180_, 0);
lean_inc(v_fst_182_);
v_snd_183_ = lean_ctor_get(v___y_180_, 1);
lean_inc(v_snd_183_);
lean_dec(v___y_180_);
v___x_184_ = lean_st_ref_take(v_a_164_);
v_xs_185_ = lean_ctor_get(v___x_184_, 1);
v_eqs_186_ = lean_ctor_get(v___x_184_, 2);
v_eqsNew_187_ = lean_ctor_get(v___x_184_, 3);
v_isSharedCheck_202_ = !lean_is_exclusive(v___x_184_);
if (v_isSharedCheck_202_ == 0)
{
lean_object* v_unused_203_; 
v_unused_203_ = lean_ctor_get(v___x_184_, 0);
lean_dec(v_unused_203_);
v___x_189_ = v___x_184_;
v_isShared_190_ = v_isSharedCheck_202_;
goto v_resetjp_188_;
}
else
{
lean_inc(v_eqsNew_187_);
lean_inc(v_eqs_186_);
lean_inc(v_xs_185_);
lean_dec(v___x_184_);
v___x_189_ = lean_box(0);
v_isShared_190_ = v_isSharedCheck_202_;
goto v_resetjp_188_;
}
v_resetjp_188_:
{
lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_198_; 
v___x_191_ = lean_box(0);
v___x_192_ = ((lean_object*)(l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_applySubst___closed__0));
lean_inc(v_xs_185_);
v___x_193_ = l___private_Init_Data_List_Impl_0__List_eraseTR_go___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__2(v_xs_185_, v_rhs_163_, v_xs_185_, v___x_192_);
lean_dec(v_xs_185_);
lean_inc_n(v_fst_182_, 2);
v___x_194_ = l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_applySubst(v_fst_182_, v___x_193_);
v___x_195_ = l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_applySubst(v_fst_182_, v_eqs_186_);
v___x_196_ = l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_applySubst(v_fst_182_, v_eqsNew_187_);
if (v_isShared_190_ == 0)
{
lean_ctor_set(v___x_189_, 3, v___x_196_);
lean_ctor_set(v___x_189_, 2, v___x_195_);
lean_ctor_set(v___x_189_, 1, v___x_194_);
lean_ctor_set(v___x_189_, 0, v_snd_183_);
v___x_198_ = v___x_189_;
goto v_reusejp_197_;
}
else
{
lean_object* v_reuseFailAlloc_201_; 
v_reuseFailAlloc_201_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_201_, 0, v_snd_183_);
lean_ctor_set(v_reuseFailAlloc_201_, 1, v___x_194_);
lean_ctor_set(v_reuseFailAlloc_201_, 2, v___x_195_);
lean_ctor_set(v_reuseFailAlloc_201_, 3, v___x_196_);
v___x_198_ = v_reuseFailAlloc_201_;
goto v_reusejp_197_;
}
v_reusejp_197_:
{
lean_object* v___x_199_; uint8_t v_tag_200_; 
v___x_199_ = lean_st_ref_put(v_a_164_, v___x_198_);
v_tag_200_ = 0;
struct lean_results_1 _res = {v___x_191_, v_tag_200_};
return _res;
}
}
}
else
{
uint8_t v_tag_204_; 
v_tag_204_ = 1;
struct lean_results_1 _res = {v___y_180_, v_tag_204_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS___boxed(lean_object* v_eq_205_, lean_object* v_rhs_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_){
_start:
{
lean_object* v_res_213_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS(v_eq_205_, v_rhs_206_, v_a_207_, v_a_208_, v_a_209_, v_a_210_, v_a_211_);
v_res_213_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_213_, 0, _res.v0);
}
lean_dec(v_a_211_);
lean_dec_ref(v_a_210_);
lean_dec(v_a_209_);
lean_dec_ref(v_a_208_);
lean_dec(v_a_207_);
lean_dec(v_rhs_206_);
return v_res_213_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_isDone___redArg(lean_object* v_a_214_){
_start:
{
lean_object* v___x_216_; lean_object* v_eqs_217_; uint8_t v___x_218_; uint8_t v_tag_219_; lean_object* v___x_220_; 
v___x_216_ = lean_st_ref_get(v_a_214_);
v_eqs_217_ = lean_ctor_get(v___x_216_, 2);
lean_inc(v_eqs_217_);
lean_dec(v___x_216_);
v___x_218_ = l_List_isEmpty___redArg(v_eqs_217_);
lean_dec(v_eqs_217_);
v_tag_219_ = 0;
v___x_220_ = lean_box(v___x_218_);
struct lean_results_1 _res = {v___x_220_, v_tag_219_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_isDone___redArg___boxed(lean_object* v_a_221_, lean_object* v_a_222_){
_start:
{
lean_object* v_res_223_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_isDone___redArg(v_a_221_);
v_res_223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_223_, 0, _res.v0);
}
lean_dec(v_a_221_);
return v_res_223_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_isDone(lean_object* v_a_224_, lean_object* v_a_225_, lean_object* v_a_226_, lean_object* v_a_227_, lean_object* v_a_228_){
_start:
{
return l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_isDone___redArg(v_a_224_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_isDone___boxed(lean_object* v_a_232_, lean_object* v_a_233_, lean_object* v_a_234_, lean_object* v_a_235_, lean_object* v_a_236_, lean_object* v_a_237_){
_start:
{
lean_object* v_res_238_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_isDone(v_a_232_, v_a_233_, v_a_234_, v_a_235_, v_a_236_);
v_res_238_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_238_, 0, _res.v0);
}
lean_dec(v_a_236_);
lean_dec_ref(v_a_235_);
lean_dec(v_a_234_);
lean_dec_ref(v_a_233_);
lean_dec(v_a_232_);
return v_res_238_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_contradiction(lean_object* v_mvarId_243_, lean_object* v_a_244_, lean_object* v_a_245_, lean_object* v_a_246_, lean_object* v_a_247_){
_start:
{
lean_object* v___x_249_; 
v___x_249_ = ((lean_object*)(l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_contradiction___closed__0));
return l_Lean_MVarId_contradictionCore(v_mvarId_243_, v___x_249_, v_a_244_, v_a_245_, v_a_246_, v_a_247_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_contradiction___boxed(lean_object* v_mvarId_252_, lean_object* v_a_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_, lean_object* v_a_257_){
_start:
{
lean_object* v_res_258_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_contradiction(v_mvarId_252_, v_a_253_, v_a_254_, v_a_255_, v_a_256_);
v_res_258_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_258_, 0, _res.v0);
}
lean_dec(v_a_256_);
lean_dec_ref(v_a_255_);
lean_dec(v_a_254_);
lean_dec_ref(v_a_253_);
return v_res_258_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_commitWhen___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_trySubstVarsAndContradiction_spec__0(lean_object* v_x_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_){
_start:
{
lean_object* v___y_265_; uint8_t v___y_266_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_261_, v___y_263_);
v___y_265_ = _res.v0;
v___y_266_ = _res.v1;
}
if (v___y_266_ == 0)
{
lean_object* v___y_268_; lean_object* v_a_269_; lean_object* v___x_276_; 
lean_inc(v___y_263_);
lean_inc_ref(v___y_262_);
lean_inc(v___y_261_);
lean_inc_ref(v___y_260_);
v___x_276_ = lean_apply_5(v_x_259_, v___y_260_, v___y_261_, v___y_262_, v___y_263_, lean_box(0));
if (lean_ptr_tag(v___x_276_) == 0)
{
lean_object* v_a_277_; uint8_t v___x_278_; 
v_a_277_ = lean_ctor_get(v___x_276_, 0);
lean_inc(v_a_277_);
v___x_278_ = lean_unbox(v_a_277_);
if (v___x_278_ == 0)
{
lean_object* v___x_280_; uint8_t v_isShared_281_; uint8_t v_isSharedCheck_288_; 
v_isSharedCheck_288_ = !lean_is_exclusive(v___x_276_);
if (v_isSharedCheck_288_ == 0)
{
lean_object* v_unused_289_; 
v_unused_289_ = lean_ctor_get(v___x_276_, 0);
lean_dec(v_unused_289_);
v___x_280_ = v___x_276_;
v_isShared_281_ = v_isSharedCheck_288_;
goto v_resetjp_279_;
}
else
{
lean_dec(v___x_276_);
v___x_280_ = lean_box(0);
v_isShared_281_ = v_isSharedCheck_288_;
goto v_resetjp_279_;
}
v_resetjp_279_:
{
lean_object* v___y_282_; uint8_t v___y_283_; 
lean_inc(v___y_265_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_265_, v___y_261_, v___y_263_);
v___y_282_ = _res.v0;
v___y_283_ = _res.v1;
}
if (v___y_283_ == 0)
{
uint8_t v_tag_284_; 
lean_dec(v___y_282_);
lean_del_object(v___x_280_);
lean_dec(v___y_265_);
v_tag_284_ = 0;
struct lean_results_1 _res = {v_a_277_, v_tag_284_};
return _res;
}
else
{
lean_object* v___x_286_; 
lean_dec(v_a_277_);
lean_inc(v___y_282_);
if (v_isShared_281_ == 0)
{
lean_ctor_set_tag(v___x_280_, 1);
lean_ctor_set(v___x_280_, 0, v___y_282_);
v___x_286_ = v___x_280_;
goto v_reusejp_285_;
}
else
{
lean_object* v_reuseFailAlloc_287_; 
v_reuseFailAlloc_287_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_287_, 0, v___y_282_);
v___x_286_ = v_reuseFailAlloc_287_;
goto v_reusejp_285_;
}
v_reusejp_285_:
{
v___y_268_ = v___x_286_;
v_a_269_ = v___y_282_;
goto v___jp_267_;
}
}
}
}
else
{
lean_dec(v_a_277_);
lean_dec(v___y_265_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_276_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_276_);
lean_dec_ref(v___x_276_);
return _res;
}
}
else
{
lean_object* v_a_290_; 
v_a_290_ = lean_ctor_get(v___x_276_, 0);
lean_inc(v_a_290_);
v___y_268_ = v___x_276_;
v_a_269_ = v_a_290_;
goto v___jp_267_;
}
v___jp_267_:
{
uint8_t v___x_270_; 
v___x_270_ = l_Lean_Exception_isInterrupt(v_a_269_);
if (v___x_270_ == 0)
{
uint8_t v___x_271_; 
lean_inc_ref(v_a_269_);
v___x_271_ = l_Lean_Exception_isRuntime(v_a_269_);
if (v___x_271_ == 0)
{
lean_object* v___y_272_; uint8_t v___y_273_; 
lean_dec_ref(v___y_268_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_265_, v___y_261_, v___y_263_);
v___y_272_ = _res.v0;
v___y_273_ = _res.v1;
}
if (v___y_273_ == 0)
{
uint8_t v_tag_274_; 
lean_dec(v___y_272_);
v_tag_274_ = 1;
struct lean_results_1 _res = {v_a_269_, v_tag_274_};
return _res;
}
else
{
uint8_t v_tag_275_; 
lean_dec_ref(v_a_269_);
v_tag_275_ = 1;
struct lean_results_1 _res = {v___y_272_, v_tag_275_};
return _res;
}
}
else
{
lean_dec_ref(v_a_269_);
lean_dec(v___y_265_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_268_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_268_);
lean_dec_ref(v___y_268_);
return _res;
}
}
else
{
lean_dec_ref(v_a_269_);
lean_dec(v___y_265_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_268_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_268_);
lean_dec_ref(v___y_268_);
return _res;
}
}
}
else
{
uint8_t v_tag_291_; 
lean_dec_ref(v_x_259_);
v_tag_291_ = 1;
struct lean_results_1 _res = {v___y_265_, v_tag_291_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_commitWhen___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_trySubstVarsAndContradiction_spec__0___boxed(lean_object* v_x_292_, lean_object* v___y_293_, lean_object* v___y_294_, lean_object* v___y_295_, lean_object* v___y_296_, lean_object* v___y_297_){
_start:
{
lean_object* v_res_298_; 
{
struct lean_results_1 _res = l_Lean_commitWhen___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_trySubstVarsAndContradiction_spec__0(v_x_292_, v___y_293_, v___y_294_, v___y_295_, v___y_296_);
v_res_298_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_298_, 0, _res.v0);
}
lean_dec(v___y_296_);
lean_dec_ref(v___y_295_);
lean_dec(v___y_294_);
lean_dec_ref(v___y_293_);
return v_res_298_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_trySubstVarsAndContradiction___lam__0(lean_object* v_mvarId_299_, lean_object* v_forbidden_300_, lean_object* v___y_301_, lean_object* v___y_302_, lean_object* v___y_303_, lean_object* v___y_304_){
_start:
{
lean_object* v___y_306_; uint8_t v___y_307_; 
{
struct lean_results_1 _res = l_Lean_Meta_substVars(v_mvarId_299_, v___y_301_, v___y_302_, v___y_303_, v___y_304_);
v___y_306_ = _res.v0;
v___y_307_ = _res.v1;
}
if (v___y_307_ == 0)
{
lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___y_310_; uint8_t v___y_311_; 
v___x_308_ = lean_box(0);
v___x_309_ = lean_unsigned_to_nat(5u);
lean_inc(v___y_306_);
{
struct lean_results_1 _res = l_Lean_Meta_injections(v___y_306_, v___x_308_, v___x_309_, v_forbidden_300_, v___y_301_, v___y_302_, v___y_303_, v___y_304_);
v___y_310_ = _res.v0;
v___y_311_ = _res.v1;
}
if (v___y_311_ == 0)
{
if (!lean_is_scalar(v___y_310_))
{
lean_object* v_mvarId_315_; lean_object* v_forbidden_316_; uint8_t v___x_317_; 
v_mvarId_315_ = lean_ctor_get(v___y_310_, 0);
lean_inc(v_mvarId_315_);
v_forbidden_316_ = lean_ctor_get(v___y_310_, 2);
lean_inc(v_forbidden_316_);
lean_dec_ref_known(v___y_310_, 3);
v___x_317_ = l_Lean_instBEqMVarId_beq(v_mvarId_315_, v___y_306_);
if (v___x_317_ == 0)
{
lean_dec(v___y_306_);
return l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_trySubstVarsAndContradiction(v_mvarId_315_, v_forbidden_316_, v___y_301_, v___y_302_, v___y_303_, v___y_304_);
}
else
{
lean_dec(v_forbidden_316_);
lean_dec(v_mvarId_315_);
return l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_contradiction(v___y_306_, v___y_301_, v___y_302_, v___y_303_, v___y_304_);
}
}
else
{
uint8_t v___x_312_; uint8_t v_tag_313_; lean_object* v___x_314_; 
lean_dec(v___y_306_);
v___x_312_ = 1;
v_tag_313_ = 0;
v___x_314_ = lean_box(v___x_312_);
struct lean_results_1 _res = {v___x_314_, v_tag_313_};
return _res;
}
}
else
{
uint8_t v_tag_322_; 
lean_dec(v___y_306_);
v_tag_322_ = 1;
struct lean_results_1 _res = {v___y_310_, v_tag_322_};
return _res;
}
}
else
{
uint8_t v_tag_323_; 
lean_dec(v_forbidden_300_);
v_tag_323_ = 1;
struct lean_results_1 _res = {v___y_306_, v_tag_323_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_trySubstVarsAndContradiction___lam__0___boxed(lean_object* v_mvarId_324_, lean_object* v_forbidden_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_){
_start:
{
lean_object* v_res_331_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_trySubstVarsAndContradiction___lam__0(v_mvarId_324_, v_forbidden_325_, v___y_326_, v___y_327_, v___y_328_, v___y_329_);
v_res_331_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_331_, 0, _res.v0);
}
lean_dec(v___y_329_);
lean_dec_ref(v___y_328_);
lean_dec(v___y_327_);
lean_dec_ref(v___y_326_);
return v_res_331_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_trySubstVarsAndContradiction(lean_object* v_mvarId_332_, lean_object* v_forbidden_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_){
_start:
{
lean_object* v___f_339_; 
v___f_339_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_trySubstVarsAndContradiction___lam__0___boxed), 7, 2);
lean_closure_set(v___f_339_, 0, v_mvarId_332_);
lean_closure_set(v___f_339_, 1, v_forbidden_333_);
return l_Lean_commitWhen___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_trySubstVarsAndContradiction_spec__0(v___f_339_, v_a_334_, v_a_335_, v_a_336_, v_a_337_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_trySubstVarsAndContradiction___boxed(lean_object* v_mvarId_342_, lean_object* v_forbidden_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_){
_start:
{
lean_object* v_res_349_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_trySubstVarsAndContradiction(v_mvarId_342_, v_forbidden_343_, v_a_344_, v_a_345_, v_a_346_, v_a_347_);
v_res_349_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_349_, 0, _res.v0);
}
lean_dec(v_a_347_);
lean_dec_ref(v_a_346_);
lean_dec(v_a_345_);
lean_dec_ref(v_a_344_);
return v_res_349_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq_spec__0___redArg___lam__0(lean_object* v_x_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_){
_start:
{
lean_object* v___x_357_; 
lean_inc(v___y_351_);
v___x_357_ = lean_apply_6(v_x_350_, v___y_351_, v___y_352_, v___y_353_, v___y_354_, v___y_355_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_357_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_357_);
lean_dec_ref(v___x_357_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq_spec__0___redArg___lam__0___boxed(lean_object* v_x_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_){
_start:
{
lean_object* v_res_365_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq_spec__0___redArg___lam__0(v_x_358_, v___y_359_, v___y_360_, v___y_361_, v___y_362_, v___y_363_);
v_res_365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_365_, 0, _res.v0);
}
lean_dec(v___y_359_);
return v_res_365_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq_spec__0___redArg(lean_object* v_mvarId_366_, lean_object* v_x_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_, lean_object* v___y_372_){
_start:
{
lean_object* v___f_374_; lean_object* v___y_375_; uint8_t v___y_376_; 
lean_inc(v___y_368_);
v___f_374_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq_spec__0___redArg___lam__0___boxed), 7, 2);
lean_closure_set(v___f_374_, 0, v_x_367_);
lean_closure_set(v___f_374_, 1, v___y_368_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_366_, v___f_374_, v___y_369_, v___y_370_, v___y_371_, v___y_372_);
v___y_375_ = _res.v0;
v___y_376_ = _res.v1;
}
if (v___y_376_ == 0)
{
struct lean_results_1 _res = {v___y_375_, v___y_376_};
return _res;
}
else
{
uint8_t v_tag_377_; 
v_tag_377_ = 1;
struct lean_results_1 _res = {v___y_375_, v_tag_377_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq_spec__0___redArg___boxed(lean_object* v_mvarId_378_, lean_object* v_x_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_, lean_object* v___y_385_){
_start:
{
lean_object* v_res_386_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq_spec__0___redArg(v_mvarId_378_, v_x_379_, v___y_380_, v___y_381_, v___y_382_, v___y_383_, v___y_384_);
v_res_386_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_386_, 0, _res.v0);
}
lean_dec(v___y_384_);
lean_dec_ref(v___y_383_);
lean_dec(v___y_382_);
lean_dec_ref(v___y_381_);
lean_dec(v___y_380_);
return v_res_386_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq_spec__0(lean_object* v_00_u03b1_387_, lean_object* v_mvarId_388_, lean_object* v_x_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq_spec__0___redArg(v_mvarId_388_, v_x_389_, v___y_390_, v___y_391_, v___y_392_, v___y_393_, v___y_394_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq_spec__0___boxed(lean_object* v_00_u03b1_398_, lean_object* v_mvarId_399_, lean_object* v_x_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_){
_start:
{
lean_object* v_res_407_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq_spec__0(v_00_u03b1_398_, v_mvarId_399_, v_x_400_, v___y_401_, v___y_402_, v___y_403_, v___y_404_, v___y_405_);
v_res_407_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_407_, 0, _res.v0);
}
lean_dec(v___y_405_);
lean_dec_ref(v___y_404_);
lean_dec(v___y_403_);
lean_dec_ref(v___y_402_);
lean_dec(v___y_401_);
return v_res_407_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq___lam__0(lean_object* v_____r_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_){
_start:
{
uint8_t v___x_415_; uint8_t v_tag_416_; lean_object* v___x_417_; 
v___x_415_ = 1;
v_tag_416_ = 0;
v___x_417_ = lean_box(v___x_415_);
struct lean_results_1 _res = {v___x_417_, v_tag_416_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq___lam__0___boxed(lean_object* v_____r_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_){
_start:
{
lean_object* v_res_425_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq___lam__0(v_____r_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_, v___y_423_);
v_res_425_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_425_, 0, _res.v0);
}
lean_dec(v___y_423_);
lean_dec_ref(v___y_422_);
lean_dec(v___y_421_);
lean_dec_ref(v___y_420_);
lean_dec(v___y_419_);
return v_res_425_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq___lam__1(lean_object* v_eqs_426_, lean_object* v_mvarId_427_, lean_object* v___f_428_, lean_object* v___x_429_, lean_object* v_xs_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_){
_start:
{
if (lean_obj_tag(v_eqs_426_) == 1)
{
lean_object* v_head_437_; lean_object* v_tail_438_; lean_object* v___x_440_; uint8_t v_isShared_441_; uint8_t v_isSharedCheck_598_; 
v_head_437_ = lean_ctor_get(v_eqs_426_, 0);
v_tail_438_ = lean_ctor_get(v_eqs_426_, 1);
v_isSharedCheck_598_ = !lean_is_exclusive(v_eqs_426_);
if (v_isSharedCheck_598_ == 0)
{
v___x_440_ = v_eqs_426_;
v_isShared_441_ = v_isSharedCheck_598_;
goto v_resetjp_439_;
}
else
{
lean_inc(v_tail_438_);
lean_inc(v_head_437_);
lean_dec(v_eqs_426_);
v___x_440_ = lean_box(0);
v_isShared_441_ = v_isSharedCheck_598_;
goto v_resetjp_439_;
}
v_resetjp_439_:
{
lean_object* v___y_443_; lean_object* v___y_444_; lean_object* v___y_445_; lean_object* v___y_446_; lean_object* v___y_447_; lean_object* v___x_495_; lean_object* v_mvarId_496_; lean_object* v_xs_497_; lean_object* v_eqsNew_498_; lean_object* v___x_500_; uint8_t v_isShared_501_; uint8_t v_isSharedCheck_596_; 
v___x_495_ = lean_st_ref_take(v___y_431_);
v_mvarId_496_ = lean_ctor_get(v___x_495_, 0);
v_xs_497_ = lean_ctor_get(v___x_495_, 1);
v_eqsNew_498_ = lean_ctor_get(v___x_495_, 3);
v_isSharedCheck_596_ = !lean_is_exclusive(v___x_495_);
if (v_isSharedCheck_596_ == 0)
{
lean_object* v_unused_597_; 
v_unused_597_ = lean_ctor_get(v___x_495_, 2);
lean_dec(v_unused_597_);
v___x_500_ = v___x_495_;
v_isShared_501_ = v_isSharedCheck_596_;
goto v_resetjp_499_;
}
else
{
lean_inc(v_eqsNew_498_);
lean_inc(v_xs_497_);
lean_inc(v_mvarId_496_);
lean_dec(v___x_495_);
v___x_500_ = lean_box(0);
v_isShared_501_ = v_isSharedCheck_596_;
goto v_resetjp_499_;
}
v___jp_442_:
{
lean_object* v___x_448_; lean_object* v___y_449_; uint8_t v___y_450_; 
v___x_448_ = lean_box(0);
lean_inc(v_head_437_);
{
struct lean_results_1 _res = l_Lean_Meta_injection(v_mvarId_427_, v_head_437_, v___x_448_, v___y_444_, v___y_445_, v___y_446_, v___y_447_);
v___y_449_ = _res.v0;
v___y_450_ = _res.v1;
}
if (v___y_450_ == 0)
{
lean_del_object(v___x_440_);
lean_dec(v_head_437_);
if (!lean_is_scalar(v___y_449_))
{
lean_object* v_mvarId_454_; lean_object* v_newEqs_455_; lean_object* v___x_456_; lean_object* v_xs_457_; lean_object* v_eqs_458_; lean_object* v_eqsNew_459_; lean_object* v___x_461_; uint8_t v_isShared_462_; uint8_t v_isSharedCheck_471_; 
v_mvarId_454_ = lean_ctor_get(v___y_449_, 0);
lean_inc(v_mvarId_454_);
v_newEqs_455_ = lean_ctor_get(v___y_449_, 1);
lean_inc_ref(v_newEqs_455_);
lean_dec_ref_known(v___y_449_, 3);
v___x_456_ = lean_st_ref_take(v___y_443_);
v_xs_457_ = lean_ctor_get(v___x_456_, 1);
v_eqs_458_ = lean_ctor_get(v___x_456_, 2);
v_eqsNew_459_ = lean_ctor_get(v___x_456_, 3);
v_isSharedCheck_471_ = !lean_is_exclusive(v___x_456_);
if (v_isSharedCheck_471_ == 0)
{
lean_object* v_unused_472_; 
v_unused_472_ = lean_ctor_get(v___x_456_, 0);
lean_dec(v_unused_472_);
v___x_461_ = v___x_456_;
v_isShared_462_ = v_isSharedCheck_471_;
goto v_resetjp_460_;
}
else
{
lean_inc(v_eqsNew_459_);
lean_inc(v_eqs_458_);
lean_inc(v_xs_457_);
lean_dec(v___x_456_);
v___x_461_ = lean_box(0);
v_isShared_462_ = v_isSharedCheck_471_;
goto v_resetjp_460_;
}
v_resetjp_460_:
{
lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_467_; 
v___x_463_ = lean_box(0);
v___x_464_ = lean_array_to_list(v_newEqs_455_);
v___x_465_ = l_List_appendTR___redArg(v___x_464_, v_eqs_458_);
if (v_isShared_462_ == 0)
{
lean_ctor_set(v___x_461_, 2, v___x_465_);
lean_ctor_set(v___x_461_, 0, v_mvarId_454_);
v___x_467_ = v___x_461_;
goto v_reusejp_466_;
}
else
{
lean_object* v_reuseFailAlloc_470_; 
v_reuseFailAlloc_470_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_470_, 0, v_mvarId_454_);
lean_ctor_set(v_reuseFailAlloc_470_, 1, v_xs_457_);
lean_ctor_set(v_reuseFailAlloc_470_, 2, v___x_465_);
lean_ctor_set(v_reuseFailAlloc_470_, 3, v_eqsNew_459_);
v___x_467_ = v_reuseFailAlloc_470_;
goto v_reusejp_466_;
}
v_reusejp_466_:
{
lean_object* v___x_468_; lean_object* v___x_469_; 
v___x_468_ = lean_st_ref_put(v___y_443_, v___x_467_);
lean_inc(v___y_447_);
lean_inc_ref(v___y_446_);
lean_inc(v___y_445_);
lean_inc_ref(v___y_444_);
lean_inc(v___y_443_);
v___x_469_ = lean_apply_7(v___f_428_, v___x_463_, v___y_443_, v___y_444_, v___y_445_, v___y_446_, v___y_447_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_469_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_469_);
lean_dec_ref(v___x_469_);
return _res;
}
}
}
else
{
uint8_t v___x_451_; uint8_t v_tag_452_; lean_object* v___x_453_; 
lean_dec_ref(v___f_428_);
v___x_451_ = 0;
v_tag_452_ = 0;
v___x_453_ = lean_box(v___x_451_);
struct lean_results_1 _res = {v___x_453_, v_tag_452_};
return _res;
}
}
else
{
uint8_t v___x_473_; 
v___x_473_ = l_Lean_Exception_isInterrupt(v___y_449_);
if (v___x_473_ == 0)
{
uint8_t v___x_474_; 
lean_inc(v___y_449_);
v___x_474_ = l_Lean_Exception_isRuntime(v___y_449_);
if (v___x_474_ == 0)
{
lean_object* v___x_475_; lean_object* v_mvarId_476_; lean_object* v_xs_477_; lean_object* v_eqs_478_; lean_object* v_eqsNew_479_; lean_object* v___x_481_; uint8_t v_isShared_482_; uint8_t v_isSharedCheck_492_; 
lean_dec(v___y_449_);
v___x_475_ = lean_st_ref_take(v___y_443_);
v_mvarId_476_ = lean_ctor_get(v___x_475_, 0);
v_xs_477_ = lean_ctor_get(v___x_475_, 1);
v_eqs_478_ = lean_ctor_get(v___x_475_, 2);
v_eqsNew_479_ = lean_ctor_get(v___x_475_, 3);
v_isSharedCheck_492_ = !lean_is_exclusive(v___x_475_);
if (v_isSharedCheck_492_ == 0)
{
v___x_481_ = v___x_475_;
v_isShared_482_ = v_isSharedCheck_492_;
goto v_resetjp_480_;
}
else
{
lean_inc(v_eqsNew_479_);
lean_inc(v_eqs_478_);
lean_inc(v_xs_477_);
lean_inc(v_mvarId_476_);
lean_dec(v___x_475_);
v___x_481_ = lean_box(0);
v_isShared_482_ = v_isSharedCheck_492_;
goto v_resetjp_480_;
}
v_resetjp_480_:
{
lean_object* v___x_483_; lean_object* v___x_485_; 
v___x_483_ = lean_box(0);
if (v_isShared_441_ == 0)
{
lean_ctor_set(v___x_440_, 1, v_eqsNew_479_);
v___x_485_ = v___x_440_;
goto v_reusejp_484_;
}
else
{
lean_object* v_reuseFailAlloc_491_; 
v_reuseFailAlloc_491_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_491_, 0, v_head_437_);
lean_ctor_set(v_reuseFailAlloc_491_, 1, v_eqsNew_479_);
v___x_485_ = v_reuseFailAlloc_491_;
goto v_reusejp_484_;
}
v_reusejp_484_:
{
lean_object* v___x_487_; 
if (v_isShared_482_ == 0)
{
lean_ctor_set(v___x_481_, 3, v___x_485_);
v___x_487_ = v___x_481_;
goto v_reusejp_486_;
}
else
{
lean_object* v_reuseFailAlloc_490_; 
v_reuseFailAlloc_490_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_490_, 0, v_mvarId_476_);
lean_ctor_set(v_reuseFailAlloc_490_, 1, v_xs_477_);
lean_ctor_set(v_reuseFailAlloc_490_, 2, v_eqs_478_);
lean_ctor_set(v_reuseFailAlloc_490_, 3, v___x_485_);
v___x_487_ = v_reuseFailAlloc_490_;
goto v_reusejp_486_;
}
v_reusejp_486_:
{
lean_object* v___x_488_; lean_object* v___x_489_; 
v___x_488_ = lean_st_ref_put(v___y_443_, v___x_487_);
lean_inc(v___y_447_);
lean_inc_ref(v___y_446_);
lean_inc(v___y_445_);
lean_inc_ref(v___y_444_);
lean_inc(v___y_443_);
v___x_489_ = lean_apply_7(v___f_428_, v___x_483_, v___y_443_, v___y_444_, v___y_445_, v___y_446_, v___y_447_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_489_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_489_);
lean_dec_ref(v___x_489_);
return _res;
}
}
}
}
else
{
uint8_t v_tag_493_; 
lean_del_object(v___x_440_);
lean_dec(v_head_437_);
lean_dec_ref(v___f_428_);
v_tag_493_ = 1;
struct lean_results_1 _res = {v___y_449_, v_tag_493_};
return _res;
}
}
else
{
uint8_t v_tag_494_; 
lean_del_object(v___x_440_);
lean_dec(v_head_437_);
lean_dec_ref(v___f_428_);
v_tag_494_ = 1;
struct lean_results_1 _res = {v___y_449_, v_tag_494_};
return _res;
}
}
}
v_resetjp_499_:
{
lean_object* v___x_503_; 
if (v_isShared_501_ == 0)
{
lean_ctor_set(v___x_500_, 2, v_tail_438_);
v___x_503_ = v___x_500_;
goto v_reusejp_502_;
}
else
{
lean_object* v_reuseFailAlloc_595_; 
v_reuseFailAlloc_595_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_595_, 0, v_mvarId_496_);
lean_ctor_set(v_reuseFailAlloc_595_, 1, v_xs_497_);
lean_ctor_set(v_reuseFailAlloc_595_, 2, v_tail_438_);
lean_ctor_set(v_reuseFailAlloc_595_, 3, v_eqsNew_498_);
v___x_503_ = v_reuseFailAlloc_595_;
goto v_reusejp_502_;
}
v_reusejp_502_:
{
lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; 
v___x_504_ = lean_st_ref_put(v___y_431_, v___x_503_);
lean_inc(v_head_437_);
v___x_505_ = l_Lean_mkFVar(v_head_437_);
lean_inc_ref(v___x_505_);
v___x_506_ = lean_infer_type(v___x_505_, v___y_432_, v___y_433_, v___y_434_, v___y_435_);
if (lean_ptr_tag(v___x_506_) == 0)
{
lean_object* v_a_507_; lean_object* v___y_509_; lean_object* v___y_510_; lean_object* v___y_511_; lean_object* v___y_512_; lean_object* v___y_513_; lean_object* v___y_552_; uint8_t v___y_553_; 
v_a_507_ = lean_ctor_get(v___x_506_, 0);
lean_inc_n(v_a_507_, 2);
lean_dec_ref_known(v___x_506_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_matchEq_x3f(v_a_507_, v___y_432_, v___y_433_, v___y_434_, v___y_435_);
v___y_552_ = _res.v0;
v___y_553_ = _res.v1;
}
if (v___y_553_ == 0)
{
if (lean_obj_tag(v___y_552_) == 1)
{
lean_object* v_val_554_; lean_object* v_snd_555_; lean_object* v_fst_556_; lean_object* v_snd_557_; lean_object* v___y_558_; uint8_t v___y_559_; 
v_val_554_ = lean_ctor_get(v___y_552_, 0);
lean_inc(v_val_554_);
lean_dec_ref_known(v___y_552_, 1);
v_snd_555_ = lean_ctor_get(v_val_554_, 1);
lean_inc(v_snd_555_);
lean_dec(v_val_554_);
v_fst_556_ = lean_ctor_get(v_snd_555_, 0);
lean_inc_n(v_fst_556_, 2);
v_snd_557_ = lean_ctor_get(v_snd_555_, 1);
lean_inc_n(v_snd_557_, 2);
lean_dec(v_snd_555_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_fst_556_, v_snd_557_, v___y_432_, v___y_433_, v___y_434_, v___y_435_);
v___y_558_ = _res.v0;
v___y_559_ = _res.v1;
}
if (v___y_559_ == 0)
{
uint8_t v___x_560_; uint8_t v___x_561_; 
v___x_560_ = 1;
v___x_561_ = lean_unbox(v___y_558_);
if (v___x_561_ == 0)
{
lean_object* v___y_562_; uint8_t v___y_563_; 
lean_inc(v_snd_557_);
lean_inc(v_mvarId_427_);
{
struct lean_results_1 _res = l_Lean_MVarId_closeIfDistinctFloatLits(v_mvarId_427_, v___x_505_, v_fst_556_, v_snd_557_, v___y_432_, v___y_433_, v___y_434_, v___y_435_);
v___y_562_ = _res.v0;
v___y_563_ = _res.v1;
}
if (v___y_563_ == 0)
{
uint8_t v___x_564_; 
v___x_564_ = lean_unbox(v___y_562_);
lean_dec(v___y_562_);
if (v___x_564_ == 0)
{
uint8_t v___x_565_; 
lean_dec(v___y_558_);
v___x_565_ = l_Lean_Expr_isFVar(v_snd_557_);
if (v___x_565_ == 0)
{
lean_dec(v_snd_557_);
v___y_509_ = v___y_431_;
v___y_510_ = v___y_432_;
v___y_511_ = v___y_433_;
v___y_512_ = v___y_434_;
v___y_513_ = v___y_435_;
goto v___jp_508_;
}
else
{
lean_object* v___x_566_; uint8_t v___x_567_; 
v___x_566_ = l_Lean_Expr_fvarId_x21(v_snd_557_);
lean_dec(v_snd_557_);
v___x_567_ = l_List_elem___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS_spec__0(v___x_566_, v_xs_430_);
if (v___x_567_ == 0)
{
lean_dec(v___x_566_);
v___y_509_ = v___y_431_;
v___y_510_ = v___y_432_;
v___y_511_ = v___y_433_;
v___y_512_ = v___y_434_;
v___y_513_ = v___y_435_;
goto v___jp_508_;
}
else
{
lean_object* v___y_568_; uint8_t v___y_569_; 
lean_dec(v_a_507_);
lean_del_object(v___x_440_);
lean_dec(v___x_429_);
lean_dec_ref(v___f_428_);
lean_dec(v_mvarId_427_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_substRHS(v_head_437_, v___x_566_, v___y_431_, v___y_432_, v___y_433_, v___y_434_, v___y_435_);
v___y_568_ = _res.v0;
v___y_569_ = _res.v1;
}
lean_dec(v___x_566_);
if (v___y_569_ == 0)
{
uint8_t v_tag_570_; lean_object* v___x_571_; 
lean_dec(v___y_568_);
v_tag_570_ = 0;
v___x_571_ = lean_box(v___x_560_);
struct lean_results_1 _res = {v___x_571_, v_tag_570_};
return _res;
}
else
{
uint8_t v_tag_572_; 
v_tag_572_ = 1;
struct lean_results_1 _res = {v___y_568_, v_tag_572_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_573_; 
lean_dec(v_snd_557_);
lean_dec(v_a_507_);
lean_del_object(v___x_440_);
lean_dec(v_head_437_);
lean_dec(v___x_429_);
lean_dec_ref(v___f_428_);
lean_dec(v_mvarId_427_);
v_tag_573_ = 0;
struct lean_results_1 _res = {v___y_558_, v_tag_573_};
return _res;
}
}
else
{
lean_dec(v___y_558_);
lean_dec(v_snd_557_);
lean_dec(v_a_507_);
lean_del_object(v___x_440_);
lean_dec(v_head_437_);
lean_dec(v___x_429_);
lean_dec_ref(v___f_428_);
lean_dec(v_mvarId_427_);
struct lean_results_1 _res = {v___y_562_, v___y_563_};
return _res;
}
}
else
{
lean_object* v___y_574_; uint8_t v___y_575_; 
lean_dec(v___y_558_);
lean_dec(v_snd_557_);
lean_dec(v_fst_556_);
lean_dec(v_a_507_);
lean_dec_ref(v___x_505_);
lean_del_object(v___x_440_);
lean_dec(v___x_429_);
lean_dec_ref(v___f_428_);
{
struct lean_results_1 _res = l_Lean_MVarId_clear(v_mvarId_427_, v_head_437_, v___y_432_, v___y_433_, v___y_434_, v___y_435_);
v___y_574_ = _res.v0;
v___y_575_ = _res.v1;
}
if (v___y_575_ == 0)
{
lean_object* v___x_576_; lean_object* v_xs_577_; lean_object* v_eqs_578_; lean_object* v_eqsNew_579_; lean_object* v___x_581_; uint8_t v_isShared_582_; uint8_t v_isSharedCheck_589_; 
v___x_576_ = lean_st_ref_take(v___y_431_);
v_xs_577_ = lean_ctor_get(v___x_576_, 1);
v_eqs_578_ = lean_ctor_get(v___x_576_, 2);
v_eqsNew_579_ = lean_ctor_get(v___x_576_, 3);
v_isSharedCheck_589_ = !lean_is_exclusive(v___x_576_);
if (v_isSharedCheck_589_ == 0)
{
lean_object* v_unused_590_; 
v_unused_590_ = lean_ctor_get(v___x_576_, 0);
lean_dec(v_unused_590_);
v___x_581_ = v___x_576_;
v_isShared_582_ = v_isSharedCheck_589_;
goto v_resetjp_580_;
}
else
{
lean_inc(v_eqsNew_579_);
lean_inc(v_eqs_578_);
lean_inc(v_xs_577_);
lean_dec(v___x_576_);
v___x_581_ = lean_box(0);
v_isShared_582_ = v_isSharedCheck_589_;
goto v_resetjp_580_;
}
v_resetjp_580_:
{
lean_object* v___x_584_; 
if (v_isShared_582_ == 0)
{
lean_ctor_set(v___x_581_, 0, v___y_574_);
v___x_584_ = v___x_581_;
goto v_reusejp_583_;
}
else
{
lean_object* v_reuseFailAlloc_588_; 
v_reuseFailAlloc_588_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_588_, 0, v___y_574_);
lean_ctor_set(v_reuseFailAlloc_588_, 1, v_xs_577_);
lean_ctor_set(v_reuseFailAlloc_588_, 2, v_eqs_578_);
lean_ctor_set(v_reuseFailAlloc_588_, 3, v_eqsNew_579_);
v___x_584_ = v_reuseFailAlloc_588_;
goto v_reusejp_583_;
}
v_reusejp_583_:
{
lean_object* v___x_585_; uint8_t v_tag_586_; lean_object* v___x_587_; 
v___x_585_ = lean_st_ref_put(v___y_431_, v___x_584_);
v_tag_586_ = 0;
v___x_587_ = lean_box(v___x_560_);
struct lean_results_1 _res = {v___x_587_, v_tag_586_};
return _res;
}
}
}
else
{
uint8_t v_tag_591_; 
v_tag_591_ = 1;
struct lean_results_1 _res = {v___y_574_, v_tag_591_};
return _res;
}
}
}
else
{
lean_dec(v_snd_557_);
lean_dec(v_fst_556_);
lean_dec(v_a_507_);
lean_dec_ref(v___x_505_);
lean_del_object(v___x_440_);
lean_dec(v_head_437_);
lean_dec(v___x_429_);
lean_dec_ref(v___f_428_);
lean_dec(v_mvarId_427_);
struct lean_results_1 _res = {v___y_558_, v___y_559_};
return _res;
}
}
else
{
lean_dec(v___y_552_);
lean_dec_ref(v___x_505_);
v___y_509_ = v___y_431_;
v___y_510_ = v___y_432_;
v___y_511_ = v___y_433_;
v___y_512_ = v___y_434_;
v___y_513_ = v___y_435_;
goto v___jp_508_;
}
}
else
{
uint8_t v_tag_592_; 
lean_dec(v_a_507_);
lean_dec_ref(v___x_505_);
lean_del_object(v___x_440_);
lean_dec(v_head_437_);
lean_dec(v___x_429_);
lean_dec_ref(v___f_428_);
lean_dec(v_mvarId_427_);
v_tag_592_ = 1;
struct lean_results_1 _res = {v___y_552_, v_tag_592_};
return _res;
}
v___jp_508_:
{
lean_object* v___y_514_; uint8_t v___y_515_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchHEq_x3f(v_a_507_, v___y_510_, v___y_511_, v___y_512_, v___y_513_);
v___y_514_ = _res.v0;
v___y_515_ = _res.v1;
}
if (v___y_515_ == 0)
{
if (lean_obj_tag(v___y_514_) == 1)
{
uint8_t v___x_516_; lean_object* v___y_517_; uint8_t v___y_518_; 
lean_dec_ref_known(v___y_514_, 1);
v___x_516_ = 1;
lean_inc(v_head_437_);
lean_inc(v_mvarId_427_);
{
struct lean_results_1 _res = l_Lean_Meta_heqToEq(v_mvarId_427_, v_head_437_, v___x_516_, v___y_510_, v___y_511_, v___y_512_, v___y_513_);
v___y_517_ = _res.v0;
v___y_518_ = _res.v1;
}
if (v___y_518_ == 0)
{
lean_object* v_fst_519_; lean_object* v_snd_520_; lean_object* v___x_522_; uint8_t v_isShared_523_; uint8_t v_isSharedCheck_549_; 
v_fst_519_ = lean_ctor_get(v___y_517_, 0);
v_snd_520_ = lean_ctor_get(v___y_517_, 1);
v_isSharedCheck_549_ = !lean_is_exclusive(v___y_517_);
if (v_isSharedCheck_549_ == 0)
{
v___x_522_ = v___y_517_;
v_isShared_523_ = v_isSharedCheck_549_;
goto v_resetjp_521_;
}
else
{
lean_inc(v_snd_520_);
lean_inc(v_fst_519_);
lean_dec(v___y_517_);
v___x_522_ = lean_box(0);
v_isShared_523_ = v_isSharedCheck_549_;
goto v_resetjp_521_;
}
v_resetjp_521_:
{
uint8_t v___x_524_; 
v___x_524_ = l_Lean_instBEqMVarId_beq(v_snd_520_, v_mvarId_427_);
if (v___x_524_ == 0)
{
lean_object* v___x_525_; lean_object* v_xs_526_; lean_object* v_eqs_527_; lean_object* v_eqsNew_528_; lean_object* v___x_530_; uint8_t v_isShared_531_; uint8_t v_isSharedCheck_541_; 
lean_del_object(v___x_440_);
lean_dec(v_head_437_);
lean_dec(v___x_429_);
lean_dec_ref(v___f_428_);
lean_dec(v_mvarId_427_);
v___x_525_ = lean_st_ref_take(v___y_509_);
v_xs_526_ = lean_ctor_get(v___x_525_, 1);
v_eqs_527_ = lean_ctor_get(v___x_525_, 2);
v_eqsNew_528_ = lean_ctor_get(v___x_525_, 3);
v_isSharedCheck_541_ = !lean_is_exclusive(v___x_525_);
if (v_isSharedCheck_541_ == 0)
{
lean_object* v_unused_542_; 
v_unused_542_ = lean_ctor_get(v___x_525_, 0);
lean_dec(v_unused_542_);
v___x_530_ = v___x_525_;
v_isShared_531_ = v_isSharedCheck_541_;
goto v_resetjp_529_;
}
else
{
lean_inc(v_eqsNew_528_);
lean_inc(v_eqs_527_);
lean_inc(v_xs_526_);
lean_dec(v___x_525_);
v___x_530_ = lean_box(0);
v_isShared_531_ = v_isSharedCheck_541_;
goto v_resetjp_529_;
}
v_resetjp_529_:
{
lean_object* v___x_533_; 
if (v_isShared_523_ == 0)
{
lean_ctor_set_tag(v___x_522_, 1);
lean_ctor_set(v___x_522_, 1, v_eqs_527_);
v___x_533_ = v___x_522_;
goto v_reusejp_532_;
}
else
{
lean_object* v_reuseFailAlloc_540_; 
v_reuseFailAlloc_540_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_540_, 0, v_fst_519_);
lean_ctor_set(v_reuseFailAlloc_540_, 1, v_eqs_527_);
v___x_533_ = v_reuseFailAlloc_540_;
goto v_reusejp_532_;
}
v_reusejp_532_:
{
lean_object* v___x_535_; 
if (v_isShared_531_ == 0)
{
lean_ctor_set(v___x_530_, 2, v___x_533_);
lean_ctor_set(v___x_530_, 0, v_snd_520_);
v___x_535_ = v___x_530_;
goto v_reusejp_534_;
}
else
{
lean_object* v_reuseFailAlloc_539_; 
v_reuseFailAlloc_539_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_539_, 0, v_snd_520_);
lean_ctor_set(v_reuseFailAlloc_539_, 1, v_xs_526_);
lean_ctor_set(v_reuseFailAlloc_539_, 2, v___x_533_);
lean_ctor_set(v_reuseFailAlloc_539_, 3, v_eqsNew_528_);
v___x_535_ = v_reuseFailAlloc_539_;
goto v_reusejp_534_;
}
v_reusejp_534_:
{
lean_object* v___x_536_; uint8_t v_tag_537_; lean_object* v___x_538_; 
v___x_536_ = lean_st_ref_put(v___y_509_, v___x_535_);
v_tag_537_ = 0;
v___x_538_ = lean_box(v___x_516_);
struct lean_results_1 _res = {v___x_538_, v_tag_537_};
return _res;
}
}
}
}
else
{
uint8_t v___x_543_; lean_object* v___y_544_; uint8_t v___y_545_; 
lean_del_object(v___x_522_);
lean_dec(v_snd_520_);
lean_dec(v_fst_519_);
v___x_543_ = 0;
lean_inc(v_mvarId_427_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_trySubstVarsAndContradiction(v_mvarId_427_, v___x_429_, v___y_510_, v___y_511_, v___y_512_, v___y_513_);
v___y_544_ = _res.v0;
v___y_545_ = _res.v1;
}
if (v___y_545_ == 0)
{
uint8_t v___x_546_; 
v___x_546_ = lean_unbox(v___y_544_);
lean_dec(v___y_544_);
if (v___x_546_ == 0)
{
v___y_443_ = v___y_509_;
v___y_444_ = v___y_510_;
v___y_445_ = v___y_511_;
v___y_446_ = v___y_512_;
v___y_447_ = v___y_513_;
goto v___jp_442_;
}
else
{
uint8_t v_tag_547_; lean_object* v___x_548_; 
lean_del_object(v___x_440_);
lean_dec(v_head_437_);
lean_dec_ref(v___f_428_);
lean_dec(v_mvarId_427_);
v_tag_547_ = 0;
v___x_548_ = lean_box(v___x_543_);
struct lean_results_1 _res = {v___x_548_, v_tag_547_};
return _res;
}
}
else
{
lean_del_object(v___x_440_);
lean_dec(v_head_437_);
lean_dec_ref(v___f_428_);
lean_dec(v_mvarId_427_);
struct lean_results_1 _res = {v___y_544_, v___y_545_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_550_; 
lean_del_object(v___x_440_);
lean_dec(v_head_437_);
lean_dec(v___x_429_);
lean_dec_ref(v___f_428_);
lean_dec(v_mvarId_427_);
v_tag_550_ = 1;
struct lean_results_1 _res = {v___y_517_, v_tag_550_};
return _res;
}
}
else
{
lean_dec(v___y_514_);
lean_dec(v___x_429_);
v___y_443_ = v___y_509_;
v___y_444_ = v___y_510_;
v___y_445_ = v___y_511_;
v___y_446_ = v___y_512_;
v___y_447_ = v___y_513_;
goto v___jp_442_;
}
}
else
{
uint8_t v_tag_551_; 
lean_del_object(v___x_440_);
lean_dec(v_head_437_);
lean_dec(v___x_429_);
lean_dec_ref(v___f_428_);
lean_dec(v_mvarId_427_);
v_tag_551_ = 1;
struct lean_results_1 _res = {v___y_514_, v_tag_551_};
return _res;
}
}
}
else
{
lean_object* v_a_593_; uint8_t v_tag_594_; 
lean_dec_ref(v___x_505_);
lean_del_object(v___x_440_);
lean_dec(v_head_437_);
lean_dec(v___x_429_);
lean_dec_ref(v___f_428_);
lean_dec(v_mvarId_427_);
v_a_593_ = lean_ctor_get(v___x_506_, 0);
lean_inc(v_a_593_);
lean_dec_ref_known(v___x_506_, 1);
v_tag_594_ = 1;
struct lean_results_1 _res = {v_a_593_, v_tag_594_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_599_; lean_object* v___x_600_; 
lean_dec(v___x_429_);
lean_dec(v_mvarId_427_);
lean_dec(v_eqs_426_);
v___x_599_ = lean_box(0);
lean_inc(v___y_435_);
lean_inc_ref(v___y_434_);
lean_inc(v___y_433_);
lean_inc_ref(v___y_432_);
lean_inc(v___y_431_);
v___x_600_ = lean_apply_7(v___f_428_, v___x_599_, v___y_431_, v___y_432_, v___y_433_, v___y_434_, v___y_435_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_600_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_600_);
lean_dec_ref(v___x_600_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq___lam__1___boxed(lean_object* v_eqs_601_, lean_object* v_mvarId_602_, lean_object* v___f_603_, lean_object* v___x_604_, lean_object* v_xs_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_){
_start:
{
lean_object* v_res_612_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq___lam__1(v_eqs_601_, v_mvarId_602_, v___f_603_, v___x_604_, v_xs_605_, v___y_606_, v___y_607_, v___y_608_, v___y_609_, v___y_610_);
v_res_612_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_612_, 0, _res.v0);
}
lean_dec(v___y_610_);
lean_dec_ref(v___y_609_);
lean_dec(v___y_608_);
lean_dec_ref(v___y_607_);
lean_dec(v___y_606_);
lean_dec(v_xs_605_);
return v_res_612_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq(lean_object* v_a_614_, lean_object* v_a_615_, lean_object* v_a_616_, lean_object* v_a_617_, lean_object* v_a_618_){
_start:
{
lean_object* v___f_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v_mvarId_623_; lean_object* v_xs_624_; lean_object* v_eqs_625_; lean_object* v___y_626_; 
v___f_620_ = ((lean_object*)(l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq___closed__0));
v___x_621_ = lean_box(1);
v___x_622_ = lean_st_ref_get(v_a_614_);
v_mvarId_623_ = lean_ctor_get(v___x_622_, 0);
lean_inc_n(v_mvarId_623_, 2);
v_xs_624_ = lean_ctor_get(v___x_622_, 1);
lean_inc(v_xs_624_);
v_eqs_625_ = lean_ctor_get(v___x_622_, 2);
lean_inc(v_eqs_625_);
lean_dec(v___x_622_);
v___y_626_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq___lam__1___boxed), 11, 5);
lean_closure_set(v___y_626_, 0, v_eqs_625_);
lean_closure_set(v___y_626_, 1, v_mvarId_623_);
lean_closure_set(v___y_626_, 2, v___f_620_);
lean_closure_set(v___y_626_, 3, v___x_621_);
lean_closure_set(v___y_626_, 4, v_xs_624_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq_spec__0___redArg(v_mvarId_623_, v___y_626_, v_a_614_, v_a_615_, v_a_616_, v_a_617_, v_a_618_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq___boxed(lean_object* v_a_629_, lean_object* v_a_630_, lean_object* v_a_631_, lean_object* v_a_632_, lean_object* v_a_633_, lean_object* v_a_634_){
_start:
{
lean_object* v_res_635_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq(v_a_629_, v_a_630_, v_a_631_, v_a_632_, v_a_633_);
v_res_635_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_635_, 0, _res.v0);
}
lean_dec(v_a_633_);
lean_dec_ref(v_a_632_);
lean_dec(v_a_631_);
lean_dec_ref(v_a_630_);
lean_dec(v_a_629_);
return v_res_635_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_go(lean_object* v_a_636_, lean_object* v_a_637_, lean_object* v_a_638_, lean_object* v_a_639_, lean_object* v_a_640_){
_start:
{
lean_object* v___y_642_; uint8_t v___y_643_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_isDone___redArg(v_a_636_);
v___y_642_ = _res.v0;
v___y_643_ = _res.v1;
}
if (v___y_643_ == 0)
{
uint8_t v___x_644_; 
v___x_644_ = lean_unbox(v___y_642_);
if (v___x_644_ == 0)
{
lean_object* v___y_645_; uint8_t v___y_646_; 
lean_dec(v___y_642_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_processNextEq(v_a_636_, v_a_637_, v_a_638_, v_a_639_, v_a_640_);
v___y_645_ = _res.v0;
v___y_646_ = _res.v1;
}
if (v___y_646_ == 0)
{
uint8_t v___x_647_; 
v___x_647_ = lean_unbox(v___y_645_);
if (v___x_647_ == 0)
{
struct lean_results_1 _res = {v___y_645_, v___y_646_};
return _res;
}
else
{
lean_dec(v___y_645_);
goto _start;
}
}
else
{
struct lean_results_1 _res = {v___y_645_, v___y_646_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_642_, v___y_643_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_642_, v___y_643_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_go___boxed(lean_object* v_a_650_, lean_object* v_a_651_, lean_object* v_a_652_, lean_object* v_a_653_, lean_object* v_a_654_, lean_object* v_a_655_){
_start:
{
lean_object* v_res_656_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_go(v_a_650_, v_a_651_, v_a_652_, v_a_653_, v_a_654_);
v_res_656_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_656_, 0, _res.v0);
}
lean_dec(v_a_654_);
lean_dec_ref(v_a_653_);
lean_dec(v_a_652_);
lean_dec_ref(v_a_651_);
lean_dec(v_a_650_);
return v_res_656_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Meta_Match_simpH_spec__0___redArg___lam__0(lean_object* v_k_657_, lean_object* v_b_658_, lean_object* v_c_659_, lean_object* v___y_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_){
_start:
{
lean_object* v___x_665_; 
lean_inc(v___y_663_);
lean_inc_ref(v___y_662_);
lean_inc(v___y_661_);
lean_inc_ref(v___y_660_);
v___x_665_ = lean_apply_7(v_k_657_, v_b_658_, v_c_659_, v___y_660_, v___y_661_, v___y_662_, v___y_663_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_665_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_665_);
lean_dec_ref(v___x_665_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_Match_simpH_spec__0___redArg___lam__0___boxed(lean_object* v_k_666_, lean_object* v_b_667_, lean_object* v_c_668_, lean_object* v___y_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_){
_start:
{
lean_object* v_res_674_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Meta_Match_simpH_spec__0___redArg___lam__0(v_k_666_, v_b_667_, v_c_668_, v___y_669_, v___y_670_, v___y_671_, v___y_672_);
v_res_674_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_674_, 0, _res.v0);
}
lean_dec(v___y_672_);
lean_dec_ref(v___y_671_);
lean_dec(v___y_670_);
lean_dec_ref(v___y_669_);
return v_res_674_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Meta_Match_simpH_spec__0___redArg(lean_object* v_type_675_, lean_object* v_k_676_, uint8_t v_cleanupAnnotations_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_){
_start:
{
lean_object* v___f_683_; uint8_t v___x_684_; lean_object* v___x_685_; lean_object* v___y_686_; uint8_t v___y_687_; 
v___f_683_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00Lean_Meta_Match_simpH_spec__0___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_683_, 0, v_k_676_);
v___x_684_ = 0;
v___x_685_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_684_, v___x_685_, v_type_675_, v___f_683_, v_cleanupAnnotations_677_, v___x_684_, v___y_678_, v___y_679_, v___y_680_, v___y_681_);
v___y_686_ = _res.v0;
v___y_687_ = _res.v1;
}
if (v___y_687_ == 0)
{
uint8_t v_tag_688_; 
v_tag_688_ = 0;
struct lean_results_1 _res = {v___y_686_, v_tag_688_};
return _res;
}
else
{
uint8_t v_tag_689_; 
v_tag_689_ = 1;
struct lean_results_1 _res = {v___y_686_, v_tag_689_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_Match_simpH_spec__0___redArg___boxed(lean_object* v_type_690_, lean_object* v_k_691_, lean_object* v_cleanupAnnotations_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_, lean_object* v___y_696_, lean_object* v___y_697_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_698_; lean_object* v_res_699_; 
v_cleanupAnnotations_boxed_698_ = lean_unbox(v_cleanupAnnotations_692_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Meta_Match_simpH_spec__0___redArg(v_type_690_, v_k_691_, v_cleanupAnnotations_boxed_698_, v___y_693_, v___y_694_, v___y_695_, v___y_696_);
v_res_699_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_699_, 0, _res.v0);
}
lean_dec(v___y_696_);
lean_dec_ref(v___y_695_);
lean_dec(v___y_694_);
lean_dec_ref(v___y_693_);
return v_res_699_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Meta_Match_simpH_spec__0(lean_object* v_00_u03b1_700_, lean_object* v_type_701_, lean_object* v_k_702_, uint8_t v_cleanupAnnotations_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_){
_start:
{
return l_Lean_Meta_forallTelescope___at___00Lean_Meta_Match_simpH_spec__0___redArg(v_type_701_, v_k_702_, v_cleanupAnnotations_703_, v___y_704_, v___y_705_, v___y_706_, v___y_707_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_Match_simpH_spec__0___boxed(lean_object* v_00_u03b1_711_, lean_object* v_type_712_, lean_object* v_k_713_, lean_object* v_cleanupAnnotations_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_, lean_object* v___y_718_, lean_object* v___y_719_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_720_; lean_object* v_res_721_; 
v_cleanupAnnotations_boxed_720_ = lean_unbox(v_cleanupAnnotations_714_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Meta_Match_simpH_spec__0(v_00_u03b1_711_, v_type_712_, v_k_713_, v_cleanupAnnotations_boxed_720_, v___y_715_, v___y_716_, v___y_717_, v___y_718_);
v_res_721_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_721_, 0, _res.v0);
}
lean_dec(v___y_718_);
lean_dec_ref(v___y_717_);
lean_dec(v___y_716_);
lean_dec_ref(v___y_715_);
return v_res_721_;
}
}
LEAN_EXPORT uint8_t l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___lam__0(lean_object* v_x_722_){
_start:
{
uint8_t v___x_723_; 
v___x_723_ = 0;
return v___x_723_;
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___lam__0___boxed(lean_object* v_x_724_){
_start:
{
uint8_t v_res_725_; lean_object* v_r_726_; 
v_res_725_ = l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___lam__0(v_x_724_);
lean_dec(v_x_724_);
v_r_726_ = lean_box(v_res_725_);
return v_r_726_;
}
}
LEAN_EXPORT uint8_t l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___lam__1(lean_object* v_fvarId_727_, lean_object* v_x_728_){
_start:
{
uint8_t v___x_729_; 
v___x_729_ = l_Lean_instBEqFVarId_beq(v_fvarId_727_, v_x_728_);
return v___x_729_;
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___lam__1___boxed(lean_object* v_fvarId_730_, lean_object* v_x_731_){
_start:
{
uint8_t v_res_732_; lean_object* v_r_733_; 
v_res_732_ = l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___lam__1(v_fvarId_730_, v_x_731_);
lean_dec(v_x_731_);
lean_dec(v_fvarId_730_);
v_r_733_ = lean_box(v_res_732_);
return v_r_733_;
}
}
static lean_object* _init_l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; 
v___x_735_ = lean_box(0);
v___x_736_ = lean_unsigned_to_nat(16u);
v___x_737_ = lean_mk_array(v___x_736_, v___x_735_);
return v___x_737_;
}
}
static lean_object* _init_l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___closed__2(void){
_start:
{
lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; 
v___x_738_ = lean_obj_once(&l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___closed__1, &l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___closed__1_once, _init_l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___closed__1);
v___x_739_ = lean_unsigned_to_nat(0u);
v___x_740_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_740_, 0, v___x_739_);
lean_ctor_set(v___x_740_, 1, v___x_738_);
return v___x_740_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg(lean_object* v_e_741_, lean_object* v_fvarId_742_, lean_object* v___y_743_){
_start:
{
lean_object* v___f_745_; lean_object* v___f_746_; lean_object* v___x_747_; uint8_t v_fst_749_; lean_object* v_mctx_750_; lean_object* v___y_768_; lean_object* v_mctx_773_; lean_object* v___x_774_; lean_object* v___x_775_; uint8_t v___x_776_; 
v___f_745_ = ((lean_object*)(l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___closed__0));
v___f_746_ = lean_alloc_closure((void*)(l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_746_, 0, v_fvarId_742_);
v___x_747_ = lean_st_ref_get(v___y_743_);
v_mctx_773_ = lean_ctor_get(v___x_747_, 0);
lean_inc_ref_n(v_mctx_773_, 2);
lean_dec(v___x_747_);
v___x_774_ = lean_obj_once(&l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___closed__2, &l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___closed__2_once, _init_l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___closed__2);
v___x_775_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_775_, 0, v___x_774_);
lean_ctor_set(v___x_775_, 1, v_mctx_773_);
v___x_776_ = l_Lean_Expr_hasFVar(v_e_741_);
if (v___x_776_ == 0)
{
uint8_t v___x_777_; 
v___x_777_ = l_Lean_Expr_hasMVar(v_e_741_);
if (v___x_777_ == 0)
{
lean_dec_ref_known(v___x_775_, 2);
lean_dec_ref(v___f_746_);
lean_dec_ref(v_e_741_);
v_fst_749_ = v___x_777_;
v_mctx_750_ = v_mctx_773_;
goto v___jp_748_;
}
else
{
lean_object* v___x_778_; 
lean_dec_ref(v_mctx_773_);
v___x_778_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_746_, v___f_745_, v_e_741_, v___x_775_);
v___y_768_ = v___x_778_;
goto v___jp_767_;
}
}
else
{
lean_object* v___x_779_; 
lean_dec_ref(v_mctx_773_);
v___x_779_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_746_, v___f_745_, v_e_741_, v___x_775_);
v___y_768_ = v___x_779_;
goto v___jp_767_;
}
v___jp_748_:
{
lean_object* v___x_751_; lean_object* v_cache_752_; lean_object* v_zetaDeltaFVarIds_753_; lean_object* v_postponed_754_; lean_object* v_diag_755_; lean_object* v___x_757_; uint8_t v_isShared_758_; uint8_t v_isSharedCheck_765_; 
v___x_751_ = lean_st_ref_take(v___y_743_);
v_cache_752_ = lean_ctor_get(v___x_751_, 1);
v_zetaDeltaFVarIds_753_ = lean_ctor_get(v___x_751_, 2);
v_postponed_754_ = lean_ctor_get(v___x_751_, 3);
v_diag_755_ = lean_ctor_get(v___x_751_, 4);
v_isSharedCheck_765_ = !lean_is_exclusive(v___x_751_);
if (v_isSharedCheck_765_ == 0)
{
lean_object* v_unused_766_; 
v_unused_766_ = lean_ctor_get(v___x_751_, 0);
lean_dec(v_unused_766_);
v___x_757_ = v___x_751_;
v_isShared_758_ = v_isSharedCheck_765_;
goto v_resetjp_756_;
}
else
{
lean_inc(v_diag_755_);
lean_inc(v_postponed_754_);
lean_inc(v_zetaDeltaFVarIds_753_);
lean_inc(v_cache_752_);
lean_dec(v___x_751_);
v___x_757_ = lean_box(0);
v_isShared_758_ = v_isSharedCheck_765_;
goto v_resetjp_756_;
}
v_resetjp_756_:
{
lean_object* v___x_760_; 
if (v_isShared_758_ == 0)
{
lean_ctor_set(v___x_757_, 0, v_mctx_750_);
v___x_760_ = v___x_757_;
goto v_reusejp_759_;
}
else
{
lean_object* v_reuseFailAlloc_764_; 
v_reuseFailAlloc_764_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_764_, 0, v_mctx_750_);
lean_ctor_set(v_reuseFailAlloc_764_, 1, v_cache_752_);
lean_ctor_set(v_reuseFailAlloc_764_, 2, v_zetaDeltaFVarIds_753_);
lean_ctor_set(v_reuseFailAlloc_764_, 3, v_postponed_754_);
lean_ctor_set(v_reuseFailAlloc_764_, 4, v_diag_755_);
v___x_760_ = v_reuseFailAlloc_764_;
goto v_reusejp_759_;
}
v_reusejp_759_:
{
lean_object* v___x_761_; uint8_t v_tag_762_; lean_object* v___x_763_; 
v___x_761_ = lean_st_ref_put(v___y_743_, v___x_760_);
v_tag_762_ = 0;
v___x_763_ = lean_box(v_fst_749_);
struct lean_results_1 _res = {v___x_763_, v_tag_762_};
return _res;
}
}
}
v___jp_767_:
{
lean_object* v_snd_769_; lean_object* v_fst_770_; lean_object* v_mctx_771_; uint8_t v___x_772_; 
v_snd_769_ = lean_ctor_get(v___y_768_, 1);
lean_inc(v_snd_769_);
v_fst_770_ = lean_ctor_get(v___y_768_, 0);
lean_inc(v_fst_770_);
lean_dec_ref(v___y_768_);
v_mctx_771_ = lean_ctor_get(v_snd_769_, 1);
lean_inc_ref(v_mctx_771_);
lean_dec(v_snd_769_);
v___x_772_ = lean_unbox(v_fst_770_);
lean_dec(v_fst_770_);
v_fst_749_ = v___x_772_;
v_mctx_750_ = v_mctx_771_;
goto v___jp_748_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg___boxed(lean_object* v_e_780_, lean_object* v_fvarId_781_, lean_object* v___y_782_, lean_object* v___y_783_){
_start:
{
lean_object* v_res_784_; 
{
struct lean_results_1 _res = l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg(v_e_780_, v_fvarId_781_, v___y_782_);
v_res_784_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_784_, 0, _res.v0);
}
lean_dec(v___y_782_);
return v_res_784_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1(lean_object* v_e_785_, lean_object* v_fvarId_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_){
_start:
{
return l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg(v_e_785_, v_fvarId_786_, v___y_788_);
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___boxed(lean_object* v_e_794_, lean_object* v_fvarId_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_){
_start:
{
lean_object* v_res_801_; 
{
struct lean_results_1 _res = l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1(v_e_794_, v_fvarId_795_, v___y_796_, v___y_797_, v___y_798_, v___y_799_);
v_res_801_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_801_, 0, _res.v0);
}
lean_dec(v___y_799_);
lean_dec_ref(v___y_798_);
lean_dec(v___y_797_);
lean_dec_ref(v___y_796_);
return v_res_801_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Match_simpH_spec__3___redArg(lean_object* v_mvarId_802_, lean_object* v_x_803_, lean_object* v___y_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_){
_start:
{
lean_object* v___y_809_; uint8_t v___y_810_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_802_, v_x_803_, v___y_804_, v___y_805_, v___y_806_, v___y_807_);
v___y_809_ = _res.v0;
v___y_810_ = _res.v1;
}
if (v___y_810_ == 0)
{
uint8_t v_tag_811_; 
v_tag_811_ = 0;
struct lean_results_1 _res = {v___y_809_, v_tag_811_};
return _res;
}
else
{
uint8_t v_tag_812_; 
v_tag_812_ = 1;
struct lean_results_1 _res = {v___y_809_, v_tag_812_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Match_simpH_spec__3___redArg___boxed(lean_object* v_mvarId_813_, lean_object* v_x_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_){
_start:
{
lean_object* v_res_820_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Match_simpH_spec__3___redArg(v_mvarId_813_, v_x_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_);
v_res_820_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_820_, 0, _res.v0);
}
lean_dec(v___y_818_);
lean_dec_ref(v___y_817_);
lean_dec(v___y_816_);
lean_dec_ref(v___y_815_);
return v_res_820_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Match_simpH_spec__3(lean_object* v_00_u03b1_821_, lean_object* v_mvarId_822_, lean_object* v_x_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_, lean_object* v___y_827_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_Match_simpH_spec__3___redArg(v_mvarId_822_, v_x_823_, v___y_824_, v___y_825_, v___y_826_, v___y_827_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Match_simpH_spec__3___boxed(lean_object* v_00_u03b1_831_, lean_object* v_mvarId_832_, lean_object* v_x_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_){
_start:
{
lean_object* v_res_839_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Match_simpH_spec__3(v_00_u03b1_831_, v_mvarId_832_, v_x_833_, v___y_834_, v___y_835_, v___y_836_, v___y_837_);
v_res_839_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_839_, 0, _res.v0);
}
lean_dec(v___y_837_);
lean_dec_ref(v___y_836_);
lean_dec(v___y_835_);
lean_dec_ref(v___y_834_);
return v_res_839_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_simpH___lam__0(lean_object* v_numEqs_840_, lean_object* v_ys_841_, lean_object* v_x_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_, lean_object* v___y_846_){
_start:
{
lean_object* v___x_848_; lean_object* v___x_849_; uint8_t v_tag_850_; 
v___x_848_ = lean_array_get_size(v_ys_841_);
v___x_849_ = lean_nat_sub(v___x_848_, v_numEqs_840_);
v_tag_850_ = 0;
struct lean_results_1 _res = {v___x_849_, v_tag_850_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_simpH___lam__0___boxed(lean_object* v_numEqs_851_, lean_object* v_ys_852_, lean_object* v_x_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_){
_start:
{
lean_object* v_res_859_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_simpH___lam__0(v_numEqs_851_, v_ys_852_, v_x_853_, v___y_854_, v___y_855_, v___y_856_, v___y_857_);
v_res_859_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_859_, 0, _res.v0);
}
lean_dec(v___y_857_);
lean_dec_ref(v___y_856_);
lean_dec(v___y_855_);
lean_dec_ref(v___y_854_);
lean_dec_ref(v_x_853_);
lean_dec_ref(v_ys_852_);
lean_dec(v_numEqs_851_);
return v_res_859_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Match_simpH_spec__2(lean_object* v_a_860_, lean_object* v_as_861_, size_t v_i_862_, size_t v_stop_863_, lean_object* v_b_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_){
_start:
{
lean_object* v_a_871_; uint8_t v___x_876_; 
v___x_876_ = lean_usize_dec_eq(v_i_862_, v_stop_863_);
if (v___x_876_ == 0)
{
lean_object* v___x_877_; lean_object* v___y_878_; uint8_t v___y_879_; 
v___x_877_ = lean_array_uget_borrowed(v_as_861_, v_i_862_);
lean_inc(v___x_877_);
lean_inc_ref(v_a_860_);
{
struct lean_results_1 _res = l_Lean_exprDependsOn___at___00Lean_Meta_Match_simpH_spec__1___redArg(v_a_860_, v___x_877_, v___y_866_);
v___y_878_ = _res.v0;
v___y_879_ = _res.v1;
}
if (v___y_879_ == 0)
{
uint8_t v___x_880_; 
v___x_880_ = lean_unbox(v___y_878_);
lean_dec(v___y_878_);
if (v___x_880_ == 0)
{
v_a_871_ = v_b_864_;
goto v___jp_870_;
}
else
{
lean_object* v___x_881_; 
lean_inc(v___x_877_);
v___x_881_ = lean_array_push(v_b_864_, v___x_877_);
v_a_871_ = v___x_881_;
goto v___jp_870_;
}
}
else
{
uint8_t v_tag_882_; 
lean_dec_ref(v_b_864_);
lean_dec_ref(v_a_860_);
v_tag_882_ = 1;
struct lean_results_1 _res = {v___y_878_, v_tag_882_};
return _res;
}
}
else
{
uint8_t v_tag_883_; 
lean_dec_ref(v_a_860_);
v_tag_883_ = 0;
struct lean_results_1 _res = {v_b_864_, v_tag_883_};
return _res;
}
v___jp_870_:
{
size_t v___x_872_; size_t v___x_873_; 
v___x_872_ = ((size_t)1ULL);
v___x_873_ = lean_usize_add(v_i_862_, v___x_872_);
v_i_862_ = v___x_873_;
v_b_864_ = v_a_871_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Match_simpH_spec__2___boxed(lean_object* v_a_884_, lean_object* v_as_885_, lean_object* v_i_886_, lean_object* v_stop_887_, lean_object* v_b_888_, lean_object* v___y_889_, lean_object* v___y_890_, lean_object* v___y_891_, lean_object* v___y_892_, lean_object* v___y_893_){
_start:
{
size_t v_i_boxed_894_; size_t v_stop_boxed_895_; lean_object* v_res_896_; 
v_i_boxed_894_ = lean_unbox_usize(v_i_886_);
lean_dec(v_i_886_);
v_stop_boxed_895_ = lean_unbox_usize(v_stop_887_);
lean_dec(v_stop_887_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Match_simpH_spec__2(v_a_884_, v_as_885_, v_i_boxed_894_, v_stop_boxed_895_, v_b_888_, v___y_889_, v___y_890_, v___y_891_, v___y_892_);
v_res_896_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_896_, 0, _res.v0);
}
lean_dec(v___y_892_);
lean_dec_ref(v___y_891_);
lean_dec(v___y_890_);
lean_dec_ref(v___y_889_);
lean_dec_ref(v_as_885_);
return v_res_896_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_simpH___lam__1(lean_object* v_snd_897_, uint8_t v___x_898_, lean_object* v___x_899_, lean_object* v___x_900_, lean_object* v___x_901_, lean_object* v_a_902_, lean_object* v___x_903_, lean_object* v___y_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_){
_start:
{
lean_object* v_a_910_; uint8_t v___x_917_; 
v___x_917_ = lean_nat_dec_lt(v___x_899_, v___x_900_);
if (v___x_917_ == 0)
{
lean_dec_ref(v_a_902_);
v_a_910_ = v___x_901_;
goto v___jp_909_;
}
else
{
size_t v___x_918_; size_t v___x_919_; lean_object* v___y_920_; uint8_t v___y_921_; 
v___x_918_ = ((size_t)0ULL);
v___x_919_ = lean_usize_of_nat(v___x_900_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Match_simpH_spec__2(v_a_902_, v___x_903_, v___x_918_, v___x_919_, v___x_901_, v___y_904_, v___y_905_, v___y_906_, v___y_907_);
v___y_920_ = _res.v0;
v___y_921_ = _res.v1;
}
if (v___y_921_ == 0)
{
v_a_910_ = v___y_920_;
goto v___jp_909_;
}
else
{
uint8_t v_tag_922_; 
lean_dec(v_snd_897_);
v_tag_922_ = 1;
struct lean_results_1 _res = {v___y_920_, v_tag_922_};
return _res;
}
}
v___jp_909_:
{
lean_object* v___y_911_; uint8_t v___y_912_; 
{
struct lean_results_1 _res = l_Lean_MVarId_revert(v_snd_897_, v_a_910_, v___x_898_, v___x_898_, v___y_904_, v___y_905_, v___y_906_, v___y_907_);
v___y_911_ = _res.v0;
v___y_912_ = _res.v1;
}
if (v___y_912_ == 0)
{
lean_object* v_snd_913_; lean_object* v___x_914_; uint8_t v_tag_915_; 
v_snd_913_ = lean_ctor_get(v___y_911_, 1);
lean_inc(v_snd_913_);
lean_dec(v___y_911_);
v___x_914_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_914_, 0, v_snd_913_);
v_tag_915_ = 0;
struct lean_results_1 _res = {v___x_914_, v_tag_915_};
return _res;
}
else
{
uint8_t v_tag_916_; 
v_tag_916_ = 1;
struct lean_results_1 _res = {v___y_911_, v_tag_916_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_simpH___lam__1___boxed(lean_object* v_snd_923_, lean_object* v___x_924_, lean_object* v___x_925_, lean_object* v___x_926_, lean_object* v___x_927_, lean_object* v_a_928_, lean_object* v___x_929_, lean_object* v___y_930_, lean_object* v___y_931_, lean_object* v___y_932_, lean_object* v___y_933_, lean_object* v___y_934_){
_start:
{
uint8_t v___x_5143__boxed_935_; lean_object* v_res_936_; 
v___x_5143__boxed_935_ = lean_unbox(v___x_924_);
{
struct lean_results_1 _res = l_Lean_Meta_Match_simpH___lam__1(v_snd_923_, v___x_5143__boxed_935_, v___x_925_, v___x_926_, v___x_927_, v_a_928_, v___x_929_, v___y_930_, v___y_931_, v___y_932_, v___y_933_);
v_res_936_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_936_, 0, _res.v0);
}
lean_dec(v___y_933_);
lean_dec_ref(v___y_932_);
lean_dec(v___y_931_);
lean_dec_ref(v___y_930_);
lean_dec_ref(v___x_929_);
lean_dec(v___x_926_);
lean_dec(v___x_925_);
return v_res_936_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_simpH___lam__2(lean_object* v_mvarId_937_, lean_object* v___x_938_, uint8_t v___x_939_, lean_object* v_xs_940_, lean_object* v___x_941_, lean_object* v___x_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_){
_start:
{
lean_object* v___y_948_; uint8_t v___y_949_; 
{
struct lean_results_1 _res = l_Lean_MVarId_revert(v_mvarId_937_, v___x_938_, v___x_939_, v___x_939_, v___y_943_, v___y_944_, v___y_945_, v___y_946_);
v___y_948_ = _res.v0;
v___y_949_ = _res.v1;
}
if (v___y_949_ == 0)
{
lean_object* v_snd_950_; lean_object* v___y_951_; uint8_t v___y_952_; 
v_snd_950_ = lean_ctor_get(v___y_948_, 1);
lean_inc_n(v_snd_950_, 2);
lean_dec(v___y_948_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_snd_950_, v___y_943_, v___y_944_, v___y_945_, v___y_946_);
v___y_951_ = _res.v0;
v___y_952_ = _res.v1;
}
if (v___y_952_ == 0)
{
lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___f_957_; 
v___x_953_ = lean_array_mk(v_xs_940_);
v___x_954_ = l_Array_reverse___redArg(v___x_953_);
v___x_955_ = lean_array_get_size(v___x_954_);
v___x_956_ = lean_box(v___x_939_);
lean_inc(v_snd_950_);
v___f_957_ = lean_alloc_closure((void*)(l_Lean_Meta_Match_simpH___lam__1___boxed), 12, 7);
lean_closure_set(v___f_957_, 0, v_snd_950_);
lean_closure_set(v___f_957_, 1, v___x_956_);
lean_closure_set(v___f_957_, 2, v___x_941_);
lean_closure_set(v___f_957_, 3, v___x_955_);
lean_closure_set(v___f_957_, 4, v___x_942_);
lean_closure_set(v___f_957_, 5, v___y_951_);
lean_closure_set(v___f_957_, 6, v___x_954_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_Match_simpH_spec__3___redArg(v_snd_950_, v___f_957_, v___y_943_, v___y_944_, v___y_945_, v___y_946_);
}
else
{
uint8_t v_tag_960_; 
lean_dec(v_snd_950_);
lean_dec_ref(v___x_942_);
lean_dec(v___x_941_);
lean_dec(v_xs_940_);
v_tag_960_ = 1;
struct lean_results_1 _res = {v___y_951_, v_tag_960_};
return _res;
}
}
else
{
uint8_t v_tag_961_; 
lean_dec_ref(v___x_942_);
lean_dec(v___x_941_);
lean_dec(v_xs_940_);
v_tag_961_ = 1;
struct lean_results_1 _res = {v___y_948_, v_tag_961_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_simpH___lam__2___boxed(lean_object* v_mvarId_962_, lean_object* v___x_963_, lean_object* v___x_964_, lean_object* v_xs_965_, lean_object* v___x_966_, lean_object* v___x_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_){
_start:
{
uint8_t v___x_5211__boxed_973_; lean_object* v_res_974_; 
v___x_5211__boxed_973_ = lean_unbox(v___x_964_);
{
struct lean_results_1 _res = l_Lean_Meta_Match_simpH___lam__2(v_mvarId_962_, v___x_963_, v___x_5211__boxed_973_, v_xs_965_, v___x_966_, v___x_967_, v___y_968_, v___y_969_, v___y_970_, v___y_971_);
v_res_974_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_974_, 0, _res.v0);
}
lean_dec(v___y_971_);
lean_dec_ref(v___y_970_);
lean_dec(v___y_969_);
lean_dec_ref(v___y_968_);
return v_res_974_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_simpH___lam__3(lean_object* v_mvarId_975_, lean_object* v___f_976_, lean_object* v_numEqs_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_){
_start:
{
lean_object* v___y_983_; uint8_t v___y_984_; 
lean_inc(v_mvarId_975_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_975_, v___y_978_, v___y_979_, v___y_980_, v___y_981_);
v___y_983_ = _res.v0;
v___y_984_ = _res.v1;
}
if (v___y_984_ == 0)
{
uint8_t v___x_985_; lean_object* v___y_986_; uint8_t v___y_987_; 
v___x_985_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Meta_Match_simpH_spec__0___redArg(v___y_983_, v___f_976_, v___x_985_, v___y_978_, v___y_979_, v___y_980_, v___y_981_);
v___y_986_ = _res.v0;
v___y_987_ = _res.v1;
}
if (v___y_987_ == 0)
{
lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___y_991_; uint8_t v___y_992_; 
v___x_988_ = lean_box(0);
v___x_989_ = lean_unsigned_to_nat(0u);
v___x_990_ = ((lean_object*)(l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_applySubst___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore(v_mvarId_975_, v___x_990_, v___x_985_, v___y_978_, v___y_979_, v___y_980_, v___y_981_);
v___y_991_ = _res.v0;
v___y_992_ = _res.v1;
}
if (v___y_992_ == 0)
{
lean_object* v___y_993_; uint8_t v___y_994_; 
{
struct lean_results_1 _res = l_Lean_Meta_introNCore(v___y_991_, v___y_986_, v___x_988_, v___x_985_, v___x_985_, v___y_978_, v___y_979_, v___y_980_, v___y_981_);
v___y_993_ = _res.v0;
v___y_994_ = _res.v1;
}
if (v___y_994_ == 0)
{
lean_object* v_fst_995_; lean_object* v_snd_996_; lean_object* v___y_997_; uint8_t v___y_998_; 
v_fst_995_ = lean_ctor_get(v___y_993_, 0);
lean_inc(v_fst_995_);
v_snd_996_ = lean_ctor_get(v___y_993_, 1);
lean_inc(v_snd_996_);
lean_dec(v___y_993_);
{
struct lean_results_1 _res = l_Lean_Meta_introNCore(v_snd_996_, v_numEqs_977_, v___x_988_, v___x_985_, v___x_985_, v___y_978_, v___y_979_, v___y_980_, v___y_981_);
v___y_997_ = _res.v0;
v___y_998_ = _res.v1;
}
if (v___y_998_ == 0)
{
lean_object* v_fst_999_; lean_object* v_snd_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___y_1005_; uint8_t v___y_1006_; 
v_fst_999_ = lean_ctor_get(v___y_997_, 0);
lean_inc(v_fst_999_);
v_snd_1000_ = lean_ctor_get(v___y_997_, 1);
lean_inc(v_snd_1000_);
lean_dec(v___y_997_);
v___x_1001_ = lean_array_to_list(v_fst_995_);
v___x_1002_ = lean_array_to_list(v_fst_999_);
v___x_1003_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1003_, 0, v_snd_1000_);
lean_ctor_set(v___x_1003_, 1, v___x_1001_);
lean_ctor_set(v___x_1003_, 2, v___x_1002_);
lean_ctor_set(v___x_1003_, 3, v___x_988_);
v___x_1004_ = lean_st_mk_ref(v___x_1003_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_SimpH_0__Lean_Meta_Match_SimpH_go(v___x_1004_, v___y_978_, v___y_979_, v___y_980_, v___y_981_);
v___y_1005_ = _res.v0;
v___y_1006_ = _res.v1;
}
if (v___y_1006_ == 0)
{
lean_object* v___x_1007_; uint8_t v___x_1008_; 
v___x_1007_ = lean_st_ref_get(v___x_1004_);
lean_dec(v___x_1004_);
v___x_1008_ = lean_unbox(v___y_1005_);
lean_dec(v___y_1005_);
if (v___x_1008_ == 0)
{
lean_object* v___x_1009_; uint8_t v_tag_1010_; 
lean_dec(v___x_1007_);
v___x_1009_ = lean_box(0);
v_tag_1010_ = 0;
struct lean_results_1 _res = {v___x_1009_, v_tag_1010_};
return _res;
}
else
{
lean_object* v_mvarId_1011_; lean_object* v_xs_1012_; lean_object* v_eqsNew_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___f_1017_; 
v_mvarId_1011_ = lean_ctor_get(v___x_1007_, 0);
lean_inc_n(v_mvarId_1011_, 2);
v_xs_1012_ = lean_ctor_get(v___x_1007_, 1);
lean_inc(v_xs_1012_);
v_eqsNew_1013_ = lean_ctor_get(v___x_1007_, 3);
lean_inc(v_eqsNew_1013_);
lean_dec(v___x_1007_);
v___x_1014_ = l_List_reverse___redArg(v_eqsNew_1013_);
v___x_1015_ = lean_array_mk(v___x_1014_);
v___x_1016_ = lean_box(v___x_985_);
v___f_1017_ = lean_alloc_closure((void*)(l_Lean_Meta_Match_simpH___lam__2___boxed), 11, 6);
lean_closure_set(v___f_1017_, 0, v_mvarId_1011_);
lean_closure_set(v___f_1017_, 1, v___x_1015_);
lean_closure_set(v___f_1017_, 2, v___x_1016_);
lean_closure_set(v___f_1017_, 3, v_xs_1012_);
lean_closure_set(v___f_1017_, 4, v___x_989_);
lean_closure_set(v___f_1017_, 5, v___x_990_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_Match_simpH_spec__3___redArg(v_mvarId_1011_, v___f_1017_, v___y_978_, v___y_979_, v___y_980_, v___y_981_);
}
}
else
{
uint8_t v_tag_1020_; 
lean_dec(v___x_1004_);
v_tag_1020_ = 1;
struct lean_results_1 _res = {v___y_1005_, v_tag_1020_};
return _res;
}
}
else
{
uint8_t v_tag_1021_; 
lean_dec(v_fst_995_);
v_tag_1021_ = 1;
struct lean_results_1 _res = {v___y_997_, v_tag_1021_};
return _res;
}
}
else
{
uint8_t v_tag_1022_; 
lean_dec(v_numEqs_977_);
v_tag_1022_ = 1;
struct lean_results_1 _res = {v___y_993_, v_tag_1022_};
return _res;
}
}
else
{
uint8_t v_tag_1023_; 
lean_dec(v___y_986_);
lean_dec(v_numEqs_977_);
v_tag_1023_ = 1;
struct lean_results_1 _res = {v___y_991_, v_tag_1023_};
return _res;
}
}
else
{
uint8_t v_tag_1024_; 
lean_dec(v_numEqs_977_);
lean_dec(v_mvarId_975_);
v_tag_1024_ = 1;
struct lean_results_1 _res = {v___y_986_, v_tag_1024_};
return _res;
}
}
else
{
uint8_t v_tag_1025_; 
lean_dec(v_numEqs_977_);
lean_dec_ref(v___f_976_);
lean_dec(v_mvarId_975_);
v_tag_1025_ = 1;
struct lean_results_1 _res = {v___y_983_, v_tag_1025_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_simpH___lam__3___boxed(lean_object* v_mvarId_1026_, lean_object* v___f_1027_, lean_object* v_numEqs_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_){
_start:
{
lean_object* v_res_1034_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_simpH___lam__3(v_mvarId_1026_, v___f_1027_, v_numEqs_1028_, v___y_1029_, v___y_1030_, v___y_1031_, v___y_1032_);
v_res_1034_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1034_, 0, _res.v0);
}
lean_dec(v___y_1032_);
lean_dec_ref(v___y_1031_);
lean_dec(v___y_1030_);
lean_dec_ref(v___y_1029_);
return v_res_1034_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_simpH(lean_object* v_mvarId_1035_, lean_object* v_numEqs_1036_, lean_object* v_a_1037_, lean_object* v_a_1038_, lean_object* v_a_1039_, lean_object* v_a_1040_){
_start:
{
lean_object* v___y_1043_; lean_object* v___x_1048_; uint8_t v_transparency_1049_; lean_object* v___f_1050_; uint8_t v___x_1051_; uint8_t v___x_1052_; 
v___x_1048_ = l_Lean_Meta_Context_config(v_a_1037_);
v_transparency_1049_ = lean_ctor_get_uint8(v___x_1048_, 9);
lean_dec_ref(v___x_1048_);
lean_inc(v_numEqs_1036_);
v___f_1050_ = lean_alloc_closure((void*)(l_Lean_Meta_Match_simpH___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1050_, 0, v_numEqs_1036_);
v___x_1051_ = 1;
v___x_1052_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_1049_, v___x_1051_);
if (v___x_1052_ == 0)
{
lean_object* v_keyedConfig_1053_; uint8_t v_trackZetaDelta_1054_; lean_object* v_zetaDeltaSet_1055_; lean_object* v_lctx_1056_; lean_object* v_localInstances_1057_; lean_object* v_defEqCtx_x3f_1058_; lean_object* v_synthPendingDepth_1059_; lean_object* v_customCanUnfoldPredicate_x3f_1060_; uint8_t v_univApprox_1061_; uint8_t v_inTypeClassResolution_1062_; uint8_t v_cacheInferType_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; 
v_keyedConfig_1053_ = lean_ctor_get(v_a_1037_, 0);
v_trackZetaDelta_1054_ = lean_ctor_get_uint8(v_a_1037_, sizeof(void*)*7);
v_zetaDeltaSet_1055_ = lean_ctor_get(v_a_1037_, 1);
v_lctx_1056_ = lean_ctor_get(v_a_1037_, 2);
v_localInstances_1057_ = lean_ctor_get(v_a_1037_, 3);
v_defEqCtx_x3f_1058_ = lean_ctor_get(v_a_1037_, 4);
v_synthPendingDepth_1059_ = lean_ctor_get(v_a_1037_, 5);
v_customCanUnfoldPredicate_x3f_1060_ = lean_ctor_get(v_a_1037_, 6);
v_univApprox_1061_ = lean_ctor_get_uint8(v_a_1037_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1062_ = lean_ctor_get_uint8(v_a_1037_, sizeof(void*)*7 + 2);
v_cacheInferType_1063_ = lean_ctor_get_uint8(v_a_1037_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_1053_);
v___x_1064_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_1051_, v_keyedConfig_1053_);
lean_inc(v_customCanUnfoldPredicate_x3f_1060_);
lean_inc(v_synthPendingDepth_1059_);
lean_inc(v_defEqCtx_x3f_1058_);
lean_inc_ref(v_localInstances_1057_);
lean_inc_ref(v_lctx_1056_);
lean_inc(v_zetaDeltaSet_1055_);
v___x_1065_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1065_, 0, v___x_1064_);
lean_ctor_set(v___x_1065_, 1, v_zetaDeltaSet_1055_);
lean_ctor_set(v___x_1065_, 2, v_lctx_1056_);
lean_ctor_set(v___x_1065_, 3, v_localInstances_1057_);
lean_ctor_set(v___x_1065_, 4, v_defEqCtx_x3f_1058_);
lean_ctor_set(v___x_1065_, 5, v_synthPendingDepth_1059_);
lean_ctor_set(v___x_1065_, 6, v_customCanUnfoldPredicate_x3f_1060_);
lean_ctor_set_uint8(v___x_1065_, sizeof(void*)*7, v_trackZetaDelta_1054_);
lean_ctor_set_uint8(v___x_1065_, sizeof(void*)*7 + 1, v_univApprox_1061_);
lean_ctor_set_uint8(v___x_1065_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1062_);
lean_ctor_set_uint8(v___x_1065_, sizeof(void*)*7 + 3, v_cacheInferType_1063_);
{
struct lean_results_1 _res = l_Lean_Meta_Match_simpH___lam__3(v_mvarId_1035_, v___f_1050_, v_numEqs_1036_, v___x_1065_, v_a_1038_, v_a_1039_, v_a_1040_);
v___x_1066_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1066_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1065_, 7);
v___y_1043_ = v___x_1066_;
goto v___jp_1042_;
}
else
{
lean_object* v___x_1067_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_simpH___lam__3(v_mvarId_1035_, v___f_1050_, v_numEqs_1036_, v_a_1037_, v_a_1038_, v_a_1039_, v_a_1040_);
v___x_1067_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1067_, 0, _res.v0);
}
v___y_1043_ = v___x_1067_;
goto v___jp_1042_;
}
v___jp_1042_:
{
if (lean_ptr_tag(v___y_1043_) == 0)
{
lean_object* v_a_1044_; uint8_t v_tag_1045_; 
v_a_1044_ = lean_ctor_get(v___y_1043_, 0);
lean_inc(v_a_1044_);
lean_dec_ref_known(v___y_1043_, 1);
v_tag_1045_ = 0;
struct lean_results_1 _res = {v_a_1044_, v_tag_1045_};
return _res;
}
else
{
lean_object* v_a_1046_; uint8_t v_tag_1047_; 
v_a_1046_ = lean_ctor_get(v___y_1043_, 0);
lean_inc(v_a_1046_);
lean_dec_ref_known(v___y_1043_, 1);
v_tag_1047_ = 1;
struct lean_results_1 _res = {v_a_1046_, v_tag_1047_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_simpH___boxed(lean_object* v_mvarId_1068_, lean_object* v_numEqs_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_, lean_object* v_a_1073_, lean_object* v_a_1074_){
_start:
{
lean_object* v_res_1075_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_simpH(v_mvarId_1068_, v_numEqs_1069_, v_a_1070_, v_a_1071_, v_a_1072_, v_a_1073_);
v_res_1075_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1075_, 0, _res.v0);
}
lean_dec(v_a_1073_);
lean_dec_ref(v_a_1072_);
lean_dec(v_a_1071_);
lean_dec_ref(v_a_1070_);
return v_res_1075_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_simpH_x3f(lean_object* v_h_1076_, lean_object* v_numEqs_1077_, lean_object* v_a_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_){
_start:
{
lean_object* v___x_1083_; lean_object* v___y_1084_; uint8_t v___y_1085_; 
v___x_1083_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_h_1076_, v___x_1083_, v_a_1078_, v_a_1079_, v_a_1080_, v_a_1081_);
v___y_1084_ = _res.v0;
v___y_1085_ = _res.v1;
}
if (v___y_1085_ == 0)
{
lean_object* v___x_1086_; lean_object* v___y_1087_; uint8_t v___y_1088_; 
v___x_1086_ = l_Lean_Expr_mvarId_x21(v___y_1084_);
lean_dec(v___y_1084_);
{
struct lean_results_1 _res = l_Lean_Meta_Match_simpH(v___x_1086_, v_numEqs_1077_, v_a_1078_, v_a_1079_, v_a_1080_, v_a_1081_);
v___y_1087_ = _res.v0;
v___y_1088_ = _res.v1;
}
if (v___y_1088_ == 0)
{
if (!lean_is_scalar(v___y_1087_))
{
lean_object* v_val_1091_; lean_object* v___x_1093_; uint8_t v_isShared_1094_; uint8_t v_isSharedCheck_1102_; 
v_val_1091_ = lean_ctor_get(v___y_1087_, 0);
v_isSharedCheck_1102_ = !lean_is_exclusive(v___y_1087_);
if (v_isSharedCheck_1102_ == 0)
{
v___x_1093_ = v___y_1087_;
v_isShared_1094_ = v_isSharedCheck_1102_;
goto v_resetjp_1092_;
}
else
{
lean_inc(v_val_1091_);
lean_dec(v___y_1087_);
v___x_1093_ = lean_box(0);
v_isShared_1094_ = v_isSharedCheck_1102_;
goto v_resetjp_1092_;
}
v_resetjp_1092_:
{
lean_object* v___y_1095_; uint8_t v___y_1096_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_val_1091_, v_a_1078_, v_a_1079_, v_a_1080_, v_a_1081_);
v___y_1095_ = _res.v0;
v___y_1096_ = _res.v1;
}
if (v___y_1096_ == 0)
{
lean_object* v___x_1098_; 
if (v_isShared_1094_ == 0)
{
lean_ctor_set(v___x_1093_, 0, v___y_1095_);
v___x_1098_ = v___x_1093_;
goto v_reusejp_1097_;
}
else
{
lean_object* v_reuseFailAlloc_1100_; 
v_reuseFailAlloc_1100_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1100_, 0, v___y_1095_);
v___x_1098_ = v_reuseFailAlloc_1100_;
goto v_reusejp_1097_;
}
v_reusejp_1097_:
{
uint8_t v_tag_1099_; 
v_tag_1099_ = 0;
struct lean_results_1 _res = {v___x_1098_, v_tag_1099_};
return _res;
}
}
else
{
uint8_t v_tag_1101_; 
lean_del_object(v___x_1093_);
v_tag_1101_ = 1;
struct lean_results_1 _res = {v___y_1095_, v_tag_1101_};
return _res;
}
}
}
else
{
lean_object* v___x_1089_; uint8_t v_tag_1090_; 
v___x_1089_ = lean_box(0);
v_tag_1090_ = 0;
struct lean_results_1 _res = {v___x_1089_, v_tag_1090_};
return _res;
}
}
else
{
uint8_t v_tag_1103_; 
v_tag_1103_ = 1;
struct lean_results_1 _res = {v___y_1087_, v_tag_1103_};
return _res;
}
}
else
{
uint8_t v_tag_1104_; 
lean_dec(v_numEqs_1077_);
v_tag_1104_ = 1;
struct lean_results_1 _res = {v___y_1084_, v_tag_1104_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_simpH_x3f___boxed(lean_object* v_h_1105_, lean_object* v_numEqs_1106_, lean_object* v_a_1107_, lean_object* v_a_1108_, lean_object* v_a_1109_, lean_object* v_a_1110_, lean_object* v_a_1111_){
_start:
{
lean_object* v_res_1112_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_simpH_x3f(v_h_1105_, v_numEqs_1106_, v_a_1107_, v_a_1108_, v_a_1109_, v_a_1110_);
v_res_1112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1112_, 0, _res.v0);
}
lean_dec(v_a_1110_);
lean_dec_ref(v_a_1109_);
lean_dec(v_a_1108_);
lean_dec_ref(v_a_1107_);
return v_res_1112_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Contradiction(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Cleanup(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Match_SimpH(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Contradiction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Cleanup(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Match_SimpH(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Contradiction(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Cleanup(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Match_SimpH(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Contradiction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Cleanup(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Match_SimpH(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Match_SimpH(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Match_SimpH(builtin);
}
#ifdef __cplusplus
}
#endif
