// Lean compiler output
// Module: Lean.Meta.Tactic.BVDecide.Prover.Cegar.Subsolver
// Imports: public import Lean.Meta.Tactic.BVDecide.Prover.Cegar.Basic public import Lean.Meta.Tactic.BVDecide.Prover.Cegar.BitVec public import Lean.Meta.Tactic.BVDecide.Normalize import Lean.Meta.Tactic.BVDecide.External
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
extern lean_object* l_Lean_instMonadExceptOfExceptionCoreM;
lean_object* l_StateRefT_x27_instMonadExceptOf___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadExceptOf___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_BvSolverM_push___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ST_Prim_Ref_modifyGetUnsafe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Internal_Sat_AIG_empty___redArg();
lean_object* l_Std_Internal_Sat_AIG_toCNF_State_empty___redArg(lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_BvSolverM_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ST_Prim_Ref_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadControlReaderT___redArg();
lean_object* l_Lean_Cadical_Solver_new();
lean_object* l_Lean_Meta_Tactic_BVDecide_External_SatOptions_ofMode(uint8_t);
lean_object* l_Lean_Meta_Tactic_BVDecide_External_SatOptions_addIncremental(lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_External_SatOptions_configureSolver(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_const___override(uint8_t);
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
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_instMonadControlStateRefT_x27___redArg();
lean_object* l_ReaderT_pure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadControlTOfPure___redArg(lean_object*);
lean_object* l_instMonadControlTOfMonadControl___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadControlTOfMonadControl___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_TacticContext_preProcessContext(lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessContext_new(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_mkFreshExprMVar(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_withContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_bind___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Core_instMonadQuotationCoreM;
lean_object* l_StateRefT_x27_lift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_instMonadFunctor___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadLift___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadFunctor___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_instAddMessageContextMetaM;
lean_object* l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* l_ST_Prim_mkRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_SatAtBVLogical_of(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_filterMapM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_LemmaM_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_BvSolverM_pop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_reconstructCounterExample(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_ReifyM_atomsAssignmentMap___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_BvSolverM_solve___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0___closed__0 = (const lean_object*)&l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0___closed__0_value;
static lean_once_cell_t l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0___closed__1;
static lean_once_cell_t l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0___closed__2;
static lean_once_cell_t l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0___closed__3;
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0;
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init___at___00Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init___at___00Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__1_spec__1___boxed(lean_object*);
static const lean_array_object l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__1___closed__0 = (const lean_object*)&l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__1___boxed(lean_object*);
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__0;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__1;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__2;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__3;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__4;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__5;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__6;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__7;
static const lean_array_object l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__8 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__8_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__0;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__1;
static const lean_array_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__2_value;
static const lean_array_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__2_value),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__2_value),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__3_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__4 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__5;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__6;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__7;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__5___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__5___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__0;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__1;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__2_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__3_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__4_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__5_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__6 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__6_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__0;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__1;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__2;
static const lean_array_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__4(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "False"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__0_value),LEAN_SCALAR_PTR_LITERAL(227, 122, 176, 177, 50, 175, 152, 12)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__2;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__3;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__4;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__7___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__7___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___closed__0;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___closed__1;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__0_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__1_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__2_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__3_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__4 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__4_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__5 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__5_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__6 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__0_value),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__1_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__7 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__7_value),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__2_value),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__3_value),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__4_value),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__5_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__8 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__8_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__8_value),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__6_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__9 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__9_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "bv_decide"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__0_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "True"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(78, 21, 103, 131, 118, 13, 187, 164)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__2_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Failed to reify subsolver hypothesis "};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_lift___boxed, .m_arity = 6, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__0_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadLift___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__2;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__3;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__4;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__5;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__6;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__7;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__8;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__9;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__10;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__11;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__12;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__13;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__14;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__15;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__16;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__17;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__18;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__19;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__20;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__21;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__22;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__23;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__24;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__25;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__26;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__27;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__28;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__29;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__30;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__31;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_instMonadFunctor___aux__1___boxed, .m_arity = 7, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__32 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__32_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadFunctor___redArg___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__33 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__33_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__34;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__35;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__36_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__36;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__37;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__38_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__38;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__39_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__39;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__40_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__40;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__41_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__41;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__42_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__42;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__43_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__43;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__44 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__44_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___boxed, .m_arity = 14, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__44_value)} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__45 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__45_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__46_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__46;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__47_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__47;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__48_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__48;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__49_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__49;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__50_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__50;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__51_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__51;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__52_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__52;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__53_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__53;
static const lean_array_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__54 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__54_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__55_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__55;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushReified___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushReified___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushReified(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushReified___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__0;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__1;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pop___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_BvSolverM_pop___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pop___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pop___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pop___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_ReifyM_atomsAssignmentMap___boxed, .m_arity = 12, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__3___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__3___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__3___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__3___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_BvSolverM_solve___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0___closed__1(void){
_start:
{
lean_object* v___x_5_; lean_object* v___x_6_; lean_object* v___x_7_; 
v___x_5_ = lean_box(0);
v___x_6_ = lean_unsigned_to_nat(16u);
v___x_7_ = lean_mk_array(v___x_6_, v___x_5_);
return v___x_7_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0___closed__2(void){
_start:
{
lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; 
v___x_8_ = lean_obj_once(&l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0___closed__1, &l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0___closed__1_once, _init_l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0___closed__1);
v___x_9_ = lean_unsigned_to_nat(0u);
v___x_10_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_10_, 0, v___x_9_);
lean_ctor_set(v___x_10_, 1, v___x_8_);
return v___x_10_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0___closed__3(void){
_start:
{
lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; 
v___x_11_ = lean_obj_once(&l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0___closed__2, &l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0___closed__2_once, _init_l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0___closed__2);
v___x_12_ = ((lean_object*)(l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0___closed__0));
v___x_13_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_13_, 0, v___x_12_);
lean_ctor_set(v___x_13_, 1, v___x_11_);
return v___x_13_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0(void){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = lean_obj_once(&l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0___closed__3, &l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0___closed__3_once, _init_l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0___closed__3);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init___at___00Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__1_spec__1(lean_object* v_aig_15_){
_start:
{
lean_object* v_decls_16_; lean_object* v___x_17_; uint8_t v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; 
v_decls_16_ = lean_ctor_get(v_aig_15_, 0);
v___x_17_ = lean_array_get_size(v_decls_16_);
v___x_18_ = 0;
v___x_19_ = lean_box(v___x_18_);
v___x_20_ = lean_mk_array(v___x_17_, v___x_19_);
return v___x_20_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init___at___00Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__1_spec__1___boxed(lean_object* v_aig_21_){
_start:
{
lean_object* v_res_22_; 
v_res_22_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init___at___00Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__1_spec__1(v_aig_21_);
lean_dec_ref(v_aig_21_);
return v_res_22_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__1(lean_object* v_aig_25_){
_start:
{
lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; 
v___x_26_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__1___closed__0));
v___x_27_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init___at___00Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__1_spec__1(v_aig_25_);
v___x_28_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_28_, 0, v___x_26_);
lean_ctor_set(v___x_28_, 1, v___x_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__1___boxed(lean_object* v_aig_29_){
_start:
{
lean_object* v_res_30_; 
v_res_30_ = l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__1(v_aig_29_);
lean_dec_ref(v_aig_29_);
return v_res_30_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__0(void){
_start:
{
lean_object* v___x_31_; 
v___x_31_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_31_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__1(void){
_start:
{
lean_object* v___x_32_; lean_object* v___x_33_; 
v___x_32_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__0, &l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__0);
v___x_33_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_33_, 0, v___x_32_);
return v___x_33_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__2(void){
_start:
{
lean_object* v___x_34_; lean_object* v___x_35_; 
v___x_34_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__1);
v___x_35_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_35_, 0, v___x_34_);
lean_ctor_set(v___x_35_, 1, v___x_34_);
lean_ctor_set(v___x_35_, 2, v___x_34_);
lean_ctor_set(v___x_35_, 3, v___x_34_);
return v___x_35_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__3(void){
_start:
{
lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; 
v___x_36_ = lean_box(0);
v___x_37_ = lean_unsigned_to_nat(16u);
v___x_38_ = lean_mk_array(v___x_37_, v___x_36_);
return v___x_38_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__4(void){
_start:
{
lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; 
v___x_39_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__3, &l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__3);
v___x_40_ = lean_unsigned_to_nat(0u);
v___x_41_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_41_, 0, v___x_40_);
lean_ctor_set(v___x_41_, 1, v___x_39_);
return v___x_41_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__5(void){
_start:
{
lean_object* v___x_42_; lean_object* v___x_43_; 
v___x_42_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__4, &l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__4);
v___x_43_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_43_, 0, v___x_42_);
lean_ctor_set(v___x_43_, 1, v___x_42_);
return v___x_43_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__6(void){
_start:
{
lean_object* v___x_44_; lean_object* v___x_45_; 
v___x_44_ = l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0;
v___x_45_ = l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__1(v___x_44_);
return v___x_45_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__7(void){
_start:
{
lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; 
v___x_46_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__6, &l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__6_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__6);
v___x_47_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__5, &l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__5_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__5);
v___x_48_ = l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0;
v___x_49_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_49_, 0, v___x_48_);
lean_ctor_set(v___x_49_, 1, v___x_47_);
lean_ctor_set(v___x_49_, 2, v___x_46_);
return v___x_49_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg(lean_object* v_ctx_52_, lean_object* v_mvar_53_, lean_object* v_reifyState_54_, uint8_t v_trackFunAtoms_55_){
_start:
{
lean_object* v_config_57_; lean_object* v_exprDef_58_; lean_object* v_certDef_59_; lean_object* v_reflectionDef_60_; lean_object* v_solver_61_; lean_object* v_lratPath_62_; lean_object* v_restrictedTypes_63_; lean_object* v___x_65_; uint8_t v_isShared_66_; uint8_t v_isSharedCheck_103_; 
v_config_57_ = lean_ctor_get(v_ctx_52_, 5);
v_exprDef_58_ = lean_ctor_get(v_ctx_52_, 0);
v_certDef_59_ = lean_ctor_get(v_ctx_52_, 1);
v_reflectionDef_60_ = lean_ctor_get(v_ctx_52_, 2);
v_solver_61_ = lean_ctor_get(v_ctx_52_, 3);
v_lratPath_62_ = lean_ctor_get(v_ctx_52_, 4);
v_restrictedTypes_63_ = lean_ctor_get(v_ctx_52_, 6);
v_isSharedCheck_103_ = !lean_is_exclusive(v_ctx_52_);
if (v_isSharedCheck_103_ == 0)
{
v___x_65_ = v_ctx_52_;
v_isShared_66_ = v_isSharedCheck_103_;
goto v_resetjp_64_;
}
else
{
lean_inc(v_restrictedTypes_63_);
lean_inc(v_config_57_);
lean_inc(v_lratPath_62_);
lean_inc(v_solver_61_);
lean_inc(v_reflectionDef_60_);
lean_inc(v_certDef_59_);
lean_inc(v_exprDef_58_);
lean_dec(v_ctx_52_);
v___x_65_ = lean_box(0);
v_isShared_66_ = v_isSharedCheck_103_;
goto v_resetjp_64_;
}
v_resetjp_64_:
{
lean_object* v_timeout_67_; uint8_t v_trimProofs_68_; uint8_t v_binaryProofs_69_; uint8_t v_acNf_70_; uint8_t v_andFlattening_71_; uint8_t v_embeddedConstraintSubst_72_; uint8_t v_graphviz_73_; lean_object* v_maxSteps_74_; uint8_t v_solverMode_75_; lean_object* v_cegarRounds_76_; uint8_t v_eprSymBreak_77_; uint8_t v_eprProjections_78_; uint8_t v_eprRepairStratification_79_; lean_object* v___x_81_; uint8_t v_isShared_82_; uint8_t v_isSharedCheck_102_; 
v_timeout_67_ = lean_ctor_get(v_config_57_, 0);
v_trimProofs_68_ = lean_ctor_get_uint8(v_config_57_, sizeof(void*)*3);
v_binaryProofs_69_ = lean_ctor_get_uint8(v_config_57_, sizeof(void*)*3 + 1);
v_acNf_70_ = lean_ctor_get_uint8(v_config_57_, sizeof(void*)*3 + 2);
v_andFlattening_71_ = lean_ctor_get_uint8(v_config_57_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_72_ = lean_ctor_get_uint8(v_config_57_, sizeof(void*)*3 + 4);
v_graphviz_73_ = lean_ctor_get_uint8(v_config_57_, sizeof(void*)*3 + 8);
v_maxSteps_74_ = lean_ctor_get(v_config_57_, 1);
v_solverMode_75_ = lean_ctor_get_uint8(v_config_57_, sizeof(void*)*3 + 10);
v_cegarRounds_76_ = lean_ctor_get(v_config_57_, 2);
v_eprSymBreak_77_ = lean_ctor_get_uint8(v_config_57_, sizeof(void*)*3 + 13);
v_eprProjections_78_ = lean_ctor_get_uint8(v_config_57_, sizeof(void*)*3 + 14);
v_eprRepairStratification_79_ = lean_ctor_get_uint8(v_config_57_, sizeof(void*)*3 + 15);
v_isSharedCheck_102_ = !lean_is_exclusive(v_config_57_);
if (v_isSharedCheck_102_ == 0)
{
v___x_81_ = v_config_57_;
v_isShared_82_ = v_isSharedCheck_102_;
goto v_resetjp_80_;
}
else
{
lean_inc(v_cegarRounds_76_);
lean_inc(v_maxSteps_74_);
lean_inc(v_timeout_67_);
lean_dec(v_config_57_);
v___x_81_ = lean_box(0);
v_isShared_82_ = v_isSharedCheck_102_;
goto v_resetjp_80_;
}
v_resetjp_80_:
{
uint8_t v___x_83_; lean_object* v___x_85_; 
v___x_83_ = 0;
lean_inc(v_timeout_67_);
if (v_isShared_82_ == 0)
{
v___x_85_ = v___x_81_;
goto v_reusejp_84_;
}
else
{
lean_object* v_reuseFailAlloc_101_; 
v_reuseFailAlloc_101_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_101_, 0, v_timeout_67_);
lean_ctor_set(v_reuseFailAlloc_101_, 1, v_maxSteps_74_);
lean_ctor_set(v_reuseFailAlloc_101_, 2, v_cegarRounds_76_);
lean_ctor_set_uint8(v_reuseFailAlloc_101_, sizeof(void*)*3, v_trimProofs_68_);
lean_ctor_set_uint8(v_reuseFailAlloc_101_, sizeof(void*)*3 + 1, v_binaryProofs_69_);
lean_ctor_set_uint8(v_reuseFailAlloc_101_, sizeof(void*)*3 + 2, v_acNf_70_);
lean_ctor_set_uint8(v_reuseFailAlloc_101_, sizeof(void*)*3 + 3, v_andFlattening_71_);
lean_ctor_set_uint8(v_reuseFailAlloc_101_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_72_);
lean_ctor_set_uint8(v_reuseFailAlloc_101_, sizeof(void*)*3 + 8, v_graphviz_73_);
lean_ctor_set_uint8(v_reuseFailAlloc_101_, sizeof(void*)*3 + 10, v_solverMode_75_);
lean_ctor_set_uint8(v_reuseFailAlloc_101_, sizeof(void*)*3 + 13, v_eprSymBreak_77_);
lean_ctor_set_uint8(v_reuseFailAlloc_101_, sizeof(void*)*3 + 14, v_eprProjections_78_);
lean_ctor_set_uint8(v_reuseFailAlloc_101_, sizeof(void*)*3 + 15, v_eprRepairStratification_79_);
v___x_85_ = v_reuseFailAlloc_101_;
goto v_reusejp_84_;
}
v_reusejp_84_:
{
lean_object* v_ctx_87_; 
lean_ctor_set_uint8(v___x_85_, sizeof(void*)*3 + 5, v___x_83_);
lean_ctor_set_uint8(v___x_85_, sizeof(void*)*3 + 6, v___x_83_);
lean_ctor_set_uint8(v___x_85_, sizeof(void*)*3 + 7, v___x_83_);
lean_ctor_set_uint8(v___x_85_, sizeof(void*)*3 + 9, v___x_83_);
lean_ctor_set_uint8(v___x_85_, sizeof(void*)*3 + 11, v_trackFunAtoms_55_);
lean_ctor_set_uint8(v___x_85_, sizeof(void*)*3 + 12, v___x_83_);
if (v_isShared_66_ == 0)
{
lean_ctor_set(v___x_65_, 5, v___x_85_);
v_ctx_87_ = v___x_65_;
goto v_reusejp_86_;
}
else
{
lean_object* v_reuseFailAlloc_100_; 
v_reuseFailAlloc_100_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_100_, 0, v_exprDef_58_);
lean_ctor_set(v_reuseFailAlloc_100_, 1, v_certDef_59_);
lean_ctor_set(v_reuseFailAlloc_100_, 2, v_reflectionDef_60_);
lean_ctor_set(v_reuseFailAlloc_100_, 3, v_solver_61_);
lean_ctor_set(v_reuseFailAlloc_100_, 4, v_lratPath_62_);
lean_ctor_set(v_reuseFailAlloc_100_, 5, v___x_85_);
lean_ctor_set(v_reuseFailAlloc_100_, 6, v_restrictedTypes_63_);
v_ctx_87_ = v_reuseFailAlloc_100_;
goto v_reusejp_86_;
}
v_reusejp_86_:
{
lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; uint8_t v_tag_99_; 
v___x_88_ = l_Lean_Cadical_Solver_new();
v___x_89_ = l_Lean_Meta_Tactic_BVDecide_External_SatOptions_ofMode(v_solverMode_75_);
v___x_90_ = l_Lean_Meta_Tactic_BVDecide_External_SatOptions_addIncremental(v___x_89_);
v___x_91_ = l_Lean_Meta_Tactic_BVDecide_External_SatOptions_configureSolver(v___x_90_, v___x_88_);
lean_dec_ref(v___x_90_);
v___x_92_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__2);
v___x_93_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__7, &l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__7);
v___x_94_ = lean_unsigned_to_nat(1000u);
v___x_95_ = lean_nat_mul(v_timeout_67_, v___x_94_);
lean_dec(v_timeout_67_);
v___x_96_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__8));
v___x_97_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_97_, 0, v___x_93_);
lean_ctor_set(v___x_97_, 1, v___x_88_);
lean_ctor_set(v___x_97_, 2, v___x_95_);
lean_ctor_set(v___x_97_, 3, v___x_96_);
v___x_98_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_98_, 0, v_reifyState_54_);
lean_ctor_set(v___x_98_, 1, v___x_92_);
lean_ctor_set(v___x_98_, 2, v___x_97_);
lean_ctor_set(v___x_98_, 3, v_mvar_53_);
lean_ctor_set(v___x_98_, 4, v_ctx_87_);
v_tag_99_ = 0;
struct lean_results_1 _res = {v___x_98_, v_tag_99_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___boxed(lean_object* v_ctx_104_, lean_object* v_mvar_105_, lean_object* v_reifyState_106_, lean_object* v_trackFunAtoms_107_, lean_object* v_a_108_){
_start:
{
uint8_t v_trackFunAtoms_boxed_109_; lean_object* v_res_110_; 
v_trackFunAtoms_boxed_109_ = lean_unbox(v_trackFunAtoms_107_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg(v_ctx_104_, v_mvar_105_, v_reifyState_106_, v_trackFunAtoms_boxed_109_);
v_res_110_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_110_, 0, _res.v0);
}
return v_res_110_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new(lean_object* v_ctx_111_, lean_object* v_mvar_112_, lean_object* v_reifyState_113_, uint8_t v_trackFunAtoms_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_, lean_object* v_a_120_){
_start:
{
return l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg(v_ctx_111_, v_mvar_112_, v_reifyState_113_, v_trackFunAtoms_114_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___boxed(lean_object* v_ctx_124_, lean_object* v_mvar_125_, lean_object* v_reifyState_126_, lean_object* v_trackFunAtoms_127_, lean_object* v_a_128_, lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_, lean_object* v_a_132_, lean_object* v_a_133_, lean_object* v_a_134_){
_start:
{
uint8_t v_trackFunAtoms_boxed_135_; lean_object* v_res_136_; 
v_trackFunAtoms_boxed_135_ = lean_unbox(v_trackFunAtoms_127_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new(v_ctx_124_, v_mvar_125_, v_reifyState_126_, v_trackFunAtoms_boxed_135_, v_a_128_, v_a_129_, v_a_130_, v_a_131_, v_a_132_, v_a_133_);
v_res_136_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_136_, 0, _res.v0);
}
lean_dec(v_a_133_);
lean_dec_ref(v_a_132_);
lean_dec(v_a_131_);
lean_dec_ref(v_a_130_);
lean_dec(v_a_129_);
lean_dec_ref(v_a_128_);
return v_res_136_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__0(lean_object* v_snd_137_, lean_object* v_s_138_){
_start:
{
lean_object* v_reifyState_139_; lean_object* v_preProcessState_140_; lean_object* v_mvar_141_; lean_object* v_ctx_142_; lean_object* v___x_144_; uint8_t v_isShared_145_; uint8_t v_isSharedCheck_151_; 
v_reifyState_139_ = lean_ctor_get(v_s_138_, 0);
v_preProcessState_140_ = lean_ctor_get(v_s_138_, 1);
v_mvar_141_ = lean_ctor_get(v_s_138_, 3);
v_ctx_142_ = lean_ctor_get(v_s_138_, 4);
v_isSharedCheck_151_ = !lean_is_exclusive(v_s_138_);
if (v_isSharedCheck_151_ == 0)
{
lean_object* v_unused_152_; 
v_unused_152_ = lean_ctor_get(v_s_138_, 2);
lean_dec(v_unused_152_);
v___x_144_ = v_s_138_;
v_isShared_145_ = v_isSharedCheck_151_;
goto v_resetjp_143_;
}
else
{
lean_inc(v_ctx_142_);
lean_inc(v_mvar_141_);
lean_inc(v_preProcessState_140_);
lean_inc(v_reifyState_139_);
lean_dec(v_s_138_);
v___x_144_ = lean_box(0);
v_isShared_145_ = v_isSharedCheck_151_;
goto v_resetjp_143_;
}
v_resetjp_143_:
{
lean_object* v___x_146_; lean_object* v___x_148_; 
v___x_146_ = lean_box(0);
if (v_isShared_145_ == 0)
{
lean_ctor_set(v___x_144_, 2, v_snd_137_);
v___x_148_ = v___x_144_;
goto v_reusejp_147_;
}
else
{
lean_object* v_reuseFailAlloc_150_; 
v_reuseFailAlloc_150_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_150_, 0, v_reifyState_139_);
lean_ctor_set(v_reuseFailAlloc_150_, 1, v_preProcessState_140_);
lean_ctor_set(v_reuseFailAlloc_150_, 2, v_snd_137_);
lean_ctor_set(v_reuseFailAlloc_150_, 3, v_mvar_141_);
lean_ctor_set(v_reuseFailAlloc_150_, 4, v_ctx_142_);
v___x_148_ = v_reuseFailAlloc_150_;
goto v_reusejp_147_;
}
v_reusejp_147_:
{
lean_object* v___x_149_; 
v___x_149_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_149_, 0, v___x_146_);
lean_ctor_set(v___x_149_, 1, v___x_148_);
return v___x_149_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__1(lean_object* v_toApplicative_153_, lean_object* v_fst_154_, lean_object* v_a_155_){
_start:
{
lean_object* v_toPure_156_; lean_object* v___x_157_; 
v_toPure_156_ = lean_ctor_get(v_toApplicative_153_, 1);
lean_inc(v_toPure_156_);
lean_dec_ref(v_toApplicative_153_);
v___x_157_ = lean_apply_2(v_toPure_156_, lean_box(0), v_fst_154_);
return v___x_157_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__2(lean_object* v_toApplicative_158_, lean_object* v_a_159_, lean_object* v_inst_160_, lean_object* v_toBind_161_, lean_object* v_a_162_){
_start:
{
lean_object* v_fst_163_; lean_object* v_snd_164_; lean_object* v___f_165_; lean_object* v___f_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; 
v_fst_163_ = lean_ctor_get(v_a_162_, 0);
lean_inc(v_fst_163_);
v_snd_164_ = lean_ctor_get(v_a_162_, 1);
lean_inc(v_snd_164_);
lean_dec_ref(v_a_162_);
v___f_165_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__0), 2, 1);
lean_closure_set(v___f_165_, 0, v_snd_164_);
v___f_166_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__1), 3, 2);
lean_closure_set(v___f_166_, 0, v_toApplicative_158_);
lean_closure_set(v___f_166_, 1, v_fst_163_);
lean_inc(v_a_159_);
v___x_167_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_modifyGetUnsafe___boxed), 6, 5);
lean_closure_set(v___x_167_, 0, lean_box(0));
lean_closure_set(v___x_167_, 1, lean_box(0));
lean_closure_set(v___x_167_, 2, lean_box(0));
lean_closure_set(v___x_167_, 3, v_a_159_);
lean_closure_set(v___x_167_, 4, v___f_165_);
v___x_168_ = lean_apply_2(v_inst_160_, lean_box(0), v___x_167_);
v___x_169_ = lean_apply_4(v_toBind_161_, lean_box(0), lean_box(0), v___x_168_, v___f_166_);
return v___x_169_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__2___boxed(lean_object* v_toApplicative_170_, lean_object* v_a_171_, lean_object* v_inst_172_, lean_object* v_toBind_173_, lean_object* v_a_174_){
_start:
{
lean_object* v_res_175_; 
v_res_175_ = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__2(v_toApplicative_170_, v_a_171_, v_inst_172_, v_toBind_173_, v_a_174_);
lean_dec(v_a_171_);
return v_res_175_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__0(void){
_start:
{
lean_object* v___x_176_; 
v___x_176_ = l_Std_Internal_Sat_AIG_empty___redArg();
return v___x_176_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__1(void){
_start:
{
lean_object* v___x_177_; lean_object* v___x_178_; 
v___x_177_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__0, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__0_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__0);
v___x_178_ = l_Std_Internal_Sat_AIG_toCNF_State_empty___redArg(v___x_177_);
return v___x_178_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__2(void){
_start:
{
lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; 
v___x_179_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__1);
v___x_180_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__5, &l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__5_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__5);
v___x_181_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__0, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__0_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__0);
v___x_182_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_182_, 0, v___x_181_);
lean_ctor_set(v___x_182_, 1, v___x_180_);
lean_ctor_set(v___x_182_, 2, v___x_179_);
return v___x_182_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3(lean_object* v_s_183_){
_start:
{
lean_object* v_bvSolver_184_; lean_object* v_reifyState_185_; lean_object* v_preProcessState_186_; lean_object* v_mvar_187_; lean_object* v_ctx_188_; lean_object* v___x_190_; uint8_t v_isShared_191_; uint8_t v_isSharedCheck_201_; 
v_bvSolver_184_ = lean_ctor_get(v_s_183_, 2);
v_reifyState_185_ = lean_ctor_get(v_s_183_, 0);
v_preProcessState_186_ = lean_ctor_get(v_s_183_, 1);
v_mvar_187_ = lean_ctor_get(v_s_183_, 3);
v_ctx_188_ = lean_ctor_get(v_s_183_, 4);
v_isSharedCheck_201_ = !lean_is_exclusive(v_s_183_);
if (v_isSharedCheck_201_ == 0)
{
v___x_190_ = v_s_183_;
v_isShared_191_ = v_isSharedCheck_201_;
goto v_resetjp_189_;
}
else
{
lean_inc(v_ctx_188_);
lean_inc(v_mvar_187_);
lean_inc(v_bvSolver_184_);
lean_inc(v_preProcessState_186_);
lean_inc(v_reifyState_185_);
lean_dec(v_s_183_);
v___x_190_ = lean_box(0);
v_isShared_191_ = v_isSharedCheck_201_;
goto v_resetjp_189_;
}
v_resetjp_189_:
{
lean_object* v_satSolver_192_; lean_object* v_solverTimeBudgetMs_193_; lean_object* v_assumptions_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_198_; 
v_satSolver_192_ = lean_ctor_get(v_bvSolver_184_, 1);
v_solverTimeBudgetMs_193_ = lean_ctor_get(v_bvSolver_184_, 2);
v_assumptions_194_ = lean_ctor_get(v_bvSolver_184_, 3);
v___x_195_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__2, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__2_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__2);
lean_inc_ref(v_assumptions_194_);
lean_inc(v_solverTimeBudgetMs_193_);
lean_inc_ref(v_satSolver_192_);
v___x_196_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_196_, 0, v___x_195_);
lean_ctor_set(v___x_196_, 1, v_satSolver_192_);
lean_ctor_set(v___x_196_, 2, v_solverTimeBudgetMs_193_);
lean_ctor_set(v___x_196_, 3, v_assumptions_194_);
if (v_isShared_191_ == 0)
{
lean_ctor_set(v___x_190_, 2, v___x_196_);
v___x_198_ = v___x_190_;
goto v_reusejp_197_;
}
else
{
lean_object* v_reuseFailAlloc_200_; 
v_reuseFailAlloc_200_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_200_, 0, v_reifyState_185_);
lean_ctor_set(v_reuseFailAlloc_200_, 1, v_preProcessState_186_);
lean_ctor_set(v_reuseFailAlloc_200_, 2, v___x_196_);
lean_ctor_set(v_reuseFailAlloc_200_, 3, v_mvar_187_);
lean_ctor_set(v_reuseFailAlloc_200_, 4, v_ctx_188_);
v___x_198_ = v_reuseFailAlloc_200_;
goto v_reusejp_197_;
}
v_reusejp_197_:
{
lean_object* v___x_199_; 
v___x_199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_199_, 0, v_bvSolver_184_);
lean_ctor_set(v___x_199_, 1, v___x_198_);
return v___x_199_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__4(lean_object* v_ctx_202_, lean_object* v_x_203_, lean_object* v_inst_204_, lean_object* v_toBind_205_, lean_object* v___f_206_, lean_object* v_a_207_){
_start:
{
lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; 
v___x_208_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_BvSolverM_run___boxed), 11, 4);
lean_closure_set(v___x_208_, 0, lean_box(0));
lean_closure_set(v___x_208_, 1, v_ctx_202_);
lean_closure_set(v___x_208_, 2, v_a_207_);
lean_closure_set(v___x_208_, 3, v_x_203_);
v___x_209_ = lean_apply_2(v_inst_204_, lean_box(0), v___x_208_);
v___x_210_ = lean_apply_4(v_toBind_205_, lean_box(0), lean_box(0), v___x_209_, v___f_206_);
return v___x_210_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__5(lean_object* v_x_211_, lean_object* v_inst_212_, lean_object* v_toBind_213_, lean_object* v___f_214_, lean_object* v_a_215_, lean_object* v___f_216_, lean_object* v_inst_217_, lean_object* v_a_218_){
_start:
{
lean_object* v_ctx_219_; lean_object* v___f_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; 
v_ctx_219_ = lean_ctor_get(v_a_218_, 4);
lean_inc_ref(v_ctx_219_);
lean_dec_ref(v_a_218_);
lean_inc(v_toBind_213_);
v___f_220_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__4), 6, 5);
lean_closure_set(v___f_220_, 0, v_ctx_219_);
lean_closure_set(v___f_220_, 1, v_x_211_);
lean_closure_set(v___f_220_, 2, v_inst_212_);
lean_closure_set(v___f_220_, 3, v_toBind_213_);
lean_closure_set(v___f_220_, 4, v___f_214_);
lean_inc(v_a_215_);
v___x_221_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_modifyGetUnsafe___boxed), 6, 5);
lean_closure_set(v___x_221_, 0, lean_box(0));
lean_closure_set(v___x_221_, 1, lean_box(0));
lean_closure_set(v___x_221_, 2, lean_box(0));
lean_closure_set(v___x_221_, 3, v_a_215_);
lean_closure_set(v___x_221_, 4, v___f_216_);
v___x_222_ = lean_apply_2(v_inst_217_, lean_box(0), v___x_221_);
v___x_223_ = lean_apply_4(v_toBind_213_, lean_box(0), lean_box(0), v___x_222_, v___f_220_);
return v___x_223_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__5___boxed(lean_object* v_x_224_, lean_object* v_inst_225_, lean_object* v_toBind_226_, lean_object* v___f_227_, lean_object* v_a_228_, lean_object* v___f_229_, lean_object* v_inst_230_, lean_object* v_a_231_){
_start:
{
lean_object* v_res_232_; 
v_res_232_ = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__5(v_x_224_, v_inst_225_, v_toBind_226_, v___f_227_, v_a_228_, v___f_229_, v_inst_230_, v_a_231_);
lean_dec(v_a_228_);
return v_res_232_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg(lean_object* v_inst_234_, lean_object* v_inst_235_, lean_object* v_inst_236_, lean_object* v_x_237_, lean_object* v_a_238_){
_start:
{
lean_object* v_toApplicative_239_; lean_object* v_toBind_240_; lean_object* v___f_241_; lean_object* v___f_242_; lean_object* v___f_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; 
v_toApplicative_239_ = lean_ctor_get(v_inst_234_, 0);
lean_inc_ref(v_toApplicative_239_);
v_toBind_240_ = lean_ctor_get(v_inst_234_, 1);
lean_inc_n(v_toBind_240_, 3);
lean_dec_ref(v_inst_234_);
lean_inc_n(v_inst_236_, 2);
lean_inc_n(v_a_238_, 3);
v___f_241_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__2___boxed), 5, 4);
lean_closure_set(v___f_241_, 0, v_toApplicative_239_);
lean_closure_set(v___f_241_, 1, v_a_238_);
lean_closure_set(v___f_241_, 2, v_inst_236_);
lean_closure_set(v___f_241_, 3, v_toBind_240_);
v___f_242_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___closed__0));
v___f_243_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__5___boxed), 8, 7);
lean_closure_set(v___f_243_, 0, v_x_237_);
lean_closure_set(v___f_243_, 1, v_inst_235_);
lean_closure_set(v___f_243_, 2, v_toBind_240_);
lean_closure_set(v___f_243_, 3, v___f_241_);
lean_closure_set(v___f_243_, 4, v_a_238_);
lean_closure_set(v___f_243_, 5, v___f_242_);
lean_closure_set(v___f_243_, 6, v_inst_236_);
v___x_244_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_244_, 0, lean_box(0));
lean_closure_set(v___x_244_, 1, lean_box(0));
lean_closure_set(v___x_244_, 2, v_a_238_);
v___x_245_ = lean_apply_2(v_inst_236_, lean_box(0), v___x_244_);
v___x_246_ = lean_apply_4(v_toBind_240_, lean_box(0), lean_box(0), v___x_245_, v___f_243_);
return v___x_246_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___boxed(lean_object* v_inst_247_, lean_object* v_inst_248_, lean_object* v_inst_249_, lean_object* v_x_250_, lean_object* v_a_251_){
_start:
{
lean_object* v_res_252_; 
v_res_252_ = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg(v_inst_247_, v_inst_248_, v_inst_249_, v_x_250_, v_a_251_);
lean_dec(v_a_251_);
return v_res_252_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM(lean_object* v_00_u03c3_253_, lean_object* v_m_254_, lean_object* v_inst_255_, lean_object* v_inst_256_, lean_object* v_inst_257_, lean_object* v_inst_258_, lean_object* v_00_u03b1_259_, lean_object* v_x_260_, lean_object* v_a_261_){
_start:
{
lean_object* v___x_262_; 
v___x_262_ = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg(v_inst_256_, v_inst_257_, v_inst_258_, v_x_260_, v_a_261_);
return v___x_262_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___boxed(lean_object* v_00_u03c3_263_, lean_object* v_m_264_, lean_object* v_inst_265_, lean_object* v_inst_266_, lean_object* v_inst_267_, lean_object* v_inst_268_, lean_object* v_00_u03b1_269_, lean_object* v_x_270_, lean_object* v_a_271_){
_start:
{
lean_object* v_res_272_; 
v_res_272_ = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM(v_00_u03c3_263_, v_m_264_, v_inst_265_, v_inst_266_, v_inst_267_, v_inst_268_, v_00_u03b1_269_, v_x_270_, v_a_271_);
lean_dec(v_a_271_);
return v_res_272_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; 
v___x_273_ = lean_box(0);
v___x_274_ = lean_unsigned_to_nat(16u);
v___x_275_ = lean_mk_array(v___x_274_, v___x_273_);
return v___x_275_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; 
v___x_276_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__0, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__0);
v___x_277_ = lean_unsigned_to_nat(0u);
v___x_278_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_278_, 0, v___x_277_);
lean_ctor_set(v___x_278_, 1, v___x_276_);
return v___x_278_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__5(void){
_start:
{
lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; 
v___x_286_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__3));
v___x_287_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__1);
v___x_288_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_288_, 0, v___x_287_);
lean_ctor_set(v___x_288_, 1, v___x_287_);
lean_ctor_set(v___x_288_, 2, v___x_287_);
lean_ctor_set(v___x_288_, 3, v___x_287_);
lean_ctor_set(v___x_288_, 4, v___x_286_);
lean_ctor_set(v___x_288_, 5, v___x_286_);
lean_ctor_set(v___x_288_, 6, v___x_287_);
return v___x_288_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__6(void){
_start:
{
lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; 
v___x_289_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__5, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__5_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__5);
v___x_290_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__4));
v___x_291_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_291_, 0, v___x_290_);
lean_ctor_set(v___x_291_, 1, v___x_289_);
return v___x_291_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__7(void){
_start:
{
lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; 
v___x_292_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__6, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__6_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__6);
v___x_293_ = lean_box(0);
v___x_294_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__1);
v___x_295_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_295_, 0, v___x_294_);
lean_ctor_set(v___x_295_, 1, v___x_293_);
lean_ctor_set(v___x_295_, 2, v___x_293_);
lean_ctor_set(v___x_295_, 3, v___x_294_);
lean_ctor_set(v___x_295_, 4, v___x_292_);
return v___x_295_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0(lean_object* v_s_296_){
_start:
{
lean_object* v_reifyState_297_; lean_object* v_preProcessState_298_; lean_object* v_bvSolver_299_; lean_object* v_mvar_300_; lean_object* v_ctx_301_; lean_object* v___x_303_; uint8_t v_isShared_304_; uint8_t v_isSharedCheck_310_; 
v_reifyState_297_ = lean_ctor_get(v_s_296_, 0);
v_preProcessState_298_ = lean_ctor_get(v_s_296_, 1);
v_bvSolver_299_ = lean_ctor_get(v_s_296_, 2);
v_mvar_300_ = lean_ctor_get(v_s_296_, 3);
v_ctx_301_ = lean_ctor_get(v_s_296_, 4);
v_isSharedCheck_310_ = !lean_is_exclusive(v_s_296_);
if (v_isSharedCheck_310_ == 0)
{
v___x_303_ = v_s_296_;
v_isShared_304_ = v_isSharedCheck_310_;
goto v_resetjp_302_;
}
else
{
lean_inc(v_ctx_301_);
lean_inc(v_mvar_300_);
lean_inc(v_bvSolver_299_);
lean_inc(v_preProcessState_298_);
lean_inc(v_reifyState_297_);
lean_dec(v_s_296_);
v___x_303_ = lean_box(0);
v_isShared_304_ = v_isSharedCheck_310_;
goto v_resetjp_302_;
}
v_resetjp_302_:
{
lean_object* v___x_305_; lean_object* v___x_307_; 
v___x_305_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__7, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__7);
if (v_isShared_304_ == 0)
{
lean_ctor_set(v___x_303_, 0, v___x_305_);
v___x_307_ = v___x_303_;
goto v_reusejp_306_;
}
else
{
lean_object* v_reuseFailAlloc_309_; 
v_reuseFailAlloc_309_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_309_, 0, v___x_305_);
lean_ctor_set(v_reuseFailAlloc_309_, 1, v_preProcessState_298_);
lean_ctor_set(v_reuseFailAlloc_309_, 2, v_bvSolver_299_);
lean_ctor_set(v_reuseFailAlloc_309_, 3, v_mvar_300_);
lean_ctor_set(v_reuseFailAlloc_309_, 4, v_ctx_301_);
v___x_307_ = v_reuseFailAlloc_309_;
goto v_reusejp_306_;
}
v_reusejp_306_:
{
lean_object* v___x_308_; 
v___x_308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_308_, 0, v_reifyState_297_);
lean_ctor_set(v___x_308_, 1, v___x_307_);
return v___x_308_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__1(lean_object* v_snd_311_, lean_object* v_s_312_){
_start:
{
lean_object* v_preProcessState_313_; lean_object* v_bvSolver_314_; lean_object* v_mvar_315_; lean_object* v_ctx_316_; lean_object* v___x_318_; uint8_t v_isShared_319_; uint8_t v_isSharedCheck_325_; 
v_preProcessState_313_ = lean_ctor_get(v_s_312_, 1);
v_bvSolver_314_ = lean_ctor_get(v_s_312_, 2);
v_mvar_315_ = lean_ctor_get(v_s_312_, 3);
v_ctx_316_ = lean_ctor_get(v_s_312_, 4);
v_isSharedCheck_325_ = !lean_is_exclusive(v_s_312_);
if (v_isSharedCheck_325_ == 0)
{
lean_object* v_unused_326_; 
v_unused_326_ = lean_ctor_get(v_s_312_, 0);
lean_dec(v_unused_326_);
v___x_318_ = v_s_312_;
v_isShared_319_ = v_isSharedCheck_325_;
goto v_resetjp_317_;
}
else
{
lean_inc(v_ctx_316_);
lean_inc(v_mvar_315_);
lean_inc(v_bvSolver_314_);
lean_inc(v_preProcessState_313_);
lean_dec(v_s_312_);
v___x_318_ = lean_box(0);
v_isShared_319_ = v_isSharedCheck_325_;
goto v_resetjp_317_;
}
v_resetjp_317_:
{
lean_object* v___x_320_; lean_object* v___x_322_; 
v___x_320_ = lean_box(0);
if (v_isShared_319_ == 0)
{
lean_ctor_set(v___x_318_, 0, v_snd_311_);
v___x_322_ = v___x_318_;
goto v_reusejp_321_;
}
else
{
lean_object* v_reuseFailAlloc_324_; 
v_reuseFailAlloc_324_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_324_, 0, v_snd_311_);
lean_ctor_set(v_reuseFailAlloc_324_, 1, v_preProcessState_313_);
lean_ctor_set(v_reuseFailAlloc_324_, 2, v_bvSolver_314_);
lean_ctor_set(v_reuseFailAlloc_324_, 3, v_mvar_315_);
lean_ctor_set(v_reuseFailAlloc_324_, 4, v_ctx_316_);
v___x_322_ = v_reuseFailAlloc_324_;
goto v_reusejp_321_;
}
v_reusejp_321_:
{
lean_object* v___x_323_; 
v___x_323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_323_, 0, v___x_320_);
lean_ctor_set(v___x_323_, 1, v___x_322_);
return v___x_323_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__3(lean_object* v_toApplicative_327_, lean_object* v_a_328_, lean_object* v_inst_329_, lean_object* v_toBind_330_, lean_object* v_a_331_){
_start:
{
lean_object* v_fst_332_; lean_object* v_snd_333_; lean_object* v___f_334_; lean_object* v___f_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; 
v_fst_332_ = lean_ctor_get(v_a_331_, 0);
lean_inc(v_fst_332_);
v_snd_333_ = lean_ctor_get(v_a_331_, 1);
lean_inc(v_snd_333_);
lean_dec_ref(v_a_331_);
v___f_334_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__1), 2, 1);
lean_closure_set(v___f_334_, 0, v_snd_333_);
v___f_335_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__1), 3, 2);
lean_closure_set(v___f_335_, 0, v_toApplicative_327_);
lean_closure_set(v___f_335_, 1, v_fst_332_);
lean_inc(v_a_328_);
v___x_336_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_modifyGetUnsafe___boxed), 6, 5);
lean_closure_set(v___x_336_, 0, lean_box(0));
lean_closure_set(v___x_336_, 1, lean_box(0));
lean_closure_set(v___x_336_, 2, lean_box(0));
lean_closure_set(v___x_336_, 3, v_a_328_);
lean_closure_set(v___x_336_, 4, v___f_334_);
v___x_337_ = lean_apply_2(v_inst_329_, lean_box(0), v___x_336_);
v___x_338_ = lean_apply_4(v_toBind_330_, lean_box(0), lean_box(0), v___x_337_, v___f_335_);
return v___x_338_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__3___boxed(lean_object* v_toApplicative_339_, lean_object* v_a_340_, lean_object* v_inst_341_, lean_object* v_toBind_342_, lean_object* v_a_343_){
_start:
{
lean_object* v_res_344_; 
v_res_344_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__3(v_toApplicative_339_, v_a_340_, v_inst_341_, v_toBind_342_, v_a_343_);
lean_dec(v_a_340_);
return v_res_344_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__2(lean_object* v_a_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_){
_start:
{
lean_object* v___x_356_; uint8_t v_tag_357_; 
v___x_356_ = lean_st_mk_ref(v_a_345_);
v_tag_357_ = 0;
struct lean_results_1 _res = {v___x_356_, v_tag_357_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__2___boxed(lean_object* v_a_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_){
_start:
{
lean_object* v_res_369_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__2(v_a_358_, v___y_359_, v___y_360_, v___y_361_, v___y_362_, v___y_363_, v___y_364_, v___y_365_, v___y_366_, v___y_367_);
v_res_369_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_369_, 0, _res.v0);
}
lean_dec(v___y_367_);
lean_dec_ref(v___y_366_);
lean_dec(v___y_365_);
lean_dec_ref(v___y_364_);
lean_dec(v___y_363_);
lean_dec_ref(v___y_362_);
lean_dec(v___y_361_);
lean_dec_ref(v___y_360_);
lean_dec(v___y_359_);
return v_res_369_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__4(lean_object* v_x_370_, lean_object* v___x_371_, lean_object* v_ref_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_, lean_object* v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_){
_start:
{
lean_object* v___x_383_; 
lean_inc(v___y_381_);
lean_inc_ref(v___y_380_);
lean_inc(v___y_379_);
lean_inc_ref(v___y_378_);
lean_inc(v___y_377_);
lean_inc_ref(v___y_376_);
lean_inc(v___y_375_);
lean_inc_ref(v___y_374_);
lean_inc(v___y_373_);
lean_inc(v_ref_372_);
v___x_383_ = lean_apply_12(v_x_370_, v___x_371_, v_ref_372_, v___y_373_, v___y_374_, v___y_375_, v___y_376_, v___y_377_, v___y_378_, v___y_379_, v___y_380_, v___y_381_, lean_box(0));
if (lean_ptr_tag(v___x_383_) == 0)
{
lean_object* v_a_384_; lean_object* v___x_385_; lean_object* v___x_386_; uint8_t v_tag_387_; 
v_a_384_ = lean_ctor_get(v___x_383_, 0);
lean_inc(v_a_384_);
lean_dec_ref_known(v___x_383_, 1);
v___x_385_ = lean_st_ref_get(v_ref_372_);
lean_dec(v_ref_372_);
v___x_386_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_386_, 0, v_a_384_);
lean_ctor_set(v___x_386_, 1, v___x_385_);
v_tag_387_ = 0;
struct lean_results_1 _res = {v___x_386_, v_tag_387_};
return _res;
}
else
{
lean_object* v_a_388_; uint8_t v_tag_389_; 
lean_dec(v_ref_372_);
v_a_388_ = lean_ctor_get(v___x_383_, 0);
lean_inc(v_a_388_);
lean_dec_ref_known(v___x_383_, 1);
v_tag_389_ = 1;
struct lean_results_1 _res = {v_a_388_, v_tag_389_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__4___boxed(lean_object* v_x_390_, lean_object* v___x_391_, lean_object* v_ref_392_, lean_object* v___y_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_){
_start:
{
lean_object* v_res_403_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__4(v_x_390_, v___x_391_, v_ref_392_, v___y_393_, v___y_394_, v___y_395_, v___y_396_, v___y_397_, v___y_398_, v___y_399_, v___y_400_, v___y_401_);
v_res_403_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_403_, 0, _res.v0);
}
lean_dec(v___y_401_);
lean_dec_ref(v___y_400_);
lean_dec(v___y_399_);
lean_dec_ref(v___y_398_);
lean_dec(v___y_397_);
lean_dec_ref(v___y_396_);
lean_dec(v___y_395_);
lean_dec_ref(v___y_394_);
lean_dec(v___y_393_);
return v_res_403_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__5(lean_object* v_config_406_, lean_object* v_x_407_, lean_object* v___x_408_, lean_object* v_inst_409_, lean_object* v_toBind_410_, lean_object* v___f_411_, lean_object* v_a_412_){
_start:
{
lean_object* v___f_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___f_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; 
v___f_413_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__2___boxed), 11, 1);
lean_closure_set(v___f_413_, 0, v_a_412_);
v___x_414_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__5___closed__0));
v___x_415_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_415_, 0, v___x_414_);
lean_ctor_set(v___x_415_, 1, v_config_406_);
v___f_416_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__4___boxed), 13, 2);
lean_closure_set(v___f_416_, 0, v_x_407_);
lean_closure_set(v___f_416_, 1, v___x_415_);
v___x_417_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_417_, 0, lean_box(0));
lean_closure_set(v___x_417_, 1, lean_box(0));
lean_closure_set(v___x_417_, 2, v___x_408_);
lean_closure_set(v___x_417_, 3, lean_box(0));
lean_closure_set(v___x_417_, 4, lean_box(0));
lean_closure_set(v___x_417_, 5, v___f_413_);
lean_closure_set(v___x_417_, 6, v___f_416_);
v___x_418_ = lean_apply_2(v_inst_409_, lean_box(0), v___x_417_);
v___x_419_ = lean_apply_4(v_toBind_410_, lean_box(0), lean_box(0), v___x_418_, v___f_411_);
return v___x_419_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__6(lean_object* v_x_420_, lean_object* v___x_421_, lean_object* v_inst_422_, lean_object* v_toBind_423_, lean_object* v___f_424_, lean_object* v_a_425_, lean_object* v___f_426_, lean_object* v_inst_427_, lean_object* v_a_428_){
_start:
{
lean_object* v_ctx_429_; lean_object* v_config_430_; lean_object* v___f_431_; lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; 
v_ctx_429_ = lean_ctor_get(v_a_428_, 4);
lean_inc_ref(v_ctx_429_);
lean_dec_ref(v_a_428_);
v_config_430_ = lean_ctor_get(v_ctx_429_, 5);
lean_inc_ref(v_config_430_);
lean_dec_ref(v_ctx_429_);
lean_inc(v_toBind_423_);
v___f_431_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__5), 7, 6);
lean_closure_set(v___f_431_, 0, v_config_430_);
lean_closure_set(v___f_431_, 1, v_x_420_);
lean_closure_set(v___f_431_, 2, v___x_421_);
lean_closure_set(v___f_431_, 3, v_inst_422_);
lean_closure_set(v___f_431_, 4, v_toBind_423_);
lean_closure_set(v___f_431_, 5, v___f_424_);
lean_inc(v_a_425_);
v___x_432_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_modifyGetUnsafe___boxed), 6, 5);
lean_closure_set(v___x_432_, 0, lean_box(0));
lean_closure_set(v___x_432_, 1, lean_box(0));
lean_closure_set(v___x_432_, 2, lean_box(0));
lean_closure_set(v___x_432_, 3, v_a_425_);
lean_closure_set(v___x_432_, 4, v___f_426_);
v___x_433_ = lean_apply_2(v_inst_427_, lean_box(0), v___x_432_);
v___x_434_ = lean_apply_4(v_toBind_423_, lean_box(0), lean_box(0), v___x_433_, v___f_431_);
return v___x_434_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__6___boxed(lean_object* v_x_435_, lean_object* v___x_436_, lean_object* v_inst_437_, lean_object* v_toBind_438_, lean_object* v___f_439_, lean_object* v_a_440_, lean_object* v___f_441_, lean_object* v_inst_442_, lean_object* v_a_443_){
_start:
{
lean_object* v_res_444_; 
v_res_444_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__6(v_x_435_, v___x_436_, v_inst_437_, v_toBind_438_, v___f_439_, v_a_440_, v___f_441_, v_inst_442_, v_a_443_);
lean_dec(v_a_440_);
return v_res_444_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__0(void){
_start:
{
lean_object* v___x_445_; 
v___x_445_ = l_instMonadEIO___redArg();
return v___x_445_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__1(void){
_start:
{
lean_object* v___x_446_; lean_object* v___x_447_; 
v___x_446_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__0, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__0);
v___x_447_ = l_StateRefT_x27_instMonad___redArg(v___x_446_);
return v___x_447_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg(lean_object* v_inst_453_, lean_object* v_inst_454_, lean_object* v_inst_455_, lean_object* v_x_456_, lean_object* v_a_457_){
_start:
{
lean_object* v___x_458_; lean_object* v_toApplicative_459_; lean_object* v_toFunctor_460_; lean_object* v_toSeq_461_; lean_object* v_toSeqLeft_462_; lean_object* v_toSeqRight_463_; lean_object* v___f_464_; lean_object* v___f_465_; lean_object* v___f_466_; lean_object* v___f_467_; lean_object* v___x_468_; lean_object* v___f_469_; lean_object* v___f_470_; lean_object* v___f_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v_toApplicative_475_; lean_object* v___x_477_; uint8_t v_isShared_478_; uint8_t v_isSharedCheck_514_; 
v___x_458_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__1);
v_toApplicative_459_ = lean_ctor_get(v___x_458_, 0);
v_toFunctor_460_ = lean_ctor_get(v_toApplicative_459_, 0);
v_toSeq_461_ = lean_ctor_get(v_toApplicative_459_, 2);
v_toSeqLeft_462_ = lean_ctor_get(v_toApplicative_459_, 3);
v_toSeqRight_463_ = lean_ctor_get(v_toApplicative_459_, 4);
v___f_464_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__2));
v___f_465_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_460_, 2);
v___f_466_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_466_, 0, v_toFunctor_460_);
v___f_467_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_467_, 0, v_toFunctor_460_);
v___x_468_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_468_, 0, v___f_466_);
lean_ctor_set(v___x_468_, 1, v___f_467_);
lean_inc(v_toSeqRight_463_);
v___f_469_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_469_, 0, v_toSeqRight_463_);
lean_inc(v_toSeqLeft_462_);
v___f_470_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_470_, 0, v_toSeqLeft_462_);
lean_inc(v_toSeq_461_);
v___f_471_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_471_, 0, v_toSeq_461_);
v___x_472_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_472_, 0, v___x_468_);
lean_ctor_set(v___x_472_, 1, v___f_464_);
lean_ctor_set(v___x_472_, 2, v___f_471_);
lean_ctor_set(v___x_472_, 3, v___f_470_);
lean_ctor_set(v___x_472_, 4, v___f_469_);
v___x_473_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_473_, 0, v___x_472_);
lean_ctor_set(v___x_473_, 1, v___f_465_);
v___x_474_ = l_StateRefT_x27_instMonad___redArg(v___x_473_);
v_toApplicative_475_ = lean_ctor_get(v___x_474_, 0);
v_isSharedCheck_514_ = !lean_is_exclusive(v___x_474_);
if (v_isSharedCheck_514_ == 0)
{
lean_object* v_unused_515_; 
v_unused_515_ = lean_ctor_get(v___x_474_, 1);
lean_dec(v_unused_515_);
v___x_477_ = v___x_474_;
v_isShared_478_ = v_isSharedCheck_514_;
goto v_resetjp_476_;
}
else
{
lean_inc(v_toApplicative_475_);
lean_dec(v___x_474_);
v___x_477_ = lean_box(0);
v_isShared_478_ = v_isSharedCheck_514_;
goto v_resetjp_476_;
}
v_resetjp_476_:
{
lean_object* v_toFunctor_479_; lean_object* v_toSeq_480_; lean_object* v_toSeqLeft_481_; lean_object* v_toSeqRight_482_; lean_object* v___x_484_; uint8_t v_isShared_485_; uint8_t v_isSharedCheck_512_; 
v_toFunctor_479_ = lean_ctor_get(v_toApplicative_475_, 0);
v_toSeq_480_ = lean_ctor_get(v_toApplicative_475_, 2);
v_toSeqLeft_481_ = lean_ctor_get(v_toApplicative_475_, 3);
v_toSeqRight_482_ = lean_ctor_get(v_toApplicative_475_, 4);
v_isSharedCheck_512_ = !lean_is_exclusive(v_toApplicative_475_);
if (v_isSharedCheck_512_ == 0)
{
lean_object* v_unused_513_; 
v_unused_513_ = lean_ctor_get(v_toApplicative_475_, 1);
lean_dec(v_unused_513_);
v___x_484_ = v_toApplicative_475_;
v_isShared_485_ = v_isSharedCheck_512_;
goto v_resetjp_483_;
}
else
{
lean_inc(v_toSeqRight_482_);
lean_inc(v_toSeqLeft_481_);
lean_inc(v_toSeq_480_);
lean_inc(v_toFunctor_479_);
lean_dec(v_toApplicative_475_);
v___x_484_ = lean_box(0);
v_isShared_485_ = v_isSharedCheck_512_;
goto v_resetjp_483_;
}
v_resetjp_483_:
{
lean_object* v___f_486_; lean_object* v___f_487_; lean_object* v___f_488_; lean_object* v___f_489_; lean_object* v___x_490_; lean_object* v___f_491_; lean_object* v___f_492_; lean_object* v___f_493_; lean_object* v___x_495_; 
v___f_486_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__4));
v___f_487_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__5));
lean_inc_ref(v_toFunctor_479_);
v___f_488_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_488_, 0, v_toFunctor_479_);
v___f_489_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_489_, 0, v_toFunctor_479_);
v___x_490_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_490_, 0, v___f_488_);
lean_ctor_set(v___x_490_, 1, v___f_489_);
v___f_491_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_491_, 0, v_toSeqRight_482_);
v___f_492_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_492_, 0, v_toSeqLeft_481_);
v___f_493_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_493_, 0, v_toSeq_480_);
if (v_isShared_485_ == 0)
{
lean_ctor_set(v___x_484_, 4, v___f_491_);
lean_ctor_set(v___x_484_, 3, v___f_492_);
lean_ctor_set(v___x_484_, 2, v___f_493_);
lean_ctor_set(v___x_484_, 1, v___f_486_);
lean_ctor_set(v___x_484_, 0, v___x_490_);
v___x_495_ = v___x_484_;
goto v_reusejp_494_;
}
else
{
lean_object* v_reuseFailAlloc_511_; 
v_reuseFailAlloc_511_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_511_, 0, v___x_490_);
lean_ctor_set(v_reuseFailAlloc_511_, 1, v___f_486_);
lean_ctor_set(v_reuseFailAlloc_511_, 2, v___f_493_);
lean_ctor_set(v_reuseFailAlloc_511_, 3, v___f_492_);
lean_ctor_set(v_reuseFailAlloc_511_, 4, v___f_491_);
v___x_495_ = v_reuseFailAlloc_511_;
goto v_reusejp_494_;
}
v_reusejp_494_:
{
lean_object* v___x_497_; 
if (v_isShared_478_ == 0)
{
lean_ctor_set(v___x_477_, 1, v___f_487_);
lean_ctor_set(v___x_477_, 0, v___x_495_);
v___x_497_ = v___x_477_;
goto v_reusejp_496_;
}
else
{
lean_object* v_reuseFailAlloc_510_; 
v_reuseFailAlloc_510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_510_, 0, v___x_495_);
lean_ctor_set(v_reuseFailAlloc_510_, 1, v___f_487_);
v___x_497_ = v_reuseFailAlloc_510_;
goto v_reusejp_496_;
}
v_reusejp_496_:
{
lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v_toApplicative_502_; lean_object* v_toBind_503_; lean_object* v___f_504_; lean_object* v___f_505_; lean_object* v___f_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; 
v___x_498_ = l_StateRefT_x27_instMonad___redArg(v___x_497_);
v___x_499_ = l_ReaderT_instMonad___redArg(v___x_498_);
v___x_500_ = l_StateRefT_x27_instMonad___redArg(v___x_499_);
v___x_501_ = l_ReaderT_instMonad___redArg(v___x_500_);
v_toApplicative_502_ = lean_ctor_get(v_inst_453_, 0);
lean_inc_ref(v_toApplicative_502_);
v_toBind_503_ = lean_ctor_get(v_inst_453_, 1);
lean_inc_n(v_toBind_503_, 3);
lean_dec_ref(v_inst_453_);
v___f_504_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__6));
lean_inc_n(v_inst_455_, 2);
lean_inc_n(v_a_457_, 3);
v___f_505_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__3___boxed), 5, 4);
lean_closure_set(v___f_505_, 0, v_toApplicative_502_);
lean_closure_set(v___f_505_, 1, v_a_457_);
lean_closure_set(v___f_505_, 2, v_inst_455_);
lean_closure_set(v___f_505_, 3, v_toBind_503_);
v___f_506_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__6___boxed), 9, 8);
lean_closure_set(v___f_506_, 0, v_x_456_);
lean_closure_set(v___f_506_, 1, v___x_501_);
lean_closure_set(v___f_506_, 2, v_inst_454_);
lean_closure_set(v___f_506_, 3, v_toBind_503_);
lean_closure_set(v___f_506_, 4, v___f_505_);
lean_closure_set(v___f_506_, 5, v_a_457_);
lean_closure_set(v___f_506_, 6, v___f_504_);
lean_closure_set(v___f_506_, 7, v_inst_455_);
v___x_507_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_507_, 0, lean_box(0));
lean_closure_set(v___x_507_, 1, lean_box(0));
lean_closure_set(v___x_507_, 2, v_a_457_);
v___x_508_ = lean_apply_2(v_inst_455_, lean_box(0), v___x_507_);
v___x_509_ = lean_apply_4(v_toBind_503_, lean_box(0), lean_box(0), v___x_508_, v___f_506_);
return v___x_509_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___boxed(lean_object* v_inst_516_, lean_object* v_inst_517_, lean_object* v_inst_518_, lean_object* v_x_519_, lean_object* v_a_520_){
_start:
{
lean_object* v_res_521_; 
v_res_521_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg(v_inst_516_, v_inst_517_, v_inst_518_, v_x_519_, v_a_520_);
lean_dec(v_a_520_);
return v_res_521_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM(lean_object* v_00_u03c3_522_, lean_object* v_m_523_, lean_object* v_inst_524_, lean_object* v_inst_525_, lean_object* v_inst_526_, lean_object* v_inst_527_, lean_object* v_00_u03b1_528_, lean_object* v_x_529_, lean_object* v_a_530_){
_start:
{
lean_object* v___x_531_; 
v___x_531_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg(v_inst_525_, v_inst_526_, v_inst_527_, v_x_529_, v_a_530_);
return v___x_531_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___boxed(lean_object* v_00_u03c3_532_, lean_object* v_m_533_, lean_object* v_inst_534_, lean_object* v_inst_535_, lean_object* v_inst_536_, lean_object* v_inst_537_, lean_object* v_00_u03b1_538_, lean_object* v_x_539_, lean_object* v_a_540_){
_start:
{
lean_object* v_res_541_; 
v_res_541_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM(v_00_u03c3_532_, v_m_533_, v_inst_534_, v_inst_535_, v_inst_536_, v_inst_537_, v_00_u03b1_538_, v_x_539_, v_a_540_);
lean_dec(v_a_540_);
return v_res_541_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__0(lean_object* v_s_542_){
_start:
{
lean_object* v_reifyState_543_; lean_object* v_preProcessState_544_; lean_object* v_bvSolver_545_; lean_object* v_mvar_546_; lean_object* v_ctx_547_; lean_object* v___x_549_; uint8_t v_isShared_550_; uint8_t v_isSharedCheck_556_; 
v_reifyState_543_ = lean_ctor_get(v_s_542_, 0);
v_preProcessState_544_ = lean_ctor_get(v_s_542_, 1);
v_bvSolver_545_ = lean_ctor_get(v_s_542_, 2);
v_mvar_546_ = lean_ctor_get(v_s_542_, 3);
v_ctx_547_ = lean_ctor_get(v_s_542_, 4);
v_isSharedCheck_556_ = !lean_is_exclusive(v_s_542_);
if (v_isSharedCheck_556_ == 0)
{
v___x_549_ = v_s_542_;
v_isShared_550_ = v_isSharedCheck_556_;
goto v_resetjp_548_;
}
else
{
lean_inc(v_ctx_547_);
lean_inc(v_mvar_546_);
lean_inc(v_bvSolver_545_);
lean_inc(v_preProcessState_544_);
lean_inc(v_reifyState_543_);
lean_dec(v_s_542_);
v___x_549_ = lean_box(0);
v_isShared_550_ = v_isSharedCheck_556_;
goto v_resetjp_548_;
}
v_resetjp_548_:
{
lean_object* v___x_551_; lean_object* v___x_553_; 
v___x_551_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__2);
if (v_isShared_550_ == 0)
{
lean_ctor_set(v___x_549_, 1, v___x_551_);
v___x_553_ = v___x_549_;
goto v_reusejp_552_;
}
else
{
lean_object* v_reuseFailAlloc_555_; 
v_reuseFailAlloc_555_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_555_, 0, v_reifyState_543_);
lean_ctor_set(v_reuseFailAlloc_555_, 1, v___x_551_);
lean_ctor_set(v_reuseFailAlloc_555_, 2, v_bvSolver_545_);
lean_ctor_set(v_reuseFailAlloc_555_, 3, v_mvar_546_);
lean_ctor_set(v_reuseFailAlloc_555_, 4, v_ctx_547_);
v___x_553_ = v_reuseFailAlloc_555_;
goto v_reusejp_552_;
}
v_reusejp_552_:
{
lean_object* v___x_554_; 
v___x_554_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_554_, 0, v_preProcessState_544_);
lean_ctor_set(v___x_554_, 1, v___x_553_);
return v___x_554_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__1(lean_object* v_snd_557_, lean_object* v_s_558_){
_start:
{
lean_object* v_reifyState_559_; lean_object* v_bvSolver_560_; lean_object* v_mvar_561_; lean_object* v_ctx_562_; lean_object* v___x_564_; uint8_t v_isShared_565_; uint8_t v_isSharedCheck_572_; 
v_reifyState_559_ = lean_ctor_get(v_s_558_, 0);
v_bvSolver_560_ = lean_ctor_get(v_s_558_, 2);
v_mvar_561_ = lean_ctor_get(v_s_558_, 3);
v_ctx_562_ = lean_ctor_get(v_s_558_, 4);
v_isSharedCheck_572_ = !lean_is_exclusive(v_s_558_);
if (v_isSharedCheck_572_ == 0)
{
lean_object* v_unused_573_; 
v_unused_573_ = lean_ctor_get(v_s_558_, 1);
lean_dec(v_unused_573_);
v___x_564_ = v_s_558_;
v_isShared_565_ = v_isSharedCheck_572_;
goto v_resetjp_563_;
}
else
{
lean_inc(v_ctx_562_);
lean_inc(v_mvar_561_);
lean_inc(v_bvSolver_560_);
lean_inc(v_reifyState_559_);
lean_dec(v_s_558_);
v___x_564_ = lean_box(0);
v_isShared_565_ = v_isSharedCheck_572_;
goto v_resetjp_563_;
}
v_resetjp_563_:
{
lean_object* v_caches_566_; lean_object* v___x_567_; lean_object* v___x_569_; 
v_caches_566_ = lean_ctor_get(v_snd_557_, 0);
v___x_567_ = lean_box(0);
lean_inc_ref(v_caches_566_);
if (v_isShared_565_ == 0)
{
lean_ctor_set(v___x_564_, 1, v_caches_566_);
v___x_569_ = v___x_564_;
goto v_reusejp_568_;
}
else
{
lean_object* v_reuseFailAlloc_571_; 
v_reuseFailAlloc_571_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_571_, 0, v_reifyState_559_);
lean_ctor_set(v_reuseFailAlloc_571_, 1, v_caches_566_);
lean_ctor_set(v_reuseFailAlloc_571_, 2, v_bvSolver_560_);
lean_ctor_set(v_reuseFailAlloc_571_, 3, v_mvar_561_);
lean_ctor_set(v_reuseFailAlloc_571_, 4, v_ctx_562_);
v___x_569_ = v_reuseFailAlloc_571_;
goto v_reusejp_568_;
}
v_reusejp_568_:
{
lean_object* v___x_570_; 
v___x_570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_570_, 0, v___x_567_);
lean_ctor_set(v___x_570_, 1, v___x_569_);
return v___x_570_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__1___boxed(lean_object* v_snd_574_, lean_object* v_s_575_){
_start:
{
lean_object* v_res_576_; 
v_res_576_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__1(v_snd_574_, v_s_575_);
lean_dec_ref(v_snd_574_);
return v_res_576_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__3(lean_object* v_toApplicative_577_, lean_object* v_a_578_, lean_object* v_inst_579_, lean_object* v_toBind_580_, lean_object* v_a_581_){
_start:
{
lean_object* v_fst_582_; lean_object* v_snd_583_; lean_object* v___f_584_; lean_object* v___f_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; 
v_fst_582_ = lean_ctor_get(v_a_581_, 0);
lean_inc(v_fst_582_);
v_snd_583_ = lean_ctor_get(v_a_581_, 1);
lean_inc(v_snd_583_);
lean_dec_ref(v_a_581_);
v___f_584_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_584_, 0, v_snd_583_);
v___f_585_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__1), 3, 2);
lean_closure_set(v___f_585_, 0, v_toApplicative_577_);
lean_closure_set(v___f_585_, 1, v_fst_582_);
lean_inc(v_a_578_);
v___x_586_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_modifyGetUnsafe___boxed), 6, 5);
lean_closure_set(v___x_586_, 0, lean_box(0));
lean_closure_set(v___x_586_, 1, lean_box(0));
lean_closure_set(v___x_586_, 2, lean_box(0));
lean_closure_set(v___x_586_, 3, v_a_578_);
lean_closure_set(v___x_586_, 4, v___f_584_);
v___x_587_ = lean_apply_2(v_inst_579_, lean_box(0), v___x_586_);
v___x_588_ = lean_apply_4(v_toBind_580_, lean_box(0), lean_box(0), v___x_587_, v___f_585_);
return v___x_588_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__3___boxed(lean_object* v_toApplicative_589_, lean_object* v_a_590_, lean_object* v_inst_591_, lean_object* v_toBind_592_, lean_object* v_a_593_){
_start:
{
lean_object* v_res_594_; 
v_res_594_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__3(v_toApplicative_589_, v_a_590_, v_inst_591_, v_toBind_592_, v_a_593_);
lean_dec(v_a_590_);
return v_res_594_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__0(void){
_start:
{
lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; 
v___x_595_ = lean_box(0);
v___x_596_ = lean_unsigned_to_nat(16u);
v___x_597_ = lean_mk_array(v___x_596_, v___x_595_);
return v___x_597_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__1(void){
_start:
{
lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; 
v___x_598_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__0, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__0);
v___x_599_ = lean_unsigned_to_nat(0u);
v___x_600_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_600_, 0, v___x_599_);
lean_ctor_set(v___x_600_, 1, v___x_598_);
return v___x_600_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__2(void){
_start:
{
lean_object* v___x_601_; lean_object* v___x_602_; 
v___x_601_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__1);
v___x_602_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_602_, 0, v___x_601_);
lean_ctor_set(v___x_602_, 1, v___x_601_);
lean_ctor_set(v___x_602_, 2, v___x_601_);
lean_ctor_set(v___x_602_, 3, v___x_601_);
return v___x_602_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__4(void){
_start:
{
lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; 
v___x_605_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__3));
v___x_606_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__1);
v___x_607_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_607_, 0, v___x_606_);
lean_ctor_set(v___x_607_, 1, v___x_606_);
lean_ctor_set(v___x_607_, 2, v___x_606_);
lean_ctor_set(v___x_607_, 3, v___x_606_);
lean_ctor_set(v___x_607_, 4, v___x_605_);
lean_ctor_set(v___x_607_, 5, v___x_605_);
lean_ctor_set(v___x_607_, 6, v___x_606_);
return v___x_607_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2(lean_object* v_a_608_, lean_object* v_x_609_, lean_object* v___x_610_, lean_object* v_target_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_){
_start:
{
lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; uint8_t v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v_typeAnalysis_632_; lean_object* v_target_633_; lean_object* v_hypotheses_634_; uint8_t v_didChange_635_; lean_object* v_eprBvProblem_636_; lean_object* v___x_638_; uint8_t v_isShared_639_; uint8_t v_isSharedCheck_651_; 
v___x_622_ = l_Lean_Expr_mvarId_x21(v_target_611_);
v___x_623_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_623_, 0, v___x_622_);
v___x_624_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__2);
v___x_625_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__2, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__2);
v___x_626_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__5___closed__0));
v___x_627_ = 0;
v___x_628_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__4, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__4);
v___x_629_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_629_, 0, v___x_624_);
lean_ctor_set(v___x_629_, 1, v___x_625_);
lean_ctor_set(v___x_629_, 2, v___x_623_);
lean_ctor_set(v___x_629_, 3, v___x_626_);
lean_ctor_set(v___x_629_, 4, v___x_628_);
lean_ctor_set_uint8(v___x_629_, sizeof(void*)*5, v___x_627_);
v___x_630_ = lean_st_mk_ref(v___x_629_);
v___x_631_ = lean_st_ref_take(v___x_630_);
v_typeAnalysis_632_ = lean_ctor_get(v___x_631_, 1);
v_target_633_ = lean_ctor_get(v___x_631_, 2);
v_hypotheses_634_ = lean_ctor_get(v___x_631_, 3);
v_didChange_635_ = lean_ctor_get_uint8(v___x_631_, sizeof(void*)*5);
v_eprBvProblem_636_ = lean_ctor_get(v___x_631_, 4);
v_isSharedCheck_651_ = !lean_is_exclusive(v___x_631_);
if (v_isSharedCheck_651_ == 0)
{
lean_object* v_unused_652_; 
v_unused_652_ = lean_ctor_get(v___x_631_, 0);
lean_dec(v_unused_652_);
v___x_638_ = v___x_631_;
v_isShared_639_ = v_isSharedCheck_651_;
goto v_resetjp_637_;
}
else
{
lean_inc(v_eprBvProblem_636_);
lean_inc(v_hypotheses_634_);
lean_inc(v_target_633_);
lean_inc(v_typeAnalysis_632_);
lean_dec(v___x_631_);
v___x_638_ = lean_box(0);
v_isShared_639_ = v_isSharedCheck_651_;
goto v_resetjp_637_;
}
v_resetjp_637_:
{
lean_object* v___x_641_; 
if (v_isShared_639_ == 0)
{
lean_ctor_set(v___x_638_, 0, v_a_608_);
v___x_641_ = v___x_638_;
goto v_reusejp_640_;
}
else
{
lean_object* v_reuseFailAlloc_650_; 
v_reuseFailAlloc_650_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_650_, 0, v_a_608_);
lean_ctor_set(v_reuseFailAlloc_650_, 1, v_typeAnalysis_632_);
lean_ctor_set(v_reuseFailAlloc_650_, 2, v_target_633_);
lean_ctor_set(v_reuseFailAlloc_650_, 3, v_hypotheses_634_);
lean_ctor_set(v_reuseFailAlloc_650_, 4, v_eprBvProblem_636_);
lean_ctor_set_uint8(v_reuseFailAlloc_650_, sizeof(void*)*5, v_didChange_635_);
v___x_641_ = v_reuseFailAlloc_650_;
goto v_reusejp_640_;
}
v_reusejp_640_:
{
lean_object* v___x_642_; lean_object* v___x_643_; 
v___x_642_ = lean_st_ref_put(v___x_630_, v___x_641_);
lean_inc(v___y_620_);
lean_inc_ref(v___y_619_);
lean_inc(v___y_618_);
lean_inc_ref(v___y_617_);
lean_inc(v___y_616_);
lean_inc_ref(v___y_615_);
lean_inc(v___y_614_);
lean_inc_ref(v___y_613_);
lean_inc(v___y_612_);
lean_inc(v___x_630_);
v___x_643_ = lean_apply_12(v_x_609_, v___x_610_, v___x_630_, v___y_612_, v___y_613_, v___y_614_, v___y_615_, v___y_616_, v___y_617_, v___y_618_, v___y_619_, v___y_620_, lean_box(0));
if (lean_ptr_tag(v___x_643_) == 0)
{
lean_object* v_a_644_; lean_object* v___x_645_; lean_object* v___x_646_; uint8_t v_tag_647_; 
v_a_644_ = lean_ctor_get(v___x_643_, 0);
lean_inc(v_a_644_);
lean_dec_ref_known(v___x_643_, 1);
v___x_645_ = lean_st_ref_get(v___x_630_);
lean_dec(v___x_630_);
v___x_646_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_646_, 0, v_a_644_);
lean_ctor_set(v___x_646_, 1, v___x_645_);
v_tag_647_ = 0;
struct lean_results_1 _res = {v___x_646_, v_tag_647_};
return _res;
}
else
{
lean_object* v_a_648_; uint8_t v_tag_649_; 
lean_dec(v___x_630_);
v_a_648_ = lean_ctor_get(v___x_643_, 0);
lean_inc(v_a_648_);
lean_dec_ref_known(v___x_643_, 1);
v_tag_649_ = 1;
struct lean_results_1 _res = {v_a_648_, v_tag_649_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___boxed(lean_object* v_a_653_, lean_object* v_x_654_, lean_object* v___x_655_, lean_object* v_target_656_, lean_object* v___y_657_, lean_object* v___y_658_, lean_object* v___y_659_, lean_object* v___y_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_, lean_object* v___y_664_, lean_object* v___y_665_, lean_object* v___y_666_){
_start:
{
lean_object* v_res_667_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2(v_a_653_, v_x_654_, v___x_655_, v_target_656_, v___y_657_, v___y_658_, v___y_659_, v___y_660_, v___y_661_, v___y_662_, v___y_663_, v___y_664_, v___y_665_);
v_res_667_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_667_, 0, _res.v0);
}
lean_dec(v___y_665_);
lean_dec_ref(v___y_664_);
lean_dec(v___y_663_);
lean_dec_ref(v___y_662_);
lean_dec(v___y_661_);
lean_dec_ref(v___y_660_);
lean_dec(v___y_659_);
lean_dec_ref(v___y_658_);
lean_dec(v___y_657_);
lean_dec_ref(v_target_656_);
return v_res_667_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__4(lean_object* v___x_668_, uint8_t v___x_669_, lean_object* v___x_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_){
_start:
{
return l_Lean_Meta_mkFreshExprMVar(v___x_668_, v___x_669_, v___x_670_, v___y_676_, v___y_677_, v___y_678_, v___y_679_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__4___boxed(lean_object* v___x_683_, lean_object* v___x_684_, lean_object* v___x_685_, lean_object* v___y_686_, lean_object* v___y_687_, lean_object* v___y_688_, lean_object* v___y_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_){
_start:
{
uint8_t v___x_1896__boxed_696_; lean_object* v_res_697_; 
v___x_1896__boxed_696_ = lean_unbox(v___x_684_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__4(v___x_683_, v___x_1896__boxed_696_, v___x_685_, v___y_686_, v___y_687_, v___y_688_, v___y_689_, v___y_690_, v___y_691_, v___y_692_, v___y_693_, v___y_694_);
v_res_697_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_697_, 0, _res.v0);
}
lean_dec(v___y_694_);
lean_dec_ref(v___y_693_);
lean_dec(v___y_692_);
lean_dec_ref(v___y_691_);
lean_dec(v___y_690_);
lean_dec_ref(v___y_689_);
lean_dec(v___y_688_);
lean_dec_ref(v___y_687_);
lean_dec(v___y_686_);
return v_res_697_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__2(void){
_start:
{
lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; 
v___x_701_ = lean_box(0);
v___x_702_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__1));
v___x_703_ = l_Lean_mkConst(v___x_702_, v___x_701_);
return v___x_703_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__3(void){
_start:
{
lean_object* v___x_704_; lean_object* v___x_705_; 
v___x_704_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__2, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__2);
v___x_705_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_705_, 0, v___x_704_);
return v___x_705_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__4(void){
_start:
{
lean_object* v___x_706_; uint8_t v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___f_710_; 
v___x_706_ = lean_box(0);
v___x_707_ = 0;
v___x_708_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__3, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__3);
v___x_709_ = lean_box(v___x_707_);
v___f_710_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__4___boxed), 13, 3);
lean_closure_set(v___f_710_, 0, v___x_708_);
lean_closure_set(v___f_710_, 1, v___x_709_);
lean_closure_set(v___f_710_, 2, v___x_706_);
return v___f_710_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5(lean_object* v_x_711_, lean_object* v___x_712_, lean_object* v___x_713_, lean_object* v___x_714_, lean_object* v_mvar_715_, lean_object* v___x_716_, lean_object* v_inst_717_, lean_object* v_toBind_718_, lean_object* v___f_719_, lean_object* v_a_720_){
_start:
{
lean_object* v___f_721_; lean_object* v___f_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; 
v___f_721_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___boxed), 14, 3);
lean_closure_set(v___f_721_, 0, v_a_720_);
lean_closure_set(v___f_721_, 1, v_x_711_);
lean_closure_set(v___f_721_, 2, v___x_712_);
v___f_722_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__4, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__4);
v___x_723_ = l_Lean_MVarId_withContext___redArg(v___x_713_, v___x_714_, v_mvar_715_, v___f_722_);
v___x_724_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_724_, 0, lean_box(0));
lean_closure_set(v___x_724_, 1, lean_box(0));
lean_closure_set(v___x_724_, 2, v___x_716_);
lean_closure_set(v___x_724_, 3, lean_box(0));
lean_closure_set(v___x_724_, 4, lean_box(0));
lean_closure_set(v___x_724_, 5, v___x_723_);
lean_closure_set(v___x_724_, 6, v___f_721_);
v___x_725_ = lean_apply_2(v_inst_717_, lean_box(0), v___x_724_);
v___x_726_ = lean_apply_4(v_toBind_718_, lean_box(0), lean_box(0), v___x_725_, v___f_719_);
return v___x_726_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__6(lean_object* v_x_727_, lean_object* v___x_728_, lean_object* v___x_729_, lean_object* v___x_730_, lean_object* v___x_731_, lean_object* v_inst_732_, lean_object* v_toBind_733_, lean_object* v___f_734_, lean_object* v_a_735_, lean_object* v___f_736_, lean_object* v_inst_737_, lean_object* v_a_738_){
_start:
{
lean_object* v_mvar_739_; lean_object* v___f_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; 
v_mvar_739_ = lean_ctor_get(v_a_738_, 3);
lean_inc(v_mvar_739_);
lean_dec_ref(v_a_738_);
lean_inc(v_toBind_733_);
v___f_740_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5), 10, 9);
lean_closure_set(v___f_740_, 0, v_x_727_);
lean_closure_set(v___f_740_, 1, v___x_728_);
lean_closure_set(v___f_740_, 2, v___x_729_);
lean_closure_set(v___f_740_, 3, v___x_730_);
lean_closure_set(v___f_740_, 4, v_mvar_739_);
lean_closure_set(v___f_740_, 5, v___x_731_);
lean_closure_set(v___f_740_, 6, v_inst_732_);
lean_closure_set(v___f_740_, 7, v_toBind_733_);
lean_closure_set(v___f_740_, 8, v___f_734_);
lean_inc(v_a_735_);
v___x_741_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_modifyGetUnsafe___boxed), 6, 5);
lean_closure_set(v___x_741_, 0, lean_box(0));
lean_closure_set(v___x_741_, 1, lean_box(0));
lean_closure_set(v___x_741_, 2, lean_box(0));
lean_closure_set(v___x_741_, 3, v_a_735_);
lean_closure_set(v___x_741_, 4, v___f_736_);
v___x_742_ = lean_apply_2(v_inst_737_, lean_box(0), v___x_741_);
v___x_743_ = lean_apply_4(v_toBind_733_, lean_box(0), lean_box(0), v___x_742_, v___f_740_);
return v___x_743_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__6___boxed(lean_object* v_x_744_, lean_object* v___x_745_, lean_object* v___x_746_, lean_object* v___x_747_, lean_object* v___x_748_, lean_object* v_inst_749_, lean_object* v_toBind_750_, lean_object* v___f_751_, lean_object* v_a_752_, lean_object* v___f_753_, lean_object* v_inst_754_, lean_object* v_a_755_){
_start:
{
lean_object* v_res_756_; 
v_res_756_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__6(v_x_744_, v___x_745_, v___x_746_, v___x_747_, v___x_748_, v_inst_749_, v_toBind_750_, v___f_751_, v_a_752_, v___f_753_, v_inst_754_, v_a_755_);
lean_dec(v_a_752_);
return v_res_756_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__7(lean_object* v_x_760_, lean_object* v___x_761_, lean_object* v___x_762_, lean_object* v___x_763_, lean_object* v_inst_764_, lean_object* v_toBind_765_, lean_object* v___f_766_, lean_object* v_a_767_, lean_object* v___f_768_, lean_object* v_inst_769_, lean_object* v_a_770_){
_start:
{
lean_object* v_ctx_771_; lean_object* v___x_772_; lean_object* v_config_773_; lean_object* v_mode_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___f_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; 
v_ctx_771_ = lean_ctor_get(v_a_770_, 4);
lean_inc_ref(v_ctx_771_);
lean_dec_ref(v_a_770_);
v___x_772_ = l_Lean_Meta_Tactic_BVDecide_TacticContext_preProcessContext(v_ctx_771_);
v_config_773_ = lean_ctor_get(v___x_772_, 0);
lean_inc_ref(v_config_773_);
v_mode_774_ = lean_ctor_get(v___x_772_, 1);
lean_inc(v_mode_774_);
lean_dec_ref(v___x_772_);
v___x_775_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__7___closed__0));
v___x_776_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessContext_new(v_mode_774_, v_config_773_, v___x_775_);
lean_inc(v_inst_769_);
lean_inc_n(v_a_767_, 2);
lean_inc(v_toBind_765_);
v___f_777_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__6___boxed), 12, 11);
lean_closure_set(v___f_777_, 0, v_x_760_);
lean_closure_set(v___f_777_, 1, v___x_776_);
lean_closure_set(v___f_777_, 2, v___x_761_);
lean_closure_set(v___f_777_, 3, v___x_762_);
lean_closure_set(v___f_777_, 4, v___x_763_);
lean_closure_set(v___f_777_, 5, v_inst_764_);
lean_closure_set(v___f_777_, 6, v_toBind_765_);
lean_closure_set(v___f_777_, 7, v___f_766_);
lean_closure_set(v___f_777_, 8, v_a_767_);
lean_closure_set(v___f_777_, 9, v___f_768_);
lean_closure_set(v___f_777_, 10, v_inst_769_);
v___x_778_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_778_, 0, lean_box(0));
lean_closure_set(v___x_778_, 1, lean_box(0));
lean_closure_set(v___x_778_, 2, v_a_767_);
v___x_779_ = lean_apply_2(v_inst_769_, lean_box(0), v___x_778_);
v___x_780_ = lean_apply_4(v_toBind_765_, lean_box(0), lean_box(0), v___x_779_, v___f_777_);
return v___x_780_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__7___boxed(lean_object* v_x_781_, lean_object* v___x_782_, lean_object* v___x_783_, lean_object* v___x_784_, lean_object* v_inst_785_, lean_object* v_toBind_786_, lean_object* v___f_787_, lean_object* v_a_788_, lean_object* v___f_789_, lean_object* v_inst_790_, lean_object* v_a_791_){
_start:
{
lean_object* v_res_792_; 
v_res_792_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__7(v_x_781_, v___x_782_, v___x_783_, v___x_784_, v_inst_785_, v_toBind_786_, v___f_787_, v_a_788_, v___f_789_, v_inst_790_, v_a_791_);
lean_dec(v_a_788_);
return v_res_792_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___closed__0(void){
_start:
{
lean_object* v___x_793_; 
v___x_793_ = l_instMonadControlReaderT___redArg();
return v___x_793_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___closed__1(void){
_start:
{
lean_object* v___x_794_; 
v___x_794_ = l_instMonadControlStateRefT_x27___redArg();
return v___x_794_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg(lean_object* v_inst_796_, lean_object* v_inst_797_, lean_object* v_inst_798_, lean_object* v_x_799_, lean_object* v_a_800_){
_start:
{
lean_object* v___x_801_; lean_object* v_toApplicative_802_; lean_object* v_toFunctor_803_; lean_object* v_toSeq_804_; lean_object* v_toSeqLeft_805_; lean_object* v_toSeqRight_806_; lean_object* v___f_807_; lean_object* v___f_808_; lean_object* v___f_809_; lean_object* v___f_810_; lean_object* v___x_811_; lean_object* v___f_812_; lean_object* v___f_813_; lean_object* v___f_814_; lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v_toApplicative_818_; lean_object* v___x_820_; uint8_t v_isShared_821_; uint8_t v_isSharedCheck_891_; 
v___x_801_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__1);
v_toApplicative_802_ = lean_ctor_get(v___x_801_, 0);
v_toFunctor_803_ = lean_ctor_get(v_toApplicative_802_, 0);
v_toSeq_804_ = lean_ctor_get(v_toApplicative_802_, 2);
v_toSeqLeft_805_ = lean_ctor_get(v_toApplicative_802_, 3);
v_toSeqRight_806_ = lean_ctor_get(v_toApplicative_802_, 4);
v___f_807_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__2));
v___f_808_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_803_, 2);
v___f_809_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_809_, 0, v_toFunctor_803_);
v___f_810_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_810_, 0, v_toFunctor_803_);
v___x_811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_811_, 0, v___f_809_);
lean_ctor_set(v___x_811_, 1, v___f_810_);
lean_inc(v_toSeqRight_806_);
v___f_812_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_812_, 0, v_toSeqRight_806_);
lean_inc(v_toSeqLeft_805_);
v___f_813_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_813_, 0, v_toSeqLeft_805_);
lean_inc(v_toSeq_804_);
v___f_814_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_814_, 0, v_toSeq_804_);
v___x_815_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_815_, 0, v___x_811_);
lean_ctor_set(v___x_815_, 1, v___f_807_);
lean_ctor_set(v___x_815_, 2, v___f_814_);
lean_ctor_set(v___x_815_, 3, v___f_813_);
lean_ctor_set(v___x_815_, 4, v___f_812_);
v___x_816_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_816_, 0, v___x_815_);
lean_ctor_set(v___x_816_, 1, v___f_808_);
v___x_817_ = l_StateRefT_x27_instMonad___redArg(v___x_816_);
v_toApplicative_818_ = lean_ctor_get(v___x_817_, 0);
v_isSharedCheck_891_ = !lean_is_exclusive(v___x_817_);
if (v_isSharedCheck_891_ == 0)
{
lean_object* v_unused_892_; 
v_unused_892_ = lean_ctor_get(v___x_817_, 1);
lean_dec(v_unused_892_);
v___x_820_ = v___x_817_;
v_isShared_821_ = v_isSharedCheck_891_;
goto v_resetjp_819_;
}
else
{
lean_inc(v_toApplicative_818_);
lean_dec(v___x_817_);
v___x_820_ = lean_box(0);
v_isShared_821_ = v_isSharedCheck_891_;
goto v_resetjp_819_;
}
v_resetjp_819_:
{
lean_object* v_toFunctor_822_; lean_object* v_toSeq_823_; lean_object* v_toSeqLeft_824_; lean_object* v_toSeqRight_825_; lean_object* v___x_827_; uint8_t v_isShared_828_; uint8_t v_isSharedCheck_889_; 
v_toFunctor_822_ = lean_ctor_get(v_toApplicative_818_, 0);
v_toSeq_823_ = lean_ctor_get(v_toApplicative_818_, 2);
v_toSeqLeft_824_ = lean_ctor_get(v_toApplicative_818_, 3);
v_toSeqRight_825_ = lean_ctor_get(v_toApplicative_818_, 4);
v_isSharedCheck_889_ = !lean_is_exclusive(v_toApplicative_818_);
if (v_isSharedCheck_889_ == 0)
{
lean_object* v_unused_890_; 
v_unused_890_ = lean_ctor_get(v_toApplicative_818_, 1);
lean_dec(v_unused_890_);
v___x_827_ = v_toApplicative_818_;
v_isShared_828_ = v_isSharedCheck_889_;
goto v_resetjp_826_;
}
else
{
lean_inc(v_toSeqRight_825_);
lean_inc(v_toSeqLeft_824_);
lean_inc(v_toSeq_823_);
lean_inc(v_toFunctor_822_);
lean_dec(v_toApplicative_818_);
v___x_827_ = lean_box(0);
v_isShared_828_ = v_isSharedCheck_889_;
goto v_resetjp_826_;
}
v_resetjp_826_:
{
lean_object* v___f_829_; lean_object* v___f_830_; lean_object* v___f_831_; lean_object* v___f_832_; lean_object* v___x_833_; lean_object* v___f_834_; lean_object* v___f_835_; lean_object* v___f_836_; lean_object* v___x_838_; 
v___f_829_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__4));
v___f_830_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__5));
lean_inc_ref(v_toFunctor_822_);
v___f_831_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_831_, 0, v_toFunctor_822_);
v___f_832_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_832_, 0, v_toFunctor_822_);
v___x_833_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_833_, 0, v___f_831_);
lean_ctor_set(v___x_833_, 1, v___f_832_);
v___f_834_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_834_, 0, v_toSeqRight_825_);
v___f_835_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_835_, 0, v_toSeqLeft_824_);
v___f_836_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_836_, 0, v_toSeq_823_);
if (v_isShared_828_ == 0)
{
lean_ctor_set(v___x_827_, 4, v___f_834_);
lean_ctor_set(v___x_827_, 3, v___f_835_);
lean_ctor_set(v___x_827_, 2, v___f_836_);
lean_ctor_set(v___x_827_, 1, v___f_829_);
lean_ctor_set(v___x_827_, 0, v___x_833_);
v___x_838_ = v___x_827_;
goto v_reusejp_837_;
}
else
{
lean_object* v_reuseFailAlloc_888_; 
v_reuseFailAlloc_888_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_888_, 0, v___x_833_);
lean_ctor_set(v_reuseFailAlloc_888_, 1, v___f_829_);
lean_ctor_set(v_reuseFailAlloc_888_, 2, v___f_836_);
lean_ctor_set(v_reuseFailAlloc_888_, 3, v___f_835_);
lean_ctor_set(v_reuseFailAlloc_888_, 4, v___f_834_);
v___x_838_ = v_reuseFailAlloc_888_;
goto v_reusejp_837_;
}
v_reusejp_837_:
{
lean_object* v___x_840_; 
if (v_isShared_821_ == 0)
{
lean_ctor_set(v___x_820_, 1, v___f_830_);
lean_ctor_set(v___x_820_, 0, v___x_838_);
v___x_840_ = v___x_820_;
goto v_reusejp_839_;
}
else
{
lean_object* v_reuseFailAlloc_887_; 
v_reuseFailAlloc_887_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_887_, 0, v___x_838_);
lean_ctor_set(v_reuseFailAlloc_887_, 1, v___f_830_);
v___x_840_ = v_reuseFailAlloc_887_;
goto v_reusejp_839_;
}
v_reusejp_839_:
{
lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v_toApplicative_848_; lean_object* v_toFunctor_849_; lean_object* v_toSeq_850_; lean_object* v_toSeqLeft_851_; lean_object* v_toSeqRight_852_; lean_object* v___f_853_; lean_object* v___f_854_; lean_object* v___x_855_; lean_object* v___f_856_; lean_object* v___f_857_; lean_object* v___f_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___f_864_; lean_object* v___f_865_; lean_object* v___x_866_; lean_object* v___f_867_; lean_object* v___f_868_; lean_object* v___x_869_; lean_object* v___f_870_; lean_object* v___f_871_; lean_object* v___x_872_; lean_object* v___f_873_; lean_object* v___f_874_; lean_object* v___x_875_; lean_object* v___f_876_; lean_object* v___f_877_; lean_object* v___x_878_; lean_object* v_toApplicative_879_; lean_object* v_toBind_880_; lean_object* v___f_881_; lean_object* v___f_882_; lean_object* v___f_883_; lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; 
v___x_841_ = l_StateRefT_x27_instMonad___redArg(v___x_840_);
v___x_842_ = l_ReaderT_instMonad___redArg(v___x_841_);
v___x_843_ = l_StateRefT_x27_instMonad___redArg(v___x_842_);
v___x_844_ = l_ReaderT_instMonad___redArg(v___x_843_);
lean_inc_ref(v___x_844_);
v___x_845_ = l_ReaderT_instMonad___redArg(v___x_844_);
v___x_846_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___closed__0, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___closed__0);
v___x_847_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___closed__1);
v_toApplicative_848_ = lean_ctor_get(v___x_801_, 0);
v_toFunctor_849_ = lean_ctor_get(v_toApplicative_848_, 0);
v_toSeq_850_ = lean_ctor_get(v_toApplicative_848_, 2);
v_toSeqLeft_851_ = lean_ctor_get(v_toApplicative_848_, 3);
v_toSeqRight_852_ = lean_ctor_get(v_toApplicative_848_, 4);
lean_inc_ref_n(v_toFunctor_849_, 2);
v___f_853_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_853_, 0, v_toFunctor_849_);
v___f_854_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_854_, 0, v_toFunctor_849_);
v___x_855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_855_, 0, v___f_853_);
lean_ctor_set(v___x_855_, 1, v___f_854_);
lean_inc(v_toSeqRight_852_);
v___f_856_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_856_, 0, v_toSeqRight_852_);
lean_inc(v_toSeqLeft_851_);
v___f_857_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_857_, 0, v_toSeqLeft_851_);
lean_inc(v_toSeq_850_);
v___f_858_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_858_, 0, v_toSeq_850_);
v___x_859_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_859_, 0, v___x_855_);
lean_ctor_set(v___x_859_, 1, v___f_807_);
lean_ctor_set(v___x_859_, 2, v___f_858_);
lean_ctor_set(v___x_859_, 3, v___f_857_);
lean_ctor_set(v___x_859_, 4, v___f_856_);
v___x_860_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_860_, 0, v___x_859_);
lean_ctor_set(v___x_860_, 1, v___f_808_);
v___x_861_ = l_StateRefT_x27_instMonad___redArg(v___x_860_);
v___x_862_ = lean_alloc_closure((void*)(l_ReaderT_pure___boxed), 6, 3);
lean_closure_set(v___x_862_, 0, lean_box(0));
lean_closure_set(v___x_862_, 1, lean_box(0));
lean_closure_set(v___x_862_, 2, v___x_861_);
v___x_863_ = l_instMonadControlTOfPure___redArg(v___x_862_);
lean_inc_ref(v___x_863_);
v___f_864_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_864_, 0, v___x_847_);
lean_closure_set(v___f_864_, 1, v___x_863_);
v___f_865_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_865_, 0, v___x_847_);
lean_closure_set(v___f_865_, 1, v___x_863_);
v___x_866_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_866_, 0, v___f_864_);
lean_ctor_set(v___x_866_, 1, v___f_865_);
lean_inc_ref(v___x_866_);
v___f_867_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_867_, 0, v___x_846_);
lean_closure_set(v___f_867_, 1, v___x_866_);
v___f_868_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_868_, 0, v___x_846_);
lean_closure_set(v___f_868_, 1, v___x_866_);
v___x_869_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_869_, 0, v___f_867_);
lean_ctor_set(v___x_869_, 1, v___f_868_);
lean_inc_ref(v___x_869_);
v___f_870_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_870_, 0, v___x_847_);
lean_closure_set(v___f_870_, 1, v___x_869_);
v___f_871_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_871_, 0, v___x_847_);
lean_closure_set(v___f_871_, 1, v___x_869_);
v___x_872_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_872_, 0, v___f_870_);
lean_ctor_set(v___x_872_, 1, v___f_871_);
lean_inc_ref(v___x_872_);
v___f_873_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_873_, 0, v___x_846_);
lean_closure_set(v___f_873_, 1, v___x_872_);
v___f_874_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_874_, 0, v___x_846_);
lean_closure_set(v___f_874_, 1, v___x_872_);
v___x_875_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_875_, 0, v___f_873_);
lean_ctor_set(v___x_875_, 1, v___f_874_);
lean_inc_ref(v___x_875_);
v___f_876_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_876_, 0, v___x_846_);
lean_closure_set(v___f_876_, 1, v___x_875_);
v___f_877_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_877_, 0, v___x_846_);
lean_closure_set(v___f_877_, 1, v___x_875_);
v___x_878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_878_, 0, v___f_876_);
lean_ctor_set(v___x_878_, 1, v___f_877_);
v_toApplicative_879_ = lean_ctor_get(v_inst_796_, 0);
lean_inc_ref(v_toApplicative_879_);
v_toBind_880_ = lean_ctor_get(v_inst_796_, 1);
lean_inc_n(v_toBind_880_, 3);
lean_dec_ref(v_inst_796_);
v___f_881_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___closed__2));
lean_inc_n(v_inst_798_, 2);
lean_inc_n(v_a_800_, 3);
v___f_882_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__3___boxed), 5, 4);
lean_closure_set(v___f_882_, 0, v_toApplicative_879_);
lean_closure_set(v___f_882_, 1, v_a_800_);
lean_closure_set(v___f_882_, 2, v_inst_798_);
lean_closure_set(v___f_882_, 3, v_toBind_880_);
v___f_883_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__7___boxed), 11, 10);
lean_closure_set(v___f_883_, 0, v_x_799_);
lean_closure_set(v___f_883_, 1, v___x_878_);
lean_closure_set(v___f_883_, 2, v___x_845_);
lean_closure_set(v___f_883_, 3, v___x_844_);
lean_closure_set(v___f_883_, 4, v_inst_797_);
lean_closure_set(v___f_883_, 5, v_toBind_880_);
lean_closure_set(v___f_883_, 6, v___f_882_);
lean_closure_set(v___f_883_, 7, v_a_800_);
lean_closure_set(v___f_883_, 8, v___f_881_);
lean_closure_set(v___f_883_, 9, v_inst_798_);
v___x_884_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_884_, 0, lean_box(0));
lean_closure_set(v___x_884_, 1, lean_box(0));
lean_closure_set(v___x_884_, 2, v_a_800_);
v___x_885_ = lean_apply_2(v_inst_798_, lean_box(0), v___x_884_);
v___x_886_ = lean_apply_4(v_toBind_880_, lean_box(0), lean_box(0), v___x_885_, v___f_883_);
return v___x_886_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___boxed(lean_object* v_inst_893_, lean_object* v_inst_894_, lean_object* v_inst_895_, lean_object* v_x_896_, lean_object* v_a_897_){
_start:
{
lean_object* v_res_898_; 
v_res_898_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg(v_inst_893_, v_inst_894_, v_inst_895_, v_x_896_, v_a_897_);
lean_dec(v_a_897_);
return v_res_898_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM(lean_object* v_00_u03c3_899_, lean_object* v_m_900_, lean_object* v_inst_901_, lean_object* v_inst_902_, lean_object* v_inst_903_, lean_object* v_inst_904_, lean_object* v_00_u03b1_905_, lean_object* v_x_906_, lean_object* v_a_907_){
_start:
{
lean_object* v___x_908_; 
v___x_908_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg(v_inst_902_, v_inst_903_, v_inst_904_, v_x_906_, v_a_907_);
return v___x_908_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___boxed(lean_object* v_00_u03c3_909_, lean_object* v_m_910_, lean_object* v_inst_911_, lean_object* v_inst_912_, lean_object* v_inst_913_, lean_object* v_inst_914_, lean_object* v_00_u03b1_915_, lean_object* v_x_916_, lean_object* v_a_917_){
_start:
{
lean_object* v_res_918_; 
v_res_918_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM(v_00_u03c3_909_, v_m_910_, v_inst_911_, v_inst_912_, v_inst_913_, v_inst_914_, v_00_u03b1_915_, v_x_916_, v_a_917_);
lean_dec(v_a_917_);
return v_res_918_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__0(lean_object* v_x_919_){
_start:
{
lean_object* v_bvExpr_920_; 
v_bvExpr_920_ = lean_ctor_get(v_x_919_, 0);
lean_inc_ref(v_bvExpr_920_);
return v_bvExpr_920_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__0___boxed(lean_object* v_x_921_){
_start:
{
lean_object* v_res_922_; 
v_res_922_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__0(v_x_921_);
lean_dec_ref(v_x_921_);
return v_res_922_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1(lean_object* v___f_942_, lean_object* v_____x_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_, lean_object* v___y_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_){
_start:
{
lean_object* v_fst_956_; lean_object* v_snd_957_; lean_object* v___x_958_; lean_object* v___x_959_; size_t v_sz_960_; size_t v___x_961_; lean_object* v___x_962_; uint8_t v_tag_963_; 
v_fst_956_ = lean_ctor_get(v_____x_943_, 0);
lean_inc(v_fst_956_);
v_snd_957_ = lean_ctor_get(v_____x_943_, 1);
lean_inc(v_snd_957_);
lean_dec_ref(v_____x_943_);
v___x_958_ = l_Array_append___redArg(v_snd_957_, v_fst_956_);
lean_dec(v_fst_956_);
v___x_959_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__9));
v_sz_960_ = lean_array_size(v___x_958_);
v___x_961_ = ((size_t)0ULL);
v___x_962_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_959_, v___f_942_, v_sz_960_, v___x_961_, v___x_958_);
v_tag_963_ = 0;
struct lean_results_1 _res = {v___x_962_, v_tag_963_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___boxed(lean_object* v___f_964_, lean_object* v_____x_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_, lean_object* v___y_976_, lean_object* v___y_977_){
_start:
{
lean_object* v_res_978_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1(v___f_964_, v_____x_965_, v___y_966_, v___y_967_, v___y_968_, v___y_969_, v___y_970_, v___y_971_, v___y_972_, v___y_973_, v___y_974_, v___y_975_, v___y_976_);
v_res_978_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_978_, 0, _res.v0);
}
lean_dec(v___y_976_);
lean_dec_ref(v___y_975_);
lean_dec(v___y_974_);
lean_dec_ref(v___y_973_);
lean_dec(v___y_972_);
lean_dec_ref(v___y_971_);
lean_dec(v___y_970_);
lean_dec_ref(v___y_969_);
lean_dec(v___y_968_);
lean_dec(v___y_967_);
lean_dec_ref(v___y_966_);
return v_res_978_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__4(void){
_start:
{
lean_object* v___x_984_; lean_object* v___x_985_; 
v___x_984_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__3));
v___x_985_ = l_Lean_stringToMessageData(v___x_984_);
return v___x_985_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2(lean_object* v___x_986_, lean_object* v___x_987_, lean_object* v_hyp_988_, lean_object* v___y_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_){
_start:
{
lean_object* v___x_1002_; lean_object* v___y_1003_; uint8_t v___y_1004_; 
v___x_1002_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__0));
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_1002_, v___y_999_, v___y_1000_);
v___y_1003_ = _res.v0;
v___y_1004_ = _res.v1;
}
if (v___y_1004_ == 0)
{
lean_object* v_type_1005_; lean_object* v___x_1006_; uint8_t v___x_1007_; 
lean_dec(v___y_1003_);
v_type_1005_ = lean_ctor_get(v_hyp_988_, 1);
lean_inc_ref(v_type_1005_);
v___x_1006_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__2));
v___x_1007_ = l_Lean_Expr_isConstOf(v_type_1005_, v___x_1006_);
if (v___x_1007_ == 0)
{
lean_object* v___y_1008_; uint8_t v___y_1009_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_SatAtBVLogical_of(v_hyp_988_, v___y_989_, v___y_990_, v___y_991_, v___y_992_, v___y_993_, v___y_994_, v___y_995_, v___y_996_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_);
v___y_1008_ = _res.v0;
v___y_1009_ = _res.v1;
}
if (v___y_1009_ == 0)
{
if (lean_obj_tag(v___y_1008_) == 1)
{
lean_dec_ref(v_type_1005_);
lean_dec_ref(v___x_987_);
lean_dec_ref(v___x_986_);
struct lean_results_1 _res = {v___y_1008_, v___y_1009_};
return _res;
}
else
{
lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_2720__overap_1013_; lean_object* v___x_1014_; 
lean_dec(v___y_1008_);
v___x_1010_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__4, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__4);
v___x_1011_ = l_Lean_MessageData_ofExpr(v_type_1005_);
v___x_1012_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1012_, 0, v___x_1010_);
lean_ctor_set(v___x_1012_, 1, v___x_1011_);
v___x_2720__overap_1013_ = l_Lean_throwError___redArg(v___x_986_, v___x_987_, v___x_1012_);
lean_inc(v___y_1000_);
lean_inc_ref(v___y_999_);
lean_inc(v___y_998_);
lean_inc_ref(v___y_997_);
lean_inc(v___y_996_);
lean_inc_ref(v___y_995_);
lean_inc(v___y_994_);
lean_inc_ref(v___y_993_);
lean_inc(v___y_992_);
lean_inc(v___y_991_);
lean_inc_ref(v___y_990_);
lean_inc(v___y_989_);
v___x_1014_ = lean_apply_13(v___x_2720__overap_1013_, v___y_989_, v___y_990_, v___y_991_, v___y_992_, v___y_993_, v___y_994_, v___y_995_, v___y_996_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1014_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1014_);
lean_dec_ref(v___x_1014_);
return _res;
}
}
else
{
lean_dec_ref(v_type_1005_);
lean_dec_ref(v___x_987_);
lean_dec_ref(v___x_986_);
struct lean_results_1 _res = {v___y_1008_, v___y_1009_};
return _res;
}
}
else
{
lean_object* v___x_1015_; uint8_t v_tag_1016_; 
lean_dec_ref(v_type_1005_);
lean_dec_ref(v_hyp_988_);
lean_dec_ref(v___x_987_);
lean_dec_ref(v___x_986_);
v___x_1015_ = lean_box(0);
v_tag_1016_ = 0;
struct lean_results_1 _res = {v___x_1015_, v_tag_1016_};
return _res;
}
}
else
{
uint8_t v_tag_1017_; 
lean_dec_ref(v_hyp_988_);
lean_dec_ref(v___x_987_);
lean_dec_ref(v___x_986_);
v_tag_1017_ = 1;
struct lean_results_1 _res = {v___y_1003_, v_tag_1017_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___boxed(lean_object* v___x_1018_, lean_object* v___x_1019_, lean_object* v_hyp_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_){
_start:
{
lean_object* v_res_1034_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2(v___x_1018_, v___x_1019_, v_hyp_1020_, v___y_1021_, v___y_1022_, v___y_1023_, v___y_1024_, v___y_1025_, v___y_1026_, v___y_1027_, v___y_1028_, v___y_1029_, v___y_1030_, v___y_1031_, v___y_1032_);
v_res_1034_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1034_, 0, _res.v0);
}
lean_dec(v___y_1032_);
lean_dec_ref(v___y_1031_);
lean_dec(v___y_1030_);
lean_dec_ref(v___y_1029_);
lean_dec(v___y_1028_);
lean_dec_ref(v___y_1027_);
lean_dec(v___y_1026_);
lean_dec_ref(v___y_1025_);
lean_dec(v___y_1024_);
lean_dec(v___y_1023_);
lean_dec_ref(v___y_1022_);
lean_dec(v___y_1021_);
return v_res_1034_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__2(void){
_start:
{
lean_object* v___x_1037_; lean_object* v___f_1038_; 
v___x_1037_ = l_Lean_instMonadExceptOfExceptionCoreM;
v___f_1038_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1038_, 0, v___x_1037_);
return v___f_1038_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__3(void){
_start:
{
lean_object* v___x_1039_; lean_object* v___f_1040_; 
v___x_1039_ = l_Lean_instMonadExceptOfExceptionCoreM;
v___f_1040_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1040_, 0, v___x_1039_);
return v___f_1040_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__4(void){
_start:
{
lean_object* v___f_1041_; lean_object* v___f_1042_; lean_object* v___x_1043_; 
v___f_1041_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__3, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__3);
v___f_1042_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__2);
v___x_1043_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1043_, 0, v___f_1042_);
lean_ctor_set(v___x_1043_, 1, v___f_1041_);
return v___x_1043_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__5(void){
_start:
{
lean_object* v___x_1044_; lean_object* v___f_1045_; 
v___x_1044_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__4, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__4);
v___f_1045_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1045_, 0, v___x_1044_);
return v___f_1045_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__6(void){
_start:
{
lean_object* v___x_1046_; lean_object* v___f_1047_; 
v___x_1046_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__4, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__4);
v___f_1047_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1047_, 0, v___x_1046_);
return v___f_1047_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__7(void){
_start:
{
lean_object* v___f_1048_; lean_object* v___f_1049_; lean_object* v___x_1050_; 
v___f_1048_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__6, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__6_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__6);
v___f_1049_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__5, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__5_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__5);
v___x_1050_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1050_, 0, v___f_1049_);
lean_ctor_set(v___x_1050_, 1, v___f_1048_);
return v___x_1050_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__8(void){
_start:
{
lean_object* v___x_1051_; lean_object* v___f_1052_; 
v___x_1051_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__7, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__7);
v___f_1052_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1052_, 0, v___x_1051_);
return v___f_1052_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__9(void){
_start:
{
lean_object* v___x_1053_; lean_object* v___f_1054_; 
v___x_1053_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__7, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__7);
v___f_1054_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1054_, 0, v___x_1053_);
return v___f_1054_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__10(void){
_start:
{
lean_object* v___f_1055_; lean_object* v___f_1056_; lean_object* v___x_1057_; 
v___f_1055_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__9, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__9_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__9);
v___f_1056_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__8, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__8_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__8);
v___x_1057_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1057_, 0, v___f_1056_);
lean_ctor_set(v___x_1057_, 1, v___f_1055_);
return v___x_1057_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__11(void){
_start:
{
lean_object* v___x_1058_; lean_object* v___f_1059_; 
v___x_1058_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__10, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__10);
v___f_1059_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1059_, 0, v___x_1058_);
return v___f_1059_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__12(void){
_start:
{
lean_object* v___x_1060_; lean_object* v___f_1061_; 
v___x_1060_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__10, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__10);
v___f_1061_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1061_, 0, v___x_1060_);
return v___f_1061_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__13(void){
_start:
{
lean_object* v___f_1062_; lean_object* v___f_1063_; lean_object* v___x_1064_; 
v___f_1062_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__12, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__12_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__12);
v___f_1063_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__11, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__11_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__11);
v___x_1064_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1064_, 0, v___f_1063_);
lean_ctor_set(v___x_1064_, 1, v___f_1062_);
return v___x_1064_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__14(void){
_start:
{
lean_object* v___x_1065_; lean_object* v___f_1066_; 
v___x_1065_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__13, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__13_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__13);
v___f_1066_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1066_, 0, v___x_1065_);
return v___f_1066_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__15(void){
_start:
{
lean_object* v___x_1067_; lean_object* v___f_1068_; 
v___x_1067_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__13, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__13_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__13);
v___f_1068_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1068_, 0, v___x_1067_);
return v___f_1068_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__16(void){
_start:
{
lean_object* v___f_1069_; lean_object* v___f_1070_; lean_object* v___x_1071_; 
v___f_1069_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__15, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__15_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__15);
v___f_1070_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__14, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__14_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__14);
v___x_1071_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1071_, 0, v___f_1070_);
lean_ctor_set(v___x_1071_, 1, v___f_1069_);
return v___x_1071_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__17(void){
_start:
{
lean_object* v___x_1072_; lean_object* v___f_1073_; 
v___x_1072_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__16, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__16_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__16);
v___f_1073_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1073_, 0, v___x_1072_);
return v___f_1073_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__18(void){
_start:
{
lean_object* v___x_1074_; lean_object* v___f_1075_; 
v___x_1074_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__16, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__16_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__16);
v___f_1075_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1075_, 0, v___x_1074_);
return v___f_1075_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__19(void){
_start:
{
lean_object* v___f_1076_; lean_object* v___f_1077_; lean_object* v___x_1078_; 
v___f_1076_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__18, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__18_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__18);
v___f_1077_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__17, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__17_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__17);
v___x_1078_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1078_, 0, v___f_1077_);
lean_ctor_set(v___x_1078_, 1, v___f_1076_);
return v___x_1078_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__20(void){
_start:
{
lean_object* v___x_1079_; lean_object* v___f_1080_; 
v___x_1079_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__19, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__19_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__19);
v___f_1080_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1080_, 0, v___x_1079_);
return v___f_1080_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__21(void){
_start:
{
lean_object* v___x_1081_; lean_object* v___f_1082_; 
v___x_1081_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__19, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__19_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__19);
v___f_1082_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1082_, 0, v___x_1081_);
return v___f_1082_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__22(void){
_start:
{
lean_object* v___f_1083_; lean_object* v___f_1084_; lean_object* v___x_1085_; 
v___f_1083_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__21, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__21_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__21);
v___f_1084_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__20, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__20_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__20);
v___x_1085_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1085_, 0, v___f_1084_);
lean_ctor_set(v___x_1085_, 1, v___f_1083_);
return v___x_1085_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__23(void){
_start:
{
lean_object* v___x_1086_; lean_object* v___f_1087_; 
v___x_1086_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__22, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__22_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__22);
v___f_1087_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1087_, 0, v___x_1086_);
return v___f_1087_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__24(void){
_start:
{
lean_object* v___x_1088_; lean_object* v___f_1089_; 
v___x_1088_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__22, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__22_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__22);
v___f_1089_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1089_, 0, v___x_1088_);
return v___f_1089_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__25(void){
_start:
{
lean_object* v___f_1090_; lean_object* v___f_1091_; lean_object* v___x_1092_; 
v___f_1090_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__24, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__24_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__24);
v___f_1091_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__23, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__23_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__23);
v___x_1092_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1092_, 0, v___f_1091_);
lean_ctor_set(v___x_1092_, 1, v___f_1090_);
return v___x_1092_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__26(void){
_start:
{
lean_object* v___x_1093_; lean_object* v___f_1094_; 
v___x_1093_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__25, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__25_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__25);
v___f_1094_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1094_, 0, v___x_1093_);
return v___f_1094_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__27(void){
_start:
{
lean_object* v___x_1095_; lean_object* v___f_1096_; 
v___x_1095_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__25, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__25_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__25);
v___f_1096_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1096_, 0, v___x_1095_);
return v___f_1096_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__28(void){
_start:
{
lean_object* v___f_1097_; lean_object* v___f_1098_; lean_object* v___x_1099_; 
v___f_1097_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__27, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__27_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__27);
v___f_1098_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__26, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__26_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__26);
v___x_1099_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1099_, 0, v___f_1098_);
lean_ctor_set(v___x_1099_, 1, v___f_1097_);
return v___x_1099_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__29(void){
_start:
{
lean_object* v___x_1100_; lean_object* v___f_1101_; 
v___x_1100_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__28, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__28_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__28);
v___f_1101_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1101_, 0, v___x_1100_);
return v___f_1101_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__30(void){
_start:
{
lean_object* v___x_1102_; lean_object* v___f_1103_; 
v___x_1102_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__28, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__28_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__28);
v___f_1103_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1103_, 0, v___x_1102_);
return v___f_1103_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__31(void){
_start:
{
lean_object* v___f_1104_; lean_object* v___f_1105_; lean_object* v___x_1106_; 
v___f_1104_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__30, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__30_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__30);
v___f_1105_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__29, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__29_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__29);
v___x_1106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1106_, 0, v___f_1105_);
lean_ctor_set(v___x_1106_, 1, v___f_1104_);
return v___x_1106_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__34(void){
_start:
{
lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; 
v___x_1109_ = l_Lean_Core_instMonadQuotationCoreM;
v___x_1110_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__0));
v___x_1111_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__32));
v___x_1112_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_1111_, v___x_1110_, v___x_1109_);
return v___x_1112_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__35(void){
_start:
{
lean_object* v___x_1113_; lean_object* v___f_1114_; lean_object* v___f_1115_; lean_object* v___x_1116_; 
v___x_1113_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__34, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__34_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__34);
v___f_1114_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__1));
v___f_1115_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__33));
v___x_1116_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_1115_, v___f_1114_, v___x_1113_);
return v___x_1116_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__36(void){
_start:
{
lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; 
v___x_1117_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__35, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__35_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__35);
v___x_1118_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__0));
v___x_1119_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__32));
v___x_1120_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_1119_, v___x_1118_, v___x_1117_);
return v___x_1120_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__37(void){
_start:
{
lean_object* v___x_1121_; lean_object* v___f_1122_; lean_object* v___f_1123_; lean_object* v___x_1124_; 
v___x_1121_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__36, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__36_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__36);
v___f_1122_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__1));
v___f_1123_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__33));
v___x_1124_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_1123_, v___f_1122_, v___x_1121_);
return v___x_1124_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__38(void){
_start:
{
lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; 
v___x_1125_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__37, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__37_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__37);
v___x_1126_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__0));
v___x_1127_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__32));
v___x_1128_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_1127_, v___x_1126_, v___x_1125_);
return v___x_1128_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__39(void){
_start:
{
lean_object* v___x_1129_; lean_object* v___f_1130_; lean_object* v___f_1131_; lean_object* v___x_1132_; 
v___x_1129_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__38, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__38_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__38);
v___f_1130_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__1));
v___f_1131_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__33));
v___x_1132_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_1131_, v___f_1130_, v___x_1129_);
return v___x_1132_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__40(void){
_start:
{
lean_object* v___x_1133_; lean_object* v___f_1134_; lean_object* v___f_1135_; lean_object* v___x_1136_; 
v___x_1133_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__39, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__39_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__39);
v___f_1134_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__1));
v___f_1135_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__33));
v___x_1136_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_1135_, v___f_1134_, v___x_1133_);
return v___x_1136_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__41(void){
_start:
{
lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; 
v___x_1137_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__40, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__40_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__40);
v___x_1138_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__0));
v___x_1139_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__32));
v___x_1140_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_1139_, v___x_1138_, v___x_1137_);
return v___x_1140_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__42(void){
_start:
{
lean_object* v___x_1141_; lean_object* v___f_1142_; lean_object* v___f_1143_; lean_object* v___x_1144_; 
v___x_1141_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__41, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__41_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__41);
v___f_1142_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__1));
v___f_1143_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__33));
v___x_1144_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_1143_, v___f_1142_, v___x_1141_);
return v___x_1144_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__43(void){
_start:
{
lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; 
v___x_1145_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__42, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__42_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__42);
v___x_1146_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__0));
v___x_1147_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__32));
v___x_1148_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_1147_, v___x_1146_, v___x_1145_);
return v___x_1148_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__46(void){
_start:
{
lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___f_1154_; 
v___x_1152_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__0));
v___x_1153_ = l_Lean_Meta_instAddMessageContextMetaM;
v___f_1154_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1154_, 0, v___x_1153_);
lean_closure_set(v___f_1154_, 1, v___x_1152_);
return v___f_1154_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__47(void){
_start:
{
lean_object* v___f_1155_; lean_object* v___f_1156_; lean_object* v___f_1157_; 
v___f_1155_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__1));
v___f_1156_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__46, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__46_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__46);
v___f_1157_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1157_, 0, v___f_1156_);
lean_closure_set(v___f_1157_, 1, v___f_1155_);
return v___f_1157_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__48(void){
_start:
{
lean_object* v___x_1158_; lean_object* v___f_1159_; lean_object* v___f_1160_; 
v___x_1158_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__0));
v___f_1159_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__47, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__47_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__47);
v___f_1160_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1160_, 0, v___f_1159_);
lean_closure_set(v___f_1160_, 1, v___x_1158_);
return v___f_1160_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__49(void){
_start:
{
lean_object* v___f_1161_; lean_object* v___f_1162_; lean_object* v___f_1163_; 
v___f_1161_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__1));
v___f_1162_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__48, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__48_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__48);
v___f_1163_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1163_, 0, v___f_1162_);
lean_closure_set(v___f_1163_, 1, v___f_1161_);
return v___f_1163_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__50(void){
_start:
{
lean_object* v___f_1164_; lean_object* v___f_1165_; lean_object* v___f_1166_; 
v___f_1164_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__1));
v___f_1165_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__49, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__49_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__49);
v___f_1166_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1166_, 0, v___f_1165_);
lean_closure_set(v___f_1166_, 1, v___f_1164_);
return v___f_1166_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__51(void){
_start:
{
lean_object* v___x_1167_; lean_object* v___f_1168_; lean_object* v___f_1169_; 
v___x_1167_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__0));
v___f_1168_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__50, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__50_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__50);
v___f_1169_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1169_, 0, v___f_1168_);
lean_closure_set(v___f_1169_, 1, v___x_1167_);
return v___f_1169_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__52(void){
_start:
{
lean_object* v___f_1170_; lean_object* v___f_1171_; lean_object* v___f_1172_; 
v___f_1170_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__1));
v___f_1171_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__51, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__51_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__51);
v___f_1172_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1172_, 0, v___f_1171_);
lean_closure_set(v___f_1172_, 1, v___f_1170_);
return v___f_1172_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__53(void){
_start:
{
lean_object* v___x_1173_; lean_object* v___f_1174_; lean_object* v___f_1175_; 
v___x_1173_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__0));
v___f_1174_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__52, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__52_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__52);
v___f_1175_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1175_, 0, v___f_1174_);
lean_closure_set(v___f_1175_, 1, v___x_1173_);
return v___f_1175_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__55(void){
_start:
{
lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; 
v___x_1178_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__1);
v___x_1179_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__54));
v___x_1180_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1180_, 0, v___x_1179_);
lean_ctor_set(v___x_1180_, 1, v___x_1178_);
lean_ctor_set(v___x_1180_, 2, v___x_1178_);
lean_ctor_set(v___x_1180_, 3, v___x_1178_);
return v___x_1180_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg(lean_object* v_inst_1181_, lean_object* v_inst_1182_, lean_object* v_inst_1183_, lean_object* v_hyps_1184_, lean_object* v_a_1185_){
_start:
{
lean_object* v___x_1186_; lean_object* v_toApplicative_1187_; lean_object* v_toFunctor_1188_; lean_object* v_toSeq_1189_; lean_object* v_toSeqLeft_1190_; lean_object* v_toSeqRight_1191_; lean_object* v___f_1192_; lean_object* v___f_1193_; lean_object* v___f_1194_; lean_object* v___f_1195_; lean_object* v___x_1196_; lean_object* v___f_1197_; lean_object* v___f_1198_; lean_object* v___f_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v_toApplicative_1203_; lean_object* v___x_1205_; uint8_t v_isShared_1206_; uint8_t v_isSharedCheck_1253_; 
v___x_1186_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__1);
v_toApplicative_1187_ = lean_ctor_get(v___x_1186_, 0);
v_toFunctor_1188_ = lean_ctor_get(v_toApplicative_1187_, 0);
v_toSeq_1189_ = lean_ctor_get(v_toApplicative_1187_, 2);
v_toSeqLeft_1190_ = lean_ctor_get(v_toApplicative_1187_, 3);
v_toSeqRight_1191_ = lean_ctor_get(v_toApplicative_1187_, 4);
v___f_1192_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__2));
v___f_1193_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_1188_, 2);
v___f_1194_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1194_, 0, v_toFunctor_1188_);
v___f_1195_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1195_, 0, v_toFunctor_1188_);
v___x_1196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1196_, 0, v___f_1194_);
lean_ctor_set(v___x_1196_, 1, v___f_1195_);
lean_inc(v_toSeqRight_1191_);
v___f_1197_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1197_, 0, v_toSeqRight_1191_);
lean_inc(v_toSeqLeft_1190_);
v___f_1198_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1198_, 0, v_toSeqLeft_1190_);
lean_inc(v_toSeq_1189_);
v___f_1199_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1199_, 0, v_toSeq_1189_);
v___x_1200_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1200_, 0, v___x_1196_);
lean_ctor_set(v___x_1200_, 1, v___f_1192_);
lean_ctor_set(v___x_1200_, 2, v___f_1199_);
lean_ctor_set(v___x_1200_, 3, v___f_1198_);
lean_ctor_set(v___x_1200_, 4, v___f_1197_);
v___x_1201_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1201_, 0, v___x_1200_);
lean_ctor_set(v___x_1201_, 1, v___f_1193_);
v___x_1202_ = l_StateRefT_x27_instMonad___redArg(v___x_1201_);
v_toApplicative_1203_ = lean_ctor_get(v___x_1202_, 0);
v_isSharedCheck_1253_ = !lean_is_exclusive(v___x_1202_);
if (v_isSharedCheck_1253_ == 0)
{
lean_object* v_unused_1254_; 
v_unused_1254_ = lean_ctor_get(v___x_1202_, 1);
lean_dec(v_unused_1254_);
v___x_1205_ = v___x_1202_;
v_isShared_1206_ = v_isSharedCheck_1253_;
goto v_resetjp_1204_;
}
else
{
lean_inc(v_toApplicative_1203_);
lean_dec(v___x_1202_);
v___x_1205_ = lean_box(0);
v_isShared_1206_ = v_isSharedCheck_1253_;
goto v_resetjp_1204_;
}
v_resetjp_1204_:
{
lean_object* v_toFunctor_1207_; lean_object* v_toSeq_1208_; lean_object* v_toSeqLeft_1209_; lean_object* v_toSeqRight_1210_; lean_object* v___x_1212_; uint8_t v_isShared_1213_; uint8_t v_isSharedCheck_1251_; 
v_toFunctor_1207_ = lean_ctor_get(v_toApplicative_1203_, 0);
v_toSeq_1208_ = lean_ctor_get(v_toApplicative_1203_, 2);
v_toSeqLeft_1209_ = lean_ctor_get(v_toApplicative_1203_, 3);
v_toSeqRight_1210_ = lean_ctor_get(v_toApplicative_1203_, 4);
v_isSharedCheck_1251_ = !lean_is_exclusive(v_toApplicative_1203_);
if (v_isSharedCheck_1251_ == 0)
{
lean_object* v_unused_1252_; 
v_unused_1252_ = lean_ctor_get(v_toApplicative_1203_, 1);
lean_dec(v_unused_1252_);
v___x_1212_ = v_toApplicative_1203_;
v_isShared_1213_ = v_isSharedCheck_1251_;
goto v_resetjp_1211_;
}
else
{
lean_inc(v_toSeqRight_1210_);
lean_inc(v_toSeqLeft_1209_);
lean_inc(v_toSeq_1208_);
lean_inc(v_toFunctor_1207_);
lean_dec(v_toApplicative_1203_);
v___x_1212_ = lean_box(0);
v_isShared_1213_ = v_isSharedCheck_1251_;
goto v_resetjp_1211_;
}
v_resetjp_1211_:
{
lean_object* v___f_1214_; lean_object* v___f_1215_; lean_object* v___f_1216_; lean_object* v___f_1217_; lean_object* v___x_1218_; lean_object* v___f_1219_; lean_object* v___f_1220_; lean_object* v___f_1221_; lean_object* v___x_1223_; 
v___f_1214_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__4));
v___f_1215_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__5));
lean_inc_ref(v_toFunctor_1207_);
v___f_1216_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1216_, 0, v_toFunctor_1207_);
v___f_1217_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1217_, 0, v_toFunctor_1207_);
v___x_1218_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1218_, 0, v___f_1216_);
lean_ctor_set(v___x_1218_, 1, v___f_1217_);
v___f_1219_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1219_, 0, v_toSeqRight_1210_);
v___f_1220_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1220_, 0, v_toSeqLeft_1209_);
v___f_1221_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1221_, 0, v_toSeq_1208_);
if (v_isShared_1213_ == 0)
{
lean_ctor_set(v___x_1212_, 4, v___f_1219_);
lean_ctor_set(v___x_1212_, 3, v___f_1220_);
lean_ctor_set(v___x_1212_, 2, v___f_1221_);
lean_ctor_set(v___x_1212_, 1, v___f_1214_);
lean_ctor_set(v___x_1212_, 0, v___x_1218_);
v___x_1223_ = v___x_1212_;
goto v_reusejp_1222_;
}
else
{
lean_object* v_reuseFailAlloc_1250_; 
v_reuseFailAlloc_1250_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1250_, 0, v___x_1218_);
lean_ctor_set(v_reuseFailAlloc_1250_, 1, v___f_1214_);
lean_ctor_set(v_reuseFailAlloc_1250_, 2, v___f_1221_);
lean_ctor_set(v_reuseFailAlloc_1250_, 3, v___f_1220_);
lean_ctor_set(v_reuseFailAlloc_1250_, 4, v___f_1219_);
v___x_1223_ = v_reuseFailAlloc_1250_;
goto v_reusejp_1222_;
}
v_reusejp_1222_:
{
lean_object* v___x_1225_; 
if (v_isShared_1206_ == 0)
{
lean_ctor_set(v___x_1205_, 1, v___f_1215_);
lean_ctor_set(v___x_1205_, 0, v___x_1223_);
v___x_1225_ = v___x_1205_;
goto v_reusejp_1224_;
}
else
{
lean_object* v_reuseFailAlloc_1249_; 
v_reuseFailAlloc_1249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1249_, 0, v___x_1223_);
lean_ctor_set(v_reuseFailAlloc_1249_, 1, v___f_1215_);
v___x_1225_ = v_reuseFailAlloc_1249_;
goto v_reusejp_1224_;
}
v_reusejp_1224_:
{
lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v_toMonadRef_1236_; lean_object* v___f_1237_; lean_object* v___f_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___f_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; 
v___x_1226_ = l_StateRefT_x27_instMonad___redArg(v___x_1225_);
v___x_1227_ = l_ReaderT_instMonad___redArg(v___x_1226_);
v___x_1228_ = l_StateRefT_x27_instMonad___redArg(v___x_1227_);
v___x_1229_ = l_ReaderT_instMonad___redArg(v___x_1228_);
v___x_1230_ = l_ReaderT_instMonad___redArg(v___x_1229_);
v___x_1231_ = l_StateRefT_x27_instMonad___redArg(v___x_1230_);
lean_inc_ref(v___x_1231_);
v___x_1232_ = l_ReaderT_instMonad___redArg(v___x_1231_);
v___x_1233_ = l_StateRefT_x27_instMonad___redArg(v___x_1232_);
v___x_1234_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__31, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__31_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__31);
v___x_1235_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__43, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__43_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__43);
v_toMonadRef_1236_ = lean_ctor_get(v___x_1235_, 0);
v___f_1237_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__45));
v___f_1238_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__53, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__53_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__53);
lean_inc_ref_n(v___x_1233_, 2);
v___x_1239_ = l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg(v___f_1238_, v___x_1233_);
lean_inc_ref(v_toMonadRef_1236_);
v___x_1240_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1240_, 0, v___x_1234_);
lean_ctor_set(v___x_1240_, 1, v_toMonadRef_1236_);
lean_ctor_set(v___x_1240_, 2, v___x_1239_);
v___f_1241_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___boxed), 16, 2);
lean_closure_set(v___f_1241_, 0, v___x_1233_);
lean_closure_set(v___f_1241_, 1, v___x_1240_);
v___x_1242_ = lean_unsigned_to_nat(0u);
v___x_1243_ = lean_array_get_size(v_hyps_1184_);
v___x_1244_ = l_Array_filterMapM___redArg(v___x_1233_, v___f_1241_, v_hyps_1184_, v___x_1242_, v___x_1243_);
v___x_1245_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__55, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__55_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__55);
v___x_1246_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_LemmaM_run___boxed), 15, 3);
lean_closure_set(v___x_1246_, 0, lean_box(0));
lean_closure_set(v___x_1246_, 1, v___x_1244_);
lean_closure_set(v___x_1246_, 2, v___x_1245_);
v___x_1247_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_1247_, 0, lean_box(0));
lean_closure_set(v___x_1247_, 1, lean_box(0));
lean_closure_set(v___x_1247_, 2, v___x_1231_);
lean_closure_set(v___x_1247_, 3, lean_box(0));
lean_closure_set(v___x_1247_, 4, lean_box(0));
lean_closure_set(v___x_1247_, 5, v___x_1246_);
lean_closure_set(v___x_1247_, 6, v___f_1237_);
v___x_1248_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg(v_inst_1181_, v_inst_1182_, v_inst_1183_, v___x_1247_, v_a_1185_);
return v___x_1248_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___boxed(lean_object* v_inst_1255_, lean_object* v_inst_1256_, lean_object* v_inst_1257_, lean_object* v_hyps_1258_, lean_object* v_a_1259_){
_start:
{
lean_object* v_res_1260_; 
v_res_1260_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg(v_inst_1255_, v_inst_1256_, v_inst_1257_, v_hyps_1258_, v_a_1259_);
lean_dec(v_a_1259_);
return v_res_1260_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized(lean_object* v_00_u03c3_1261_, lean_object* v_m_1262_, lean_object* v_inst_1263_, lean_object* v_inst_1264_, lean_object* v_inst_1265_, lean_object* v_inst_1266_, lean_object* v_hyps_1267_, lean_object* v_a_1268_){
_start:
{
lean_object* v___x_1269_; 
v___x_1269_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg(v_inst_1264_, v_inst_1265_, v_inst_1266_, v_hyps_1267_, v_a_1268_);
return v___x_1269_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___boxed(lean_object* v_00_u03c3_1270_, lean_object* v_m_1271_, lean_object* v_inst_1272_, lean_object* v_inst_1273_, lean_object* v_inst_1274_, lean_object* v_inst_1275_, lean_object* v_hyps_1276_, lean_object* v_a_1277_){
_start:
{
lean_object* v_res_1278_; 
v_res_1278_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized(v_00_u03c3_1270_, v_m_1271_, v_inst_1272_, v_inst_1273_, v_inst_1274_, v_inst_1275_, v_hyps_1276_, v_a_1277_);
lean_dec(v_a_1277_);
return v_res_1278_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushReified___redArg(lean_object* v_inst_1279_, lean_object* v_inst_1280_, lean_object* v_inst_1281_, lean_object* v_bvExprs_1282_, lean_object* v_a_1283_){
_start:
{
lean_object* v___x_1284_; lean_object* v___x_1285_; 
v___x_1284_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_BvSolverM_push___boxed), 10, 1);
lean_closure_set(v___x_1284_, 0, v_bvExprs_1282_);
v___x_1285_ = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg(v_inst_1279_, v_inst_1280_, v_inst_1281_, v___x_1284_, v_a_1283_);
return v___x_1285_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushReified___redArg___boxed(lean_object* v_inst_1286_, lean_object* v_inst_1287_, lean_object* v_inst_1288_, lean_object* v_bvExprs_1289_, lean_object* v_a_1290_){
_start:
{
lean_object* v_res_1291_; 
v_res_1291_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushReified___redArg(v_inst_1286_, v_inst_1287_, v_inst_1288_, v_bvExprs_1289_, v_a_1290_);
lean_dec(v_a_1290_);
return v_res_1291_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushReified(lean_object* v_00_u03c3_1292_, lean_object* v_m_1293_, lean_object* v_inst_1294_, lean_object* v_inst_1295_, lean_object* v_inst_1296_, lean_object* v_inst_1297_, lean_object* v_bvExprs_1298_, lean_object* v_a_1299_){
_start:
{
lean_object* v___x_1300_; 
v___x_1300_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushReified___redArg(v_inst_1295_, v_inst_1296_, v_inst_1297_, v_bvExprs_1298_, v_a_1299_);
return v___x_1300_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushReified___boxed(lean_object* v_00_u03c3_1301_, lean_object* v_m_1302_, lean_object* v_inst_1303_, lean_object* v_inst_1304_, lean_object* v_inst_1305_, lean_object* v_inst_1306_, lean_object* v_bvExprs_1307_, lean_object* v_a_1308_){
_start:
{
lean_object* v_res_1309_; 
v_res_1309_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushReified(v_00_u03c3_1301_, v_m_1302_, v_inst_1303_, v_inst_1304_, v_inst_1305_, v_inst_1306_, v_bvExprs_1307_, v_a_1308_);
lean_dec(v_a_1308_);
return v_res_1309_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized___redArg___lam__0(lean_object* v_inst_1310_, lean_object* v_inst_1311_, lean_object* v_inst_1312_, lean_object* v_a_1313_, lean_object* v_a_1314_){
_start:
{
lean_object* v___x_1315_; 
v___x_1315_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushReified___redArg(v_inst_1310_, v_inst_1311_, v_inst_1312_, v_a_1314_, v_a_1313_);
return v___x_1315_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized___redArg___lam__0___boxed(lean_object* v_inst_1316_, lean_object* v_inst_1317_, lean_object* v_inst_1318_, lean_object* v_a_1319_, lean_object* v_a_1320_){
_start:
{
lean_object* v_res_1321_; 
v_res_1321_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized___redArg___lam__0(v_inst_1316_, v_inst_1317_, v_inst_1318_, v_a_1319_, v_a_1320_);
lean_dec(v_a_1319_);
return v_res_1321_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized___redArg(lean_object* v_inst_1322_, lean_object* v_inst_1323_, lean_object* v_inst_1324_, lean_object* v_inst_1325_, lean_object* v_hyps_1326_, lean_object* v_a_1327_){
_start:
{
lean_object* v_toBind_1328_; lean_object* v___f_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; 
v_toBind_1328_ = lean_ctor_get(v_inst_1322_, 1);
lean_inc(v_toBind_1328_);
lean_inc(v_a_1327_);
lean_inc(v_inst_1325_);
lean_inc_ref(v_inst_1322_);
v___f_1329_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1329_, 0, v_inst_1322_);
lean_closure_set(v___f_1329_, 1, v_inst_1323_);
lean_closure_set(v___f_1329_, 2, v_inst_1325_);
lean_closure_set(v___f_1329_, 3, v_a_1327_);
v___x_1330_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg(v_inst_1322_, v_inst_1324_, v_inst_1325_, v_hyps_1326_, v_a_1327_);
v___x_1331_ = lean_apply_4(v_toBind_1328_, lean_box(0), lean_box(0), v___x_1330_, v___f_1329_);
return v___x_1331_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized___redArg___boxed(lean_object* v_inst_1332_, lean_object* v_inst_1333_, lean_object* v_inst_1334_, lean_object* v_inst_1335_, lean_object* v_hyps_1336_, lean_object* v_a_1337_){
_start:
{
lean_object* v_res_1338_; 
v_res_1338_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized___redArg(v_inst_1332_, v_inst_1333_, v_inst_1334_, v_inst_1335_, v_hyps_1336_, v_a_1337_);
lean_dec(v_a_1337_);
return v_res_1338_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized(lean_object* v_00_u03c3_1339_, lean_object* v_m_1340_, lean_object* v_inst_1341_, lean_object* v_inst_1342_, lean_object* v_inst_1343_, lean_object* v_inst_1344_, lean_object* v_inst_1345_, lean_object* v_hyps_1346_, lean_object* v_a_1347_){
_start:
{
lean_object* v___x_1348_; 
v___x_1348_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized___redArg(v_inst_1342_, v_inst_1343_, v_inst_1344_, v_inst_1345_, v_hyps_1346_, v_a_1347_);
return v___x_1348_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized___boxed(lean_object* v_00_u03c3_1349_, lean_object* v_m_1350_, lean_object* v_inst_1351_, lean_object* v_inst_1352_, lean_object* v_inst_1353_, lean_object* v_inst_1354_, lean_object* v_inst_1355_, lean_object* v_hyps_1356_, lean_object* v_a_1357_){
_start:
{
lean_object* v_res_1358_; 
v_res_1358_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized(v_00_u03c3_1349_, v_m_1350_, v_inst_1351_, v_inst_1352_, v_inst_1353_, v_inst_1354_, v_inst_1355_, v_hyps_1356_, v_a_1357_);
lean_dec(v_a_1357_);
return v_res_1358_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__0(uint8_t v_____do__lift_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_){
_start:
{
if (v_____do__lift_1359_ == 0)
{
lean_object* v___x_1372_; lean_object* v_hypotheses_1373_; lean_object* v___x_1374_; uint8_t v_tag_1375_; 
v___x_1372_ = lean_st_ref_get(v___y_1361_);
v_hypotheses_1373_ = lean_ctor_get(v___x_1372_, 3);
lean_inc_ref(v_hypotheses_1373_);
lean_dec(v___x_1372_);
v___x_1374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1374_, 0, v_hypotheses_1373_);
v_tag_1375_ = 0;
struct lean_results_1 _res = {v___x_1374_, v_tag_1375_};
return _res;
}
else
{
lean_object* v___x_1376_; uint8_t v_tag_1377_; 
v___x_1376_ = lean_box(0);
v_tag_1377_ = 0;
struct lean_results_1 _res = {v___x_1376_, v_tag_1377_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__0___boxed(lean_object* v_____do__lift_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_){
_start:
{
uint8_t v_____do__lift_748__boxed_1391_; lean_object* v_res_1392_; 
v_____do__lift_748__boxed_1391_ = lean_unbox(v_____do__lift_1378_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__0(v_____do__lift_748__boxed_1391_, v___y_1379_, v___y_1380_, v___y_1381_, v___y_1382_, v___y_1383_, v___y_1384_, v___y_1385_, v___y_1386_, v___y_1387_, v___y_1388_, v___y_1389_);
v_res_1392_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1392_, 0, _res.v0);
}
lean_dec(v___y_1389_);
lean_dec_ref(v___y_1388_);
lean_dec(v___y_1387_);
lean_dec_ref(v___y_1386_);
lean_dec(v___y_1385_);
lean_dec_ref(v___y_1384_);
lean_dec(v___y_1383_);
lean_dec_ref(v___y_1382_);
lean_dec(v___y_1381_);
lean_dec(v___y_1380_);
lean_dec_ref(v___y_1379_);
return v_res_1392_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__0(void){
_start:
{
uint8_t v___x_1393_; lean_object* v___x_1394_; 
v___x_1393_ = 0;
v___x_1394_ = l_Std_Tactic_BVDecide_BVLogicalExpr_const___override(v___x_1393_);
return v___x_1394_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; 
v___x_1395_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__0, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__0);
v___x_1396_ = lean_unsigned_to_nat(1u);
v___x_1397_ = lean_mk_empty_array_with_capacity(v___x_1396_);
v___x_1398_ = lean_array_push(v___x_1397_, v___x_1395_);
return v___x_1398_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__2(void){
_start:
{
lean_object* v___x_1399_; lean_object* v___x_1400_; 
v___x_1399_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__1);
v___x_1400_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_BvSolverM_push___boxed), 10, 1);
lean_closure_set(v___x_1400_, 0, v___x_1399_);
return v___x_1400_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1(lean_object* v_inst_1401_, lean_object* v_inst_1402_, lean_object* v_inst_1403_, lean_object* v_a_1404_, lean_object* v_inst_1405_, lean_object* v_a_1406_){
_start:
{
if (!lean_is_scalar(v_a_1406_))
{
lean_object* v_val_1409_; lean_object* v___x_1410_; 
v_val_1409_ = lean_ctor_get(v_a_1406_, 0);
lean_inc(v_val_1409_);
lean_dec_ref_known(v_a_1406_, 1);
v___x_1410_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized___redArg(v_inst_1401_, v_inst_1402_, v_inst_1405_, v_inst_1403_, v_val_1409_, v_a_1404_);
return v___x_1410_;
}
else
{
lean_object* v___x_1407_; lean_object* v___x_1408_; 
lean_dec(v_inst_1405_);
v___x_1407_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__2, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__2);
v___x_1408_ = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg(v_inst_1401_, v_inst_1402_, v_inst_1403_, v___x_1407_, v_a_1404_);
return v___x_1408_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___boxed(lean_object* v_inst_1411_, lean_object* v_inst_1412_, lean_object* v_inst_1413_, lean_object* v_a_1414_, lean_object* v_inst_1415_, lean_object* v_a_1416_){
_start:
{
lean_object* v_res_1417_; 
v_res_1417_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1(v_inst_1411_, v_inst_1412_, v_inst_1413_, v_a_1414_, v_inst_1415_, v_a_1416_);
lean_dec(v_a_1414_);
return v_res_1417_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg(lean_object* v_inst_1419_, lean_object* v_inst_1420_, lean_object* v_inst_1421_, lean_object* v_inst_1422_, lean_object* v_hyps_1423_, lean_object* v_a_1424_){
_start:
{
lean_object* v___x_1425_; lean_object* v_toApplicative_1426_; lean_object* v_toFunctor_1427_; lean_object* v_toSeq_1428_; lean_object* v_toSeqLeft_1429_; lean_object* v_toSeqRight_1430_; lean_object* v___f_1431_; lean_object* v___f_1432_; lean_object* v___f_1433_; lean_object* v___f_1434_; lean_object* v___x_1435_; lean_object* v___f_1436_; lean_object* v___f_1437_; lean_object* v___f_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v_toApplicative_1442_; lean_object* v___x_1444_; uint8_t v_isShared_1445_; uint8_t v_isSharedCheck_1483_; 
v___x_1425_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__1);
v_toApplicative_1426_ = lean_ctor_get(v___x_1425_, 0);
v_toFunctor_1427_ = lean_ctor_get(v_toApplicative_1426_, 0);
v_toSeq_1428_ = lean_ctor_get(v_toApplicative_1426_, 2);
v_toSeqLeft_1429_ = lean_ctor_get(v_toApplicative_1426_, 3);
v_toSeqRight_1430_ = lean_ctor_get(v_toApplicative_1426_, 4);
v___f_1431_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__2));
v___f_1432_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_1427_, 2);
v___f_1433_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1433_, 0, v_toFunctor_1427_);
v___f_1434_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1434_, 0, v_toFunctor_1427_);
v___x_1435_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1435_, 0, v___f_1433_);
lean_ctor_set(v___x_1435_, 1, v___f_1434_);
lean_inc(v_toSeqRight_1430_);
v___f_1436_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1436_, 0, v_toSeqRight_1430_);
lean_inc(v_toSeqLeft_1429_);
v___f_1437_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1437_, 0, v_toSeqLeft_1429_);
lean_inc(v_toSeq_1428_);
v___f_1438_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1438_, 0, v_toSeq_1428_);
v___x_1439_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1439_, 0, v___x_1435_);
lean_ctor_set(v___x_1439_, 1, v___f_1431_);
lean_ctor_set(v___x_1439_, 2, v___f_1438_);
lean_ctor_set(v___x_1439_, 3, v___f_1437_);
lean_ctor_set(v___x_1439_, 4, v___f_1436_);
v___x_1440_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1440_, 0, v___x_1439_);
lean_ctor_set(v___x_1440_, 1, v___f_1432_);
v___x_1441_ = l_StateRefT_x27_instMonad___redArg(v___x_1440_);
v_toApplicative_1442_ = lean_ctor_get(v___x_1441_, 0);
v_isSharedCheck_1483_ = !lean_is_exclusive(v___x_1441_);
if (v_isSharedCheck_1483_ == 0)
{
lean_object* v_unused_1484_; 
v_unused_1484_ = lean_ctor_get(v___x_1441_, 1);
lean_dec(v_unused_1484_);
v___x_1444_ = v___x_1441_;
v_isShared_1445_ = v_isSharedCheck_1483_;
goto v_resetjp_1443_;
}
else
{
lean_inc(v_toApplicative_1442_);
lean_dec(v___x_1441_);
v___x_1444_ = lean_box(0);
v_isShared_1445_ = v_isSharedCheck_1483_;
goto v_resetjp_1443_;
}
v_resetjp_1443_:
{
lean_object* v_toFunctor_1446_; lean_object* v_toSeq_1447_; lean_object* v_toSeqLeft_1448_; lean_object* v_toSeqRight_1449_; lean_object* v___x_1451_; uint8_t v_isShared_1452_; uint8_t v_isSharedCheck_1481_; 
v_toFunctor_1446_ = lean_ctor_get(v_toApplicative_1442_, 0);
v_toSeq_1447_ = lean_ctor_get(v_toApplicative_1442_, 2);
v_toSeqLeft_1448_ = lean_ctor_get(v_toApplicative_1442_, 3);
v_toSeqRight_1449_ = lean_ctor_get(v_toApplicative_1442_, 4);
v_isSharedCheck_1481_ = !lean_is_exclusive(v_toApplicative_1442_);
if (v_isSharedCheck_1481_ == 0)
{
lean_object* v_unused_1482_; 
v_unused_1482_ = lean_ctor_get(v_toApplicative_1442_, 1);
lean_dec(v_unused_1482_);
v___x_1451_ = v_toApplicative_1442_;
v_isShared_1452_ = v_isSharedCheck_1481_;
goto v_resetjp_1450_;
}
else
{
lean_inc(v_toSeqRight_1449_);
lean_inc(v_toSeqLeft_1448_);
lean_inc(v_toSeq_1447_);
lean_inc(v_toFunctor_1446_);
lean_dec(v_toApplicative_1442_);
v___x_1451_ = lean_box(0);
v_isShared_1452_ = v_isSharedCheck_1481_;
goto v_resetjp_1450_;
}
v_resetjp_1450_:
{
lean_object* v___f_1453_; lean_object* v___f_1454_; lean_object* v___f_1455_; lean_object* v___f_1456_; lean_object* v___x_1457_; lean_object* v___f_1458_; lean_object* v___f_1459_; lean_object* v___f_1460_; lean_object* v___x_1462_; 
v___f_1453_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__4));
v___f_1454_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__5));
lean_inc_ref(v_toFunctor_1446_);
v___f_1455_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1455_, 0, v_toFunctor_1446_);
v___f_1456_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1456_, 0, v_toFunctor_1446_);
v___x_1457_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1457_, 0, v___f_1455_);
lean_ctor_set(v___x_1457_, 1, v___f_1456_);
v___f_1458_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1458_, 0, v_toSeqRight_1449_);
v___f_1459_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1459_, 0, v_toSeqLeft_1448_);
v___f_1460_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1460_, 0, v_toSeq_1447_);
if (v_isShared_1452_ == 0)
{
lean_ctor_set(v___x_1451_, 4, v___f_1458_);
lean_ctor_set(v___x_1451_, 3, v___f_1459_);
lean_ctor_set(v___x_1451_, 2, v___f_1460_);
lean_ctor_set(v___x_1451_, 1, v___f_1453_);
lean_ctor_set(v___x_1451_, 0, v___x_1457_);
v___x_1462_ = v___x_1451_;
goto v_reusejp_1461_;
}
else
{
lean_object* v_reuseFailAlloc_1480_; 
v_reuseFailAlloc_1480_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1480_, 0, v___x_1457_);
lean_ctor_set(v_reuseFailAlloc_1480_, 1, v___f_1453_);
lean_ctor_set(v_reuseFailAlloc_1480_, 2, v___f_1460_);
lean_ctor_set(v_reuseFailAlloc_1480_, 3, v___f_1459_);
lean_ctor_set(v_reuseFailAlloc_1480_, 4, v___f_1458_);
v___x_1462_ = v_reuseFailAlloc_1480_;
goto v_reusejp_1461_;
}
v_reusejp_1461_:
{
lean_object* v___x_1464_; 
if (v_isShared_1445_ == 0)
{
lean_ctor_set(v___x_1444_, 1, v___f_1454_);
lean_ctor_set(v___x_1444_, 0, v___x_1462_);
v___x_1464_ = v___x_1444_;
goto v_reusejp_1463_;
}
else
{
lean_object* v_reuseFailAlloc_1479_; 
v_reuseFailAlloc_1479_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1479_, 0, v___x_1462_);
lean_ctor_set(v_reuseFailAlloc_1479_, 1, v___f_1454_);
v___x_1464_ = v_reuseFailAlloc_1479_;
goto v_reusejp_1463_;
}
v_reusejp_1463_:
{
lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v_toBind_1471_; lean_object* v___f_1472_; lean_object* v___f_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; 
v___x_1465_ = l_StateRefT_x27_instMonad___redArg(v___x_1464_);
v___x_1466_ = l_ReaderT_instMonad___redArg(v___x_1465_);
v___x_1467_ = l_StateRefT_x27_instMonad___redArg(v___x_1466_);
v___x_1468_ = l_ReaderT_instMonad___redArg(v___x_1467_);
v___x_1469_ = l_ReaderT_instMonad___redArg(v___x_1468_);
v___x_1470_ = l_StateRefT_x27_instMonad___redArg(v___x_1469_);
v_toBind_1471_ = lean_ctor_get(v_inst_1419_, 1);
lean_inc(v_toBind_1471_);
v___f_1472_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___closed__0));
lean_inc(v_inst_1421_);
lean_inc(v_a_1424_);
lean_inc(v_inst_1422_);
lean_inc_ref(v_inst_1419_);
v___f_1473_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___boxed), 6, 5);
lean_closure_set(v___f_1473_, 0, v_inst_1419_);
lean_closure_set(v___f_1473_, 1, v_inst_1420_);
lean_closure_set(v___f_1473_, 2, v_inst_1422_);
lean_closure_set(v___f_1473_, 3, v_a_1424_);
lean_closure_set(v___f_1473_, 4, v_inst_1421_);
v___x_1474_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1474_, 0, v_hyps_1423_);
v___x_1475_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___boxed), 13, 1);
lean_closure_set(v___x_1475_, 0, v___x_1474_);
v___x_1476_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_1476_, 0, lean_box(0));
lean_closure_set(v___x_1476_, 1, lean_box(0));
lean_closure_set(v___x_1476_, 2, v___x_1470_);
lean_closure_set(v___x_1476_, 3, lean_box(0));
lean_closure_set(v___x_1476_, 4, lean_box(0));
lean_closure_set(v___x_1476_, 5, v___x_1475_);
lean_closure_set(v___x_1476_, 6, v___f_1472_);
v___x_1477_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg(v_inst_1419_, v_inst_1421_, v_inst_1422_, v___x_1476_, v_a_1424_);
v___x_1478_ = lean_apply_4(v_toBind_1471_, lean_box(0), lean_box(0), v___x_1477_, v___f_1473_);
return v___x_1478_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___boxed(lean_object* v_inst_1485_, lean_object* v_inst_1486_, lean_object* v_inst_1487_, lean_object* v_inst_1488_, lean_object* v_hyps_1489_, lean_object* v_a_1490_){
_start:
{
lean_object* v_res_1491_; 
v_res_1491_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg(v_inst_1485_, v_inst_1486_, v_inst_1487_, v_inst_1488_, v_hyps_1489_, v_a_1490_);
lean_dec(v_a_1490_);
return v_res_1491_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push(lean_object* v_00_u03c3_1492_, lean_object* v_m_1493_, lean_object* v_inst_1494_, lean_object* v_inst_1495_, lean_object* v_inst_1496_, lean_object* v_inst_1497_, lean_object* v_inst_1498_, lean_object* v_hyps_1499_, lean_object* v_a_1500_){
_start:
{
lean_object* v___x_1501_; 
v___x_1501_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg(v_inst_1495_, v_inst_1496_, v_inst_1497_, v_inst_1498_, v_hyps_1499_, v_a_1500_);
return v___x_1501_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___boxed(lean_object* v_00_u03c3_1502_, lean_object* v_m_1503_, lean_object* v_inst_1504_, lean_object* v_inst_1505_, lean_object* v_inst_1506_, lean_object* v_inst_1507_, lean_object* v_inst_1508_, lean_object* v_hyps_1509_, lean_object* v_a_1510_){
_start:
{
lean_object* v_res_1511_; 
v_res_1511_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push(v_00_u03c3_1502_, v_m_1503_, v_inst_1504_, v_inst_1505_, v_inst_1506_, v_inst_1507_, v_inst_1508_, v_hyps_1509_, v_a_1510_);
lean_dec(v_a_1510_);
return v_res_1511_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pop___redArg(lean_object* v_inst_1513_, lean_object* v_inst_1514_, lean_object* v_inst_1515_, lean_object* v_a_1516_){
_start:
{
lean_object* v___x_1517_; lean_object* v___x_1518_; 
v___x_1517_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pop___redArg___closed__0));
v___x_1518_ = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg(v_inst_1513_, v_inst_1514_, v_inst_1515_, v___x_1517_, v_a_1516_);
return v___x_1518_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pop___redArg___boxed(lean_object* v_inst_1519_, lean_object* v_inst_1520_, lean_object* v_inst_1521_, lean_object* v_a_1522_){
_start:
{
lean_object* v_res_1523_; 
v_res_1523_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pop___redArg(v_inst_1519_, v_inst_1520_, v_inst_1521_, v_a_1522_);
lean_dec(v_a_1522_);
return v_res_1523_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pop(lean_object* v_00_u03c3_1524_, lean_object* v_m_1525_, lean_object* v_inst_1526_, lean_object* v_inst_1527_, lean_object* v_inst_1528_, lean_object* v_inst_1529_, lean_object* v_a_1530_){
_start:
{
lean_object* v___x_1531_; 
v___x_1531_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pop___redArg(v_inst_1527_, v_inst_1528_, v_inst_1529_, v_a_1530_);
return v___x_1531_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pop___boxed(lean_object* v_00_u03c3_1532_, lean_object* v_m_1533_, lean_object* v_inst_1534_, lean_object* v_inst_1535_, lean_object* v_inst_1536_, lean_object* v_inst_1537_, lean_object* v_a_1538_){
_start:
{
lean_object* v_res_1539_; 
v_res_1539_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pop(v_00_u03c3_1532_, v_m_1533_, v_inst_1534_, v_inst_1535_, v_inst_1536_, v_inst_1537_, v_a_1538_);
lean_dec(v_a_1538_);
return v_res_1539_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__0(lean_object* v_toApplicative_1540_, lean_object* v_a_1541_){
_start:
{
lean_object* v_toPure_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; 
v_toPure_1542_ = lean_ctor_get(v_toApplicative_1540_, 1);
lean_inc(v_toPure_1542_);
lean_dec_ref(v_toApplicative_1540_);
v___x_1543_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1543_, 0, v_a_1541_);
v___x_1544_ = lean_apply_2(v_toPure_1542_, lean_box(0), v___x_1543_);
return v___x_1544_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__1(lean_object* v_a_1545_, lean_object* v_a_1546_, lean_object* v_inst_1547_, lean_object* v_inst_1548_, lean_object* v_inst_1549_, lean_object* v_a_1550_, lean_object* v_toBind_1551_, lean_object* v___f_1552_, lean_object* v_a_1553_){
_start:
{
lean_object* v_bvSolver_1554_; lean_object* v_bitvecState_1555_; lean_object* v_aig_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; 
v_bvSolver_1554_ = lean_ctor_get(v_a_1553_, 2);
lean_inc_ref(v_bvSolver_1554_);
lean_dec_ref(v_a_1553_);
v_bitvecState_1555_ = lean_ctor_get(v_bvSolver_1554_, 0);
lean_inc_ref(v_bitvecState_1555_);
lean_dec_ref(v_bvSolver_1554_);
v_aig_1556_ = lean_ctor_get(v_bitvecState_1555_, 0);
lean_inc_ref(v_aig_1556_);
lean_dec_ref(v_bitvecState_1555_);
v___x_1557_ = l_Lean_Meta_Tactic_BVDecide_reconstructCounterExample(v_aig_1556_, v_a_1545_, v_a_1546_);
v___x_1558_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray___boxed), 13, 1);
lean_closure_set(v___x_1558_, 0, v___x_1557_);
v___x_1559_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg(v_inst_1547_, v_inst_1548_, v_inst_1549_, v___x_1558_, v_a_1550_);
v___x_1560_ = lean_apply_4(v_toBind_1551_, lean_box(0), lean_box(0), v___x_1559_, v___f_1552_);
return v___x_1560_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__1___boxed(lean_object* v_a_1561_, lean_object* v_a_1562_, lean_object* v_inst_1563_, lean_object* v_inst_1564_, lean_object* v_inst_1565_, lean_object* v_a_1566_, lean_object* v_toBind_1567_, lean_object* v___f_1568_, lean_object* v_a_1569_){
_start:
{
lean_object* v_res_1570_; 
v_res_1570_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__1(v_a_1561_, v_a_1562_, v_inst_1563_, v_inst_1564_, v_inst_1565_, v_a_1566_, v_toBind_1567_, v___f_1568_, v_a_1569_);
lean_dec(v_a_1566_);
lean_dec_ref(v_a_1562_);
lean_dec_ref(v_a_1561_);
return v_res_1570_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__2(lean_object* v_a_1571_, lean_object* v_inst_1572_, lean_object* v_inst_1573_, lean_object* v_inst_1574_, lean_object* v_a_1575_, lean_object* v_toBind_1576_, lean_object* v___f_1577_, lean_object* v_a_1578_){
_start:
{
lean_object* v___f_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; 
lean_inc(v_toBind_1576_);
lean_inc_n(v_a_1575_, 2);
lean_inc(v_inst_1574_);
v___f_1579_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__1___boxed), 9, 8);
lean_closure_set(v___f_1579_, 0, v_a_1571_);
lean_closure_set(v___f_1579_, 1, v_a_1578_);
lean_closure_set(v___f_1579_, 2, v_inst_1572_);
lean_closure_set(v___f_1579_, 3, v_inst_1573_);
lean_closure_set(v___f_1579_, 4, v_inst_1574_);
lean_closure_set(v___f_1579_, 5, v_a_1575_);
lean_closure_set(v___f_1579_, 6, v_toBind_1576_);
lean_closure_set(v___f_1579_, 7, v___f_1577_);
v___x_1580_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1580_, 0, lean_box(0));
lean_closure_set(v___x_1580_, 1, lean_box(0));
lean_closure_set(v___x_1580_, 2, v_a_1575_);
v___x_1581_ = lean_apply_2(v_inst_1574_, lean_box(0), v___x_1580_);
v___x_1582_ = lean_apply_4(v_toBind_1576_, lean_box(0), lean_box(0), v___x_1581_, v___f_1579_);
return v___x_1582_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__2___boxed(lean_object* v_a_1583_, lean_object* v_inst_1584_, lean_object* v_inst_1585_, lean_object* v_inst_1586_, lean_object* v_a_1587_, lean_object* v_toBind_1588_, lean_object* v___f_1589_, lean_object* v_a_1590_){
_start:
{
lean_object* v_res_1591_; 
v_res_1591_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__2(v_a_1583_, v_inst_1584_, v_inst_1585_, v_inst_1586_, v_a_1587_, v_toBind_1588_, v___f_1589_, v_a_1590_);
lean_dec(v_a_1587_);
return v_res_1591_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__3(lean_object* v_inst_1595_, lean_object* v_inst_1596_, lean_object* v_inst_1597_, lean_object* v_a_1598_, lean_object* v_toBind_1599_, lean_object* v___f_1600_, lean_object* v_toApplicative_1601_, lean_object* v_a_1602_){
_start:
{
if (lean_ptr_tag(v_a_1602_) == 0)
{
lean_object* v_a_1603_; lean_object* v___f_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; 
lean_dec_ref(v_toApplicative_1601_);
v_a_1603_ = lean_ctor_get(v_a_1602_, 0);
lean_inc(v_a_1603_);
lean_dec_ref_known(v_a_1602_, 1);
lean_inc(v_toBind_1599_);
lean_inc(v_a_1598_);
lean_inc(v_inst_1597_);
lean_inc(v_inst_1596_);
lean_inc_ref(v_inst_1595_);
v___f_1604_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__2___boxed), 8, 7);
lean_closure_set(v___f_1604_, 0, v_a_1603_);
lean_closure_set(v___f_1604_, 1, v_inst_1595_);
lean_closure_set(v___f_1604_, 2, v_inst_1596_);
lean_closure_set(v___f_1604_, 3, v_inst_1597_);
lean_closure_set(v___f_1604_, 4, v_a_1598_);
lean_closure_set(v___f_1604_, 5, v_toBind_1599_);
lean_closure_set(v___f_1604_, 6, v___f_1600_);
v___x_1605_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__3___closed__0));
v___x_1606_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg(v_inst_1595_, v_inst_1596_, v_inst_1597_, v___x_1605_, v_a_1598_);
v___x_1607_ = lean_apply_4(v_toBind_1599_, lean_box(0), lean_box(0), v___x_1606_, v___f_1604_);
return v___x_1607_;
}
else
{
lean_object* v_toPure_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; 
lean_dec_ref_known(v_a_1602_, 1);
lean_dec(v___f_1600_);
lean_dec(v_toBind_1599_);
lean_dec(v_inst_1597_);
lean_dec(v_inst_1596_);
lean_dec_ref(v_inst_1595_);
v_toPure_1608_ = lean_ctor_get(v_toApplicative_1601_, 1);
lean_inc(v_toPure_1608_);
lean_dec_ref(v_toApplicative_1601_);
v___x_1609_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__3___closed__1));
v___x_1610_ = lean_apply_2(v_toPure_1608_, lean_box(0), v___x_1609_);
return v___x_1610_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__3___boxed(lean_object* v_inst_1611_, lean_object* v_inst_1612_, lean_object* v_inst_1613_, lean_object* v_a_1614_, lean_object* v_toBind_1615_, lean_object* v___f_1616_, lean_object* v_toApplicative_1617_, lean_object* v_a_1618_){
_start:
{
lean_object* v_res_1619_; 
v_res_1619_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__3(v_inst_1611_, v_inst_1612_, v_inst_1613_, v_a_1614_, v_toBind_1615_, v___f_1616_, v_toApplicative_1617_, v_a_1618_);
lean_dec(v_a_1614_);
return v_res_1619_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg(lean_object* v_inst_1621_, lean_object* v_inst_1622_, lean_object* v_inst_1623_, lean_object* v_inst_1624_, lean_object* v_a_1625_){
_start:
{
lean_object* v_toApplicative_1626_; lean_object* v_toBind_1627_; lean_object* v___f_1628_; lean_object* v___f_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; 
v_toApplicative_1626_ = lean_ctor_get(v_inst_1621_, 0);
v_toBind_1627_ = lean_ctor_get(v_inst_1621_, 1);
lean_inc_n(v_toBind_1627_, 2);
lean_inc_ref_n(v_toApplicative_1626_, 2);
v___f_1628_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1628_, 0, v_toApplicative_1626_);
lean_inc(v_a_1625_);
lean_inc(v_inst_1624_);
lean_inc_ref(v_inst_1621_);
v___f_1629_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__3___boxed), 8, 7);
lean_closure_set(v___f_1629_, 0, v_inst_1621_);
lean_closure_set(v___f_1629_, 1, v_inst_1623_);
lean_closure_set(v___f_1629_, 2, v_inst_1624_);
lean_closure_set(v___f_1629_, 3, v_a_1625_);
lean_closure_set(v___f_1629_, 4, v_toBind_1627_);
lean_closure_set(v___f_1629_, 5, v___f_1628_);
lean_closure_set(v___f_1629_, 6, v_toApplicative_1626_);
v___x_1630_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___closed__0));
v___x_1631_ = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg(v_inst_1621_, v_inst_1622_, v_inst_1624_, v___x_1630_, v_a_1625_);
v___x_1632_ = lean_apply_4(v_toBind_1627_, lean_box(0), lean_box(0), v___x_1631_, v___f_1629_);
return v___x_1632_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___boxed(lean_object* v_inst_1633_, lean_object* v_inst_1634_, lean_object* v_inst_1635_, lean_object* v_inst_1636_, lean_object* v_a_1637_){
_start:
{
lean_object* v_res_1638_; 
v_res_1638_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg(v_inst_1633_, v_inst_1634_, v_inst_1635_, v_inst_1636_, v_a_1637_);
lean_dec(v_a_1637_);
return v_res_1638_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check(lean_object* v_00_u03c3_1639_, lean_object* v_m_1640_, lean_object* v_inst_1641_, lean_object* v_inst_1642_, lean_object* v_inst_1643_, lean_object* v_inst_1644_, lean_object* v_inst_1645_, lean_object* v_a_1646_){
_start:
{
lean_object* v___x_1647_; 
v___x_1647_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg(v_inst_1642_, v_inst_1643_, v_inst_1644_, v_inst_1645_, v_a_1646_);
return v___x_1647_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___boxed(lean_object* v_00_u03c3_1648_, lean_object* v_m_1649_, lean_object* v_inst_1650_, lean_object* v_inst_1651_, lean_object* v_inst_1652_, lean_object* v_inst_1653_, lean_object* v_inst_1654_, lean_object* v_a_1655_){
_start:
{
lean_object* v_res_1656_; 
v_res_1656_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check(v_00_u03c3_1648_, v_m_1649_, v_inst_1650_, v_inst_1651_, v_inst_1652_, v_inst_1653_, v_inst_1654_, v_a_1655_);
lean_dec(v_a_1655_);
return v_res_1656_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState___redArg___lam__0(lean_object* v_toPure_1657_, lean_object* v_a_1658_){
_start:
{
lean_object* v_reifyState_1659_; lean_object* v___x_1660_; 
v_reifyState_1659_ = lean_ctor_get(v_a_1658_, 0);
lean_inc_ref(v_reifyState_1659_);
lean_dec_ref(v_a_1658_);
v___x_1660_ = lean_apply_2(v_toPure_1657_, lean_box(0), v_reifyState_1659_);
return v___x_1660_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState___redArg___lam__1(lean_object* v_a_1661_, lean_object* v_inst_1662_, lean_object* v_toBind_1663_, lean_object* v___f_1664_, lean_object* v_a_1665_){
_start:
{
lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; 
lean_inc(v_a_1661_);
v___x_1666_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1666_, 0, lean_box(0));
lean_closure_set(v___x_1666_, 1, lean_box(0));
lean_closure_set(v___x_1666_, 2, v_a_1661_);
v___x_1667_ = lean_apply_2(v_inst_1662_, lean_box(0), v___x_1666_);
v___x_1668_ = lean_apply_4(v_toBind_1663_, lean_box(0), lean_box(0), v___x_1667_, v___f_1664_);
return v___x_1668_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState___redArg___lam__1___boxed(lean_object* v_a_1669_, lean_object* v_inst_1670_, lean_object* v_toBind_1671_, lean_object* v___f_1672_, lean_object* v_a_1673_){
_start:
{
lean_object* v_res_1674_; 
v_res_1674_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState___redArg___lam__1(v_a_1669_, v_inst_1670_, v_toBind_1671_, v___f_1672_, v_a_1673_);
lean_dec(v_a_1669_);
return v_res_1674_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState___redArg(lean_object* v_inst_1675_, lean_object* v_inst_1676_, lean_object* v_inst_1677_, lean_object* v_a_1678_){
_start:
{
lean_object* v_toApplicative_1679_; lean_object* v_toFunctor_1680_; lean_object* v_toBind_1681_; lean_object* v_toPure_1682_; lean_object* v_mapConst_1683_; lean_object* v___f_1684_; lean_object* v___f_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; 
v_toApplicative_1679_ = lean_ctor_get(v_inst_1675_, 0);
v_toFunctor_1680_ = lean_ctor_get(v_toApplicative_1679_, 0);
v_toBind_1681_ = lean_ctor_get(v_inst_1675_, 1);
lean_inc_n(v_toBind_1681_, 2);
v_toPure_1682_ = lean_ctor_get(v_toApplicative_1679_, 1);
v_mapConst_1683_ = lean_ctor_get(v_toFunctor_1680_, 1);
lean_inc(v_mapConst_1683_);
lean_inc(v_toPure_1682_);
v___f_1684_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1684_, 0, v_toPure_1682_);
lean_inc(v_inst_1677_);
lean_inc(v_a_1678_);
v___f_1685_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_1685_, 0, v_a_1678_);
lean_closure_set(v___f_1685_, 1, v_inst_1677_);
lean_closure_set(v___f_1685_, 2, v_toBind_1681_);
lean_closure_set(v___f_1685_, 3, v___f_1684_);
v___x_1686_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__3___closed__0));
v___x_1687_ = lean_box(0);
v___x_1688_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg(v_inst_1675_, v_inst_1676_, v_inst_1677_, v___x_1686_, v_a_1678_);
v___x_1689_ = lean_apply_4(v_mapConst_1683_, lean_box(0), lean_box(0), v___x_1687_, v___x_1688_);
v___x_1690_ = lean_apply_4(v_toBind_1681_, lean_box(0), lean_box(0), v___x_1689_, v___f_1685_);
return v___x_1690_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState___redArg___boxed(lean_object* v_inst_1691_, lean_object* v_inst_1692_, lean_object* v_inst_1693_, lean_object* v_a_1694_){
_start:
{
lean_object* v_res_1695_; 
v_res_1695_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState___redArg(v_inst_1691_, v_inst_1692_, v_inst_1693_, v_a_1694_);
lean_dec(v_a_1694_);
return v_res_1695_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState(lean_object* v_00_u03c3_1696_, lean_object* v_m_1697_, lean_object* v_inst_1698_, lean_object* v_inst_1699_, lean_object* v_inst_1700_, lean_object* v_inst_1701_, lean_object* v_a_1702_){
_start:
{
lean_object* v___x_1703_; 
v___x_1703_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState___redArg(v_inst_1699_, v_inst_1700_, v_inst_1701_, v_a_1702_);
return v___x_1703_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState___boxed(lean_object* v_00_u03c3_1704_, lean_object* v_m_1705_, lean_object* v_inst_1706_, lean_object* v_inst_1707_, lean_object* v_inst_1708_, lean_object* v_inst_1709_, lean_object* v_a_1710_){
_start:
{
lean_object* v_res_1711_; 
v_res_1711_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState(v_00_u03c3_1704_, v_m_1705_, v_inst_1706_, v_inst_1707_, v_inst_1708_, v_inst_1709_, v_a_1710_);
lean_dec(v_a_1710_);
return v_res_1711_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg___lam__0(lean_object* v_a_1712_, lean_object* v_toPure_1713_, lean_object* v_s_1714_){
_start:
{
lean_object* v___x_1715_; lean_object* v___x_1716_; 
v___x_1715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1715_, 0, v_a_1712_);
lean_ctor_set(v___x_1715_, 1, v_s_1714_);
v___x_1716_ = lean_apply_2(v_toPure_1713_, lean_box(0), v___x_1715_);
return v___x_1716_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg___lam__1(lean_object* v_toPure_1717_, lean_object* v_ref_1718_, lean_object* v_inst_1719_, lean_object* v_toBind_1720_, lean_object* v_a_1721_){
_start:
{
lean_object* v___f_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; 
v___f_1722_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1722_, 0, v_a_1721_);
lean_closure_set(v___f_1722_, 1, v_toPure_1717_);
v___x_1723_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1723_, 0, lean_box(0));
lean_closure_set(v___x_1723_, 1, lean_box(0));
lean_closure_set(v___x_1723_, 2, v_ref_1718_);
v___x_1724_ = lean_apply_2(v_inst_1719_, lean_box(0), v___x_1723_);
v___x_1725_ = lean_apply_4(v_toBind_1720_, lean_box(0), lean_box(0), v___x_1724_, v___f_1722_);
return v___x_1725_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg___lam__2(lean_object* v_toPure_1726_, lean_object* v_inst_1727_, lean_object* v_toBind_1728_, lean_object* v_x_1729_, lean_object* v_ref_1730_){
_start:
{
lean_object* v___f_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; 
lean_inc(v_toBind_1728_);
lean_inc(v_ref_1730_);
v___f_1731_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg___lam__1), 5, 4);
lean_closure_set(v___f_1731_, 0, v_toPure_1726_);
lean_closure_set(v___f_1731_, 1, v_ref_1730_);
lean_closure_set(v___f_1731_, 2, v_inst_1727_);
lean_closure_set(v___f_1731_, 3, v_toBind_1728_);
v___x_1732_ = lean_apply_1(v_x_1729_, v_ref_1730_);
v___x_1733_ = lean_apply_4(v_toBind_1728_, lean_box(0), lean_box(0), v___x_1732_, v___f_1731_);
return v___x_1733_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg___lam__3(lean_object* v_toPure_1734_, lean_object* v_____x_1735_){
_start:
{
lean_object* v_fst_1736_; lean_object* v___x_1737_; 
v_fst_1736_ = lean_ctor_get(v_____x_1735_, 0);
lean_inc(v_fst_1736_);
lean_dec_ref(v_____x_1735_);
v___x_1737_ = lean_apply_2(v_toPure_1734_, lean_box(0), v_fst_1736_);
return v___x_1737_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg___lam__4(lean_object* v_toApplicative_1738_, lean_object* v_inst_1739_, lean_object* v_toBind_1740_, lean_object* v_x_1741_, lean_object* v_solver_1742_){
_start:
{
lean_object* v_toPure_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___f_1746_; lean_object* v___f_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; 
v_toPure_1743_ = lean_ctor_get(v_toApplicative_1738_, 1);
lean_inc_n(v_toPure_1743_, 2);
lean_dec_ref(v_toApplicative_1738_);
v___x_1744_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_1744_, 0, lean_box(0));
lean_closure_set(v___x_1744_, 1, lean_box(0));
lean_closure_set(v___x_1744_, 2, v_solver_1742_);
lean_inc(v_inst_1739_);
v___x_1745_ = lean_apply_2(v_inst_1739_, lean_box(0), v___x_1744_);
lean_inc_n(v_toBind_1740_, 2);
v___f_1746_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg___lam__2), 5, 4);
lean_closure_set(v___f_1746_, 0, v_toPure_1743_);
lean_closure_set(v___f_1746_, 1, v_inst_1739_);
lean_closure_set(v___f_1746_, 2, v_toBind_1740_);
lean_closure_set(v___f_1746_, 3, v_x_1741_);
v___f_1747_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg___lam__3), 2, 1);
lean_closure_set(v___f_1747_, 0, v_toPure_1743_);
v___x_1748_ = lean_apply_4(v_toBind_1740_, lean_box(0), lean_box(0), v___x_1745_, v___f_1746_);
v___x_1749_ = lean_apply_4(v_toBind_1740_, lean_box(0), lean_box(0), v___x_1748_, v___f_1747_);
return v___x_1749_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg(lean_object* v_inst_1750_, lean_object* v_inst_1751_, lean_object* v_inst_1752_, lean_object* v_ctx_1753_, lean_object* v_mvar_1754_, lean_object* v_x_1755_, lean_object* v_reifyState_1756_, uint8_t v_trackFunAtoms_1757_){
_start:
{
lean_object* v_toApplicative_1758_; lean_object* v_toBind_1759_; lean_object* v___f_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; lean_object* v___x_1764_; 
v_toApplicative_1758_ = lean_ctor_get(v_inst_1750_, 0);
lean_inc_ref(v_toApplicative_1758_);
v_toBind_1759_ = lean_ctor_get(v_inst_1750_, 1);
lean_inc_n(v_toBind_1759_, 2);
lean_dec_ref(v_inst_1750_);
v___f_1760_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg___lam__4), 5, 4);
lean_closure_set(v___f_1760_, 0, v_toApplicative_1758_);
lean_closure_set(v___f_1760_, 1, v_inst_1752_);
lean_closure_set(v___f_1760_, 2, v_toBind_1759_);
lean_closure_set(v___f_1760_, 3, v_x_1755_);
v___x_1761_ = lean_box(v_trackFunAtoms_1757_);
v___x_1762_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___boxed), 11, 4);
lean_closure_set(v___x_1762_, 0, v_ctx_1753_);
lean_closure_set(v___x_1762_, 1, v_mvar_1754_);
lean_closure_set(v___x_1762_, 2, v_reifyState_1756_);
lean_closure_set(v___x_1762_, 3, v___x_1761_);
v___x_1763_ = lean_apply_2(v_inst_1751_, lean_box(0), v___x_1762_);
v___x_1764_ = lean_apply_4(v_toBind_1759_, lean_box(0), lean_box(0), v___x_1763_, v___f_1760_);
return v___x_1764_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg___boxed(lean_object* v_inst_1765_, lean_object* v_inst_1766_, lean_object* v_inst_1767_, lean_object* v_ctx_1768_, lean_object* v_mvar_1769_, lean_object* v_x_1770_, lean_object* v_reifyState_1771_, lean_object* v_trackFunAtoms_1772_){
_start:
{
uint8_t v_trackFunAtoms_boxed_1773_; lean_object* v_res_1774_; 
v_trackFunAtoms_boxed_1773_ = lean_unbox(v_trackFunAtoms_1772_);
v_res_1774_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg(v_inst_1765_, v_inst_1766_, v_inst_1767_, v_ctx_1768_, v_mvar_1769_, v_x_1770_, v_reifyState_1771_, v_trackFunAtoms_boxed_1773_);
return v_res_1774_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run(lean_object* v_00_u03c3_1775_, lean_object* v_m_1776_, lean_object* v_inst_1777_, lean_object* v_inst_1778_, lean_object* v_inst_1779_, lean_object* v_inst_1780_, lean_object* v_00_u03b1_1781_, lean_object* v_ctx_1782_, lean_object* v_mvar_1783_, lean_object* v_x_1784_, lean_object* v_reifyState_1785_, uint8_t v_trackFunAtoms_1786_){
_start:
{
lean_object* v___x_1787_; 
v___x_1787_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg(v_inst_1778_, v_inst_1779_, v_inst_1780_, v_ctx_1782_, v_mvar_1783_, v_x_1784_, v_reifyState_1785_, v_trackFunAtoms_1786_);
return v___x_1787_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___boxed(lean_object* v_00_u03c3_1788_, lean_object* v_m_1789_, lean_object* v_inst_1790_, lean_object* v_inst_1791_, lean_object* v_inst_1792_, lean_object* v_inst_1793_, lean_object* v_00_u03b1_1794_, lean_object* v_ctx_1795_, lean_object* v_mvar_1796_, lean_object* v_x_1797_, lean_object* v_reifyState_1798_, lean_object* v_trackFunAtoms_1799_){
_start:
{
uint8_t v_trackFunAtoms_boxed_1800_; lean_object* v_res_1801_; 
v_trackFunAtoms_boxed_1800_ = lean_unbox(v_trackFunAtoms_1799_);
v_res_1801_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run(v_00_u03c3_1788_, v_m_1789_, v_inst_1790_, v_inst_1791_, v_inst_1792_, v_inst_1793_, v_00_u03b1_1794_, v_ctx_1795_, v_mvar_1796_, v_x_1797_, v_reifyState_1798_, v_trackFunAtoms_boxed_1800_);
return v_res_1801_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_BitVec(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_External(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_BitVec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_External(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0 = _init_l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0();
lean_mark_persistent(l_Std_Internal_Sat_AIG_empty___at___00Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new_spec__0);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_BitVec(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_External(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_BitVec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Normalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_External(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver(builtin);
}
#ifdef __cplusplus
}
#endif
