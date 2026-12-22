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
lean_object* l_Lean_Meta_mkFreshExprMVar(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_SatAtBVLogical_of(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__4(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg(lean_object* v_ctx_52_, lean_object* v_mvar_53_, lean_object* v_reifyState_54_, uint8_t v_trackFunAtoms_55_){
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
lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; 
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
v___x_99_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_99_, 0, v___x_98_);
return v___x_99_;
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
v_res_110_ = l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg(v_ctx_104_, v_mvar_105_, v_reifyState_106_, v_trackFunAtoms_boxed_109_);
return v_res_110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new(lean_object* v_ctx_111_, lean_object* v_mvar_112_, lean_object* v_reifyState_113_, uint8_t v_trackFunAtoms_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_, lean_object* v_a_120_){
_start:
{
lean_object* v___x_122_; 
v___x_122_ = l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg(v_ctx_111_, v_mvar_112_, v_reifyState_113_, v_trackFunAtoms_114_);
return v___x_122_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___boxed(lean_object* v_ctx_123_, lean_object* v_mvar_124_, lean_object* v_reifyState_125_, lean_object* v_trackFunAtoms_126_, lean_object* v_a_127_, lean_object* v_a_128_, lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_, lean_object* v_a_132_, lean_object* v_a_133_){
_start:
{
uint8_t v_trackFunAtoms_boxed_134_; lean_object* v_res_135_; 
v_trackFunAtoms_boxed_134_ = lean_unbox(v_trackFunAtoms_126_);
v_res_135_ = l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new(v_ctx_123_, v_mvar_124_, v_reifyState_125_, v_trackFunAtoms_boxed_134_, v_a_127_, v_a_128_, v_a_129_, v_a_130_, v_a_131_, v_a_132_);
lean_dec(v_a_132_);
lean_dec_ref(v_a_131_);
lean_dec(v_a_130_);
lean_dec_ref(v_a_129_);
lean_dec(v_a_128_);
lean_dec_ref(v_a_127_);
return v_res_135_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__0(lean_object* v_snd_136_, lean_object* v_s_137_){
_start:
{
lean_object* v_reifyState_138_; lean_object* v_preProcessState_139_; lean_object* v_mvar_140_; lean_object* v_ctx_141_; lean_object* v___x_143_; uint8_t v_isShared_144_; uint8_t v_isSharedCheck_150_; 
v_reifyState_138_ = lean_ctor_get(v_s_137_, 0);
v_preProcessState_139_ = lean_ctor_get(v_s_137_, 1);
v_mvar_140_ = lean_ctor_get(v_s_137_, 3);
v_ctx_141_ = lean_ctor_get(v_s_137_, 4);
v_isSharedCheck_150_ = !lean_is_exclusive(v_s_137_);
if (v_isSharedCheck_150_ == 0)
{
lean_object* v_unused_151_; 
v_unused_151_ = lean_ctor_get(v_s_137_, 2);
lean_dec(v_unused_151_);
v___x_143_ = v_s_137_;
v_isShared_144_ = v_isSharedCheck_150_;
goto v_resetjp_142_;
}
else
{
lean_inc(v_ctx_141_);
lean_inc(v_mvar_140_);
lean_inc(v_preProcessState_139_);
lean_inc(v_reifyState_138_);
lean_dec(v_s_137_);
v___x_143_ = lean_box(0);
v_isShared_144_ = v_isSharedCheck_150_;
goto v_resetjp_142_;
}
v_resetjp_142_:
{
lean_object* v___x_145_; lean_object* v___x_147_; 
v___x_145_ = lean_box(0);
if (v_isShared_144_ == 0)
{
lean_ctor_set(v___x_143_, 2, v_snd_136_);
v___x_147_ = v___x_143_;
goto v_reusejp_146_;
}
else
{
lean_object* v_reuseFailAlloc_149_; 
v_reuseFailAlloc_149_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_149_, 0, v_reifyState_138_);
lean_ctor_set(v_reuseFailAlloc_149_, 1, v_preProcessState_139_);
lean_ctor_set(v_reuseFailAlloc_149_, 2, v_snd_136_);
lean_ctor_set(v_reuseFailAlloc_149_, 3, v_mvar_140_);
lean_ctor_set(v_reuseFailAlloc_149_, 4, v_ctx_141_);
v___x_147_ = v_reuseFailAlloc_149_;
goto v_reusejp_146_;
}
v_reusejp_146_:
{
lean_object* v___x_148_; 
v___x_148_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_148_, 0, v___x_145_);
lean_ctor_set(v___x_148_, 1, v___x_147_);
return v___x_148_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__1(lean_object* v_toApplicative_152_, lean_object* v_fst_153_, lean_object* v_a_154_){
_start:
{
lean_object* v_toPure_155_; lean_object* v___x_156_; 
v_toPure_155_ = lean_ctor_get(v_toApplicative_152_, 1);
lean_inc(v_toPure_155_);
lean_dec_ref(v_toApplicative_152_);
v___x_156_ = lean_apply_2(v_toPure_155_, lean_box(0), v_fst_153_);
return v___x_156_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__2(lean_object* v_toApplicative_157_, lean_object* v_a_158_, lean_object* v_inst_159_, lean_object* v_toBind_160_, lean_object* v_a_161_){
_start:
{
lean_object* v_fst_162_; lean_object* v_snd_163_; lean_object* v___f_164_; lean_object* v___f_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; 
v_fst_162_ = lean_ctor_get(v_a_161_, 0);
lean_inc(v_fst_162_);
v_snd_163_ = lean_ctor_get(v_a_161_, 1);
lean_inc(v_snd_163_);
lean_dec_ref(v_a_161_);
v___f_164_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__0), 2, 1);
lean_closure_set(v___f_164_, 0, v_snd_163_);
v___f_165_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__1), 3, 2);
lean_closure_set(v___f_165_, 0, v_toApplicative_157_);
lean_closure_set(v___f_165_, 1, v_fst_162_);
lean_inc(v_a_158_);
v___x_166_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_modifyGetUnsafe___boxed), 6, 5);
lean_closure_set(v___x_166_, 0, lean_box(0));
lean_closure_set(v___x_166_, 1, lean_box(0));
lean_closure_set(v___x_166_, 2, lean_box(0));
lean_closure_set(v___x_166_, 3, v_a_158_);
lean_closure_set(v___x_166_, 4, v___f_164_);
v___x_167_ = lean_apply_2(v_inst_159_, lean_box(0), v___x_166_);
v___x_168_ = lean_apply_4(v_toBind_160_, lean_box(0), lean_box(0), v___x_167_, v___f_165_);
return v___x_168_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__2___boxed(lean_object* v_toApplicative_169_, lean_object* v_a_170_, lean_object* v_inst_171_, lean_object* v_toBind_172_, lean_object* v_a_173_){
_start:
{
lean_object* v_res_174_; 
v_res_174_ = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__2(v_toApplicative_169_, v_a_170_, v_inst_171_, v_toBind_172_, v_a_173_);
lean_dec(v_a_170_);
return v_res_174_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__0(void){
_start:
{
lean_object* v___x_175_; 
v___x_175_ = l_Std_Internal_Sat_AIG_empty___redArg();
return v___x_175_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__1(void){
_start:
{
lean_object* v___x_176_; lean_object* v___x_177_; 
v___x_176_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__0, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__0_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__0);
v___x_177_ = l_Std_Internal_Sat_AIG_toCNF_State_empty___redArg(v___x_176_);
return v___x_177_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__2(void){
_start:
{
lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; 
v___x_178_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__1);
v___x_179_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__5, &l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__5_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__5);
v___x_180_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__0, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__0_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__0);
v___x_181_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_181_, 0, v___x_180_);
lean_ctor_set(v___x_181_, 1, v___x_179_);
lean_ctor_set(v___x_181_, 2, v___x_178_);
return v___x_181_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3(lean_object* v_s_182_){
_start:
{
lean_object* v_bvSolver_183_; lean_object* v_reifyState_184_; lean_object* v_preProcessState_185_; lean_object* v_mvar_186_; lean_object* v_ctx_187_; lean_object* v___x_189_; uint8_t v_isShared_190_; uint8_t v_isSharedCheck_200_; 
v_bvSolver_183_ = lean_ctor_get(v_s_182_, 2);
v_reifyState_184_ = lean_ctor_get(v_s_182_, 0);
v_preProcessState_185_ = lean_ctor_get(v_s_182_, 1);
v_mvar_186_ = lean_ctor_get(v_s_182_, 3);
v_ctx_187_ = lean_ctor_get(v_s_182_, 4);
v_isSharedCheck_200_ = !lean_is_exclusive(v_s_182_);
if (v_isSharedCheck_200_ == 0)
{
v___x_189_ = v_s_182_;
v_isShared_190_ = v_isSharedCheck_200_;
goto v_resetjp_188_;
}
else
{
lean_inc(v_ctx_187_);
lean_inc(v_mvar_186_);
lean_inc(v_bvSolver_183_);
lean_inc(v_preProcessState_185_);
lean_inc(v_reifyState_184_);
lean_dec(v_s_182_);
v___x_189_ = lean_box(0);
v_isShared_190_ = v_isSharedCheck_200_;
goto v_resetjp_188_;
}
v_resetjp_188_:
{
lean_object* v_satSolver_191_; lean_object* v_solverTimeBudgetMs_192_; lean_object* v_assumptions_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_197_; 
v_satSolver_191_ = lean_ctor_get(v_bvSolver_183_, 1);
v_solverTimeBudgetMs_192_ = lean_ctor_get(v_bvSolver_183_, 2);
v_assumptions_193_ = lean_ctor_get(v_bvSolver_183_, 3);
v___x_194_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__2, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__2_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__3___closed__2);
lean_inc_ref(v_assumptions_193_);
lean_inc(v_solverTimeBudgetMs_192_);
lean_inc_ref(v_satSolver_191_);
v___x_195_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_195_, 0, v___x_194_);
lean_ctor_set(v___x_195_, 1, v_satSolver_191_);
lean_ctor_set(v___x_195_, 2, v_solverTimeBudgetMs_192_);
lean_ctor_set(v___x_195_, 3, v_assumptions_193_);
if (v_isShared_190_ == 0)
{
lean_ctor_set(v___x_189_, 2, v___x_195_);
v___x_197_ = v___x_189_;
goto v_reusejp_196_;
}
else
{
lean_object* v_reuseFailAlloc_199_; 
v_reuseFailAlloc_199_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_199_, 0, v_reifyState_184_);
lean_ctor_set(v_reuseFailAlloc_199_, 1, v_preProcessState_185_);
lean_ctor_set(v_reuseFailAlloc_199_, 2, v___x_195_);
lean_ctor_set(v_reuseFailAlloc_199_, 3, v_mvar_186_);
lean_ctor_set(v_reuseFailAlloc_199_, 4, v_ctx_187_);
v___x_197_ = v_reuseFailAlloc_199_;
goto v_reusejp_196_;
}
v_reusejp_196_:
{
lean_object* v___x_198_; 
v___x_198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_198_, 0, v_bvSolver_183_);
lean_ctor_set(v___x_198_, 1, v___x_197_);
return v___x_198_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__4(lean_object* v_ctx_201_, lean_object* v_x_202_, lean_object* v_inst_203_, lean_object* v_toBind_204_, lean_object* v___f_205_, lean_object* v_a_206_){
_start:
{
lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; 
v___x_207_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_BvSolverM_run___boxed), 11, 4);
lean_closure_set(v___x_207_, 0, lean_box(0));
lean_closure_set(v___x_207_, 1, v_ctx_201_);
lean_closure_set(v___x_207_, 2, v_a_206_);
lean_closure_set(v___x_207_, 3, v_x_202_);
v___x_208_ = lean_apply_2(v_inst_203_, lean_box(0), v___x_207_);
v___x_209_ = lean_apply_4(v_toBind_204_, lean_box(0), lean_box(0), v___x_208_, v___f_205_);
return v___x_209_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__5(lean_object* v_x_210_, lean_object* v_inst_211_, lean_object* v_toBind_212_, lean_object* v___f_213_, lean_object* v_a_214_, lean_object* v___f_215_, lean_object* v_inst_216_, lean_object* v_a_217_){
_start:
{
lean_object* v_ctx_218_; lean_object* v___f_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; 
v_ctx_218_ = lean_ctor_get(v_a_217_, 4);
lean_inc_ref(v_ctx_218_);
lean_dec_ref(v_a_217_);
lean_inc(v_toBind_212_);
v___f_219_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__4), 6, 5);
lean_closure_set(v___f_219_, 0, v_ctx_218_);
lean_closure_set(v___f_219_, 1, v_x_210_);
lean_closure_set(v___f_219_, 2, v_inst_211_);
lean_closure_set(v___f_219_, 3, v_toBind_212_);
lean_closure_set(v___f_219_, 4, v___f_213_);
lean_inc(v_a_214_);
v___x_220_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_modifyGetUnsafe___boxed), 6, 5);
lean_closure_set(v___x_220_, 0, lean_box(0));
lean_closure_set(v___x_220_, 1, lean_box(0));
lean_closure_set(v___x_220_, 2, lean_box(0));
lean_closure_set(v___x_220_, 3, v_a_214_);
lean_closure_set(v___x_220_, 4, v___f_215_);
v___x_221_ = lean_apply_2(v_inst_216_, lean_box(0), v___x_220_);
v___x_222_ = lean_apply_4(v_toBind_212_, lean_box(0), lean_box(0), v___x_221_, v___f_219_);
return v___x_222_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__5___boxed(lean_object* v_x_223_, lean_object* v_inst_224_, lean_object* v_toBind_225_, lean_object* v___f_226_, lean_object* v_a_227_, lean_object* v___f_228_, lean_object* v_inst_229_, lean_object* v_a_230_){
_start:
{
lean_object* v_res_231_; 
v_res_231_ = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__5(v_x_223_, v_inst_224_, v_toBind_225_, v___f_226_, v_a_227_, v___f_228_, v_inst_229_, v_a_230_);
lean_dec(v_a_227_);
return v_res_231_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg(lean_object* v_inst_233_, lean_object* v_inst_234_, lean_object* v_inst_235_, lean_object* v_x_236_, lean_object* v_a_237_){
_start:
{
lean_object* v_toApplicative_238_; lean_object* v_toBind_239_; lean_object* v___f_240_; lean_object* v___f_241_; lean_object* v___f_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; 
v_toApplicative_238_ = lean_ctor_get(v_inst_233_, 0);
lean_inc_ref(v_toApplicative_238_);
v_toBind_239_ = lean_ctor_get(v_inst_233_, 1);
lean_inc_n(v_toBind_239_, 3);
lean_dec_ref(v_inst_233_);
lean_inc_n(v_inst_235_, 2);
lean_inc_n(v_a_237_, 3);
v___f_240_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__2___boxed), 5, 4);
lean_closure_set(v___f_240_, 0, v_toApplicative_238_);
lean_closure_set(v___f_240_, 1, v_a_237_);
lean_closure_set(v___f_240_, 2, v_inst_235_);
lean_closure_set(v___f_240_, 3, v_toBind_239_);
v___f_241_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___closed__0));
v___f_242_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__5___boxed), 8, 7);
lean_closure_set(v___f_242_, 0, v_x_236_);
lean_closure_set(v___f_242_, 1, v_inst_234_);
lean_closure_set(v___f_242_, 2, v_toBind_239_);
lean_closure_set(v___f_242_, 3, v___f_240_);
lean_closure_set(v___f_242_, 4, v_a_237_);
lean_closure_set(v___f_242_, 5, v___f_241_);
lean_closure_set(v___f_242_, 6, v_inst_235_);
v___x_243_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_243_, 0, lean_box(0));
lean_closure_set(v___x_243_, 1, lean_box(0));
lean_closure_set(v___x_243_, 2, v_a_237_);
v___x_244_ = lean_apply_2(v_inst_235_, lean_box(0), v___x_243_);
v___x_245_ = lean_apply_4(v_toBind_239_, lean_box(0), lean_box(0), v___x_244_, v___f_242_);
return v___x_245_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___boxed(lean_object* v_inst_246_, lean_object* v_inst_247_, lean_object* v_inst_248_, lean_object* v_x_249_, lean_object* v_a_250_){
_start:
{
lean_object* v_res_251_; 
v_res_251_ = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg(v_inst_246_, v_inst_247_, v_inst_248_, v_x_249_, v_a_250_);
lean_dec(v_a_250_);
return v_res_251_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM(lean_object* v_00_u03c3_252_, lean_object* v_m_253_, lean_object* v_inst_254_, lean_object* v_inst_255_, lean_object* v_inst_256_, lean_object* v_inst_257_, lean_object* v_00_u03b1_258_, lean_object* v_x_259_, lean_object* v_a_260_){
_start:
{
lean_object* v___x_261_; 
v___x_261_ = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg(v_inst_255_, v_inst_256_, v_inst_257_, v_x_259_, v_a_260_);
return v___x_261_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___boxed(lean_object* v_00_u03c3_262_, lean_object* v_m_263_, lean_object* v_inst_264_, lean_object* v_inst_265_, lean_object* v_inst_266_, lean_object* v_inst_267_, lean_object* v_00_u03b1_268_, lean_object* v_x_269_, lean_object* v_a_270_){
_start:
{
lean_object* v_res_271_; 
v_res_271_ = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM(v_00_u03c3_262_, v_m_263_, v_inst_264_, v_inst_265_, v_inst_266_, v_inst_267_, v_00_u03b1_268_, v_x_269_, v_a_270_);
lean_dec(v_a_270_);
return v_res_271_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; 
v___x_272_ = lean_box(0);
v___x_273_ = lean_unsigned_to_nat(16u);
v___x_274_ = lean_mk_array(v___x_273_, v___x_272_);
return v___x_274_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; 
v___x_275_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__0, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__0);
v___x_276_ = lean_unsigned_to_nat(0u);
v___x_277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_277_, 0, v___x_276_);
lean_ctor_set(v___x_277_, 1, v___x_275_);
return v___x_277_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__5(void){
_start:
{
lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; 
v___x_285_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__3));
v___x_286_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__1);
v___x_287_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_287_, 0, v___x_286_);
lean_ctor_set(v___x_287_, 1, v___x_286_);
lean_ctor_set(v___x_287_, 2, v___x_286_);
lean_ctor_set(v___x_287_, 3, v___x_286_);
lean_ctor_set(v___x_287_, 4, v___x_285_);
lean_ctor_set(v___x_287_, 5, v___x_285_);
lean_ctor_set(v___x_287_, 6, v___x_286_);
return v___x_287_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__6(void){
_start:
{
lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; 
v___x_288_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__5, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__5_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__5);
v___x_289_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__4));
v___x_290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_290_, 0, v___x_289_);
lean_ctor_set(v___x_290_, 1, v___x_288_);
return v___x_290_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__7(void){
_start:
{
lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; 
v___x_291_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__6, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__6_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__6);
v___x_292_ = lean_box(0);
v___x_293_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__1);
v___x_294_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_294_, 0, v___x_293_);
lean_ctor_set(v___x_294_, 1, v___x_292_);
lean_ctor_set(v___x_294_, 2, v___x_292_);
lean_ctor_set(v___x_294_, 3, v___x_293_);
lean_ctor_set(v___x_294_, 4, v___x_291_);
return v___x_294_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0(lean_object* v_s_295_){
_start:
{
lean_object* v_reifyState_296_; lean_object* v_preProcessState_297_; lean_object* v_bvSolver_298_; lean_object* v_mvar_299_; lean_object* v_ctx_300_; lean_object* v___x_302_; uint8_t v_isShared_303_; uint8_t v_isSharedCheck_309_; 
v_reifyState_296_ = lean_ctor_get(v_s_295_, 0);
v_preProcessState_297_ = lean_ctor_get(v_s_295_, 1);
v_bvSolver_298_ = lean_ctor_get(v_s_295_, 2);
v_mvar_299_ = lean_ctor_get(v_s_295_, 3);
v_ctx_300_ = lean_ctor_get(v_s_295_, 4);
v_isSharedCheck_309_ = !lean_is_exclusive(v_s_295_);
if (v_isSharedCheck_309_ == 0)
{
v___x_302_ = v_s_295_;
v_isShared_303_ = v_isSharedCheck_309_;
goto v_resetjp_301_;
}
else
{
lean_inc(v_ctx_300_);
lean_inc(v_mvar_299_);
lean_inc(v_bvSolver_298_);
lean_inc(v_preProcessState_297_);
lean_inc(v_reifyState_296_);
lean_dec(v_s_295_);
v___x_302_ = lean_box(0);
v_isShared_303_ = v_isSharedCheck_309_;
goto v_resetjp_301_;
}
v_resetjp_301_:
{
lean_object* v___x_304_; lean_object* v___x_306_; 
v___x_304_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__7, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__7);
if (v_isShared_303_ == 0)
{
lean_ctor_set(v___x_302_, 0, v___x_304_);
v___x_306_ = v___x_302_;
goto v_reusejp_305_;
}
else
{
lean_object* v_reuseFailAlloc_308_; 
v_reuseFailAlloc_308_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_308_, 0, v___x_304_);
lean_ctor_set(v_reuseFailAlloc_308_, 1, v_preProcessState_297_);
lean_ctor_set(v_reuseFailAlloc_308_, 2, v_bvSolver_298_);
lean_ctor_set(v_reuseFailAlloc_308_, 3, v_mvar_299_);
lean_ctor_set(v_reuseFailAlloc_308_, 4, v_ctx_300_);
v___x_306_ = v_reuseFailAlloc_308_;
goto v_reusejp_305_;
}
v_reusejp_305_:
{
lean_object* v___x_307_; 
v___x_307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_307_, 0, v_reifyState_296_);
lean_ctor_set(v___x_307_, 1, v___x_306_);
return v___x_307_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__1(lean_object* v_snd_310_, lean_object* v_s_311_){
_start:
{
lean_object* v_preProcessState_312_; lean_object* v_bvSolver_313_; lean_object* v_mvar_314_; lean_object* v_ctx_315_; lean_object* v___x_317_; uint8_t v_isShared_318_; uint8_t v_isSharedCheck_324_; 
v_preProcessState_312_ = lean_ctor_get(v_s_311_, 1);
v_bvSolver_313_ = lean_ctor_get(v_s_311_, 2);
v_mvar_314_ = lean_ctor_get(v_s_311_, 3);
v_ctx_315_ = lean_ctor_get(v_s_311_, 4);
v_isSharedCheck_324_ = !lean_is_exclusive(v_s_311_);
if (v_isSharedCheck_324_ == 0)
{
lean_object* v_unused_325_; 
v_unused_325_ = lean_ctor_get(v_s_311_, 0);
lean_dec(v_unused_325_);
v___x_317_ = v_s_311_;
v_isShared_318_ = v_isSharedCheck_324_;
goto v_resetjp_316_;
}
else
{
lean_inc(v_ctx_315_);
lean_inc(v_mvar_314_);
lean_inc(v_bvSolver_313_);
lean_inc(v_preProcessState_312_);
lean_dec(v_s_311_);
v___x_317_ = lean_box(0);
v_isShared_318_ = v_isSharedCheck_324_;
goto v_resetjp_316_;
}
v_resetjp_316_:
{
lean_object* v___x_319_; lean_object* v___x_321_; 
v___x_319_ = lean_box(0);
if (v_isShared_318_ == 0)
{
lean_ctor_set(v___x_317_, 0, v_snd_310_);
v___x_321_ = v___x_317_;
goto v_reusejp_320_;
}
else
{
lean_object* v_reuseFailAlloc_323_; 
v_reuseFailAlloc_323_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_323_, 0, v_snd_310_);
lean_ctor_set(v_reuseFailAlloc_323_, 1, v_preProcessState_312_);
lean_ctor_set(v_reuseFailAlloc_323_, 2, v_bvSolver_313_);
lean_ctor_set(v_reuseFailAlloc_323_, 3, v_mvar_314_);
lean_ctor_set(v_reuseFailAlloc_323_, 4, v_ctx_315_);
v___x_321_ = v_reuseFailAlloc_323_;
goto v_reusejp_320_;
}
v_reusejp_320_:
{
lean_object* v___x_322_; 
v___x_322_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_322_, 0, v___x_319_);
lean_ctor_set(v___x_322_, 1, v___x_321_);
return v___x_322_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__3(lean_object* v_toApplicative_326_, lean_object* v_a_327_, lean_object* v_inst_328_, lean_object* v_toBind_329_, lean_object* v_a_330_){
_start:
{
lean_object* v_fst_331_; lean_object* v_snd_332_; lean_object* v___f_333_; lean_object* v___f_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; 
v_fst_331_ = lean_ctor_get(v_a_330_, 0);
lean_inc(v_fst_331_);
v_snd_332_ = lean_ctor_get(v_a_330_, 1);
lean_inc(v_snd_332_);
lean_dec_ref(v_a_330_);
v___f_333_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__1), 2, 1);
lean_closure_set(v___f_333_, 0, v_snd_332_);
v___f_334_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__1), 3, 2);
lean_closure_set(v___f_334_, 0, v_toApplicative_326_);
lean_closure_set(v___f_334_, 1, v_fst_331_);
lean_inc(v_a_327_);
v___x_335_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_modifyGetUnsafe___boxed), 6, 5);
lean_closure_set(v___x_335_, 0, lean_box(0));
lean_closure_set(v___x_335_, 1, lean_box(0));
lean_closure_set(v___x_335_, 2, lean_box(0));
lean_closure_set(v___x_335_, 3, v_a_327_);
lean_closure_set(v___x_335_, 4, v___f_333_);
v___x_336_ = lean_apply_2(v_inst_328_, lean_box(0), v___x_335_);
v___x_337_ = lean_apply_4(v_toBind_329_, lean_box(0), lean_box(0), v___x_336_, v___f_334_);
return v___x_337_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__3___boxed(lean_object* v_toApplicative_338_, lean_object* v_a_339_, lean_object* v_inst_340_, lean_object* v_toBind_341_, lean_object* v_a_342_){
_start:
{
lean_object* v_res_343_; 
v_res_343_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__3(v_toApplicative_338_, v_a_339_, v_inst_340_, v_toBind_341_, v_a_342_);
lean_dec(v_a_339_);
return v_res_343_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__2(lean_object* v_a_344_, lean_object* v___y_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_){
_start:
{
lean_object* v___x_355_; lean_object* v___x_356_; 
v___x_355_ = lean_st_mk_ref(v_a_344_);
v___x_356_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_356_, 0, v___x_355_);
return v___x_356_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__2___boxed(lean_object* v_a_357_, lean_object* v___y_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_){
_start:
{
lean_object* v_res_368_; 
v_res_368_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__2(v_a_357_, v___y_358_, v___y_359_, v___y_360_, v___y_361_, v___y_362_, v___y_363_, v___y_364_, v___y_365_, v___y_366_);
lean_dec(v___y_366_);
lean_dec_ref(v___y_365_);
lean_dec(v___y_364_);
lean_dec_ref(v___y_363_);
lean_dec(v___y_362_);
lean_dec_ref(v___y_361_);
lean_dec(v___y_360_);
lean_dec_ref(v___y_359_);
lean_dec(v___y_358_);
return v_res_368_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__4(lean_object* v_x_369_, lean_object* v___x_370_, lean_object* v_ref_371_, lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_, lean_object* v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_){
_start:
{
lean_object* v___x_382_; 
lean_inc(v___y_380_);
lean_inc_ref(v___y_379_);
lean_inc(v___y_378_);
lean_inc_ref(v___y_377_);
lean_inc(v___y_376_);
lean_inc_ref(v___y_375_);
lean_inc(v___y_374_);
lean_inc_ref(v___y_373_);
lean_inc(v___y_372_);
lean_inc(v_ref_371_);
v___x_382_ = lean_apply_12(v_x_369_, v___x_370_, v_ref_371_, v___y_372_, v___y_373_, v___y_374_, v___y_375_, v___y_376_, v___y_377_, v___y_378_, v___y_379_, v___y_380_, lean_box(0));
if (lean_obj_tag(v___x_382_) == 0)
{
lean_object* v_a_383_; lean_object* v___x_385_; uint8_t v_isShared_386_; uint8_t v_isSharedCheck_392_; 
v_a_383_ = lean_ctor_get(v___x_382_, 0);
v_isSharedCheck_392_ = !lean_is_exclusive(v___x_382_);
if (v_isSharedCheck_392_ == 0)
{
v___x_385_ = v___x_382_;
v_isShared_386_ = v_isSharedCheck_392_;
goto v_resetjp_384_;
}
else
{
lean_inc(v_a_383_);
lean_dec(v___x_382_);
v___x_385_ = lean_box(0);
v_isShared_386_ = v_isSharedCheck_392_;
goto v_resetjp_384_;
}
v_resetjp_384_:
{
lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_390_; 
v___x_387_ = lean_st_ref_get(v_ref_371_);
lean_dec(v_ref_371_);
v___x_388_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_388_, 0, v_a_383_);
lean_ctor_set(v___x_388_, 1, v___x_387_);
if (v_isShared_386_ == 0)
{
lean_ctor_set(v___x_385_, 0, v___x_388_);
v___x_390_ = v___x_385_;
goto v_reusejp_389_;
}
else
{
lean_object* v_reuseFailAlloc_391_; 
v_reuseFailAlloc_391_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_391_, 0, v___x_388_);
v___x_390_ = v_reuseFailAlloc_391_;
goto v_reusejp_389_;
}
v_reusejp_389_:
{
return v___x_390_;
}
}
}
else
{
lean_object* v_a_393_; lean_object* v___x_395_; uint8_t v_isShared_396_; uint8_t v_isSharedCheck_400_; 
lean_dec(v_ref_371_);
v_a_393_ = lean_ctor_get(v___x_382_, 0);
v_isSharedCheck_400_ = !lean_is_exclusive(v___x_382_);
if (v_isSharedCheck_400_ == 0)
{
v___x_395_ = v___x_382_;
v_isShared_396_ = v_isSharedCheck_400_;
goto v_resetjp_394_;
}
else
{
lean_inc(v_a_393_);
lean_dec(v___x_382_);
v___x_395_ = lean_box(0);
v_isShared_396_ = v_isSharedCheck_400_;
goto v_resetjp_394_;
}
v_resetjp_394_:
{
lean_object* v___x_398_; 
if (v_isShared_396_ == 0)
{
v___x_398_ = v___x_395_;
goto v_reusejp_397_;
}
else
{
lean_object* v_reuseFailAlloc_399_; 
v_reuseFailAlloc_399_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_399_, 0, v_a_393_);
v___x_398_ = v_reuseFailAlloc_399_;
goto v_reusejp_397_;
}
v_reusejp_397_:
{
return v___x_398_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__4___boxed(lean_object* v_x_401_, lean_object* v___x_402_, lean_object* v_ref_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_, lean_object* v___y_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_){
_start:
{
lean_object* v_res_414_; 
v_res_414_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__4(v_x_401_, v___x_402_, v_ref_403_, v___y_404_, v___y_405_, v___y_406_, v___y_407_, v___y_408_, v___y_409_, v___y_410_, v___y_411_, v___y_412_);
lean_dec(v___y_412_);
lean_dec_ref(v___y_411_);
lean_dec(v___y_410_);
lean_dec_ref(v___y_409_);
lean_dec(v___y_408_);
lean_dec_ref(v___y_407_);
lean_dec(v___y_406_);
lean_dec_ref(v___y_405_);
lean_dec(v___y_404_);
return v_res_414_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__5(lean_object* v_config_417_, lean_object* v_x_418_, lean_object* v___x_419_, lean_object* v_inst_420_, lean_object* v_toBind_421_, lean_object* v___f_422_, lean_object* v_a_423_){
_start:
{
lean_object* v___f_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___f_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; 
v___f_424_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__2___boxed), 11, 1);
lean_closure_set(v___f_424_, 0, v_a_423_);
v___x_425_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__5___closed__0));
v___x_426_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_426_, 0, v___x_425_);
lean_ctor_set(v___x_426_, 1, v_config_417_);
v___f_427_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__4___boxed), 13, 2);
lean_closure_set(v___f_427_, 0, v_x_418_);
lean_closure_set(v___f_427_, 1, v___x_426_);
v___x_428_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_428_, 0, lean_box(0));
lean_closure_set(v___x_428_, 1, lean_box(0));
lean_closure_set(v___x_428_, 2, v___x_419_);
lean_closure_set(v___x_428_, 3, lean_box(0));
lean_closure_set(v___x_428_, 4, lean_box(0));
lean_closure_set(v___x_428_, 5, v___f_424_);
lean_closure_set(v___x_428_, 6, v___f_427_);
v___x_429_ = lean_apply_2(v_inst_420_, lean_box(0), v___x_428_);
v___x_430_ = lean_apply_4(v_toBind_421_, lean_box(0), lean_box(0), v___x_429_, v___f_422_);
return v___x_430_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__6(lean_object* v_x_431_, lean_object* v___x_432_, lean_object* v_inst_433_, lean_object* v_toBind_434_, lean_object* v___f_435_, lean_object* v_a_436_, lean_object* v___f_437_, lean_object* v_inst_438_, lean_object* v_a_439_){
_start:
{
lean_object* v_ctx_440_; lean_object* v_config_441_; lean_object* v___f_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; 
v_ctx_440_ = lean_ctor_get(v_a_439_, 4);
lean_inc_ref(v_ctx_440_);
lean_dec_ref(v_a_439_);
v_config_441_ = lean_ctor_get(v_ctx_440_, 5);
lean_inc_ref(v_config_441_);
lean_dec_ref(v_ctx_440_);
lean_inc(v_toBind_434_);
v___f_442_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__5), 7, 6);
lean_closure_set(v___f_442_, 0, v_config_441_);
lean_closure_set(v___f_442_, 1, v_x_431_);
lean_closure_set(v___f_442_, 2, v___x_432_);
lean_closure_set(v___f_442_, 3, v_inst_433_);
lean_closure_set(v___f_442_, 4, v_toBind_434_);
lean_closure_set(v___f_442_, 5, v___f_435_);
lean_inc(v_a_436_);
v___x_443_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_modifyGetUnsafe___boxed), 6, 5);
lean_closure_set(v___x_443_, 0, lean_box(0));
lean_closure_set(v___x_443_, 1, lean_box(0));
lean_closure_set(v___x_443_, 2, lean_box(0));
lean_closure_set(v___x_443_, 3, v_a_436_);
lean_closure_set(v___x_443_, 4, v___f_437_);
v___x_444_ = lean_apply_2(v_inst_438_, lean_box(0), v___x_443_);
v___x_445_ = lean_apply_4(v_toBind_434_, lean_box(0), lean_box(0), v___x_444_, v___f_442_);
return v___x_445_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__6___boxed(lean_object* v_x_446_, lean_object* v___x_447_, lean_object* v_inst_448_, lean_object* v_toBind_449_, lean_object* v___f_450_, lean_object* v_a_451_, lean_object* v___f_452_, lean_object* v_inst_453_, lean_object* v_a_454_){
_start:
{
lean_object* v_res_455_; 
v_res_455_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__6(v_x_446_, v___x_447_, v_inst_448_, v_toBind_449_, v___f_450_, v_a_451_, v___f_452_, v_inst_453_, v_a_454_);
lean_dec(v_a_451_);
return v_res_455_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__0(void){
_start:
{
lean_object* v___x_456_; 
v___x_456_ = l_instMonadEIO___redArg();
return v___x_456_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__1(void){
_start:
{
lean_object* v___x_457_; lean_object* v___x_458_; 
v___x_457_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__0, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__0);
v___x_458_ = l_StateRefT_x27_instMonad___redArg(v___x_457_);
return v___x_458_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg(lean_object* v_inst_464_, lean_object* v_inst_465_, lean_object* v_inst_466_, lean_object* v_x_467_, lean_object* v_a_468_){
_start:
{
lean_object* v___x_469_; lean_object* v_toApplicative_470_; lean_object* v_toFunctor_471_; lean_object* v_toSeq_472_; lean_object* v_toSeqLeft_473_; lean_object* v_toSeqRight_474_; lean_object* v___f_475_; lean_object* v___f_476_; lean_object* v___f_477_; lean_object* v___f_478_; lean_object* v___x_479_; lean_object* v___f_480_; lean_object* v___f_481_; lean_object* v___f_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v_toApplicative_486_; lean_object* v___x_488_; uint8_t v_isShared_489_; uint8_t v_isSharedCheck_525_; 
v___x_469_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__1);
v_toApplicative_470_ = lean_ctor_get(v___x_469_, 0);
v_toFunctor_471_ = lean_ctor_get(v_toApplicative_470_, 0);
v_toSeq_472_ = lean_ctor_get(v_toApplicative_470_, 2);
v_toSeqLeft_473_ = lean_ctor_get(v_toApplicative_470_, 3);
v_toSeqRight_474_ = lean_ctor_get(v_toApplicative_470_, 4);
v___f_475_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__2));
v___f_476_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_471_, 2);
v___f_477_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_477_, 0, v_toFunctor_471_);
v___f_478_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_478_, 0, v_toFunctor_471_);
v___x_479_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_479_, 0, v___f_477_);
lean_ctor_set(v___x_479_, 1, v___f_478_);
lean_inc(v_toSeqRight_474_);
v___f_480_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_480_, 0, v_toSeqRight_474_);
lean_inc(v_toSeqLeft_473_);
v___f_481_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_481_, 0, v_toSeqLeft_473_);
lean_inc(v_toSeq_472_);
v___f_482_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_482_, 0, v_toSeq_472_);
v___x_483_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_483_, 0, v___x_479_);
lean_ctor_set(v___x_483_, 1, v___f_475_);
lean_ctor_set(v___x_483_, 2, v___f_482_);
lean_ctor_set(v___x_483_, 3, v___f_481_);
lean_ctor_set(v___x_483_, 4, v___f_480_);
v___x_484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_484_, 0, v___x_483_);
lean_ctor_set(v___x_484_, 1, v___f_476_);
v___x_485_ = l_StateRefT_x27_instMonad___redArg(v___x_484_);
v_toApplicative_486_ = lean_ctor_get(v___x_485_, 0);
v_isSharedCheck_525_ = !lean_is_exclusive(v___x_485_);
if (v_isSharedCheck_525_ == 0)
{
lean_object* v_unused_526_; 
v_unused_526_ = lean_ctor_get(v___x_485_, 1);
lean_dec(v_unused_526_);
v___x_488_ = v___x_485_;
v_isShared_489_ = v_isSharedCheck_525_;
goto v_resetjp_487_;
}
else
{
lean_inc(v_toApplicative_486_);
lean_dec(v___x_485_);
v___x_488_ = lean_box(0);
v_isShared_489_ = v_isSharedCheck_525_;
goto v_resetjp_487_;
}
v_resetjp_487_:
{
lean_object* v_toFunctor_490_; lean_object* v_toSeq_491_; lean_object* v_toSeqLeft_492_; lean_object* v_toSeqRight_493_; lean_object* v___x_495_; uint8_t v_isShared_496_; uint8_t v_isSharedCheck_523_; 
v_toFunctor_490_ = lean_ctor_get(v_toApplicative_486_, 0);
v_toSeq_491_ = lean_ctor_get(v_toApplicative_486_, 2);
v_toSeqLeft_492_ = lean_ctor_get(v_toApplicative_486_, 3);
v_toSeqRight_493_ = lean_ctor_get(v_toApplicative_486_, 4);
v_isSharedCheck_523_ = !lean_is_exclusive(v_toApplicative_486_);
if (v_isSharedCheck_523_ == 0)
{
lean_object* v_unused_524_; 
v_unused_524_ = lean_ctor_get(v_toApplicative_486_, 1);
lean_dec(v_unused_524_);
v___x_495_ = v_toApplicative_486_;
v_isShared_496_ = v_isSharedCheck_523_;
goto v_resetjp_494_;
}
else
{
lean_inc(v_toSeqRight_493_);
lean_inc(v_toSeqLeft_492_);
lean_inc(v_toSeq_491_);
lean_inc(v_toFunctor_490_);
lean_dec(v_toApplicative_486_);
v___x_495_ = lean_box(0);
v_isShared_496_ = v_isSharedCheck_523_;
goto v_resetjp_494_;
}
v_resetjp_494_:
{
lean_object* v___f_497_; lean_object* v___f_498_; lean_object* v___f_499_; lean_object* v___f_500_; lean_object* v___x_501_; lean_object* v___f_502_; lean_object* v___f_503_; lean_object* v___f_504_; lean_object* v___x_506_; 
v___f_497_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__4));
v___f_498_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__5));
lean_inc_ref(v_toFunctor_490_);
v___f_499_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_499_, 0, v_toFunctor_490_);
v___f_500_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_500_, 0, v_toFunctor_490_);
v___x_501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_501_, 0, v___f_499_);
lean_ctor_set(v___x_501_, 1, v___f_500_);
v___f_502_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_502_, 0, v_toSeqRight_493_);
v___f_503_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_503_, 0, v_toSeqLeft_492_);
v___f_504_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_504_, 0, v_toSeq_491_);
if (v_isShared_496_ == 0)
{
lean_ctor_set(v___x_495_, 4, v___f_502_);
lean_ctor_set(v___x_495_, 3, v___f_503_);
lean_ctor_set(v___x_495_, 2, v___f_504_);
lean_ctor_set(v___x_495_, 1, v___f_497_);
lean_ctor_set(v___x_495_, 0, v___x_501_);
v___x_506_ = v___x_495_;
goto v_reusejp_505_;
}
else
{
lean_object* v_reuseFailAlloc_522_; 
v_reuseFailAlloc_522_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_522_, 0, v___x_501_);
lean_ctor_set(v_reuseFailAlloc_522_, 1, v___f_497_);
lean_ctor_set(v_reuseFailAlloc_522_, 2, v___f_504_);
lean_ctor_set(v_reuseFailAlloc_522_, 3, v___f_503_);
lean_ctor_set(v_reuseFailAlloc_522_, 4, v___f_502_);
v___x_506_ = v_reuseFailAlloc_522_;
goto v_reusejp_505_;
}
v_reusejp_505_:
{
lean_object* v___x_508_; 
if (v_isShared_489_ == 0)
{
lean_ctor_set(v___x_488_, 1, v___f_498_);
lean_ctor_set(v___x_488_, 0, v___x_506_);
v___x_508_ = v___x_488_;
goto v_reusejp_507_;
}
else
{
lean_object* v_reuseFailAlloc_521_; 
v_reuseFailAlloc_521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_521_, 0, v___x_506_);
lean_ctor_set(v_reuseFailAlloc_521_, 1, v___f_498_);
v___x_508_ = v_reuseFailAlloc_521_;
goto v_reusejp_507_;
}
v_reusejp_507_:
{
lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v_toApplicative_513_; lean_object* v_toBind_514_; lean_object* v___f_515_; lean_object* v___f_516_; lean_object* v___f_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; 
v___x_509_ = l_StateRefT_x27_instMonad___redArg(v___x_508_);
v___x_510_ = l_ReaderT_instMonad___redArg(v___x_509_);
v___x_511_ = l_StateRefT_x27_instMonad___redArg(v___x_510_);
v___x_512_ = l_ReaderT_instMonad___redArg(v___x_511_);
v_toApplicative_513_ = lean_ctor_get(v_inst_464_, 0);
lean_inc_ref(v_toApplicative_513_);
v_toBind_514_ = lean_ctor_get(v_inst_464_, 1);
lean_inc_n(v_toBind_514_, 3);
lean_dec_ref(v_inst_464_);
v___f_515_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__6));
lean_inc_n(v_inst_466_, 2);
lean_inc_n(v_a_468_, 3);
v___f_516_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__3___boxed), 5, 4);
lean_closure_set(v___f_516_, 0, v_toApplicative_513_);
lean_closure_set(v___f_516_, 1, v_a_468_);
lean_closure_set(v___f_516_, 2, v_inst_466_);
lean_closure_set(v___f_516_, 3, v_toBind_514_);
v___f_517_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__6___boxed), 9, 8);
lean_closure_set(v___f_517_, 0, v_x_467_);
lean_closure_set(v___f_517_, 1, v___x_512_);
lean_closure_set(v___f_517_, 2, v_inst_465_);
lean_closure_set(v___f_517_, 3, v_toBind_514_);
lean_closure_set(v___f_517_, 4, v___f_516_);
lean_closure_set(v___f_517_, 5, v_a_468_);
lean_closure_set(v___f_517_, 6, v___f_515_);
lean_closure_set(v___f_517_, 7, v_inst_466_);
v___x_518_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_518_, 0, lean_box(0));
lean_closure_set(v___x_518_, 1, lean_box(0));
lean_closure_set(v___x_518_, 2, v_a_468_);
v___x_519_ = lean_apply_2(v_inst_466_, lean_box(0), v___x_518_);
v___x_520_ = lean_apply_4(v_toBind_514_, lean_box(0), lean_box(0), v___x_519_, v___f_517_);
return v___x_520_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___boxed(lean_object* v_inst_527_, lean_object* v_inst_528_, lean_object* v_inst_529_, lean_object* v_x_530_, lean_object* v_a_531_){
_start:
{
lean_object* v_res_532_; 
v_res_532_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg(v_inst_527_, v_inst_528_, v_inst_529_, v_x_530_, v_a_531_);
lean_dec(v_a_531_);
return v_res_532_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM(lean_object* v_00_u03c3_533_, lean_object* v_m_534_, lean_object* v_inst_535_, lean_object* v_inst_536_, lean_object* v_inst_537_, lean_object* v_inst_538_, lean_object* v_00_u03b1_539_, lean_object* v_x_540_, lean_object* v_a_541_){
_start:
{
lean_object* v___x_542_; 
v___x_542_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg(v_inst_536_, v_inst_537_, v_inst_538_, v_x_540_, v_a_541_);
return v___x_542_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___boxed(lean_object* v_00_u03c3_543_, lean_object* v_m_544_, lean_object* v_inst_545_, lean_object* v_inst_546_, lean_object* v_inst_547_, lean_object* v_inst_548_, lean_object* v_00_u03b1_549_, lean_object* v_x_550_, lean_object* v_a_551_){
_start:
{
lean_object* v_res_552_; 
v_res_552_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM(v_00_u03c3_543_, v_m_544_, v_inst_545_, v_inst_546_, v_inst_547_, v_inst_548_, v_00_u03b1_549_, v_x_550_, v_a_551_);
lean_dec(v_a_551_);
return v_res_552_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__0(lean_object* v_s_553_){
_start:
{
lean_object* v_reifyState_554_; lean_object* v_preProcessState_555_; lean_object* v_bvSolver_556_; lean_object* v_mvar_557_; lean_object* v_ctx_558_; lean_object* v___x_560_; uint8_t v_isShared_561_; uint8_t v_isSharedCheck_567_; 
v_reifyState_554_ = lean_ctor_get(v_s_553_, 0);
v_preProcessState_555_ = lean_ctor_get(v_s_553_, 1);
v_bvSolver_556_ = lean_ctor_get(v_s_553_, 2);
v_mvar_557_ = lean_ctor_get(v_s_553_, 3);
v_ctx_558_ = lean_ctor_get(v_s_553_, 4);
v_isSharedCheck_567_ = !lean_is_exclusive(v_s_553_);
if (v_isSharedCheck_567_ == 0)
{
v___x_560_ = v_s_553_;
v_isShared_561_ = v_isSharedCheck_567_;
goto v_resetjp_559_;
}
else
{
lean_inc(v_ctx_558_);
lean_inc(v_mvar_557_);
lean_inc(v_bvSolver_556_);
lean_inc(v_preProcessState_555_);
lean_inc(v_reifyState_554_);
lean_dec(v_s_553_);
v___x_560_ = lean_box(0);
v_isShared_561_ = v_isSharedCheck_567_;
goto v_resetjp_559_;
}
v_resetjp_559_:
{
lean_object* v___x_562_; lean_object* v___x_564_; 
v___x_562_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__2);
if (v_isShared_561_ == 0)
{
lean_ctor_set(v___x_560_, 1, v___x_562_);
v___x_564_ = v___x_560_;
goto v_reusejp_563_;
}
else
{
lean_object* v_reuseFailAlloc_566_; 
v_reuseFailAlloc_566_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_566_, 0, v_reifyState_554_);
lean_ctor_set(v_reuseFailAlloc_566_, 1, v___x_562_);
lean_ctor_set(v_reuseFailAlloc_566_, 2, v_bvSolver_556_);
lean_ctor_set(v_reuseFailAlloc_566_, 3, v_mvar_557_);
lean_ctor_set(v_reuseFailAlloc_566_, 4, v_ctx_558_);
v___x_564_ = v_reuseFailAlloc_566_;
goto v_reusejp_563_;
}
v_reusejp_563_:
{
lean_object* v___x_565_; 
v___x_565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_565_, 0, v_preProcessState_555_);
lean_ctor_set(v___x_565_, 1, v___x_564_);
return v___x_565_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__1(lean_object* v_snd_568_, lean_object* v_s_569_){
_start:
{
lean_object* v_reifyState_570_; lean_object* v_bvSolver_571_; lean_object* v_mvar_572_; lean_object* v_ctx_573_; lean_object* v___x_575_; uint8_t v_isShared_576_; uint8_t v_isSharedCheck_583_; 
v_reifyState_570_ = lean_ctor_get(v_s_569_, 0);
v_bvSolver_571_ = lean_ctor_get(v_s_569_, 2);
v_mvar_572_ = lean_ctor_get(v_s_569_, 3);
v_ctx_573_ = lean_ctor_get(v_s_569_, 4);
v_isSharedCheck_583_ = !lean_is_exclusive(v_s_569_);
if (v_isSharedCheck_583_ == 0)
{
lean_object* v_unused_584_; 
v_unused_584_ = lean_ctor_get(v_s_569_, 1);
lean_dec(v_unused_584_);
v___x_575_ = v_s_569_;
v_isShared_576_ = v_isSharedCheck_583_;
goto v_resetjp_574_;
}
else
{
lean_inc(v_ctx_573_);
lean_inc(v_mvar_572_);
lean_inc(v_bvSolver_571_);
lean_inc(v_reifyState_570_);
lean_dec(v_s_569_);
v___x_575_ = lean_box(0);
v_isShared_576_ = v_isSharedCheck_583_;
goto v_resetjp_574_;
}
v_resetjp_574_:
{
lean_object* v_caches_577_; lean_object* v___x_578_; lean_object* v___x_580_; 
v_caches_577_ = lean_ctor_get(v_snd_568_, 0);
v___x_578_ = lean_box(0);
lean_inc_ref(v_caches_577_);
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 1, v_caches_577_);
v___x_580_ = v___x_575_;
goto v_reusejp_579_;
}
else
{
lean_object* v_reuseFailAlloc_582_; 
v_reuseFailAlloc_582_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_582_, 0, v_reifyState_570_);
lean_ctor_set(v_reuseFailAlloc_582_, 1, v_caches_577_);
lean_ctor_set(v_reuseFailAlloc_582_, 2, v_bvSolver_571_);
lean_ctor_set(v_reuseFailAlloc_582_, 3, v_mvar_572_);
lean_ctor_set(v_reuseFailAlloc_582_, 4, v_ctx_573_);
v___x_580_ = v_reuseFailAlloc_582_;
goto v_reusejp_579_;
}
v_reusejp_579_:
{
lean_object* v___x_581_; 
v___x_581_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_581_, 0, v___x_578_);
lean_ctor_set(v___x_581_, 1, v___x_580_);
return v___x_581_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__1___boxed(lean_object* v_snd_585_, lean_object* v_s_586_){
_start:
{
lean_object* v_res_587_; 
v_res_587_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__1(v_snd_585_, v_s_586_);
lean_dec_ref(v_snd_585_);
return v_res_587_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__3(lean_object* v_toApplicative_588_, lean_object* v_a_589_, lean_object* v_inst_590_, lean_object* v_toBind_591_, lean_object* v_a_592_){
_start:
{
lean_object* v_fst_593_; lean_object* v_snd_594_; lean_object* v___f_595_; lean_object* v___f_596_; lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; 
v_fst_593_ = lean_ctor_get(v_a_592_, 0);
lean_inc(v_fst_593_);
v_snd_594_ = lean_ctor_get(v_a_592_, 1);
lean_inc(v_snd_594_);
lean_dec_ref(v_a_592_);
v___f_595_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_595_, 0, v_snd_594_);
v___f_596_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg___lam__1), 3, 2);
lean_closure_set(v___f_596_, 0, v_toApplicative_588_);
lean_closure_set(v___f_596_, 1, v_fst_593_);
lean_inc(v_a_589_);
v___x_597_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_modifyGetUnsafe___boxed), 6, 5);
lean_closure_set(v___x_597_, 0, lean_box(0));
lean_closure_set(v___x_597_, 1, lean_box(0));
lean_closure_set(v___x_597_, 2, lean_box(0));
lean_closure_set(v___x_597_, 3, v_a_589_);
lean_closure_set(v___x_597_, 4, v___f_595_);
v___x_598_ = lean_apply_2(v_inst_590_, lean_box(0), v___x_597_);
v___x_599_ = lean_apply_4(v_toBind_591_, lean_box(0), lean_box(0), v___x_598_, v___f_596_);
return v___x_599_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__3___boxed(lean_object* v_toApplicative_600_, lean_object* v_a_601_, lean_object* v_inst_602_, lean_object* v_toBind_603_, lean_object* v_a_604_){
_start:
{
lean_object* v_res_605_; 
v_res_605_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__3(v_toApplicative_600_, v_a_601_, v_inst_602_, v_toBind_603_, v_a_604_);
lean_dec(v_a_601_);
return v_res_605_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__0(void){
_start:
{
lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; 
v___x_606_ = lean_box(0);
v___x_607_ = lean_unsigned_to_nat(16u);
v___x_608_ = lean_mk_array(v___x_607_, v___x_606_);
return v___x_608_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__1(void){
_start:
{
lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; 
v___x_609_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__0, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__0);
v___x_610_ = lean_unsigned_to_nat(0u);
v___x_611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_611_, 0, v___x_610_);
lean_ctor_set(v___x_611_, 1, v___x_609_);
return v___x_611_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__2(void){
_start:
{
lean_object* v___x_612_; lean_object* v___x_613_; 
v___x_612_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__1);
v___x_613_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_613_, 0, v___x_612_);
lean_ctor_set(v___x_613_, 1, v___x_612_);
lean_ctor_set(v___x_613_, 2, v___x_612_);
lean_ctor_set(v___x_613_, 3, v___x_612_);
return v___x_613_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__4(void){
_start:
{
lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; 
v___x_616_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__3));
v___x_617_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__1);
v___x_618_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_618_, 0, v___x_617_);
lean_ctor_set(v___x_618_, 1, v___x_617_);
lean_ctor_set(v___x_618_, 2, v___x_617_);
lean_ctor_set(v___x_618_, 3, v___x_617_);
lean_ctor_set(v___x_618_, 4, v___x_616_);
lean_ctor_set(v___x_618_, 5, v___x_616_);
lean_ctor_set(v___x_618_, 6, v___x_617_);
return v___x_618_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2(lean_object* v_a_619_, lean_object* v_x_620_, lean_object* v___x_621_, lean_object* v_target_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_, lean_object* v___y_626_, lean_object* v___y_627_, lean_object* v___y_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_){
_start:
{
lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; uint8_t v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v_typeAnalysis_643_; lean_object* v_target_644_; lean_object* v_hypotheses_645_; uint8_t v_didChange_646_; lean_object* v_eprBvProblem_647_; lean_object* v___x_649_; uint8_t v_isShared_650_; uint8_t v_isSharedCheck_674_; 
v___x_633_ = l_Lean_Expr_mvarId_x21(v_target_622_);
v___x_634_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_634_, 0, v___x_633_);
v___x_635_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___redArg___closed__2);
v___x_636_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__2, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__2);
v___x_637_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__5___closed__0));
v___x_638_ = 0;
v___x_639_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__4, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___closed__4);
v___x_640_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_640_, 0, v___x_635_);
lean_ctor_set(v___x_640_, 1, v___x_636_);
lean_ctor_set(v___x_640_, 2, v___x_634_);
lean_ctor_set(v___x_640_, 3, v___x_637_);
lean_ctor_set(v___x_640_, 4, v___x_639_);
lean_ctor_set_uint8(v___x_640_, sizeof(void*)*5, v___x_638_);
v___x_641_ = lean_st_mk_ref(v___x_640_);
v___x_642_ = lean_st_ref_take(v___x_641_);
v_typeAnalysis_643_ = lean_ctor_get(v___x_642_, 1);
v_target_644_ = lean_ctor_get(v___x_642_, 2);
v_hypotheses_645_ = lean_ctor_get(v___x_642_, 3);
v_didChange_646_ = lean_ctor_get_uint8(v___x_642_, sizeof(void*)*5);
v_eprBvProblem_647_ = lean_ctor_get(v___x_642_, 4);
v_isSharedCheck_674_ = !lean_is_exclusive(v___x_642_);
if (v_isSharedCheck_674_ == 0)
{
lean_object* v_unused_675_; 
v_unused_675_ = lean_ctor_get(v___x_642_, 0);
lean_dec(v_unused_675_);
v___x_649_ = v___x_642_;
v_isShared_650_ = v_isSharedCheck_674_;
goto v_resetjp_648_;
}
else
{
lean_inc(v_eprBvProblem_647_);
lean_inc(v_hypotheses_645_);
lean_inc(v_target_644_);
lean_inc(v_typeAnalysis_643_);
lean_dec(v___x_642_);
v___x_649_ = lean_box(0);
v_isShared_650_ = v_isSharedCheck_674_;
goto v_resetjp_648_;
}
v_resetjp_648_:
{
lean_object* v___x_652_; 
if (v_isShared_650_ == 0)
{
lean_ctor_set(v___x_649_, 0, v_a_619_);
v___x_652_ = v___x_649_;
goto v_reusejp_651_;
}
else
{
lean_object* v_reuseFailAlloc_673_; 
v_reuseFailAlloc_673_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_673_, 0, v_a_619_);
lean_ctor_set(v_reuseFailAlloc_673_, 1, v_typeAnalysis_643_);
lean_ctor_set(v_reuseFailAlloc_673_, 2, v_target_644_);
lean_ctor_set(v_reuseFailAlloc_673_, 3, v_hypotheses_645_);
lean_ctor_set(v_reuseFailAlloc_673_, 4, v_eprBvProblem_647_);
lean_ctor_set_uint8(v_reuseFailAlloc_673_, sizeof(void*)*5, v_didChange_646_);
v___x_652_ = v_reuseFailAlloc_673_;
goto v_reusejp_651_;
}
v_reusejp_651_:
{
lean_object* v___x_653_; lean_object* v___x_654_; 
v___x_653_ = lean_st_ref_put(v___x_641_, v___x_652_);
lean_inc(v___y_631_);
lean_inc_ref(v___y_630_);
lean_inc(v___y_629_);
lean_inc_ref(v___y_628_);
lean_inc(v___y_627_);
lean_inc_ref(v___y_626_);
lean_inc(v___y_625_);
lean_inc_ref(v___y_624_);
lean_inc(v___y_623_);
lean_inc(v___x_641_);
v___x_654_ = lean_apply_12(v_x_620_, v___x_621_, v___x_641_, v___y_623_, v___y_624_, v___y_625_, v___y_626_, v___y_627_, v___y_628_, v___y_629_, v___y_630_, v___y_631_, lean_box(0));
if (lean_obj_tag(v___x_654_) == 0)
{
lean_object* v_a_655_; lean_object* v___x_657_; uint8_t v_isShared_658_; uint8_t v_isSharedCheck_664_; 
v_a_655_ = lean_ctor_get(v___x_654_, 0);
v_isSharedCheck_664_ = !lean_is_exclusive(v___x_654_);
if (v_isSharedCheck_664_ == 0)
{
v___x_657_ = v___x_654_;
v_isShared_658_ = v_isSharedCheck_664_;
goto v_resetjp_656_;
}
else
{
lean_inc(v_a_655_);
lean_dec(v___x_654_);
v___x_657_ = lean_box(0);
v_isShared_658_ = v_isSharedCheck_664_;
goto v_resetjp_656_;
}
v_resetjp_656_:
{
lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_662_; 
v___x_659_ = lean_st_ref_get(v___x_641_);
lean_dec(v___x_641_);
v___x_660_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_660_, 0, v_a_655_);
lean_ctor_set(v___x_660_, 1, v___x_659_);
if (v_isShared_658_ == 0)
{
lean_ctor_set(v___x_657_, 0, v___x_660_);
v___x_662_ = v___x_657_;
goto v_reusejp_661_;
}
else
{
lean_object* v_reuseFailAlloc_663_; 
v_reuseFailAlloc_663_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_663_, 0, v___x_660_);
v___x_662_ = v_reuseFailAlloc_663_;
goto v_reusejp_661_;
}
v_reusejp_661_:
{
return v___x_662_;
}
}
}
else
{
lean_object* v_a_665_; lean_object* v___x_667_; uint8_t v_isShared_668_; uint8_t v_isSharedCheck_672_; 
lean_dec(v___x_641_);
v_a_665_ = lean_ctor_get(v___x_654_, 0);
v_isSharedCheck_672_ = !lean_is_exclusive(v___x_654_);
if (v_isSharedCheck_672_ == 0)
{
v___x_667_ = v___x_654_;
v_isShared_668_ = v_isSharedCheck_672_;
goto v_resetjp_666_;
}
else
{
lean_inc(v_a_665_);
lean_dec(v___x_654_);
v___x_667_ = lean_box(0);
v_isShared_668_ = v_isSharedCheck_672_;
goto v_resetjp_666_;
}
v_resetjp_666_:
{
lean_object* v___x_670_; 
if (v_isShared_668_ == 0)
{
v___x_670_ = v___x_667_;
goto v_reusejp_669_;
}
else
{
lean_object* v_reuseFailAlloc_671_; 
v_reuseFailAlloc_671_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_671_, 0, v_a_665_);
v___x_670_ = v_reuseFailAlloc_671_;
goto v_reusejp_669_;
}
v_reusejp_669_:
{
return v___x_670_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___boxed(lean_object* v_a_676_, lean_object* v_x_677_, lean_object* v___x_678_, lean_object* v_target_679_, lean_object* v___y_680_, lean_object* v___y_681_, lean_object* v___y_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_, lean_object* v___y_687_, lean_object* v___y_688_, lean_object* v___y_689_){
_start:
{
lean_object* v_res_690_; 
v_res_690_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2(v_a_676_, v_x_677_, v___x_678_, v_target_679_, v___y_680_, v___y_681_, v___y_682_, v___y_683_, v___y_684_, v___y_685_, v___y_686_, v___y_687_, v___y_688_);
lean_dec(v___y_688_);
lean_dec_ref(v___y_687_);
lean_dec(v___y_686_);
lean_dec_ref(v___y_685_);
lean_dec(v___y_684_);
lean_dec_ref(v___y_683_);
lean_dec(v___y_682_);
lean_dec_ref(v___y_681_);
lean_dec(v___y_680_);
lean_dec_ref(v_target_679_);
return v_res_690_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__4(lean_object* v___x_691_, uint8_t v___x_692_, lean_object* v___x_693_, lean_object* v___y_694_, lean_object* v___y_695_, lean_object* v___y_696_, lean_object* v___y_697_, lean_object* v___y_698_, lean_object* v___y_699_, lean_object* v___y_700_, lean_object* v___y_701_, lean_object* v___y_702_){
_start:
{
lean_object* v___x_704_; 
v___x_704_ = l_Lean_Meta_mkFreshExprMVar(v___x_691_, v___x_692_, v___x_693_, v___y_699_, v___y_700_, v___y_701_, v___y_702_);
return v___x_704_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__4___boxed(lean_object* v___x_705_, lean_object* v___x_706_, lean_object* v___x_707_, lean_object* v___y_708_, lean_object* v___y_709_, lean_object* v___y_710_, lean_object* v___y_711_, lean_object* v___y_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_){
_start:
{
uint8_t v___x_2019__boxed_718_; lean_object* v_res_719_; 
v___x_2019__boxed_718_ = lean_unbox(v___x_706_);
v_res_719_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__4(v___x_705_, v___x_2019__boxed_718_, v___x_707_, v___y_708_, v___y_709_, v___y_710_, v___y_711_, v___y_712_, v___y_713_, v___y_714_, v___y_715_, v___y_716_);
lean_dec(v___y_716_);
lean_dec_ref(v___y_715_);
lean_dec(v___y_714_);
lean_dec_ref(v___y_713_);
lean_dec(v___y_712_);
lean_dec_ref(v___y_711_);
lean_dec(v___y_710_);
lean_dec_ref(v___y_709_);
lean_dec(v___y_708_);
return v_res_719_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__2(void){
_start:
{
lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; 
v___x_723_ = lean_box(0);
v___x_724_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__1));
v___x_725_ = l_Lean_mkConst(v___x_724_, v___x_723_);
return v___x_725_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__3(void){
_start:
{
lean_object* v___x_726_; lean_object* v___x_727_; 
v___x_726_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__2, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__2);
v___x_727_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_727_, 0, v___x_726_);
return v___x_727_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__4(void){
_start:
{
lean_object* v___x_728_; uint8_t v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___f_732_; 
v___x_728_ = lean_box(0);
v___x_729_ = 0;
v___x_730_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__3, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__3);
v___x_731_ = lean_box(v___x_729_);
v___f_732_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__4___boxed), 13, 3);
lean_closure_set(v___f_732_, 0, v___x_730_);
lean_closure_set(v___f_732_, 1, v___x_731_);
lean_closure_set(v___f_732_, 2, v___x_728_);
return v___f_732_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5(lean_object* v_x_733_, lean_object* v___x_734_, lean_object* v___x_735_, lean_object* v___x_736_, lean_object* v_mvar_737_, lean_object* v___x_738_, lean_object* v_inst_739_, lean_object* v_toBind_740_, lean_object* v___f_741_, lean_object* v_a_742_){
_start:
{
lean_object* v___f_743_; lean_object* v___f_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; 
v___f_743_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__2___boxed), 14, 3);
lean_closure_set(v___f_743_, 0, v_a_742_);
lean_closure_set(v___f_743_, 1, v_x_733_);
lean_closure_set(v___f_743_, 2, v___x_734_);
v___f_744_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__4, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5___closed__4);
v___x_745_ = l_Lean_MVarId_withContext___redArg(v___x_735_, v___x_736_, v_mvar_737_, v___f_744_);
v___x_746_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_746_, 0, lean_box(0));
lean_closure_set(v___x_746_, 1, lean_box(0));
lean_closure_set(v___x_746_, 2, v___x_738_);
lean_closure_set(v___x_746_, 3, lean_box(0));
lean_closure_set(v___x_746_, 4, lean_box(0));
lean_closure_set(v___x_746_, 5, v___x_745_);
lean_closure_set(v___x_746_, 6, v___f_743_);
v___x_747_ = lean_apply_2(v_inst_739_, lean_box(0), v___x_746_);
v___x_748_ = lean_apply_4(v_toBind_740_, lean_box(0), lean_box(0), v___x_747_, v___f_741_);
return v___x_748_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__6(lean_object* v_x_749_, lean_object* v___x_750_, lean_object* v___x_751_, lean_object* v___x_752_, lean_object* v___x_753_, lean_object* v_inst_754_, lean_object* v_toBind_755_, lean_object* v___f_756_, lean_object* v_a_757_, lean_object* v___f_758_, lean_object* v_inst_759_, lean_object* v_a_760_){
_start:
{
lean_object* v_mvar_761_; lean_object* v___f_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; 
v_mvar_761_ = lean_ctor_get(v_a_760_, 3);
lean_inc(v_mvar_761_);
lean_dec_ref(v_a_760_);
lean_inc(v_toBind_755_);
v___f_762_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__5), 10, 9);
lean_closure_set(v___f_762_, 0, v_x_749_);
lean_closure_set(v___f_762_, 1, v___x_750_);
lean_closure_set(v___f_762_, 2, v___x_751_);
lean_closure_set(v___f_762_, 3, v___x_752_);
lean_closure_set(v___f_762_, 4, v_mvar_761_);
lean_closure_set(v___f_762_, 5, v___x_753_);
lean_closure_set(v___f_762_, 6, v_inst_754_);
lean_closure_set(v___f_762_, 7, v_toBind_755_);
lean_closure_set(v___f_762_, 8, v___f_756_);
lean_inc(v_a_757_);
v___x_763_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_modifyGetUnsafe___boxed), 6, 5);
lean_closure_set(v___x_763_, 0, lean_box(0));
lean_closure_set(v___x_763_, 1, lean_box(0));
lean_closure_set(v___x_763_, 2, lean_box(0));
lean_closure_set(v___x_763_, 3, v_a_757_);
lean_closure_set(v___x_763_, 4, v___f_758_);
v___x_764_ = lean_apply_2(v_inst_759_, lean_box(0), v___x_763_);
v___x_765_ = lean_apply_4(v_toBind_755_, lean_box(0), lean_box(0), v___x_764_, v___f_762_);
return v___x_765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__6___boxed(lean_object* v_x_766_, lean_object* v___x_767_, lean_object* v___x_768_, lean_object* v___x_769_, lean_object* v___x_770_, lean_object* v_inst_771_, lean_object* v_toBind_772_, lean_object* v___f_773_, lean_object* v_a_774_, lean_object* v___f_775_, lean_object* v_inst_776_, lean_object* v_a_777_){
_start:
{
lean_object* v_res_778_; 
v_res_778_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__6(v_x_766_, v___x_767_, v___x_768_, v___x_769_, v___x_770_, v_inst_771_, v_toBind_772_, v___f_773_, v_a_774_, v___f_775_, v_inst_776_, v_a_777_);
lean_dec(v_a_774_);
return v_res_778_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__7(lean_object* v_x_782_, lean_object* v___x_783_, lean_object* v___x_784_, lean_object* v___x_785_, lean_object* v_inst_786_, lean_object* v_toBind_787_, lean_object* v___f_788_, lean_object* v_a_789_, lean_object* v___f_790_, lean_object* v_inst_791_, lean_object* v_a_792_){
_start:
{
lean_object* v_ctx_793_; lean_object* v___x_794_; lean_object* v_config_795_; lean_object* v_mode_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___f_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; 
v_ctx_793_ = lean_ctor_get(v_a_792_, 4);
lean_inc_ref(v_ctx_793_);
lean_dec_ref(v_a_792_);
v___x_794_ = l_Lean_Meta_Tactic_BVDecide_TacticContext_preProcessContext(v_ctx_793_);
v_config_795_ = lean_ctor_get(v___x_794_, 0);
lean_inc_ref(v_config_795_);
v_mode_796_ = lean_ctor_get(v___x_794_, 1);
lean_inc(v_mode_796_);
lean_dec_ref(v___x_794_);
v___x_797_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__7___closed__0));
v___x_798_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessContext_new(v_mode_796_, v_config_795_, v___x_797_);
lean_inc(v_inst_791_);
lean_inc_n(v_a_789_, 2);
lean_inc(v_toBind_787_);
v___f_799_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__6___boxed), 12, 11);
lean_closure_set(v___f_799_, 0, v_x_782_);
lean_closure_set(v___f_799_, 1, v___x_798_);
lean_closure_set(v___f_799_, 2, v___x_783_);
lean_closure_set(v___f_799_, 3, v___x_784_);
lean_closure_set(v___f_799_, 4, v___x_785_);
lean_closure_set(v___f_799_, 5, v_inst_786_);
lean_closure_set(v___f_799_, 6, v_toBind_787_);
lean_closure_set(v___f_799_, 7, v___f_788_);
lean_closure_set(v___f_799_, 8, v_a_789_);
lean_closure_set(v___f_799_, 9, v___f_790_);
lean_closure_set(v___f_799_, 10, v_inst_791_);
v___x_800_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_800_, 0, lean_box(0));
lean_closure_set(v___x_800_, 1, lean_box(0));
lean_closure_set(v___x_800_, 2, v_a_789_);
v___x_801_ = lean_apply_2(v_inst_791_, lean_box(0), v___x_800_);
v___x_802_ = lean_apply_4(v_toBind_787_, lean_box(0), lean_box(0), v___x_801_, v___f_799_);
return v___x_802_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__7___boxed(lean_object* v_x_803_, lean_object* v___x_804_, lean_object* v___x_805_, lean_object* v___x_806_, lean_object* v_inst_807_, lean_object* v_toBind_808_, lean_object* v___f_809_, lean_object* v_a_810_, lean_object* v___f_811_, lean_object* v_inst_812_, lean_object* v_a_813_){
_start:
{
lean_object* v_res_814_; 
v_res_814_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__7(v_x_803_, v___x_804_, v___x_805_, v___x_806_, v_inst_807_, v_toBind_808_, v___f_809_, v_a_810_, v___f_811_, v_inst_812_, v_a_813_);
lean_dec(v_a_810_);
return v_res_814_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___closed__0(void){
_start:
{
lean_object* v___x_815_; 
v___x_815_ = l_instMonadControlReaderT___redArg();
return v___x_815_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___closed__1(void){
_start:
{
lean_object* v___x_816_; 
v___x_816_ = l_instMonadControlStateRefT_x27___redArg();
return v___x_816_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg(lean_object* v_inst_818_, lean_object* v_inst_819_, lean_object* v_inst_820_, lean_object* v_x_821_, lean_object* v_a_822_){
_start:
{
lean_object* v___x_823_; lean_object* v_toApplicative_824_; lean_object* v_toFunctor_825_; lean_object* v_toSeq_826_; lean_object* v_toSeqLeft_827_; lean_object* v_toSeqRight_828_; lean_object* v___f_829_; lean_object* v___f_830_; lean_object* v___f_831_; lean_object* v___f_832_; lean_object* v___x_833_; lean_object* v___f_834_; lean_object* v___f_835_; lean_object* v___f_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v_toApplicative_840_; lean_object* v___x_842_; uint8_t v_isShared_843_; uint8_t v_isSharedCheck_913_; 
v___x_823_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__1);
v_toApplicative_824_ = lean_ctor_get(v___x_823_, 0);
v_toFunctor_825_ = lean_ctor_get(v_toApplicative_824_, 0);
v_toSeq_826_ = lean_ctor_get(v_toApplicative_824_, 2);
v_toSeqLeft_827_ = lean_ctor_get(v_toApplicative_824_, 3);
v_toSeqRight_828_ = lean_ctor_get(v_toApplicative_824_, 4);
v___f_829_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__2));
v___f_830_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_825_, 2);
v___f_831_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_831_, 0, v_toFunctor_825_);
v___f_832_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_832_, 0, v_toFunctor_825_);
v___x_833_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_833_, 0, v___f_831_);
lean_ctor_set(v___x_833_, 1, v___f_832_);
lean_inc(v_toSeqRight_828_);
v___f_834_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_834_, 0, v_toSeqRight_828_);
lean_inc(v_toSeqLeft_827_);
v___f_835_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_835_, 0, v_toSeqLeft_827_);
lean_inc(v_toSeq_826_);
v___f_836_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_836_, 0, v_toSeq_826_);
v___x_837_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_837_, 0, v___x_833_);
lean_ctor_set(v___x_837_, 1, v___f_829_);
lean_ctor_set(v___x_837_, 2, v___f_836_);
lean_ctor_set(v___x_837_, 3, v___f_835_);
lean_ctor_set(v___x_837_, 4, v___f_834_);
v___x_838_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_838_, 0, v___x_837_);
lean_ctor_set(v___x_838_, 1, v___f_830_);
v___x_839_ = l_StateRefT_x27_instMonad___redArg(v___x_838_);
v_toApplicative_840_ = lean_ctor_get(v___x_839_, 0);
v_isSharedCheck_913_ = !lean_is_exclusive(v___x_839_);
if (v_isSharedCheck_913_ == 0)
{
lean_object* v_unused_914_; 
v_unused_914_ = lean_ctor_get(v___x_839_, 1);
lean_dec(v_unused_914_);
v___x_842_ = v___x_839_;
v_isShared_843_ = v_isSharedCheck_913_;
goto v_resetjp_841_;
}
else
{
lean_inc(v_toApplicative_840_);
lean_dec(v___x_839_);
v___x_842_ = lean_box(0);
v_isShared_843_ = v_isSharedCheck_913_;
goto v_resetjp_841_;
}
v_resetjp_841_:
{
lean_object* v_toFunctor_844_; lean_object* v_toSeq_845_; lean_object* v_toSeqLeft_846_; lean_object* v_toSeqRight_847_; lean_object* v___x_849_; uint8_t v_isShared_850_; uint8_t v_isSharedCheck_911_; 
v_toFunctor_844_ = lean_ctor_get(v_toApplicative_840_, 0);
v_toSeq_845_ = lean_ctor_get(v_toApplicative_840_, 2);
v_toSeqLeft_846_ = lean_ctor_get(v_toApplicative_840_, 3);
v_toSeqRight_847_ = lean_ctor_get(v_toApplicative_840_, 4);
v_isSharedCheck_911_ = !lean_is_exclusive(v_toApplicative_840_);
if (v_isSharedCheck_911_ == 0)
{
lean_object* v_unused_912_; 
v_unused_912_ = lean_ctor_get(v_toApplicative_840_, 1);
lean_dec(v_unused_912_);
v___x_849_ = v_toApplicative_840_;
v_isShared_850_ = v_isSharedCheck_911_;
goto v_resetjp_848_;
}
else
{
lean_inc(v_toSeqRight_847_);
lean_inc(v_toSeqLeft_846_);
lean_inc(v_toSeq_845_);
lean_inc(v_toFunctor_844_);
lean_dec(v_toApplicative_840_);
v___x_849_ = lean_box(0);
v_isShared_850_ = v_isSharedCheck_911_;
goto v_resetjp_848_;
}
v_resetjp_848_:
{
lean_object* v___f_851_; lean_object* v___f_852_; lean_object* v___f_853_; lean_object* v___f_854_; lean_object* v___x_855_; lean_object* v___f_856_; lean_object* v___f_857_; lean_object* v___f_858_; lean_object* v___x_860_; 
v___f_851_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__4));
v___f_852_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__5));
lean_inc_ref(v_toFunctor_844_);
v___f_853_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_853_, 0, v_toFunctor_844_);
v___f_854_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_854_, 0, v_toFunctor_844_);
v___x_855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_855_, 0, v___f_853_);
lean_ctor_set(v___x_855_, 1, v___f_854_);
v___f_856_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_856_, 0, v_toSeqRight_847_);
v___f_857_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_857_, 0, v_toSeqLeft_846_);
v___f_858_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_858_, 0, v_toSeq_845_);
if (v_isShared_850_ == 0)
{
lean_ctor_set(v___x_849_, 4, v___f_856_);
lean_ctor_set(v___x_849_, 3, v___f_857_);
lean_ctor_set(v___x_849_, 2, v___f_858_);
lean_ctor_set(v___x_849_, 1, v___f_851_);
lean_ctor_set(v___x_849_, 0, v___x_855_);
v___x_860_ = v___x_849_;
goto v_reusejp_859_;
}
else
{
lean_object* v_reuseFailAlloc_910_; 
v_reuseFailAlloc_910_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_910_, 0, v___x_855_);
lean_ctor_set(v_reuseFailAlloc_910_, 1, v___f_851_);
lean_ctor_set(v_reuseFailAlloc_910_, 2, v___f_858_);
lean_ctor_set(v_reuseFailAlloc_910_, 3, v___f_857_);
lean_ctor_set(v_reuseFailAlloc_910_, 4, v___f_856_);
v___x_860_ = v_reuseFailAlloc_910_;
goto v_reusejp_859_;
}
v_reusejp_859_:
{
lean_object* v___x_862_; 
if (v_isShared_843_ == 0)
{
lean_ctor_set(v___x_842_, 1, v___f_852_);
lean_ctor_set(v___x_842_, 0, v___x_860_);
v___x_862_ = v___x_842_;
goto v_reusejp_861_;
}
else
{
lean_object* v_reuseFailAlloc_909_; 
v_reuseFailAlloc_909_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_909_, 0, v___x_860_);
lean_ctor_set(v_reuseFailAlloc_909_, 1, v___f_852_);
v___x_862_ = v_reuseFailAlloc_909_;
goto v_reusejp_861_;
}
v_reusejp_861_:
{
lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v_toApplicative_870_; lean_object* v_toFunctor_871_; lean_object* v_toSeq_872_; lean_object* v_toSeqLeft_873_; lean_object* v_toSeqRight_874_; lean_object* v___f_875_; lean_object* v___f_876_; lean_object* v___x_877_; lean_object* v___f_878_; lean_object* v___f_879_; lean_object* v___f_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___f_886_; lean_object* v___f_887_; lean_object* v___x_888_; lean_object* v___f_889_; lean_object* v___f_890_; lean_object* v___x_891_; lean_object* v___f_892_; lean_object* v___f_893_; lean_object* v___x_894_; lean_object* v___f_895_; lean_object* v___f_896_; lean_object* v___x_897_; lean_object* v___f_898_; lean_object* v___f_899_; lean_object* v___x_900_; lean_object* v_toApplicative_901_; lean_object* v_toBind_902_; lean_object* v___f_903_; lean_object* v___f_904_; lean_object* v___f_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; 
v___x_863_ = l_StateRefT_x27_instMonad___redArg(v___x_862_);
v___x_864_ = l_ReaderT_instMonad___redArg(v___x_863_);
v___x_865_ = l_StateRefT_x27_instMonad___redArg(v___x_864_);
v___x_866_ = l_ReaderT_instMonad___redArg(v___x_865_);
lean_inc_ref(v___x_866_);
v___x_867_ = l_ReaderT_instMonad___redArg(v___x_866_);
v___x_868_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___closed__0, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___closed__0);
v___x_869_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___closed__1);
v_toApplicative_870_ = lean_ctor_get(v___x_823_, 0);
v_toFunctor_871_ = lean_ctor_get(v_toApplicative_870_, 0);
v_toSeq_872_ = lean_ctor_get(v_toApplicative_870_, 2);
v_toSeqLeft_873_ = lean_ctor_get(v_toApplicative_870_, 3);
v_toSeqRight_874_ = lean_ctor_get(v_toApplicative_870_, 4);
lean_inc_ref_n(v_toFunctor_871_, 2);
v___f_875_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_875_, 0, v_toFunctor_871_);
v___f_876_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_876_, 0, v_toFunctor_871_);
v___x_877_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_877_, 0, v___f_875_);
lean_ctor_set(v___x_877_, 1, v___f_876_);
lean_inc(v_toSeqRight_874_);
v___f_878_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_878_, 0, v_toSeqRight_874_);
lean_inc(v_toSeqLeft_873_);
v___f_879_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_879_, 0, v_toSeqLeft_873_);
lean_inc(v_toSeq_872_);
v___f_880_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_880_, 0, v_toSeq_872_);
v___x_881_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_881_, 0, v___x_877_);
lean_ctor_set(v___x_881_, 1, v___f_829_);
lean_ctor_set(v___x_881_, 2, v___f_880_);
lean_ctor_set(v___x_881_, 3, v___f_879_);
lean_ctor_set(v___x_881_, 4, v___f_878_);
v___x_882_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_882_, 0, v___x_881_);
lean_ctor_set(v___x_882_, 1, v___f_830_);
v___x_883_ = l_StateRefT_x27_instMonad___redArg(v___x_882_);
v___x_884_ = lean_alloc_closure((void*)(l_ReaderT_pure___boxed), 6, 3);
lean_closure_set(v___x_884_, 0, lean_box(0));
lean_closure_set(v___x_884_, 1, lean_box(0));
lean_closure_set(v___x_884_, 2, v___x_883_);
v___x_885_ = l_instMonadControlTOfPure___redArg(v___x_884_);
lean_inc_ref(v___x_885_);
v___f_886_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_886_, 0, v___x_869_);
lean_closure_set(v___f_886_, 1, v___x_885_);
v___f_887_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_887_, 0, v___x_869_);
lean_closure_set(v___f_887_, 1, v___x_885_);
v___x_888_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_888_, 0, v___f_886_);
lean_ctor_set(v___x_888_, 1, v___f_887_);
lean_inc_ref(v___x_888_);
v___f_889_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_889_, 0, v___x_868_);
lean_closure_set(v___f_889_, 1, v___x_888_);
v___f_890_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_890_, 0, v___x_868_);
lean_closure_set(v___f_890_, 1, v___x_888_);
v___x_891_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_891_, 0, v___f_889_);
lean_ctor_set(v___x_891_, 1, v___f_890_);
lean_inc_ref(v___x_891_);
v___f_892_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_892_, 0, v___x_869_);
lean_closure_set(v___f_892_, 1, v___x_891_);
v___f_893_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_893_, 0, v___x_869_);
lean_closure_set(v___f_893_, 1, v___x_891_);
v___x_894_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_894_, 0, v___f_892_);
lean_ctor_set(v___x_894_, 1, v___f_893_);
lean_inc_ref(v___x_894_);
v___f_895_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_895_, 0, v___x_868_);
lean_closure_set(v___f_895_, 1, v___x_894_);
v___f_896_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_896_, 0, v___x_868_);
lean_closure_set(v___f_896_, 1, v___x_894_);
v___x_897_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_897_, 0, v___f_895_);
lean_ctor_set(v___x_897_, 1, v___f_896_);
lean_inc_ref(v___x_897_);
v___f_898_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_898_, 0, v___x_868_);
lean_closure_set(v___f_898_, 1, v___x_897_);
v___f_899_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_899_, 0, v___x_868_);
lean_closure_set(v___f_899_, 1, v___x_897_);
v___x_900_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_900_, 0, v___f_898_);
lean_ctor_set(v___x_900_, 1, v___f_899_);
v_toApplicative_901_ = lean_ctor_get(v_inst_818_, 0);
lean_inc_ref(v_toApplicative_901_);
v_toBind_902_ = lean_ctor_get(v_inst_818_, 1);
lean_inc_n(v_toBind_902_, 3);
lean_dec_ref(v_inst_818_);
v___f_903_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___closed__2));
lean_inc_n(v_inst_820_, 2);
lean_inc_n(v_a_822_, 3);
v___f_904_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__3___boxed), 5, 4);
lean_closure_set(v___f_904_, 0, v_toApplicative_901_);
lean_closure_set(v___f_904_, 1, v_a_822_);
lean_closure_set(v___f_904_, 2, v_inst_820_);
lean_closure_set(v___f_904_, 3, v_toBind_902_);
v___f_905_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___lam__7___boxed), 11, 10);
lean_closure_set(v___f_905_, 0, v_x_821_);
lean_closure_set(v___f_905_, 1, v___x_900_);
lean_closure_set(v___f_905_, 2, v___x_867_);
lean_closure_set(v___f_905_, 3, v___x_866_);
lean_closure_set(v___f_905_, 4, v_inst_819_);
lean_closure_set(v___f_905_, 5, v_toBind_902_);
lean_closure_set(v___f_905_, 6, v___f_904_);
lean_closure_set(v___f_905_, 7, v_a_822_);
lean_closure_set(v___f_905_, 8, v___f_903_);
lean_closure_set(v___f_905_, 9, v_inst_820_);
v___x_906_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_906_, 0, lean_box(0));
lean_closure_set(v___x_906_, 1, lean_box(0));
lean_closure_set(v___x_906_, 2, v_a_822_);
v___x_907_ = lean_apply_2(v_inst_820_, lean_box(0), v___x_906_);
v___x_908_ = lean_apply_4(v_toBind_902_, lean_box(0), lean_box(0), v___x_907_, v___f_905_);
return v___x_908_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg___boxed(lean_object* v_inst_915_, lean_object* v_inst_916_, lean_object* v_inst_917_, lean_object* v_x_918_, lean_object* v_a_919_){
_start:
{
lean_object* v_res_920_; 
v_res_920_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg(v_inst_915_, v_inst_916_, v_inst_917_, v_x_918_, v_a_919_);
lean_dec(v_a_919_);
return v_res_920_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM(lean_object* v_00_u03c3_921_, lean_object* v_m_922_, lean_object* v_inst_923_, lean_object* v_inst_924_, lean_object* v_inst_925_, lean_object* v_inst_926_, lean_object* v_00_u03b1_927_, lean_object* v_x_928_, lean_object* v_a_929_){
_start:
{
lean_object* v___x_930_; 
v___x_930_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg(v_inst_924_, v_inst_925_, v_inst_926_, v_x_928_, v_a_929_);
return v___x_930_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___boxed(lean_object* v_00_u03c3_931_, lean_object* v_m_932_, lean_object* v_inst_933_, lean_object* v_inst_934_, lean_object* v_inst_935_, lean_object* v_inst_936_, lean_object* v_00_u03b1_937_, lean_object* v_x_938_, lean_object* v_a_939_){
_start:
{
lean_object* v_res_940_; 
v_res_940_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM(v_00_u03c3_931_, v_m_932_, v_inst_933_, v_inst_934_, v_inst_935_, v_inst_936_, v_00_u03b1_937_, v_x_938_, v_a_939_);
lean_dec(v_a_939_);
return v_res_940_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__0(lean_object* v_x_941_){
_start:
{
lean_object* v_bvExpr_942_; 
v_bvExpr_942_ = lean_ctor_get(v_x_941_, 0);
lean_inc_ref(v_bvExpr_942_);
return v_bvExpr_942_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__0___boxed(lean_object* v_x_943_){
_start:
{
lean_object* v_res_944_; 
v_res_944_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__0(v_x_943_);
lean_dec_ref(v_x_943_);
return v_res_944_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1(lean_object* v___f_964_, lean_object* v_____x_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_, lean_object* v___y_976_){
_start:
{
lean_object* v_fst_978_; lean_object* v_snd_979_; lean_object* v___x_980_; lean_object* v___x_981_; size_t v_sz_982_; size_t v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; 
v_fst_978_ = lean_ctor_get(v_____x_965_, 0);
lean_inc(v_fst_978_);
v_snd_979_ = lean_ctor_get(v_____x_965_, 1);
lean_inc(v_snd_979_);
lean_dec_ref(v_____x_965_);
v___x_980_ = l_Array_append___redArg(v_snd_979_, v_fst_978_);
lean_dec(v_fst_978_);
v___x_981_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___closed__9));
v_sz_982_ = lean_array_size(v___x_980_);
v___x_983_ = ((size_t)0ULL);
v___x_984_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_981_, v___f_964_, v_sz_982_, v___x_983_, v___x_980_);
v___x_985_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_985_, 0, v___x_984_);
return v___x_985_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1___boxed(lean_object* v___f_986_, lean_object* v_____x_987_, lean_object* v___y_988_, lean_object* v___y_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_){
_start:
{
lean_object* v_res_1000_; 
v_res_1000_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__1(v___f_986_, v_____x_987_, v___y_988_, v___y_989_, v___y_990_, v___y_991_, v___y_992_, v___y_993_, v___y_994_, v___y_995_, v___y_996_, v___y_997_, v___y_998_);
lean_dec(v___y_998_);
lean_dec_ref(v___y_997_);
lean_dec(v___y_996_);
lean_dec_ref(v___y_995_);
lean_dec(v___y_994_);
lean_dec_ref(v___y_993_);
lean_dec(v___y_992_);
lean_dec_ref(v___y_991_);
lean_dec(v___y_990_);
lean_dec(v___y_989_);
lean_dec_ref(v___y_988_);
return v_res_1000_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__4(void){
_start:
{
lean_object* v___x_1006_; lean_object* v___x_1007_; 
v___x_1006_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__3));
v___x_1007_ = l_Lean_stringToMessageData(v___x_1006_);
return v___x_1007_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2(lean_object* v___x_1008_, lean_object* v___x_1009_, lean_object* v_hyp_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_){
_start:
{
lean_object* v___x_1024_; lean_object* v___x_1025_; 
v___x_1024_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__0));
v___x_1025_ = l_Lean_Core_checkSystem(v___x_1024_, v___y_1021_, v___y_1022_);
if (lean_obj_tag(v___x_1025_) == 0)
{
lean_object* v___x_1027_; uint8_t v_isShared_1028_; uint8_t v_isSharedCheck_1043_; 
v_isSharedCheck_1043_ = !lean_is_exclusive(v___x_1025_);
if (v_isSharedCheck_1043_ == 0)
{
lean_object* v_unused_1044_; 
v_unused_1044_ = lean_ctor_get(v___x_1025_, 0);
lean_dec(v_unused_1044_);
v___x_1027_ = v___x_1025_;
v_isShared_1028_ = v_isSharedCheck_1043_;
goto v_resetjp_1026_;
}
else
{
lean_dec(v___x_1025_);
v___x_1027_ = lean_box(0);
v_isShared_1028_ = v_isSharedCheck_1043_;
goto v_resetjp_1026_;
}
v_resetjp_1026_:
{
lean_object* v_type_1029_; lean_object* v___x_1030_; uint8_t v___x_1031_; 
v_type_1029_ = lean_ctor_get(v_hyp_1010_, 1);
lean_inc_ref(v_type_1029_);
v___x_1030_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__2));
v___x_1031_ = l_Lean_Expr_isConstOf(v_type_1029_, v___x_1030_);
if (v___x_1031_ == 0)
{
lean_object* v___x_1032_; 
lean_del_object(v___x_1027_);
v___x_1032_ = l_Lean_Meta_Tactic_BVDecide_SatAtBVLogical_of(v_hyp_1010_, v___y_1011_, v___y_1012_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_, v___y_1022_);
if (lean_obj_tag(v___x_1032_) == 0)
{
lean_object* v_a_1033_; 
v_a_1033_ = lean_ctor_get(v___x_1032_, 0);
if (lean_obj_tag(v_a_1033_) == 1)
{
lean_dec_ref(v_type_1029_);
lean_dec_ref(v___x_1009_);
lean_dec_ref(v___x_1008_);
return v___x_1032_;
}
else
{
lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_3557__overap_1037_; lean_object* v___x_1038_; 
lean_dec_ref_known(v___x_1032_, 1);
v___x_1034_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__4, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___closed__4);
v___x_1035_ = l_Lean_MessageData_ofExpr(v_type_1029_);
v___x_1036_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1036_, 0, v___x_1034_);
lean_ctor_set(v___x_1036_, 1, v___x_1035_);
v___x_3557__overap_1037_ = l_Lean_throwError___redArg(v___x_1008_, v___x_1009_, v___x_1036_);
lean_inc(v___y_1022_);
lean_inc_ref(v___y_1021_);
lean_inc(v___y_1020_);
lean_inc_ref(v___y_1019_);
lean_inc(v___y_1018_);
lean_inc_ref(v___y_1017_);
lean_inc(v___y_1016_);
lean_inc_ref(v___y_1015_);
lean_inc(v___y_1014_);
lean_inc(v___y_1013_);
lean_inc_ref(v___y_1012_);
lean_inc(v___y_1011_);
v___x_1038_ = lean_apply_13(v___x_3557__overap_1037_, v___y_1011_, v___y_1012_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_, v___y_1022_, lean_box(0));
return v___x_1038_;
}
}
else
{
lean_dec_ref(v_type_1029_);
lean_dec_ref(v___x_1009_);
lean_dec_ref(v___x_1008_);
return v___x_1032_;
}
}
else
{
lean_object* v___x_1039_; lean_object* v___x_1041_; 
lean_dec_ref(v_type_1029_);
lean_dec_ref(v_hyp_1010_);
lean_dec_ref(v___x_1009_);
lean_dec_ref(v___x_1008_);
v___x_1039_ = lean_box(0);
if (v_isShared_1028_ == 0)
{
lean_ctor_set(v___x_1027_, 0, v___x_1039_);
v___x_1041_ = v___x_1027_;
goto v_reusejp_1040_;
}
else
{
lean_object* v_reuseFailAlloc_1042_; 
v_reuseFailAlloc_1042_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1042_, 0, v___x_1039_);
v___x_1041_ = v_reuseFailAlloc_1042_;
goto v_reusejp_1040_;
}
v_reusejp_1040_:
{
return v___x_1041_;
}
}
}
}
else
{
lean_object* v_a_1045_; lean_object* v___x_1047_; uint8_t v_isShared_1048_; uint8_t v_isSharedCheck_1052_; 
lean_dec_ref(v_hyp_1010_);
lean_dec_ref(v___x_1009_);
lean_dec_ref(v___x_1008_);
v_a_1045_ = lean_ctor_get(v___x_1025_, 0);
v_isSharedCheck_1052_ = !lean_is_exclusive(v___x_1025_);
if (v_isSharedCheck_1052_ == 0)
{
v___x_1047_ = v___x_1025_;
v_isShared_1048_ = v_isSharedCheck_1052_;
goto v_resetjp_1046_;
}
else
{
lean_inc(v_a_1045_);
lean_dec(v___x_1025_);
v___x_1047_ = lean_box(0);
v_isShared_1048_ = v_isSharedCheck_1052_;
goto v_resetjp_1046_;
}
v_resetjp_1046_:
{
lean_object* v___x_1050_; 
if (v_isShared_1048_ == 0)
{
v___x_1050_ = v___x_1047_;
goto v_reusejp_1049_;
}
else
{
lean_object* v_reuseFailAlloc_1051_; 
v_reuseFailAlloc_1051_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1051_, 0, v_a_1045_);
v___x_1050_ = v_reuseFailAlloc_1051_;
goto v_reusejp_1049_;
}
v_reusejp_1049_:
{
return v___x_1050_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___boxed(lean_object* v___x_1053_, lean_object* v___x_1054_, lean_object* v_hyp_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_){
_start:
{
lean_object* v_res_1069_; 
v_res_1069_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2(v___x_1053_, v___x_1054_, v_hyp_1055_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_);
lean_dec(v___y_1067_);
lean_dec_ref(v___y_1066_);
lean_dec(v___y_1065_);
lean_dec_ref(v___y_1064_);
lean_dec(v___y_1063_);
lean_dec_ref(v___y_1062_);
lean_dec(v___y_1061_);
lean_dec_ref(v___y_1060_);
lean_dec(v___y_1059_);
lean_dec(v___y_1058_);
lean_dec_ref(v___y_1057_);
lean_dec(v___y_1056_);
return v_res_1069_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__2(void){
_start:
{
lean_object* v___x_1072_; lean_object* v___f_1073_; 
v___x_1072_ = l_Lean_instMonadExceptOfExceptionCoreM;
v___f_1073_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1073_, 0, v___x_1072_);
return v___f_1073_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__3(void){
_start:
{
lean_object* v___x_1074_; lean_object* v___f_1075_; 
v___x_1074_ = l_Lean_instMonadExceptOfExceptionCoreM;
v___f_1075_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1075_, 0, v___x_1074_);
return v___f_1075_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__4(void){
_start:
{
lean_object* v___f_1076_; lean_object* v___f_1077_; lean_object* v___x_1078_; 
v___f_1076_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__3, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__3);
v___f_1077_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__2);
v___x_1078_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1078_, 0, v___f_1077_);
lean_ctor_set(v___x_1078_, 1, v___f_1076_);
return v___x_1078_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__5(void){
_start:
{
lean_object* v___x_1079_; lean_object* v___f_1080_; 
v___x_1079_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__4, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__4);
v___f_1080_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1080_, 0, v___x_1079_);
return v___f_1080_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__6(void){
_start:
{
lean_object* v___x_1081_; lean_object* v___f_1082_; 
v___x_1081_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__4, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__4);
v___f_1082_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1082_, 0, v___x_1081_);
return v___f_1082_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__7(void){
_start:
{
lean_object* v___f_1083_; lean_object* v___f_1084_; lean_object* v___x_1085_; 
v___f_1083_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__6, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__6_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__6);
v___f_1084_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__5, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__5_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__5);
v___x_1085_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1085_, 0, v___f_1084_);
lean_ctor_set(v___x_1085_, 1, v___f_1083_);
return v___x_1085_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__8(void){
_start:
{
lean_object* v___x_1086_; lean_object* v___f_1087_; 
v___x_1086_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__7, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__7);
v___f_1087_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1087_, 0, v___x_1086_);
return v___f_1087_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__9(void){
_start:
{
lean_object* v___x_1088_; lean_object* v___f_1089_; 
v___x_1088_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__7, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__7);
v___f_1089_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1089_, 0, v___x_1088_);
return v___f_1089_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__10(void){
_start:
{
lean_object* v___f_1090_; lean_object* v___f_1091_; lean_object* v___x_1092_; 
v___f_1090_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__9, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__9_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__9);
v___f_1091_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__8, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__8_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__8);
v___x_1092_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1092_, 0, v___f_1091_);
lean_ctor_set(v___x_1092_, 1, v___f_1090_);
return v___x_1092_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__11(void){
_start:
{
lean_object* v___x_1093_; lean_object* v___f_1094_; 
v___x_1093_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__10, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__10);
v___f_1094_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1094_, 0, v___x_1093_);
return v___f_1094_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__12(void){
_start:
{
lean_object* v___x_1095_; lean_object* v___f_1096_; 
v___x_1095_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__10, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__10);
v___f_1096_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1096_, 0, v___x_1095_);
return v___f_1096_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__13(void){
_start:
{
lean_object* v___f_1097_; lean_object* v___f_1098_; lean_object* v___x_1099_; 
v___f_1097_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__12, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__12_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__12);
v___f_1098_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__11, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__11_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__11);
v___x_1099_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1099_, 0, v___f_1098_);
lean_ctor_set(v___x_1099_, 1, v___f_1097_);
return v___x_1099_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__14(void){
_start:
{
lean_object* v___x_1100_; lean_object* v___f_1101_; 
v___x_1100_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__13, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__13_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__13);
v___f_1101_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1101_, 0, v___x_1100_);
return v___f_1101_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__15(void){
_start:
{
lean_object* v___x_1102_; lean_object* v___f_1103_; 
v___x_1102_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__13, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__13_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__13);
v___f_1103_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1103_, 0, v___x_1102_);
return v___f_1103_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__16(void){
_start:
{
lean_object* v___f_1104_; lean_object* v___f_1105_; lean_object* v___x_1106_; 
v___f_1104_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__15, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__15_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__15);
v___f_1105_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__14, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__14_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__14);
v___x_1106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1106_, 0, v___f_1105_);
lean_ctor_set(v___x_1106_, 1, v___f_1104_);
return v___x_1106_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__17(void){
_start:
{
lean_object* v___x_1107_; lean_object* v___f_1108_; 
v___x_1107_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__16, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__16_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__16);
v___f_1108_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1108_, 0, v___x_1107_);
return v___f_1108_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__18(void){
_start:
{
lean_object* v___x_1109_; lean_object* v___f_1110_; 
v___x_1109_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__16, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__16_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__16);
v___f_1110_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1110_, 0, v___x_1109_);
return v___f_1110_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__19(void){
_start:
{
lean_object* v___f_1111_; lean_object* v___f_1112_; lean_object* v___x_1113_; 
v___f_1111_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__18, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__18_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__18);
v___f_1112_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__17, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__17_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__17);
v___x_1113_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1113_, 0, v___f_1112_);
lean_ctor_set(v___x_1113_, 1, v___f_1111_);
return v___x_1113_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__20(void){
_start:
{
lean_object* v___x_1114_; lean_object* v___f_1115_; 
v___x_1114_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__19, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__19_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__19);
v___f_1115_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1115_, 0, v___x_1114_);
return v___f_1115_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__21(void){
_start:
{
lean_object* v___x_1116_; lean_object* v___f_1117_; 
v___x_1116_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__19, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__19_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__19);
v___f_1117_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1117_, 0, v___x_1116_);
return v___f_1117_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__22(void){
_start:
{
lean_object* v___f_1118_; lean_object* v___f_1119_; lean_object* v___x_1120_; 
v___f_1118_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__21, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__21_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__21);
v___f_1119_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__20, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__20_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__20);
v___x_1120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1120_, 0, v___f_1119_);
lean_ctor_set(v___x_1120_, 1, v___f_1118_);
return v___x_1120_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__23(void){
_start:
{
lean_object* v___x_1121_; lean_object* v___f_1122_; 
v___x_1121_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__22, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__22_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__22);
v___f_1122_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1122_, 0, v___x_1121_);
return v___f_1122_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__24(void){
_start:
{
lean_object* v___x_1123_; lean_object* v___f_1124_; 
v___x_1123_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__22, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__22_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__22);
v___f_1124_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1124_, 0, v___x_1123_);
return v___f_1124_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__25(void){
_start:
{
lean_object* v___f_1125_; lean_object* v___f_1126_; lean_object* v___x_1127_; 
v___f_1125_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__24, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__24_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__24);
v___f_1126_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__23, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__23_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__23);
v___x_1127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1127_, 0, v___f_1126_);
lean_ctor_set(v___x_1127_, 1, v___f_1125_);
return v___x_1127_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__26(void){
_start:
{
lean_object* v___x_1128_; lean_object* v___f_1129_; 
v___x_1128_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__25, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__25_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__25);
v___f_1129_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1129_, 0, v___x_1128_);
return v___f_1129_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__27(void){
_start:
{
lean_object* v___x_1130_; lean_object* v___f_1131_; 
v___x_1130_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__25, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__25_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__25);
v___f_1131_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1131_, 0, v___x_1130_);
return v___f_1131_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__28(void){
_start:
{
lean_object* v___f_1132_; lean_object* v___f_1133_; lean_object* v___x_1134_; 
v___f_1132_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__27, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__27_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__27);
v___f_1133_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__26, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__26_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__26);
v___x_1134_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1134_, 0, v___f_1133_);
lean_ctor_set(v___x_1134_, 1, v___f_1132_);
return v___x_1134_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__29(void){
_start:
{
lean_object* v___x_1135_; lean_object* v___f_1136_; 
v___x_1135_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__28, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__28_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__28);
v___f_1136_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1136_, 0, v___x_1135_);
return v___f_1136_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__30(void){
_start:
{
lean_object* v___x_1137_; lean_object* v___f_1138_; 
v___x_1137_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__28, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__28_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__28);
v___f_1138_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1138_, 0, v___x_1137_);
return v___f_1138_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__31(void){
_start:
{
lean_object* v___f_1139_; lean_object* v___f_1140_; lean_object* v___x_1141_; 
v___f_1139_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__30, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__30_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__30);
v___f_1140_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__29, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__29_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__29);
v___x_1141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1141_, 0, v___f_1140_);
lean_ctor_set(v___x_1141_, 1, v___f_1139_);
return v___x_1141_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__34(void){
_start:
{
lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; 
v___x_1144_ = l_Lean_Core_instMonadQuotationCoreM;
v___x_1145_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__0));
v___x_1146_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__32));
v___x_1147_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_1146_, v___x_1145_, v___x_1144_);
return v___x_1147_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__35(void){
_start:
{
lean_object* v___x_1148_; lean_object* v___f_1149_; lean_object* v___f_1150_; lean_object* v___x_1151_; 
v___x_1148_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__34, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__34_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__34);
v___f_1149_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__1));
v___f_1150_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__33));
v___x_1151_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_1150_, v___f_1149_, v___x_1148_);
return v___x_1151_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__36(void){
_start:
{
lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; 
v___x_1152_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__35, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__35_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__35);
v___x_1153_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__0));
v___x_1154_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__32));
v___x_1155_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_1154_, v___x_1153_, v___x_1152_);
return v___x_1155_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__37(void){
_start:
{
lean_object* v___x_1156_; lean_object* v___f_1157_; lean_object* v___f_1158_; lean_object* v___x_1159_; 
v___x_1156_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__36, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__36_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__36);
v___f_1157_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__1));
v___f_1158_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__33));
v___x_1159_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_1158_, v___f_1157_, v___x_1156_);
return v___x_1159_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__38(void){
_start:
{
lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; 
v___x_1160_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__37, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__37_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__37);
v___x_1161_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__0));
v___x_1162_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__32));
v___x_1163_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_1162_, v___x_1161_, v___x_1160_);
return v___x_1163_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__39(void){
_start:
{
lean_object* v___x_1164_; lean_object* v___f_1165_; lean_object* v___f_1166_; lean_object* v___x_1167_; 
v___x_1164_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__38, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__38_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__38);
v___f_1165_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__1));
v___f_1166_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__33));
v___x_1167_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_1166_, v___f_1165_, v___x_1164_);
return v___x_1167_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__40(void){
_start:
{
lean_object* v___x_1168_; lean_object* v___f_1169_; lean_object* v___f_1170_; lean_object* v___x_1171_; 
v___x_1168_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__39, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__39_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__39);
v___f_1169_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__1));
v___f_1170_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__33));
v___x_1171_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_1170_, v___f_1169_, v___x_1168_);
return v___x_1171_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__41(void){
_start:
{
lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; 
v___x_1172_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__40, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__40_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__40);
v___x_1173_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__0));
v___x_1174_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__32));
v___x_1175_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_1174_, v___x_1173_, v___x_1172_);
return v___x_1175_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__42(void){
_start:
{
lean_object* v___x_1176_; lean_object* v___f_1177_; lean_object* v___f_1178_; lean_object* v___x_1179_; 
v___x_1176_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__41, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__41_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__41);
v___f_1177_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__1));
v___f_1178_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__33));
v___x_1179_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_1178_, v___f_1177_, v___x_1176_);
return v___x_1179_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__43(void){
_start:
{
lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; 
v___x_1180_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__42, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__42_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__42);
v___x_1181_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__0));
v___x_1182_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__32));
v___x_1183_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_1182_, v___x_1181_, v___x_1180_);
return v___x_1183_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__46(void){
_start:
{
lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___f_1189_; 
v___x_1187_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__0));
v___x_1188_ = l_Lean_Meta_instAddMessageContextMetaM;
v___f_1189_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1189_, 0, v___x_1188_);
lean_closure_set(v___f_1189_, 1, v___x_1187_);
return v___f_1189_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__47(void){
_start:
{
lean_object* v___f_1190_; lean_object* v___f_1191_; lean_object* v___f_1192_; 
v___f_1190_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__1));
v___f_1191_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__46, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__46_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__46);
v___f_1192_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1192_, 0, v___f_1191_);
lean_closure_set(v___f_1192_, 1, v___f_1190_);
return v___f_1192_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__48(void){
_start:
{
lean_object* v___x_1193_; lean_object* v___f_1194_; lean_object* v___f_1195_; 
v___x_1193_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__0));
v___f_1194_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__47, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__47_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__47);
v___f_1195_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1195_, 0, v___f_1194_);
lean_closure_set(v___f_1195_, 1, v___x_1193_);
return v___f_1195_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__49(void){
_start:
{
lean_object* v___f_1196_; lean_object* v___f_1197_; lean_object* v___f_1198_; 
v___f_1196_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__1));
v___f_1197_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__48, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__48_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__48);
v___f_1198_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1198_, 0, v___f_1197_);
lean_closure_set(v___f_1198_, 1, v___f_1196_);
return v___f_1198_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__50(void){
_start:
{
lean_object* v___f_1199_; lean_object* v___f_1200_; lean_object* v___f_1201_; 
v___f_1199_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__1));
v___f_1200_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__49, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__49_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__49);
v___f_1201_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1201_, 0, v___f_1200_);
lean_closure_set(v___f_1201_, 1, v___f_1199_);
return v___f_1201_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__51(void){
_start:
{
lean_object* v___x_1202_; lean_object* v___f_1203_; lean_object* v___f_1204_; 
v___x_1202_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__0));
v___f_1203_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__50, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__50_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__50);
v___f_1204_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1204_, 0, v___f_1203_);
lean_closure_set(v___f_1204_, 1, v___x_1202_);
return v___f_1204_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__52(void){
_start:
{
lean_object* v___f_1205_; lean_object* v___f_1206_; lean_object* v___f_1207_; 
v___f_1205_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__1));
v___f_1206_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__51, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__51_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__51);
v___f_1207_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1207_, 0, v___f_1206_);
lean_closure_set(v___f_1207_, 1, v___f_1205_);
return v___f_1207_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__53(void){
_start:
{
lean_object* v___x_1208_; lean_object* v___f_1209_; lean_object* v___f_1210_; 
v___x_1208_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__0));
v___f_1209_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__52, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__52_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__52);
v___f_1210_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1210_, 0, v___f_1209_);
lean_closure_set(v___f_1210_, 1, v___x_1208_);
return v___f_1210_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__55(void){
_start:
{
lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; 
v___x_1213_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___lam__0___closed__1);
v___x_1214_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__54));
v___x_1215_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1215_, 0, v___x_1214_);
lean_ctor_set(v___x_1215_, 1, v___x_1213_);
lean_ctor_set(v___x_1215_, 2, v___x_1213_);
lean_ctor_set(v___x_1215_, 3, v___x_1213_);
return v___x_1215_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg(lean_object* v_inst_1216_, lean_object* v_inst_1217_, lean_object* v_inst_1218_, lean_object* v_hyps_1219_, lean_object* v_a_1220_){
_start:
{
lean_object* v___x_1221_; lean_object* v_toApplicative_1222_; lean_object* v_toFunctor_1223_; lean_object* v_toSeq_1224_; lean_object* v_toSeqLeft_1225_; lean_object* v_toSeqRight_1226_; lean_object* v___f_1227_; lean_object* v___f_1228_; lean_object* v___f_1229_; lean_object* v___f_1230_; lean_object* v___x_1231_; lean_object* v___f_1232_; lean_object* v___f_1233_; lean_object* v___f_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v_toApplicative_1238_; lean_object* v___x_1240_; uint8_t v_isShared_1241_; uint8_t v_isSharedCheck_1288_; 
v___x_1221_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__1);
v_toApplicative_1222_ = lean_ctor_get(v___x_1221_, 0);
v_toFunctor_1223_ = lean_ctor_get(v_toApplicative_1222_, 0);
v_toSeq_1224_ = lean_ctor_get(v_toApplicative_1222_, 2);
v_toSeqLeft_1225_ = lean_ctor_get(v_toApplicative_1222_, 3);
v_toSeqRight_1226_ = lean_ctor_get(v_toApplicative_1222_, 4);
v___f_1227_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__2));
v___f_1228_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_1223_, 2);
v___f_1229_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1229_, 0, v_toFunctor_1223_);
v___f_1230_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1230_, 0, v_toFunctor_1223_);
v___x_1231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1231_, 0, v___f_1229_);
lean_ctor_set(v___x_1231_, 1, v___f_1230_);
lean_inc(v_toSeqRight_1226_);
v___f_1232_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1232_, 0, v_toSeqRight_1226_);
lean_inc(v_toSeqLeft_1225_);
v___f_1233_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1233_, 0, v_toSeqLeft_1225_);
lean_inc(v_toSeq_1224_);
v___f_1234_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1234_, 0, v_toSeq_1224_);
v___x_1235_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1235_, 0, v___x_1231_);
lean_ctor_set(v___x_1235_, 1, v___f_1227_);
lean_ctor_set(v___x_1235_, 2, v___f_1234_);
lean_ctor_set(v___x_1235_, 3, v___f_1233_);
lean_ctor_set(v___x_1235_, 4, v___f_1232_);
v___x_1236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1236_, 0, v___x_1235_);
lean_ctor_set(v___x_1236_, 1, v___f_1228_);
v___x_1237_ = l_StateRefT_x27_instMonad___redArg(v___x_1236_);
v_toApplicative_1238_ = lean_ctor_get(v___x_1237_, 0);
v_isSharedCheck_1288_ = !lean_is_exclusive(v___x_1237_);
if (v_isSharedCheck_1288_ == 0)
{
lean_object* v_unused_1289_; 
v_unused_1289_ = lean_ctor_get(v___x_1237_, 1);
lean_dec(v_unused_1289_);
v___x_1240_ = v___x_1237_;
v_isShared_1241_ = v_isSharedCheck_1288_;
goto v_resetjp_1239_;
}
else
{
lean_inc(v_toApplicative_1238_);
lean_dec(v___x_1237_);
v___x_1240_ = lean_box(0);
v_isShared_1241_ = v_isSharedCheck_1288_;
goto v_resetjp_1239_;
}
v_resetjp_1239_:
{
lean_object* v_toFunctor_1242_; lean_object* v_toSeq_1243_; lean_object* v_toSeqLeft_1244_; lean_object* v_toSeqRight_1245_; lean_object* v___x_1247_; uint8_t v_isShared_1248_; uint8_t v_isSharedCheck_1286_; 
v_toFunctor_1242_ = lean_ctor_get(v_toApplicative_1238_, 0);
v_toSeq_1243_ = lean_ctor_get(v_toApplicative_1238_, 2);
v_toSeqLeft_1244_ = lean_ctor_get(v_toApplicative_1238_, 3);
v_toSeqRight_1245_ = lean_ctor_get(v_toApplicative_1238_, 4);
v_isSharedCheck_1286_ = !lean_is_exclusive(v_toApplicative_1238_);
if (v_isSharedCheck_1286_ == 0)
{
lean_object* v_unused_1287_; 
v_unused_1287_ = lean_ctor_get(v_toApplicative_1238_, 1);
lean_dec(v_unused_1287_);
v___x_1247_ = v_toApplicative_1238_;
v_isShared_1248_ = v_isSharedCheck_1286_;
goto v_resetjp_1246_;
}
else
{
lean_inc(v_toSeqRight_1245_);
lean_inc(v_toSeqLeft_1244_);
lean_inc(v_toSeq_1243_);
lean_inc(v_toFunctor_1242_);
lean_dec(v_toApplicative_1238_);
v___x_1247_ = lean_box(0);
v_isShared_1248_ = v_isSharedCheck_1286_;
goto v_resetjp_1246_;
}
v_resetjp_1246_:
{
lean_object* v___f_1249_; lean_object* v___f_1250_; lean_object* v___f_1251_; lean_object* v___f_1252_; lean_object* v___x_1253_; lean_object* v___f_1254_; lean_object* v___f_1255_; lean_object* v___f_1256_; lean_object* v___x_1258_; 
v___f_1249_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__4));
v___f_1250_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__5));
lean_inc_ref(v_toFunctor_1242_);
v___f_1251_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1251_, 0, v_toFunctor_1242_);
v___f_1252_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1252_, 0, v_toFunctor_1242_);
v___x_1253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1253_, 0, v___f_1251_);
lean_ctor_set(v___x_1253_, 1, v___f_1252_);
v___f_1254_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1254_, 0, v_toSeqRight_1245_);
v___f_1255_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1255_, 0, v_toSeqLeft_1244_);
v___f_1256_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1256_, 0, v_toSeq_1243_);
if (v_isShared_1248_ == 0)
{
lean_ctor_set(v___x_1247_, 4, v___f_1254_);
lean_ctor_set(v___x_1247_, 3, v___f_1255_);
lean_ctor_set(v___x_1247_, 2, v___f_1256_);
lean_ctor_set(v___x_1247_, 1, v___f_1249_);
lean_ctor_set(v___x_1247_, 0, v___x_1253_);
v___x_1258_ = v___x_1247_;
goto v_reusejp_1257_;
}
else
{
lean_object* v_reuseFailAlloc_1285_; 
v_reuseFailAlloc_1285_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1285_, 0, v___x_1253_);
lean_ctor_set(v_reuseFailAlloc_1285_, 1, v___f_1249_);
lean_ctor_set(v_reuseFailAlloc_1285_, 2, v___f_1256_);
lean_ctor_set(v_reuseFailAlloc_1285_, 3, v___f_1255_);
lean_ctor_set(v_reuseFailAlloc_1285_, 4, v___f_1254_);
v___x_1258_ = v_reuseFailAlloc_1285_;
goto v_reusejp_1257_;
}
v_reusejp_1257_:
{
lean_object* v___x_1260_; 
if (v_isShared_1241_ == 0)
{
lean_ctor_set(v___x_1240_, 1, v___f_1250_);
lean_ctor_set(v___x_1240_, 0, v___x_1258_);
v___x_1260_ = v___x_1240_;
goto v_reusejp_1259_;
}
else
{
lean_object* v_reuseFailAlloc_1284_; 
v_reuseFailAlloc_1284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1284_, 0, v___x_1258_);
lean_ctor_set(v_reuseFailAlloc_1284_, 1, v___f_1250_);
v___x_1260_ = v_reuseFailAlloc_1284_;
goto v_reusejp_1259_;
}
v_reusejp_1259_:
{
lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v_toMonadRef_1271_; lean_object* v___f_1272_; lean_object* v___f_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___f_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; 
v___x_1261_ = l_StateRefT_x27_instMonad___redArg(v___x_1260_);
v___x_1262_ = l_ReaderT_instMonad___redArg(v___x_1261_);
v___x_1263_ = l_StateRefT_x27_instMonad___redArg(v___x_1262_);
v___x_1264_ = l_ReaderT_instMonad___redArg(v___x_1263_);
v___x_1265_ = l_ReaderT_instMonad___redArg(v___x_1264_);
v___x_1266_ = l_StateRefT_x27_instMonad___redArg(v___x_1265_);
lean_inc_ref(v___x_1266_);
v___x_1267_ = l_ReaderT_instMonad___redArg(v___x_1266_);
v___x_1268_ = l_StateRefT_x27_instMonad___redArg(v___x_1267_);
v___x_1269_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__31, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__31_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__31);
v___x_1270_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__43, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__43_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__43);
v_toMonadRef_1271_ = lean_ctor_get(v___x_1270_, 0);
v___f_1272_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__45));
v___f_1273_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__53, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__53_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__53);
lean_inc_ref_n(v___x_1268_, 2);
v___x_1274_ = l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg(v___f_1273_, v___x_1268_);
lean_inc_ref(v_toMonadRef_1271_);
v___x_1275_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1275_, 0, v___x_1269_);
lean_ctor_set(v___x_1275_, 1, v_toMonadRef_1271_);
lean_ctor_set(v___x_1275_, 2, v___x_1274_);
v___f_1276_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___lam__2___boxed), 16, 2);
lean_closure_set(v___f_1276_, 0, v___x_1268_);
lean_closure_set(v___f_1276_, 1, v___x_1275_);
v___x_1277_ = lean_unsigned_to_nat(0u);
v___x_1278_ = lean_array_get_size(v_hyps_1219_);
v___x_1279_ = l_Array_filterMapM___redArg(v___x_1268_, v___f_1276_, v_hyps_1219_, v___x_1277_, v___x_1278_);
v___x_1280_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__55, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__55_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___closed__55);
v___x_1281_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_LemmaM_run___boxed), 15, 3);
lean_closure_set(v___x_1281_, 0, lean_box(0));
lean_closure_set(v___x_1281_, 1, v___x_1279_);
lean_closure_set(v___x_1281_, 2, v___x_1280_);
v___x_1282_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_1282_, 0, lean_box(0));
lean_closure_set(v___x_1282_, 1, lean_box(0));
lean_closure_set(v___x_1282_, 2, v___x_1266_);
lean_closure_set(v___x_1282_, 3, lean_box(0));
lean_closure_set(v___x_1282_, 4, lean_box(0));
lean_closure_set(v___x_1282_, 5, v___x_1281_);
lean_closure_set(v___x_1282_, 6, v___f_1272_);
v___x_1283_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg(v_inst_1216_, v_inst_1217_, v_inst_1218_, v___x_1282_, v_a_1220_);
return v___x_1283_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg___boxed(lean_object* v_inst_1290_, lean_object* v_inst_1291_, lean_object* v_inst_1292_, lean_object* v_hyps_1293_, lean_object* v_a_1294_){
_start:
{
lean_object* v_res_1295_; 
v_res_1295_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg(v_inst_1290_, v_inst_1291_, v_inst_1292_, v_hyps_1293_, v_a_1294_);
lean_dec(v_a_1294_);
return v_res_1295_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized(lean_object* v_00_u03c3_1296_, lean_object* v_m_1297_, lean_object* v_inst_1298_, lean_object* v_inst_1299_, lean_object* v_inst_1300_, lean_object* v_inst_1301_, lean_object* v_hyps_1302_, lean_object* v_a_1303_){
_start:
{
lean_object* v___x_1304_; 
v___x_1304_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg(v_inst_1299_, v_inst_1300_, v_inst_1301_, v_hyps_1302_, v_a_1303_);
return v___x_1304_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___boxed(lean_object* v_00_u03c3_1305_, lean_object* v_m_1306_, lean_object* v_inst_1307_, lean_object* v_inst_1308_, lean_object* v_inst_1309_, lean_object* v_inst_1310_, lean_object* v_hyps_1311_, lean_object* v_a_1312_){
_start:
{
lean_object* v_res_1313_; 
v_res_1313_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized(v_00_u03c3_1305_, v_m_1306_, v_inst_1307_, v_inst_1308_, v_inst_1309_, v_inst_1310_, v_hyps_1311_, v_a_1312_);
lean_dec(v_a_1312_);
return v_res_1313_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushReified___redArg(lean_object* v_inst_1314_, lean_object* v_inst_1315_, lean_object* v_inst_1316_, lean_object* v_bvExprs_1317_, lean_object* v_a_1318_){
_start:
{
lean_object* v___x_1319_; lean_object* v___x_1320_; 
v___x_1319_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_BvSolverM_push___boxed), 10, 1);
lean_closure_set(v___x_1319_, 0, v_bvExprs_1317_);
v___x_1320_ = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg(v_inst_1314_, v_inst_1315_, v_inst_1316_, v___x_1319_, v_a_1318_);
return v___x_1320_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushReified___redArg___boxed(lean_object* v_inst_1321_, lean_object* v_inst_1322_, lean_object* v_inst_1323_, lean_object* v_bvExprs_1324_, lean_object* v_a_1325_){
_start:
{
lean_object* v_res_1326_; 
v_res_1326_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushReified___redArg(v_inst_1321_, v_inst_1322_, v_inst_1323_, v_bvExprs_1324_, v_a_1325_);
lean_dec(v_a_1325_);
return v_res_1326_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushReified(lean_object* v_00_u03c3_1327_, lean_object* v_m_1328_, lean_object* v_inst_1329_, lean_object* v_inst_1330_, lean_object* v_inst_1331_, lean_object* v_inst_1332_, lean_object* v_bvExprs_1333_, lean_object* v_a_1334_){
_start:
{
lean_object* v___x_1335_; 
v___x_1335_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushReified___redArg(v_inst_1330_, v_inst_1331_, v_inst_1332_, v_bvExprs_1333_, v_a_1334_);
return v___x_1335_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushReified___boxed(lean_object* v_00_u03c3_1336_, lean_object* v_m_1337_, lean_object* v_inst_1338_, lean_object* v_inst_1339_, lean_object* v_inst_1340_, lean_object* v_inst_1341_, lean_object* v_bvExprs_1342_, lean_object* v_a_1343_){
_start:
{
lean_object* v_res_1344_; 
v_res_1344_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushReified(v_00_u03c3_1336_, v_m_1337_, v_inst_1338_, v_inst_1339_, v_inst_1340_, v_inst_1341_, v_bvExprs_1342_, v_a_1343_);
lean_dec(v_a_1343_);
return v_res_1344_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized___redArg___lam__0(lean_object* v_inst_1345_, lean_object* v_inst_1346_, lean_object* v_inst_1347_, lean_object* v_a_1348_, lean_object* v_a_1349_){
_start:
{
lean_object* v___x_1350_; 
v___x_1350_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushReified___redArg(v_inst_1345_, v_inst_1346_, v_inst_1347_, v_a_1349_, v_a_1348_);
return v___x_1350_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized___redArg___lam__0___boxed(lean_object* v_inst_1351_, lean_object* v_inst_1352_, lean_object* v_inst_1353_, lean_object* v_a_1354_, lean_object* v_a_1355_){
_start:
{
lean_object* v_res_1356_; 
v_res_1356_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized___redArg___lam__0(v_inst_1351_, v_inst_1352_, v_inst_1353_, v_a_1354_, v_a_1355_);
lean_dec(v_a_1354_);
return v_res_1356_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized___redArg(lean_object* v_inst_1357_, lean_object* v_inst_1358_, lean_object* v_inst_1359_, lean_object* v_inst_1360_, lean_object* v_hyps_1361_, lean_object* v_a_1362_){
_start:
{
lean_object* v_toBind_1363_; lean_object* v___f_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; 
v_toBind_1363_ = lean_ctor_get(v_inst_1357_, 1);
lean_inc(v_toBind_1363_);
lean_inc(v_a_1362_);
lean_inc(v_inst_1360_);
lean_inc_ref(v_inst_1357_);
v___f_1364_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1364_, 0, v_inst_1357_);
lean_closure_set(v___f_1364_, 1, v_inst_1358_);
lean_closure_set(v___f_1364_, 2, v_inst_1360_);
lean_closure_set(v___f_1364_, 3, v_a_1362_);
v___x_1365_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_reifyNormalized___redArg(v_inst_1357_, v_inst_1359_, v_inst_1360_, v_hyps_1361_, v_a_1362_);
v___x_1366_ = lean_apply_4(v_toBind_1363_, lean_box(0), lean_box(0), v___x_1365_, v___f_1364_);
return v___x_1366_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized___redArg___boxed(lean_object* v_inst_1367_, lean_object* v_inst_1368_, lean_object* v_inst_1369_, lean_object* v_inst_1370_, lean_object* v_hyps_1371_, lean_object* v_a_1372_){
_start:
{
lean_object* v_res_1373_; 
v_res_1373_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized___redArg(v_inst_1367_, v_inst_1368_, v_inst_1369_, v_inst_1370_, v_hyps_1371_, v_a_1372_);
lean_dec(v_a_1372_);
return v_res_1373_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized(lean_object* v_00_u03c3_1374_, lean_object* v_m_1375_, lean_object* v_inst_1376_, lean_object* v_inst_1377_, lean_object* v_inst_1378_, lean_object* v_inst_1379_, lean_object* v_inst_1380_, lean_object* v_hyps_1381_, lean_object* v_a_1382_){
_start:
{
lean_object* v___x_1383_; 
v___x_1383_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized___redArg(v_inst_1377_, v_inst_1378_, v_inst_1379_, v_inst_1380_, v_hyps_1381_, v_a_1382_);
return v___x_1383_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized___boxed(lean_object* v_00_u03c3_1384_, lean_object* v_m_1385_, lean_object* v_inst_1386_, lean_object* v_inst_1387_, lean_object* v_inst_1388_, lean_object* v_inst_1389_, lean_object* v_inst_1390_, lean_object* v_hyps_1391_, lean_object* v_a_1392_){
_start:
{
lean_object* v_res_1393_; 
v_res_1393_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized(v_00_u03c3_1384_, v_m_1385_, v_inst_1386_, v_inst_1387_, v_inst_1388_, v_inst_1389_, v_inst_1390_, v_hyps_1391_, v_a_1392_);
lean_dec(v_a_1392_);
return v_res_1393_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__0(uint8_t v_____do__lift_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_){
_start:
{
if (v_____do__lift_1394_ == 0)
{
lean_object* v___x_1407_; lean_object* v_hypotheses_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; 
v___x_1407_ = lean_st_ref_get(v___y_1396_);
v_hypotheses_1408_ = lean_ctor_get(v___x_1407_, 3);
lean_inc_ref(v_hypotheses_1408_);
lean_dec(v___x_1407_);
v___x_1409_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1409_, 0, v_hypotheses_1408_);
v___x_1410_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1410_, 0, v___x_1409_);
return v___x_1410_;
}
else
{
lean_object* v___x_1411_; lean_object* v___x_1412_; 
v___x_1411_ = lean_box(0);
v___x_1412_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1412_, 0, v___x_1411_);
return v___x_1412_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__0___boxed(lean_object* v_____do__lift_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_){
_start:
{
uint8_t v_____do__lift_1248__boxed_1426_; lean_object* v_res_1427_; 
v_____do__lift_1248__boxed_1426_ = lean_unbox(v_____do__lift_1413_);
v_res_1427_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__0(v_____do__lift_1248__boxed_1426_, v___y_1414_, v___y_1415_, v___y_1416_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_, v___y_1421_, v___y_1422_, v___y_1423_, v___y_1424_);
lean_dec(v___y_1424_);
lean_dec_ref(v___y_1423_);
lean_dec(v___y_1422_);
lean_dec_ref(v___y_1421_);
lean_dec(v___y_1420_);
lean_dec_ref(v___y_1419_);
lean_dec(v___y_1418_);
lean_dec_ref(v___y_1417_);
lean_dec(v___y_1416_);
lean_dec(v___y_1415_);
lean_dec_ref(v___y_1414_);
return v_res_1427_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__0(void){
_start:
{
uint8_t v___x_1428_; lean_object* v___x_1429_; 
v___x_1428_ = 0;
v___x_1429_ = l_Std_Tactic_BVDecide_BVLogicalExpr_const___override(v___x_1428_);
return v___x_1429_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; 
v___x_1430_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__0, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__0);
v___x_1431_ = lean_unsigned_to_nat(1u);
v___x_1432_ = lean_mk_empty_array_with_capacity(v___x_1431_);
v___x_1433_ = lean_array_push(v___x_1432_, v___x_1430_);
return v___x_1433_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__2(void){
_start:
{
lean_object* v___x_1434_; lean_object* v___x_1435_; 
v___x_1434_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__1);
v___x_1435_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_BvSolverM_push___boxed), 10, 1);
lean_closure_set(v___x_1435_, 0, v___x_1434_);
return v___x_1435_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1(lean_object* v_inst_1436_, lean_object* v_inst_1437_, lean_object* v_inst_1438_, lean_object* v_a_1439_, lean_object* v_inst_1440_, lean_object* v_a_1441_){
_start:
{
if (lean_obj_tag(v_a_1441_) == 0)
{
lean_object* v___x_1442_; lean_object* v___x_1443_; 
lean_dec(v_inst_1440_);
v___x_1442_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__2, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___closed__2);
v___x_1443_ = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg(v_inst_1436_, v_inst_1437_, v_inst_1438_, v___x_1442_, v_a_1439_);
return v___x_1443_;
}
else
{
lean_object* v_val_1444_; lean_object* v___x_1445_; 
v_val_1444_ = lean_ctor_get(v_a_1441_, 0);
lean_inc(v_val_1444_);
lean_dec_ref_known(v_a_1441_, 1);
v___x_1445_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pushNormalized___redArg(v_inst_1436_, v_inst_1437_, v_inst_1440_, v_inst_1438_, v_val_1444_, v_a_1439_);
return v___x_1445_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___boxed(lean_object* v_inst_1446_, lean_object* v_inst_1447_, lean_object* v_inst_1448_, lean_object* v_a_1449_, lean_object* v_inst_1450_, lean_object* v_a_1451_){
_start:
{
lean_object* v_res_1452_; 
v_res_1452_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1(v_inst_1446_, v_inst_1447_, v_inst_1448_, v_a_1449_, v_inst_1450_, v_a_1451_);
lean_dec(v_a_1449_);
return v_res_1452_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg(lean_object* v_inst_1454_, lean_object* v_inst_1455_, lean_object* v_inst_1456_, lean_object* v_inst_1457_, lean_object* v_hyps_1458_, lean_object* v_a_1459_){
_start:
{
lean_object* v___x_1460_; lean_object* v_toApplicative_1461_; lean_object* v_toFunctor_1462_; lean_object* v_toSeq_1463_; lean_object* v_toSeqLeft_1464_; lean_object* v_toSeqRight_1465_; lean_object* v___f_1466_; lean_object* v___f_1467_; lean_object* v___f_1468_; lean_object* v___f_1469_; lean_object* v___x_1470_; lean_object* v___f_1471_; lean_object* v___f_1472_; lean_object* v___f_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v_toApplicative_1477_; lean_object* v___x_1479_; uint8_t v_isShared_1480_; uint8_t v_isSharedCheck_1518_; 
v___x_1460_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__1);
v_toApplicative_1461_ = lean_ctor_get(v___x_1460_, 0);
v_toFunctor_1462_ = lean_ctor_get(v_toApplicative_1461_, 0);
v_toSeq_1463_ = lean_ctor_get(v_toApplicative_1461_, 2);
v_toSeqLeft_1464_ = lean_ctor_get(v_toApplicative_1461_, 3);
v_toSeqRight_1465_ = lean_ctor_get(v_toApplicative_1461_, 4);
v___f_1466_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__2));
v___f_1467_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_1462_, 2);
v___f_1468_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1468_, 0, v_toFunctor_1462_);
v___f_1469_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1469_, 0, v_toFunctor_1462_);
v___x_1470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1470_, 0, v___f_1468_);
lean_ctor_set(v___x_1470_, 1, v___f_1469_);
lean_inc(v_toSeqRight_1465_);
v___f_1471_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1471_, 0, v_toSeqRight_1465_);
lean_inc(v_toSeqLeft_1464_);
v___f_1472_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1472_, 0, v_toSeqLeft_1464_);
lean_inc(v_toSeq_1463_);
v___f_1473_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1473_, 0, v_toSeq_1463_);
v___x_1474_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1474_, 0, v___x_1470_);
lean_ctor_set(v___x_1474_, 1, v___f_1466_);
lean_ctor_set(v___x_1474_, 2, v___f_1473_);
lean_ctor_set(v___x_1474_, 3, v___f_1472_);
lean_ctor_set(v___x_1474_, 4, v___f_1471_);
v___x_1475_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1475_, 0, v___x_1474_);
lean_ctor_set(v___x_1475_, 1, v___f_1467_);
v___x_1476_ = l_StateRefT_x27_instMonad___redArg(v___x_1475_);
v_toApplicative_1477_ = lean_ctor_get(v___x_1476_, 0);
v_isSharedCheck_1518_ = !lean_is_exclusive(v___x_1476_);
if (v_isSharedCheck_1518_ == 0)
{
lean_object* v_unused_1519_; 
v_unused_1519_ = lean_ctor_get(v___x_1476_, 1);
lean_dec(v_unused_1519_);
v___x_1479_ = v___x_1476_;
v_isShared_1480_ = v_isSharedCheck_1518_;
goto v_resetjp_1478_;
}
else
{
lean_inc(v_toApplicative_1477_);
lean_dec(v___x_1476_);
v___x_1479_ = lean_box(0);
v_isShared_1480_ = v_isSharedCheck_1518_;
goto v_resetjp_1478_;
}
v_resetjp_1478_:
{
lean_object* v_toFunctor_1481_; lean_object* v_toSeq_1482_; lean_object* v_toSeqLeft_1483_; lean_object* v_toSeqRight_1484_; lean_object* v___x_1486_; uint8_t v_isShared_1487_; uint8_t v_isSharedCheck_1516_; 
v_toFunctor_1481_ = lean_ctor_get(v_toApplicative_1477_, 0);
v_toSeq_1482_ = lean_ctor_get(v_toApplicative_1477_, 2);
v_toSeqLeft_1483_ = lean_ctor_get(v_toApplicative_1477_, 3);
v_toSeqRight_1484_ = lean_ctor_get(v_toApplicative_1477_, 4);
v_isSharedCheck_1516_ = !lean_is_exclusive(v_toApplicative_1477_);
if (v_isSharedCheck_1516_ == 0)
{
lean_object* v_unused_1517_; 
v_unused_1517_ = lean_ctor_get(v_toApplicative_1477_, 1);
lean_dec(v_unused_1517_);
v___x_1486_ = v_toApplicative_1477_;
v_isShared_1487_ = v_isSharedCheck_1516_;
goto v_resetjp_1485_;
}
else
{
lean_inc(v_toSeqRight_1484_);
lean_inc(v_toSeqLeft_1483_);
lean_inc(v_toSeq_1482_);
lean_inc(v_toFunctor_1481_);
lean_dec(v_toApplicative_1477_);
v___x_1486_ = lean_box(0);
v_isShared_1487_ = v_isSharedCheck_1516_;
goto v_resetjp_1485_;
}
v_resetjp_1485_:
{
lean_object* v___f_1488_; lean_object* v___f_1489_; lean_object* v___f_1490_; lean_object* v___f_1491_; lean_object* v___x_1492_; lean_object* v___f_1493_; lean_object* v___f_1494_; lean_object* v___f_1495_; lean_object* v___x_1497_; 
v___f_1488_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__4));
v___f_1489_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg___closed__5));
lean_inc_ref(v_toFunctor_1481_);
v___f_1490_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1490_, 0, v_toFunctor_1481_);
v___f_1491_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1491_, 0, v_toFunctor_1481_);
v___x_1492_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1492_, 0, v___f_1490_);
lean_ctor_set(v___x_1492_, 1, v___f_1491_);
v___f_1493_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1493_, 0, v_toSeqRight_1484_);
v___f_1494_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1494_, 0, v_toSeqLeft_1483_);
v___f_1495_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1495_, 0, v_toSeq_1482_);
if (v_isShared_1487_ == 0)
{
lean_ctor_set(v___x_1486_, 4, v___f_1493_);
lean_ctor_set(v___x_1486_, 3, v___f_1494_);
lean_ctor_set(v___x_1486_, 2, v___f_1495_);
lean_ctor_set(v___x_1486_, 1, v___f_1488_);
lean_ctor_set(v___x_1486_, 0, v___x_1492_);
v___x_1497_ = v___x_1486_;
goto v_reusejp_1496_;
}
else
{
lean_object* v_reuseFailAlloc_1515_; 
v_reuseFailAlloc_1515_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1515_, 0, v___x_1492_);
lean_ctor_set(v_reuseFailAlloc_1515_, 1, v___f_1488_);
lean_ctor_set(v_reuseFailAlloc_1515_, 2, v___f_1495_);
lean_ctor_set(v_reuseFailAlloc_1515_, 3, v___f_1494_);
lean_ctor_set(v_reuseFailAlloc_1515_, 4, v___f_1493_);
v___x_1497_ = v_reuseFailAlloc_1515_;
goto v_reusejp_1496_;
}
v_reusejp_1496_:
{
lean_object* v___x_1499_; 
if (v_isShared_1480_ == 0)
{
lean_ctor_set(v___x_1479_, 1, v___f_1489_);
lean_ctor_set(v___x_1479_, 0, v___x_1497_);
v___x_1499_ = v___x_1479_;
goto v_reusejp_1498_;
}
else
{
lean_object* v_reuseFailAlloc_1514_; 
v_reuseFailAlloc_1514_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1514_, 0, v___x_1497_);
lean_ctor_set(v_reuseFailAlloc_1514_, 1, v___f_1489_);
v___x_1499_ = v_reuseFailAlloc_1514_;
goto v_reusejp_1498_;
}
v_reusejp_1498_:
{
lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v_toBind_1506_; lean_object* v___f_1507_; lean_object* v___f_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; 
v___x_1500_ = l_StateRefT_x27_instMonad___redArg(v___x_1499_);
v___x_1501_ = l_ReaderT_instMonad___redArg(v___x_1500_);
v___x_1502_ = l_StateRefT_x27_instMonad___redArg(v___x_1501_);
v___x_1503_ = l_ReaderT_instMonad___redArg(v___x_1502_);
v___x_1504_ = l_ReaderT_instMonad___redArg(v___x_1503_);
v___x_1505_ = l_StateRefT_x27_instMonad___redArg(v___x_1504_);
v_toBind_1506_ = lean_ctor_get(v_inst_1454_, 1);
lean_inc(v_toBind_1506_);
v___f_1507_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___closed__0));
lean_inc(v_inst_1456_);
lean_inc(v_a_1459_);
lean_inc(v_inst_1457_);
lean_inc_ref(v_inst_1454_);
v___f_1508_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___lam__1___boxed), 6, 5);
lean_closure_set(v___f_1508_, 0, v_inst_1454_);
lean_closure_set(v___f_1508_, 1, v_inst_1455_);
lean_closure_set(v___f_1508_, 2, v_inst_1457_);
lean_closure_set(v___f_1508_, 3, v_a_1459_);
lean_closure_set(v___f_1508_, 4, v_inst_1456_);
v___x_1509_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1509_, 0, v_hyps_1458_);
v___x_1510_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___boxed), 13, 1);
lean_closure_set(v___x_1510_, 0, v___x_1509_);
v___x_1511_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_1511_, 0, lean_box(0));
lean_closure_set(v___x_1511_, 1, lean_box(0));
lean_closure_set(v___x_1511_, 2, v___x_1505_);
lean_closure_set(v___x_1511_, 3, lean_box(0));
lean_closure_set(v___x_1511_, 4, lean_box(0));
lean_closure_set(v___x_1511_, 5, v___x_1510_);
lean_closure_set(v___x_1511_, 6, v___f_1507_);
v___x_1512_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftPreProcessM___redArg(v_inst_1454_, v_inst_1456_, v_inst_1457_, v___x_1511_, v_a_1459_);
v___x_1513_ = lean_apply_4(v_toBind_1506_, lean_box(0), lean_box(0), v___x_1512_, v___f_1508_);
return v___x_1513_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg___boxed(lean_object* v_inst_1520_, lean_object* v_inst_1521_, lean_object* v_inst_1522_, lean_object* v_inst_1523_, lean_object* v_hyps_1524_, lean_object* v_a_1525_){
_start:
{
lean_object* v_res_1526_; 
v_res_1526_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg(v_inst_1520_, v_inst_1521_, v_inst_1522_, v_inst_1523_, v_hyps_1524_, v_a_1525_);
lean_dec(v_a_1525_);
return v_res_1526_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push(lean_object* v_00_u03c3_1527_, lean_object* v_m_1528_, lean_object* v_inst_1529_, lean_object* v_inst_1530_, lean_object* v_inst_1531_, lean_object* v_inst_1532_, lean_object* v_inst_1533_, lean_object* v_hyps_1534_, lean_object* v_a_1535_){
_start:
{
lean_object* v___x_1536_; 
v___x_1536_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___redArg(v_inst_1530_, v_inst_1531_, v_inst_1532_, v_inst_1533_, v_hyps_1534_, v_a_1535_);
return v___x_1536_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push___boxed(lean_object* v_00_u03c3_1537_, lean_object* v_m_1538_, lean_object* v_inst_1539_, lean_object* v_inst_1540_, lean_object* v_inst_1541_, lean_object* v_inst_1542_, lean_object* v_inst_1543_, lean_object* v_hyps_1544_, lean_object* v_a_1545_){
_start:
{
lean_object* v_res_1546_; 
v_res_1546_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_push(v_00_u03c3_1537_, v_m_1538_, v_inst_1539_, v_inst_1540_, v_inst_1541_, v_inst_1542_, v_inst_1543_, v_hyps_1544_, v_a_1545_);
lean_dec(v_a_1545_);
return v_res_1546_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pop___redArg(lean_object* v_inst_1548_, lean_object* v_inst_1549_, lean_object* v_inst_1550_, lean_object* v_a_1551_){
_start:
{
lean_object* v___x_1552_; lean_object* v___x_1553_; 
v___x_1552_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pop___redArg___closed__0));
v___x_1553_ = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg(v_inst_1548_, v_inst_1549_, v_inst_1550_, v___x_1552_, v_a_1551_);
return v___x_1553_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pop___redArg___boxed(lean_object* v_inst_1554_, lean_object* v_inst_1555_, lean_object* v_inst_1556_, lean_object* v_a_1557_){
_start:
{
lean_object* v_res_1558_; 
v_res_1558_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pop___redArg(v_inst_1554_, v_inst_1555_, v_inst_1556_, v_a_1557_);
lean_dec(v_a_1557_);
return v_res_1558_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pop(lean_object* v_00_u03c3_1559_, lean_object* v_m_1560_, lean_object* v_inst_1561_, lean_object* v_inst_1562_, lean_object* v_inst_1563_, lean_object* v_inst_1564_, lean_object* v_a_1565_){
_start:
{
lean_object* v___x_1566_; 
v___x_1566_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pop___redArg(v_inst_1562_, v_inst_1563_, v_inst_1564_, v_a_1565_);
return v___x_1566_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pop___boxed(lean_object* v_00_u03c3_1567_, lean_object* v_m_1568_, lean_object* v_inst_1569_, lean_object* v_inst_1570_, lean_object* v_inst_1571_, lean_object* v_inst_1572_, lean_object* v_a_1573_){
_start:
{
lean_object* v_res_1574_; 
v_res_1574_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_pop(v_00_u03c3_1567_, v_m_1568_, v_inst_1569_, v_inst_1570_, v_inst_1571_, v_inst_1572_, v_a_1573_);
lean_dec(v_a_1573_);
return v_res_1574_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__0(lean_object* v_toApplicative_1575_, lean_object* v_a_1576_){
_start:
{
lean_object* v_toPure_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; 
v_toPure_1577_ = lean_ctor_get(v_toApplicative_1575_, 1);
lean_inc(v_toPure_1577_);
lean_dec_ref(v_toApplicative_1575_);
v___x_1578_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1578_, 0, v_a_1576_);
v___x_1579_ = lean_apply_2(v_toPure_1577_, lean_box(0), v___x_1578_);
return v___x_1579_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__1(lean_object* v_a_1580_, lean_object* v_a_1581_, lean_object* v_inst_1582_, lean_object* v_inst_1583_, lean_object* v_inst_1584_, lean_object* v_a_1585_, lean_object* v_toBind_1586_, lean_object* v___f_1587_, lean_object* v_a_1588_){
_start:
{
lean_object* v_bvSolver_1589_; lean_object* v_bitvecState_1590_; lean_object* v_aig_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; 
v_bvSolver_1589_ = lean_ctor_get(v_a_1588_, 2);
lean_inc_ref(v_bvSolver_1589_);
lean_dec_ref(v_a_1588_);
v_bitvecState_1590_ = lean_ctor_get(v_bvSolver_1589_, 0);
lean_inc_ref(v_bitvecState_1590_);
lean_dec_ref(v_bvSolver_1589_);
v_aig_1591_ = lean_ctor_get(v_bitvecState_1590_, 0);
lean_inc_ref(v_aig_1591_);
lean_dec_ref(v_bitvecState_1590_);
v___x_1592_ = l_Lean_Meta_Tactic_BVDecide_reconstructCounterExample(v_aig_1591_, v_a_1580_, v_a_1581_);
v___x_1593_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray___boxed), 13, 1);
lean_closure_set(v___x_1593_, 0, v___x_1592_);
v___x_1594_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg(v_inst_1582_, v_inst_1583_, v_inst_1584_, v___x_1593_, v_a_1585_);
v___x_1595_ = lean_apply_4(v_toBind_1586_, lean_box(0), lean_box(0), v___x_1594_, v___f_1587_);
return v___x_1595_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__1___boxed(lean_object* v_a_1596_, lean_object* v_a_1597_, lean_object* v_inst_1598_, lean_object* v_inst_1599_, lean_object* v_inst_1600_, lean_object* v_a_1601_, lean_object* v_toBind_1602_, lean_object* v___f_1603_, lean_object* v_a_1604_){
_start:
{
lean_object* v_res_1605_; 
v_res_1605_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__1(v_a_1596_, v_a_1597_, v_inst_1598_, v_inst_1599_, v_inst_1600_, v_a_1601_, v_toBind_1602_, v___f_1603_, v_a_1604_);
lean_dec(v_a_1601_);
lean_dec_ref(v_a_1597_);
lean_dec_ref(v_a_1596_);
return v_res_1605_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__2(lean_object* v_a_1606_, lean_object* v_inst_1607_, lean_object* v_inst_1608_, lean_object* v_inst_1609_, lean_object* v_a_1610_, lean_object* v_toBind_1611_, lean_object* v___f_1612_, lean_object* v_a_1613_){
_start:
{
lean_object* v___f_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; lean_object* v___x_1617_; 
lean_inc(v_toBind_1611_);
lean_inc_n(v_a_1610_, 2);
lean_inc(v_inst_1609_);
v___f_1614_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__1___boxed), 9, 8);
lean_closure_set(v___f_1614_, 0, v_a_1606_);
lean_closure_set(v___f_1614_, 1, v_a_1613_);
lean_closure_set(v___f_1614_, 2, v_inst_1607_);
lean_closure_set(v___f_1614_, 3, v_inst_1608_);
lean_closure_set(v___f_1614_, 4, v_inst_1609_);
lean_closure_set(v___f_1614_, 5, v_a_1610_);
lean_closure_set(v___f_1614_, 6, v_toBind_1611_);
lean_closure_set(v___f_1614_, 7, v___f_1612_);
v___x_1615_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1615_, 0, lean_box(0));
lean_closure_set(v___x_1615_, 1, lean_box(0));
lean_closure_set(v___x_1615_, 2, v_a_1610_);
v___x_1616_ = lean_apply_2(v_inst_1609_, lean_box(0), v___x_1615_);
v___x_1617_ = lean_apply_4(v_toBind_1611_, lean_box(0), lean_box(0), v___x_1616_, v___f_1614_);
return v___x_1617_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__2___boxed(lean_object* v_a_1618_, lean_object* v_inst_1619_, lean_object* v_inst_1620_, lean_object* v_inst_1621_, lean_object* v_a_1622_, lean_object* v_toBind_1623_, lean_object* v___f_1624_, lean_object* v_a_1625_){
_start:
{
lean_object* v_res_1626_; 
v_res_1626_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__2(v_a_1618_, v_inst_1619_, v_inst_1620_, v_inst_1621_, v_a_1622_, v_toBind_1623_, v___f_1624_, v_a_1625_);
lean_dec(v_a_1622_);
return v_res_1626_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__3(lean_object* v_inst_1630_, lean_object* v_inst_1631_, lean_object* v_inst_1632_, lean_object* v_a_1633_, lean_object* v_toBind_1634_, lean_object* v___f_1635_, lean_object* v_toApplicative_1636_, lean_object* v_a_1637_){
_start:
{
if (lean_obj_tag(v_a_1637_) == 0)
{
lean_object* v_a_1638_; lean_object* v___f_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; 
lean_dec_ref(v_toApplicative_1636_);
v_a_1638_ = lean_ctor_get(v_a_1637_, 0);
lean_inc(v_a_1638_);
lean_dec_ref_known(v_a_1637_, 1);
lean_inc(v_toBind_1634_);
lean_inc(v_a_1633_);
lean_inc(v_inst_1632_);
lean_inc(v_inst_1631_);
lean_inc_ref(v_inst_1630_);
v___f_1639_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__2___boxed), 8, 7);
lean_closure_set(v___f_1639_, 0, v_a_1638_);
lean_closure_set(v___f_1639_, 1, v_inst_1630_);
lean_closure_set(v___f_1639_, 2, v_inst_1631_);
lean_closure_set(v___f_1639_, 3, v_inst_1632_);
lean_closure_set(v___f_1639_, 4, v_a_1633_);
lean_closure_set(v___f_1639_, 5, v_toBind_1634_);
lean_closure_set(v___f_1639_, 6, v___f_1635_);
v___x_1640_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__3___closed__0));
v___x_1641_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg(v_inst_1630_, v_inst_1631_, v_inst_1632_, v___x_1640_, v_a_1633_);
v___x_1642_ = lean_apply_4(v_toBind_1634_, lean_box(0), lean_box(0), v___x_1641_, v___f_1639_);
return v___x_1642_;
}
else
{
lean_object* v_toPure_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; 
lean_dec_ref_known(v_a_1637_, 1);
lean_dec(v___f_1635_);
lean_dec(v_toBind_1634_);
lean_dec(v_inst_1632_);
lean_dec(v_inst_1631_);
lean_dec_ref(v_inst_1630_);
v_toPure_1643_ = lean_ctor_get(v_toApplicative_1636_, 1);
lean_inc(v_toPure_1643_);
lean_dec_ref(v_toApplicative_1636_);
v___x_1644_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__3___closed__1));
v___x_1645_ = lean_apply_2(v_toPure_1643_, lean_box(0), v___x_1644_);
return v___x_1645_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__3___boxed(lean_object* v_inst_1646_, lean_object* v_inst_1647_, lean_object* v_inst_1648_, lean_object* v_a_1649_, lean_object* v_toBind_1650_, lean_object* v___f_1651_, lean_object* v_toApplicative_1652_, lean_object* v_a_1653_){
_start:
{
lean_object* v_res_1654_; 
v_res_1654_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__3(v_inst_1646_, v_inst_1647_, v_inst_1648_, v_a_1649_, v_toBind_1650_, v___f_1651_, v_toApplicative_1652_, v_a_1653_);
lean_dec(v_a_1649_);
return v_res_1654_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg(lean_object* v_inst_1656_, lean_object* v_inst_1657_, lean_object* v_inst_1658_, lean_object* v_inst_1659_, lean_object* v_a_1660_){
_start:
{
lean_object* v_toApplicative_1661_; lean_object* v_toBind_1662_; lean_object* v___f_1663_; lean_object* v___f_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; 
v_toApplicative_1661_ = lean_ctor_get(v_inst_1656_, 0);
v_toBind_1662_ = lean_ctor_get(v_inst_1656_, 1);
lean_inc_n(v_toBind_1662_, 2);
lean_inc_ref_n(v_toApplicative_1661_, 2);
v___f_1663_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1663_, 0, v_toApplicative_1661_);
lean_inc(v_a_1660_);
lean_inc(v_inst_1659_);
lean_inc_ref(v_inst_1656_);
v___f_1664_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__3___boxed), 8, 7);
lean_closure_set(v___f_1664_, 0, v_inst_1656_);
lean_closure_set(v___f_1664_, 1, v_inst_1658_);
lean_closure_set(v___f_1664_, 2, v_inst_1659_);
lean_closure_set(v___f_1664_, 3, v_a_1660_);
lean_closure_set(v___f_1664_, 4, v_toBind_1662_);
lean_closure_set(v___f_1664_, 5, v___f_1663_);
lean_closure_set(v___f_1664_, 6, v_toApplicative_1661_);
v___x_1665_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___closed__0));
v___x_1666_ = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver_0__Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftBvSolverM___redArg(v_inst_1656_, v_inst_1657_, v_inst_1659_, v___x_1665_, v_a_1660_);
v___x_1667_ = lean_apply_4(v_toBind_1662_, lean_box(0), lean_box(0), v___x_1666_, v___f_1664_);
return v___x_1667_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___boxed(lean_object* v_inst_1668_, lean_object* v_inst_1669_, lean_object* v_inst_1670_, lean_object* v_inst_1671_, lean_object* v_a_1672_){
_start:
{
lean_object* v_res_1673_; 
v_res_1673_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg(v_inst_1668_, v_inst_1669_, v_inst_1670_, v_inst_1671_, v_a_1672_);
lean_dec(v_a_1672_);
return v_res_1673_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check(lean_object* v_00_u03c3_1674_, lean_object* v_m_1675_, lean_object* v_inst_1676_, lean_object* v_inst_1677_, lean_object* v_inst_1678_, lean_object* v_inst_1679_, lean_object* v_inst_1680_, lean_object* v_a_1681_){
_start:
{
lean_object* v___x_1682_; 
v___x_1682_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg(v_inst_1677_, v_inst_1678_, v_inst_1679_, v_inst_1680_, v_a_1681_);
return v___x_1682_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___boxed(lean_object* v_00_u03c3_1683_, lean_object* v_m_1684_, lean_object* v_inst_1685_, lean_object* v_inst_1686_, lean_object* v_inst_1687_, lean_object* v_inst_1688_, lean_object* v_inst_1689_, lean_object* v_a_1690_){
_start:
{
lean_object* v_res_1691_; 
v_res_1691_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check(v_00_u03c3_1683_, v_m_1684_, v_inst_1685_, v_inst_1686_, v_inst_1687_, v_inst_1688_, v_inst_1689_, v_a_1690_);
lean_dec(v_a_1690_);
return v_res_1691_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState___redArg___lam__0(lean_object* v_toPure_1692_, lean_object* v_a_1693_){
_start:
{
lean_object* v_reifyState_1694_; lean_object* v___x_1695_; 
v_reifyState_1694_ = lean_ctor_get(v_a_1693_, 0);
lean_inc_ref(v_reifyState_1694_);
lean_dec_ref(v_a_1693_);
v___x_1695_ = lean_apply_2(v_toPure_1692_, lean_box(0), v_reifyState_1694_);
return v___x_1695_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState___redArg___lam__1(lean_object* v_a_1696_, lean_object* v_inst_1697_, lean_object* v_toBind_1698_, lean_object* v___f_1699_, lean_object* v_a_1700_){
_start:
{
lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; 
lean_inc(v_a_1696_);
v___x_1701_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1701_, 0, lean_box(0));
lean_closure_set(v___x_1701_, 1, lean_box(0));
lean_closure_set(v___x_1701_, 2, v_a_1696_);
v___x_1702_ = lean_apply_2(v_inst_1697_, lean_box(0), v___x_1701_);
v___x_1703_ = lean_apply_4(v_toBind_1698_, lean_box(0), lean_box(0), v___x_1702_, v___f_1699_);
return v___x_1703_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState___redArg___lam__1___boxed(lean_object* v_a_1704_, lean_object* v_inst_1705_, lean_object* v_toBind_1706_, lean_object* v___f_1707_, lean_object* v_a_1708_){
_start:
{
lean_object* v_res_1709_; 
v_res_1709_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState___redArg___lam__1(v_a_1704_, v_inst_1705_, v_toBind_1706_, v___f_1707_, v_a_1708_);
lean_dec(v_a_1704_);
return v_res_1709_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState___redArg(lean_object* v_inst_1710_, lean_object* v_inst_1711_, lean_object* v_inst_1712_, lean_object* v_a_1713_){
_start:
{
lean_object* v_toApplicative_1714_; lean_object* v_toFunctor_1715_; lean_object* v_toBind_1716_; lean_object* v_toPure_1717_; lean_object* v_mapConst_1718_; lean_object* v___f_1719_; lean_object* v___f_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; 
v_toApplicative_1714_ = lean_ctor_get(v_inst_1710_, 0);
v_toFunctor_1715_ = lean_ctor_get(v_toApplicative_1714_, 0);
v_toBind_1716_ = lean_ctor_get(v_inst_1710_, 1);
lean_inc_n(v_toBind_1716_, 2);
v_toPure_1717_ = lean_ctor_get(v_toApplicative_1714_, 1);
v_mapConst_1718_ = lean_ctor_get(v_toFunctor_1715_, 1);
lean_inc(v_mapConst_1718_);
lean_inc(v_toPure_1717_);
v___f_1719_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1719_, 0, v_toPure_1717_);
lean_inc(v_inst_1712_);
lean_inc(v_a_1713_);
v___f_1720_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_1720_, 0, v_a_1713_);
lean_closure_set(v___f_1720_, 1, v_inst_1712_);
lean_closure_set(v___f_1720_, 2, v_toBind_1716_);
lean_closure_set(v___f_1720_, 3, v___f_1719_);
v___x_1721_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_check___redArg___lam__3___closed__0));
v___x_1722_ = lean_box(0);
v___x_1723_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_liftReifyM___redArg(v_inst_1710_, v_inst_1711_, v_inst_1712_, v___x_1721_, v_a_1713_);
v___x_1724_ = lean_apply_4(v_mapConst_1718_, lean_box(0), lean_box(0), v___x_1722_, v___x_1723_);
v___x_1725_ = lean_apply_4(v_toBind_1716_, lean_box(0), lean_box(0), v___x_1724_, v___f_1720_);
return v___x_1725_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState___redArg___boxed(lean_object* v_inst_1726_, lean_object* v_inst_1727_, lean_object* v_inst_1728_, lean_object* v_a_1729_){
_start:
{
lean_object* v_res_1730_; 
v_res_1730_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState___redArg(v_inst_1726_, v_inst_1727_, v_inst_1728_, v_a_1729_);
lean_dec(v_a_1729_);
return v_res_1730_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState(lean_object* v_00_u03c3_1731_, lean_object* v_m_1732_, lean_object* v_inst_1733_, lean_object* v_inst_1734_, lean_object* v_inst_1735_, lean_object* v_inst_1736_, lean_object* v_a_1737_){
_start:
{
lean_object* v___x_1738_; 
v___x_1738_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState___redArg(v_inst_1734_, v_inst_1735_, v_inst_1736_, v_a_1737_);
return v___x_1738_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState___boxed(lean_object* v_00_u03c3_1739_, lean_object* v_m_1740_, lean_object* v_inst_1741_, lean_object* v_inst_1742_, lean_object* v_inst_1743_, lean_object* v_inst_1744_, lean_object* v_a_1745_){
_start:
{
lean_object* v_res_1746_; 
v_res_1746_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_getReifyState(v_00_u03c3_1739_, v_m_1740_, v_inst_1741_, v_inst_1742_, v_inst_1743_, v_inst_1744_, v_a_1745_);
lean_dec(v_a_1745_);
return v_res_1746_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg___lam__0(lean_object* v_a_1747_, lean_object* v_toPure_1748_, lean_object* v_s_1749_){
_start:
{
lean_object* v___x_1750_; lean_object* v___x_1751_; 
v___x_1750_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1750_, 0, v_a_1747_);
lean_ctor_set(v___x_1750_, 1, v_s_1749_);
v___x_1751_ = lean_apply_2(v_toPure_1748_, lean_box(0), v___x_1750_);
return v___x_1751_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg___lam__1(lean_object* v_toPure_1752_, lean_object* v_ref_1753_, lean_object* v_inst_1754_, lean_object* v_toBind_1755_, lean_object* v_a_1756_){
_start:
{
lean_object* v___f_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; 
v___f_1757_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1757_, 0, v_a_1756_);
lean_closure_set(v___f_1757_, 1, v_toPure_1752_);
v___x_1758_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1758_, 0, lean_box(0));
lean_closure_set(v___x_1758_, 1, lean_box(0));
lean_closure_set(v___x_1758_, 2, v_ref_1753_);
v___x_1759_ = lean_apply_2(v_inst_1754_, lean_box(0), v___x_1758_);
v___x_1760_ = lean_apply_4(v_toBind_1755_, lean_box(0), lean_box(0), v___x_1759_, v___f_1757_);
return v___x_1760_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg___lam__2(lean_object* v_toPure_1761_, lean_object* v_inst_1762_, lean_object* v_toBind_1763_, lean_object* v_x_1764_, lean_object* v_ref_1765_){
_start:
{
lean_object* v___f_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; 
lean_inc(v_toBind_1763_);
lean_inc(v_ref_1765_);
v___f_1766_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg___lam__1), 5, 4);
lean_closure_set(v___f_1766_, 0, v_toPure_1761_);
lean_closure_set(v___f_1766_, 1, v_ref_1765_);
lean_closure_set(v___f_1766_, 2, v_inst_1762_);
lean_closure_set(v___f_1766_, 3, v_toBind_1763_);
v___x_1767_ = lean_apply_1(v_x_1764_, v_ref_1765_);
v___x_1768_ = lean_apply_4(v_toBind_1763_, lean_box(0), lean_box(0), v___x_1767_, v___f_1766_);
return v___x_1768_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg___lam__3(lean_object* v_toPure_1769_, lean_object* v_____x_1770_){
_start:
{
lean_object* v_fst_1771_; lean_object* v___x_1772_; 
v_fst_1771_ = lean_ctor_get(v_____x_1770_, 0);
lean_inc(v_fst_1771_);
lean_dec_ref(v_____x_1770_);
v___x_1772_ = lean_apply_2(v_toPure_1769_, lean_box(0), v_fst_1771_);
return v___x_1772_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg___lam__4(lean_object* v_toApplicative_1773_, lean_object* v_inst_1774_, lean_object* v_toBind_1775_, lean_object* v_x_1776_, lean_object* v_solver_1777_){
_start:
{
lean_object* v_toPure_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; lean_object* v___f_1781_; lean_object* v___f_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; 
v_toPure_1778_ = lean_ctor_get(v_toApplicative_1773_, 1);
lean_inc_n(v_toPure_1778_, 2);
lean_dec_ref(v_toApplicative_1773_);
v___x_1779_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_1779_, 0, lean_box(0));
lean_closure_set(v___x_1779_, 1, lean_box(0));
lean_closure_set(v___x_1779_, 2, v_solver_1777_);
lean_inc(v_inst_1774_);
v___x_1780_ = lean_apply_2(v_inst_1774_, lean_box(0), v___x_1779_);
lean_inc_n(v_toBind_1775_, 2);
v___f_1781_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg___lam__2), 5, 4);
lean_closure_set(v___f_1781_, 0, v_toPure_1778_);
lean_closure_set(v___f_1781_, 1, v_inst_1774_);
lean_closure_set(v___f_1781_, 2, v_toBind_1775_);
lean_closure_set(v___f_1781_, 3, v_x_1776_);
v___f_1782_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg___lam__3), 2, 1);
lean_closure_set(v___f_1782_, 0, v_toPure_1778_);
v___x_1783_ = lean_apply_4(v_toBind_1775_, lean_box(0), lean_box(0), v___x_1780_, v___f_1781_);
v___x_1784_ = lean_apply_4(v_toBind_1775_, lean_box(0), lean_box(0), v___x_1783_, v___f_1782_);
return v___x_1784_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg(lean_object* v_inst_1785_, lean_object* v_inst_1786_, lean_object* v_inst_1787_, lean_object* v_ctx_1788_, lean_object* v_mvar_1789_, lean_object* v_x_1790_, lean_object* v_reifyState_1791_, uint8_t v_trackFunAtoms_1792_){
_start:
{
lean_object* v_toApplicative_1793_; lean_object* v_toBind_1794_; lean_object* v___f_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; 
v_toApplicative_1793_ = lean_ctor_get(v_inst_1785_, 0);
lean_inc_ref(v_toApplicative_1793_);
v_toBind_1794_ = lean_ctor_get(v_inst_1785_, 1);
lean_inc_n(v_toBind_1794_, 2);
lean_dec_ref(v_inst_1785_);
v___f_1795_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg___lam__4), 5, 4);
lean_closure_set(v___f_1795_, 0, v_toApplicative_1793_);
lean_closure_set(v___f_1795_, 1, v_inst_1787_);
lean_closure_set(v___f_1795_, 2, v_toBind_1794_);
lean_closure_set(v___f_1795_, 3, v_x_1790_);
v___x_1796_ = lean_box(v_trackFunAtoms_1792_);
v___x_1797_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Cegar_Subsolver_new___boxed), 11, 4);
lean_closure_set(v___x_1797_, 0, v_ctx_1788_);
lean_closure_set(v___x_1797_, 1, v_mvar_1789_);
lean_closure_set(v___x_1797_, 2, v_reifyState_1791_);
lean_closure_set(v___x_1797_, 3, v___x_1796_);
v___x_1798_ = lean_apply_2(v_inst_1786_, lean_box(0), v___x_1797_);
v___x_1799_ = lean_apply_4(v_toBind_1794_, lean_box(0), lean_box(0), v___x_1798_, v___f_1795_);
return v___x_1799_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg___boxed(lean_object* v_inst_1800_, lean_object* v_inst_1801_, lean_object* v_inst_1802_, lean_object* v_ctx_1803_, lean_object* v_mvar_1804_, lean_object* v_x_1805_, lean_object* v_reifyState_1806_, lean_object* v_trackFunAtoms_1807_){
_start:
{
uint8_t v_trackFunAtoms_boxed_1808_; lean_object* v_res_1809_; 
v_trackFunAtoms_boxed_1808_ = lean_unbox(v_trackFunAtoms_1807_);
v_res_1809_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg(v_inst_1800_, v_inst_1801_, v_inst_1802_, v_ctx_1803_, v_mvar_1804_, v_x_1805_, v_reifyState_1806_, v_trackFunAtoms_boxed_1808_);
return v_res_1809_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run(lean_object* v_00_u03c3_1810_, lean_object* v_m_1811_, lean_object* v_inst_1812_, lean_object* v_inst_1813_, lean_object* v_inst_1814_, lean_object* v_inst_1815_, lean_object* v_00_u03b1_1816_, lean_object* v_ctx_1817_, lean_object* v_mvar_1818_, lean_object* v_x_1819_, lean_object* v_reifyState_1820_, uint8_t v_trackFunAtoms_1821_){
_start:
{
lean_object* v___x_1822_; 
v___x_1822_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___redArg(v_inst_1813_, v_inst_1814_, v_inst_1815_, v_ctx_1817_, v_mvar_1818_, v_x_1819_, v_reifyState_1820_, v_trackFunAtoms_1821_);
return v___x_1822_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run___boxed(lean_object* v_00_u03c3_1823_, lean_object* v_m_1824_, lean_object* v_inst_1825_, lean_object* v_inst_1826_, lean_object* v_inst_1827_, lean_object* v_inst_1828_, lean_object* v_00_u03b1_1829_, lean_object* v_ctx_1830_, lean_object* v_mvar_1831_, lean_object* v_x_1832_, lean_object* v_reifyState_1833_, lean_object* v_trackFunAtoms_1834_){
_start:
{
uint8_t v_trackFunAtoms_boxed_1835_; lean_object* v_res_1836_; 
v_trackFunAtoms_boxed_1835_ = lean_unbox(v_trackFunAtoms_1834_);
v_res_1836_ = l_Lean_Meta_Tactic_BVDecide_Cegar_SubsolverT_run(v_00_u03c3_1823_, v_m_1824_, v_inst_1825_, v_inst_1826_, v_inst_1827_, v_inst_1828_, v_00_u03b1_1829_, v_ctx_1830_, v_mvar_1831_, v_x_1832_, v_reifyState_1833_, v_trackFunAtoms_boxed_1835_);
return v_res_1836_;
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
