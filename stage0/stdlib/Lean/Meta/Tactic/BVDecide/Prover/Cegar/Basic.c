// Lean compiler output
// Module: Lean.Meta.Tactic.BVDecide.Prover.Cegar.Basic
// Imports: public import Lean.Meta.Tactic.BVDecide.Prover.Basic public import Lean.Meta.Tactic.BVDecide.TacticContext public import Lean.Cadical.Basic public import Lean.Meta.Tactic.BVDecide.EPR.InstSets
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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_TacticContext_preProcessContext(lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessContext_new(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Std_Internal_Sat_AIG_empty___redArg();
lean_object* l_Std_Internal_Sat_AIG_toCNF_State_empty___redArg(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Cadical_Solver_new();
lean_object* lean_array_push(lean_object*, lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_ReifyM_getAtomNumber___redArg(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Nat_nextPowerOfTwo(lean_object*);
size_t lean_array_size(lean_object*);
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_FunModel_instInhabitedEntry_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_FunModel_instInhabitedEntry_default___closed__0;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_FunModel_instInhabitedEntry_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_FunModel_instInhabitedEntry_default___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_FunModel_instInhabitedEntry_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_FunModel_instInhabitedEntry;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default___closed__0;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel;
static const lean_array_object l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0___closed__0 = (const lean_object*)&l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0___closed__0_value;
static lean_once_cell_t l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0___closed__1;
static lean_once_cell_t l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0___closed__2;
static lean_once_cell_t l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0___closed__3;
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0;
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init___at___00Std_Internal_Sat_AIG_toCNF_State_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init___at___00Std_Internal_Sat_AIG_toCNF_State_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__1_spec__1___boxed(lean_object*);
static const lean_array_object l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__1___closed__0 = (const lean_object*)&l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__1___boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__2;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__3;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__4;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__5;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getReflectionResult___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getReflectionResult___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getReflectionResult(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getReflectionResult___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getDidChange___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getDidChange___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getDidChange(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getDidChange___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_setDidChange___redArg(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_setDidChange___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_setDidChange(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_setDidChange___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getTheoryState___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getTheoryState___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getTheoryState(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getTheoryState___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_modifyTheoryState___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_modifyTheoryState___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_modifyTheoryState(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_modifyTheoryState___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__0;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__1;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_pushNewHyp___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_pushNewHyp___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_pushNewHyp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_pushNewHyp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getUsedHyps___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getUsedHyps___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getUsedHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getUsedHyps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getTacticContext___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getTacticContext___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getTacticContext(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getTacticContext___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_hasRefinementProcedures___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_hasRefinementProcedures___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_hasRefinementProcedures(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_hasRefinementProcedures___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_consumeSolverTime___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_consumeSolverTime___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_consumeSolverTime(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_consumeSolverTime___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getSolverTime___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getSolverTime___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getSolverTime(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getSolverTime___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_consumeRound___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_consumeRound___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_consumeRound(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_consumeRound___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getRounds___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getRounds___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getRounds(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getRounds___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_takePreProcessCaches___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_takePreProcessCaches___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_takePreProcessCaches(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_takePreProcessCaches___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_setPreProcessCaches___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_setPreProcessCaches___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_setPreProcessCaches(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_setPreProcessCaches___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_run___redArg___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_run___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getSatSolver___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getSatSolver___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getSatSolver(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getSatSolver___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__1;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__2;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__3;
static const lean_array_object l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__4_value;
static const lean_array_object l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__5_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___boxed(lean_object**);
static lean_once_cell_t l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__0;
static const lean_closure_object l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__1 = (const lean_object*)&l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__2 = (const lean_object*)&l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__3 = (const lean_object*)&l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__4 = (const lean_object*)&l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5_spec__8_spec__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5_spec__8___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1_spec__3_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "Lean.Meta.Tactic.BVDecide.Prover.Cegar.Basic"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "Lean.Meta.Tactic.BVDecide.CegarM.CounterExample.ofArray"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1_spec__3_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5_spec__8_spec__11(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_CegarCert_solvedWithPreProcessing___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___redArg___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_CegarCert_solvedWithPreProcessing___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_CegarCert_solvedWithPreProcessing___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Tactic_BVDecide_CegarCert_solvedWithPreProcessing = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_CegarCert_solvedWithPreProcessing___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarCert_ofLratCert(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_createCert___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_createCert___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_createCert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_createCert___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_FunModel_instInhabitedEntry_default___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_1_ = lean_box(0);
v___x_2_ = lean_unsigned_to_nat(16u);
v___x_3_ = lean_mk_array(v___x_2_, v___x_1_);
return v___x_3_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_FunModel_instInhabitedEntry_default___closed__1(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_FunModel_instInhabitedEntry_default___closed__0, &l_Lean_Meta_Tactic_BVDecide_Cegar_FunModel_instInhabitedEntry_default___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_FunModel_instInhabitedEntry_default___closed__0);
v___x_5_ = lean_unsigned_to_nat(0u);
v___x_6_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6_, 0, v___x_5_);
lean_ctor_set(v___x_6_, 1, v___x_4_);
return v___x_6_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_FunModel_instInhabitedEntry_default(void){
_start:
{
lean_object* v___x_7_; 
v___x_7_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_FunModel_instInhabitedEntry_default___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_FunModel_instInhabitedEntry_default___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_FunModel_instInhabitedEntry_default___closed__1);
return v___x_7_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_FunModel_instInhabitedEntry(void){
_start:
{
lean_object* v___x_8_; 
v___x_8_ = l_Lean_Meta_Tactic_BVDecide_Cegar_FunModel_instInhabitedEntry_default;
return v___x_8_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default___closed__0(void){
_start:
{
lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v___x_9_ = lean_box(0);
v___x_10_ = lean_unsigned_to_nat(16u);
v___x_11_ = lean_mk_array(v___x_10_, v___x_9_);
return v___x_11_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default___closed__1(void){
_start:
{
lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; 
v___x_12_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default___closed__0, &l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default___closed__0);
v___x_13_ = lean_unsigned_to_nat(0u);
v___x_14_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_14_, 0, v___x_13_);
lean_ctor_set(v___x_14_, 1, v___x_12_);
return v___x_14_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default(void){
_start:
{
lean_object* v___x_15_; 
v___x_15_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default___closed__1);
return v___x_15_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel(void){
_start:
{
lean_object* v___x_16_; 
v___x_16_ = l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default;
return v___x_16_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0___closed__1(void){
_start:
{
lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; 
v___x_21_ = lean_box(0);
v___x_22_ = lean_unsigned_to_nat(16u);
v___x_23_ = lean_mk_array(v___x_22_, v___x_21_);
return v___x_23_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0___closed__2(void){
_start:
{
lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; 
v___x_24_ = lean_obj_once(&l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0___closed__1, &l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0___closed__1_once, _init_l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0___closed__1);
v___x_25_ = lean_unsigned_to_nat(0u);
v___x_26_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_26_, 0, v___x_25_);
lean_ctor_set(v___x_26_, 1, v___x_24_);
return v___x_26_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0___closed__3(void){
_start:
{
lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; 
v___x_27_ = lean_obj_once(&l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0___closed__2, &l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0___closed__2_once, _init_l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0___closed__2);
v___x_28_ = ((lean_object*)(l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0___closed__0));
v___x_29_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_29_, 0, v___x_28_);
lean_ctor_set(v___x_29_, 1, v___x_27_);
return v___x_29_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0(void){
_start:
{
lean_object* v___x_30_; 
v___x_30_ = lean_obj_once(&l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0___closed__3, &l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0___closed__3_once, _init_l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0___closed__3);
return v___x_30_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init___at___00Std_Internal_Sat_AIG_toCNF_State_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__1_spec__1(lean_object* v_aig_31_){
_start:
{
lean_object* v_decls_32_; lean_object* v___x_33_; uint8_t v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; 
v_decls_32_ = lean_ctor_get(v_aig_31_, 0);
v___x_33_ = lean_array_get_size(v_decls_32_);
v___x_34_ = 0;
v___x_35_ = lean_box(v___x_34_);
v___x_36_ = lean_mk_array(v___x_33_, v___x_35_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init___at___00Std_Internal_Sat_AIG_toCNF_State_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__1_spec__1___boxed(lean_object* v_aig_37_){
_start:
{
lean_object* v_res_38_; 
v_res_38_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init___at___00Std_Internal_Sat_AIG_toCNF_State_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__1_spec__1(v_aig_37_);
lean_dec_ref(v_aig_37_);
return v_res_38_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__1(lean_object* v_aig_41_){
_start:
{
lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; 
v___x_42_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__1___closed__0));
v___x_43_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init___at___00Std_Internal_Sat_AIG_toCNF_State_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__1_spec__1(v_aig_41_);
v___x_44_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_44_, 0, v___x_42_);
lean_ctor_set(v___x_44_, 1, v___x_43_);
return v___x_44_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__1___boxed(lean_object* v_aig_45_){
_start:
{
lean_object* v_res_46_; 
v_res_46_ = l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__1(v_aig_45_);
lean_dec_ref(v_aig_45_);
return v_res_46_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__0(void){
_start:
{
lean_object* v___x_47_; lean_object* v___x_48_; 
v___x_47_ = l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0;
v___x_48_ = l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__1(v___x_47_);
return v___x_48_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__1(void){
_start:
{
lean_object* v___x_49_; lean_object* v___x_50_; 
v___x_49_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default___closed__1);
v___x_50_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_50_, 0, v___x_49_);
lean_ctor_set(v___x_50_, 1, v___x_49_);
return v___x_50_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__2(void){
_start:
{
lean_object* v___x_51_; lean_object* v___x_52_; 
v___x_51_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default___closed__1);
v___x_52_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_52_, 0, v___x_51_);
lean_ctor_set(v___x_52_, 1, v___x_51_);
return v___x_52_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__3(void){
_start:
{
lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; 
v___x_53_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__0, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__0_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__0);
v___x_54_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__2, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__2_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__2);
v___x_55_ = l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0;
v___x_56_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_56_, 0, v___x_55_);
lean_ctor_set(v___x_56_, 1, v___x_54_);
lean_ctor_set(v___x_56_, 2, v___x_53_);
return v___x_56_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__4(void){
_start:
{
lean_object* v___x_57_; 
v___x_57_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_57_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__5(void){
_start:
{
lean_object* v___x_58_; lean_object* v___x_59_; 
v___x_58_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__4, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__4_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__4);
v___x_59_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_59_, 0, v___x_58_);
return v___x_59_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6(void){
_start:
{
lean_object* v___x_60_; lean_object* v___x_61_; 
v___x_60_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__5, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__5_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__5);
v___x_61_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_61_, 0, v___x_60_);
lean_ctor_set(v___x_61_, 1, v___x_60_);
lean_ctor_set(v___x_61_, 2, v___x_60_);
lean_ctor_set(v___x_61_, 3, v___x_60_);
return v___x_61_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new(lean_object* v_problem_62_){
_start:
{
lean_object* v___x_64_; lean_object* v_introduced_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; 
v___x_64_ = l_Lean_Cadical_Solver_new();
v_introduced_65_ = lean_ctor_get(v_problem_62_, 6);
v___x_66_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__1);
v___x_67_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__3, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__3_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__3);
v___x_68_ = lean_box(0);
lean_inc_ref(v_introduced_65_);
v___x_69_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_69_, 0, v___x_68_);
lean_ctor_set(v___x_69_, 1, v___x_68_);
lean_ctor_set(v___x_69_, 2, v_introduced_65_);
v___x_70_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6);
v___x_71_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_71_, 0, v___x_66_);
lean_ctor_set(v___x_71_, 1, v___x_67_);
lean_ctor_set(v___x_71_, 2, v___x_69_);
lean_ctor_set(v___x_71_, 3, v___x_70_);
lean_ctor_set(v___x_71_, 4, v___x_64_);
return v___x_71_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___boxed(lean_object* v_problem_72_, lean_object* v_a_73_){
_start:
{
lean_object* v_res_74_; 
v_res_74_ = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new(v_problem_72_);
lean_dec_ref(v_problem_72_);
return v_res_74_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getReflectionResult___redArg(lean_object* v_a_75_, lean_object* v_a_76_){
_start:
{
lean_object* v___x_78_; lean_object* v_satExpr_79_; lean_object* v_unusedHypotheses_80_; lean_object* v___x_81_; uint8_t v_tag_82_; 
v___x_78_ = lean_st_ref_get(v_a_76_);
v_satExpr_79_ = lean_ctor_get(v___x_78_, 0);
lean_inc_ref(v_satExpr_79_);
lean_dec(v___x_78_);
v_unusedHypotheses_80_ = lean_ctor_get(v_a_75_, 1);
lean_inc_ref(v_unusedHypotheses_80_);
v___x_81_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_81_, 0, v_satExpr_79_);
lean_ctor_set(v___x_81_, 1, v_unusedHypotheses_80_);
v_tag_82_ = 0;
struct lean_results_1 _res = {v___x_81_, v_tag_82_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getReflectionResult___redArg___boxed(lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_){
_start:
{
lean_object* v_res_86_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_getReflectionResult___redArg(v_a_83_, v_a_84_);
v_res_86_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_86_, 0, _res.v0);
}
lean_dec(v_a_84_);
lean_dec_ref(v_a_83_);
return v_res_86_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getReflectionResult(lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_){
_start:
{
return l_Lean_Meta_Tactic_BVDecide_CegarM_getReflectionResult___redArg(v_a_87_, v_a_88_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getReflectionResult___boxed(lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_, lean_object* v_a_110_, lean_object* v_a_111_, lean_object* v_a_112_, lean_object* v_a_113_, lean_object* v_a_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_){
_start:
{
lean_object* v_res_119_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_getReflectionResult(v_a_104_, v_a_105_, v_a_106_, v_a_107_, v_a_108_, v_a_109_, v_a_110_, v_a_111_, v_a_112_, v_a_113_, v_a_114_, v_a_115_, v_a_116_, v_a_117_);
v_res_119_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_119_, 0, _res.v0);
}
lean_dec(v_a_117_);
lean_dec_ref(v_a_116_);
lean_dec(v_a_115_);
lean_dec_ref(v_a_114_);
lean_dec(v_a_113_);
lean_dec_ref(v_a_112_);
lean_dec(v_a_111_);
lean_dec_ref(v_a_110_);
lean_dec(v_a_109_);
lean_dec(v_a_108_);
lean_dec_ref(v_a_107_);
lean_dec(v_a_106_);
lean_dec(v_a_105_);
lean_dec_ref(v_a_104_);
return v_res_119_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getDidChange___redArg(lean_object* v_a_120_){
_start:
{
lean_object* v___x_122_; uint8_t v_didChange_123_; uint8_t v_tag_124_; lean_object* v___x_125_; 
v___x_122_ = lean_st_ref_get(v_a_120_);
v_didChange_123_ = lean_ctor_get_uint8(v___x_122_, sizeof(void*)*6);
lean_dec(v___x_122_);
v_tag_124_ = 0;
v___x_125_ = lean_box(v_didChange_123_);
struct lean_results_1 _res = {v___x_125_, v_tag_124_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getDidChange___redArg___boxed(lean_object* v_a_126_, lean_object* v_a_127_){
_start:
{
lean_object* v_res_128_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_getDidChange___redArg(v_a_126_);
v_res_128_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_128_, 0, _res.v0);
}
lean_dec(v_a_126_);
return v_res_128_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getDidChange(lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_, lean_object* v_a_132_, lean_object* v_a_133_, lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_, lean_object* v_a_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_){
_start:
{
lean_object* v___x_144_; uint8_t v_didChange_145_; uint8_t v_tag_146_; lean_object* v___x_147_; 
v___x_144_ = lean_st_ref_get(v_a_130_);
v_didChange_145_ = lean_ctor_get_uint8(v___x_144_, sizeof(void*)*6);
lean_dec(v___x_144_);
v_tag_146_ = 0;
v___x_147_ = lean_box(v_didChange_145_);
struct lean_results_1 _res = {v___x_147_, v_tag_146_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getDidChange___boxed(lean_object* v_a_148_, lean_object* v_a_149_, lean_object* v_a_150_, lean_object* v_a_151_, lean_object* v_a_152_, lean_object* v_a_153_, lean_object* v_a_154_, lean_object* v_a_155_, lean_object* v_a_156_, lean_object* v_a_157_, lean_object* v_a_158_, lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_){
_start:
{
lean_object* v_res_163_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_getDidChange(v_a_148_, v_a_149_, v_a_150_, v_a_151_, v_a_152_, v_a_153_, v_a_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_, v_a_159_, v_a_160_, v_a_161_);
v_res_163_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_163_, 0, _res.v0);
}
lean_dec(v_a_161_);
lean_dec_ref(v_a_160_);
lean_dec(v_a_159_);
lean_dec_ref(v_a_158_);
lean_dec(v_a_157_);
lean_dec_ref(v_a_156_);
lean_dec(v_a_155_);
lean_dec_ref(v_a_154_);
lean_dec(v_a_153_);
lean_dec(v_a_152_);
lean_dec_ref(v_a_151_);
lean_dec(v_a_150_);
lean_dec(v_a_149_);
lean_dec_ref(v_a_148_);
return v_res_163_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_setDidChange___redArg(uint8_t v_v_164_, lean_object* v_a_165_){
_start:
{
lean_object* v___x_167_; lean_object* v_satExpr_168_; lean_object* v_hypQueue_169_; lean_object* v_usedHyps_170_; lean_object* v_theoryState_171_; lean_object* v_solverTimeBudgetMs_172_; lean_object* v_roundBudget_173_; lean_object* v___x_175_; uint8_t v_isShared_176_; uint8_t v_isSharedCheck_183_; 
v___x_167_ = lean_st_ref_take(v_a_165_);
v_satExpr_168_ = lean_ctor_get(v___x_167_, 0);
v_hypQueue_169_ = lean_ctor_get(v___x_167_, 1);
v_usedHyps_170_ = lean_ctor_get(v___x_167_, 2);
v_theoryState_171_ = lean_ctor_get(v___x_167_, 3);
v_solverTimeBudgetMs_172_ = lean_ctor_get(v___x_167_, 4);
v_roundBudget_173_ = lean_ctor_get(v___x_167_, 5);
v_isSharedCheck_183_ = !lean_is_exclusive(v___x_167_);
if (v_isSharedCheck_183_ == 0)
{
v___x_175_ = v___x_167_;
v_isShared_176_ = v_isSharedCheck_183_;
goto v_resetjp_174_;
}
else
{
lean_inc(v_roundBudget_173_);
lean_inc(v_solverTimeBudgetMs_172_);
lean_inc(v_theoryState_171_);
lean_inc(v_usedHyps_170_);
lean_inc(v_hypQueue_169_);
lean_inc(v_satExpr_168_);
lean_dec(v___x_167_);
v___x_175_ = lean_box(0);
v_isShared_176_ = v_isSharedCheck_183_;
goto v_resetjp_174_;
}
v_resetjp_174_:
{
lean_object* v___x_177_; lean_object* v___x_179_; 
v___x_177_ = lean_box(0);
if (v_isShared_176_ == 0)
{
v___x_179_ = v___x_175_;
goto v_reusejp_178_;
}
else
{
lean_object* v_reuseFailAlloc_182_; 
v_reuseFailAlloc_182_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_182_, 0, v_satExpr_168_);
lean_ctor_set(v_reuseFailAlloc_182_, 1, v_hypQueue_169_);
lean_ctor_set(v_reuseFailAlloc_182_, 2, v_usedHyps_170_);
lean_ctor_set(v_reuseFailAlloc_182_, 3, v_theoryState_171_);
lean_ctor_set(v_reuseFailAlloc_182_, 4, v_solverTimeBudgetMs_172_);
lean_ctor_set(v_reuseFailAlloc_182_, 5, v_roundBudget_173_);
v___x_179_ = v_reuseFailAlloc_182_;
goto v_reusejp_178_;
}
v_reusejp_178_:
{
lean_object* v___x_180_; uint8_t v_tag_181_; 
lean_ctor_set_uint8(v___x_179_, sizeof(void*)*6, v_v_164_);
v___x_180_ = lean_st_ref_put(v_a_165_, v___x_179_);
v_tag_181_ = 0;
struct lean_results_1 _res = {v___x_177_, v_tag_181_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_setDidChange___redArg___boxed(lean_object* v_v_184_, lean_object* v_a_185_, lean_object* v_a_186_){
_start:
{
uint8_t v_v_boxed_187_; lean_object* v_res_188_; 
v_v_boxed_187_ = lean_unbox(v_v_184_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_setDidChange___redArg(v_v_boxed_187_, v_a_185_);
v_res_188_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_188_, 0, _res.v0);
}
lean_dec(v_a_185_);
return v_res_188_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_setDidChange(uint8_t v_v_189_, lean_object* v_a_190_, lean_object* v_a_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_a_203_){
_start:
{
lean_object* v___x_205_; lean_object* v_satExpr_206_; lean_object* v_hypQueue_207_; lean_object* v_usedHyps_208_; lean_object* v_theoryState_209_; lean_object* v_solverTimeBudgetMs_210_; lean_object* v_roundBudget_211_; lean_object* v___x_213_; uint8_t v_isShared_214_; uint8_t v_isSharedCheck_221_; 
v___x_205_ = lean_st_ref_take(v_a_191_);
v_satExpr_206_ = lean_ctor_get(v___x_205_, 0);
v_hypQueue_207_ = lean_ctor_get(v___x_205_, 1);
v_usedHyps_208_ = lean_ctor_get(v___x_205_, 2);
v_theoryState_209_ = lean_ctor_get(v___x_205_, 3);
v_solverTimeBudgetMs_210_ = lean_ctor_get(v___x_205_, 4);
v_roundBudget_211_ = lean_ctor_get(v___x_205_, 5);
v_isSharedCheck_221_ = !lean_is_exclusive(v___x_205_);
if (v_isSharedCheck_221_ == 0)
{
v___x_213_ = v___x_205_;
v_isShared_214_ = v_isSharedCheck_221_;
goto v_resetjp_212_;
}
else
{
lean_inc(v_roundBudget_211_);
lean_inc(v_solverTimeBudgetMs_210_);
lean_inc(v_theoryState_209_);
lean_inc(v_usedHyps_208_);
lean_inc(v_hypQueue_207_);
lean_inc(v_satExpr_206_);
lean_dec(v___x_205_);
v___x_213_ = lean_box(0);
v_isShared_214_ = v_isSharedCheck_221_;
goto v_resetjp_212_;
}
v_resetjp_212_:
{
lean_object* v___x_215_; lean_object* v___x_217_; 
v___x_215_ = lean_box(0);
if (v_isShared_214_ == 0)
{
v___x_217_ = v___x_213_;
goto v_reusejp_216_;
}
else
{
lean_object* v_reuseFailAlloc_220_; 
v_reuseFailAlloc_220_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_220_, 0, v_satExpr_206_);
lean_ctor_set(v_reuseFailAlloc_220_, 1, v_hypQueue_207_);
lean_ctor_set(v_reuseFailAlloc_220_, 2, v_usedHyps_208_);
lean_ctor_set(v_reuseFailAlloc_220_, 3, v_theoryState_209_);
lean_ctor_set(v_reuseFailAlloc_220_, 4, v_solverTimeBudgetMs_210_);
lean_ctor_set(v_reuseFailAlloc_220_, 5, v_roundBudget_211_);
v___x_217_ = v_reuseFailAlloc_220_;
goto v_reusejp_216_;
}
v_reusejp_216_:
{
lean_object* v___x_218_; uint8_t v_tag_219_; 
lean_ctor_set_uint8(v___x_217_, sizeof(void*)*6, v_v_189_);
v___x_218_ = lean_st_ref_put(v_a_191_, v___x_217_);
v_tag_219_ = 0;
struct lean_results_1 _res = {v___x_215_, v_tag_219_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_setDidChange___boxed(lean_object* v_v_222_, lean_object* v_a_223_, lean_object* v_a_224_, lean_object* v_a_225_, lean_object* v_a_226_, lean_object* v_a_227_, lean_object* v_a_228_, lean_object* v_a_229_, lean_object* v_a_230_, lean_object* v_a_231_, lean_object* v_a_232_, lean_object* v_a_233_, lean_object* v_a_234_, lean_object* v_a_235_, lean_object* v_a_236_, lean_object* v_a_237_){
_start:
{
uint8_t v_v_boxed_238_; lean_object* v_res_239_; 
v_v_boxed_238_ = lean_unbox(v_v_222_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_setDidChange(v_v_boxed_238_, v_a_223_, v_a_224_, v_a_225_, v_a_226_, v_a_227_, v_a_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_, v_a_233_, v_a_234_, v_a_235_, v_a_236_);
v_res_239_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_239_, 0, _res.v0);
}
lean_dec(v_a_236_);
lean_dec_ref(v_a_235_);
lean_dec(v_a_234_);
lean_dec_ref(v_a_233_);
lean_dec(v_a_232_);
lean_dec_ref(v_a_231_);
lean_dec(v_a_230_);
lean_dec_ref(v_a_229_);
lean_dec(v_a_228_);
lean_dec(v_a_227_);
lean_dec_ref(v_a_226_);
lean_dec(v_a_225_);
lean_dec(v_a_224_);
lean_dec_ref(v_a_223_);
return v_res_239_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getTheoryState___redArg(lean_object* v_a_240_){
_start:
{
lean_object* v___x_242_; lean_object* v_theoryState_243_; uint8_t v_tag_244_; 
v___x_242_ = lean_st_ref_get(v_a_240_);
v_theoryState_243_ = lean_ctor_get(v___x_242_, 3);
lean_inc_ref(v_theoryState_243_);
lean_dec(v___x_242_);
v_tag_244_ = 0;
struct lean_results_1 _res = {v_theoryState_243_, v_tag_244_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getTheoryState___redArg___boxed(lean_object* v_a_245_, lean_object* v_a_246_){
_start:
{
lean_object* v_res_247_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_getTheoryState___redArg(v_a_245_);
v_res_247_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_247_, 0, _res.v0);
}
lean_dec(v_a_245_);
return v_res_247_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getTheoryState(lean_object* v_a_248_, lean_object* v_a_249_, lean_object* v_a_250_, lean_object* v_a_251_, lean_object* v_a_252_, lean_object* v_a_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_, lean_object* v_a_257_, lean_object* v_a_258_, lean_object* v_a_259_, lean_object* v_a_260_, lean_object* v_a_261_){
_start:
{
lean_object* v___x_263_; lean_object* v_theoryState_264_; uint8_t v_tag_265_; 
v___x_263_ = lean_st_ref_get(v_a_249_);
v_theoryState_264_ = lean_ctor_get(v___x_263_, 3);
lean_inc_ref(v_theoryState_264_);
lean_dec(v___x_263_);
v_tag_265_ = 0;
struct lean_results_1 _res = {v_theoryState_264_, v_tag_265_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getTheoryState___boxed(lean_object* v_a_266_, lean_object* v_a_267_, lean_object* v_a_268_, lean_object* v_a_269_, lean_object* v_a_270_, lean_object* v_a_271_, lean_object* v_a_272_, lean_object* v_a_273_, lean_object* v_a_274_, lean_object* v_a_275_, lean_object* v_a_276_, lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_, lean_object* v_a_280_){
_start:
{
lean_object* v_res_281_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_getTheoryState(v_a_266_, v_a_267_, v_a_268_, v_a_269_, v_a_270_, v_a_271_, v_a_272_, v_a_273_, v_a_274_, v_a_275_, v_a_276_, v_a_277_, v_a_278_, v_a_279_);
v_res_281_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_281_, 0, _res.v0);
}
lean_dec(v_a_279_);
lean_dec_ref(v_a_278_);
lean_dec(v_a_277_);
lean_dec_ref(v_a_276_);
lean_dec(v_a_275_);
lean_dec_ref(v_a_274_);
lean_dec(v_a_273_);
lean_dec_ref(v_a_272_);
lean_dec(v_a_271_);
lean_dec(v_a_270_);
lean_dec_ref(v_a_269_);
lean_dec(v_a_268_);
lean_dec(v_a_267_);
lean_dec_ref(v_a_266_);
return v_res_281_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_modifyTheoryState___redArg(lean_object* v_f_282_, lean_object* v_a_283_){
_start:
{
lean_object* v___x_285_; lean_object* v_satExpr_286_; lean_object* v_hypQueue_287_; lean_object* v_usedHyps_288_; uint8_t v_didChange_289_; lean_object* v_theoryState_290_; lean_object* v_solverTimeBudgetMs_291_; lean_object* v_roundBudget_292_; lean_object* v___x_294_; uint8_t v_isShared_295_; uint8_t v_isSharedCheck_303_; 
v___x_285_ = lean_st_ref_take(v_a_283_);
v_satExpr_286_ = lean_ctor_get(v___x_285_, 0);
v_hypQueue_287_ = lean_ctor_get(v___x_285_, 1);
v_usedHyps_288_ = lean_ctor_get(v___x_285_, 2);
v_didChange_289_ = lean_ctor_get_uint8(v___x_285_, sizeof(void*)*6);
v_theoryState_290_ = lean_ctor_get(v___x_285_, 3);
v_solverTimeBudgetMs_291_ = lean_ctor_get(v___x_285_, 4);
v_roundBudget_292_ = lean_ctor_get(v___x_285_, 5);
v_isSharedCheck_303_ = !lean_is_exclusive(v___x_285_);
if (v_isSharedCheck_303_ == 0)
{
v___x_294_ = v___x_285_;
v_isShared_295_ = v_isSharedCheck_303_;
goto v_resetjp_293_;
}
else
{
lean_inc(v_roundBudget_292_);
lean_inc(v_solverTimeBudgetMs_291_);
lean_inc(v_theoryState_290_);
lean_inc(v_usedHyps_288_);
lean_inc(v_hypQueue_287_);
lean_inc(v_satExpr_286_);
lean_dec(v___x_285_);
v___x_294_ = lean_box(0);
v_isShared_295_ = v_isSharedCheck_303_;
goto v_resetjp_293_;
}
v_resetjp_293_:
{
lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_299_; 
v___x_296_ = lean_box(0);
v___x_297_ = lean_apply_1(v_f_282_, v_theoryState_290_);
if (v_isShared_295_ == 0)
{
lean_ctor_set(v___x_294_, 3, v___x_297_);
v___x_299_ = v___x_294_;
goto v_reusejp_298_;
}
else
{
lean_object* v_reuseFailAlloc_302_; 
v_reuseFailAlloc_302_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_302_, 0, v_satExpr_286_);
lean_ctor_set(v_reuseFailAlloc_302_, 1, v_hypQueue_287_);
lean_ctor_set(v_reuseFailAlloc_302_, 2, v_usedHyps_288_);
lean_ctor_set(v_reuseFailAlloc_302_, 3, v___x_297_);
lean_ctor_set(v_reuseFailAlloc_302_, 4, v_solverTimeBudgetMs_291_);
lean_ctor_set(v_reuseFailAlloc_302_, 5, v_roundBudget_292_);
lean_ctor_set_uint8(v_reuseFailAlloc_302_, sizeof(void*)*6, v_didChange_289_);
v___x_299_ = v_reuseFailAlloc_302_;
goto v_reusejp_298_;
}
v_reusejp_298_:
{
lean_object* v___x_300_; uint8_t v_tag_301_; 
v___x_300_ = lean_st_ref_put(v_a_283_, v___x_299_);
v_tag_301_ = 0;
struct lean_results_1 _res = {v___x_296_, v_tag_301_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_modifyTheoryState___redArg___boxed(lean_object* v_f_304_, lean_object* v_a_305_, lean_object* v_a_306_){
_start:
{
lean_object* v_res_307_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_modifyTheoryState___redArg(v_f_304_, v_a_305_);
v_res_307_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_307_, 0, _res.v0);
}
lean_dec(v_a_305_);
return v_res_307_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_modifyTheoryState(lean_object* v_f_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_, lean_object* v_a_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_){
_start:
{
lean_object* v___x_324_; lean_object* v_satExpr_325_; lean_object* v_hypQueue_326_; lean_object* v_usedHyps_327_; uint8_t v_didChange_328_; lean_object* v_theoryState_329_; lean_object* v_solverTimeBudgetMs_330_; lean_object* v_roundBudget_331_; lean_object* v___x_333_; uint8_t v_isShared_334_; uint8_t v_isSharedCheck_342_; 
v___x_324_ = lean_st_ref_take(v_a_310_);
v_satExpr_325_ = lean_ctor_get(v___x_324_, 0);
v_hypQueue_326_ = lean_ctor_get(v___x_324_, 1);
v_usedHyps_327_ = lean_ctor_get(v___x_324_, 2);
v_didChange_328_ = lean_ctor_get_uint8(v___x_324_, sizeof(void*)*6);
v_theoryState_329_ = lean_ctor_get(v___x_324_, 3);
v_solverTimeBudgetMs_330_ = lean_ctor_get(v___x_324_, 4);
v_roundBudget_331_ = lean_ctor_get(v___x_324_, 5);
v_isSharedCheck_342_ = !lean_is_exclusive(v___x_324_);
if (v_isSharedCheck_342_ == 0)
{
v___x_333_ = v___x_324_;
v_isShared_334_ = v_isSharedCheck_342_;
goto v_resetjp_332_;
}
else
{
lean_inc(v_roundBudget_331_);
lean_inc(v_solverTimeBudgetMs_330_);
lean_inc(v_theoryState_329_);
lean_inc(v_usedHyps_327_);
lean_inc(v_hypQueue_326_);
lean_inc(v_satExpr_325_);
lean_dec(v___x_324_);
v___x_333_ = lean_box(0);
v_isShared_334_ = v_isSharedCheck_342_;
goto v_resetjp_332_;
}
v_resetjp_332_:
{
lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_338_; 
v___x_335_ = lean_box(0);
v___x_336_ = lean_apply_1(v_f_308_, v_theoryState_329_);
if (v_isShared_334_ == 0)
{
lean_ctor_set(v___x_333_, 3, v___x_336_);
v___x_338_ = v___x_333_;
goto v_reusejp_337_;
}
else
{
lean_object* v_reuseFailAlloc_341_; 
v_reuseFailAlloc_341_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_341_, 0, v_satExpr_325_);
lean_ctor_set(v_reuseFailAlloc_341_, 1, v_hypQueue_326_);
lean_ctor_set(v_reuseFailAlloc_341_, 2, v_usedHyps_327_);
lean_ctor_set(v_reuseFailAlloc_341_, 3, v___x_336_);
lean_ctor_set(v_reuseFailAlloc_341_, 4, v_solverTimeBudgetMs_330_);
lean_ctor_set(v_reuseFailAlloc_341_, 5, v_roundBudget_331_);
lean_ctor_set_uint8(v_reuseFailAlloc_341_, sizeof(void*)*6, v_didChange_328_);
v___x_338_ = v_reuseFailAlloc_341_;
goto v_reusejp_337_;
}
v_reusejp_337_:
{
lean_object* v___x_339_; uint8_t v_tag_340_; 
v___x_339_ = lean_st_ref_put(v_a_310_, v___x_338_);
v_tag_340_ = 0;
struct lean_results_1 _res = {v___x_335_, v_tag_340_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_modifyTheoryState___boxed(lean_object* v_f_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_, lean_object* v_a_349_, lean_object* v_a_350_, lean_object* v_a_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_, lean_object* v_a_356_, lean_object* v_a_357_, lean_object* v_a_358_){
_start:
{
lean_object* v_res_359_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_modifyTheoryState(v_f_343_, v_a_344_, v_a_345_, v_a_346_, v_a_347_, v_a_348_, v_a_349_, v_a_350_, v_a_351_, v_a_352_, v_a_353_, v_a_354_, v_a_355_, v_a_356_, v_a_357_);
v_res_359_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_359_, 0, _res.v0);
}
lean_dec(v_a_357_);
lean_dec_ref(v_a_356_);
lean_dec(v_a_355_);
lean_dec_ref(v_a_354_);
lean_dec(v_a_353_);
lean_dec_ref(v_a_352_);
lean_dec(v_a_351_);
lean_dec_ref(v_a_350_);
lean_dec(v_a_349_);
lean_dec(v_a_348_);
lean_dec_ref(v_a_347_);
lean_dec(v_a_346_);
lean_dec(v_a_345_);
lean_dec_ref(v_a_344_);
return v_res_359_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__0(void){
_start:
{
lean_object* v___x_360_; 
v___x_360_ = l_Std_Internal_Sat_AIG_empty___redArg();
return v___x_360_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__1(void){
_start:
{
lean_object* v___x_361_; lean_object* v___x_362_; 
v___x_361_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__0, &l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__0);
v___x_362_ = l_Std_Internal_Sat_AIG_toCNF_State_empty___redArg(v___x_361_);
return v___x_362_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__2(void){
_start:
{
lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; 
v___x_363_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__1);
v___x_364_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__2, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__2_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__2);
v___x_365_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__0, &l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__0);
v___x_366_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_366_, 0, v___x_365_);
lean_ctor_set(v___x_366_, 1, v___x_364_);
lean_ctor_set(v___x_366_, 2, v___x_363_);
return v___x_366_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg(lean_object* v_a_367_){
_start:
{
lean_object* v___x_369_; lean_object* v_theoryState_370_; lean_object* v_satExpr_371_; lean_object* v_hypQueue_372_; lean_object* v_usedHyps_373_; uint8_t v_didChange_374_; lean_object* v_solverTimeBudgetMs_375_; lean_object* v_roundBudget_376_; lean_object* v___x_378_; uint8_t v_isShared_379_; uint8_t v_isSharedCheck_401_; 
v___x_369_ = lean_st_ref_take(v_a_367_);
v_theoryState_370_ = lean_ctor_get(v___x_369_, 3);
v_satExpr_371_ = lean_ctor_get(v___x_369_, 0);
v_hypQueue_372_ = lean_ctor_get(v___x_369_, 1);
v_usedHyps_373_ = lean_ctor_get(v___x_369_, 2);
v_didChange_374_ = lean_ctor_get_uint8(v___x_369_, sizeof(void*)*6);
v_solverTimeBudgetMs_375_ = lean_ctor_get(v___x_369_, 4);
v_roundBudget_376_ = lean_ctor_get(v___x_369_, 5);
v_isSharedCheck_401_ = !lean_is_exclusive(v___x_369_);
if (v_isSharedCheck_401_ == 0)
{
v___x_378_ = v___x_369_;
v_isShared_379_ = v_isSharedCheck_401_;
goto v_resetjp_377_;
}
else
{
lean_inc(v_roundBudget_376_);
lean_inc(v_solverTimeBudgetMs_375_);
lean_inc(v_theoryState_370_);
lean_inc(v_usedHyps_373_);
lean_inc(v_hypQueue_372_);
lean_inc(v_satExpr_371_);
lean_dec(v___x_369_);
v___x_378_ = lean_box(0);
v_isShared_379_ = v_isSharedCheck_401_;
goto v_resetjp_377_;
}
v_resetjp_377_:
{
lean_object* v_eprState_380_; lean_object* v_satSolver_381_; lean_object* v___x_383_; uint8_t v_isShared_384_; uint8_t v_isSharedCheck_397_; 
v_eprState_380_ = lean_ctor_get(v_theoryState_370_, 2);
v_satSolver_381_ = lean_ctor_get(v_theoryState_370_, 4);
v_isSharedCheck_397_ = !lean_is_exclusive(v_theoryState_370_);
if (v_isSharedCheck_397_ == 0)
{
lean_object* v_unused_398_; lean_object* v_unused_399_; lean_object* v_unused_400_; 
v_unused_398_ = lean_ctor_get(v_theoryState_370_, 3);
lean_dec(v_unused_398_);
v_unused_399_ = lean_ctor_get(v_theoryState_370_, 1);
lean_dec(v_unused_399_);
v_unused_400_ = lean_ctor_get(v_theoryState_370_, 0);
lean_dec(v_unused_400_);
v___x_383_ = v_theoryState_370_;
v_isShared_384_ = v_isSharedCheck_397_;
goto v_resetjp_382_;
}
else
{
lean_inc(v_satSolver_381_);
lean_inc(v_eprState_380_);
lean_dec(v_theoryState_370_);
v___x_383_ = lean_box(0);
v_isShared_384_ = v_isSharedCheck_397_;
goto v_resetjp_382_;
}
v_resetjp_382_:
{
lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_390_; 
v___x_385_ = lean_box(0);
v___x_386_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__1);
v___x_387_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__2);
v___x_388_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6);
if (v_isShared_384_ == 0)
{
lean_ctor_set(v___x_383_, 3, v___x_388_);
lean_ctor_set(v___x_383_, 1, v___x_387_);
lean_ctor_set(v___x_383_, 0, v___x_386_);
v___x_390_ = v___x_383_;
goto v_reusejp_389_;
}
else
{
lean_object* v_reuseFailAlloc_396_; 
v_reuseFailAlloc_396_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_396_, 0, v___x_386_);
lean_ctor_set(v_reuseFailAlloc_396_, 1, v___x_387_);
lean_ctor_set(v_reuseFailAlloc_396_, 2, v_eprState_380_);
lean_ctor_set(v_reuseFailAlloc_396_, 3, v___x_388_);
lean_ctor_set(v_reuseFailAlloc_396_, 4, v_satSolver_381_);
v___x_390_ = v_reuseFailAlloc_396_;
goto v_reusejp_389_;
}
v_reusejp_389_:
{
lean_object* v___x_392_; 
if (v_isShared_379_ == 0)
{
lean_ctor_set(v___x_378_, 3, v___x_390_);
v___x_392_ = v___x_378_;
goto v_reusejp_391_;
}
else
{
lean_object* v_reuseFailAlloc_395_; 
v_reuseFailAlloc_395_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_395_, 0, v_satExpr_371_);
lean_ctor_set(v_reuseFailAlloc_395_, 1, v_hypQueue_372_);
lean_ctor_set(v_reuseFailAlloc_395_, 2, v_usedHyps_373_);
lean_ctor_set(v_reuseFailAlloc_395_, 3, v___x_390_);
lean_ctor_set(v_reuseFailAlloc_395_, 4, v_solverTimeBudgetMs_375_);
lean_ctor_set(v_reuseFailAlloc_395_, 5, v_roundBudget_376_);
lean_ctor_set_uint8(v_reuseFailAlloc_395_, sizeof(void*)*6, v_didChange_374_);
v___x_392_ = v_reuseFailAlloc_395_;
goto v_reusejp_391_;
}
v_reusejp_391_:
{
lean_object* v___x_393_; uint8_t v_tag_394_; 
v___x_393_ = lean_st_ref_put(v_a_367_, v___x_392_);
v_tag_394_ = 0;
struct lean_results_1 _res = {v___x_385_, v_tag_394_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___boxed(lean_object* v_a_402_, lean_object* v_a_403_){
_start:
{
lean_object* v_res_404_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg(v_a_402_);
v_res_404_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_404_, 0, _res.v0);
}
lean_dec(v_a_402_);
return v_res_404_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches(lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_, lean_object* v_a_408_, lean_object* v_a_409_, lean_object* v_a_410_, lean_object* v_a_411_, lean_object* v_a_412_, lean_object* v_a_413_, lean_object* v_a_414_, lean_object* v_a_415_, lean_object* v_a_416_, lean_object* v_a_417_, lean_object* v_a_418_){
_start:
{
lean_object* v___x_420_; lean_object* v_satExpr_421_; lean_object* v_hypQueue_422_; lean_object* v_usedHyps_423_; uint8_t v_didChange_424_; lean_object* v_theoryState_425_; lean_object* v_solverTimeBudgetMs_426_; lean_object* v_roundBudget_427_; lean_object* v___x_429_; uint8_t v_isShared_430_; uint8_t v_isSharedCheck_452_; 
v___x_420_ = lean_st_ref_take(v_a_406_);
v_satExpr_421_ = lean_ctor_get(v___x_420_, 0);
v_hypQueue_422_ = lean_ctor_get(v___x_420_, 1);
v_usedHyps_423_ = lean_ctor_get(v___x_420_, 2);
v_didChange_424_ = lean_ctor_get_uint8(v___x_420_, sizeof(void*)*6);
v_theoryState_425_ = lean_ctor_get(v___x_420_, 3);
v_solverTimeBudgetMs_426_ = lean_ctor_get(v___x_420_, 4);
v_roundBudget_427_ = lean_ctor_get(v___x_420_, 5);
v_isSharedCheck_452_ = !lean_is_exclusive(v___x_420_);
if (v_isSharedCheck_452_ == 0)
{
v___x_429_ = v___x_420_;
v_isShared_430_ = v_isSharedCheck_452_;
goto v_resetjp_428_;
}
else
{
lean_inc(v_roundBudget_427_);
lean_inc(v_solverTimeBudgetMs_426_);
lean_inc(v_theoryState_425_);
lean_inc(v_usedHyps_423_);
lean_inc(v_hypQueue_422_);
lean_inc(v_satExpr_421_);
lean_dec(v___x_420_);
v___x_429_ = lean_box(0);
v_isShared_430_ = v_isSharedCheck_452_;
goto v_resetjp_428_;
}
v_resetjp_428_:
{
lean_object* v_eprState_431_; lean_object* v_satSolver_432_; lean_object* v___x_434_; uint8_t v_isShared_435_; uint8_t v_isSharedCheck_448_; 
v_eprState_431_ = lean_ctor_get(v_theoryState_425_, 2);
v_satSolver_432_ = lean_ctor_get(v_theoryState_425_, 4);
v_isSharedCheck_448_ = !lean_is_exclusive(v_theoryState_425_);
if (v_isSharedCheck_448_ == 0)
{
lean_object* v_unused_449_; lean_object* v_unused_450_; lean_object* v_unused_451_; 
v_unused_449_ = lean_ctor_get(v_theoryState_425_, 3);
lean_dec(v_unused_449_);
v_unused_450_ = lean_ctor_get(v_theoryState_425_, 1);
lean_dec(v_unused_450_);
v_unused_451_ = lean_ctor_get(v_theoryState_425_, 0);
lean_dec(v_unused_451_);
v___x_434_ = v_theoryState_425_;
v_isShared_435_ = v_isSharedCheck_448_;
goto v_resetjp_433_;
}
else
{
lean_inc(v_satSolver_432_);
lean_inc(v_eprState_431_);
lean_dec(v_theoryState_425_);
v___x_434_ = lean_box(0);
v_isShared_435_ = v_isSharedCheck_448_;
goto v_resetjp_433_;
}
v_resetjp_433_:
{
lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_441_; 
v___x_436_ = lean_box(0);
v___x_437_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__1);
v___x_438_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__2);
v___x_439_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6);
if (v_isShared_435_ == 0)
{
lean_ctor_set(v___x_434_, 3, v___x_439_);
lean_ctor_set(v___x_434_, 1, v___x_438_);
lean_ctor_set(v___x_434_, 0, v___x_437_);
v___x_441_ = v___x_434_;
goto v_reusejp_440_;
}
else
{
lean_object* v_reuseFailAlloc_447_; 
v_reuseFailAlloc_447_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_447_, 0, v___x_437_);
lean_ctor_set(v_reuseFailAlloc_447_, 1, v___x_438_);
lean_ctor_set(v_reuseFailAlloc_447_, 2, v_eprState_431_);
lean_ctor_set(v_reuseFailAlloc_447_, 3, v___x_439_);
lean_ctor_set(v_reuseFailAlloc_447_, 4, v_satSolver_432_);
v___x_441_ = v_reuseFailAlloc_447_;
goto v_reusejp_440_;
}
v_reusejp_440_:
{
lean_object* v___x_443_; 
if (v_isShared_430_ == 0)
{
lean_ctor_set(v___x_429_, 3, v___x_441_);
v___x_443_ = v___x_429_;
goto v_reusejp_442_;
}
else
{
lean_object* v_reuseFailAlloc_446_; 
v_reuseFailAlloc_446_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_446_, 0, v_satExpr_421_);
lean_ctor_set(v_reuseFailAlloc_446_, 1, v_hypQueue_422_);
lean_ctor_set(v_reuseFailAlloc_446_, 2, v_usedHyps_423_);
lean_ctor_set(v_reuseFailAlloc_446_, 3, v___x_441_);
lean_ctor_set(v_reuseFailAlloc_446_, 4, v_solverTimeBudgetMs_426_);
lean_ctor_set(v_reuseFailAlloc_446_, 5, v_roundBudget_427_);
lean_ctor_set_uint8(v_reuseFailAlloc_446_, sizeof(void*)*6, v_didChange_424_);
v___x_443_ = v_reuseFailAlloc_446_;
goto v_reusejp_442_;
}
v_reusejp_442_:
{
lean_object* v___x_444_; uint8_t v_tag_445_; 
v___x_444_ = lean_st_ref_put(v_a_406_, v___x_443_);
v_tag_445_ = 0;
struct lean_results_1 _res = {v___x_436_, v_tag_445_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___boxed(lean_object* v_a_453_, lean_object* v_a_454_, lean_object* v_a_455_, lean_object* v_a_456_, lean_object* v_a_457_, lean_object* v_a_458_, lean_object* v_a_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_, lean_object* v_a_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_, lean_object* v_a_467_){
_start:
{
lean_object* v_res_468_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches(v_a_453_, v_a_454_, v_a_455_, v_a_456_, v_a_457_, v_a_458_, v_a_459_, v_a_460_, v_a_461_, v_a_462_, v_a_463_, v_a_464_, v_a_465_, v_a_466_);
v_res_468_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_468_, 0, _res.v0);
}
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
lean_dec(v_a_455_);
lean_dec(v_a_454_);
lean_dec_ref(v_a_453_);
return v_res_468_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_pushNewHyp___redArg(lean_object* v_hyp_469_, lean_object* v_a_470_){
_start:
{
lean_object* v___x_472_; lean_object* v_satExpr_473_; lean_object* v_hypQueue_474_; lean_object* v_usedHyps_475_; uint8_t v_didChange_476_; lean_object* v_theoryState_477_; lean_object* v_solverTimeBudgetMs_478_; lean_object* v_roundBudget_479_; lean_object* v___x_481_; uint8_t v_isShared_482_; uint8_t v_isSharedCheck_490_; 
v___x_472_ = lean_st_ref_take(v_a_470_);
v_satExpr_473_ = lean_ctor_get(v___x_472_, 0);
v_hypQueue_474_ = lean_ctor_get(v___x_472_, 1);
v_usedHyps_475_ = lean_ctor_get(v___x_472_, 2);
v_didChange_476_ = lean_ctor_get_uint8(v___x_472_, sizeof(void*)*6);
v_theoryState_477_ = lean_ctor_get(v___x_472_, 3);
v_solverTimeBudgetMs_478_ = lean_ctor_get(v___x_472_, 4);
v_roundBudget_479_ = lean_ctor_get(v___x_472_, 5);
v_isSharedCheck_490_ = !lean_is_exclusive(v___x_472_);
if (v_isSharedCheck_490_ == 0)
{
v___x_481_ = v___x_472_;
v_isShared_482_ = v_isSharedCheck_490_;
goto v_resetjp_480_;
}
else
{
lean_inc(v_roundBudget_479_);
lean_inc(v_solverTimeBudgetMs_478_);
lean_inc(v_theoryState_477_);
lean_inc(v_usedHyps_475_);
lean_inc(v_hypQueue_474_);
lean_inc(v_satExpr_473_);
lean_dec(v___x_472_);
v___x_481_ = lean_box(0);
v_isShared_482_ = v_isSharedCheck_490_;
goto v_resetjp_480_;
}
v_resetjp_480_:
{
lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_486_; 
v___x_483_ = lean_box(0);
v___x_484_ = lean_array_push(v_hypQueue_474_, v_hyp_469_);
if (v_isShared_482_ == 0)
{
lean_ctor_set(v___x_481_, 1, v___x_484_);
v___x_486_ = v___x_481_;
goto v_reusejp_485_;
}
else
{
lean_object* v_reuseFailAlloc_489_; 
v_reuseFailAlloc_489_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_489_, 0, v_satExpr_473_);
lean_ctor_set(v_reuseFailAlloc_489_, 1, v___x_484_);
lean_ctor_set(v_reuseFailAlloc_489_, 2, v_usedHyps_475_);
lean_ctor_set(v_reuseFailAlloc_489_, 3, v_theoryState_477_);
lean_ctor_set(v_reuseFailAlloc_489_, 4, v_solverTimeBudgetMs_478_);
lean_ctor_set(v_reuseFailAlloc_489_, 5, v_roundBudget_479_);
lean_ctor_set_uint8(v_reuseFailAlloc_489_, sizeof(void*)*6, v_didChange_476_);
v___x_486_ = v_reuseFailAlloc_489_;
goto v_reusejp_485_;
}
v_reusejp_485_:
{
lean_object* v___x_487_; uint8_t v_tag_488_; 
v___x_487_ = lean_st_ref_put(v_a_470_, v___x_486_);
v_tag_488_ = 0;
struct lean_results_1 _res = {v___x_483_, v_tag_488_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_pushNewHyp___redArg___boxed(lean_object* v_hyp_491_, lean_object* v_a_492_, lean_object* v_a_493_){
_start:
{
lean_object* v_res_494_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_pushNewHyp___redArg(v_hyp_491_, v_a_492_);
v_res_494_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_494_, 0, _res.v0);
}
lean_dec(v_a_492_);
return v_res_494_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_pushNewHyp(lean_object* v_hyp_495_, lean_object* v_a_496_, lean_object* v_a_497_, lean_object* v_a_498_, lean_object* v_a_499_, lean_object* v_a_500_, lean_object* v_a_501_, lean_object* v_a_502_, lean_object* v_a_503_, lean_object* v_a_504_, lean_object* v_a_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_, lean_object* v_a_509_){
_start:
{
lean_object* v___x_511_; lean_object* v_satExpr_512_; lean_object* v_hypQueue_513_; lean_object* v_usedHyps_514_; uint8_t v_didChange_515_; lean_object* v_theoryState_516_; lean_object* v_solverTimeBudgetMs_517_; lean_object* v_roundBudget_518_; lean_object* v___x_520_; uint8_t v_isShared_521_; uint8_t v_isSharedCheck_529_; 
v___x_511_ = lean_st_ref_take(v_a_497_);
v_satExpr_512_ = lean_ctor_get(v___x_511_, 0);
v_hypQueue_513_ = lean_ctor_get(v___x_511_, 1);
v_usedHyps_514_ = lean_ctor_get(v___x_511_, 2);
v_didChange_515_ = lean_ctor_get_uint8(v___x_511_, sizeof(void*)*6);
v_theoryState_516_ = lean_ctor_get(v___x_511_, 3);
v_solverTimeBudgetMs_517_ = lean_ctor_get(v___x_511_, 4);
v_roundBudget_518_ = lean_ctor_get(v___x_511_, 5);
v_isSharedCheck_529_ = !lean_is_exclusive(v___x_511_);
if (v_isSharedCheck_529_ == 0)
{
v___x_520_ = v___x_511_;
v_isShared_521_ = v_isSharedCheck_529_;
goto v_resetjp_519_;
}
else
{
lean_inc(v_roundBudget_518_);
lean_inc(v_solverTimeBudgetMs_517_);
lean_inc(v_theoryState_516_);
lean_inc(v_usedHyps_514_);
lean_inc(v_hypQueue_513_);
lean_inc(v_satExpr_512_);
lean_dec(v___x_511_);
v___x_520_ = lean_box(0);
v_isShared_521_ = v_isSharedCheck_529_;
goto v_resetjp_519_;
}
v_resetjp_519_:
{
lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_525_; 
v___x_522_ = lean_box(0);
v___x_523_ = lean_array_push(v_hypQueue_513_, v_hyp_495_);
if (v_isShared_521_ == 0)
{
lean_ctor_set(v___x_520_, 1, v___x_523_);
v___x_525_ = v___x_520_;
goto v_reusejp_524_;
}
else
{
lean_object* v_reuseFailAlloc_528_; 
v_reuseFailAlloc_528_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_528_, 0, v_satExpr_512_);
lean_ctor_set(v_reuseFailAlloc_528_, 1, v___x_523_);
lean_ctor_set(v_reuseFailAlloc_528_, 2, v_usedHyps_514_);
lean_ctor_set(v_reuseFailAlloc_528_, 3, v_theoryState_516_);
lean_ctor_set(v_reuseFailAlloc_528_, 4, v_solverTimeBudgetMs_517_);
lean_ctor_set(v_reuseFailAlloc_528_, 5, v_roundBudget_518_);
lean_ctor_set_uint8(v_reuseFailAlloc_528_, sizeof(void*)*6, v_didChange_515_);
v___x_525_ = v_reuseFailAlloc_528_;
goto v_reusejp_524_;
}
v_reusejp_524_:
{
lean_object* v___x_526_; uint8_t v_tag_527_; 
v___x_526_ = lean_st_ref_put(v_a_497_, v___x_525_);
v_tag_527_ = 0;
struct lean_results_1 _res = {v___x_522_, v_tag_527_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_pushNewHyp___boxed(lean_object* v_hyp_530_, lean_object* v_a_531_, lean_object* v_a_532_, lean_object* v_a_533_, lean_object* v_a_534_, lean_object* v_a_535_, lean_object* v_a_536_, lean_object* v_a_537_, lean_object* v_a_538_, lean_object* v_a_539_, lean_object* v_a_540_, lean_object* v_a_541_, lean_object* v_a_542_, lean_object* v_a_543_, lean_object* v_a_544_, lean_object* v_a_545_){
_start:
{
lean_object* v_res_546_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_pushNewHyp(v_hyp_530_, v_a_531_, v_a_532_, v_a_533_, v_a_534_, v_a_535_, v_a_536_, v_a_537_, v_a_538_, v_a_539_, v_a_540_, v_a_541_, v_a_542_, v_a_543_, v_a_544_);
v_res_546_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_546_, 0, _res.v0);
}
lean_dec(v_a_544_);
lean_dec_ref(v_a_543_);
lean_dec(v_a_542_);
lean_dec_ref(v_a_541_);
lean_dec(v_a_540_);
lean_dec_ref(v_a_539_);
lean_dec(v_a_538_);
lean_dec_ref(v_a_537_);
lean_dec(v_a_536_);
lean_dec(v_a_535_);
lean_dec_ref(v_a_534_);
lean_dec(v_a_533_);
lean_dec(v_a_532_);
lean_dec_ref(v_a_531_);
return v_res_546_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getUsedHyps___redArg(lean_object* v_a_547_){
_start:
{
lean_object* v___x_549_; lean_object* v_usedHyps_550_; uint8_t v_tag_551_; 
v___x_549_ = lean_st_ref_get(v_a_547_);
v_usedHyps_550_ = lean_ctor_get(v___x_549_, 2);
lean_inc_ref(v_usedHyps_550_);
lean_dec(v___x_549_);
v_tag_551_ = 0;
struct lean_results_1 _res = {v_usedHyps_550_, v_tag_551_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getUsedHyps___redArg___boxed(lean_object* v_a_552_, lean_object* v_a_553_){
_start:
{
lean_object* v_res_554_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_getUsedHyps___redArg(v_a_552_);
v_res_554_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_554_, 0, _res.v0);
}
lean_dec(v_a_552_);
return v_res_554_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getUsedHyps(lean_object* v_a_555_, lean_object* v_a_556_, lean_object* v_a_557_, lean_object* v_a_558_, lean_object* v_a_559_, lean_object* v_a_560_, lean_object* v_a_561_, lean_object* v_a_562_, lean_object* v_a_563_, lean_object* v_a_564_, lean_object* v_a_565_, lean_object* v_a_566_, lean_object* v_a_567_, lean_object* v_a_568_){
_start:
{
lean_object* v___x_570_; lean_object* v_usedHyps_571_; uint8_t v_tag_572_; 
v___x_570_ = lean_st_ref_get(v_a_556_);
v_usedHyps_571_ = lean_ctor_get(v___x_570_, 2);
lean_inc_ref(v_usedHyps_571_);
lean_dec(v___x_570_);
v_tag_572_ = 0;
struct lean_results_1 _res = {v_usedHyps_571_, v_tag_572_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getUsedHyps___boxed(lean_object* v_a_573_, lean_object* v_a_574_, lean_object* v_a_575_, lean_object* v_a_576_, lean_object* v_a_577_, lean_object* v_a_578_, lean_object* v_a_579_, lean_object* v_a_580_, lean_object* v_a_581_, lean_object* v_a_582_, lean_object* v_a_583_, lean_object* v_a_584_, lean_object* v_a_585_, lean_object* v_a_586_, lean_object* v_a_587_){
_start:
{
lean_object* v_res_588_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_getUsedHyps(v_a_573_, v_a_574_, v_a_575_, v_a_576_, v_a_577_, v_a_578_, v_a_579_, v_a_580_, v_a_581_, v_a_582_, v_a_583_, v_a_584_, v_a_585_, v_a_586_);
v_res_588_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_588_, 0, _res.v0);
}
lean_dec(v_a_586_);
lean_dec_ref(v_a_585_);
lean_dec(v_a_584_);
lean_dec_ref(v_a_583_);
lean_dec(v_a_582_);
lean_dec_ref(v_a_581_);
lean_dec(v_a_580_);
lean_dec_ref(v_a_579_);
lean_dec(v_a_578_);
lean_dec(v_a_577_);
lean_dec_ref(v_a_576_);
lean_dec(v_a_575_);
lean_dec(v_a_574_);
lean_dec_ref(v_a_573_);
return v_res_588_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___redArg(lean_object* v_a_591_){
_start:
{
lean_object* v___x_593_; lean_object* v_satExpr_594_; lean_object* v_hypQueue_595_; lean_object* v_usedHyps_596_; uint8_t v_didChange_597_; lean_object* v_theoryState_598_; lean_object* v_solverTimeBudgetMs_599_; lean_object* v_roundBudget_600_; lean_object* v___x_602_; uint8_t v_isShared_603_; uint8_t v_isSharedCheck_611_; 
v___x_593_ = lean_st_ref_take(v_a_591_);
v_satExpr_594_ = lean_ctor_get(v___x_593_, 0);
v_hypQueue_595_ = lean_ctor_get(v___x_593_, 1);
v_usedHyps_596_ = lean_ctor_get(v___x_593_, 2);
v_didChange_597_ = lean_ctor_get_uint8(v___x_593_, sizeof(void*)*6);
v_theoryState_598_ = lean_ctor_get(v___x_593_, 3);
v_solverTimeBudgetMs_599_ = lean_ctor_get(v___x_593_, 4);
v_roundBudget_600_ = lean_ctor_get(v___x_593_, 5);
v_isSharedCheck_611_ = !lean_is_exclusive(v___x_593_);
if (v_isSharedCheck_611_ == 0)
{
v___x_602_ = v___x_593_;
v_isShared_603_ = v_isSharedCheck_611_;
goto v_resetjp_601_;
}
else
{
lean_inc(v_roundBudget_600_);
lean_inc(v_solverTimeBudgetMs_599_);
lean_inc(v_theoryState_598_);
lean_inc(v_usedHyps_596_);
lean_inc(v_hypQueue_595_);
lean_inc(v_satExpr_594_);
lean_dec(v___x_593_);
v___x_602_ = lean_box(0);
v_isShared_603_ = v_isSharedCheck_611_;
goto v_resetjp_601_;
}
v_resetjp_601_:
{
lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_607_; 
v___x_604_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___redArg___closed__0));
v___x_605_ = l_Array_append___redArg(v_usedHyps_596_, v_hypQueue_595_);
if (v_isShared_603_ == 0)
{
lean_ctor_set(v___x_602_, 2, v___x_605_);
lean_ctor_set(v___x_602_, 1, v___x_604_);
v___x_607_ = v___x_602_;
goto v_reusejp_606_;
}
else
{
lean_object* v_reuseFailAlloc_610_; 
v_reuseFailAlloc_610_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_610_, 0, v_satExpr_594_);
lean_ctor_set(v_reuseFailAlloc_610_, 1, v___x_604_);
lean_ctor_set(v_reuseFailAlloc_610_, 2, v___x_605_);
lean_ctor_set(v_reuseFailAlloc_610_, 3, v_theoryState_598_);
lean_ctor_set(v_reuseFailAlloc_610_, 4, v_solverTimeBudgetMs_599_);
lean_ctor_set(v_reuseFailAlloc_610_, 5, v_roundBudget_600_);
lean_ctor_set_uint8(v_reuseFailAlloc_610_, sizeof(void*)*6, v_didChange_597_);
v___x_607_ = v_reuseFailAlloc_610_;
goto v_reusejp_606_;
}
v_reusejp_606_:
{
lean_object* v___x_608_; uint8_t v_tag_609_; 
v___x_608_ = lean_st_ref_put(v_a_591_, v___x_607_);
v_tag_609_ = 0;
struct lean_results_1 _res = {v_hypQueue_595_, v_tag_609_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___redArg___boxed(lean_object* v_a_612_, lean_object* v_a_613_){
_start:
{
lean_object* v_res_614_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___redArg(v_a_612_);
v_res_614_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_614_, 0, _res.v0);
}
lean_dec(v_a_612_);
return v_res_614_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps(lean_object* v_a_615_, lean_object* v_a_616_, lean_object* v_a_617_, lean_object* v_a_618_, lean_object* v_a_619_, lean_object* v_a_620_, lean_object* v_a_621_, lean_object* v_a_622_, lean_object* v_a_623_, lean_object* v_a_624_, lean_object* v_a_625_, lean_object* v_a_626_, lean_object* v_a_627_, lean_object* v_a_628_){
_start:
{
lean_object* v___x_630_; lean_object* v_satExpr_631_; lean_object* v_hypQueue_632_; lean_object* v_usedHyps_633_; uint8_t v_didChange_634_; lean_object* v_theoryState_635_; lean_object* v_solverTimeBudgetMs_636_; lean_object* v_roundBudget_637_; lean_object* v___x_639_; uint8_t v_isShared_640_; uint8_t v_isSharedCheck_648_; 
v___x_630_ = lean_st_ref_take(v_a_616_);
v_satExpr_631_ = lean_ctor_get(v___x_630_, 0);
v_hypQueue_632_ = lean_ctor_get(v___x_630_, 1);
v_usedHyps_633_ = lean_ctor_get(v___x_630_, 2);
v_didChange_634_ = lean_ctor_get_uint8(v___x_630_, sizeof(void*)*6);
v_theoryState_635_ = lean_ctor_get(v___x_630_, 3);
v_solverTimeBudgetMs_636_ = lean_ctor_get(v___x_630_, 4);
v_roundBudget_637_ = lean_ctor_get(v___x_630_, 5);
v_isSharedCheck_648_ = !lean_is_exclusive(v___x_630_);
if (v_isSharedCheck_648_ == 0)
{
v___x_639_ = v___x_630_;
v_isShared_640_ = v_isSharedCheck_648_;
goto v_resetjp_638_;
}
else
{
lean_inc(v_roundBudget_637_);
lean_inc(v_solverTimeBudgetMs_636_);
lean_inc(v_theoryState_635_);
lean_inc(v_usedHyps_633_);
lean_inc(v_hypQueue_632_);
lean_inc(v_satExpr_631_);
lean_dec(v___x_630_);
v___x_639_ = lean_box(0);
v_isShared_640_ = v_isSharedCheck_648_;
goto v_resetjp_638_;
}
v_resetjp_638_:
{
lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_644_; 
v___x_641_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___redArg___closed__0));
v___x_642_ = l_Array_append___redArg(v_usedHyps_633_, v_hypQueue_632_);
if (v_isShared_640_ == 0)
{
lean_ctor_set(v___x_639_, 2, v___x_642_);
lean_ctor_set(v___x_639_, 1, v___x_641_);
v___x_644_ = v___x_639_;
goto v_reusejp_643_;
}
else
{
lean_object* v_reuseFailAlloc_647_; 
v_reuseFailAlloc_647_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_647_, 0, v_satExpr_631_);
lean_ctor_set(v_reuseFailAlloc_647_, 1, v___x_641_);
lean_ctor_set(v_reuseFailAlloc_647_, 2, v___x_642_);
lean_ctor_set(v_reuseFailAlloc_647_, 3, v_theoryState_635_);
lean_ctor_set(v_reuseFailAlloc_647_, 4, v_solverTimeBudgetMs_636_);
lean_ctor_set(v_reuseFailAlloc_647_, 5, v_roundBudget_637_);
lean_ctor_set_uint8(v_reuseFailAlloc_647_, sizeof(void*)*6, v_didChange_634_);
v___x_644_ = v_reuseFailAlloc_647_;
goto v_reusejp_643_;
}
v_reusejp_643_:
{
lean_object* v___x_645_; uint8_t v_tag_646_; 
v___x_645_ = lean_st_ref_put(v_a_616_, v___x_644_);
v_tag_646_ = 0;
struct lean_results_1 _res = {v_hypQueue_632_, v_tag_646_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___boxed(lean_object* v_a_649_, lean_object* v_a_650_, lean_object* v_a_651_, lean_object* v_a_652_, lean_object* v_a_653_, lean_object* v_a_654_, lean_object* v_a_655_, lean_object* v_a_656_, lean_object* v_a_657_, lean_object* v_a_658_, lean_object* v_a_659_, lean_object* v_a_660_, lean_object* v_a_661_, lean_object* v_a_662_, lean_object* v_a_663_){
_start:
{
lean_object* v_res_664_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps(v_a_649_, v_a_650_, v_a_651_, v_a_652_, v_a_653_, v_a_654_, v_a_655_, v_a_656_, v_a_657_, v_a_658_, v_a_659_, v_a_660_, v_a_661_, v_a_662_);
v_res_664_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_664_, 0, _res.v0);
}
lean_dec(v_a_662_);
lean_dec_ref(v_a_661_);
lean_dec(v_a_660_);
lean_dec_ref(v_a_659_);
lean_dec(v_a_658_);
lean_dec_ref(v_a_657_);
lean_dec(v_a_656_);
lean_dec_ref(v_a_655_);
lean_dec(v_a_654_);
lean_dec(v_a_653_);
lean_dec_ref(v_a_652_);
lean_dec(v_a_651_);
lean_dec(v_a_650_);
lean_dec_ref(v_a_649_);
return v_res_664_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getTacticContext___redArg(lean_object* v_a_665_){
_start:
{
lean_object* v_tacticContext_667_; uint8_t v_tag_668_; 
v_tacticContext_667_ = lean_ctor_get(v_a_665_, 2);
v_tag_668_ = 0;
lean_inc_ref(v_tacticContext_667_);
struct lean_results_1 _res = {v_tacticContext_667_, v_tag_668_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getTacticContext___redArg___boxed(lean_object* v_a_669_, lean_object* v_a_670_){
_start:
{
lean_object* v_res_671_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_getTacticContext___redArg(v_a_669_);
v_res_671_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_671_, 0, _res.v0);
}
lean_dec_ref(v_a_669_);
return v_res_671_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getTacticContext(lean_object* v_a_672_, lean_object* v_a_673_, lean_object* v_a_674_, lean_object* v_a_675_, lean_object* v_a_676_, lean_object* v_a_677_, lean_object* v_a_678_, lean_object* v_a_679_, lean_object* v_a_680_, lean_object* v_a_681_, lean_object* v_a_682_, lean_object* v_a_683_, lean_object* v_a_684_, lean_object* v_a_685_){
_start:
{
lean_object* v_tacticContext_687_; uint8_t v_tag_688_; 
v_tacticContext_687_ = lean_ctor_get(v_a_672_, 2);
v_tag_688_ = 0;
lean_inc_ref(v_tacticContext_687_);
struct lean_results_1 _res = {v_tacticContext_687_, v_tag_688_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getTacticContext___boxed(lean_object* v_a_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_, lean_object* v_a_693_, lean_object* v_a_694_, lean_object* v_a_695_, lean_object* v_a_696_, lean_object* v_a_697_, lean_object* v_a_698_, lean_object* v_a_699_, lean_object* v_a_700_, lean_object* v_a_701_, lean_object* v_a_702_, lean_object* v_a_703_){
_start:
{
lean_object* v_res_704_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_getTacticContext(v_a_689_, v_a_690_, v_a_691_, v_a_692_, v_a_693_, v_a_694_, v_a_695_, v_a_696_, v_a_697_, v_a_698_, v_a_699_, v_a_700_, v_a_701_, v_a_702_);
v_res_704_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_704_, 0, _res.v0);
}
lean_dec(v_a_702_);
lean_dec_ref(v_a_701_);
lean_dec(v_a_700_);
lean_dec_ref(v_a_699_);
lean_dec(v_a_698_);
lean_dec_ref(v_a_697_);
lean_dec(v_a_696_);
lean_dec_ref(v_a_695_);
lean_dec(v_a_694_);
lean_dec(v_a_693_);
lean_dec_ref(v_a_692_);
lean_dec(v_a_691_);
lean_dec(v_a_690_);
lean_dec_ref(v_a_689_);
return v_res_704_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_hasRefinementProcedures___redArg(lean_object* v_a_705_){
_start:
{
lean_object* v_tacticContext_707_; lean_object* v_config_708_; uint8_t v_uf_709_; 
v_tacticContext_707_ = lean_ctor_get(v_a_705_, 2);
v_config_708_ = lean_ctor_get(v_tacticContext_707_, 5);
v_uf_709_ = lean_ctor_get_uint8(v_config_708_, sizeof(void*)*3 + 11);
if (v_uf_709_ == 0)
{
uint8_t v_epr_710_; uint8_t v_tag_711_; lean_object* v___x_712_; 
v_epr_710_ = lean_ctor_get_uint8(v_config_708_, sizeof(void*)*3 + 12);
v_tag_711_ = 0;
v___x_712_ = lean_box(v_epr_710_);
struct lean_results_1 _res = {v___x_712_, v_tag_711_};
return _res;
}
else
{
uint8_t v_tag_713_; lean_object* v___x_714_; 
v_tag_713_ = 0;
v___x_714_ = lean_box(v_uf_709_);
struct lean_results_1 _res = {v___x_714_, v_tag_713_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_hasRefinementProcedures___redArg___boxed(lean_object* v_a_715_, lean_object* v_a_716_){
_start:
{
lean_object* v_res_717_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_hasRefinementProcedures___redArg(v_a_715_);
v_res_717_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_717_, 0, _res.v0);
}
lean_dec_ref(v_a_715_);
return v_res_717_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_hasRefinementProcedures(lean_object* v_a_718_, lean_object* v_a_719_, lean_object* v_a_720_, lean_object* v_a_721_, lean_object* v_a_722_, lean_object* v_a_723_, lean_object* v_a_724_, lean_object* v_a_725_, lean_object* v_a_726_, lean_object* v_a_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_){
_start:
{
lean_object* v_tacticContext_733_; lean_object* v_config_734_; uint8_t v_uf_735_; 
v_tacticContext_733_ = lean_ctor_get(v_a_718_, 2);
v_config_734_ = lean_ctor_get(v_tacticContext_733_, 5);
v_uf_735_ = lean_ctor_get_uint8(v_config_734_, sizeof(void*)*3 + 11);
if (v_uf_735_ == 0)
{
uint8_t v_epr_736_; uint8_t v_tag_737_; lean_object* v___x_738_; 
v_epr_736_ = lean_ctor_get_uint8(v_config_734_, sizeof(void*)*3 + 12);
v_tag_737_ = 0;
v___x_738_ = lean_box(v_epr_736_);
struct lean_results_1 _res = {v___x_738_, v_tag_737_};
return _res;
}
else
{
uint8_t v_tag_739_; lean_object* v___x_740_; 
v_tag_739_ = 0;
v___x_740_ = lean_box(v_uf_735_);
struct lean_results_1 _res = {v___x_740_, v_tag_739_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_hasRefinementProcedures___boxed(lean_object* v_a_741_, lean_object* v_a_742_, lean_object* v_a_743_, lean_object* v_a_744_, lean_object* v_a_745_, lean_object* v_a_746_, lean_object* v_a_747_, lean_object* v_a_748_, lean_object* v_a_749_, lean_object* v_a_750_, lean_object* v_a_751_, lean_object* v_a_752_, lean_object* v_a_753_, lean_object* v_a_754_, lean_object* v_a_755_){
_start:
{
lean_object* v_res_756_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_hasRefinementProcedures(v_a_741_, v_a_742_, v_a_743_, v_a_744_, v_a_745_, v_a_746_, v_a_747_, v_a_748_, v_a_749_, v_a_750_, v_a_751_, v_a_752_, v_a_753_, v_a_754_);
v_res_756_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_756_, 0, _res.v0);
}
lean_dec(v_a_754_);
lean_dec_ref(v_a_753_);
lean_dec(v_a_752_);
lean_dec_ref(v_a_751_);
lean_dec(v_a_750_);
lean_dec_ref(v_a_749_);
lean_dec(v_a_748_);
lean_dec_ref(v_a_747_);
lean_dec(v_a_746_);
lean_dec(v_a_745_);
lean_dec_ref(v_a_744_);
lean_dec(v_a_743_);
lean_dec(v_a_742_);
lean_dec_ref(v_a_741_);
return v_res_756_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_consumeSolverTime___redArg(lean_object* v_ms_757_, lean_object* v_a_758_){
_start:
{
lean_object* v___x_760_; lean_object* v_satExpr_761_; lean_object* v_hypQueue_762_; lean_object* v_usedHyps_763_; uint8_t v_didChange_764_; lean_object* v_theoryState_765_; lean_object* v_solverTimeBudgetMs_766_; lean_object* v_roundBudget_767_; lean_object* v___x_769_; uint8_t v_isShared_770_; uint8_t v_isSharedCheck_778_; 
v___x_760_ = lean_st_ref_take(v_a_758_);
v_satExpr_761_ = lean_ctor_get(v___x_760_, 0);
v_hypQueue_762_ = lean_ctor_get(v___x_760_, 1);
v_usedHyps_763_ = lean_ctor_get(v___x_760_, 2);
v_didChange_764_ = lean_ctor_get_uint8(v___x_760_, sizeof(void*)*6);
v_theoryState_765_ = lean_ctor_get(v___x_760_, 3);
v_solverTimeBudgetMs_766_ = lean_ctor_get(v___x_760_, 4);
v_roundBudget_767_ = lean_ctor_get(v___x_760_, 5);
v_isSharedCheck_778_ = !lean_is_exclusive(v___x_760_);
if (v_isSharedCheck_778_ == 0)
{
v___x_769_ = v___x_760_;
v_isShared_770_ = v_isSharedCheck_778_;
goto v_resetjp_768_;
}
else
{
lean_inc(v_roundBudget_767_);
lean_inc(v_solverTimeBudgetMs_766_);
lean_inc(v_theoryState_765_);
lean_inc(v_usedHyps_763_);
lean_inc(v_hypQueue_762_);
lean_inc(v_satExpr_761_);
lean_dec(v___x_760_);
v___x_769_ = lean_box(0);
v_isShared_770_ = v_isSharedCheck_778_;
goto v_resetjp_768_;
}
v_resetjp_768_:
{
lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_774_; 
v___x_771_ = lean_box(0);
v___x_772_ = lean_nat_sub(v_solverTimeBudgetMs_766_, v_ms_757_);
lean_dec(v_solverTimeBudgetMs_766_);
if (v_isShared_770_ == 0)
{
lean_ctor_set(v___x_769_, 4, v___x_772_);
v___x_774_ = v___x_769_;
goto v_reusejp_773_;
}
else
{
lean_object* v_reuseFailAlloc_777_; 
v_reuseFailAlloc_777_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_777_, 0, v_satExpr_761_);
lean_ctor_set(v_reuseFailAlloc_777_, 1, v_hypQueue_762_);
lean_ctor_set(v_reuseFailAlloc_777_, 2, v_usedHyps_763_);
lean_ctor_set(v_reuseFailAlloc_777_, 3, v_theoryState_765_);
lean_ctor_set(v_reuseFailAlloc_777_, 4, v___x_772_);
lean_ctor_set(v_reuseFailAlloc_777_, 5, v_roundBudget_767_);
lean_ctor_set_uint8(v_reuseFailAlloc_777_, sizeof(void*)*6, v_didChange_764_);
v___x_774_ = v_reuseFailAlloc_777_;
goto v_reusejp_773_;
}
v_reusejp_773_:
{
lean_object* v___x_775_; uint8_t v_tag_776_; 
v___x_775_ = lean_st_ref_put(v_a_758_, v___x_774_);
v_tag_776_ = 0;
struct lean_results_1 _res = {v___x_771_, v_tag_776_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_consumeSolverTime___redArg___boxed(lean_object* v_ms_779_, lean_object* v_a_780_, lean_object* v_a_781_){
_start:
{
lean_object* v_res_782_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_consumeSolverTime___redArg(v_ms_779_, v_a_780_);
v_res_782_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_782_, 0, _res.v0);
}
lean_dec(v_a_780_);
lean_dec(v_ms_779_);
return v_res_782_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_consumeSolverTime(lean_object* v_ms_783_, lean_object* v_a_784_, lean_object* v_a_785_, lean_object* v_a_786_, lean_object* v_a_787_, lean_object* v_a_788_, lean_object* v_a_789_, lean_object* v_a_790_, lean_object* v_a_791_, lean_object* v_a_792_, lean_object* v_a_793_, lean_object* v_a_794_, lean_object* v_a_795_, lean_object* v_a_796_, lean_object* v_a_797_){
_start:
{
lean_object* v___x_799_; lean_object* v_satExpr_800_; lean_object* v_hypQueue_801_; lean_object* v_usedHyps_802_; uint8_t v_didChange_803_; lean_object* v_theoryState_804_; lean_object* v_solverTimeBudgetMs_805_; lean_object* v_roundBudget_806_; lean_object* v___x_808_; uint8_t v_isShared_809_; uint8_t v_isSharedCheck_817_; 
v___x_799_ = lean_st_ref_take(v_a_785_);
v_satExpr_800_ = lean_ctor_get(v___x_799_, 0);
v_hypQueue_801_ = lean_ctor_get(v___x_799_, 1);
v_usedHyps_802_ = lean_ctor_get(v___x_799_, 2);
v_didChange_803_ = lean_ctor_get_uint8(v___x_799_, sizeof(void*)*6);
v_theoryState_804_ = lean_ctor_get(v___x_799_, 3);
v_solverTimeBudgetMs_805_ = lean_ctor_get(v___x_799_, 4);
v_roundBudget_806_ = lean_ctor_get(v___x_799_, 5);
v_isSharedCheck_817_ = !lean_is_exclusive(v___x_799_);
if (v_isSharedCheck_817_ == 0)
{
v___x_808_ = v___x_799_;
v_isShared_809_ = v_isSharedCheck_817_;
goto v_resetjp_807_;
}
else
{
lean_inc(v_roundBudget_806_);
lean_inc(v_solverTimeBudgetMs_805_);
lean_inc(v_theoryState_804_);
lean_inc(v_usedHyps_802_);
lean_inc(v_hypQueue_801_);
lean_inc(v_satExpr_800_);
lean_dec(v___x_799_);
v___x_808_ = lean_box(0);
v_isShared_809_ = v_isSharedCheck_817_;
goto v_resetjp_807_;
}
v_resetjp_807_:
{
lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_813_; 
v___x_810_ = lean_box(0);
v___x_811_ = lean_nat_sub(v_solverTimeBudgetMs_805_, v_ms_783_);
lean_dec(v_solverTimeBudgetMs_805_);
if (v_isShared_809_ == 0)
{
lean_ctor_set(v___x_808_, 4, v___x_811_);
v___x_813_ = v___x_808_;
goto v_reusejp_812_;
}
else
{
lean_object* v_reuseFailAlloc_816_; 
v_reuseFailAlloc_816_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_816_, 0, v_satExpr_800_);
lean_ctor_set(v_reuseFailAlloc_816_, 1, v_hypQueue_801_);
lean_ctor_set(v_reuseFailAlloc_816_, 2, v_usedHyps_802_);
lean_ctor_set(v_reuseFailAlloc_816_, 3, v_theoryState_804_);
lean_ctor_set(v_reuseFailAlloc_816_, 4, v___x_811_);
lean_ctor_set(v_reuseFailAlloc_816_, 5, v_roundBudget_806_);
lean_ctor_set_uint8(v_reuseFailAlloc_816_, sizeof(void*)*6, v_didChange_803_);
v___x_813_ = v_reuseFailAlloc_816_;
goto v_reusejp_812_;
}
v_reusejp_812_:
{
lean_object* v___x_814_; uint8_t v_tag_815_; 
v___x_814_ = lean_st_ref_put(v_a_785_, v___x_813_);
v_tag_815_ = 0;
struct lean_results_1 _res = {v___x_810_, v_tag_815_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_consumeSolverTime___boxed(lean_object* v_ms_818_, lean_object* v_a_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_a_822_, lean_object* v_a_823_, lean_object* v_a_824_, lean_object* v_a_825_, lean_object* v_a_826_, lean_object* v_a_827_, lean_object* v_a_828_, lean_object* v_a_829_, lean_object* v_a_830_, lean_object* v_a_831_, lean_object* v_a_832_, lean_object* v_a_833_){
_start:
{
lean_object* v_res_834_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_consumeSolverTime(v_ms_818_, v_a_819_, v_a_820_, v_a_821_, v_a_822_, v_a_823_, v_a_824_, v_a_825_, v_a_826_, v_a_827_, v_a_828_, v_a_829_, v_a_830_, v_a_831_, v_a_832_);
v_res_834_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_834_, 0, _res.v0);
}
lean_dec(v_a_832_);
lean_dec_ref(v_a_831_);
lean_dec(v_a_830_);
lean_dec_ref(v_a_829_);
lean_dec(v_a_828_);
lean_dec_ref(v_a_827_);
lean_dec(v_a_826_);
lean_dec_ref(v_a_825_);
lean_dec(v_a_824_);
lean_dec(v_a_823_);
lean_dec_ref(v_a_822_);
lean_dec(v_a_821_);
lean_dec(v_a_820_);
lean_dec_ref(v_a_819_);
lean_dec(v_ms_818_);
return v_res_834_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getSolverTime___redArg(lean_object* v_a_835_){
_start:
{
lean_object* v___x_837_; lean_object* v_solverTimeBudgetMs_838_; uint8_t v_tag_839_; 
v___x_837_ = lean_st_ref_get(v_a_835_);
v_solverTimeBudgetMs_838_ = lean_ctor_get(v___x_837_, 4);
lean_inc(v_solverTimeBudgetMs_838_);
lean_dec(v___x_837_);
v_tag_839_ = 0;
struct lean_results_1 _res = {v_solverTimeBudgetMs_838_, v_tag_839_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getSolverTime___redArg___boxed(lean_object* v_a_840_, lean_object* v_a_841_){
_start:
{
lean_object* v_res_842_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_getSolverTime___redArg(v_a_840_);
v_res_842_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_842_, 0, _res.v0);
}
lean_dec(v_a_840_);
return v_res_842_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getSolverTime(lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_, lean_object* v_a_846_, lean_object* v_a_847_, lean_object* v_a_848_, lean_object* v_a_849_, lean_object* v_a_850_, lean_object* v_a_851_, lean_object* v_a_852_, lean_object* v_a_853_, lean_object* v_a_854_, lean_object* v_a_855_, lean_object* v_a_856_){
_start:
{
lean_object* v___x_858_; lean_object* v_solverTimeBudgetMs_859_; uint8_t v_tag_860_; 
v___x_858_ = lean_st_ref_get(v_a_844_);
v_solverTimeBudgetMs_859_ = lean_ctor_get(v___x_858_, 4);
lean_inc(v_solverTimeBudgetMs_859_);
lean_dec(v___x_858_);
v_tag_860_ = 0;
struct lean_results_1 _res = {v_solverTimeBudgetMs_859_, v_tag_860_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getSolverTime___boxed(lean_object* v_a_861_, lean_object* v_a_862_, lean_object* v_a_863_, lean_object* v_a_864_, lean_object* v_a_865_, lean_object* v_a_866_, lean_object* v_a_867_, lean_object* v_a_868_, lean_object* v_a_869_, lean_object* v_a_870_, lean_object* v_a_871_, lean_object* v_a_872_, lean_object* v_a_873_, lean_object* v_a_874_, lean_object* v_a_875_){
_start:
{
lean_object* v_res_876_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_getSolverTime(v_a_861_, v_a_862_, v_a_863_, v_a_864_, v_a_865_, v_a_866_, v_a_867_, v_a_868_, v_a_869_, v_a_870_, v_a_871_, v_a_872_, v_a_873_, v_a_874_);
v_res_876_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_876_, 0, _res.v0);
}
lean_dec(v_a_874_);
lean_dec_ref(v_a_873_);
lean_dec(v_a_872_);
lean_dec_ref(v_a_871_);
lean_dec(v_a_870_);
lean_dec_ref(v_a_869_);
lean_dec(v_a_868_);
lean_dec_ref(v_a_867_);
lean_dec(v_a_866_);
lean_dec(v_a_865_);
lean_dec_ref(v_a_864_);
lean_dec(v_a_863_);
lean_dec(v_a_862_);
lean_dec_ref(v_a_861_);
return v_res_876_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_consumeRound___redArg(lean_object* v_a_877_){
_start:
{
lean_object* v___x_879_; lean_object* v_satExpr_880_; lean_object* v_hypQueue_881_; lean_object* v_usedHyps_882_; uint8_t v_didChange_883_; lean_object* v_theoryState_884_; lean_object* v_solverTimeBudgetMs_885_; lean_object* v_roundBudget_886_; lean_object* v___x_888_; uint8_t v_isShared_889_; uint8_t v_isSharedCheck_898_; 
v___x_879_ = lean_st_ref_take(v_a_877_);
v_satExpr_880_ = lean_ctor_get(v___x_879_, 0);
v_hypQueue_881_ = lean_ctor_get(v___x_879_, 1);
v_usedHyps_882_ = lean_ctor_get(v___x_879_, 2);
v_didChange_883_ = lean_ctor_get_uint8(v___x_879_, sizeof(void*)*6);
v_theoryState_884_ = lean_ctor_get(v___x_879_, 3);
v_solverTimeBudgetMs_885_ = lean_ctor_get(v___x_879_, 4);
v_roundBudget_886_ = lean_ctor_get(v___x_879_, 5);
v_isSharedCheck_898_ = !lean_is_exclusive(v___x_879_);
if (v_isSharedCheck_898_ == 0)
{
v___x_888_ = v___x_879_;
v_isShared_889_ = v_isSharedCheck_898_;
goto v_resetjp_887_;
}
else
{
lean_inc(v_roundBudget_886_);
lean_inc(v_solverTimeBudgetMs_885_);
lean_inc(v_theoryState_884_);
lean_inc(v_usedHyps_882_);
lean_inc(v_hypQueue_881_);
lean_inc(v_satExpr_880_);
lean_dec(v___x_879_);
v___x_888_ = lean_box(0);
v_isShared_889_ = v_isSharedCheck_898_;
goto v_resetjp_887_;
}
v_resetjp_887_:
{
lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_894_; 
v___x_890_ = lean_box(0);
v___x_891_ = lean_unsigned_to_nat(1u);
v___x_892_ = lean_nat_sub(v_roundBudget_886_, v___x_891_);
lean_dec(v_roundBudget_886_);
if (v_isShared_889_ == 0)
{
lean_ctor_set(v___x_888_, 5, v___x_892_);
v___x_894_ = v___x_888_;
goto v_reusejp_893_;
}
else
{
lean_object* v_reuseFailAlloc_897_; 
v_reuseFailAlloc_897_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_897_, 0, v_satExpr_880_);
lean_ctor_set(v_reuseFailAlloc_897_, 1, v_hypQueue_881_);
lean_ctor_set(v_reuseFailAlloc_897_, 2, v_usedHyps_882_);
lean_ctor_set(v_reuseFailAlloc_897_, 3, v_theoryState_884_);
lean_ctor_set(v_reuseFailAlloc_897_, 4, v_solverTimeBudgetMs_885_);
lean_ctor_set(v_reuseFailAlloc_897_, 5, v___x_892_);
lean_ctor_set_uint8(v_reuseFailAlloc_897_, sizeof(void*)*6, v_didChange_883_);
v___x_894_ = v_reuseFailAlloc_897_;
goto v_reusejp_893_;
}
v_reusejp_893_:
{
lean_object* v___x_895_; uint8_t v_tag_896_; 
v___x_895_ = lean_st_ref_put(v_a_877_, v___x_894_);
v_tag_896_ = 0;
struct lean_results_1 _res = {v___x_890_, v_tag_896_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_consumeRound___redArg___boxed(lean_object* v_a_899_, lean_object* v_a_900_){
_start:
{
lean_object* v_res_901_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_consumeRound___redArg(v_a_899_);
v_res_901_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_901_, 0, _res.v0);
}
lean_dec(v_a_899_);
return v_res_901_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_consumeRound(lean_object* v_a_902_, lean_object* v_a_903_, lean_object* v_a_904_, lean_object* v_a_905_, lean_object* v_a_906_, lean_object* v_a_907_, lean_object* v_a_908_, lean_object* v_a_909_, lean_object* v_a_910_, lean_object* v_a_911_, lean_object* v_a_912_, lean_object* v_a_913_, lean_object* v_a_914_, lean_object* v_a_915_){
_start:
{
lean_object* v___x_917_; lean_object* v_satExpr_918_; lean_object* v_hypQueue_919_; lean_object* v_usedHyps_920_; uint8_t v_didChange_921_; lean_object* v_theoryState_922_; lean_object* v_solverTimeBudgetMs_923_; lean_object* v_roundBudget_924_; lean_object* v___x_926_; uint8_t v_isShared_927_; uint8_t v_isSharedCheck_936_; 
v___x_917_ = lean_st_ref_take(v_a_903_);
v_satExpr_918_ = lean_ctor_get(v___x_917_, 0);
v_hypQueue_919_ = lean_ctor_get(v___x_917_, 1);
v_usedHyps_920_ = lean_ctor_get(v___x_917_, 2);
v_didChange_921_ = lean_ctor_get_uint8(v___x_917_, sizeof(void*)*6);
v_theoryState_922_ = lean_ctor_get(v___x_917_, 3);
v_solverTimeBudgetMs_923_ = lean_ctor_get(v___x_917_, 4);
v_roundBudget_924_ = lean_ctor_get(v___x_917_, 5);
v_isSharedCheck_936_ = !lean_is_exclusive(v___x_917_);
if (v_isSharedCheck_936_ == 0)
{
v___x_926_ = v___x_917_;
v_isShared_927_ = v_isSharedCheck_936_;
goto v_resetjp_925_;
}
else
{
lean_inc(v_roundBudget_924_);
lean_inc(v_solverTimeBudgetMs_923_);
lean_inc(v_theoryState_922_);
lean_inc(v_usedHyps_920_);
lean_inc(v_hypQueue_919_);
lean_inc(v_satExpr_918_);
lean_dec(v___x_917_);
v___x_926_ = lean_box(0);
v_isShared_927_ = v_isSharedCheck_936_;
goto v_resetjp_925_;
}
v_resetjp_925_:
{
lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_932_; 
v___x_928_ = lean_box(0);
v___x_929_ = lean_unsigned_to_nat(1u);
v___x_930_ = lean_nat_sub(v_roundBudget_924_, v___x_929_);
lean_dec(v_roundBudget_924_);
if (v_isShared_927_ == 0)
{
lean_ctor_set(v___x_926_, 5, v___x_930_);
v___x_932_ = v___x_926_;
goto v_reusejp_931_;
}
else
{
lean_object* v_reuseFailAlloc_935_; 
v_reuseFailAlloc_935_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_935_, 0, v_satExpr_918_);
lean_ctor_set(v_reuseFailAlloc_935_, 1, v_hypQueue_919_);
lean_ctor_set(v_reuseFailAlloc_935_, 2, v_usedHyps_920_);
lean_ctor_set(v_reuseFailAlloc_935_, 3, v_theoryState_922_);
lean_ctor_set(v_reuseFailAlloc_935_, 4, v_solverTimeBudgetMs_923_);
lean_ctor_set(v_reuseFailAlloc_935_, 5, v___x_930_);
lean_ctor_set_uint8(v_reuseFailAlloc_935_, sizeof(void*)*6, v_didChange_921_);
v___x_932_ = v_reuseFailAlloc_935_;
goto v_reusejp_931_;
}
v_reusejp_931_:
{
lean_object* v___x_933_; uint8_t v_tag_934_; 
v___x_933_ = lean_st_ref_put(v_a_903_, v___x_932_);
v_tag_934_ = 0;
struct lean_results_1 _res = {v___x_928_, v_tag_934_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_consumeRound___boxed(lean_object* v_a_937_, lean_object* v_a_938_, lean_object* v_a_939_, lean_object* v_a_940_, lean_object* v_a_941_, lean_object* v_a_942_, lean_object* v_a_943_, lean_object* v_a_944_, lean_object* v_a_945_, lean_object* v_a_946_, lean_object* v_a_947_, lean_object* v_a_948_, lean_object* v_a_949_, lean_object* v_a_950_, lean_object* v_a_951_){
_start:
{
lean_object* v_res_952_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_consumeRound(v_a_937_, v_a_938_, v_a_939_, v_a_940_, v_a_941_, v_a_942_, v_a_943_, v_a_944_, v_a_945_, v_a_946_, v_a_947_, v_a_948_, v_a_949_, v_a_950_);
v_res_952_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_952_, 0, _res.v0);
}
lean_dec(v_a_950_);
lean_dec_ref(v_a_949_);
lean_dec(v_a_948_);
lean_dec_ref(v_a_947_);
lean_dec(v_a_946_);
lean_dec_ref(v_a_945_);
lean_dec(v_a_944_);
lean_dec_ref(v_a_943_);
lean_dec(v_a_942_);
lean_dec(v_a_941_);
lean_dec_ref(v_a_940_);
lean_dec(v_a_939_);
lean_dec(v_a_938_);
lean_dec_ref(v_a_937_);
return v_res_952_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getRounds___redArg(lean_object* v_a_953_){
_start:
{
lean_object* v___x_955_; lean_object* v_roundBudget_956_; uint8_t v_tag_957_; 
v___x_955_ = lean_st_ref_get(v_a_953_);
v_roundBudget_956_ = lean_ctor_get(v___x_955_, 5);
lean_inc(v_roundBudget_956_);
lean_dec(v___x_955_);
v_tag_957_ = 0;
struct lean_results_1 _res = {v_roundBudget_956_, v_tag_957_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getRounds___redArg___boxed(lean_object* v_a_958_, lean_object* v_a_959_){
_start:
{
lean_object* v_res_960_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_getRounds___redArg(v_a_958_);
v_res_960_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_960_, 0, _res.v0);
}
lean_dec(v_a_958_);
return v_res_960_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getRounds(lean_object* v_a_961_, lean_object* v_a_962_, lean_object* v_a_963_, lean_object* v_a_964_, lean_object* v_a_965_, lean_object* v_a_966_, lean_object* v_a_967_, lean_object* v_a_968_, lean_object* v_a_969_, lean_object* v_a_970_, lean_object* v_a_971_, lean_object* v_a_972_, lean_object* v_a_973_, lean_object* v_a_974_){
_start:
{
lean_object* v___x_976_; lean_object* v_roundBudget_977_; uint8_t v_tag_978_; 
v___x_976_ = lean_st_ref_get(v_a_962_);
v_roundBudget_977_ = lean_ctor_get(v___x_976_, 5);
lean_inc(v_roundBudget_977_);
lean_dec(v___x_976_);
v_tag_978_ = 0;
struct lean_results_1 _res = {v_roundBudget_977_, v_tag_978_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getRounds___boxed(lean_object* v_a_979_, lean_object* v_a_980_, lean_object* v_a_981_, lean_object* v_a_982_, lean_object* v_a_983_, lean_object* v_a_984_, lean_object* v_a_985_, lean_object* v_a_986_, lean_object* v_a_987_, lean_object* v_a_988_, lean_object* v_a_989_, lean_object* v_a_990_, lean_object* v_a_991_, lean_object* v_a_992_, lean_object* v_a_993_){
_start:
{
lean_object* v_res_994_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_getRounds(v_a_979_, v_a_980_, v_a_981_, v_a_982_, v_a_983_, v_a_984_, v_a_985_, v_a_986_, v_a_987_, v_a_988_, v_a_989_, v_a_990_, v_a_991_, v_a_992_);
v_res_994_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_994_, 0, _res.v0);
}
lean_dec(v_a_992_);
lean_dec_ref(v_a_991_);
lean_dec(v_a_990_);
lean_dec_ref(v_a_989_);
lean_dec(v_a_988_);
lean_dec_ref(v_a_987_);
lean_dec(v_a_986_);
lean_dec_ref(v_a_985_);
lean_dec(v_a_984_);
lean_dec(v_a_983_);
lean_dec_ref(v_a_982_);
lean_dec(v_a_981_);
lean_dec(v_a_980_);
lean_dec_ref(v_a_979_);
return v_res_994_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_takePreProcessCaches___redArg(lean_object* v_a_995_){
_start:
{
lean_object* v___x_997_; lean_object* v_theoryState_998_; lean_object* v_satExpr_999_; lean_object* v_hypQueue_1000_; lean_object* v_usedHyps_1001_; uint8_t v_didChange_1002_; lean_object* v_solverTimeBudgetMs_1003_; lean_object* v_roundBudget_1004_; lean_object* v___x_1006_; uint8_t v_isShared_1007_; uint8_t v_isSharedCheck_1026_; 
v___x_997_ = lean_st_ref_take(v_a_995_);
v_theoryState_998_ = lean_ctor_get(v___x_997_, 3);
v_satExpr_999_ = lean_ctor_get(v___x_997_, 0);
v_hypQueue_1000_ = lean_ctor_get(v___x_997_, 1);
v_usedHyps_1001_ = lean_ctor_get(v___x_997_, 2);
v_didChange_1002_ = lean_ctor_get_uint8(v___x_997_, sizeof(void*)*6);
v_solverTimeBudgetMs_1003_ = lean_ctor_get(v___x_997_, 4);
v_roundBudget_1004_ = lean_ctor_get(v___x_997_, 5);
v_isSharedCheck_1026_ = !lean_is_exclusive(v___x_997_);
if (v_isSharedCheck_1026_ == 0)
{
v___x_1006_ = v___x_997_;
v_isShared_1007_ = v_isSharedCheck_1026_;
goto v_resetjp_1005_;
}
else
{
lean_inc(v_roundBudget_1004_);
lean_inc(v_solverTimeBudgetMs_1003_);
lean_inc(v_theoryState_998_);
lean_inc(v_usedHyps_1001_);
lean_inc(v_hypQueue_1000_);
lean_inc(v_satExpr_999_);
lean_dec(v___x_997_);
v___x_1006_ = lean_box(0);
v_isShared_1007_ = v_isSharedCheck_1026_;
goto v_resetjp_1005_;
}
v_resetjp_1005_:
{
lean_object* v_funState_1008_; lean_object* v_bitvecState_1009_; lean_object* v_eprState_1010_; lean_object* v_preprocessCaches_1011_; lean_object* v_satSolver_1012_; lean_object* v___x_1014_; uint8_t v_isShared_1015_; uint8_t v_isSharedCheck_1025_; 
v_funState_1008_ = lean_ctor_get(v_theoryState_998_, 0);
v_bitvecState_1009_ = lean_ctor_get(v_theoryState_998_, 1);
v_eprState_1010_ = lean_ctor_get(v_theoryState_998_, 2);
v_preprocessCaches_1011_ = lean_ctor_get(v_theoryState_998_, 3);
v_satSolver_1012_ = lean_ctor_get(v_theoryState_998_, 4);
v_isSharedCheck_1025_ = !lean_is_exclusive(v_theoryState_998_);
if (v_isSharedCheck_1025_ == 0)
{
v___x_1014_ = v_theoryState_998_;
v_isShared_1015_ = v_isSharedCheck_1025_;
goto v_resetjp_1013_;
}
else
{
lean_inc(v_satSolver_1012_);
lean_inc(v_preprocessCaches_1011_);
lean_inc(v_eprState_1010_);
lean_inc(v_bitvecState_1009_);
lean_inc(v_funState_1008_);
lean_dec(v_theoryState_998_);
v___x_1014_ = lean_box(0);
v_isShared_1015_ = v_isSharedCheck_1025_;
goto v_resetjp_1013_;
}
v_resetjp_1013_:
{
lean_object* v___x_1016_; lean_object* v___x_1018_; 
v___x_1016_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6);
if (v_isShared_1015_ == 0)
{
lean_ctor_set(v___x_1014_, 3, v___x_1016_);
v___x_1018_ = v___x_1014_;
goto v_reusejp_1017_;
}
else
{
lean_object* v_reuseFailAlloc_1024_; 
v_reuseFailAlloc_1024_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1024_, 0, v_funState_1008_);
lean_ctor_set(v_reuseFailAlloc_1024_, 1, v_bitvecState_1009_);
lean_ctor_set(v_reuseFailAlloc_1024_, 2, v_eprState_1010_);
lean_ctor_set(v_reuseFailAlloc_1024_, 3, v___x_1016_);
lean_ctor_set(v_reuseFailAlloc_1024_, 4, v_satSolver_1012_);
v___x_1018_ = v_reuseFailAlloc_1024_;
goto v_reusejp_1017_;
}
v_reusejp_1017_:
{
lean_object* v___x_1020_; 
if (v_isShared_1007_ == 0)
{
lean_ctor_set(v___x_1006_, 3, v___x_1018_);
v___x_1020_ = v___x_1006_;
goto v_reusejp_1019_;
}
else
{
lean_object* v_reuseFailAlloc_1023_; 
v_reuseFailAlloc_1023_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1023_, 0, v_satExpr_999_);
lean_ctor_set(v_reuseFailAlloc_1023_, 1, v_hypQueue_1000_);
lean_ctor_set(v_reuseFailAlloc_1023_, 2, v_usedHyps_1001_);
lean_ctor_set(v_reuseFailAlloc_1023_, 3, v___x_1018_);
lean_ctor_set(v_reuseFailAlloc_1023_, 4, v_solverTimeBudgetMs_1003_);
lean_ctor_set(v_reuseFailAlloc_1023_, 5, v_roundBudget_1004_);
lean_ctor_set_uint8(v_reuseFailAlloc_1023_, sizeof(void*)*6, v_didChange_1002_);
v___x_1020_ = v_reuseFailAlloc_1023_;
goto v_reusejp_1019_;
}
v_reusejp_1019_:
{
lean_object* v___x_1021_; uint8_t v_tag_1022_; 
v___x_1021_ = lean_st_ref_put(v_a_995_, v___x_1020_);
v_tag_1022_ = 0;
struct lean_results_1 _res = {v_preprocessCaches_1011_, v_tag_1022_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_takePreProcessCaches___redArg___boxed(lean_object* v_a_1027_, lean_object* v_a_1028_){
_start:
{
lean_object* v_res_1029_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_takePreProcessCaches___redArg(v_a_1027_);
v_res_1029_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1029_, 0, _res.v0);
}
lean_dec(v_a_1027_);
return v_res_1029_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_takePreProcessCaches(lean_object* v_a_1030_, lean_object* v_a_1031_, lean_object* v_a_1032_, lean_object* v_a_1033_, lean_object* v_a_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_, lean_object* v_a_1038_, lean_object* v_a_1039_, lean_object* v_a_1040_, lean_object* v_a_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_){
_start:
{
lean_object* v___x_1045_; lean_object* v_theoryState_1046_; lean_object* v_satExpr_1047_; lean_object* v_hypQueue_1048_; lean_object* v_usedHyps_1049_; uint8_t v_didChange_1050_; lean_object* v_solverTimeBudgetMs_1051_; lean_object* v_roundBudget_1052_; lean_object* v___x_1054_; uint8_t v_isShared_1055_; uint8_t v_isSharedCheck_1074_; 
v___x_1045_ = lean_st_ref_take(v_a_1031_);
v_theoryState_1046_ = lean_ctor_get(v___x_1045_, 3);
v_satExpr_1047_ = lean_ctor_get(v___x_1045_, 0);
v_hypQueue_1048_ = lean_ctor_get(v___x_1045_, 1);
v_usedHyps_1049_ = lean_ctor_get(v___x_1045_, 2);
v_didChange_1050_ = lean_ctor_get_uint8(v___x_1045_, sizeof(void*)*6);
v_solverTimeBudgetMs_1051_ = lean_ctor_get(v___x_1045_, 4);
v_roundBudget_1052_ = lean_ctor_get(v___x_1045_, 5);
v_isSharedCheck_1074_ = !lean_is_exclusive(v___x_1045_);
if (v_isSharedCheck_1074_ == 0)
{
v___x_1054_ = v___x_1045_;
v_isShared_1055_ = v_isSharedCheck_1074_;
goto v_resetjp_1053_;
}
else
{
lean_inc(v_roundBudget_1052_);
lean_inc(v_solverTimeBudgetMs_1051_);
lean_inc(v_theoryState_1046_);
lean_inc(v_usedHyps_1049_);
lean_inc(v_hypQueue_1048_);
lean_inc(v_satExpr_1047_);
lean_dec(v___x_1045_);
v___x_1054_ = lean_box(0);
v_isShared_1055_ = v_isSharedCheck_1074_;
goto v_resetjp_1053_;
}
v_resetjp_1053_:
{
lean_object* v_funState_1056_; lean_object* v_bitvecState_1057_; lean_object* v_eprState_1058_; lean_object* v_preprocessCaches_1059_; lean_object* v_satSolver_1060_; lean_object* v___x_1062_; uint8_t v_isShared_1063_; uint8_t v_isSharedCheck_1073_; 
v_funState_1056_ = lean_ctor_get(v_theoryState_1046_, 0);
v_bitvecState_1057_ = lean_ctor_get(v_theoryState_1046_, 1);
v_eprState_1058_ = lean_ctor_get(v_theoryState_1046_, 2);
v_preprocessCaches_1059_ = lean_ctor_get(v_theoryState_1046_, 3);
v_satSolver_1060_ = lean_ctor_get(v_theoryState_1046_, 4);
v_isSharedCheck_1073_ = !lean_is_exclusive(v_theoryState_1046_);
if (v_isSharedCheck_1073_ == 0)
{
v___x_1062_ = v_theoryState_1046_;
v_isShared_1063_ = v_isSharedCheck_1073_;
goto v_resetjp_1061_;
}
else
{
lean_inc(v_satSolver_1060_);
lean_inc(v_preprocessCaches_1059_);
lean_inc(v_eprState_1058_);
lean_inc(v_bitvecState_1057_);
lean_inc(v_funState_1056_);
lean_dec(v_theoryState_1046_);
v___x_1062_ = lean_box(0);
v_isShared_1063_ = v_isSharedCheck_1073_;
goto v_resetjp_1061_;
}
v_resetjp_1061_:
{
lean_object* v___x_1064_; lean_object* v___x_1066_; 
v___x_1064_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6);
if (v_isShared_1063_ == 0)
{
lean_ctor_set(v___x_1062_, 3, v___x_1064_);
v___x_1066_ = v___x_1062_;
goto v_reusejp_1065_;
}
else
{
lean_object* v_reuseFailAlloc_1072_; 
v_reuseFailAlloc_1072_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1072_, 0, v_funState_1056_);
lean_ctor_set(v_reuseFailAlloc_1072_, 1, v_bitvecState_1057_);
lean_ctor_set(v_reuseFailAlloc_1072_, 2, v_eprState_1058_);
lean_ctor_set(v_reuseFailAlloc_1072_, 3, v___x_1064_);
lean_ctor_set(v_reuseFailAlloc_1072_, 4, v_satSolver_1060_);
v___x_1066_ = v_reuseFailAlloc_1072_;
goto v_reusejp_1065_;
}
v_reusejp_1065_:
{
lean_object* v___x_1068_; 
if (v_isShared_1055_ == 0)
{
lean_ctor_set(v___x_1054_, 3, v___x_1066_);
v___x_1068_ = v___x_1054_;
goto v_reusejp_1067_;
}
else
{
lean_object* v_reuseFailAlloc_1071_; 
v_reuseFailAlloc_1071_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1071_, 0, v_satExpr_1047_);
lean_ctor_set(v_reuseFailAlloc_1071_, 1, v_hypQueue_1048_);
lean_ctor_set(v_reuseFailAlloc_1071_, 2, v_usedHyps_1049_);
lean_ctor_set(v_reuseFailAlloc_1071_, 3, v___x_1066_);
lean_ctor_set(v_reuseFailAlloc_1071_, 4, v_solverTimeBudgetMs_1051_);
lean_ctor_set(v_reuseFailAlloc_1071_, 5, v_roundBudget_1052_);
lean_ctor_set_uint8(v_reuseFailAlloc_1071_, sizeof(void*)*6, v_didChange_1050_);
v___x_1068_ = v_reuseFailAlloc_1071_;
goto v_reusejp_1067_;
}
v_reusejp_1067_:
{
lean_object* v___x_1069_; uint8_t v_tag_1070_; 
v___x_1069_ = lean_st_ref_put(v_a_1031_, v___x_1068_);
v_tag_1070_ = 0;
struct lean_results_1 _res = {v_preprocessCaches_1059_, v_tag_1070_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_takePreProcessCaches___boxed(lean_object* v_a_1075_, lean_object* v_a_1076_, lean_object* v_a_1077_, lean_object* v_a_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_, lean_object* v_a_1084_, lean_object* v_a_1085_, lean_object* v_a_1086_, lean_object* v_a_1087_, lean_object* v_a_1088_, lean_object* v_a_1089_){
_start:
{
lean_object* v_res_1090_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_takePreProcessCaches(v_a_1075_, v_a_1076_, v_a_1077_, v_a_1078_, v_a_1079_, v_a_1080_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_, v_a_1085_, v_a_1086_, v_a_1087_, v_a_1088_);
v_res_1090_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1090_, 0, _res.v0);
}
lean_dec(v_a_1088_);
lean_dec_ref(v_a_1087_);
lean_dec(v_a_1086_);
lean_dec_ref(v_a_1085_);
lean_dec(v_a_1084_);
lean_dec_ref(v_a_1083_);
lean_dec(v_a_1082_);
lean_dec_ref(v_a_1081_);
lean_dec(v_a_1080_);
lean_dec(v_a_1079_);
lean_dec_ref(v_a_1078_);
lean_dec(v_a_1077_);
lean_dec(v_a_1076_);
lean_dec_ref(v_a_1075_);
return v_res_1090_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_setPreProcessCaches___redArg(lean_object* v_caches_1091_, lean_object* v_a_1092_){
_start:
{
lean_object* v___x_1094_; lean_object* v_theoryState_1095_; lean_object* v_satExpr_1096_; lean_object* v_hypQueue_1097_; lean_object* v_usedHyps_1098_; uint8_t v_didChange_1099_; lean_object* v_solverTimeBudgetMs_1100_; lean_object* v_roundBudget_1101_; lean_object* v___x_1103_; uint8_t v_isShared_1104_; uint8_t v_isSharedCheck_1123_; 
v___x_1094_ = lean_st_ref_take(v_a_1092_);
v_theoryState_1095_ = lean_ctor_get(v___x_1094_, 3);
v_satExpr_1096_ = lean_ctor_get(v___x_1094_, 0);
v_hypQueue_1097_ = lean_ctor_get(v___x_1094_, 1);
v_usedHyps_1098_ = lean_ctor_get(v___x_1094_, 2);
v_didChange_1099_ = lean_ctor_get_uint8(v___x_1094_, sizeof(void*)*6);
v_solverTimeBudgetMs_1100_ = lean_ctor_get(v___x_1094_, 4);
v_roundBudget_1101_ = lean_ctor_get(v___x_1094_, 5);
v_isSharedCheck_1123_ = !lean_is_exclusive(v___x_1094_);
if (v_isSharedCheck_1123_ == 0)
{
v___x_1103_ = v___x_1094_;
v_isShared_1104_ = v_isSharedCheck_1123_;
goto v_resetjp_1102_;
}
else
{
lean_inc(v_roundBudget_1101_);
lean_inc(v_solverTimeBudgetMs_1100_);
lean_inc(v_theoryState_1095_);
lean_inc(v_usedHyps_1098_);
lean_inc(v_hypQueue_1097_);
lean_inc(v_satExpr_1096_);
lean_dec(v___x_1094_);
v___x_1103_ = lean_box(0);
v_isShared_1104_ = v_isSharedCheck_1123_;
goto v_resetjp_1102_;
}
v_resetjp_1102_:
{
lean_object* v_funState_1105_; lean_object* v_bitvecState_1106_; lean_object* v_eprState_1107_; lean_object* v_satSolver_1108_; lean_object* v___x_1110_; uint8_t v_isShared_1111_; uint8_t v_isSharedCheck_1121_; 
v_funState_1105_ = lean_ctor_get(v_theoryState_1095_, 0);
v_bitvecState_1106_ = lean_ctor_get(v_theoryState_1095_, 1);
v_eprState_1107_ = lean_ctor_get(v_theoryState_1095_, 2);
v_satSolver_1108_ = lean_ctor_get(v_theoryState_1095_, 4);
v_isSharedCheck_1121_ = !lean_is_exclusive(v_theoryState_1095_);
if (v_isSharedCheck_1121_ == 0)
{
lean_object* v_unused_1122_; 
v_unused_1122_ = lean_ctor_get(v_theoryState_1095_, 3);
lean_dec(v_unused_1122_);
v___x_1110_ = v_theoryState_1095_;
v_isShared_1111_ = v_isSharedCheck_1121_;
goto v_resetjp_1109_;
}
else
{
lean_inc(v_satSolver_1108_);
lean_inc(v_eprState_1107_);
lean_inc(v_bitvecState_1106_);
lean_inc(v_funState_1105_);
lean_dec(v_theoryState_1095_);
v___x_1110_ = lean_box(0);
v_isShared_1111_ = v_isSharedCheck_1121_;
goto v_resetjp_1109_;
}
v_resetjp_1109_:
{
lean_object* v___x_1112_; lean_object* v___x_1114_; 
v___x_1112_ = lean_box(0);
if (v_isShared_1111_ == 0)
{
lean_ctor_set(v___x_1110_, 3, v_caches_1091_);
v___x_1114_ = v___x_1110_;
goto v_reusejp_1113_;
}
else
{
lean_object* v_reuseFailAlloc_1120_; 
v_reuseFailAlloc_1120_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1120_, 0, v_funState_1105_);
lean_ctor_set(v_reuseFailAlloc_1120_, 1, v_bitvecState_1106_);
lean_ctor_set(v_reuseFailAlloc_1120_, 2, v_eprState_1107_);
lean_ctor_set(v_reuseFailAlloc_1120_, 3, v_caches_1091_);
lean_ctor_set(v_reuseFailAlloc_1120_, 4, v_satSolver_1108_);
v___x_1114_ = v_reuseFailAlloc_1120_;
goto v_reusejp_1113_;
}
v_reusejp_1113_:
{
lean_object* v___x_1116_; 
if (v_isShared_1104_ == 0)
{
lean_ctor_set(v___x_1103_, 3, v___x_1114_);
v___x_1116_ = v___x_1103_;
goto v_reusejp_1115_;
}
else
{
lean_object* v_reuseFailAlloc_1119_; 
v_reuseFailAlloc_1119_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1119_, 0, v_satExpr_1096_);
lean_ctor_set(v_reuseFailAlloc_1119_, 1, v_hypQueue_1097_);
lean_ctor_set(v_reuseFailAlloc_1119_, 2, v_usedHyps_1098_);
lean_ctor_set(v_reuseFailAlloc_1119_, 3, v___x_1114_);
lean_ctor_set(v_reuseFailAlloc_1119_, 4, v_solverTimeBudgetMs_1100_);
lean_ctor_set(v_reuseFailAlloc_1119_, 5, v_roundBudget_1101_);
lean_ctor_set_uint8(v_reuseFailAlloc_1119_, sizeof(void*)*6, v_didChange_1099_);
v___x_1116_ = v_reuseFailAlloc_1119_;
goto v_reusejp_1115_;
}
v_reusejp_1115_:
{
lean_object* v___x_1117_; uint8_t v_tag_1118_; 
v___x_1117_ = lean_st_ref_put(v_a_1092_, v___x_1116_);
v_tag_1118_ = 0;
struct lean_results_1 _res = {v___x_1112_, v_tag_1118_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_setPreProcessCaches___redArg___boxed(lean_object* v_caches_1124_, lean_object* v_a_1125_, lean_object* v_a_1126_){
_start:
{
lean_object* v_res_1127_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_setPreProcessCaches___redArg(v_caches_1124_, v_a_1125_);
v_res_1127_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1127_, 0, _res.v0);
}
lean_dec(v_a_1125_);
return v_res_1127_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_setPreProcessCaches(lean_object* v_caches_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_, lean_object* v_a_1135_, lean_object* v_a_1136_, lean_object* v_a_1137_, lean_object* v_a_1138_, lean_object* v_a_1139_, lean_object* v_a_1140_, lean_object* v_a_1141_, lean_object* v_a_1142_){
_start:
{
lean_object* v___x_1144_; lean_object* v_theoryState_1145_; lean_object* v_satExpr_1146_; lean_object* v_hypQueue_1147_; lean_object* v_usedHyps_1148_; uint8_t v_didChange_1149_; lean_object* v_solverTimeBudgetMs_1150_; lean_object* v_roundBudget_1151_; lean_object* v___x_1153_; uint8_t v_isShared_1154_; uint8_t v_isSharedCheck_1173_; 
v___x_1144_ = lean_st_ref_take(v_a_1130_);
v_theoryState_1145_ = lean_ctor_get(v___x_1144_, 3);
v_satExpr_1146_ = lean_ctor_get(v___x_1144_, 0);
v_hypQueue_1147_ = lean_ctor_get(v___x_1144_, 1);
v_usedHyps_1148_ = lean_ctor_get(v___x_1144_, 2);
v_didChange_1149_ = lean_ctor_get_uint8(v___x_1144_, sizeof(void*)*6);
v_solverTimeBudgetMs_1150_ = lean_ctor_get(v___x_1144_, 4);
v_roundBudget_1151_ = lean_ctor_get(v___x_1144_, 5);
v_isSharedCheck_1173_ = !lean_is_exclusive(v___x_1144_);
if (v_isSharedCheck_1173_ == 0)
{
v___x_1153_ = v___x_1144_;
v_isShared_1154_ = v_isSharedCheck_1173_;
goto v_resetjp_1152_;
}
else
{
lean_inc(v_roundBudget_1151_);
lean_inc(v_solverTimeBudgetMs_1150_);
lean_inc(v_theoryState_1145_);
lean_inc(v_usedHyps_1148_);
lean_inc(v_hypQueue_1147_);
lean_inc(v_satExpr_1146_);
lean_dec(v___x_1144_);
v___x_1153_ = lean_box(0);
v_isShared_1154_ = v_isSharedCheck_1173_;
goto v_resetjp_1152_;
}
v_resetjp_1152_:
{
lean_object* v_funState_1155_; lean_object* v_bitvecState_1156_; lean_object* v_eprState_1157_; lean_object* v_satSolver_1158_; lean_object* v___x_1160_; uint8_t v_isShared_1161_; uint8_t v_isSharedCheck_1171_; 
v_funState_1155_ = lean_ctor_get(v_theoryState_1145_, 0);
v_bitvecState_1156_ = lean_ctor_get(v_theoryState_1145_, 1);
v_eprState_1157_ = lean_ctor_get(v_theoryState_1145_, 2);
v_satSolver_1158_ = lean_ctor_get(v_theoryState_1145_, 4);
v_isSharedCheck_1171_ = !lean_is_exclusive(v_theoryState_1145_);
if (v_isSharedCheck_1171_ == 0)
{
lean_object* v_unused_1172_; 
v_unused_1172_ = lean_ctor_get(v_theoryState_1145_, 3);
lean_dec(v_unused_1172_);
v___x_1160_ = v_theoryState_1145_;
v_isShared_1161_ = v_isSharedCheck_1171_;
goto v_resetjp_1159_;
}
else
{
lean_inc(v_satSolver_1158_);
lean_inc(v_eprState_1157_);
lean_inc(v_bitvecState_1156_);
lean_inc(v_funState_1155_);
lean_dec(v_theoryState_1145_);
v___x_1160_ = lean_box(0);
v_isShared_1161_ = v_isSharedCheck_1171_;
goto v_resetjp_1159_;
}
v_resetjp_1159_:
{
lean_object* v___x_1162_; lean_object* v___x_1164_; 
v___x_1162_ = lean_box(0);
if (v_isShared_1161_ == 0)
{
lean_ctor_set(v___x_1160_, 3, v_caches_1128_);
v___x_1164_ = v___x_1160_;
goto v_reusejp_1163_;
}
else
{
lean_object* v_reuseFailAlloc_1170_; 
v_reuseFailAlloc_1170_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1170_, 0, v_funState_1155_);
lean_ctor_set(v_reuseFailAlloc_1170_, 1, v_bitvecState_1156_);
lean_ctor_set(v_reuseFailAlloc_1170_, 2, v_eprState_1157_);
lean_ctor_set(v_reuseFailAlloc_1170_, 3, v_caches_1128_);
lean_ctor_set(v_reuseFailAlloc_1170_, 4, v_satSolver_1158_);
v___x_1164_ = v_reuseFailAlloc_1170_;
goto v_reusejp_1163_;
}
v_reusejp_1163_:
{
lean_object* v___x_1166_; 
if (v_isShared_1154_ == 0)
{
lean_ctor_set(v___x_1153_, 3, v___x_1164_);
v___x_1166_ = v___x_1153_;
goto v_reusejp_1165_;
}
else
{
lean_object* v_reuseFailAlloc_1169_; 
v_reuseFailAlloc_1169_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1169_, 0, v_satExpr_1146_);
lean_ctor_set(v_reuseFailAlloc_1169_, 1, v_hypQueue_1147_);
lean_ctor_set(v_reuseFailAlloc_1169_, 2, v_usedHyps_1148_);
lean_ctor_set(v_reuseFailAlloc_1169_, 3, v___x_1164_);
lean_ctor_set(v_reuseFailAlloc_1169_, 4, v_solverTimeBudgetMs_1150_);
lean_ctor_set(v_reuseFailAlloc_1169_, 5, v_roundBudget_1151_);
lean_ctor_set_uint8(v_reuseFailAlloc_1169_, sizeof(void*)*6, v_didChange_1149_);
v___x_1166_ = v_reuseFailAlloc_1169_;
goto v_reusejp_1165_;
}
v_reusejp_1165_:
{
lean_object* v___x_1167_; uint8_t v_tag_1168_; 
v___x_1167_ = lean_st_ref_put(v_a_1130_, v___x_1166_);
v_tag_1168_ = 0;
struct lean_results_1 _res = {v___x_1162_, v_tag_1168_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_setPreProcessCaches___boxed(lean_object* v_caches_1174_, lean_object* v_a_1175_, lean_object* v_a_1176_, lean_object* v_a_1177_, lean_object* v_a_1178_, lean_object* v_a_1179_, lean_object* v_a_1180_, lean_object* v_a_1181_, lean_object* v_a_1182_, lean_object* v_a_1183_, lean_object* v_a_1184_, lean_object* v_a_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_){
_start:
{
lean_object* v_res_1190_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_setPreProcessCaches(v_caches_1174_, v_a_1175_, v_a_1176_, v_a_1177_, v_a_1178_, v_a_1179_, v_a_1180_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_, v_a_1185_, v_a_1186_, v_a_1187_, v_a_1188_);
v_res_1190_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1190_, 0, _res.v0);
}
lean_dec(v_a_1188_);
lean_dec_ref(v_a_1187_);
lean_dec(v_a_1186_);
lean_dec_ref(v_a_1185_);
lean_dec(v_a_1184_);
lean_dec_ref(v_a_1183_);
lean_dec(v_a_1182_);
lean_dec_ref(v_a_1181_);
lean_dec(v_a_1180_);
lean_dec(v_a_1179_);
lean_dec_ref(v_a_1178_);
lean_dec(v_a_1177_);
lean_dec(v_a_1176_);
lean_dec_ref(v_a_1175_);
return v_res_1190_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_run___redArg(lean_object* v_ctx_1191_, lean_object* v_x_1192_, lean_object* v_goal_1193_, lean_object* v_reflectionResult_1194_, lean_object* v_a_1195_, lean_object* v_a_1196_, lean_object* v_a_1197_, lean_object* v_a_1198_, lean_object* v_a_1199_, lean_object* v_a_1200_, lean_object* v_a_1201_, lean_object* v_a_1202_, lean_object* v_a_1203_, lean_object* v_a_1204_, lean_object* v_a_1205_, lean_object* v_a_1206_){
_start:
{
lean_object* v___x_1208_; lean_object* v_theoryState_1209_; lean_object* v_eprState_1210_; lean_object* v___x_1211_; lean_object* v_config_1212_; lean_object* v_satExpr_1213_; lean_object* v_unusedHypotheses_1214_; lean_object* v_timeout_1215_; lean_object* v_cegarRounds_1216_; lean_object* v___x_1217_; uint8_t v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; 
v___x_1208_ = lean_st_ref_get(v_a_1197_);
v_theoryState_1209_ = lean_ctor_get(v___x_1208_, 4);
lean_inc_ref(v_theoryState_1209_);
lean_dec(v___x_1208_);
v_eprState_1210_ = lean_ctor_get(v_theoryState_1209_, 1);
lean_inc_ref(v_eprState_1210_);
lean_dec_ref(v_theoryState_1209_);
v___x_1211_ = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new(v_eprState_1210_);
lean_dec_ref(v_eprState_1210_);
v_config_1212_ = lean_ctor_get(v_ctx_1191_, 5);
v_satExpr_1213_ = lean_ctor_get(v_reflectionResult_1194_, 0);
v_unusedHypotheses_1214_ = lean_ctor_get(v_reflectionResult_1194_, 1);
v_timeout_1215_ = lean_ctor_get(v_config_1212_, 0);
v_cegarRounds_1216_ = lean_ctor_get(v_config_1212_, 2);
v___x_1217_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___redArg___closed__0));
v___x_1218_ = 1;
v___x_1219_ = lean_unsigned_to_nat(1000u);
v___x_1220_ = lean_nat_mul(v_timeout_1215_, v___x_1219_);
lean_inc(v_cegarRounds_1216_);
lean_inc_ref(v_satExpr_1213_);
v___x_1221_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v___x_1221_, 0, v_satExpr_1213_);
lean_ctor_set(v___x_1221_, 1, v___x_1217_);
lean_ctor_set(v___x_1221_, 2, v___x_1217_);
lean_ctor_set(v___x_1221_, 3, v___x_1211_);
lean_ctor_set(v___x_1221_, 4, v___x_1220_);
lean_ctor_set(v___x_1221_, 5, v_cegarRounds_1216_);
lean_ctor_set_uint8(v___x_1221_, sizeof(void*)*6, v___x_1218_);
lean_inc_ref(v_unusedHypotheses_1214_);
v___x_1222_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1222_, 0, v_goal_1193_);
lean_ctor_set(v___x_1222_, 1, v_unusedHypotheses_1214_);
lean_ctor_set(v___x_1222_, 2, v_ctx_1191_);
v___x_1223_ = lean_st_mk_ref(v___x_1221_);
lean_inc(v_a_1206_);
lean_inc_ref(v_a_1205_);
lean_inc(v_a_1204_);
lean_inc_ref(v_a_1203_);
lean_inc(v_a_1202_);
lean_inc_ref(v_a_1201_);
lean_inc(v_a_1200_);
lean_inc_ref(v_a_1199_);
lean_inc(v_a_1198_);
lean_inc(v_a_1197_);
lean_inc_ref(v_a_1196_);
lean_inc(v_a_1195_);
lean_inc(v___x_1223_);
v___x_1224_ = lean_apply_15(v_x_1192_, v___x_1222_, v___x_1223_, v_a_1195_, v_a_1196_, v_a_1197_, v_a_1198_, v_a_1199_, v_a_1200_, v_a_1201_, v_a_1202_, v_a_1203_, v_a_1204_, v_a_1205_, v_a_1206_, lean_box(0));
if (lean_ptr_tag(v___x_1224_) == 0)
{
lean_object* v_a_1225_; lean_object* v___x_1226_; uint8_t v_tag_1227_; 
v_a_1225_ = lean_ctor_get(v___x_1224_, 0);
lean_inc(v_a_1225_);
lean_dec_ref_known(v___x_1224_, 1);
v___x_1226_ = lean_st_ref_get(v___x_1223_);
lean_dec(v___x_1223_);
lean_dec(v___x_1226_);
v_tag_1227_ = 0;
struct lean_results_1 _res = {v_a_1225_, v_tag_1227_};
return _res;
}
else
{
lean_dec(v___x_1223_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1224_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1224_);
lean_dec_ref(v___x_1224_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_run___redArg___boxed(lean_object** _args){
lean_object* v_ctx_1228_ = _args[0];
lean_object* v_x_1229_ = _args[1];
lean_object* v_goal_1230_ = _args[2];
lean_object* v_reflectionResult_1231_ = _args[3];
lean_object* v_a_1232_ = _args[4];
lean_object* v_a_1233_ = _args[5];
lean_object* v_a_1234_ = _args[6];
lean_object* v_a_1235_ = _args[7];
lean_object* v_a_1236_ = _args[8];
lean_object* v_a_1237_ = _args[9];
lean_object* v_a_1238_ = _args[10];
lean_object* v_a_1239_ = _args[11];
lean_object* v_a_1240_ = _args[12];
lean_object* v_a_1241_ = _args[13];
lean_object* v_a_1242_ = _args[14];
lean_object* v_a_1243_ = _args[15];
lean_object* v_a_1244_ = _args[16];
_start:
{
lean_object* v_res_1245_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_run___redArg(v_ctx_1228_, v_x_1229_, v_goal_1230_, v_reflectionResult_1231_, v_a_1232_, v_a_1233_, v_a_1234_, v_a_1235_, v_a_1236_, v_a_1237_, v_a_1238_, v_a_1239_, v_a_1240_, v_a_1241_, v_a_1242_, v_a_1243_);
v_res_1245_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1245_, 0, _res.v0);
}
lean_dec(v_a_1243_);
lean_dec_ref(v_a_1242_);
lean_dec(v_a_1241_);
lean_dec_ref(v_a_1240_);
lean_dec(v_a_1239_);
lean_dec_ref(v_a_1238_);
lean_dec(v_a_1237_);
lean_dec_ref(v_a_1236_);
lean_dec(v_a_1235_);
lean_dec(v_a_1234_);
lean_dec_ref(v_a_1233_);
lean_dec(v_a_1232_);
lean_dec_ref(v_reflectionResult_1231_);
return v_res_1245_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_run(lean_object* v_00_u03b1_1246_, lean_object* v_ctx_1247_, lean_object* v_x_1248_, lean_object* v_goal_1249_, lean_object* v_reflectionResult_1250_, lean_object* v_a_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_, lean_object* v_a_1254_, lean_object* v_a_1255_, lean_object* v_a_1256_, lean_object* v_a_1257_, lean_object* v_a_1258_, lean_object* v_a_1259_, lean_object* v_a_1260_, lean_object* v_a_1261_, lean_object* v_a_1262_){
_start:
{
lean_object* v___x_1264_; lean_object* v_theoryState_1265_; lean_object* v_eprState_1266_; lean_object* v___x_1267_; lean_object* v_config_1268_; lean_object* v_satExpr_1269_; lean_object* v_unusedHypotheses_1270_; lean_object* v_timeout_1271_; lean_object* v_cegarRounds_1272_; lean_object* v___x_1273_; uint8_t v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; 
v___x_1264_ = lean_st_ref_get(v_a_1253_);
v_theoryState_1265_ = lean_ctor_get(v___x_1264_, 4);
lean_inc_ref(v_theoryState_1265_);
lean_dec(v___x_1264_);
v_eprState_1266_ = lean_ctor_get(v_theoryState_1265_, 1);
lean_inc_ref(v_eprState_1266_);
lean_dec_ref(v_theoryState_1265_);
v___x_1267_ = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new(v_eprState_1266_);
lean_dec_ref(v_eprState_1266_);
v_config_1268_ = lean_ctor_get(v_ctx_1247_, 5);
v_satExpr_1269_ = lean_ctor_get(v_reflectionResult_1250_, 0);
v_unusedHypotheses_1270_ = lean_ctor_get(v_reflectionResult_1250_, 1);
v_timeout_1271_ = lean_ctor_get(v_config_1268_, 0);
v_cegarRounds_1272_ = lean_ctor_get(v_config_1268_, 2);
v___x_1273_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___redArg___closed__0));
v___x_1274_ = 1;
v___x_1275_ = lean_unsigned_to_nat(1000u);
v___x_1276_ = lean_nat_mul(v_timeout_1271_, v___x_1275_);
lean_inc(v_cegarRounds_1272_);
lean_inc_ref(v_satExpr_1269_);
v___x_1277_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v___x_1277_, 0, v_satExpr_1269_);
lean_ctor_set(v___x_1277_, 1, v___x_1273_);
lean_ctor_set(v___x_1277_, 2, v___x_1273_);
lean_ctor_set(v___x_1277_, 3, v___x_1267_);
lean_ctor_set(v___x_1277_, 4, v___x_1276_);
lean_ctor_set(v___x_1277_, 5, v_cegarRounds_1272_);
lean_ctor_set_uint8(v___x_1277_, sizeof(void*)*6, v___x_1274_);
lean_inc_ref(v_unusedHypotheses_1270_);
v___x_1278_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1278_, 0, v_goal_1249_);
lean_ctor_set(v___x_1278_, 1, v_unusedHypotheses_1270_);
lean_ctor_set(v___x_1278_, 2, v_ctx_1247_);
v___x_1279_ = lean_st_mk_ref(v___x_1277_);
lean_inc(v_a_1262_);
lean_inc_ref(v_a_1261_);
lean_inc(v_a_1260_);
lean_inc_ref(v_a_1259_);
lean_inc(v_a_1258_);
lean_inc_ref(v_a_1257_);
lean_inc(v_a_1256_);
lean_inc_ref(v_a_1255_);
lean_inc(v_a_1254_);
lean_inc(v_a_1253_);
lean_inc_ref(v_a_1252_);
lean_inc(v_a_1251_);
lean_inc(v___x_1279_);
v___x_1280_ = lean_apply_15(v_x_1248_, v___x_1278_, v___x_1279_, v_a_1251_, v_a_1252_, v_a_1253_, v_a_1254_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_, v_a_1259_, v_a_1260_, v_a_1261_, v_a_1262_, lean_box(0));
if (lean_ptr_tag(v___x_1280_) == 0)
{
lean_object* v_a_1281_; lean_object* v___x_1282_; uint8_t v_tag_1283_; 
v_a_1281_ = lean_ctor_get(v___x_1280_, 0);
lean_inc(v_a_1281_);
lean_dec_ref_known(v___x_1280_, 1);
v___x_1282_ = lean_st_ref_get(v___x_1279_);
lean_dec(v___x_1279_);
lean_dec(v___x_1282_);
v_tag_1283_ = 0;
struct lean_results_1 _res = {v_a_1281_, v_tag_1283_};
return _res;
}
else
{
lean_dec(v___x_1279_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1280_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1280_);
lean_dec_ref(v___x_1280_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_run___boxed(lean_object** _args){
lean_object* v_00_u03b1_1284_ = _args[0];
lean_object* v_ctx_1285_ = _args[1];
lean_object* v_x_1286_ = _args[2];
lean_object* v_goal_1287_ = _args[3];
lean_object* v_reflectionResult_1288_ = _args[4];
lean_object* v_a_1289_ = _args[5];
lean_object* v_a_1290_ = _args[6];
lean_object* v_a_1291_ = _args[7];
lean_object* v_a_1292_ = _args[8];
lean_object* v_a_1293_ = _args[9];
lean_object* v_a_1294_ = _args[10];
lean_object* v_a_1295_ = _args[11];
lean_object* v_a_1296_ = _args[12];
lean_object* v_a_1297_ = _args[13];
lean_object* v_a_1298_ = _args[14];
lean_object* v_a_1299_ = _args[15];
lean_object* v_a_1300_ = _args[16];
lean_object* v_a_1301_ = _args[17];
_start:
{
lean_object* v_res_1302_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_run(v_00_u03b1_1284_, v_ctx_1285_, v_x_1286_, v_goal_1287_, v_reflectionResult_1288_, v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_, v_a_1294_, v_a_1295_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_, v_a_1300_);
v_res_1302_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1302_, 0, _res.v0);
}
lean_dec(v_a_1300_);
lean_dec_ref(v_a_1299_);
lean_dec(v_a_1298_);
lean_dec_ref(v_a_1297_);
lean_dec(v_a_1296_);
lean_dec_ref(v_a_1295_);
lean_dec(v_a_1294_);
lean_dec_ref(v_a_1293_);
lean_dec(v_a_1292_);
lean_dec(v_a_1291_);
lean_dec_ref(v_a_1290_);
lean_dec(v_a_1289_);
lean_dec_ref(v_reflectionResult_1288_);
return v_res_1302_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getSatSolver___redArg(lean_object* v_a_1303_){
_start:
{
lean_object* v___x_1305_; lean_object* v_theoryState_1306_; lean_object* v_satSolver_1307_; uint8_t v_tag_1308_; 
v___x_1305_ = lean_st_ref_get(v_a_1303_);
v_theoryState_1306_ = lean_ctor_get(v___x_1305_, 3);
lean_inc_ref(v_theoryState_1306_);
lean_dec(v___x_1305_);
v_satSolver_1307_ = lean_ctor_get(v_theoryState_1306_, 4);
lean_inc_ref(v_satSolver_1307_);
lean_dec_ref(v_theoryState_1306_);
v_tag_1308_ = 0;
struct lean_results_1 _res = {v_satSolver_1307_, v_tag_1308_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getSatSolver___redArg___boxed(lean_object* v_a_1309_, lean_object* v_a_1310_){
_start:
{
lean_object* v_res_1311_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_getSatSolver___redArg(v_a_1309_);
v_res_1311_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1311_, 0, _res.v0);
}
lean_dec(v_a_1309_);
return v_res_1311_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getSatSolver(lean_object* v_a_1312_, lean_object* v_a_1313_, lean_object* v_a_1314_, lean_object* v_a_1315_, lean_object* v_a_1316_, lean_object* v_a_1317_, lean_object* v_a_1318_, lean_object* v_a_1319_, lean_object* v_a_1320_, lean_object* v_a_1321_, lean_object* v_a_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_, lean_object* v_a_1325_){
_start:
{
return l_Lean_Meta_Tactic_BVDecide_CegarM_getSatSolver___redArg(v_a_1313_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getSatSolver___boxed(lean_object* v_a_1329_, lean_object* v_a_1330_, lean_object* v_a_1331_, lean_object* v_a_1332_, lean_object* v_a_1333_, lean_object* v_a_1334_, lean_object* v_a_1335_, lean_object* v_a_1336_, lean_object* v_a_1337_, lean_object* v_a_1338_, lean_object* v_a_1339_, lean_object* v_a_1340_, lean_object* v_a_1341_, lean_object* v_a_1342_, lean_object* v_a_1343_){
_start:
{
lean_object* v_res_1344_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_getSatSolver(v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v_a_1341_, v_a_1342_);
v_res_1344_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1344_, 0, _res.v0);
}
lean_dec(v_a_1342_);
lean_dec_ref(v_a_1341_);
lean_dec(v_a_1340_);
lean_dec_ref(v_a_1339_);
lean_dec(v_a_1338_);
lean_dec_ref(v_a_1337_);
lean_dec(v_a_1336_);
lean_dec_ref(v_a_1335_);
lean_dec(v_a_1334_);
lean_dec(v_a_1333_);
lean_dec_ref(v_a_1332_);
lean_dec(v_a_1331_);
lean_dec(v_a_1330_);
lean_dec_ref(v_a_1329_);
return v_res_1344_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__1(void){
_start:
{
lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; 
v___x_1348_ = lean_box(0);
v___x_1349_ = lean_unsigned_to_nat(16u);
v___x_1350_ = lean_mk_array(v___x_1349_, v___x_1348_);
return v___x_1350_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__2(void){
_start:
{
lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; 
v___x_1351_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__1);
v___x_1352_ = lean_unsigned_to_nat(0u);
v___x_1353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1353_, 0, v___x_1352_);
lean_ctor_set(v___x_1353_, 1, v___x_1351_);
return v___x_1353_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__3(void){
_start:
{
lean_object* v___x_1354_; lean_object* v___x_1355_; 
v___x_1354_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__2);
v___x_1355_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1355_, 0, v___x_1354_);
lean_ctor_set(v___x_1355_, 1, v___x_1354_);
lean_ctor_set(v___x_1355_, 2, v___x_1354_);
lean_ctor_set(v___x_1355_, 3, v___x_1354_);
return v___x_1355_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__6(void){
_start:
{
lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; 
v___x_1360_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__5));
v___x_1361_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__2);
v___x_1362_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_1362_, 0, v___x_1361_);
lean_ctor_set(v___x_1362_, 1, v___x_1361_);
lean_ctor_set(v___x_1362_, 2, v___x_1361_);
lean_ctor_set(v___x_1362_, 3, v___x_1361_);
lean_ctor_set(v___x_1362_, 4, v___x_1360_);
lean_ctor_set(v___x_1362_, 5, v___x_1360_);
lean_ctor_set(v___x_1362_, 6, v___x_1361_);
return v___x_1362_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg(lean_object* v_x_1363_, lean_object* v_a_1364_, lean_object* v_a_1365_, lean_object* v_a_1366_, lean_object* v_a_1367_, lean_object* v_a_1368_, lean_object* v_a_1369_, lean_object* v_a_1370_, lean_object* v_a_1371_, lean_object* v_a_1372_, lean_object* v_a_1373_, lean_object* v_a_1374_){
_start:
{
lean_object* v_goal_1376_; lean_object* v_tacticContext_1377_; lean_object* v___x_1378_; lean_object* v_config_1379_; lean_object* v_mode_1380_; lean_object* v_timeout_1381_; uint8_t v_trimProofs_1382_; uint8_t v_binaryProofs_1383_; uint8_t v_acNf_1384_; uint8_t v_andFlattening_1385_; uint8_t v_embeddedConstraintSubst_1386_; uint8_t v_graphviz_1387_; lean_object* v_maxSteps_1388_; uint8_t v_solverMode_1389_; uint8_t v_uf_1390_; lean_object* v_cegarRounds_1391_; uint8_t v_eprSymBreak_1392_; uint8_t v_eprProjections_1393_; uint8_t v_eprRepairStratification_1394_; lean_object* v___x_1396_; uint8_t v_isShared_1397_; uint8_t v_isSharedCheck_1487_; 
v_goal_1376_ = lean_ctor_get(v_a_1364_, 0);
v_tacticContext_1377_ = lean_ctor_get(v_a_1364_, 2);
lean_inc_ref(v_tacticContext_1377_);
v___x_1378_ = l_Lean_Meta_Tactic_BVDecide_TacticContext_preProcessContext(v_tacticContext_1377_);
v_config_1379_ = lean_ctor_get(v___x_1378_, 0);
lean_inc_ref(v_config_1379_);
v_mode_1380_ = lean_ctor_get(v___x_1378_, 1);
lean_inc(v_mode_1380_);
lean_dec_ref(v___x_1378_);
v_timeout_1381_ = lean_ctor_get(v_config_1379_, 0);
v_trimProofs_1382_ = lean_ctor_get_uint8(v_config_1379_, sizeof(void*)*3);
v_binaryProofs_1383_ = lean_ctor_get_uint8(v_config_1379_, sizeof(void*)*3 + 1);
v_acNf_1384_ = lean_ctor_get_uint8(v_config_1379_, sizeof(void*)*3 + 2);
v_andFlattening_1385_ = lean_ctor_get_uint8(v_config_1379_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_1386_ = lean_ctor_get_uint8(v_config_1379_, sizeof(void*)*3 + 4);
v_graphviz_1387_ = lean_ctor_get_uint8(v_config_1379_, sizeof(void*)*3 + 8);
v_maxSteps_1388_ = lean_ctor_get(v_config_1379_, 1);
v_solverMode_1389_ = lean_ctor_get_uint8(v_config_1379_, sizeof(void*)*3 + 10);
v_uf_1390_ = lean_ctor_get_uint8(v_config_1379_, sizeof(void*)*3 + 11);
v_cegarRounds_1391_ = lean_ctor_get(v_config_1379_, 2);
v_eprSymBreak_1392_ = lean_ctor_get_uint8(v_config_1379_, sizeof(void*)*3 + 13);
v_eprProjections_1393_ = lean_ctor_get_uint8(v_config_1379_, sizeof(void*)*3 + 14);
v_eprRepairStratification_1394_ = lean_ctor_get_uint8(v_config_1379_, sizeof(void*)*3 + 15);
v_isSharedCheck_1487_ = !lean_is_exclusive(v_config_1379_);
if (v_isSharedCheck_1487_ == 0)
{
v___x_1396_ = v_config_1379_;
v_isShared_1397_ = v_isSharedCheck_1487_;
goto v_resetjp_1395_;
}
else
{
lean_inc(v_cegarRounds_1391_);
lean_inc(v_maxSteps_1388_);
lean_inc(v_timeout_1381_);
lean_dec(v_config_1379_);
v___x_1396_ = lean_box(0);
v_isShared_1397_ = v_isSharedCheck_1487_;
goto v_resetjp_1395_;
}
v_resetjp_1395_:
{
lean_object* v___x_1398_; uint8_t v___x_1399_; lean_object* v___x_1401_; 
lean_inc(v_goal_1376_);
v___x_1398_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1398_, 0, v_goal_1376_);
v___x_1399_ = 0;
if (v_isShared_1397_ == 0)
{
v___x_1401_ = v___x_1396_;
goto v_reusejp_1400_;
}
else
{
lean_object* v_reuseFailAlloc_1486_; 
v_reuseFailAlloc_1486_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_1486_, 0, v_timeout_1381_);
lean_ctor_set(v_reuseFailAlloc_1486_, 1, v_maxSteps_1388_);
lean_ctor_set(v_reuseFailAlloc_1486_, 2, v_cegarRounds_1391_);
lean_ctor_set_uint8(v_reuseFailAlloc_1486_, sizeof(void*)*3, v_trimProofs_1382_);
lean_ctor_set_uint8(v_reuseFailAlloc_1486_, sizeof(void*)*3 + 1, v_binaryProofs_1383_);
lean_ctor_set_uint8(v_reuseFailAlloc_1486_, sizeof(void*)*3 + 2, v_acNf_1384_);
lean_ctor_set_uint8(v_reuseFailAlloc_1486_, sizeof(void*)*3 + 3, v_andFlattening_1385_);
lean_ctor_set_uint8(v_reuseFailAlloc_1486_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_1386_);
lean_ctor_set_uint8(v_reuseFailAlloc_1486_, sizeof(void*)*3 + 8, v_graphviz_1387_);
lean_ctor_set_uint8(v_reuseFailAlloc_1486_, sizeof(void*)*3 + 10, v_solverMode_1389_);
lean_ctor_set_uint8(v_reuseFailAlloc_1486_, sizeof(void*)*3 + 11, v_uf_1390_);
lean_ctor_set_uint8(v_reuseFailAlloc_1486_, sizeof(void*)*3 + 13, v_eprSymBreak_1392_);
lean_ctor_set_uint8(v_reuseFailAlloc_1486_, sizeof(void*)*3 + 14, v_eprProjections_1393_);
lean_ctor_set_uint8(v_reuseFailAlloc_1486_, sizeof(void*)*3 + 15, v_eprRepairStratification_1394_);
v___x_1401_ = v_reuseFailAlloc_1486_;
goto v_reusejp_1400_;
}
v_reusejp_1400_:
{
lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v_theoryState_1405_; lean_object* v_satExpr_1406_; lean_object* v_hypQueue_1407_; lean_object* v_usedHyps_1408_; uint8_t v_didChange_1409_; lean_object* v_solverTimeBudgetMs_1410_; lean_object* v_roundBudget_1411_; lean_object* v___x_1413_; uint8_t v_isShared_1414_; uint8_t v_isSharedCheck_1485_; 
lean_ctor_set_uint8(v___x_1401_, sizeof(void*)*3 + 5, v___x_1399_);
lean_ctor_set_uint8(v___x_1401_, sizeof(void*)*3 + 6, v___x_1399_);
lean_ctor_set_uint8(v___x_1401_, sizeof(void*)*3 + 7, v___x_1399_);
lean_ctor_set_uint8(v___x_1401_, sizeof(void*)*3 + 9, v___x_1399_);
lean_ctor_set_uint8(v___x_1401_, sizeof(void*)*3 + 12, v___x_1399_);
v___x_1402_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__0));
v___x_1403_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessContext_new(v_mode_1380_, v___x_1401_, v___x_1402_);
v___x_1404_ = lean_st_ref_take(v_a_1365_);
v_theoryState_1405_ = lean_ctor_get(v___x_1404_, 3);
v_satExpr_1406_ = lean_ctor_get(v___x_1404_, 0);
v_hypQueue_1407_ = lean_ctor_get(v___x_1404_, 1);
v_usedHyps_1408_ = lean_ctor_get(v___x_1404_, 2);
v_didChange_1409_ = lean_ctor_get_uint8(v___x_1404_, sizeof(void*)*6);
v_solverTimeBudgetMs_1410_ = lean_ctor_get(v___x_1404_, 4);
v_roundBudget_1411_ = lean_ctor_get(v___x_1404_, 5);
v_isSharedCheck_1485_ = !lean_is_exclusive(v___x_1404_);
if (v_isSharedCheck_1485_ == 0)
{
v___x_1413_ = v___x_1404_;
v_isShared_1414_ = v_isSharedCheck_1485_;
goto v_resetjp_1412_;
}
else
{
lean_inc(v_roundBudget_1411_);
lean_inc(v_solverTimeBudgetMs_1410_);
lean_inc(v_theoryState_1405_);
lean_inc(v_usedHyps_1408_);
lean_inc(v_hypQueue_1407_);
lean_inc(v_satExpr_1406_);
lean_dec(v___x_1404_);
v___x_1413_ = lean_box(0);
v_isShared_1414_ = v_isSharedCheck_1485_;
goto v_resetjp_1412_;
}
v_resetjp_1412_:
{
lean_object* v_funState_1415_; lean_object* v_bitvecState_1416_; lean_object* v_eprState_1417_; lean_object* v_preprocessCaches_1418_; lean_object* v_satSolver_1419_; lean_object* v___x_1421_; uint8_t v_isShared_1422_; uint8_t v_isSharedCheck_1484_; 
v_funState_1415_ = lean_ctor_get(v_theoryState_1405_, 0);
v_bitvecState_1416_ = lean_ctor_get(v_theoryState_1405_, 1);
v_eprState_1417_ = lean_ctor_get(v_theoryState_1405_, 2);
v_preprocessCaches_1418_ = lean_ctor_get(v_theoryState_1405_, 3);
v_satSolver_1419_ = lean_ctor_get(v_theoryState_1405_, 4);
v_isSharedCheck_1484_ = !lean_is_exclusive(v_theoryState_1405_);
if (v_isSharedCheck_1484_ == 0)
{
v___x_1421_ = v_theoryState_1405_;
v_isShared_1422_ = v_isSharedCheck_1484_;
goto v_resetjp_1420_;
}
else
{
lean_inc(v_satSolver_1419_);
lean_inc(v_preprocessCaches_1418_);
lean_inc(v_eprState_1417_);
lean_inc(v_bitvecState_1416_);
lean_inc(v_funState_1415_);
lean_dec(v_theoryState_1405_);
v___x_1421_ = lean_box(0);
v_isShared_1422_ = v_isSharedCheck_1484_;
goto v_resetjp_1420_;
}
v_resetjp_1420_:
{
lean_object* v___x_1423_; lean_object* v___x_1425_; 
v___x_1423_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6);
if (v_isShared_1422_ == 0)
{
lean_ctor_set(v___x_1421_, 3, v___x_1423_);
v___x_1425_ = v___x_1421_;
goto v_reusejp_1424_;
}
else
{
lean_object* v_reuseFailAlloc_1483_; 
v_reuseFailAlloc_1483_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1483_, 0, v_funState_1415_);
lean_ctor_set(v_reuseFailAlloc_1483_, 1, v_bitvecState_1416_);
lean_ctor_set(v_reuseFailAlloc_1483_, 2, v_eprState_1417_);
lean_ctor_set(v_reuseFailAlloc_1483_, 3, v___x_1423_);
lean_ctor_set(v_reuseFailAlloc_1483_, 4, v_satSolver_1419_);
v___x_1425_ = v_reuseFailAlloc_1483_;
goto v_reusejp_1424_;
}
v_reusejp_1424_:
{
lean_object* v___x_1427_; 
if (v_isShared_1414_ == 0)
{
lean_ctor_set(v___x_1413_, 3, v___x_1425_);
v___x_1427_ = v___x_1413_;
goto v_reusejp_1426_;
}
else
{
lean_object* v_reuseFailAlloc_1482_; 
v_reuseFailAlloc_1482_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1482_, 0, v_satExpr_1406_);
lean_ctor_set(v_reuseFailAlloc_1482_, 1, v_hypQueue_1407_);
lean_ctor_set(v_reuseFailAlloc_1482_, 2, v_usedHyps_1408_);
lean_ctor_set(v_reuseFailAlloc_1482_, 3, v___x_1425_);
lean_ctor_set(v_reuseFailAlloc_1482_, 4, v_solverTimeBudgetMs_1410_);
lean_ctor_set(v_reuseFailAlloc_1482_, 5, v_roundBudget_1411_);
lean_ctor_set_uint8(v_reuseFailAlloc_1482_, sizeof(void*)*6, v_didChange_1409_);
v___x_1427_ = v_reuseFailAlloc_1482_;
goto v_reusejp_1426_;
}
v_reusejp_1426_:
{
lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v_typeAnalysis_1435_; lean_object* v_target_1436_; lean_object* v_hypotheses_1437_; uint8_t v_didChange_1438_; lean_object* v_eprBvProblem_1439_; lean_object* v___x_1441_; uint8_t v_isShared_1442_; uint8_t v_isSharedCheck_1480_; 
v___x_1428_ = lean_st_ref_put(v_a_1365_, v___x_1427_);
v___x_1429_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__3, &l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__3);
v___x_1430_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__4));
v___x_1431_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__6, &l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__6_once, _init_l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__6);
v___x_1432_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_1432_, 0, v___x_1423_);
lean_ctor_set(v___x_1432_, 1, v___x_1429_);
lean_ctor_set(v___x_1432_, 2, v___x_1398_);
lean_ctor_set(v___x_1432_, 3, v___x_1430_);
lean_ctor_set(v___x_1432_, 4, v___x_1431_);
lean_ctor_set_uint8(v___x_1432_, sizeof(void*)*5, v___x_1399_);
v___x_1433_ = lean_st_mk_ref(v___x_1432_);
v___x_1434_ = lean_st_ref_take(v___x_1433_);
v_typeAnalysis_1435_ = lean_ctor_get(v___x_1434_, 1);
v_target_1436_ = lean_ctor_get(v___x_1434_, 2);
v_hypotheses_1437_ = lean_ctor_get(v___x_1434_, 3);
v_didChange_1438_ = lean_ctor_get_uint8(v___x_1434_, sizeof(void*)*5);
v_eprBvProblem_1439_ = lean_ctor_get(v___x_1434_, 4);
v_isSharedCheck_1480_ = !lean_is_exclusive(v___x_1434_);
if (v_isSharedCheck_1480_ == 0)
{
lean_object* v_unused_1481_; 
v_unused_1481_ = lean_ctor_get(v___x_1434_, 0);
lean_dec(v_unused_1481_);
v___x_1441_ = v___x_1434_;
v_isShared_1442_ = v_isSharedCheck_1480_;
goto v_resetjp_1440_;
}
else
{
lean_inc(v_eprBvProblem_1439_);
lean_inc(v_hypotheses_1437_);
lean_inc(v_target_1436_);
lean_inc(v_typeAnalysis_1435_);
lean_dec(v___x_1434_);
v___x_1441_ = lean_box(0);
v_isShared_1442_ = v_isSharedCheck_1480_;
goto v_resetjp_1440_;
}
v_resetjp_1440_:
{
lean_object* v___x_1444_; 
if (v_isShared_1442_ == 0)
{
lean_ctor_set(v___x_1441_, 0, v_preprocessCaches_1418_);
v___x_1444_ = v___x_1441_;
goto v_reusejp_1443_;
}
else
{
lean_object* v_reuseFailAlloc_1479_; 
v_reuseFailAlloc_1479_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1479_, 0, v_preprocessCaches_1418_);
lean_ctor_set(v_reuseFailAlloc_1479_, 1, v_typeAnalysis_1435_);
lean_ctor_set(v_reuseFailAlloc_1479_, 2, v_target_1436_);
lean_ctor_set(v_reuseFailAlloc_1479_, 3, v_hypotheses_1437_);
lean_ctor_set(v_reuseFailAlloc_1479_, 4, v_eprBvProblem_1439_);
lean_ctor_set_uint8(v_reuseFailAlloc_1479_, sizeof(void*)*5, v_didChange_1438_);
v___x_1444_ = v_reuseFailAlloc_1479_;
goto v_reusejp_1443_;
}
v_reusejp_1443_:
{
lean_object* v___x_1445_; lean_object* v___x_1446_; 
v___x_1445_ = lean_st_ref_put(v___x_1433_, v___x_1444_);
lean_inc(v_a_1374_);
lean_inc_ref(v_a_1373_);
lean_inc(v_a_1372_);
lean_inc_ref(v_a_1371_);
lean_inc(v_a_1370_);
lean_inc_ref(v_a_1369_);
lean_inc(v_a_1368_);
lean_inc_ref(v_a_1367_);
lean_inc(v_a_1366_);
lean_inc(v___x_1433_);
v___x_1446_ = lean_apply_12(v_x_1363_, v___x_1403_, v___x_1433_, v_a_1366_, v_a_1367_, v_a_1368_, v_a_1369_, v_a_1370_, v_a_1371_, v_a_1372_, v_a_1373_, v_a_1374_, lean_box(0));
if (lean_ptr_tag(v___x_1446_) == 0)
{
lean_object* v_a_1447_; lean_object* v___x_1448_; lean_object* v_caches_1449_; lean_object* v___x_1450_; lean_object* v_theoryState_1451_; lean_object* v_satExpr_1452_; lean_object* v_hypQueue_1453_; lean_object* v_usedHyps_1454_; uint8_t v_didChange_1455_; lean_object* v_solverTimeBudgetMs_1456_; lean_object* v_roundBudget_1457_; lean_object* v___x_1459_; uint8_t v_isShared_1460_; uint8_t v_isSharedCheck_1478_; 
v_a_1447_ = lean_ctor_get(v___x_1446_, 0);
lean_inc(v_a_1447_);
lean_dec_ref_known(v___x_1446_, 1);
v___x_1448_ = lean_st_ref_get(v___x_1433_);
lean_dec(v___x_1433_);
v_caches_1449_ = lean_ctor_get(v___x_1448_, 0);
lean_inc_ref(v_caches_1449_);
lean_dec(v___x_1448_);
v___x_1450_ = lean_st_ref_take(v_a_1365_);
v_theoryState_1451_ = lean_ctor_get(v___x_1450_, 3);
v_satExpr_1452_ = lean_ctor_get(v___x_1450_, 0);
v_hypQueue_1453_ = lean_ctor_get(v___x_1450_, 1);
v_usedHyps_1454_ = lean_ctor_get(v___x_1450_, 2);
v_didChange_1455_ = lean_ctor_get_uint8(v___x_1450_, sizeof(void*)*6);
v_solverTimeBudgetMs_1456_ = lean_ctor_get(v___x_1450_, 4);
v_roundBudget_1457_ = lean_ctor_get(v___x_1450_, 5);
v_isSharedCheck_1478_ = !lean_is_exclusive(v___x_1450_);
if (v_isSharedCheck_1478_ == 0)
{
v___x_1459_ = v___x_1450_;
v_isShared_1460_ = v_isSharedCheck_1478_;
goto v_resetjp_1458_;
}
else
{
lean_inc(v_roundBudget_1457_);
lean_inc(v_solverTimeBudgetMs_1456_);
lean_inc(v_theoryState_1451_);
lean_inc(v_usedHyps_1454_);
lean_inc(v_hypQueue_1453_);
lean_inc(v_satExpr_1452_);
lean_dec(v___x_1450_);
v___x_1459_ = lean_box(0);
v_isShared_1460_ = v_isSharedCheck_1478_;
goto v_resetjp_1458_;
}
v_resetjp_1458_:
{
lean_object* v_funState_1461_; lean_object* v_bitvecState_1462_; lean_object* v_eprState_1463_; lean_object* v_satSolver_1464_; lean_object* v___x_1466_; uint8_t v_isShared_1467_; uint8_t v_isSharedCheck_1476_; 
v_funState_1461_ = lean_ctor_get(v_theoryState_1451_, 0);
v_bitvecState_1462_ = lean_ctor_get(v_theoryState_1451_, 1);
v_eprState_1463_ = lean_ctor_get(v_theoryState_1451_, 2);
v_satSolver_1464_ = lean_ctor_get(v_theoryState_1451_, 4);
v_isSharedCheck_1476_ = !lean_is_exclusive(v_theoryState_1451_);
if (v_isSharedCheck_1476_ == 0)
{
lean_object* v_unused_1477_; 
v_unused_1477_ = lean_ctor_get(v_theoryState_1451_, 3);
lean_dec(v_unused_1477_);
v___x_1466_ = v_theoryState_1451_;
v_isShared_1467_ = v_isSharedCheck_1476_;
goto v_resetjp_1465_;
}
else
{
lean_inc(v_satSolver_1464_);
lean_inc(v_eprState_1463_);
lean_inc(v_bitvecState_1462_);
lean_inc(v_funState_1461_);
lean_dec(v_theoryState_1451_);
v___x_1466_ = lean_box(0);
v_isShared_1467_ = v_isSharedCheck_1476_;
goto v_resetjp_1465_;
}
v_resetjp_1465_:
{
lean_object* v___x_1469_; 
if (v_isShared_1467_ == 0)
{
lean_ctor_set(v___x_1466_, 3, v_caches_1449_);
v___x_1469_ = v___x_1466_;
goto v_reusejp_1468_;
}
else
{
lean_object* v_reuseFailAlloc_1475_; 
v_reuseFailAlloc_1475_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1475_, 0, v_funState_1461_);
lean_ctor_set(v_reuseFailAlloc_1475_, 1, v_bitvecState_1462_);
lean_ctor_set(v_reuseFailAlloc_1475_, 2, v_eprState_1463_);
lean_ctor_set(v_reuseFailAlloc_1475_, 3, v_caches_1449_);
lean_ctor_set(v_reuseFailAlloc_1475_, 4, v_satSolver_1464_);
v___x_1469_ = v_reuseFailAlloc_1475_;
goto v_reusejp_1468_;
}
v_reusejp_1468_:
{
lean_object* v___x_1471_; 
if (v_isShared_1460_ == 0)
{
lean_ctor_set(v___x_1459_, 3, v___x_1469_);
v___x_1471_ = v___x_1459_;
goto v_reusejp_1470_;
}
else
{
lean_object* v_reuseFailAlloc_1474_; 
v_reuseFailAlloc_1474_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1474_, 0, v_satExpr_1452_);
lean_ctor_set(v_reuseFailAlloc_1474_, 1, v_hypQueue_1453_);
lean_ctor_set(v_reuseFailAlloc_1474_, 2, v_usedHyps_1454_);
lean_ctor_set(v_reuseFailAlloc_1474_, 3, v___x_1469_);
lean_ctor_set(v_reuseFailAlloc_1474_, 4, v_solverTimeBudgetMs_1456_);
lean_ctor_set(v_reuseFailAlloc_1474_, 5, v_roundBudget_1457_);
lean_ctor_set_uint8(v_reuseFailAlloc_1474_, sizeof(void*)*6, v_didChange_1455_);
v___x_1471_ = v_reuseFailAlloc_1474_;
goto v_reusejp_1470_;
}
v_reusejp_1470_:
{
lean_object* v___x_1472_; uint8_t v_tag_1473_; 
v___x_1472_ = lean_st_ref_put(v_a_1365_, v___x_1471_);
v_tag_1473_ = 0;
struct lean_results_1 _res = {v_a_1447_, v_tag_1473_};
return _res;
}
}
}
}
}
else
{
lean_dec(v___x_1433_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1446_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1446_);
lean_dec_ref(v___x_1446_);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___boxed(lean_object* v_x_1488_, lean_object* v_a_1489_, lean_object* v_a_1490_, lean_object* v_a_1491_, lean_object* v_a_1492_, lean_object* v_a_1493_, lean_object* v_a_1494_, lean_object* v_a_1495_, lean_object* v_a_1496_, lean_object* v_a_1497_, lean_object* v_a_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_){
_start:
{
lean_object* v_res_1501_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg(v_x_1488_, v_a_1489_, v_a_1490_, v_a_1491_, v_a_1492_, v_a_1493_, v_a_1494_, v_a_1495_, v_a_1496_, v_a_1497_, v_a_1498_, v_a_1499_);
v_res_1501_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1501_, 0, _res.v0);
}
lean_dec(v_a_1499_);
lean_dec_ref(v_a_1498_);
lean_dec(v_a_1497_);
lean_dec_ref(v_a_1496_);
lean_dec(v_a_1495_);
lean_dec_ref(v_a_1494_);
lean_dec(v_a_1493_);
lean_dec_ref(v_a_1492_);
lean_dec(v_a_1491_);
lean_dec(v_a_1490_);
lean_dec_ref(v_a_1489_);
return v_res_1501_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM(lean_object* v_00_u03b1_1502_, lean_object* v_x_1503_, lean_object* v_a_1504_, lean_object* v_a_1505_, lean_object* v_a_1506_, lean_object* v_a_1507_, lean_object* v_a_1508_, lean_object* v_a_1509_, lean_object* v_a_1510_, lean_object* v_a_1511_, lean_object* v_a_1512_, lean_object* v_a_1513_, lean_object* v_a_1514_, lean_object* v_a_1515_, lean_object* v_a_1516_, lean_object* v_a_1517_){
_start:
{
lean_object* v_goal_1519_; lean_object* v_tacticContext_1520_; lean_object* v___x_1521_; lean_object* v_config_1522_; lean_object* v_mode_1523_; lean_object* v_timeout_1524_; uint8_t v_trimProofs_1525_; uint8_t v_binaryProofs_1526_; uint8_t v_acNf_1527_; uint8_t v_andFlattening_1528_; uint8_t v_embeddedConstraintSubst_1529_; uint8_t v_graphviz_1530_; lean_object* v_maxSteps_1531_; uint8_t v_solverMode_1532_; uint8_t v_uf_1533_; lean_object* v_cegarRounds_1534_; uint8_t v_eprSymBreak_1535_; uint8_t v_eprProjections_1536_; uint8_t v_eprRepairStratification_1537_; lean_object* v___x_1539_; uint8_t v_isShared_1540_; uint8_t v_isSharedCheck_1630_; 
v_goal_1519_ = lean_ctor_get(v_a_1504_, 0);
v_tacticContext_1520_ = lean_ctor_get(v_a_1504_, 2);
lean_inc_ref(v_tacticContext_1520_);
v___x_1521_ = l_Lean_Meta_Tactic_BVDecide_TacticContext_preProcessContext(v_tacticContext_1520_);
v_config_1522_ = lean_ctor_get(v___x_1521_, 0);
lean_inc_ref(v_config_1522_);
v_mode_1523_ = lean_ctor_get(v___x_1521_, 1);
lean_inc(v_mode_1523_);
lean_dec_ref(v___x_1521_);
v_timeout_1524_ = lean_ctor_get(v_config_1522_, 0);
v_trimProofs_1525_ = lean_ctor_get_uint8(v_config_1522_, sizeof(void*)*3);
v_binaryProofs_1526_ = lean_ctor_get_uint8(v_config_1522_, sizeof(void*)*3 + 1);
v_acNf_1527_ = lean_ctor_get_uint8(v_config_1522_, sizeof(void*)*3 + 2);
v_andFlattening_1528_ = lean_ctor_get_uint8(v_config_1522_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_1529_ = lean_ctor_get_uint8(v_config_1522_, sizeof(void*)*3 + 4);
v_graphviz_1530_ = lean_ctor_get_uint8(v_config_1522_, sizeof(void*)*3 + 8);
v_maxSteps_1531_ = lean_ctor_get(v_config_1522_, 1);
v_solverMode_1532_ = lean_ctor_get_uint8(v_config_1522_, sizeof(void*)*3 + 10);
v_uf_1533_ = lean_ctor_get_uint8(v_config_1522_, sizeof(void*)*3 + 11);
v_cegarRounds_1534_ = lean_ctor_get(v_config_1522_, 2);
v_eprSymBreak_1535_ = lean_ctor_get_uint8(v_config_1522_, sizeof(void*)*3 + 13);
v_eprProjections_1536_ = lean_ctor_get_uint8(v_config_1522_, sizeof(void*)*3 + 14);
v_eprRepairStratification_1537_ = lean_ctor_get_uint8(v_config_1522_, sizeof(void*)*3 + 15);
v_isSharedCheck_1630_ = !lean_is_exclusive(v_config_1522_);
if (v_isSharedCheck_1630_ == 0)
{
v___x_1539_ = v_config_1522_;
v_isShared_1540_ = v_isSharedCheck_1630_;
goto v_resetjp_1538_;
}
else
{
lean_inc(v_cegarRounds_1534_);
lean_inc(v_maxSteps_1531_);
lean_inc(v_timeout_1524_);
lean_dec(v_config_1522_);
v___x_1539_ = lean_box(0);
v_isShared_1540_ = v_isSharedCheck_1630_;
goto v_resetjp_1538_;
}
v_resetjp_1538_:
{
lean_object* v___x_1541_; uint8_t v___x_1542_; lean_object* v___x_1544_; 
lean_inc(v_goal_1519_);
v___x_1541_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1541_, 0, v_goal_1519_);
v___x_1542_ = 0;
if (v_isShared_1540_ == 0)
{
v___x_1544_ = v___x_1539_;
goto v_reusejp_1543_;
}
else
{
lean_object* v_reuseFailAlloc_1629_; 
v_reuseFailAlloc_1629_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_1629_, 0, v_timeout_1524_);
lean_ctor_set(v_reuseFailAlloc_1629_, 1, v_maxSteps_1531_);
lean_ctor_set(v_reuseFailAlloc_1629_, 2, v_cegarRounds_1534_);
lean_ctor_set_uint8(v_reuseFailAlloc_1629_, sizeof(void*)*3, v_trimProofs_1525_);
lean_ctor_set_uint8(v_reuseFailAlloc_1629_, sizeof(void*)*3 + 1, v_binaryProofs_1526_);
lean_ctor_set_uint8(v_reuseFailAlloc_1629_, sizeof(void*)*3 + 2, v_acNf_1527_);
lean_ctor_set_uint8(v_reuseFailAlloc_1629_, sizeof(void*)*3 + 3, v_andFlattening_1528_);
lean_ctor_set_uint8(v_reuseFailAlloc_1629_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_1529_);
lean_ctor_set_uint8(v_reuseFailAlloc_1629_, sizeof(void*)*3 + 8, v_graphviz_1530_);
lean_ctor_set_uint8(v_reuseFailAlloc_1629_, sizeof(void*)*3 + 10, v_solverMode_1532_);
lean_ctor_set_uint8(v_reuseFailAlloc_1629_, sizeof(void*)*3 + 11, v_uf_1533_);
lean_ctor_set_uint8(v_reuseFailAlloc_1629_, sizeof(void*)*3 + 13, v_eprSymBreak_1535_);
lean_ctor_set_uint8(v_reuseFailAlloc_1629_, sizeof(void*)*3 + 14, v_eprProjections_1536_);
lean_ctor_set_uint8(v_reuseFailAlloc_1629_, sizeof(void*)*3 + 15, v_eprRepairStratification_1537_);
v___x_1544_ = v_reuseFailAlloc_1629_;
goto v_reusejp_1543_;
}
v_reusejp_1543_:
{
lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v_theoryState_1548_; lean_object* v_satExpr_1549_; lean_object* v_hypQueue_1550_; lean_object* v_usedHyps_1551_; uint8_t v_didChange_1552_; lean_object* v_solverTimeBudgetMs_1553_; lean_object* v_roundBudget_1554_; lean_object* v___x_1556_; uint8_t v_isShared_1557_; uint8_t v_isSharedCheck_1628_; 
lean_ctor_set_uint8(v___x_1544_, sizeof(void*)*3 + 5, v___x_1542_);
lean_ctor_set_uint8(v___x_1544_, sizeof(void*)*3 + 6, v___x_1542_);
lean_ctor_set_uint8(v___x_1544_, sizeof(void*)*3 + 7, v___x_1542_);
lean_ctor_set_uint8(v___x_1544_, sizeof(void*)*3 + 9, v___x_1542_);
lean_ctor_set_uint8(v___x_1544_, sizeof(void*)*3 + 12, v___x_1542_);
v___x_1545_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__0));
v___x_1546_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessContext_new(v_mode_1523_, v___x_1544_, v___x_1545_);
v___x_1547_ = lean_st_ref_take(v_a_1505_);
v_theoryState_1548_ = lean_ctor_get(v___x_1547_, 3);
v_satExpr_1549_ = lean_ctor_get(v___x_1547_, 0);
v_hypQueue_1550_ = lean_ctor_get(v___x_1547_, 1);
v_usedHyps_1551_ = lean_ctor_get(v___x_1547_, 2);
v_didChange_1552_ = lean_ctor_get_uint8(v___x_1547_, sizeof(void*)*6);
v_solverTimeBudgetMs_1553_ = lean_ctor_get(v___x_1547_, 4);
v_roundBudget_1554_ = lean_ctor_get(v___x_1547_, 5);
v_isSharedCheck_1628_ = !lean_is_exclusive(v___x_1547_);
if (v_isSharedCheck_1628_ == 0)
{
v___x_1556_ = v___x_1547_;
v_isShared_1557_ = v_isSharedCheck_1628_;
goto v_resetjp_1555_;
}
else
{
lean_inc(v_roundBudget_1554_);
lean_inc(v_solverTimeBudgetMs_1553_);
lean_inc(v_theoryState_1548_);
lean_inc(v_usedHyps_1551_);
lean_inc(v_hypQueue_1550_);
lean_inc(v_satExpr_1549_);
lean_dec(v___x_1547_);
v___x_1556_ = lean_box(0);
v_isShared_1557_ = v_isSharedCheck_1628_;
goto v_resetjp_1555_;
}
v_resetjp_1555_:
{
lean_object* v_funState_1558_; lean_object* v_bitvecState_1559_; lean_object* v_eprState_1560_; lean_object* v_preprocessCaches_1561_; lean_object* v_satSolver_1562_; lean_object* v___x_1564_; uint8_t v_isShared_1565_; uint8_t v_isSharedCheck_1627_; 
v_funState_1558_ = lean_ctor_get(v_theoryState_1548_, 0);
v_bitvecState_1559_ = lean_ctor_get(v_theoryState_1548_, 1);
v_eprState_1560_ = lean_ctor_get(v_theoryState_1548_, 2);
v_preprocessCaches_1561_ = lean_ctor_get(v_theoryState_1548_, 3);
v_satSolver_1562_ = lean_ctor_get(v_theoryState_1548_, 4);
v_isSharedCheck_1627_ = !lean_is_exclusive(v_theoryState_1548_);
if (v_isSharedCheck_1627_ == 0)
{
v___x_1564_ = v_theoryState_1548_;
v_isShared_1565_ = v_isSharedCheck_1627_;
goto v_resetjp_1563_;
}
else
{
lean_inc(v_satSolver_1562_);
lean_inc(v_preprocessCaches_1561_);
lean_inc(v_eprState_1560_);
lean_inc(v_bitvecState_1559_);
lean_inc(v_funState_1558_);
lean_dec(v_theoryState_1548_);
v___x_1564_ = lean_box(0);
v_isShared_1565_ = v_isSharedCheck_1627_;
goto v_resetjp_1563_;
}
v_resetjp_1563_:
{
lean_object* v___x_1566_; lean_object* v___x_1568_; 
v___x_1566_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6);
if (v_isShared_1565_ == 0)
{
lean_ctor_set(v___x_1564_, 3, v___x_1566_);
v___x_1568_ = v___x_1564_;
goto v_reusejp_1567_;
}
else
{
lean_object* v_reuseFailAlloc_1626_; 
v_reuseFailAlloc_1626_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1626_, 0, v_funState_1558_);
lean_ctor_set(v_reuseFailAlloc_1626_, 1, v_bitvecState_1559_);
lean_ctor_set(v_reuseFailAlloc_1626_, 2, v_eprState_1560_);
lean_ctor_set(v_reuseFailAlloc_1626_, 3, v___x_1566_);
lean_ctor_set(v_reuseFailAlloc_1626_, 4, v_satSolver_1562_);
v___x_1568_ = v_reuseFailAlloc_1626_;
goto v_reusejp_1567_;
}
v_reusejp_1567_:
{
lean_object* v___x_1570_; 
if (v_isShared_1557_ == 0)
{
lean_ctor_set(v___x_1556_, 3, v___x_1568_);
v___x_1570_ = v___x_1556_;
goto v_reusejp_1569_;
}
else
{
lean_object* v_reuseFailAlloc_1625_; 
v_reuseFailAlloc_1625_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1625_, 0, v_satExpr_1549_);
lean_ctor_set(v_reuseFailAlloc_1625_, 1, v_hypQueue_1550_);
lean_ctor_set(v_reuseFailAlloc_1625_, 2, v_usedHyps_1551_);
lean_ctor_set(v_reuseFailAlloc_1625_, 3, v___x_1568_);
lean_ctor_set(v_reuseFailAlloc_1625_, 4, v_solverTimeBudgetMs_1553_);
lean_ctor_set(v_reuseFailAlloc_1625_, 5, v_roundBudget_1554_);
lean_ctor_set_uint8(v_reuseFailAlloc_1625_, sizeof(void*)*6, v_didChange_1552_);
v___x_1570_ = v_reuseFailAlloc_1625_;
goto v_reusejp_1569_;
}
v_reusejp_1569_:
{
lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v_typeAnalysis_1578_; lean_object* v_target_1579_; lean_object* v_hypotheses_1580_; uint8_t v_didChange_1581_; lean_object* v_eprBvProblem_1582_; lean_object* v___x_1584_; uint8_t v_isShared_1585_; uint8_t v_isSharedCheck_1623_; 
v___x_1571_ = lean_st_ref_put(v_a_1505_, v___x_1570_);
v___x_1572_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__3, &l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__3);
v___x_1573_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__4));
v___x_1574_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__6, &l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__6_once, _init_l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__6);
v___x_1575_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_1575_, 0, v___x_1566_);
lean_ctor_set(v___x_1575_, 1, v___x_1572_);
lean_ctor_set(v___x_1575_, 2, v___x_1541_);
lean_ctor_set(v___x_1575_, 3, v___x_1573_);
lean_ctor_set(v___x_1575_, 4, v___x_1574_);
lean_ctor_set_uint8(v___x_1575_, sizeof(void*)*5, v___x_1542_);
v___x_1576_ = lean_st_mk_ref(v___x_1575_);
v___x_1577_ = lean_st_ref_take(v___x_1576_);
v_typeAnalysis_1578_ = lean_ctor_get(v___x_1577_, 1);
v_target_1579_ = lean_ctor_get(v___x_1577_, 2);
v_hypotheses_1580_ = lean_ctor_get(v___x_1577_, 3);
v_didChange_1581_ = lean_ctor_get_uint8(v___x_1577_, sizeof(void*)*5);
v_eprBvProblem_1582_ = lean_ctor_get(v___x_1577_, 4);
v_isSharedCheck_1623_ = !lean_is_exclusive(v___x_1577_);
if (v_isSharedCheck_1623_ == 0)
{
lean_object* v_unused_1624_; 
v_unused_1624_ = lean_ctor_get(v___x_1577_, 0);
lean_dec(v_unused_1624_);
v___x_1584_ = v___x_1577_;
v_isShared_1585_ = v_isSharedCheck_1623_;
goto v_resetjp_1583_;
}
else
{
lean_inc(v_eprBvProblem_1582_);
lean_inc(v_hypotheses_1580_);
lean_inc(v_target_1579_);
lean_inc(v_typeAnalysis_1578_);
lean_dec(v___x_1577_);
v___x_1584_ = lean_box(0);
v_isShared_1585_ = v_isSharedCheck_1623_;
goto v_resetjp_1583_;
}
v_resetjp_1583_:
{
lean_object* v___x_1587_; 
if (v_isShared_1585_ == 0)
{
lean_ctor_set(v___x_1584_, 0, v_preprocessCaches_1561_);
v___x_1587_ = v___x_1584_;
goto v_reusejp_1586_;
}
else
{
lean_object* v_reuseFailAlloc_1622_; 
v_reuseFailAlloc_1622_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1622_, 0, v_preprocessCaches_1561_);
lean_ctor_set(v_reuseFailAlloc_1622_, 1, v_typeAnalysis_1578_);
lean_ctor_set(v_reuseFailAlloc_1622_, 2, v_target_1579_);
lean_ctor_set(v_reuseFailAlloc_1622_, 3, v_hypotheses_1580_);
lean_ctor_set(v_reuseFailAlloc_1622_, 4, v_eprBvProblem_1582_);
lean_ctor_set_uint8(v_reuseFailAlloc_1622_, sizeof(void*)*5, v_didChange_1581_);
v___x_1587_ = v_reuseFailAlloc_1622_;
goto v_reusejp_1586_;
}
v_reusejp_1586_:
{
lean_object* v___x_1588_; lean_object* v___x_1589_; 
v___x_1588_ = lean_st_ref_put(v___x_1576_, v___x_1587_);
lean_inc(v_a_1517_);
lean_inc_ref(v_a_1516_);
lean_inc(v_a_1515_);
lean_inc_ref(v_a_1514_);
lean_inc(v_a_1513_);
lean_inc_ref(v_a_1512_);
lean_inc(v_a_1511_);
lean_inc_ref(v_a_1510_);
lean_inc(v_a_1509_);
lean_inc(v___x_1576_);
v___x_1589_ = lean_apply_12(v_x_1503_, v___x_1546_, v___x_1576_, v_a_1509_, v_a_1510_, v_a_1511_, v_a_1512_, v_a_1513_, v_a_1514_, v_a_1515_, v_a_1516_, v_a_1517_, lean_box(0));
if (lean_ptr_tag(v___x_1589_) == 0)
{
lean_object* v_a_1590_; lean_object* v___x_1591_; lean_object* v_caches_1592_; lean_object* v___x_1593_; lean_object* v_theoryState_1594_; lean_object* v_satExpr_1595_; lean_object* v_hypQueue_1596_; lean_object* v_usedHyps_1597_; uint8_t v_didChange_1598_; lean_object* v_solverTimeBudgetMs_1599_; lean_object* v_roundBudget_1600_; lean_object* v___x_1602_; uint8_t v_isShared_1603_; uint8_t v_isSharedCheck_1621_; 
v_a_1590_ = lean_ctor_get(v___x_1589_, 0);
lean_inc(v_a_1590_);
lean_dec_ref_known(v___x_1589_, 1);
v___x_1591_ = lean_st_ref_get(v___x_1576_);
lean_dec(v___x_1576_);
v_caches_1592_ = lean_ctor_get(v___x_1591_, 0);
lean_inc_ref(v_caches_1592_);
lean_dec(v___x_1591_);
v___x_1593_ = lean_st_ref_take(v_a_1505_);
v_theoryState_1594_ = lean_ctor_get(v___x_1593_, 3);
v_satExpr_1595_ = lean_ctor_get(v___x_1593_, 0);
v_hypQueue_1596_ = lean_ctor_get(v___x_1593_, 1);
v_usedHyps_1597_ = lean_ctor_get(v___x_1593_, 2);
v_didChange_1598_ = lean_ctor_get_uint8(v___x_1593_, sizeof(void*)*6);
v_solverTimeBudgetMs_1599_ = lean_ctor_get(v___x_1593_, 4);
v_roundBudget_1600_ = lean_ctor_get(v___x_1593_, 5);
v_isSharedCheck_1621_ = !lean_is_exclusive(v___x_1593_);
if (v_isSharedCheck_1621_ == 0)
{
v___x_1602_ = v___x_1593_;
v_isShared_1603_ = v_isSharedCheck_1621_;
goto v_resetjp_1601_;
}
else
{
lean_inc(v_roundBudget_1600_);
lean_inc(v_solverTimeBudgetMs_1599_);
lean_inc(v_theoryState_1594_);
lean_inc(v_usedHyps_1597_);
lean_inc(v_hypQueue_1596_);
lean_inc(v_satExpr_1595_);
lean_dec(v___x_1593_);
v___x_1602_ = lean_box(0);
v_isShared_1603_ = v_isSharedCheck_1621_;
goto v_resetjp_1601_;
}
v_resetjp_1601_:
{
lean_object* v_funState_1604_; lean_object* v_bitvecState_1605_; lean_object* v_eprState_1606_; lean_object* v_satSolver_1607_; lean_object* v___x_1609_; uint8_t v_isShared_1610_; uint8_t v_isSharedCheck_1619_; 
v_funState_1604_ = lean_ctor_get(v_theoryState_1594_, 0);
v_bitvecState_1605_ = lean_ctor_get(v_theoryState_1594_, 1);
v_eprState_1606_ = lean_ctor_get(v_theoryState_1594_, 2);
v_satSolver_1607_ = lean_ctor_get(v_theoryState_1594_, 4);
v_isSharedCheck_1619_ = !lean_is_exclusive(v_theoryState_1594_);
if (v_isSharedCheck_1619_ == 0)
{
lean_object* v_unused_1620_; 
v_unused_1620_ = lean_ctor_get(v_theoryState_1594_, 3);
lean_dec(v_unused_1620_);
v___x_1609_ = v_theoryState_1594_;
v_isShared_1610_ = v_isSharedCheck_1619_;
goto v_resetjp_1608_;
}
else
{
lean_inc(v_satSolver_1607_);
lean_inc(v_eprState_1606_);
lean_inc(v_bitvecState_1605_);
lean_inc(v_funState_1604_);
lean_dec(v_theoryState_1594_);
v___x_1609_ = lean_box(0);
v_isShared_1610_ = v_isSharedCheck_1619_;
goto v_resetjp_1608_;
}
v_resetjp_1608_:
{
lean_object* v___x_1612_; 
if (v_isShared_1610_ == 0)
{
lean_ctor_set(v___x_1609_, 3, v_caches_1592_);
v___x_1612_ = v___x_1609_;
goto v_reusejp_1611_;
}
else
{
lean_object* v_reuseFailAlloc_1618_; 
v_reuseFailAlloc_1618_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1618_, 0, v_funState_1604_);
lean_ctor_set(v_reuseFailAlloc_1618_, 1, v_bitvecState_1605_);
lean_ctor_set(v_reuseFailAlloc_1618_, 2, v_eprState_1606_);
lean_ctor_set(v_reuseFailAlloc_1618_, 3, v_caches_1592_);
lean_ctor_set(v_reuseFailAlloc_1618_, 4, v_satSolver_1607_);
v___x_1612_ = v_reuseFailAlloc_1618_;
goto v_reusejp_1611_;
}
v_reusejp_1611_:
{
lean_object* v___x_1614_; 
if (v_isShared_1603_ == 0)
{
lean_ctor_set(v___x_1602_, 3, v___x_1612_);
v___x_1614_ = v___x_1602_;
goto v_reusejp_1613_;
}
else
{
lean_object* v_reuseFailAlloc_1617_; 
v_reuseFailAlloc_1617_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1617_, 0, v_satExpr_1595_);
lean_ctor_set(v_reuseFailAlloc_1617_, 1, v_hypQueue_1596_);
lean_ctor_set(v_reuseFailAlloc_1617_, 2, v_usedHyps_1597_);
lean_ctor_set(v_reuseFailAlloc_1617_, 3, v___x_1612_);
lean_ctor_set(v_reuseFailAlloc_1617_, 4, v_solverTimeBudgetMs_1599_);
lean_ctor_set(v_reuseFailAlloc_1617_, 5, v_roundBudget_1600_);
lean_ctor_set_uint8(v_reuseFailAlloc_1617_, sizeof(void*)*6, v_didChange_1598_);
v___x_1614_ = v_reuseFailAlloc_1617_;
goto v_reusejp_1613_;
}
v_reusejp_1613_:
{
lean_object* v___x_1615_; uint8_t v_tag_1616_; 
v___x_1615_ = lean_st_ref_put(v_a_1505_, v___x_1614_);
v_tag_1616_ = 0;
struct lean_results_1 _res = {v_a_1590_, v_tag_1616_};
return _res;
}
}
}
}
}
else
{
lean_dec(v___x_1576_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1589_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1589_);
lean_dec_ref(v___x_1589_);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___boxed(lean_object** _args){
lean_object* v_00_u03b1_1631_ = _args[0];
lean_object* v_x_1632_ = _args[1];
lean_object* v_a_1633_ = _args[2];
lean_object* v_a_1634_ = _args[3];
lean_object* v_a_1635_ = _args[4];
lean_object* v_a_1636_ = _args[5];
lean_object* v_a_1637_ = _args[6];
lean_object* v_a_1638_ = _args[7];
lean_object* v_a_1639_ = _args[8];
lean_object* v_a_1640_ = _args[9];
lean_object* v_a_1641_ = _args[10];
lean_object* v_a_1642_ = _args[11];
lean_object* v_a_1643_ = _args[12];
lean_object* v_a_1644_ = _args[13];
lean_object* v_a_1645_ = _args[14];
lean_object* v_a_1646_ = _args[15];
lean_object* v_a_1647_ = _args[16];
_start:
{
lean_object* v_res_1648_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM(v_00_u03b1_1631_, v_x_1632_, v_a_1633_, v_a_1634_, v_a_1635_, v_a_1636_, v_a_1637_, v_a_1638_, v_a_1639_, v_a_1640_, v_a_1641_, v_a_1642_, v_a_1643_, v_a_1644_, v_a_1645_, v_a_1646_);
v_res_1648_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1648_, 0, _res.v0);
}
lean_dec(v_a_1646_);
lean_dec_ref(v_a_1645_);
lean_dec(v_a_1644_);
lean_dec_ref(v_a_1643_);
lean_dec(v_a_1642_);
lean_dec_ref(v_a_1641_);
lean_dec(v_a_1640_);
lean_dec_ref(v_a_1639_);
lean_dec(v_a_1638_);
lean_dec(v_a_1637_);
lean_dec_ref(v_a_1636_);
lean_dec(v_a_1635_);
lean_dec(v_a_1634_);
lean_dec_ref(v_a_1633_);
return v_res_1648_;
}
}
static lean_object* _init_l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__0(void){
_start:
{
lean_object* v___x_1649_; 
v___x_1649_ = l_instMonadEIO___redArg();
return v___x_1649_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2(lean_object* v_msg_1654_, lean_object* v___y_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_, lean_object* v___y_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_){
_start:
{
lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v_toApplicative_1669_; lean_object* v___x_1671_; uint8_t v_isShared_1672_; uint8_t v_isSharedCheck_1737_; 
v___x_1667_ = lean_obj_once(&l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__0, &l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__0_once, _init_l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__0);
v___x_1668_ = l_StateRefT_x27_instMonad___redArg(v___x_1667_);
v_toApplicative_1669_ = lean_ctor_get(v___x_1668_, 0);
v_isSharedCheck_1737_ = !lean_is_exclusive(v___x_1668_);
if (v_isSharedCheck_1737_ == 0)
{
lean_object* v_unused_1738_; 
v_unused_1738_ = lean_ctor_get(v___x_1668_, 1);
lean_dec(v_unused_1738_);
v___x_1671_ = v___x_1668_;
v_isShared_1672_ = v_isSharedCheck_1737_;
goto v_resetjp_1670_;
}
else
{
lean_inc(v_toApplicative_1669_);
lean_dec(v___x_1668_);
v___x_1671_ = lean_box(0);
v_isShared_1672_ = v_isSharedCheck_1737_;
goto v_resetjp_1670_;
}
v_resetjp_1670_:
{
lean_object* v_toFunctor_1673_; lean_object* v_toSeq_1674_; lean_object* v_toSeqLeft_1675_; lean_object* v_toSeqRight_1676_; lean_object* v___x_1678_; uint8_t v_isShared_1679_; uint8_t v_isSharedCheck_1735_; 
v_toFunctor_1673_ = lean_ctor_get(v_toApplicative_1669_, 0);
v_toSeq_1674_ = lean_ctor_get(v_toApplicative_1669_, 2);
v_toSeqLeft_1675_ = lean_ctor_get(v_toApplicative_1669_, 3);
v_toSeqRight_1676_ = lean_ctor_get(v_toApplicative_1669_, 4);
v_isSharedCheck_1735_ = !lean_is_exclusive(v_toApplicative_1669_);
if (v_isSharedCheck_1735_ == 0)
{
lean_object* v_unused_1736_; 
v_unused_1736_ = lean_ctor_get(v_toApplicative_1669_, 1);
lean_dec(v_unused_1736_);
v___x_1678_ = v_toApplicative_1669_;
v_isShared_1679_ = v_isSharedCheck_1735_;
goto v_resetjp_1677_;
}
else
{
lean_inc(v_toSeqRight_1676_);
lean_inc(v_toSeqLeft_1675_);
lean_inc(v_toSeq_1674_);
lean_inc(v_toFunctor_1673_);
lean_dec(v_toApplicative_1669_);
v___x_1678_ = lean_box(0);
v_isShared_1679_ = v_isSharedCheck_1735_;
goto v_resetjp_1677_;
}
v_resetjp_1677_:
{
lean_object* v___f_1680_; lean_object* v___f_1681_; lean_object* v___f_1682_; lean_object* v___f_1683_; lean_object* v___x_1684_; lean_object* v___f_1685_; lean_object* v___f_1686_; lean_object* v___f_1687_; lean_object* v___x_1689_; 
v___f_1680_ = ((lean_object*)(l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__1));
v___f_1681_ = ((lean_object*)(l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__2));
lean_inc_ref(v_toFunctor_1673_);
v___f_1682_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1682_, 0, v_toFunctor_1673_);
v___f_1683_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1683_, 0, v_toFunctor_1673_);
v___x_1684_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1684_, 0, v___f_1682_);
lean_ctor_set(v___x_1684_, 1, v___f_1683_);
v___f_1685_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1685_, 0, v_toSeqRight_1676_);
v___f_1686_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1686_, 0, v_toSeqLeft_1675_);
v___f_1687_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1687_, 0, v_toSeq_1674_);
if (v_isShared_1679_ == 0)
{
lean_ctor_set(v___x_1678_, 4, v___f_1685_);
lean_ctor_set(v___x_1678_, 3, v___f_1686_);
lean_ctor_set(v___x_1678_, 2, v___f_1687_);
lean_ctor_set(v___x_1678_, 1, v___f_1680_);
lean_ctor_set(v___x_1678_, 0, v___x_1684_);
v___x_1689_ = v___x_1678_;
goto v_reusejp_1688_;
}
else
{
lean_object* v_reuseFailAlloc_1734_; 
v_reuseFailAlloc_1734_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1734_, 0, v___x_1684_);
lean_ctor_set(v_reuseFailAlloc_1734_, 1, v___f_1680_);
lean_ctor_set(v_reuseFailAlloc_1734_, 2, v___f_1687_);
lean_ctor_set(v_reuseFailAlloc_1734_, 3, v___f_1686_);
lean_ctor_set(v_reuseFailAlloc_1734_, 4, v___f_1685_);
v___x_1689_ = v_reuseFailAlloc_1734_;
goto v_reusejp_1688_;
}
v_reusejp_1688_:
{
lean_object* v___x_1691_; 
if (v_isShared_1672_ == 0)
{
lean_ctor_set(v___x_1671_, 1, v___f_1681_);
lean_ctor_set(v___x_1671_, 0, v___x_1689_);
v___x_1691_ = v___x_1671_;
goto v_reusejp_1690_;
}
else
{
lean_object* v_reuseFailAlloc_1733_; 
v_reuseFailAlloc_1733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1733_, 0, v___x_1689_);
lean_ctor_set(v_reuseFailAlloc_1733_, 1, v___f_1681_);
v___x_1691_ = v_reuseFailAlloc_1733_;
goto v_reusejp_1690_;
}
v_reusejp_1690_:
{
lean_object* v___x_1692_; lean_object* v_toApplicative_1693_; lean_object* v___x_1695_; uint8_t v_isShared_1696_; uint8_t v_isSharedCheck_1731_; 
v___x_1692_ = l_StateRefT_x27_instMonad___redArg(v___x_1691_);
v_toApplicative_1693_ = lean_ctor_get(v___x_1692_, 0);
v_isSharedCheck_1731_ = !lean_is_exclusive(v___x_1692_);
if (v_isSharedCheck_1731_ == 0)
{
lean_object* v_unused_1732_; 
v_unused_1732_ = lean_ctor_get(v___x_1692_, 1);
lean_dec(v_unused_1732_);
v___x_1695_ = v___x_1692_;
v_isShared_1696_ = v_isSharedCheck_1731_;
goto v_resetjp_1694_;
}
else
{
lean_inc(v_toApplicative_1693_);
lean_dec(v___x_1692_);
v___x_1695_ = lean_box(0);
v_isShared_1696_ = v_isSharedCheck_1731_;
goto v_resetjp_1694_;
}
v_resetjp_1694_:
{
lean_object* v_toFunctor_1697_; lean_object* v_toSeq_1698_; lean_object* v_toSeqLeft_1699_; lean_object* v_toSeqRight_1700_; lean_object* v___x_1702_; uint8_t v_isShared_1703_; uint8_t v_isSharedCheck_1729_; 
v_toFunctor_1697_ = lean_ctor_get(v_toApplicative_1693_, 0);
v_toSeq_1698_ = lean_ctor_get(v_toApplicative_1693_, 2);
v_toSeqLeft_1699_ = lean_ctor_get(v_toApplicative_1693_, 3);
v_toSeqRight_1700_ = lean_ctor_get(v_toApplicative_1693_, 4);
v_isSharedCheck_1729_ = !lean_is_exclusive(v_toApplicative_1693_);
if (v_isSharedCheck_1729_ == 0)
{
lean_object* v_unused_1730_; 
v_unused_1730_ = lean_ctor_get(v_toApplicative_1693_, 1);
lean_dec(v_unused_1730_);
v___x_1702_ = v_toApplicative_1693_;
v_isShared_1703_ = v_isSharedCheck_1729_;
goto v_resetjp_1701_;
}
else
{
lean_inc(v_toSeqRight_1700_);
lean_inc(v_toSeqLeft_1699_);
lean_inc(v_toSeq_1698_);
lean_inc(v_toFunctor_1697_);
lean_dec(v_toApplicative_1693_);
v___x_1702_ = lean_box(0);
v_isShared_1703_ = v_isSharedCheck_1729_;
goto v_resetjp_1701_;
}
v_resetjp_1701_:
{
lean_object* v___f_1704_; lean_object* v___f_1705_; lean_object* v___f_1706_; lean_object* v___f_1707_; lean_object* v___x_1708_; lean_object* v___f_1709_; lean_object* v___f_1710_; lean_object* v___f_1711_; lean_object* v___x_1713_; 
v___f_1704_ = ((lean_object*)(l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__3));
v___f_1705_ = ((lean_object*)(l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__4));
lean_inc_ref(v_toFunctor_1697_);
v___f_1706_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1706_, 0, v_toFunctor_1697_);
v___f_1707_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1707_, 0, v_toFunctor_1697_);
v___x_1708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1708_, 0, v___f_1706_);
lean_ctor_set(v___x_1708_, 1, v___f_1707_);
v___f_1709_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1709_, 0, v_toSeqRight_1700_);
v___f_1710_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1710_, 0, v_toSeqLeft_1699_);
v___f_1711_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1711_, 0, v_toSeq_1698_);
if (v_isShared_1703_ == 0)
{
lean_ctor_set(v___x_1702_, 4, v___f_1709_);
lean_ctor_set(v___x_1702_, 3, v___f_1710_);
lean_ctor_set(v___x_1702_, 2, v___f_1711_);
lean_ctor_set(v___x_1702_, 1, v___f_1704_);
lean_ctor_set(v___x_1702_, 0, v___x_1708_);
v___x_1713_ = v___x_1702_;
goto v_reusejp_1712_;
}
else
{
lean_object* v_reuseFailAlloc_1728_; 
v_reuseFailAlloc_1728_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1728_, 0, v___x_1708_);
lean_ctor_set(v_reuseFailAlloc_1728_, 1, v___f_1704_);
lean_ctor_set(v_reuseFailAlloc_1728_, 2, v___f_1711_);
lean_ctor_set(v_reuseFailAlloc_1728_, 3, v___f_1710_);
lean_ctor_set(v_reuseFailAlloc_1728_, 4, v___f_1709_);
v___x_1713_ = v_reuseFailAlloc_1728_;
goto v_reusejp_1712_;
}
v_reusejp_1712_:
{
lean_object* v___x_1715_; 
if (v_isShared_1696_ == 0)
{
lean_ctor_set(v___x_1695_, 1, v___f_1705_);
lean_ctor_set(v___x_1695_, 0, v___x_1713_);
v___x_1715_ = v___x_1695_;
goto v_reusejp_1714_;
}
else
{
lean_object* v_reuseFailAlloc_1727_; 
v_reuseFailAlloc_1727_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1727_, 0, v___x_1713_);
lean_ctor_set(v_reuseFailAlloc_1727_, 1, v___f_1705_);
v___x_1715_ = v_reuseFailAlloc_1727_;
goto v_reusejp_1714_;
}
v_reusejp_1714_:
{
lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___f_1724_; lean_object* v___x_3766__overap_1725_; lean_object* v___x_1726_; 
v___x_1716_ = l_StateRefT_x27_instMonad___redArg(v___x_1715_);
v___x_1717_ = l_ReaderT_instMonad___redArg(v___x_1716_);
v___x_1718_ = l_StateRefT_x27_instMonad___redArg(v___x_1717_);
v___x_1719_ = l_ReaderT_instMonad___redArg(v___x_1718_);
v___x_1720_ = l_ReaderT_instMonad___redArg(v___x_1719_);
v___x_1721_ = l_StateRefT_x27_instMonad___redArg(v___x_1720_);
v___x_1722_ = lean_box(0);
v___x_1723_ = l_instInhabitedOfMonad___redArg(v___x_1721_, v___x_1722_);
v___f_1724_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1724_, 0, v___x_1723_);
v___x_3766__overap_1725_ = lean_panic_fn_borrowed(v___f_1724_, v_msg_1654_);
lean_dec_ref(v___f_1724_);
lean_inc(v___y_1665_);
lean_inc_ref(v___y_1664_);
lean_inc(v___y_1663_);
lean_inc_ref(v___y_1662_);
lean_inc(v___y_1661_);
lean_inc_ref(v___y_1660_);
lean_inc(v___y_1659_);
lean_inc_ref(v___y_1658_);
lean_inc(v___y_1657_);
lean_inc(v___y_1656_);
lean_inc_ref(v___y_1655_);
v___x_1726_ = lean_apply_12(v___x_3766__overap_1725_, v___y_1655_, v___y_1656_, v___y_1657_, v___y_1658_, v___y_1659_, v___y_1660_, v___y_1661_, v___y_1662_, v___y_1663_, v___y_1664_, v___y_1665_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1726_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1726_);
lean_dec_ref(v___x_1726_);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___boxed(lean_object* v_msg_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_, lean_object* v___y_1751_){
_start:
{
lean_object* v_res_1752_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2(v_msg_1739_, v___y_1740_, v___y_1741_, v___y_1742_, v___y_1743_, v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_, v___y_1750_);
v_res_1752_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1752_, 0, _res.v0);
}
lean_dec(v___y_1750_);
lean_dec_ref(v___y_1749_);
lean_dec(v___y_1748_);
lean_dec_ref(v___y_1747_);
lean_dec(v___y_1746_);
lean_dec_ref(v___y_1745_);
lean_dec(v___y_1744_);
lean_dec_ref(v___y_1743_);
lean_dec(v___y_1742_);
lean_dec(v___y_1741_);
lean_dec_ref(v___y_1740_);
return v_res_1752_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5_spec__8_spec__11___redArg(lean_object* v_x_1753_, lean_object* v_x_1754_){
_start:
{
if (!lean_is_scalar(v_x_1754_))
{
lean_object* v_key_1755_; lean_object* v_value_1756_; lean_object* v_tail_1757_; lean_object* v___x_1759_; uint8_t v_isShared_1760_; uint8_t v_isSharedCheck_1780_; 
v_key_1755_ = lean_ctor_get(v_x_1754_, 0);
v_value_1756_ = lean_ctor_get(v_x_1754_, 1);
v_tail_1757_ = lean_ctor_get(v_x_1754_, 2);
v_isSharedCheck_1780_ = !lean_is_exclusive(v_x_1754_);
if (v_isSharedCheck_1780_ == 0)
{
v___x_1759_ = v_x_1754_;
v_isShared_1760_ = v_isSharedCheck_1780_;
goto v_resetjp_1758_;
}
else
{
lean_inc(v_tail_1757_);
lean_inc(v_value_1756_);
lean_inc(v_key_1755_);
lean_dec(v_x_1754_);
v___x_1759_ = lean_box(0);
v_isShared_1760_ = v_isSharedCheck_1780_;
goto v_resetjp_1758_;
}
v_resetjp_1758_:
{
lean_object* v___x_1761_; uint64_t v___x_1762_; uint64_t v___x_1763_; uint64_t v___x_1764_; uint64_t v_fold_1765_; uint64_t v___x_1766_; uint64_t v___x_1767_; uint64_t v___x_1768_; size_t v___x_1769_; size_t v___x_1770_; size_t v___x_1771_; size_t v___x_1772_; size_t v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1776_; 
v___x_1761_ = lean_array_get_size(v_x_1753_);
v___x_1762_ = l_Lean_Expr_hash(v_key_1755_);
v___x_1763_ = 32ULL;
v___x_1764_ = lean_uint64_shift_right(v___x_1762_, v___x_1763_);
v_fold_1765_ = lean_uint64_xor(v___x_1762_, v___x_1764_);
v___x_1766_ = 16ULL;
v___x_1767_ = lean_uint64_shift_right(v_fold_1765_, v___x_1766_);
v___x_1768_ = lean_uint64_xor(v_fold_1765_, v___x_1767_);
v___x_1769_ = lean_uint64_to_usize(v___x_1768_);
v___x_1770_ = lean_usize_of_nat(v___x_1761_);
v___x_1771_ = ((size_t)1ULL);
v___x_1772_ = lean_usize_sub(v___x_1770_, v___x_1771_);
v___x_1773_ = lean_usize_land(v___x_1769_, v___x_1772_);
v___x_1774_ = lean_array_uget_borrowed(v_x_1753_, v___x_1773_);
lean_inc(v___x_1774_);
if (v_isShared_1760_ == 0)
{
lean_ctor_set(v___x_1759_, 2, v___x_1774_);
v___x_1776_ = v___x_1759_;
goto v_reusejp_1775_;
}
else
{
lean_object* v_reuseFailAlloc_1779_; 
v_reuseFailAlloc_1779_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1779_, 0, v_key_1755_);
lean_ctor_set(v_reuseFailAlloc_1779_, 1, v_value_1756_);
lean_ctor_set(v_reuseFailAlloc_1779_, 2, v___x_1774_);
v___x_1776_ = v_reuseFailAlloc_1779_;
goto v_reusejp_1775_;
}
v_reusejp_1775_:
{
lean_object* v___x_1777_; 
v___x_1777_ = lean_array_uset(v_x_1753_, v___x_1773_, v___x_1776_);
v_x_1753_ = v___x_1777_;
v_x_1754_ = v_tail_1757_;
goto _start;
}
}
}
else
{
return v_x_1753_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5_spec__8___redArg(lean_object* v_i_1781_, lean_object* v_source_1782_, lean_object* v_target_1783_){
_start:
{
lean_object* v___x_1784_; uint8_t v___x_1785_; 
v___x_1784_ = lean_array_get_size(v_source_1782_);
v___x_1785_ = lean_nat_dec_lt(v_i_1781_, v___x_1784_);
if (v___x_1785_ == 0)
{
lean_dec_ref(v_source_1782_);
lean_dec(v_i_1781_);
return v_target_1783_;
}
else
{
lean_object* v_xs_1786_; lean_object* v_es_1787_; lean_object* v___x_1788_; lean_object* v_source_1789_; lean_object* v_target_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; 
v_xs_1786_ = lean_ensure_exclusive_array(v_source_1782_);
v_es_1787_ = lean_array_fget_borrowed(v_xs_1786_, v_i_1781_);
v___x_1788_ = lean_box(0);
v_source_1789_ = lean_array_fset_exclusive_no_dec(v_xs_1786_, v_i_1781_, v___x_1788_);
v_target_1790_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5_spec__8_spec__11___redArg(v_target_1783_, v_es_1787_);
v___x_1791_ = lean_unsigned_to_nat(1u);
v___x_1792_ = lean_nat_add(v_i_1781_, v___x_1791_);
lean_dec(v_i_1781_);
v_i_1781_ = v___x_1792_;
v_source_1782_ = v_source_1789_;
v_target_1783_ = v_target_1790_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5___redArg(lean_object* v_data_1794_){
_start:
{
lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v_nbuckets_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; 
v___x_1795_ = lean_array_get_size(v_data_1794_);
v___x_1796_ = lean_unsigned_to_nat(2u);
v_nbuckets_1797_ = lean_nat_mul(v___x_1795_, v___x_1796_);
v___x_1798_ = lean_unsigned_to_nat(0u);
v___x_1799_ = lean_box(0);
v___x_1800_ = lean_mk_array(v_nbuckets_1797_, v___x_1799_);
v___x_1801_ = lean_array_propagate_mark(v_data_1794_, v___x_1800_);
v___x_1802_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5_spec__8___redArg(v___x_1798_, v_data_1794_, v___x_1801_);
return v___x_1802_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__4___redArg(lean_object* v_a_1803_, lean_object* v_x_1804_){
_start:
{
if (!lean_is_scalar(v_x_1804_))
{
lean_object* v_key_1806_; lean_object* v_tail_1807_; uint8_t v___x_1808_; 
v_key_1806_ = lean_ctor_get(v_x_1804_, 0);
v_tail_1807_ = lean_ctor_get(v_x_1804_, 2);
v___x_1808_ = lean_expr_eqv(v_key_1806_, v_a_1803_);
if (v___x_1808_ == 0)
{
v_x_1804_ = v_tail_1807_;
goto _start;
}
else
{
return v___x_1808_;
}
}
else
{
uint8_t v___x_1805_; 
v___x_1805_ = 0;
return v___x_1805_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__4___redArg___boxed(lean_object* v_a_1810_, lean_object* v_x_1811_){
_start:
{
uint8_t v_res_1812_; lean_object* v_r_1813_; 
v_res_1812_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__4___redArg(v_a_1810_, v_x_1811_);
lean_dec(v_x_1811_);
lean_dec_ref(v_a_1810_);
v_r_1813_ = lean_box(v_res_1812_);
return v_r_1813_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__6___redArg(lean_object* v_a_1814_, lean_object* v_b_1815_, lean_object* v_x_1816_){
_start:
{
if (!lean_is_scalar(v_x_1816_))
{
lean_object* v_key_1817_; lean_object* v_value_1818_; lean_object* v_tail_1819_; lean_object* v___x_1821_; uint8_t v_isShared_1822_; uint8_t v_isSharedCheck_1831_; 
v_key_1817_ = lean_ctor_get(v_x_1816_, 0);
v_value_1818_ = lean_ctor_get(v_x_1816_, 1);
v_tail_1819_ = lean_ctor_get(v_x_1816_, 2);
v_isSharedCheck_1831_ = !lean_is_exclusive(v_x_1816_);
if (v_isSharedCheck_1831_ == 0)
{
v___x_1821_ = v_x_1816_;
v_isShared_1822_ = v_isSharedCheck_1831_;
goto v_resetjp_1820_;
}
else
{
lean_inc(v_tail_1819_);
lean_inc(v_value_1818_);
lean_inc(v_key_1817_);
lean_dec(v_x_1816_);
v___x_1821_ = lean_box(0);
v_isShared_1822_ = v_isSharedCheck_1831_;
goto v_resetjp_1820_;
}
v_resetjp_1820_:
{
uint8_t v___x_1823_; 
v___x_1823_ = lean_expr_eqv(v_key_1817_, v_a_1814_);
if (v___x_1823_ == 0)
{
lean_object* v___x_1824_; lean_object* v___x_1826_; 
v___x_1824_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__6___redArg(v_a_1814_, v_b_1815_, v_tail_1819_);
if (v_isShared_1822_ == 0)
{
lean_ctor_set(v___x_1821_, 2, v___x_1824_);
v___x_1826_ = v___x_1821_;
goto v_reusejp_1825_;
}
else
{
lean_object* v_reuseFailAlloc_1827_; 
v_reuseFailAlloc_1827_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1827_, 0, v_key_1817_);
lean_ctor_set(v_reuseFailAlloc_1827_, 1, v_value_1818_);
lean_ctor_set(v_reuseFailAlloc_1827_, 2, v___x_1824_);
v___x_1826_ = v_reuseFailAlloc_1827_;
goto v_reusejp_1825_;
}
v_reusejp_1825_:
{
return v___x_1826_;
}
}
else
{
lean_object* v___x_1829_; 
lean_dec(v_value_1818_);
lean_dec(v_key_1817_);
if (v_isShared_1822_ == 0)
{
lean_ctor_set(v___x_1821_, 1, v_b_1815_);
lean_ctor_set(v___x_1821_, 0, v_a_1814_);
v___x_1829_ = v___x_1821_;
goto v_reusejp_1828_;
}
else
{
lean_object* v_reuseFailAlloc_1830_; 
v_reuseFailAlloc_1830_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1830_, 0, v_a_1814_);
lean_ctor_set(v_reuseFailAlloc_1830_, 1, v_b_1815_);
lean_ctor_set(v_reuseFailAlloc_1830_, 2, v_tail_1819_);
v___x_1829_ = v_reuseFailAlloc_1830_;
goto v_reusejp_1828_;
}
v_reusejp_1828_:
{
return v___x_1829_;
}
}
}
}
else
{
lean_dec(v_b_1815_);
lean_dec_ref(v_a_1814_);
return v_x_1816_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1___redArg(lean_object* v_m_1832_, lean_object* v_a_1833_, lean_object* v_b_1834_){
_start:
{
lean_object* v_size_1835_; lean_object* v_buckets_1836_; lean_object* v___x_1838_; uint8_t v_isShared_1839_; uint8_t v_isSharedCheck_1879_; 
v_size_1835_ = lean_ctor_get(v_m_1832_, 0);
v_buckets_1836_ = lean_ctor_get(v_m_1832_, 1);
v_isSharedCheck_1879_ = !lean_is_exclusive(v_m_1832_);
if (v_isSharedCheck_1879_ == 0)
{
v___x_1838_ = v_m_1832_;
v_isShared_1839_ = v_isSharedCheck_1879_;
goto v_resetjp_1837_;
}
else
{
lean_inc(v_buckets_1836_);
lean_inc(v_size_1835_);
lean_dec(v_m_1832_);
v___x_1838_ = lean_box(0);
v_isShared_1839_ = v_isSharedCheck_1879_;
goto v_resetjp_1837_;
}
v_resetjp_1837_:
{
lean_object* v___x_1840_; uint64_t v___x_1841_; uint64_t v___x_1842_; uint64_t v___x_1843_; uint64_t v_fold_1844_; uint64_t v___x_1845_; uint64_t v___x_1846_; uint64_t v___x_1847_; size_t v___x_1848_; size_t v___x_1849_; size_t v___x_1850_; size_t v___x_1851_; size_t v___x_1852_; lean_object* v_bkt_1853_; uint8_t v___x_1854_; 
v___x_1840_ = lean_array_get_size(v_buckets_1836_);
v___x_1841_ = l_Lean_Expr_hash(v_a_1833_);
v___x_1842_ = 32ULL;
v___x_1843_ = lean_uint64_shift_right(v___x_1841_, v___x_1842_);
v_fold_1844_ = lean_uint64_xor(v___x_1841_, v___x_1843_);
v___x_1845_ = 16ULL;
v___x_1846_ = lean_uint64_shift_right(v_fold_1844_, v___x_1845_);
v___x_1847_ = lean_uint64_xor(v_fold_1844_, v___x_1846_);
v___x_1848_ = lean_uint64_to_usize(v___x_1847_);
v___x_1849_ = lean_usize_of_nat(v___x_1840_);
v___x_1850_ = ((size_t)1ULL);
v___x_1851_ = lean_usize_sub(v___x_1849_, v___x_1850_);
v___x_1852_ = lean_usize_land(v___x_1848_, v___x_1851_);
v_bkt_1853_ = lean_array_uget_borrowed(v_buckets_1836_, v___x_1852_);
v___x_1854_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__4___redArg(v_a_1833_, v_bkt_1853_);
if (v___x_1854_ == 0)
{
lean_object* v___x_1855_; lean_object* v_size_x27_1856_; lean_object* v___x_1857_; lean_object* v_buckets_x27_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; uint8_t v___x_1864_; 
v___x_1855_ = lean_unsigned_to_nat(1u);
v_size_x27_1856_ = lean_nat_add(v_size_1835_, v___x_1855_);
lean_dec(v_size_1835_);
lean_inc(v_bkt_1853_);
v___x_1857_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1857_, 0, v_a_1833_);
lean_ctor_set(v___x_1857_, 1, v_b_1834_);
lean_ctor_set(v___x_1857_, 2, v_bkt_1853_);
v_buckets_x27_1858_ = lean_array_uset(v_buckets_1836_, v___x_1852_, v___x_1857_);
v___x_1859_ = lean_unsigned_to_nat(4u);
v___x_1860_ = lean_nat_mul(v_size_x27_1856_, v___x_1859_);
v___x_1861_ = lean_unsigned_to_nat(3u);
v___x_1862_ = lean_nat_div(v___x_1860_, v___x_1861_);
lean_dec(v___x_1860_);
v___x_1863_ = lean_array_get_size(v_buckets_x27_1858_);
v___x_1864_ = lean_nat_dec_le(v___x_1862_, v___x_1863_);
lean_dec(v___x_1862_);
if (v___x_1864_ == 0)
{
lean_object* v_val_1865_; lean_object* v___x_1867_; 
v_val_1865_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5___redArg(v_buckets_x27_1858_);
if (v_isShared_1839_ == 0)
{
lean_ctor_set(v___x_1838_, 1, v_val_1865_);
lean_ctor_set(v___x_1838_, 0, v_size_x27_1856_);
v___x_1867_ = v___x_1838_;
goto v_reusejp_1866_;
}
else
{
lean_object* v_reuseFailAlloc_1868_; 
v_reuseFailAlloc_1868_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1868_, 0, v_size_x27_1856_);
lean_ctor_set(v_reuseFailAlloc_1868_, 1, v_val_1865_);
v___x_1867_ = v_reuseFailAlloc_1868_;
goto v_reusejp_1866_;
}
v_reusejp_1866_:
{
return v___x_1867_;
}
}
else
{
lean_object* v___x_1870_; 
if (v_isShared_1839_ == 0)
{
lean_ctor_set(v___x_1838_, 1, v_buckets_x27_1858_);
lean_ctor_set(v___x_1838_, 0, v_size_x27_1856_);
v___x_1870_ = v___x_1838_;
goto v_reusejp_1869_;
}
else
{
lean_object* v_reuseFailAlloc_1871_; 
v_reuseFailAlloc_1871_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1871_, 0, v_size_x27_1856_);
lean_ctor_set(v_reuseFailAlloc_1871_, 1, v_buckets_x27_1858_);
v___x_1870_ = v_reuseFailAlloc_1871_;
goto v_reusejp_1869_;
}
v_reusejp_1869_:
{
return v___x_1870_;
}
}
}
else
{
lean_object* v___x_1872_; lean_object* v_buckets_x27_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1877_; 
lean_inc(v_bkt_1853_);
v___x_1872_ = lean_box(0);
v_buckets_x27_1873_ = lean_array_uset(v_buckets_1836_, v___x_1852_, v___x_1872_);
v___x_1874_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__6___redArg(v_a_1833_, v_b_1834_, v_bkt_1853_);
v___x_1875_ = lean_array_uset(v_buckets_x27_1873_, v___x_1852_, v___x_1874_);
if (v_isShared_1839_ == 0)
{
lean_ctor_set(v___x_1838_, 1, v___x_1875_);
v___x_1877_ = v___x_1838_;
goto v_reusejp_1876_;
}
else
{
lean_object* v_reuseFailAlloc_1878_; 
v_reuseFailAlloc_1878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1878_, 0, v_size_1835_);
lean_ctor_set(v_reuseFailAlloc_1878_, 1, v___x_1875_);
v___x_1877_ = v_reuseFailAlloc_1878_;
goto v_reusejp_1876_;
}
v_reusejp_1876_:
{
return v___x_1877_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__2___redArg(lean_object* v_a_1880_, lean_object* v_b_1881_, lean_object* v_x_1882_){
_start:
{
if (!lean_is_scalar(v_x_1882_))
{
lean_object* v_key_1883_; lean_object* v_value_1884_; lean_object* v_tail_1885_; lean_object* v___x_1887_; uint8_t v_isShared_1888_; uint8_t v_isSharedCheck_1897_; 
v_key_1883_ = lean_ctor_get(v_x_1882_, 0);
v_value_1884_ = lean_ctor_get(v_x_1882_, 1);
v_tail_1885_ = lean_ctor_get(v_x_1882_, 2);
v_isSharedCheck_1897_ = !lean_is_exclusive(v_x_1882_);
if (v_isSharedCheck_1897_ == 0)
{
v___x_1887_ = v_x_1882_;
v_isShared_1888_ = v_isSharedCheck_1897_;
goto v_resetjp_1886_;
}
else
{
lean_inc(v_tail_1885_);
lean_inc(v_value_1884_);
lean_inc(v_key_1883_);
lean_dec(v_x_1882_);
v___x_1887_ = lean_box(0);
v_isShared_1888_ = v_isSharedCheck_1897_;
goto v_resetjp_1886_;
}
v_resetjp_1886_:
{
uint8_t v___x_1889_; 
v___x_1889_ = lean_nat_dec_eq(v_key_1883_, v_a_1880_);
if (v___x_1889_ == 0)
{
lean_object* v___x_1890_; lean_object* v___x_1892_; 
v___x_1890_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__2___redArg(v_a_1880_, v_b_1881_, v_tail_1885_);
if (v_isShared_1888_ == 0)
{
lean_ctor_set(v___x_1887_, 2, v___x_1890_);
v___x_1892_ = v___x_1887_;
goto v_reusejp_1891_;
}
else
{
lean_object* v_reuseFailAlloc_1893_; 
v_reuseFailAlloc_1893_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1893_, 0, v_key_1883_);
lean_ctor_set(v_reuseFailAlloc_1893_, 1, v_value_1884_);
lean_ctor_set(v_reuseFailAlloc_1893_, 2, v___x_1890_);
v___x_1892_ = v_reuseFailAlloc_1893_;
goto v_reusejp_1891_;
}
v_reusejp_1891_:
{
return v___x_1892_;
}
}
else
{
lean_object* v___x_1895_; 
lean_dec(v_value_1884_);
lean_dec(v_key_1883_);
if (v_isShared_1888_ == 0)
{
lean_ctor_set(v___x_1887_, 1, v_b_1881_);
lean_ctor_set(v___x_1887_, 0, v_a_1880_);
v___x_1895_ = v___x_1887_;
goto v_reusejp_1894_;
}
else
{
lean_object* v_reuseFailAlloc_1896_; 
v_reuseFailAlloc_1896_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1896_, 0, v_a_1880_);
lean_ctor_set(v_reuseFailAlloc_1896_, 1, v_b_1881_);
lean_ctor_set(v_reuseFailAlloc_1896_, 2, v_tail_1885_);
v___x_1895_ = v_reuseFailAlloc_1896_;
goto v_reusejp_1894_;
}
v_reusejp_1894_:
{
return v___x_1895_;
}
}
}
}
else
{
lean_dec(v_b_1881_);
lean_dec(v_a_1880_);
return v_x_1882_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__0___redArg(lean_object* v_a_1898_, lean_object* v_x_1899_){
_start:
{
if (!lean_is_scalar(v_x_1899_))
{
lean_object* v_key_1901_; lean_object* v_tail_1902_; uint8_t v___x_1903_; 
v_key_1901_ = lean_ctor_get(v_x_1899_, 0);
v_tail_1902_ = lean_ctor_get(v_x_1899_, 2);
v___x_1903_ = lean_nat_dec_eq(v_key_1901_, v_a_1898_);
if (v___x_1903_ == 0)
{
v_x_1899_ = v_tail_1902_;
goto _start;
}
else
{
return v___x_1903_;
}
}
else
{
uint8_t v___x_1900_; 
v___x_1900_ = 0;
return v___x_1900_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__0___redArg___boxed(lean_object* v_a_1905_, lean_object* v_x_1906_){
_start:
{
uint8_t v_res_1907_; lean_object* v_r_1908_; 
v_res_1907_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__0___redArg(v_a_1905_, v_x_1906_);
lean_dec(v_x_1906_);
lean_dec(v_a_1905_);
v_r_1908_ = lean_box(v_res_1907_);
return v_r_1908_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1_spec__3_spec__6___redArg(lean_object* v_x_1909_, lean_object* v_x_1910_){
_start:
{
if (!lean_is_scalar(v_x_1910_))
{
lean_object* v_key_1911_; lean_object* v_value_1912_; lean_object* v_tail_1913_; lean_object* v___x_1915_; uint8_t v_isShared_1916_; uint8_t v_isSharedCheck_1936_; 
v_key_1911_ = lean_ctor_get(v_x_1910_, 0);
v_value_1912_ = lean_ctor_get(v_x_1910_, 1);
v_tail_1913_ = lean_ctor_get(v_x_1910_, 2);
v_isSharedCheck_1936_ = !lean_is_exclusive(v_x_1910_);
if (v_isSharedCheck_1936_ == 0)
{
v___x_1915_ = v_x_1910_;
v_isShared_1916_ = v_isSharedCheck_1936_;
goto v_resetjp_1914_;
}
else
{
lean_inc(v_tail_1913_);
lean_inc(v_value_1912_);
lean_inc(v_key_1911_);
lean_dec(v_x_1910_);
v___x_1915_ = lean_box(0);
v_isShared_1916_ = v_isSharedCheck_1936_;
goto v_resetjp_1914_;
}
v_resetjp_1914_:
{
lean_object* v___x_1917_; uint64_t v___x_1918_; uint64_t v___x_1919_; uint64_t v___x_1920_; uint64_t v_fold_1921_; uint64_t v___x_1922_; uint64_t v___x_1923_; uint64_t v___x_1924_; size_t v___x_1925_; size_t v___x_1926_; size_t v___x_1927_; size_t v___x_1928_; size_t v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1932_; 
v___x_1917_ = lean_array_get_size(v_x_1909_);
v___x_1918_ = lean_uint64_of_nat(v_key_1911_);
v___x_1919_ = 32ULL;
v___x_1920_ = lean_uint64_shift_right(v___x_1918_, v___x_1919_);
v_fold_1921_ = lean_uint64_xor(v___x_1918_, v___x_1920_);
v___x_1922_ = 16ULL;
v___x_1923_ = lean_uint64_shift_right(v_fold_1921_, v___x_1922_);
v___x_1924_ = lean_uint64_xor(v_fold_1921_, v___x_1923_);
v___x_1925_ = lean_uint64_to_usize(v___x_1924_);
v___x_1926_ = lean_usize_of_nat(v___x_1917_);
v___x_1927_ = ((size_t)1ULL);
v___x_1928_ = lean_usize_sub(v___x_1926_, v___x_1927_);
v___x_1929_ = lean_usize_land(v___x_1925_, v___x_1928_);
v___x_1930_ = lean_array_uget_borrowed(v_x_1909_, v___x_1929_);
lean_inc(v___x_1930_);
if (v_isShared_1916_ == 0)
{
lean_ctor_set(v___x_1915_, 2, v___x_1930_);
v___x_1932_ = v___x_1915_;
goto v_reusejp_1931_;
}
else
{
lean_object* v_reuseFailAlloc_1935_; 
v_reuseFailAlloc_1935_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1935_, 0, v_key_1911_);
lean_ctor_set(v_reuseFailAlloc_1935_, 1, v_value_1912_);
lean_ctor_set(v_reuseFailAlloc_1935_, 2, v___x_1930_);
v___x_1932_ = v_reuseFailAlloc_1935_;
goto v_reusejp_1931_;
}
v_reusejp_1931_:
{
lean_object* v___x_1933_; 
v___x_1933_ = lean_array_uset(v_x_1909_, v___x_1929_, v___x_1932_);
v_x_1909_ = v___x_1933_;
v_x_1910_ = v_tail_1913_;
goto _start;
}
}
}
else
{
return v_x_1909_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1_spec__3___redArg(lean_object* v_i_1937_, lean_object* v_source_1938_, lean_object* v_target_1939_){
_start:
{
lean_object* v___x_1940_; uint8_t v___x_1941_; 
v___x_1940_ = lean_array_get_size(v_source_1938_);
v___x_1941_ = lean_nat_dec_lt(v_i_1937_, v___x_1940_);
if (v___x_1941_ == 0)
{
lean_dec_ref(v_source_1938_);
lean_dec(v_i_1937_);
return v_target_1939_;
}
else
{
lean_object* v_xs_1942_; lean_object* v_es_1943_; lean_object* v___x_1944_; lean_object* v_source_1945_; lean_object* v_target_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; 
v_xs_1942_ = lean_ensure_exclusive_array(v_source_1938_);
v_es_1943_ = lean_array_fget_borrowed(v_xs_1942_, v_i_1937_);
v___x_1944_ = lean_box(0);
v_source_1945_ = lean_array_fset_exclusive_no_dec(v_xs_1942_, v_i_1937_, v___x_1944_);
v_target_1946_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1_spec__3_spec__6___redArg(v_target_1939_, v_es_1943_);
v___x_1947_ = lean_unsigned_to_nat(1u);
v___x_1948_ = lean_nat_add(v_i_1937_, v___x_1947_);
lean_dec(v_i_1937_);
v_i_1937_ = v___x_1948_;
v_source_1938_ = v_source_1945_;
v_target_1939_ = v_target_1946_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1___redArg(lean_object* v_data_1950_){
_start:
{
lean_object* v___x_1951_; lean_object* v___x_1952_; lean_object* v_nbuckets_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___x_1958_; 
v___x_1951_ = lean_array_get_size(v_data_1950_);
v___x_1952_ = lean_unsigned_to_nat(2u);
v_nbuckets_1953_ = lean_nat_mul(v___x_1951_, v___x_1952_);
v___x_1954_ = lean_unsigned_to_nat(0u);
v___x_1955_ = lean_box(0);
v___x_1956_ = lean_mk_array(v_nbuckets_1953_, v___x_1955_);
v___x_1957_ = lean_array_propagate_mark(v_data_1950_, v___x_1956_);
v___x_1958_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1_spec__3___redArg(v___x_1954_, v_data_1950_, v___x_1957_);
return v___x_1958_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0___redArg(lean_object* v_m_1959_, lean_object* v_a_1960_, lean_object* v_b_1961_){
_start:
{
lean_object* v_size_1962_; lean_object* v_buckets_1963_; lean_object* v___x_1965_; uint8_t v_isShared_1966_; uint8_t v_isSharedCheck_2006_; 
v_size_1962_ = lean_ctor_get(v_m_1959_, 0);
v_buckets_1963_ = lean_ctor_get(v_m_1959_, 1);
v_isSharedCheck_2006_ = !lean_is_exclusive(v_m_1959_);
if (v_isSharedCheck_2006_ == 0)
{
v___x_1965_ = v_m_1959_;
v_isShared_1966_ = v_isSharedCheck_2006_;
goto v_resetjp_1964_;
}
else
{
lean_inc(v_buckets_1963_);
lean_inc(v_size_1962_);
lean_dec(v_m_1959_);
v___x_1965_ = lean_box(0);
v_isShared_1966_ = v_isSharedCheck_2006_;
goto v_resetjp_1964_;
}
v_resetjp_1964_:
{
lean_object* v___x_1967_; uint64_t v___x_1968_; uint64_t v___x_1969_; uint64_t v___x_1970_; uint64_t v_fold_1971_; uint64_t v___x_1972_; uint64_t v___x_1973_; uint64_t v___x_1974_; size_t v___x_1975_; size_t v___x_1976_; size_t v___x_1977_; size_t v___x_1978_; size_t v___x_1979_; lean_object* v_bkt_1980_; uint8_t v___x_1981_; 
v___x_1967_ = lean_array_get_size(v_buckets_1963_);
v___x_1968_ = lean_uint64_of_nat(v_a_1960_);
v___x_1969_ = 32ULL;
v___x_1970_ = lean_uint64_shift_right(v___x_1968_, v___x_1969_);
v_fold_1971_ = lean_uint64_xor(v___x_1968_, v___x_1970_);
v___x_1972_ = 16ULL;
v___x_1973_ = lean_uint64_shift_right(v_fold_1971_, v___x_1972_);
v___x_1974_ = lean_uint64_xor(v_fold_1971_, v___x_1973_);
v___x_1975_ = lean_uint64_to_usize(v___x_1974_);
v___x_1976_ = lean_usize_of_nat(v___x_1967_);
v___x_1977_ = ((size_t)1ULL);
v___x_1978_ = lean_usize_sub(v___x_1976_, v___x_1977_);
v___x_1979_ = lean_usize_land(v___x_1975_, v___x_1978_);
v_bkt_1980_ = lean_array_uget_borrowed(v_buckets_1963_, v___x_1979_);
v___x_1981_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__0___redArg(v_a_1960_, v_bkt_1980_);
if (v___x_1981_ == 0)
{
lean_object* v___x_1982_; lean_object* v_size_x27_1983_; lean_object* v___x_1984_; lean_object* v_buckets_x27_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; uint8_t v___x_1991_; 
v___x_1982_ = lean_unsigned_to_nat(1u);
v_size_x27_1983_ = lean_nat_add(v_size_1962_, v___x_1982_);
lean_dec(v_size_1962_);
lean_inc(v_bkt_1980_);
v___x_1984_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1984_, 0, v_a_1960_);
lean_ctor_set(v___x_1984_, 1, v_b_1961_);
lean_ctor_set(v___x_1984_, 2, v_bkt_1980_);
v_buckets_x27_1985_ = lean_array_uset(v_buckets_1963_, v___x_1979_, v___x_1984_);
v___x_1986_ = lean_unsigned_to_nat(4u);
v___x_1987_ = lean_nat_mul(v_size_x27_1983_, v___x_1986_);
v___x_1988_ = lean_unsigned_to_nat(3u);
v___x_1989_ = lean_nat_div(v___x_1987_, v___x_1988_);
lean_dec(v___x_1987_);
v___x_1990_ = lean_array_get_size(v_buckets_x27_1985_);
v___x_1991_ = lean_nat_dec_le(v___x_1989_, v___x_1990_);
lean_dec(v___x_1989_);
if (v___x_1991_ == 0)
{
lean_object* v_val_1992_; lean_object* v___x_1994_; 
v_val_1992_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1___redArg(v_buckets_x27_1985_);
if (v_isShared_1966_ == 0)
{
lean_ctor_set(v___x_1965_, 1, v_val_1992_);
lean_ctor_set(v___x_1965_, 0, v_size_x27_1983_);
v___x_1994_ = v___x_1965_;
goto v_reusejp_1993_;
}
else
{
lean_object* v_reuseFailAlloc_1995_; 
v_reuseFailAlloc_1995_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1995_, 0, v_size_x27_1983_);
lean_ctor_set(v_reuseFailAlloc_1995_, 1, v_val_1992_);
v___x_1994_ = v_reuseFailAlloc_1995_;
goto v_reusejp_1993_;
}
v_reusejp_1993_:
{
return v___x_1994_;
}
}
else
{
lean_object* v___x_1997_; 
if (v_isShared_1966_ == 0)
{
lean_ctor_set(v___x_1965_, 1, v_buckets_x27_1985_);
lean_ctor_set(v___x_1965_, 0, v_size_x27_1983_);
v___x_1997_ = v___x_1965_;
goto v_reusejp_1996_;
}
else
{
lean_object* v_reuseFailAlloc_1998_; 
v_reuseFailAlloc_1998_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1998_, 0, v_size_x27_1983_);
lean_ctor_set(v_reuseFailAlloc_1998_, 1, v_buckets_x27_1985_);
v___x_1997_ = v_reuseFailAlloc_1998_;
goto v_reusejp_1996_;
}
v_reusejp_1996_:
{
return v___x_1997_;
}
}
}
else
{
lean_object* v___x_1999_; lean_object* v_buckets_x27_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v___x_2004_; 
lean_inc(v_bkt_1980_);
v___x_1999_ = lean_box(0);
v_buckets_x27_2000_ = lean_array_uset(v_buckets_1963_, v___x_1979_, v___x_1999_);
v___x_2001_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__2___redArg(v_a_1960_, v_b_1961_, v_bkt_1980_);
v___x_2002_ = lean_array_uset(v_buckets_x27_2000_, v___x_1979_, v___x_2001_);
if (v_isShared_1966_ == 0)
{
lean_ctor_set(v___x_1965_, 1, v___x_2002_);
v___x_2004_ = v___x_1965_;
goto v_reusejp_2003_;
}
else
{
lean_object* v_reuseFailAlloc_2005_; 
v_reuseFailAlloc_2005_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2005_, 0, v_size_1962_);
lean_ctor_set(v_reuseFailAlloc_2005_, 1, v___x_2002_);
v___x_2004_ = v_reuseFailAlloc_2005_;
goto v_reusejp_2003_;
}
v_reusejp_2003_:
{
return v___x_2004_;
}
}
}
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___closed__3(void){
_start:
{
lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; 
v___x_2010_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___closed__2));
v___x_2011_ = lean_unsigned_to_nat(48u);
v___x_2012_ = lean_unsigned_to_nat(409u);
v___x_2013_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___closed__1));
v___x_2014_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___closed__0));
v___x_2015_ = l_mkPanicMessageWithDecl(v___x_2014_, v___x_2013_, v___x_2012_, v___x_2011_, v___x_2010_);
return v___x_2015_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3(lean_object* v_as_2016_, size_t v_sz_2017_, size_t v_i_2018_, lean_object* v_b_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_, lean_object* v___y_2023_, lean_object* v___y_2024_, lean_object* v___y_2025_, lean_object* v___y_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_){
_start:
{
lean_object* v_a_2033_; uint8_t v___x_2038_; 
v___x_2038_ = lean_usize_dec_lt(v_i_2018_, v_sz_2017_);
if (v___x_2038_ == 0)
{
uint8_t v_tag_2039_; 
v_tag_2039_ = 0;
struct lean_results_1 _res = {v_b_2019_, v_tag_2039_};
return _res;
}
else
{
lean_object* v_a_2040_; lean_object* v_snd_2041_; lean_object* v_fst_2042_; lean_object* v_snd_2043_; lean_object* v_fst_2044_; lean_object* v_snd_2045_; lean_object* v___x_2047_; uint8_t v_isShared_2048_; uint8_t v_isSharedCheck_2065_; 
v_a_2040_ = lean_array_uget_borrowed(v_as_2016_, v_i_2018_);
v_snd_2041_ = lean_ctor_get(v_a_2040_, 1);
v_fst_2042_ = lean_ctor_get(v_a_2040_, 0);
v_snd_2043_ = lean_ctor_get(v_snd_2041_, 1);
v_fst_2044_ = lean_ctor_get(v_b_2019_, 0);
v_snd_2045_ = lean_ctor_get(v_b_2019_, 1);
v_isSharedCheck_2065_ = !lean_is_exclusive(v_b_2019_);
if (v_isSharedCheck_2065_ == 0)
{
v___x_2047_ = v_b_2019_;
v_isShared_2048_ = v_isSharedCheck_2065_;
goto v_resetjp_2046_;
}
else
{
lean_inc(v_snd_2045_);
lean_inc(v_fst_2044_);
lean_dec(v_b_2019_);
v___x_2047_ = lean_box(0);
v_isShared_2048_ = v_isSharedCheck_2065_;
goto v_resetjp_2046_;
}
v_resetjp_2046_:
{
lean_object* v___y_2049_; uint8_t v___y_2050_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_ReifyM_getAtomNumber___redArg(v_fst_2042_, v___y_2021_);
v___y_2049_ = _res.v0;
v___y_2050_ = _res.v1;
}
if (v___y_2050_ == 0)
{
if (lean_obj_tag(v___y_2049_) == 1)
{
lean_object* v_val_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; lean_object* v___x_2055_; 
v_val_2051_ = lean_ctor_get(v___y_2049_, 0);
lean_inc(v_val_2051_);
lean_dec_ref_known(v___y_2049_, 1);
lean_inc_n(v_snd_2043_, 2);
v___x_2052_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0___redArg(v_snd_2045_, v_val_2051_, v_snd_2043_);
lean_inc(v_fst_2042_);
v___x_2053_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1___redArg(v_fst_2044_, v_fst_2042_, v_snd_2043_);
if (v_isShared_2048_ == 0)
{
lean_ctor_set(v___x_2047_, 1, v___x_2052_);
lean_ctor_set(v___x_2047_, 0, v___x_2053_);
v___x_2055_ = v___x_2047_;
goto v_reusejp_2054_;
}
else
{
lean_object* v_reuseFailAlloc_2056_; 
v_reuseFailAlloc_2056_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2056_, 0, v___x_2053_);
lean_ctor_set(v_reuseFailAlloc_2056_, 1, v___x_2052_);
v___x_2055_ = v_reuseFailAlloc_2056_;
goto v_reusejp_2054_;
}
v_reusejp_2054_:
{
v_a_2033_ = v___x_2055_;
goto v___jp_2032_;
}
}
else
{
lean_object* v___x_2057_; lean_object* v___y_2058_; uint8_t v___y_2059_; 
lean_dec(v___y_2049_);
v___x_2057_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___closed__3);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2(v___x_2057_, v___y_2020_, v___y_2021_, v___y_2022_, v___y_2023_, v___y_2024_, v___y_2025_, v___y_2026_, v___y_2027_, v___y_2028_, v___y_2029_, v___y_2030_);
v___y_2058_ = _res.v0;
v___y_2059_ = _res.v1;
}
if (v___y_2059_ == 0)
{
lean_object* v___x_2061_; 
lean_dec(v___y_2058_);
if (v_isShared_2048_ == 0)
{
v___x_2061_ = v___x_2047_;
goto v_reusejp_2060_;
}
else
{
lean_object* v_reuseFailAlloc_2062_; 
v_reuseFailAlloc_2062_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2062_, 0, v_fst_2044_);
lean_ctor_set(v_reuseFailAlloc_2062_, 1, v_snd_2045_);
v___x_2061_ = v_reuseFailAlloc_2062_;
goto v_reusejp_2060_;
}
v_reusejp_2060_:
{
v_a_2033_ = v___x_2061_;
goto v___jp_2032_;
}
}
else
{
uint8_t v_tag_2063_; 
lean_del_object(v___x_2047_);
lean_dec(v_snd_2045_);
lean_dec(v_fst_2044_);
v_tag_2063_ = 1;
struct lean_results_1 _res = {v___y_2058_, v_tag_2063_};
return _res;
}
}
}
else
{
uint8_t v_tag_2064_; 
lean_del_object(v___x_2047_);
lean_dec(v_snd_2045_);
lean_dec(v_fst_2044_);
v_tag_2064_ = 1;
struct lean_results_1 _res = {v___y_2049_, v_tag_2064_};
return _res;
}
}
}
v___jp_2032_:
{
size_t v___x_2034_; size_t v___x_2035_; 
v___x_2034_ = ((size_t)1ULL);
v___x_2035_ = lean_usize_add(v_i_2018_, v___x_2034_);
v_i_2018_ = v___x_2035_;
v_b_2019_ = v_a_2033_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___boxed(lean_object* v_as_2066_, lean_object* v_sz_2067_, lean_object* v_i_2068_, lean_object* v_b_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_, lean_object* v___y_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_){
_start:
{
size_t v_sz_boxed_2082_; size_t v_i_boxed_2083_; lean_object* v_res_2084_; 
v_sz_boxed_2082_ = lean_unbox_usize(v_sz_2067_);
lean_dec(v_sz_2067_);
v_i_boxed_2083_ = lean_unbox_usize(v_i_2068_);
lean_dec(v_i_2068_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3(v_as_2066_, v_sz_boxed_2082_, v_i_boxed_2083_, v_b_2069_, v___y_2070_, v___y_2071_, v___y_2072_, v___y_2073_, v___y_2074_, v___y_2075_, v___y_2076_, v___y_2077_, v___y_2078_, v___y_2079_, v___y_2080_);
v_res_2084_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2084_, 0, _res.v0);
}
lean_dec(v___y_2080_);
lean_dec_ref(v___y_2079_);
lean_dec(v___y_2078_);
lean_dec_ref(v___y_2077_);
lean_dec(v___y_2076_);
lean_dec_ref(v___y_2075_);
lean_dec(v___y_2074_);
lean_dec_ref(v___y_2073_);
lean_dec(v___y_2072_);
lean_dec(v___y_2071_);
lean_dec_ref(v___y_2070_);
lean_dec_ref(v_as_2066_);
return v_res_2084_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray(lean_object* v_arr_2085_, lean_object* v_a_2086_, lean_object* v_a_2087_, lean_object* v_a_2088_, lean_object* v_a_2089_, lean_object* v_a_2090_, lean_object* v_a_2091_, lean_object* v_a_2092_, lean_object* v_a_2093_, lean_object* v_a_2094_, lean_object* v_a_2095_, lean_object* v_a_2096_){
_start:
{
lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v_exprCex_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v_atomCex_2108_; lean_object* v___x_2109_; size_t v_sz_2110_; size_t v___x_2111_; lean_object* v___y_2112_; uint8_t v___y_2113_; 
v___x_2098_ = lean_unsigned_to_nat(0u);
v___x_2099_ = lean_box(0);
v_exprCex_2100_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default___closed__1);
v___x_2101_ = lean_array_get_size(v_arr_2085_);
v___x_2102_ = lean_unsigned_to_nat(4u);
v___x_2103_ = lean_nat_mul(v___x_2101_, v___x_2102_);
v___x_2104_ = lean_unsigned_to_nat(3u);
v___x_2105_ = lean_nat_div(v___x_2103_, v___x_2104_);
lean_dec(v___x_2103_);
v___x_2106_ = l_Nat_nextPowerOfTwo(v___x_2105_);
lean_dec(v___x_2105_);
v___x_2107_ = lean_mk_array(v___x_2106_, v___x_2099_);
v_atomCex_2108_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_atomCex_2108_, 0, v___x_2098_);
lean_ctor_set(v_atomCex_2108_, 1, v___x_2107_);
v___x_2109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2109_, 0, v_exprCex_2100_);
lean_ctor_set(v___x_2109_, 1, v_atomCex_2108_);
v_sz_2110_ = lean_array_size(v_arr_2085_);
v___x_2111_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3(v_arr_2085_, v_sz_2110_, v___x_2111_, v___x_2109_, v_a_2086_, v_a_2087_, v_a_2088_, v_a_2089_, v_a_2090_, v_a_2091_, v_a_2092_, v_a_2093_, v_a_2094_, v_a_2095_, v_a_2096_);
v___y_2112_ = _res.v0;
v___y_2113_ = _res.v1;
}
if (v___y_2113_ == 0)
{
lean_object* v_fst_2114_; lean_object* v_snd_2115_; lean_object* v___x_2117_; uint8_t v_isShared_2118_; uint8_t v_isSharedCheck_2123_; 
v_fst_2114_ = lean_ctor_get(v___y_2112_, 0);
v_snd_2115_ = lean_ctor_get(v___y_2112_, 1);
v_isSharedCheck_2123_ = !lean_is_exclusive(v___y_2112_);
if (v_isSharedCheck_2123_ == 0)
{
v___x_2117_ = v___y_2112_;
v_isShared_2118_ = v_isSharedCheck_2123_;
goto v_resetjp_2116_;
}
else
{
lean_inc(v_snd_2115_);
lean_inc(v_fst_2114_);
lean_dec(v___y_2112_);
v___x_2117_ = lean_box(0);
v_isShared_2118_ = v_isSharedCheck_2123_;
goto v_resetjp_2116_;
}
v_resetjp_2116_:
{
lean_object* v___x_2120_; 
if (v_isShared_2118_ == 0)
{
v___x_2120_ = v___x_2117_;
goto v_reusejp_2119_;
}
else
{
lean_object* v_reuseFailAlloc_2122_; 
v_reuseFailAlloc_2122_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2122_, 0, v_fst_2114_);
lean_ctor_set(v_reuseFailAlloc_2122_, 1, v_snd_2115_);
v___x_2120_ = v_reuseFailAlloc_2122_;
goto v_reusejp_2119_;
}
v_reusejp_2119_:
{
uint8_t v_tag_2121_; 
v_tag_2121_ = 0;
struct lean_results_1 _res = {v___x_2120_, v_tag_2121_};
return _res;
}
}
}
else
{
uint8_t v_tag_2124_; 
v_tag_2124_ = 1;
struct lean_results_1 _res = {v___y_2112_, v_tag_2124_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray___boxed(lean_object* v_arr_2125_, lean_object* v_a_2126_, lean_object* v_a_2127_, lean_object* v_a_2128_, lean_object* v_a_2129_, lean_object* v_a_2130_, lean_object* v_a_2131_, lean_object* v_a_2132_, lean_object* v_a_2133_, lean_object* v_a_2134_, lean_object* v_a_2135_, lean_object* v_a_2136_, lean_object* v_a_2137_){
_start:
{
lean_object* v_res_2138_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray(v_arr_2125_, v_a_2126_, v_a_2127_, v_a_2128_, v_a_2129_, v_a_2130_, v_a_2131_, v_a_2132_, v_a_2133_, v_a_2134_, v_a_2135_, v_a_2136_);
v_res_2138_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2138_, 0, _res.v0);
}
lean_dec(v_a_2136_);
lean_dec_ref(v_a_2135_);
lean_dec(v_a_2134_);
lean_dec_ref(v_a_2133_);
lean_dec(v_a_2132_);
lean_dec_ref(v_a_2131_);
lean_dec(v_a_2130_);
lean_dec_ref(v_a_2129_);
lean_dec(v_a_2128_);
lean_dec(v_a_2127_);
lean_dec_ref(v_a_2126_);
lean_dec_ref(v_arr_2125_);
return v_res_2138_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0(lean_object* v_00_u03b2_2139_, lean_object* v_m_2140_, lean_object* v_a_2141_, lean_object* v_b_2142_){
_start:
{
lean_object* v___x_2143_; 
v___x_2143_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0___redArg(v_m_2140_, v_a_2141_, v_b_2142_);
return v___x_2143_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1(lean_object* v_00_u03b2_2144_, lean_object* v_m_2145_, lean_object* v_a_2146_, lean_object* v_b_2147_){
_start:
{
lean_object* v___x_2148_; 
v___x_2148_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1___redArg(v_m_2145_, v_a_2146_, v_b_2147_);
return v___x_2148_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__0(lean_object* v_00_u03b2_2149_, lean_object* v_a_2150_, lean_object* v_x_2151_){
_start:
{
uint8_t v___x_2152_; 
v___x_2152_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__0___redArg(v_a_2150_, v_x_2151_);
return v___x_2152_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2153_, lean_object* v_a_2154_, lean_object* v_x_2155_){
_start:
{
uint8_t v_res_2156_; lean_object* v_r_2157_; 
v_res_2156_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__0(v_00_u03b2_2153_, v_a_2154_, v_x_2155_);
lean_dec(v_x_2155_);
lean_dec(v_a_2154_);
v_r_2157_ = lean_box(v_res_2156_);
return v_r_2157_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1(lean_object* v_00_u03b2_2158_, lean_object* v_data_2159_){
_start:
{
lean_object* v___x_2160_; 
v___x_2160_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1___redArg(v_data_2159_);
return v___x_2160_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__2(lean_object* v_00_u03b2_2161_, lean_object* v_a_2162_, lean_object* v_b_2163_, lean_object* v_x_2164_){
_start:
{
lean_object* v___x_2165_; 
v___x_2165_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__2___redArg(v_a_2162_, v_b_2163_, v_x_2164_);
return v___x_2165_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__4(lean_object* v_00_u03b2_2166_, lean_object* v_a_2167_, lean_object* v_x_2168_){
_start:
{
uint8_t v___x_2169_; 
v___x_2169_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__4___redArg(v_a_2167_, v_x_2168_);
return v___x_2169_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__4___boxed(lean_object* v_00_u03b2_2170_, lean_object* v_a_2171_, lean_object* v_x_2172_){
_start:
{
uint8_t v_res_2173_; lean_object* v_r_2174_; 
v_res_2173_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__4(v_00_u03b2_2170_, v_a_2171_, v_x_2172_);
lean_dec(v_x_2172_);
lean_dec_ref(v_a_2171_);
v_r_2174_ = lean_box(v_res_2173_);
return v_r_2174_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5(lean_object* v_00_u03b2_2175_, lean_object* v_data_2176_){
_start:
{
lean_object* v___x_2177_; 
v___x_2177_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5___redArg(v_data_2176_);
return v___x_2177_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__6(lean_object* v_00_u03b2_2178_, lean_object* v_a_2179_, lean_object* v_b_2180_, lean_object* v_x_2181_){
_start:
{
lean_object* v___x_2182_; 
v___x_2182_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__6___redArg(v_a_2179_, v_b_2180_, v_x_2181_);
return v___x_2182_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_2183_, lean_object* v_i_2184_, lean_object* v_source_2185_, lean_object* v_target_2186_){
_start:
{
lean_object* v___x_2187_; 
v___x_2187_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1_spec__3___redArg(v_i_2184_, v_source_2185_, v_target_2186_);
return v___x_2187_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5_spec__8(lean_object* v_00_u03b2_2188_, lean_object* v_i_2189_, lean_object* v_source_2190_, lean_object* v_target_2191_){
_start:
{
lean_object* v___x_2192_; 
v___x_2192_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5_spec__8___redArg(v_i_2189_, v_source_2190_, v_target_2191_);
return v___x_2192_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1_spec__3_spec__6(lean_object* v_00_u03b2_2193_, lean_object* v_x_2194_, lean_object* v_x_2195_){
_start:
{
lean_object* v___x_2196_; 
v___x_2196_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1_spec__3_spec__6___redArg(v_x_2194_, v_x_2195_);
return v___x_2196_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5_spec__8_spec__11(lean_object* v_00_u03b2_2197_, lean_object* v_x_2198_, lean_object* v_x_2199_){
_start:
{
lean_object* v___x_2200_; 
v___x_2200_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5_spec__8_spec__11___redArg(v_x_2198_, v_x_2199_);
return v___x_2200_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarCert_ofLratCert(lean_object* v_cert_2205_){
_start:
{
lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; 
v___x_2206_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___redArg___closed__0));
v___x_2207_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2207_, 0, v_cert_2205_);
v___x_2208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2208_, 0, v___x_2206_);
lean_ctor_set(v___x_2208_, 1, v___x_2207_);
return v___x_2208_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_createCert___redArg(lean_object* v_cert_2209_, lean_object* v_a_2210_){
_start:
{
lean_object* v___x_2212_; lean_object* v_usedHyps_2213_; lean_object* v___x_2214_; uint8_t v_tag_2215_; 
v___x_2212_ = lean_st_ref_get(v_a_2210_);
v_usedHyps_2213_ = lean_ctor_get(v___x_2212_, 2);
lean_inc_ref(v_usedHyps_2213_);
lean_dec(v___x_2212_);
v___x_2214_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2214_, 0, v_usedHyps_2213_);
lean_ctor_set(v___x_2214_, 1, v_cert_2209_);
v_tag_2215_ = 0;
struct lean_results_1 _res = {v___x_2214_, v_tag_2215_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_createCert___redArg___boxed(lean_object* v_cert_2216_, lean_object* v_a_2217_, lean_object* v_a_2218_){
_start:
{
lean_object* v_res_2219_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_createCert___redArg(v_cert_2216_, v_a_2217_);
v_res_2219_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2219_, 0, _res.v0);
}
lean_dec(v_a_2217_);
return v_res_2219_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_createCert(lean_object* v_cert_2220_, lean_object* v_a_2221_, lean_object* v_a_2222_, lean_object* v_a_2223_, lean_object* v_a_2224_, lean_object* v_a_2225_, lean_object* v_a_2226_, lean_object* v_a_2227_, lean_object* v_a_2228_, lean_object* v_a_2229_, lean_object* v_a_2230_, lean_object* v_a_2231_, lean_object* v_a_2232_, lean_object* v_a_2233_, lean_object* v_a_2234_){
_start:
{
return l_Lean_Meta_Tactic_BVDecide_CegarM_createCert___redArg(v_cert_2220_, v_a_2222_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_createCert___boxed(lean_object* v_cert_2238_, lean_object* v_a_2239_, lean_object* v_a_2240_, lean_object* v_a_2241_, lean_object* v_a_2242_, lean_object* v_a_2243_, lean_object* v_a_2244_, lean_object* v_a_2245_, lean_object* v_a_2246_, lean_object* v_a_2247_, lean_object* v_a_2248_, lean_object* v_a_2249_, lean_object* v_a_2250_, lean_object* v_a_2251_, lean_object* v_a_2252_, lean_object* v_a_2253_){
_start:
{
lean_object* v_res_2254_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_createCert(v_cert_2238_, v_a_2239_, v_a_2240_, v_a_2241_, v_a_2242_, v_a_2243_, v_a_2244_, v_a_2245_, v_a_2246_, v_a_2247_, v_a_2248_, v_a_2249_, v_a_2250_, v_a_2251_, v_a_2252_);
v_res_2254_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2254_, 0, _res.v0);
}
lean_dec(v_a_2252_);
lean_dec_ref(v_a_2251_);
lean_dec(v_a_2250_);
lean_dec_ref(v_a_2249_);
lean_dec(v_a_2248_);
lean_dec_ref(v_a_2247_);
lean_dec(v_a_2246_);
lean_dec_ref(v_a_2245_);
lean_dec(v_a_2244_);
lean_dec(v_a_2243_);
lean_dec_ref(v_a_2242_);
lean_dec(v_a_2241_);
lean_dec(v_a_2240_);
lean_dec_ref(v_a_2239_);
return v_res_2254_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_TacticContext(uint8_t builtin);
lean_object* runtime_initialize_Lean_Cadical_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_EPR_InstSets(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_TacticContext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Cadical_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_EPR_InstSets(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_Tactic_BVDecide_Cegar_FunModel_instInhabitedEntry_default = _init_l_Lean_Meta_Tactic_BVDecide_Cegar_FunModel_instInhabitedEntry_default();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_Cegar_FunModel_instInhabitedEntry_default);
l_Lean_Meta_Tactic_BVDecide_Cegar_FunModel_instInhabitedEntry = _init_l_Lean_Meta_Tactic_BVDecide_Cegar_FunModel_instInhabitedEntry();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_Cegar_FunModel_instInhabitedEntry);
l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default = _init_l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default);
l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel = _init_l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel);
l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0 = _init_l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0();
lean_mark_persistent(l_Std_Internal_Sat_AIG_empty___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new_spec__0);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Prover_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_TacticContext(uint8_t builtin);
lean_object* initialize_Lean_Cadical_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_EPR_InstSets(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_BVDecide_Prover_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_TacticContext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Cadical_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_EPR_InstSets(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
