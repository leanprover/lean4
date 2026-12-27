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
lean_object* l_Lean_Meta_Tactic_BVDecide_ReifyM_getAtomNumber___redArg(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getReflectionResult___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getReflectionResult___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getReflectionResult(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getReflectionResult___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getDidChange___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getDidChange___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getDidChange(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getDidChange___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_setDidChange___redArg(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_setDidChange___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_setDidChange(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_setDidChange___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getTheoryState___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getTheoryState___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getTheoryState(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getTheoryState___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_modifyTheoryState___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_modifyTheoryState___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_modifyTheoryState(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_modifyTheoryState___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__0;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__1;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_pushNewHyp___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_pushNewHyp___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_pushNewHyp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_pushNewHyp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getUsedHyps___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getUsedHyps___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getUsedHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getUsedHyps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getTacticContext___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getTacticContext___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getTacticContext(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getTacticContext___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_hasRefinementProcedures___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_hasRefinementProcedures___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_hasRefinementProcedures(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_hasRefinementProcedures___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_consumeSolverTime___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_consumeSolverTime___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_consumeSolverTime(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_consumeSolverTime___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getSolverTime___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getSolverTime___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getSolverTime(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getSolverTime___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_consumeRound___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_consumeRound___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_consumeRound(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_consumeRound___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getRounds___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getRounds___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getRounds(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getRounds___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_takePreProcessCaches___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_takePreProcessCaches___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_takePreProcessCaches(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_takePreProcessCaches___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_setPreProcessCaches___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_setPreProcessCaches___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_setPreProcessCaches(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_setPreProcessCaches___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_run___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_run___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getSatSolver___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getSatSolver___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getSatSolver(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_createCert___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_createCert___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_createCert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getReflectionResult___redArg(lean_object* v_a_75_, lean_object* v_a_76_){
_start:
{
lean_object* v___x_78_; lean_object* v_satExpr_79_; lean_object* v_unusedHypotheses_80_; lean_object* v___x_81_; lean_object* v___x_82_; 
v___x_78_ = lean_st_ref_get(v_a_76_);
v_satExpr_79_ = lean_ctor_get(v___x_78_, 0);
lean_inc_ref(v_satExpr_79_);
lean_dec(v___x_78_);
v_unusedHypotheses_80_ = lean_ctor_get(v_a_75_, 1);
lean_inc_ref(v_unusedHypotheses_80_);
v___x_81_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_81_, 0, v_satExpr_79_);
lean_ctor_set(v___x_81_, 1, v_unusedHypotheses_80_);
v___x_82_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_82_, 0, v___x_81_);
return v___x_82_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getReflectionResult___redArg___boxed(lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_){
_start:
{
lean_object* v_res_86_; 
v_res_86_ = l_Lean_Meta_Tactic_BVDecide_CegarM_getReflectionResult___redArg(v_a_83_, v_a_84_);
lean_dec(v_a_84_);
lean_dec_ref(v_a_83_);
return v_res_86_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getReflectionResult(lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_){
_start:
{
lean_object* v___x_102_; 
v___x_102_ = l_Lean_Meta_Tactic_BVDecide_CegarM_getReflectionResult___redArg(v_a_87_, v_a_88_);
return v___x_102_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getReflectionResult___boxed(lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_, lean_object* v_a_110_, lean_object* v_a_111_, lean_object* v_a_112_, lean_object* v_a_113_, lean_object* v_a_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_){
_start:
{
lean_object* v_res_118_; 
v_res_118_ = l_Lean_Meta_Tactic_BVDecide_CegarM_getReflectionResult(v_a_103_, v_a_104_, v_a_105_, v_a_106_, v_a_107_, v_a_108_, v_a_109_, v_a_110_, v_a_111_, v_a_112_, v_a_113_, v_a_114_, v_a_115_, v_a_116_);
lean_dec(v_a_116_);
lean_dec_ref(v_a_115_);
lean_dec(v_a_114_);
lean_dec_ref(v_a_113_);
lean_dec(v_a_112_);
lean_dec_ref(v_a_111_);
lean_dec(v_a_110_);
lean_dec_ref(v_a_109_);
lean_dec(v_a_108_);
lean_dec(v_a_107_);
lean_dec_ref(v_a_106_);
lean_dec(v_a_105_);
lean_dec(v_a_104_);
lean_dec_ref(v_a_103_);
return v_res_118_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getDidChange___redArg(lean_object* v_a_119_){
_start:
{
lean_object* v___x_121_; uint8_t v_didChange_122_; lean_object* v___x_123_; lean_object* v___x_124_; 
v___x_121_ = lean_st_ref_get(v_a_119_);
v_didChange_122_ = lean_ctor_get_uint8(v___x_121_, sizeof(void*)*6);
lean_dec(v___x_121_);
v___x_123_ = lean_box(v_didChange_122_);
v___x_124_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_124_, 0, v___x_123_);
return v___x_124_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getDidChange___redArg___boxed(lean_object* v_a_125_, lean_object* v_a_126_){
_start:
{
lean_object* v_res_127_; 
v_res_127_ = l_Lean_Meta_Tactic_BVDecide_CegarM_getDidChange___redArg(v_a_125_);
lean_dec(v_a_125_);
return v_res_127_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getDidChange(lean_object* v_a_128_, lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_, lean_object* v_a_132_, lean_object* v_a_133_, lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_, lean_object* v_a_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_){
_start:
{
lean_object* v___x_143_; uint8_t v_didChange_144_; lean_object* v___x_145_; lean_object* v___x_146_; 
v___x_143_ = lean_st_ref_get(v_a_129_);
v_didChange_144_ = lean_ctor_get_uint8(v___x_143_, sizeof(void*)*6);
lean_dec(v___x_143_);
v___x_145_ = lean_box(v_didChange_144_);
v___x_146_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_146_, 0, v___x_145_);
return v___x_146_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getDidChange___boxed(lean_object* v_a_147_, lean_object* v_a_148_, lean_object* v_a_149_, lean_object* v_a_150_, lean_object* v_a_151_, lean_object* v_a_152_, lean_object* v_a_153_, lean_object* v_a_154_, lean_object* v_a_155_, lean_object* v_a_156_, lean_object* v_a_157_, lean_object* v_a_158_, lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_){
_start:
{
lean_object* v_res_162_; 
v_res_162_ = l_Lean_Meta_Tactic_BVDecide_CegarM_getDidChange(v_a_147_, v_a_148_, v_a_149_, v_a_150_, v_a_151_, v_a_152_, v_a_153_, v_a_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_, v_a_159_, v_a_160_);
lean_dec(v_a_160_);
lean_dec_ref(v_a_159_);
lean_dec(v_a_158_);
lean_dec_ref(v_a_157_);
lean_dec(v_a_156_);
lean_dec_ref(v_a_155_);
lean_dec(v_a_154_);
lean_dec_ref(v_a_153_);
lean_dec(v_a_152_);
lean_dec(v_a_151_);
lean_dec_ref(v_a_150_);
lean_dec(v_a_149_);
lean_dec(v_a_148_);
lean_dec_ref(v_a_147_);
return v_res_162_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_setDidChange___redArg(uint8_t v_v_163_, lean_object* v_a_164_){
_start:
{
lean_object* v___x_166_; lean_object* v_satExpr_167_; lean_object* v_hypQueue_168_; lean_object* v_usedHyps_169_; lean_object* v_theoryState_170_; lean_object* v_solverTimeBudgetMs_171_; lean_object* v_roundBudget_172_; lean_object* v___x_174_; uint8_t v_isShared_175_; uint8_t v_isSharedCheck_182_; 
v___x_166_ = lean_st_ref_take(v_a_164_);
v_satExpr_167_ = lean_ctor_get(v___x_166_, 0);
v_hypQueue_168_ = lean_ctor_get(v___x_166_, 1);
v_usedHyps_169_ = lean_ctor_get(v___x_166_, 2);
v_theoryState_170_ = lean_ctor_get(v___x_166_, 3);
v_solverTimeBudgetMs_171_ = lean_ctor_get(v___x_166_, 4);
v_roundBudget_172_ = lean_ctor_get(v___x_166_, 5);
v_isSharedCheck_182_ = !lean_is_exclusive(v___x_166_);
if (v_isSharedCheck_182_ == 0)
{
v___x_174_ = v___x_166_;
v_isShared_175_ = v_isSharedCheck_182_;
goto v_resetjp_173_;
}
else
{
lean_inc(v_roundBudget_172_);
lean_inc(v_solverTimeBudgetMs_171_);
lean_inc(v_theoryState_170_);
lean_inc(v_usedHyps_169_);
lean_inc(v_hypQueue_168_);
lean_inc(v_satExpr_167_);
lean_dec(v___x_166_);
v___x_174_ = lean_box(0);
v_isShared_175_ = v_isSharedCheck_182_;
goto v_resetjp_173_;
}
v_resetjp_173_:
{
lean_object* v___x_176_; lean_object* v___x_178_; 
v___x_176_ = lean_box(0);
if (v_isShared_175_ == 0)
{
v___x_178_ = v___x_174_;
goto v_reusejp_177_;
}
else
{
lean_object* v_reuseFailAlloc_181_; 
v_reuseFailAlloc_181_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_181_, 0, v_satExpr_167_);
lean_ctor_set(v_reuseFailAlloc_181_, 1, v_hypQueue_168_);
lean_ctor_set(v_reuseFailAlloc_181_, 2, v_usedHyps_169_);
lean_ctor_set(v_reuseFailAlloc_181_, 3, v_theoryState_170_);
lean_ctor_set(v_reuseFailAlloc_181_, 4, v_solverTimeBudgetMs_171_);
lean_ctor_set(v_reuseFailAlloc_181_, 5, v_roundBudget_172_);
v___x_178_ = v_reuseFailAlloc_181_;
goto v_reusejp_177_;
}
v_reusejp_177_:
{
lean_object* v___x_179_; lean_object* v___x_180_; 
lean_ctor_set_uint8(v___x_178_, sizeof(void*)*6, v_v_163_);
v___x_179_ = lean_st_ref_put(v_a_164_, v___x_178_);
v___x_180_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_180_, 0, v___x_176_);
return v___x_180_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_setDidChange___redArg___boxed(lean_object* v_v_183_, lean_object* v_a_184_, lean_object* v_a_185_){
_start:
{
uint8_t v_v_boxed_186_; lean_object* v_res_187_; 
v_v_boxed_186_ = lean_unbox(v_v_183_);
v_res_187_ = l_Lean_Meta_Tactic_BVDecide_CegarM_setDidChange___redArg(v_v_boxed_186_, v_a_184_);
lean_dec(v_a_184_);
return v_res_187_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_setDidChange(uint8_t v_v_188_, lean_object* v_a_189_, lean_object* v_a_190_, lean_object* v_a_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_, lean_object* v_a_202_){
_start:
{
lean_object* v___x_204_; lean_object* v_satExpr_205_; lean_object* v_hypQueue_206_; lean_object* v_usedHyps_207_; lean_object* v_theoryState_208_; lean_object* v_solverTimeBudgetMs_209_; lean_object* v_roundBudget_210_; lean_object* v___x_212_; uint8_t v_isShared_213_; uint8_t v_isSharedCheck_220_; 
v___x_204_ = lean_st_ref_take(v_a_190_);
v_satExpr_205_ = lean_ctor_get(v___x_204_, 0);
v_hypQueue_206_ = lean_ctor_get(v___x_204_, 1);
v_usedHyps_207_ = lean_ctor_get(v___x_204_, 2);
v_theoryState_208_ = lean_ctor_get(v___x_204_, 3);
v_solverTimeBudgetMs_209_ = lean_ctor_get(v___x_204_, 4);
v_roundBudget_210_ = lean_ctor_get(v___x_204_, 5);
v_isSharedCheck_220_ = !lean_is_exclusive(v___x_204_);
if (v_isSharedCheck_220_ == 0)
{
v___x_212_ = v___x_204_;
v_isShared_213_ = v_isSharedCheck_220_;
goto v_resetjp_211_;
}
else
{
lean_inc(v_roundBudget_210_);
lean_inc(v_solverTimeBudgetMs_209_);
lean_inc(v_theoryState_208_);
lean_inc(v_usedHyps_207_);
lean_inc(v_hypQueue_206_);
lean_inc(v_satExpr_205_);
lean_dec(v___x_204_);
v___x_212_ = lean_box(0);
v_isShared_213_ = v_isSharedCheck_220_;
goto v_resetjp_211_;
}
v_resetjp_211_:
{
lean_object* v___x_214_; lean_object* v___x_216_; 
v___x_214_ = lean_box(0);
if (v_isShared_213_ == 0)
{
v___x_216_ = v___x_212_;
goto v_reusejp_215_;
}
else
{
lean_object* v_reuseFailAlloc_219_; 
v_reuseFailAlloc_219_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_219_, 0, v_satExpr_205_);
lean_ctor_set(v_reuseFailAlloc_219_, 1, v_hypQueue_206_);
lean_ctor_set(v_reuseFailAlloc_219_, 2, v_usedHyps_207_);
lean_ctor_set(v_reuseFailAlloc_219_, 3, v_theoryState_208_);
lean_ctor_set(v_reuseFailAlloc_219_, 4, v_solverTimeBudgetMs_209_);
lean_ctor_set(v_reuseFailAlloc_219_, 5, v_roundBudget_210_);
v___x_216_ = v_reuseFailAlloc_219_;
goto v_reusejp_215_;
}
v_reusejp_215_:
{
lean_object* v___x_217_; lean_object* v___x_218_; 
lean_ctor_set_uint8(v___x_216_, sizeof(void*)*6, v_v_188_);
v___x_217_ = lean_st_ref_put(v_a_190_, v___x_216_);
v___x_218_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_218_, 0, v___x_214_);
return v___x_218_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_setDidChange___boxed(lean_object* v_v_221_, lean_object* v_a_222_, lean_object* v_a_223_, lean_object* v_a_224_, lean_object* v_a_225_, lean_object* v_a_226_, lean_object* v_a_227_, lean_object* v_a_228_, lean_object* v_a_229_, lean_object* v_a_230_, lean_object* v_a_231_, lean_object* v_a_232_, lean_object* v_a_233_, lean_object* v_a_234_, lean_object* v_a_235_, lean_object* v_a_236_){
_start:
{
uint8_t v_v_boxed_237_; lean_object* v_res_238_; 
v_v_boxed_237_ = lean_unbox(v_v_221_);
v_res_238_ = l_Lean_Meta_Tactic_BVDecide_CegarM_setDidChange(v_v_boxed_237_, v_a_222_, v_a_223_, v_a_224_, v_a_225_, v_a_226_, v_a_227_, v_a_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_, v_a_233_, v_a_234_, v_a_235_);
lean_dec(v_a_235_);
lean_dec_ref(v_a_234_);
lean_dec(v_a_233_);
lean_dec_ref(v_a_232_);
lean_dec(v_a_231_);
lean_dec_ref(v_a_230_);
lean_dec(v_a_229_);
lean_dec_ref(v_a_228_);
lean_dec(v_a_227_);
lean_dec(v_a_226_);
lean_dec_ref(v_a_225_);
lean_dec(v_a_224_);
lean_dec(v_a_223_);
lean_dec_ref(v_a_222_);
return v_res_238_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getTheoryState___redArg(lean_object* v_a_239_){
_start:
{
lean_object* v___x_241_; lean_object* v_theoryState_242_; lean_object* v___x_243_; 
v___x_241_ = lean_st_ref_get(v_a_239_);
v_theoryState_242_ = lean_ctor_get(v___x_241_, 3);
lean_inc_ref(v_theoryState_242_);
lean_dec(v___x_241_);
v___x_243_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_243_, 0, v_theoryState_242_);
return v___x_243_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getTheoryState___redArg___boxed(lean_object* v_a_244_, lean_object* v_a_245_){
_start:
{
lean_object* v_res_246_; 
v_res_246_ = l_Lean_Meta_Tactic_BVDecide_CegarM_getTheoryState___redArg(v_a_244_);
lean_dec(v_a_244_);
return v_res_246_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getTheoryState(lean_object* v_a_247_, lean_object* v_a_248_, lean_object* v_a_249_, lean_object* v_a_250_, lean_object* v_a_251_, lean_object* v_a_252_, lean_object* v_a_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_, lean_object* v_a_257_, lean_object* v_a_258_, lean_object* v_a_259_, lean_object* v_a_260_){
_start:
{
lean_object* v___x_262_; lean_object* v_theoryState_263_; lean_object* v___x_264_; 
v___x_262_ = lean_st_ref_get(v_a_248_);
v_theoryState_263_ = lean_ctor_get(v___x_262_, 3);
lean_inc_ref(v_theoryState_263_);
lean_dec(v___x_262_);
v___x_264_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_264_, 0, v_theoryState_263_);
return v___x_264_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getTheoryState___boxed(lean_object* v_a_265_, lean_object* v_a_266_, lean_object* v_a_267_, lean_object* v_a_268_, lean_object* v_a_269_, lean_object* v_a_270_, lean_object* v_a_271_, lean_object* v_a_272_, lean_object* v_a_273_, lean_object* v_a_274_, lean_object* v_a_275_, lean_object* v_a_276_, lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_){
_start:
{
lean_object* v_res_280_; 
v_res_280_ = l_Lean_Meta_Tactic_BVDecide_CegarM_getTheoryState(v_a_265_, v_a_266_, v_a_267_, v_a_268_, v_a_269_, v_a_270_, v_a_271_, v_a_272_, v_a_273_, v_a_274_, v_a_275_, v_a_276_, v_a_277_, v_a_278_);
lean_dec(v_a_278_);
lean_dec_ref(v_a_277_);
lean_dec(v_a_276_);
lean_dec_ref(v_a_275_);
lean_dec(v_a_274_);
lean_dec_ref(v_a_273_);
lean_dec(v_a_272_);
lean_dec_ref(v_a_271_);
lean_dec(v_a_270_);
lean_dec(v_a_269_);
lean_dec_ref(v_a_268_);
lean_dec(v_a_267_);
lean_dec(v_a_266_);
lean_dec_ref(v_a_265_);
return v_res_280_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_modifyTheoryState___redArg(lean_object* v_f_281_, lean_object* v_a_282_){
_start:
{
lean_object* v___x_284_; lean_object* v_satExpr_285_; lean_object* v_hypQueue_286_; lean_object* v_usedHyps_287_; uint8_t v_didChange_288_; lean_object* v_theoryState_289_; lean_object* v_solverTimeBudgetMs_290_; lean_object* v_roundBudget_291_; lean_object* v___x_293_; uint8_t v_isShared_294_; uint8_t v_isSharedCheck_302_; 
v___x_284_ = lean_st_ref_take(v_a_282_);
v_satExpr_285_ = lean_ctor_get(v___x_284_, 0);
v_hypQueue_286_ = lean_ctor_get(v___x_284_, 1);
v_usedHyps_287_ = lean_ctor_get(v___x_284_, 2);
v_didChange_288_ = lean_ctor_get_uint8(v___x_284_, sizeof(void*)*6);
v_theoryState_289_ = lean_ctor_get(v___x_284_, 3);
v_solverTimeBudgetMs_290_ = lean_ctor_get(v___x_284_, 4);
v_roundBudget_291_ = lean_ctor_get(v___x_284_, 5);
v_isSharedCheck_302_ = !lean_is_exclusive(v___x_284_);
if (v_isSharedCheck_302_ == 0)
{
v___x_293_ = v___x_284_;
v_isShared_294_ = v_isSharedCheck_302_;
goto v_resetjp_292_;
}
else
{
lean_inc(v_roundBudget_291_);
lean_inc(v_solverTimeBudgetMs_290_);
lean_inc(v_theoryState_289_);
lean_inc(v_usedHyps_287_);
lean_inc(v_hypQueue_286_);
lean_inc(v_satExpr_285_);
lean_dec(v___x_284_);
v___x_293_ = lean_box(0);
v_isShared_294_ = v_isSharedCheck_302_;
goto v_resetjp_292_;
}
v_resetjp_292_:
{
lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_298_; 
v___x_295_ = lean_box(0);
v___x_296_ = lean_apply_1(v_f_281_, v_theoryState_289_);
if (v_isShared_294_ == 0)
{
lean_ctor_set(v___x_293_, 3, v___x_296_);
v___x_298_ = v___x_293_;
goto v_reusejp_297_;
}
else
{
lean_object* v_reuseFailAlloc_301_; 
v_reuseFailAlloc_301_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_301_, 0, v_satExpr_285_);
lean_ctor_set(v_reuseFailAlloc_301_, 1, v_hypQueue_286_);
lean_ctor_set(v_reuseFailAlloc_301_, 2, v_usedHyps_287_);
lean_ctor_set(v_reuseFailAlloc_301_, 3, v___x_296_);
lean_ctor_set(v_reuseFailAlloc_301_, 4, v_solverTimeBudgetMs_290_);
lean_ctor_set(v_reuseFailAlloc_301_, 5, v_roundBudget_291_);
lean_ctor_set_uint8(v_reuseFailAlloc_301_, sizeof(void*)*6, v_didChange_288_);
v___x_298_ = v_reuseFailAlloc_301_;
goto v_reusejp_297_;
}
v_reusejp_297_:
{
lean_object* v___x_299_; lean_object* v___x_300_; 
v___x_299_ = lean_st_ref_put(v_a_282_, v___x_298_);
v___x_300_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_300_, 0, v___x_295_);
return v___x_300_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_modifyTheoryState___redArg___boxed(lean_object* v_f_303_, lean_object* v_a_304_, lean_object* v_a_305_){
_start:
{
lean_object* v_res_306_; 
v_res_306_ = l_Lean_Meta_Tactic_BVDecide_CegarM_modifyTheoryState___redArg(v_f_303_, v_a_304_);
lean_dec(v_a_304_);
return v_res_306_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_modifyTheoryState(lean_object* v_f_307_, lean_object* v_a_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_, lean_object* v_a_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_){
_start:
{
lean_object* v___x_323_; lean_object* v_satExpr_324_; lean_object* v_hypQueue_325_; lean_object* v_usedHyps_326_; uint8_t v_didChange_327_; lean_object* v_theoryState_328_; lean_object* v_solverTimeBudgetMs_329_; lean_object* v_roundBudget_330_; lean_object* v___x_332_; uint8_t v_isShared_333_; uint8_t v_isSharedCheck_341_; 
v___x_323_ = lean_st_ref_take(v_a_309_);
v_satExpr_324_ = lean_ctor_get(v___x_323_, 0);
v_hypQueue_325_ = lean_ctor_get(v___x_323_, 1);
v_usedHyps_326_ = lean_ctor_get(v___x_323_, 2);
v_didChange_327_ = lean_ctor_get_uint8(v___x_323_, sizeof(void*)*6);
v_theoryState_328_ = lean_ctor_get(v___x_323_, 3);
v_solverTimeBudgetMs_329_ = lean_ctor_get(v___x_323_, 4);
v_roundBudget_330_ = lean_ctor_get(v___x_323_, 5);
v_isSharedCheck_341_ = !lean_is_exclusive(v___x_323_);
if (v_isSharedCheck_341_ == 0)
{
v___x_332_ = v___x_323_;
v_isShared_333_ = v_isSharedCheck_341_;
goto v_resetjp_331_;
}
else
{
lean_inc(v_roundBudget_330_);
lean_inc(v_solverTimeBudgetMs_329_);
lean_inc(v_theoryState_328_);
lean_inc(v_usedHyps_326_);
lean_inc(v_hypQueue_325_);
lean_inc(v_satExpr_324_);
lean_dec(v___x_323_);
v___x_332_ = lean_box(0);
v_isShared_333_ = v_isSharedCheck_341_;
goto v_resetjp_331_;
}
v_resetjp_331_:
{
lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_337_; 
v___x_334_ = lean_box(0);
v___x_335_ = lean_apply_1(v_f_307_, v_theoryState_328_);
if (v_isShared_333_ == 0)
{
lean_ctor_set(v___x_332_, 3, v___x_335_);
v___x_337_ = v___x_332_;
goto v_reusejp_336_;
}
else
{
lean_object* v_reuseFailAlloc_340_; 
v_reuseFailAlloc_340_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_340_, 0, v_satExpr_324_);
lean_ctor_set(v_reuseFailAlloc_340_, 1, v_hypQueue_325_);
lean_ctor_set(v_reuseFailAlloc_340_, 2, v_usedHyps_326_);
lean_ctor_set(v_reuseFailAlloc_340_, 3, v___x_335_);
lean_ctor_set(v_reuseFailAlloc_340_, 4, v_solverTimeBudgetMs_329_);
lean_ctor_set(v_reuseFailAlloc_340_, 5, v_roundBudget_330_);
lean_ctor_set_uint8(v_reuseFailAlloc_340_, sizeof(void*)*6, v_didChange_327_);
v___x_337_ = v_reuseFailAlloc_340_;
goto v_reusejp_336_;
}
v_reusejp_336_:
{
lean_object* v___x_338_; lean_object* v___x_339_; 
v___x_338_ = lean_st_ref_put(v_a_309_, v___x_337_);
v___x_339_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_339_, 0, v___x_334_);
return v___x_339_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_modifyTheoryState___boxed(lean_object* v_f_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_, lean_object* v_a_349_, lean_object* v_a_350_, lean_object* v_a_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_, lean_object* v_a_356_, lean_object* v_a_357_){
_start:
{
lean_object* v_res_358_; 
v_res_358_ = l_Lean_Meta_Tactic_BVDecide_CegarM_modifyTheoryState(v_f_342_, v_a_343_, v_a_344_, v_a_345_, v_a_346_, v_a_347_, v_a_348_, v_a_349_, v_a_350_, v_a_351_, v_a_352_, v_a_353_, v_a_354_, v_a_355_, v_a_356_);
lean_dec(v_a_356_);
lean_dec_ref(v_a_355_);
lean_dec(v_a_354_);
lean_dec_ref(v_a_353_);
lean_dec(v_a_352_);
lean_dec_ref(v_a_351_);
lean_dec(v_a_350_);
lean_dec_ref(v_a_349_);
lean_dec(v_a_348_);
lean_dec(v_a_347_);
lean_dec_ref(v_a_346_);
lean_dec(v_a_345_);
lean_dec(v_a_344_);
lean_dec_ref(v_a_343_);
return v_res_358_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__0(void){
_start:
{
lean_object* v___x_359_; 
v___x_359_ = l_Std_Internal_Sat_AIG_empty___redArg();
return v___x_359_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__1(void){
_start:
{
lean_object* v___x_360_; lean_object* v___x_361_; 
v___x_360_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__0, &l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__0);
v___x_361_ = l_Std_Internal_Sat_AIG_toCNF_State_empty___redArg(v___x_360_);
return v___x_361_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__2(void){
_start:
{
lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; 
v___x_362_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__1);
v___x_363_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__2, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__2_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__2);
v___x_364_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__0, &l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__0);
v___x_365_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_365_, 0, v___x_364_);
lean_ctor_set(v___x_365_, 1, v___x_363_);
lean_ctor_set(v___x_365_, 2, v___x_362_);
return v___x_365_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg(lean_object* v_a_366_){
_start:
{
lean_object* v___x_368_; lean_object* v_theoryState_369_; lean_object* v_satExpr_370_; lean_object* v_hypQueue_371_; lean_object* v_usedHyps_372_; uint8_t v_didChange_373_; lean_object* v_solverTimeBudgetMs_374_; lean_object* v_roundBudget_375_; lean_object* v___x_377_; uint8_t v_isShared_378_; uint8_t v_isSharedCheck_400_; 
v___x_368_ = lean_st_ref_take(v_a_366_);
v_theoryState_369_ = lean_ctor_get(v___x_368_, 3);
v_satExpr_370_ = lean_ctor_get(v___x_368_, 0);
v_hypQueue_371_ = lean_ctor_get(v___x_368_, 1);
v_usedHyps_372_ = lean_ctor_get(v___x_368_, 2);
v_didChange_373_ = lean_ctor_get_uint8(v___x_368_, sizeof(void*)*6);
v_solverTimeBudgetMs_374_ = lean_ctor_get(v___x_368_, 4);
v_roundBudget_375_ = lean_ctor_get(v___x_368_, 5);
v_isSharedCheck_400_ = !lean_is_exclusive(v___x_368_);
if (v_isSharedCheck_400_ == 0)
{
v___x_377_ = v___x_368_;
v_isShared_378_ = v_isSharedCheck_400_;
goto v_resetjp_376_;
}
else
{
lean_inc(v_roundBudget_375_);
lean_inc(v_solverTimeBudgetMs_374_);
lean_inc(v_theoryState_369_);
lean_inc(v_usedHyps_372_);
lean_inc(v_hypQueue_371_);
lean_inc(v_satExpr_370_);
lean_dec(v___x_368_);
v___x_377_ = lean_box(0);
v_isShared_378_ = v_isSharedCheck_400_;
goto v_resetjp_376_;
}
v_resetjp_376_:
{
lean_object* v_eprState_379_; lean_object* v_satSolver_380_; lean_object* v___x_382_; uint8_t v_isShared_383_; uint8_t v_isSharedCheck_396_; 
v_eprState_379_ = lean_ctor_get(v_theoryState_369_, 2);
v_satSolver_380_ = lean_ctor_get(v_theoryState_369_, 4);
v_isSharedCheck_396_ = !lean_is_exclusive(v_theoryState_369_);
if (v_isSharedCheck_396_ == 0)
{
lean_object* v_unused_397_; lean_object* v_unused_398_; lean_object* v_unused_399_; 
v_unused_397_ = lean_ctor_get(v_theoryState_369_, 3);
lean_dec(v_unused_397_);
v_unused_398_ = lean_ctor_get(v_theoryState_369_, 1);
lean_dec(v_unused_398_);
v_unused_399_ = lean_ctor_get(v_theoryState_369_, 0);
lean_dec(v_unused_399_);
v___x_382_ = v_theoryState_369_;
v_isShared_383_ = v_isSharedCheck_396_;
goto v_resetjp_381_;
}
else
{
lean_inc(v_satSolver_380_);
lean_inc(v_eprState_379_);
lean_dec(v_theoryState_369_);
v___x_382_ = lean_box(0);
v_isShared_383_ = v_isSharedCheck_396_;
goto v_resetjp_381_;
}
v_resetjp_381_:
{
lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_389_; 
v___x_384_ = lean_box(0);
v___x_385_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__1);
v___x_386_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__2);
v___x_387_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6);
if (v_isShared_383_ == 0)
{
lean_ctor_set(v___x_382_, 3, v___x_387_);
lean_ctor_set(v___x_382_, 1, v___x_386_);
lean_ctor_set(v___x_382_, 0, v___x_385_);
v___x_389_ = v___x_382_;
goto v_reusejp_388_;
}
else
{
lean_object* v_reuseFailAlloc_395_; 
v_reuseFailAlloc_395_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_395_, 0, v___x_385_);
lean_ctor_set(v_reuseFailAlloc_395_, 1, v___x_386_);
lean_ctor_set(v_reuseFailAlloc_395_, 2, v_eprState_379_);
lean_ctor_set(v_reuseFailAlloc_395_, 3, v___x_387_);
lean_ctor_set(v_reuseFailAlloc_395_, 4, v_satSolver_380_);
v___x_389_ = v_reuseFailAlloc_395_;
goto v_reusejp_388_;
}
v_reusejp_388_:
{
lean_object* v___x_391_; 
if (v_isShared_378_ == 0)
{
lean_ctor_set(v___x_377_, 3, v___x_389_);
v___x_391_ = v___x_377_;
goto v_reusejp_390_;
}
else
{
lean_object* v_reuseFailAlloc_394_; 
v_reuseFailAlloc_394_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_394_, 0, v_satExpr_370_);
lean_ctor_set(v_reuseFailAlloc_394_, 1, v_hypQueue_371_);
lean_ctor_set(v_reuseFailAlloc_394_, 2, v_usedHyps_372_);
lean_ctor_set(v_reuseFailAlloc_394_, 3, v___x_389_);
lean_ctor_set(v_reuseFailAlloc_394_, 4, v_solverTimeBudgetMs_374_);
lean_ctor_set(v_reuseFailAlloc_394_, 5, v_roundBudget_375_);
lean_ctor_set_uint8(v_reuseFailAlloc_394_, sizeof(void*)*6, v_didChange_373_);
v___x_391_ = v_reuseFailAlloc_394_;
goto v_reusejp_390_;
}
v_reusejp_390_:
{
lean_object* v___x_392_; lean_object* v___x_393_; 
v___x_392_ = lean_st_ref_put(v_a_366_, v___x_391_);
v___x_393_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_393_, 0, v___x_384_);
return v___x_393_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___boxed(lean_object* v_a_401_, lean_object* v_a_402_){
_start:
{
lean_object* v_res_403_; 
v_res_403_ = l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg(v_a_401_);
lean_dec(v_a_401_);
return v_res_403_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches(lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_, lean_object* v_a_408_, lean_object* v_a_409_, lean_object* v_a_410_, lean_object* v_a_411_, lean_object* v_a_412_, lean_object* v_a_413_, lean_object* v_a_414_, lean_object* v_a_415_, lean_object* v_a_416_, lean_object* v_a_417_){
_start:
{
lean_object* v___x_419_; lean_object* v_satExpr_420_; lean_object* v_hypQueue_421_; lean_object* v_usedHyps_422_; uint8_t v_didChange_423_; lean_object* v_theoryState_424_; lean_object* v_solverTimeBudgetMs_425_; lean_object* v_roundBudget_426_; lean_object* v___x_428_; uint8_t v_isShared_429_; uint8_t v_isSharedCheck_451_; 
v___x_419_ = lean_st_ref_take(v_a_405_);
v_satExpr_420_ = lean_ctor_get(v___x_419_, 0);
v_hypQueue_421_ = lean_ctor_get(v___x_419_, 1);
v_usedHyps_422_ = lean_ctor_get(v___x_419_, 2);
v_didChange_423_ = lean_ctor_get_uint8(v___x_419_, sizeof(void*)*6);
v_theoryState_424_ = lean_ctor_get(v___x_419_, 3);
v_solverTimeBudgetMs_425_ = lean_ctor_get(v___x_419_, 4);
v_roundBudget_426_ = lean_ctor_get(v___x_419_, 5);
v_isSharedCheck_451_ = !lean_is_exclusive(v___x_419_);
if (v_isSharedCheck_451_ == 0)
{
v___x_428_ = v___x_419_;
v_isShared_429_ = v_isSharedCheck_451_;
goto v_resetjp_427_;
}
else
{
lean_inc(v_roundBudget_426_);
lean_inc(v_solverTimeBudgetMs_425_);
lean_inc(v_theoryState_424_);
lean_inc(v_usedHyps_422_);
lean_inc(v_hypQueue_421_);
lean_inc(v_satExpr_420_);
lean_dec(v___x_419_);
v___x_428_ = lean_box(0);
v_isShared_429_ = v_isSharedCheck_451_;
goto v_resetjp_427_;
}
v_resetjp_427_:
{
lean_object* v_eprState_430_; lean_object* v_satSolver_431_; lean_object* v___x_433_; uint8_t v_isShared_434_; uint8_t v_isSharedCheck_447_; 
v_eprState_430_ = lean_ctor_get(v_theoryState_424_, 2);
v_satSolver_431_ = lean_ctor_get(v_theoryState_424_, 4);
v_isSharedCheck_447_ = !lean_is_exclusive(v_theoryState_424_);
if (v_isSharedCheck_447_ == 0)
{
lean_object* v_unused_448_; lean_object* v_unused_449_; lean_object* v_unused_450_; 
v_unused_448_ = lean_ctor_get(v_theoryState_424_, 3);
lean_dec(v_unused_448_);
v_unused_449_ = lean_ctor_get(v_theoryState_424_, 1);
lean_dec(v_unused_449_);
v_unused_450_ = lean_ctor_get(v_theoryState_424_, 0);
lean_dec(v_unused_450_);
v___x_433_ = v_theoryState_424_;
v_isShared_434_ = v_isSharedCheck_447_;
goto v_resetjp_432_;
}
else
{
lean_inc(v_satSolver_431_);
lean_inc(v_eprState_430_);
lean_dec(v_theoryState_424_);
v___x_433_ = lean_box(0);
v_isShared_434_ = v_isSharedCheck_447_;
goto v_resetjp_432_;
}
v_resetjp_432_:
{
lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_440_; 
v___x_435_ = lean_box(0);
v___x_436_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__1);
v___x_437_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___redArg___closed__2);
v___x_438_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6);
if (v_isShared_434_ == 0)
{
lean_ctor_set(v___x_433_, 3, v___x_438_);
lean_ctor_set(v___x_433_, 1, v___x_437_);
lean_ctor_set(v___x_433_, 0, v___x_436_);
v___x_440_ = v___x_433_;
goto v_reusejp_439_;
}
else
{
lean_object* v_reuseFailAlloc_446_; 
v_reuseFailAlloc_446_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_446_, 0, v___x_436_);
lean_ctor_set(v_reuseFailAlloc_446_, 1, v___x_437_);
lean_ctor_set(v_reuseFailAlloc_446_, 2, v_eprState_430_);
lean_ctor_set(v_reuseFailAlloc_446_, 3, v___x_438_);
lean_ctor_set(v_reuseFailAlloc_446_, 4, v_satSolver_431_);
v___x_440_ = v_reuseFailAlloc_446_;
goto v_reusejp_439_;
}
v_reusejp_439_:
{
lean_object* v___x_442_; 
if (v_isShared_429_ == 0)
{
lean_ctor_set(v___x_428_, 3, v___x_440_);
v___x_442_ = v___x_428_;
goto v_reusejp_441_;
}
else
{
lean_object* v_reuseFailAlloc_445_; 
v_reuseFailAlloc_445_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_445_, 0, v_satExpr_420_);
lean_ctor_set(v_reuseFailAlloc_445_, 1, v_hypQueue_421_);
lean_ctor_set(v_reuseFailAlloc_445_, 2, v_usedHyps_422_);
lean_ctor_set(v_reuseFailAlloc_445_, 3, v___x_440_);
lean_ctor_set(v_reuseFailAlloc_445_, 4, v_solverTimeBudgetMs_425_);
lean_ctor_set(v_reuseFailAlloc_445_, 5, v_roundBudget_426_);
lean_ctor_set_uint8(v_reuseFailAlloc_445_, sizeof(void*)*6, v_didChange_423_);
v___x_442_ = v_reuseFailAlloc_445_;
goto v_reusejp_441_;
}
v_reusejp_441_:
{
lean_object* v___x_443_; lean_object* v___x_444_; 
v___x_443_ = lean_st_ref_put(v_a_405_, v___x_442_);
v___x_444_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_444_, 0, v___x_435_);
return v___x_444_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches___boxed(lean_object* v_a_452_, lean_object* v_a_453_, lean_object* v_a_454_, lean_object* v_a_455_, lean_object* v_a_456_, lean_object* v_a_457_, lean_object* v_a_458_, lean_object* v_a_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_, lean_object* v_a_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_){
_start:
{
lean_object* v_res_467_; 
v_res_467_ = l_Lean_Meta_Tactic_BVDecide_CegarM_clearCaches(v_a_452_, v_a_453_, v_a_454_, v_a_455_, v_a_456_, v_a_457_, v_a_458_, v_a_459_, v_a_460_, v_a_461_, v_a_462_, v_a_463_, v_a_464_, v_a_465_);
lean_dec(v_a_465_);
lean_dec_ref(v_a_464_);
lean_dec(v_a_463_);
lean_dec_ref(v_a_462_);
lean_dec(v_a_461_);
lean_dec_ref(v_a_460_);
lean_dec(v_a_459_);
lean_dec_ref(v_a_458_);
lean_dec(v_a_457_);
lean_dec(v_a_456_);
lean_dec_ref(v_a_455_);
lean_dec(v_a_454_);
lean_dec(v_a_453_);
lean_dec_ref(v_a_452_);
return v_res_467_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_pushNewHyp___redArg(lean_object* v_hyp_468_, lean_object* v_a_469_){
_start:
{
lean_object* v___x_471_; lean_object* v_satExpr_472_; lean_object* v_hypQueue_473_; lean_object* v_usedHyps_474_; uint8_t v_didChange_475_; lean_object* v_theoryState_476_; lean_object* v_solverTimeBudgetMs_477_; lean_object* v_roundBudget_478_; lean_object* v___x_480_; uint8_t v_isShared_481_; uint8_t v_isSharedCheck_489_; 
v___x_471_ = lean_st_ref_take(v_a_469_);
v_satExpr_472_ = lean_ctor_get(v___x_471_, 0);
v_hypQueue_473_ = lean_ctor_get(v___x_471_, 1);
v_usedHyps_474_ = lean_ctor_get(v___x_471_, 2);
v_didChange_475_ = lean_ctor_get_uint8(v___x_471_, sizeof(void*)*6);
v_theoryState_476_ = lean_ctor_get(v___x_471_, 3);
v_solverTimeBudgetMs_477_ = lean_ctor_get(v___x_471_, 4);
v_roundBudget_478_ = lean_ctor_get(v___x_471_, 5);
v_isSharedCheck_489_ = !lean_is_exclusive(v___x_471_);
if (v_isSharedCheck_489_ == 0)
{
v___x_480_ = v___x_471_;
v_isShared_481_ = v_isSharedCheck_489_;
goto v_resetjp_479_;
}
else
{
lean_inc(v_roundBudget_478_);
lean_inc(v_solverTimeBudgetMs_477_);
lean_inc(v_theoryState_476_);
lean_inc(v_usedHyps_474_);
lean_inc(v_hypQueue_473_);
lean_inc(v_satExpr_472_);
lean_dec(v___x_471_);
v___x_480_ = lean_box(0);
v_isShared_481_ = v_isSharedCheck_489_;
goto v_resetjp_479_;
}
v_resetjp_479_:
{
lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_485_; 
v___x_482_ = lean_box(0);
v___x_483_ = lean_array_push(v_hypQueue_473_, v_hyp_468_);
if (v_isShared_481_ == 0)
{
lean_ctor_set(v___x_480_, 1, v___x_483_);
v___x_485_ = v___x_480_;
goto v_reusejp_484_;
}
else
{
lean_object* v_reuseFailAlloc_488_; 
v_reuseFailAlloc_488_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_488_, 0, v_satExpr_472_);
lean_ctor_set(v_reuseFailAlloc_488_, 1, v___x_483_);
lean_ctor_set(v_reuseFailAlloc_488_, 2, v_usedHyps_474_);
lean_ctor_set(v_reuseFailAlloc_488_, 3, v_theoryState_476_);
lean_ctor_set(v_reuseFailAlloc_488_, 4, v_solverTimeBudgetMs_477_);
lean_ctor_set(v_reuseFailAlloc_488_, 5, v_roundBudget_478_);
lean_ctor_set_uint8(v_reuseFailAlloc_488_, sizeof(void*)*6, v_didChange_475_);
v___x_485_ = v_reuseFailAlloc_488_;
goto v_reusejp_484_;
}
v_reusejp_484_:
{
lean_object* v___x_486_; lean_object* v___x_487_; 
v___x_486_ = lean_st_ref_put(v_a_469_, v___x_485_);
v___x_487_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_487_, 0, v___x_482_);
return v___x_487_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_pushNewHyp___redArg___boxed(lean_object* v_hyp_490_, lean_object* v_a_491_, lean_object* v_a_492_){
_start:
{
lean_object* v_res_493_; 
v_res_493_ = l_Lean_Meta_Tactic_BVDecide_CegarM_pushNewHyp___redArg(v_hyp_490_, v_a_491_);
lean_dec(v_a_491_);
return v_res_493_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_pushNewHyp(lean_object* v_hyp_494_, lean_object* v_a_495_, lean_object* v_a_496_, lean_object* v_a_497_, lean_object* v_a_498_, lean_object* v_a_499_, lean_object* v_a_500_, lean_object* v_a_501_, lean_object* v_a_502_, lean_object* v_a_503_, lean_object* v_a_504_, lean_object* v_a_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_){
_start:
{
lean_object* v___x_510_; lean_object* v_satExpr_511_; lean_object* v_hypQueue_512_; lean_object* v_usedHyps_513_; uint8_t v_didChange_514_; lean_object* v_theoryState_515_; lean_object* v_solverTimeBudgetMs_516_; lean_object* v_roundBudget_517_; lean_object* v___x_519_; uint8_t v_isShared_520_; uint8_t v_isSharedCheck_528_; 
v___x_510_ = lean_st_ref_take(v_a_496_);
v_satExpr_511_ = lean_ctor_get(v___x_510_, 0);
v_hypQueue_512_ = lean_ctor_get(v___x_510_, 1);
v_usedHyps_513_ = lean_ctor_get(v___x_510_, 2);
v_didChange_514_ = lean_ctor_get_uint8(v___x_510_, sizeof(void*)*6);
v_theoryState_515_ = lean_ctor_get(v___x_510_, 3);
v_solverTimeBudgetMs_516_ = lean_ctor_get(v___x_510_, 4);
v_roundBudget_517_ = lean_ctor_get(v___x_510_, 5);
v_isSharedCheck_528_ = !lean_is_exclusive(v___x_510_);
if (v_isSharedCheck_528_ == 0)
{
v___x_519_ = v___x_510_;
v_isShared_520_ = v_isSharedCheck_528_;
goto v_resetjp_518_;
}
else
{
lean_inc(v_roundBudget_517_);
lean_inc(v_solverTimeBudgetMs_516_);
lean_inc(v_theoryState_515_);
lean_inc(v_usedHyps_513_);
lean_inc(v_hypQueue_512_);
lean_inc(v_satExpr_511_);
lean_dec(v___x_510_);
v___x_519_ = lean_box(0);
v_isShared_520_ = v_isSharedCheck_528_;
goto v_resetjp_518_;
}
v_resetjp_518_:
{
lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_524_; 
v___x_521_ = lean_box(0);
v___x_522_ = lean_array_push(v_hypQueue_512_, v_hyp_494_);
if (v_isShared_520_ == 0)
{
lean_ctor_set(v___x_519_, 1, v___x_522_);
v___x_524_ = v___x_519_;
goto v_reusejp_523_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v_satExpr_511_);
lean_ctor_set(v_reuseFailAlloc_527_, 1, v___x_522_);
lean_ctor_set(v_reuseFailAlloc_527_, 2, v_usedHyps_513_);
lean_ctor_set(v_reuseFailAlloc_527_, 3, v_theoryState_515_);
lean_ctor_set(v_reuseFailAlloc_527_, 4, v_solverTimeBudgetMs_516_);
lean_ctor_set(v_reuseFailAlloc_527_, 5, v_roundBudget_517_);
lean_ctor_set_uint8(v_reuseFailAlloc_527_, sizeof(void*)*6, v_didChange_514_);
v___x_524_ = v_reuseFailAlloc_527_;
goto v_reusejp_523_;
}
v_reusejp_523_:
{
lean_object* v___x_525_; lean_object* v___x_526_; 
v___x_525_ = lean_st_ref_put(v_a_496_, v___x_524_);
v___x_526_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_526_, 0, v___x_521_);
return v___x_526_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_pushNewHyp___boxed(lean_object* v_hyp_529_, lean_object* v_a_530_, lean_object* v_a_531_, lean_object* v_a_532_, lean_object* v_a_533_, lean_object* v_a_534_, lean_object* v_a_535_, lean_object* v_a_536_, lean_object* v_a_537_, lean_object* v_a_538_, lean_object* v_a_539_, lean_object* v_a_540_, lean_object* v_a_541_, lean_object* v_a_542_, lean_object* v_a_543_, lean_object* v_a_544_){
_start:
{
lean_object* v_res_545_; 
v_res_545_ = l_Lean_Meta_Tactic_BVDecide_CegarM_pushNewHyp(v_hyp_529_, v_a_530_, v_a_531_, v_a_532_, v_a_533_, v_a_534_, v_a_535_, v_a_536_, v_a_537_, v_a_538_, v_a_539_, v_a_540_, v_a_541_, v_a_542_, v_a_543_);
lean_dec(v_a_543_);
lean_dec_ref(v_a_542_);
lean_dec(v_a_541_);
lean_dec_ref(v_a_540_);
lean_dec(v_a_539_);
lean_dec_ref(v_a_538_);
lean_dec(v_a_537_);
lean_dec_ref(v_a_536_);
lean_dec(v_a_535_);
lean_dec(v_a_534_);
lean_dec_ref(v_a_533_);
lean_dec(v_a_532_);
lean_dec(v_a_531_);
lean_dec_ref(v_a_530_);
return v_res_545_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getUsedHyps___redArg(lean_object* v_a_546_){
_start:
{
lean_object* v___x_548_; lean_object* v_usedHyps_549_; lean_object* v___x_550_; 
v___x_548_ = lean_st_ref_get(v_a_546_);
v_usedHyps_549_ = lean_ctor_get(v___x_548_, 2);
lean_inc_ref(v_usedHyps_549_);
lean_dec(v___x_548_);
v___x_550_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_550_, 0, v_usedHyps_549_);
return v___x_550_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getUsedHyps___redArg___boxed(lean_object* v_a_551_, lean_object* v_a_552_){
_start:
{
lean_object* v_res_553_; 
v_res_553_ = l_Lean_Meta_Tactic_BVDecide_CegarM_getUsedHyps___redArg(v_a_551_);
lean_dec(v_a_551_);
return v_res_553_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getUsedHyps(lean_object* v_a_554_, lean_object* v_a_555_, lean_object* v_a_556_, lean_object* v_a_557_, lean_object* v_a_558_, lean_object* v_a_559_, lean_object* v_a_560_, lean_object* v_a_561_, lean_object* v_a_562_, lean_object* v_a_563_, lean_object* v_a_564_, lean_object* v_a_565_, lean_object* v_a_566_, lean_object* v_a_567_){
_start:
{
lean_object* v___x_569_; lean_object* v_usedHyps_570_; lean_object* v___x_571_; 
v___x_569_ = lean_st_ref_get(v_a_555_);
v_usedHyps_570_ = lean_ctor_get(v___x_569_, 2);
lean_inc_ref(v_usedHyps_570_);
lean_dec(v___x_569_);
v___x_571_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_571_, 0, v_usedHyps_570_);
return v___x_571_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getUsedHyps___boxed(lean_object* v_a_572_, lean_object* v_a_573_, lean_object* v_a_574_, lean_object* v_a_575_, lean_object* v_a_576_, lean_object* v_a_577_, lean_object* v_a_578_, lean_object* v_a_579_, lean_object* v_a_580_, lean_object* v_a_581_, lean_object* v_a_582_, lean_object* v_a_583_, lean_object* v_a_584_, lean_object* v_a_585_, lean_object* v_a_586_){
_start:
{
lean_object* v_res_587_; 
v_res_587_ = l_Lean_Meta_Tactic_BVDecide_CegarM_getUsedHyps(v_a_572_, v_a_573_, v_a_574_, v_a_575_, v_a_576_, v_a_577_, v_a_578_, v_a_579_, v_a_580_, v_a_581_, v_a_582_, v_a_583_, v_a_584_, v_a_585_);
lean_dec(v_a_585_);
lean_dec_ref(v_a_584_);
lean_dec(v_a_583_);
lean_dec_ref(v_a_582_);
lean_dec(v_a_581_);
lean_dec_ref(v_a_580_);
lean_dec(v_a_579_);
lean_dec_ref(v_a_578_);
lean_dec(v_a_577_);
lean_dec(v_a_576_);
lean_dec_ref(v_a_575_);
lean_dec(v_a_574_);
lean_dec(v_a_573_);
lean_dec_ref(v_a_572_);
return v_res_587_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___redArg(lean_object* v_a_590_){
_start:
{
lean_object* v___x_592_; lean_object* v_satExpr_593_; lean_object* v_hypQueue_594_; lean_object* v_usedHyps_595_; uint8_t v_didChange_596_; lean_object* v_theoryState_597_; lean_object* v_solverTimeBudgetMs_598_; lean_object* v_roundBudget_599_; lean_object* v___x_601_; uint8_t v_isShared_602_; uint8_t v_isSharedCheck_610_; 
v___x_592_ = lean_st_ref_take(v_a_590_);
v_satExpr_593_ = lean_ctor_get(v___x_592_, 0);
v_hypQueue_594_ = lean_ctor_get(v___x_592_, 1);
v_usedHyps_595_ = lean_ctor_get(v___x_592_, 2);
v_didChange_596_ = lean_ctor_get_uint8(v___x_592_, sizeof(void*)*6);
v_theoryState_597_ = lean_ctor_get(v___x_592_, 3);
v_solverTimeBudgetMs_598_ = lean_ctor_get(v___x_592_, 4);
v_roundBudget_599_ = lean_ctor_get(v___x_592_, 5);
v_isSharedCheck_610_ = !lean_is_exclusive(v___x_592_);
if (v_isSharedCheck_610_ == 0)
{
v___x_601_ = v___x_592_;
v_isShared_602_ = v_isSharedCheck_610_;
goto v_resetjp_600_;
}
else
{
lean_inc(v_roundBudget_599_);
lean_inc(v_solverTimeBudgetMs_598_);
lean_inc(v_theoryState_597_);
lean_inc(v_usedHyps_595_);
lean_inc(v_hypQueue_594_);
lean_inc(v_satExpr_593_);
lean_dec(v___x_592_);
v___x_601_ = lean_box(0);
v_isShared_602_ = v_isSharedCheck_610_;
goto v_resetjp_600_;
}
v_resetjp_600_:
{
lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_606_; 
v___x_603_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___redArg___closed__0));
v___x_604_ = l_Array_append___redArg(v_usedHyps_595_, v_hypQueue_594_);
if (v_isShared_602_ == 0)
{
lean_ctor_set(v___x_601_, 2, v___x_604_);
lean_ctor_set(v___x_601_, 1, v___x_603_);
v___x_606_ = v___x_601_;
goto v_reusejp_605_;
}
else
{
lean_object* v_reuseFailAlloc_609_; 
v_reuseFailAlloc_609_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_609_, 0, v_satExpr_593_);
lean_ctor_set(v_reuseFailAlloc_609_, 1, v___x_603_);
lean_ctor_set(v_reuseFailAlloc_609_, 2, v___x_604_);
lean_ctor_set(v_reuseFailAlloc_609_, 3, v_theoryState_597_);
lean_ctor_set(v_reuseFailAlloc_609_, 4, v_solverTimeBudgetMs_598_);
lean_ctor_set(v_reuseFailAlloc_609_, 5, v_roundBudget_599_);
lean_ctor_set_uint8(v_reuseFailAlloc_609_, sizeof(void*)*6, v_didChange_596_);
v___x_606_ = v_reuseFailAlloc_609_;
goto v_reusejp_605_;
}
v_reusejp_605_:
{
lean_object* v___x_607_; lean_object* v___x_608_; 
v___x_607_ = lean_st_ref_put(v_a_590_, v___x_606_);
v___x_608_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_608_, 0, v_hypQueue_594_);
return v___x_608_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___redArg___boxed(lean_object* v_a_611_, lean_object* v_a_612_){
_start:
{
lean_object* v_res_613_; 
v_res_613_ = l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___redArg(v_a_611_);
lean_dec(v_a_611_);
return v_res_613_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps(lean_object* v_a_614_, lean_object* v_a_615_, lean_object* v_a_616_, lean_object* v_a_617_, lean_object* v_a_618_, lean_object* v_a_619_, lean_object* v_a_620_, lean_object* v_a_621_, lean_object* v_a_622_, lean_object* v_a_623_, lean_object* v_a_624_, lean_object* v_a_625_, lean_object* v_a_626_, lean_object* v_a_627_){
_start:
{
lean_object* v___x_629_; lean_object* v_satExpr_630_; lean_object* v_hypQueue_631_; lean_object* v_usedHyps_632_; uint8_t v_didChange_633_; lean_object* v_theoryState_634_; lean_object* v_solverTimeBudgetMs_635_; lean_object* v_roundBudget_636_; lean_object* v___x_638_; uint8_t v_isShared_639_; uint8_t v_isSharedCheck_647_; 
v___x_629_ = lean_st_ref_take(v_a_615_);
v_satExpr_630_ = lean_ctor_get(v___x_629_, 0);
v_hypQueue_631_ = lean_ctor_get(v___x_629_, 1);
v_usedHyps_632_ = lean_ctor_get(v___x_629_, 2);
v_didChange_633_ = lean_ctor_get_uint8(v___x_629_, sizeof(void*)*6);
v_theoryState_634_ = lean_ctor_get(v___x_629_, 3);
v_solverTimeBudgetMs_635_ = lean_ctor_get(v___x_629_, 4);
v_roundBudget_636_ = lean_ctor_get(v___x_629_, 5);
v_isSharedCheck_647_ = !lean_is_exclusive(v___x_629_);
if (v_isSharedCheck_647_ == 0)
{
v___x_638_ = v___x_629_;
v_isShared_639_ = v_isSharedCheck_647_;
goto v_resetjp_637_;
}
else
{
lean_inc(v_roundBudget_636_);
lean_inc(v_solverTimeBudgetMs_635_);
lean_inc(v_theoryState_634_);
lean_inc(v_usedHyps_632_);
lean_inc(v_hypQueue_631_);
lean_inc(v_satExpr_630_);
lean_dec(v___x_629_);
v___x_638_ = lean_box(0);
v_isShared_639_ = v_isSharedCheck_647_;
goto v_resetjp_637_;
}
v_resetjp_637_:
{
lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_643_; 
v___x_640_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___redArg___closed__0));
v___x_641_ = l_Array_append___redArg(v_usedHyps_632_, v_hypQueue_631_);
if (v_isShared_639_ == 0)
{
lean_ctor_set(v___x_638_, 2, v___x_641_);
lean_ctor_set(v___x_638_, 1, v___x_640_);
v___x_643_ = v___x_638_;
goto v_reusejp_642_;
}
else
{
lean_object* v_reuseFailAlloc_646_; 
v_reuseFailAlloc_646_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_646_, 0, v_satExpr_630_);
lean_ctor_set(v_reuseFailAlloc_646_, 1, v___x_640_);
lean_ctor_set(v_reuseFailAlloc_646_, 2, v___x_641_);
lean_ctor_set(v_reuseFailAlloc_646_, 3, v_theoryState_634_);
lean_ctor_set(v_reuseFailAlloc_646_, 4, v_solverTimeBudgetMs_635_);
lean_ctor_set(v_reuseFailAlloc_646_, 5, v_roundBudget_636_);
lean_ctor_set_uint8(v_reuseFailAlloc_646_, sizeof(void*)*6, v_didChange_633_);
v___x_643_ = v_reuseFailAlloc_646_;
goto v_reusejp_642_;
}
v_reusejp_642_:
{
lean_object* v___x_644_; lean_object* v___x_645_; 
v___x_644_ = lean_st_ref_put(v_a_615_, v___x_643_);
v___x_645_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_645_, 0, v_hypQueue_631_);
return v___x_645_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___boxed(lean_object* v_a_648_, lean_object* v_a_649_, lean_object* v_a_650_, lean_object* v_a_651_, lean_object* v_a_652_, lean_object* v_a_653_, lean_object* v_a_654_, lean_object* v_a_655_, lean_object* v_a_656_, lean_object* v_a_657_, lean_object* v_a_658_, lean_object* v_a_659_, lean_object* v_a_660_, lean_object* v_a_661_, lean_object* v_a_662_){
_start:
{
lean_object* v_res_663_; 
v_res_663_ = l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps(v_a_648_, v_a_649_, v_a_650_, v_a_651_, v_a_652_, v_a_653_, v_a_654_, v_a_655_, v_a_656_, v_a_657_, v_a_658_, v_a_659_, v_a_660_, v_a_661_);
lean_dec(v_a_661_);
lean_dec_ref(v_a_660_);
lean_dec(v_a_659_);
lean_dec_ref(v_a_658_);
lean_dec(v_a_657_);
lean_dec_ref(v_a_656_);
lean_dec(v_a_655_);
lean_dec_ref(v_a_654_);
lean_dec(v_a_653_);
lean_dec(v_a_652_);
lean_dec_ref(v_a_651_);
lean_dec(v_a_650_);
lean_dec(v_a_649_);
lean_dec_ref(v_a_648_);
return v_res_663_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getTacticContext___redArg(lean_object* v_a_664_){
_start:
{
lean_object* v_tacticContext_666_; lean_object* v___x_667_; 
v_tacticContext_666_ = lean_ctor_get(v_a_664_, 2);
lean_inc_ref(v_tacticContext_666_);
v___x_667_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_667_, 0, v_tacticContext_666_);
return v___x_667_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getTacticContext___redArg___boxed(lean_object* v_a_668_, lean_object* v_a_669_){
_start:
{
lean_object* v_res_670_; 
v_res_670_ = l_Lean_Meta_Tactic_BVDecide_CegarM_getTacticContext___redArg(v_a_668_);
lean_dec_ref(v_a_668_);
return v_res_670_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getTacticContext(lean_object* v_a_671_, lean_object* v_a_672_, lean_object* v_a_673_, lean_object* v_a_674_, lean_object* v_a_675_, lean_object* v_a_676_, lean_object* v_a_677_, lean_object* v_a_678_, lean_object* v_a_679_, lean_object* v_a_680_, lean_object* v_a_681_, lean_object* v_a_682_, lean_object* v_a_683_, lean_object* v_a_684_){
_start:
{
lean_object* v_tacticContext_686_; lean_object* v___x_687_; 
v_tacticContext_686_ = lean_ctor_get(v_a_671_, 2);
lean_inc_ref(v_tacticContext_686_);
v___x_687_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_687_, 0, v_tacticContext_686_);
return v___x_687_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getTacticContext___boxed(lean_object* v_a_688_, lean_object* v_a_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_, lean_object* v_a_693_, lean_object* v_a_694_, lean_object* v_a_695_, lean_object* v_a_696_, lean_object* v_a_697_, lean_object* v_a_698_, lean_object* v_a_699_, lean_object* v_a_700_, lean_object* v_a_701_, lean_object* v_a_702_){
_start:
{
lean_object* v_res_703_; 
v_res_703_ = l_Lean_Meta_Tactic_BVDecide_CegarM_getTacticContext(v_a_688_, v_a_689_, v_a_690_, v_a_691_, v_a_692_, v_a_693_, v_a_694_, v_a_695_, v_a_696_, v_a_697_, v_a_698_, v_a_699_, v_a_700_, v_a_701_);
lean_dec(v_a_701_);
lean_dec_ref(v_a_700_);
lean_dec(v_a_699_);
lean_dec_ref(v_a_698_);
lean_dec(v_a_697_);
lean_dec_ref(v_a_696_);
lean_dec(v_a_695_);
lean_dec_ref(v_a_694_);
lean_dec(v_a_693_);
lean_dec(v_a_692_);
lean_dec_ref(v_a_691_);
lean_dec(v_a_690_);
lean_dec(v_a_689_);
lean_dec_ref(v_a_688_);
return v_res_703_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_hasRefinementProcedures___redArg(lean_object* v_a_704_){
_start:
{
lean_object* v_tacticContext_706_; lean_object* v_config_707_; uint8_t v_uf_708_; 
v_tacticContext_706_ = lean_ctor_get(v_a_704_, 2);
v_config_707_ = lean_ctor_get(v_tacticContext_706_, 5);
v_uf_708_ = lean_ctor_get_uint8(v_config_707_, sizeof(void*)*3 + 11);
if (v_uf_708_ == 0)
{
uint8_t v_epr_709_; lean_object* v___x_710_; lean_object* v___x_711_; 
v_epr_709_ = lean_ctor_get_uint8(v_config_707_, sizeof(void*)*3 + 12);
v___x_710_ = lean_box(v_epr_709_);
v___x_711_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_711_, 0, v___x_710_);
return v___x_711_;
}
else
{
lean_object* v___x_712_; lean_object* v___x_713_; 
v___x_712_ = lean_box(v_uf_708_);
v___x_713_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_713_, 0, v___x_712_);
return v___x_713_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_hasRefinementProcedures___redArg___boxed(lean_object* v_a_714_, lean_object* v_a_715_){
_start:
{
lean_object* v_res_716_; 
v_res_716_ = l_Lean_Meta_Tactic_BVDecide_CegarM_hasRefinementProcedures___redArg(v_a_714_);
lean_dec_ref(v_a_714_);
return v_res_716_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_hasRefinementProcedures(lean_object* v_a_717_, lean_object* v_a_718_, lean_object* v_a_719_, lean_object* v_a_720_, lean_object* v_a_721_, lean_object* v_a_722_, lean_object* v_a_723_, lean_object* v_a_724_, lean_object* v_a_725_, lean_object* v_a_726_, lean_object* v_a_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_){
_start:
{
lean_object* v_tacticContext_732_; lean_object* v_config_733_; uint8_t v_uf_734_; 
v_tacticContext_732_ = lean_ctor_get(v_a_717_, 2);
v_config_733_ = lean_ctor_get(v_tacticContext_732_, 5);
v_uf_734_ = lean_ctor_get_uint8(v_config_733_, sizeof(void*)*3 + 11);
if (v_uf_734_ == 0)
{
uint8_t v_epr_735_; lean_object* v___x_736_; lean_object* v___x_737_; 
v_epr_735_ = lean_ctor_get_uint8(v_config_733_, sizeof(void*)*3 + 12);
v___x_736_ = lean_box(v_epr_735_);
v___x_737_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_737_, 0, v___x_736_);
return v___x_737_;
}
else
{
lean_object* v___x_738_; lean_object* v___x_739_; 
v___x_738_ = lean_box(v_uf_734_);
v___x_739_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_739_, 0, v___x_738_);
return v___x_739_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_hasRefinementProcedures___boxed(lean_object* v_a_740_, lean_object* v_a_741_, lean_object* v_a_742_, lean_object* v_a_743_, lean_object* v_a_744_, lean_object* v_a_745_, lean_object* v_a_746_, lean_object* v_a_747_, lean_object* v_a_748_, lean_object* v_a_749_, lean_object* v_a_750_, lean_object* v_a_751_, lean_object* v_a_752_, lean_object* v_a_753_, lean_object* v_a_754_){
_start:
{
lean_object* v_res_755_; 
v_res_755_ = l_Lean_Meta_Tactic_BVDecide_CegarM_hasRefinementProcedures(v_a_740_, v_a_741_, v_a_742_, v_a_743_, v_a_744_, v_a_745_, v_a_746_, v_a_747_, v_a_748_, v_a_749_, v_a_750_, v_a_751_, v_a_752_, v_a_753_);
lean_dec(v_a_753_);
lean_dec_ref(v_a_752_);
lean_dec(v_a_751_);
lean_dec_ref(v_a_750_);
lean_dec(v_a_749_);
lean_dec_ref(v_a_748_);
lean_dec(v_a_747_);
lean_dec_ref(v_a_746_);
lean_dec(v_a_745_);
lean_dec(v_a_744_);
lean_dec_ref(v_a_743_);
lean_dec(v_a_742_);
lean_dec(v_a_741_);
lean_dec_ref(v_a_740_);
return v_res_755_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_consumeSolverTime___redArg(lean_object* v_ms_756_, lean_object* v_a_757_){
_start:
{
lean_object* v___x_759_; lean_object* v_satExpr_760_; lean_object* v_hypQueue_761_; lean_object* v_usedHyps_762_; uint8_t v_didChange_763_; lean_object* v_theoryState_764_; lean_object* v_solverTimeBudgetMs_765_; lean_object* v_roundBudget_766_; lean_object* v___x_768_; uint8_t v_isShared_769_; uint8_t v_isSharedCheck_777_; 
v___x_759_ = lean_st_ref_take(v_a_757_);
v_satExpr_760_ = lean_ctor_get(v___x_759_, 0);
v_hypQueue_761_ = lean_ctor_get(v___x_759_, 1);
v_usedHyps_762_ = lean_ctor_get(v___x_759_, 2);
v_didChange_763_ = lean_ctor_get_uint8(v___x_759_, sizeof(void*)*6);
v_theoryState_764_ = lean_ctor_get(v___x_759_, 3);
v_solverTimeBudgetMs_765_ = lean_ctor_get(v___x_759_, 4);
v_roundBudget_766_ = lean_ctor_get(v___x_759_, 5);
v_isSharedCheck_777_ = !lean_is_exclusive(v___x_759_);
if (v_isSharedCheck_777_ == 0)
{
v___x_768_ = v___x_759_;
v_isShared_769_ = v_isSharedCheck_777_;
goto v_resetjp_767_;
}
else
{
lean_inc(v_roundBudget_766_);
lean_inc(v_solverTimeBudgetMs_765_);
lean_inc(v_theoryState_764_);
lean_inc(v_usedHyps_762_);
lean_inc(v_hypQueue_761_);
lean_inc(v_satExpr_760_);
lean_dec(v___x_759_);
v___x_768_ = lean_box(0);
v_isShared_769_ = v_isSharedCheck_777_;
goto v_resetjp_767_;
}
v_resetjp_767_:
{
lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_773_; 
v___x_770_ = lean_box(0);
v___x_771_ = lean_nat_sub(v_solverTimeBudgetMs_765_, v_ms_756_);
lean_dec(v_solverTimeBudgetMs_765_);
if (v_isShared_769_ == 0)
{
lean_ctor_set(v___x_768_, 4, v___x_771_);
v___x_773_ = v___x_768_;
goto v_reusejp_772_;
}
else
{
lean_object* v_reuseFailAlloc_776_; 
v_reuseFailAlloc_776_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_776_, 0, v_satExpr_760_);
lean_ctor_set(v_reuseFailAlloc_776_, 1, v_hypQueue_761_);
lean_ctor_set(v_reuseFailAlloc_776_, 2, v_usedHyps_762_);
lean_ctor_set(v_reuseFailAlloc_776_, 3, v_theoryState_764_);
lean_ctor_set(v_reuseFailAlloc_776_, 4, v___x_771_);
lean_ctor_set(v_reuseFailAlloc_776_, 5, v_roundBudget_766_);
lean_ctor_set_uint8(v_reuseFailAlloc_776_, sizeof(void*)*6, v_didChange_763_);
v___x_773_ = v_reuseFailAlloc_776_;
goto v_reusejp_772_;
}
v_reusejp_772_:
{
lean_object* v___x_774_; lean_object* v___x_775_; 
v___x_774_ = lean_st_ref_put(v_a_757_, v___x_773_);
v___x_775_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_775_, 0, v___x_770_);
return v___x_775_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_consumeSolverTime___redArg___boxed(lean_object* v_ms_778_, lean_object* v_a_779_, lean_object* v_a_780_){
_start:
{
lean_object* v_res_781_; 
v_res_781_ = l_Lean_Meta_Tactic_BVDecide_CegarM_consumeSolverTime___redArg(v_ms_778_, v_a_779_);
lean_dec(v_a_779_);
lean_dec(v_ms_778_);
return v_res_781_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_consumeSolverTime(lean_object* v_ms_782_, lean_object* v_a_783_, lean_object* v_a_784_, lean_object* v_a_785_, lean_object* v_a_786_, lean_object* v_a_787_, lean_object* v_a_788_, lean_object* v_a_789_, lean_object* v_a_790_, lean_object* v_a_791_, lean_object* v_a_792_, lean_object* v_a_793_, lean_object* v_a_794_, lean_object* v_a_795_, lean_object* v_a_796_){
_start:
{
lean_object* v___x_798_; lean_object* v_satExpr_799_; lean_object* v_hypQueue_800_; lean_object* v_usedHyps_801_; uint8_t v_didChange_802_; lean_object* v_theoryState_803_; lean_object* v_solverTimeBudgetMs_804_; lean_object* v_roundBudget_805_; lean_object* v___x_807_; uint8_t v_isShared_808_; uint8_t v_isSharedCheck_816_; 
v___x_798_ = lean_st_ref_take(v_a_784_);
v_satExpr_799_ = lean_ctor_get(v___x_798_, 0);
v_hypQueue_800_ = lean_ctor_get(v___x_798_, 1);
v_usedHyps_801_ = lean_ctor_get(v___x_798_, 2);
v_didChange_802_ = lean_ctor_get_uint8(v___x_798_, sizeof(void*)*6);
v_theoryState_803_ = lean_ctor_get(v___x_798_, 3);
v_solverTimeBudgetMs_804_ = lean_ctor_get(v___x_798_, 4);
v_roundBudget_805_ = lean_ctor_get(v___x_798_, 5);
v_isSharedCheck_816_ = !lean_is_exclusive(v___x_798_);
if (v_isSharedCheck_816_ == 0)
{
v___x_807_ = v___x_798_;
v_isShared_808_ = v_isSharedCheck_816_;
goto v_resetjp_806_;
}
else
{
lean_inc(v_roundBudget_805_);
lean_inc(v_solverTimeBudgetMs_804_);
lean_inc(v_theoryState_803_);
lean_inc(v_usedHyps_801_);
lean_inc(v_hypQueue_800_);
lean_inc(v_satExpr_799_);
lean_dec(v___x_798_);
v___x_807_ = lean_box(0);
v_isShared_808_ = v_isSharedCheck_816_;
goto v_resetjp_806_;
}
v_resetjp_806_:
{
lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_812_; 
v___x_809_ = lean_box(0);
v___x_810_ = lean_nat_sub(v_solverTimeBudgetMs_804_, v_ms_782_);
lean_dec(v_solverTimeBudgetMs_804_);
if (v_isShared_808_ == 0)
{
lean_ctor_set(v___x_807_, 4, v___x_810_);
v___x_812_ = v___x_807_;
goto v_reusejp_811_;
}
else
{
lean_object* v_reuseFailAlloc_815_; 
v_reuseFailAlloc_815_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_815_, 0, v_satExpr_799_);
lean_ctor_set(v_reuseFailAlloc_815_, 1, v_hypQueue_800_);
lean_ctor_set(v_reuseFailAlloc_815_, 2, v_usedHyps_801_);
lean_ctor_set(v_reuseFailAlloc_815_, 3, v_theoryState_803_);
lean_ctor_set(v_reuseFailAlloc_815_, 4, v___x_810_);
lean_ctor_set(v_reuseFailAlloc_815_, 5, v_roundBudget_805_);
lean_ctor_set_uint8(v_reuseFailAlloc_815_, sizeof(void*)*6, v_didChange_802_);
v___x_812_ = v_reuseFailAlloc_815_;
goto v_reusejp_811_;
}
v_reusejp_811_:
{
lean_object* v___x_813_; lean_object* v___x_814_; 
v___x_813_ = lean_st_ref_put(v_a_784_, v___x_812_);
v___x_814_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_814_, 0, v___x_809_);
return v___x_814_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_consumeSolverTime___boxed(lean_object* v_ms_817_, lean_object* v_a_818_, lean_object* v_a_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_a_822_, lean_object* v_a_823_, lean_object* v_a_824_, lean_object* v_a_825_, lean_object* v_a_826_, lean_object* v_a_827_, lean_object* v_a_828_, lean_object* v_a_829_, lean_object* v_a_830_, lean_object* v_a_831_, lean_object* v_a_832_){
_start:
{
lean_object* v_res_833_; 
v_res_833_ = l_Lean_Meta_Tactic_BVDecide_CegarM_consumeSolverTime(v_ms_817_, v_a_818_, v_a_819_, v_a_820_, v_a_821_, v_a_822_, v_a_823_, v_a_824_, v_a_825_, v_a_826_, v_a_827_, v_a_828_, v_a_829_, v_a_830_, v_a_831_);
lean_dec(v_a_831_);
lean_dec_ref(v_a_830_);
lean_dec(v_a_829_);
lean_dec_ref(v_a_828_);
lean_dec(v_a_827_);
lean_dec_ref(v_a_826_);
lean_dec(v_a_825_);
lean_dec_ref(v_a_824_);
lean_dec(v_a_823_);
lean_dec(v_a_822_);
lean_dec_ref(v_a_821_);
lean_dec(v_a_820_);
lean_dec(v_a_819_);
lean_dec_ref(v_a_818_);
lean_dec(v_ms_817_);
return v_res_833_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getSolverTime___redArg(lean_object* v_a_834_){
_start:
{
lean_object* v___x_836_; lean_object* v_solverTimeBudgetMs_837_; lean_object* v___x_838_; 
v___x_836_ = lean_st_ref_get(v_a_834_);
v_solverTimeBudgetMs_837_ = lean_ctor_get(v___x_836_, 4);
lean_inc(v_solverTimeBudgetMs_837_);
lean_dec(v___x_836_);
v___x_838_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_838_, 0, v_solverTimeBudgetMs_837_);
return v___x_838_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getSolverTime___redArg___boxed(lean_object* v_a_839_, lean_object* v_a_840_){
_start:
{
lean_object* v_res_841_; 
v_res_841_ = l_Lean_Meta_Tactic_BVDecide_CegarM_getSolverTime___redArg(v_a_839_);
lean_dec(v_a_839_);
return v_res_841_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getSolverTime(lean_object* v_a_842_, lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_, lean_object* v_a_846_, lean_object* v_a_847_, lean_object* v_a_848_, lean_object* v_a_849_, lean_object* v_a_850_, lean_object* v_a_851_, lean_object* v_a_852_, lean_object* v_a_853_, lean_object* v_a_854_, lean_object* v_a_855_){
_start:
{
lean_object* v___x_857_; lean_object* v_solverTimeBudgetMs_858_; lean_object* v___x_859_; 
v___x_857_ = lean_st_ref_get(v_a_843_);
v_solverTimeBudgetMs_858_ = lean_ctor_get(v___x_857_, 4);
lean_inc(v_solverTimeBudgetMs_858_);
lean_dec(v___x_857_);
v___x_859_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_859_, 0, v_solverTimeBudgetMs_858_);
return v___x_859_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getSolverTime___boxed(lean_object* v_a_860_, lean_object* v_a_861_, lean_object* v_a_862_, lean_object* v_a_863_, lean_object* v_a_864_, lean_object* v_a_865_, lean_object* v_a_866_, lean_object* v_a_867_, lean_object* v_a_868_, lean_object* v_a_869_, lean_object* v_a_870_, lean_object* v_a_871_, lean_object* v_a_872_, lean_object* v_a_873_, lean_object* v_a_874_){
_start:
{
lean_object* v_res_875_; 
v_res_875_ = l_Lean_Meta_Tactic_BVDecide_CegarM_getSolverTime(v_a_860_, v_a_861_, v_a_862_, v_a_863_, v_a_864_, v_a_865_, v_a_866_, v_a_867_, v_a_868_, v_a_869_, v_a_870_, v_a_871_, v_a_872_, v_a_873_);
lean_dec(v_a_873_);
lean_dec_ref(v_a_872_);
lean_dec(v_a_871_);
lean_dec_ref(v_a_870_);
lean_dec(v_a_869_);
lean_dec_ref(v_a_868_);
lean_dec(v_a_867_);
lean_dec_ref(v_a_866_);
lean_dec(v_a_865_);
lean_dec(v_a_864_);
lean_dec_ref(v_a_863_);
lean_dec(v_a_862_);
lean_dec(v_a_861_);
lean_dec_ref(v_a_860_);
return v_res_875_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_consumeRound___redArg(lean_object* v_a_876_){
_start:
{
lean_object* v___x_878_; lean_object* v_satExpr_879_; lean_object* v_hypQueue_880_; lean_object* v_usedHyps_881_; uint8_t v_didChange_882_; lean_object* v_theoryState_883_; lean_object* v_solverTimeBudgetMs_884_; lean_object* v_roundBudget_885_; lean_object* v___x_887_; uint8_t v_isShared_888_; uint8_t v_isSharedCheck_897_; 
v___x_878_ = lean_st_ref_take(v_a_876_);
v_satExpr_879_ = lean_ctor_get(v___x_878_, 0);
v_hypQueue_880_ = lean_ctor_get(v___x_878_, 1);
v_usedHyps_881_ = lean_ctor_get(v___x_878_, 2);
v_didChange_882_ = lean_ctor_get_uint8(v___x_878_, sizeof(void*)*6);
v_theoryState_883_ = lean_ctor_get(v___x_878_, 3);
v_solverTimeBudgetMs_884_ = lean_ctor_get(v___x_878_, 4);
v_roundBudget_885_ = lean_ctor_get(v___x_878_, 5);
v_isSharedCheck_897_ = !lean_is_exclusive(v___x_878_);
if (v_isSharedCheck_897_ == 0)
{
v___x_887_ = v___x_878_;
v_isShared_888_ = v_isSharedCheck_897_;
goto v_resetjp_886_;
}
else
{
lean_inc(v_roundBudget_885_);
lean_inc(v_solverTimeBudgetMs_884_);
lean_inc(v_theoryState_883_);
lean_inc(v_usedHyps_881_);
lean_inc(v_hypQueue_880_);
lean_inc(v_satExpr_879_);
lean_dec(v___x_878_);
v___x_887_ = lean_box(0);
v_isShared_888_ = v_isSharedCheck_897_;
goto v_resetjp_886_;
}
v_resetjp_886_:
{
lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_893_; 
v___x_889_ = lean_box(0);
v___x_890_ = lean_unsigned_to_nat(1u);
v___x_891_ = lean_nat_sub(v_roundBudget_885_, v___x_890_);
lean_dec(v_roundBudget_885_);
if (v_isShared_888_ == 0)
{
lean_ctor_set(v___x_887_, 5, v___x_891_);
v___x_893_ = v___x_887_;
goto v_reusejp_892_;
}
else
{
lean_object* v_reuseFailAlloc_896_; 
v_reuseFailAlloc_896_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_896_, 0, v_satExpr_879_);
lean_ctor_set(v_reuseFailAlloc_896_, 1, v_hypQueue_880_);
lean_ctor_set(v_reuseFailAlloc_896_, 2, v_usedHyps_881_);
lean_ctor_set(v_reuseFailAlloc_896_, 3, v_theoryState_883_);
lean_ctor_set(v_reuseFailAlloc_896_, 4, v_solverTimeBudgetMs_884_);
lean_ctor_set(v_reuseFailAlloc_896_, 5, v___x_891_);
lean_ctor_set_uint8(v_reuseFailAlloc_896_, sizeof(void*)*6, v_didChange_882_);
v___x_893_ = v_reuseFailAlloc_896_;
goto v_reusejp_892_;
}
v_reusejp_892_:
{
lean_object* v___x_894_; lean_object* v___x_895_; 
v___x_894_ = lean_st_ref_put(v_a_876_, v___x_893_);
v___x_895_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_895_, 0, v___x_889_);
return v___x_895_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_consumeRound___redArg___boxed(lean_object* v_a_898_, lean_object* v_a_899_){
_start:
{
lean_object* v_res_900_; 
v_res_900_ = l_Lean_Meta_Tactic_BVDecide_CegarM_consumeRound___redArg(v_a_898_);
lean_dec(v_a_898_);
return v_res_900_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_consumeRound(lean_object* v_a_901_, lean_object* v_a_902_, lean_object* v_a_903_, lean_object* v_a_904_, lean_object* v_a_905_, lean_object* v_a_906_, lean_object* v_a_907_, lean_object* v_a_908_, lean_object* v_a_909_, lean_object* v_a_910_, lean_object* v_a_911_, lean_object* v_a_912_, lean_object* v_a_913_, lean_object* v_a_914_){
_start:
{
lean_object* v___x_916_; lean_object* v_satExpr_917_; lean_object* v_hypQueue_918_; lean_object* v_usedHyps_919_; uint8_t v_didChange_920_; lean_object* v_theoryState_921_; lean_object* v_solverTimeBudgetMs_922_; lean_object* v_roundBudget_923_; lean_object* v___x_925_; uint8_t v_isShared_926_; uint8_t v_isSharedCheck_935_; 
v___x_916_ = lean_st_ref_take(v_a_902_);
v_satExpr_917_ = lean_ctor_get(v___x_916_, 0);
v_hypQueue_918_ = lean_ctor_get(v___x_916_, 1);
v_usedHyps_919_ = lean_ctor_get(v___x_916_, 2);
v_didChange_920_ = lean_ctor_get_uint8(v___x_916_, sizeof(void*)*6);
v_theoryState_921_ = lean_ctor_get(v___x_916_, 3);
v_solverTimeBudgetMs_922_ = lean_ctor_get(v___x_916_, 4);
v_roundBudget_923_ = lean_ctor_get(v___x_916_, 5);
v_isSharedCheck_935_ = !lean_is_exclusive(v___x_916_);
if (v_isSharedCheck_935_ == 0)
{
v___x_925_ = v___x_916_;
v_isShared_926_ = v_isSharedCheck_935_;
goto v_resetjp_924_;
}
else
{
lean_inc(v_roundBudget_923_);
lean_inc(v_solverTimeBudgetMs_922_);
lean_inc(v_theoryState_921_);
lean_inc(v_usedHyps_919_);
lean_inc(v_hypQueue_918_);
lean_inc(v_satExpr_917_);
lean_dec(v___x_916_);
v___x_925_ = lean_box(0);
v_isShared_926_ = v_isSharedCheck_935_;
goto v_resetjp_924_;
}
v_resetjp_924_:
{
lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_931_; 
v___x_927_ = lean_box(0);
v___x_928_ = lean_unsigned_to_nat(1u);
v___x_929_ = lean_nat_sub(v_roundBudget_923_, v___x_928_);
lean_dec(v_roundBudget_923_);
if (v_isShared_926_ == 0)
{
lean_ctor_set(v___x_925_, 5, v___x_929_);
v___x_931_ = v___x_925_;
goto v_reusejp_930_;
}
else
{
lean_object* v_reuseFailAlloc_934_; 
v_reuseFailAlloc_934_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_934_, 0, v_satExpr_917_);
lean_ctor_set(v_reuseFailAlloc_934_, 1, v_hypQueue_918_);
lean_ctor_set(v_reuseFailAlloc_934_, 2, v_usedHyps_919_);
lean_ctor_set(v_reuseFailAlloc_934_, 3, v_theoryState_921_);
lean_ctor_set(v_reuseFailAlloc_934_, 4, v_solverTimeBudgetMs_922_);
lean_ctor_set(v_reuseFailAlloc_934_, 5, v___x_929_);
lean_ctor_set_uint8(v_reuseFailAlloc_934_, sizeof(void*)*6, v_didChange_920_);
v___x_931_ = v_reuseFailAlloc_934_;
goto v_reusejp_930_;
}
v_reusejp_930_:
{
lean_object* v___x_932_; lean_object* v___x_933_; 
v___x_932_ = lean_st_ref_put(v_a_902_, v___x_931_);
v___x_933_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_933_, 0, v___x_927_);
return v___x_933_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_consumeRound___boxed(lean_object* v_a_936_, lean_object* v_a_937_, lean_object* v_a_938_, lean_object* v_a_939_, lean_object* v_a_940_, lean_object* v_a_941_, lean_object* v_a_942_, lean_object* v_a_943_, lean_object* v_a_944_, lean_object* v_a_945_, lean_object* v_a_946_, lean_object* v_a_947_, lean_object* v_a_948_, lean_object* v_a_949_, lean_object* v_a_950_){
_start:
{
lean_object* v_res_951_; 
v_res_951_ = l_Lean_Meta_Tactic_BVDecide_CegarM_consumeRound(v_a_936_, v_a_937_, v_a_938_, v_a_939_, v_a_940_, v_a_941_, v_a_942_, v_a_943_, v_a_944_, v_a_945_, v_a_946_, v_a_947_, v_a_948_, v_a_949_);
lean_dec(v_a_949_);
lean_dec_ref(v_a_948_);
lean_dec(v_a_947_);
lean_dec_ref(v_a_946_);
lean_dec(v_a_945_);
lean_dec_ref(v_a_944_);
lean_dec(v_a_943_);
lean_dec_ref(v_a_942_);
lean_dec(v_a_941_);
lean_dec(v_a_940_);
lean_dec_ref(v_a_939_);
lean_dec(v_a_938_);
lean_dec(v_a_937_);
lean_dec_ref(v_a_936_);
return v_res_951_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getRounds___redArg(lean_object* v_a_952_){
_start:
{
lean_object* v___x_954_; lean_object* v_roundBudget_955_; lean_object* v___x_956_; 
v___x_954_ = lean_st_ref_get(v_a_952_);
v_roundBudget_955_ = lean_ctor_get(v___x_954_, 5);
lean_inc(v_roundBudget_955_);
lean_dec(v___x_954_);
v___x_956_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_956_, 0, v_roundBudget_955_);
return v___x_956_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getRounds___redArg___boxed(lean_object* v_a_957_, lean_object* v_a_958_){
_start:
{
lean_object* v_res_959_; 
v_res_959_ = l_Lean_Meta_Tactic_BVDecide_CegarM_getRounds___redArg(v_a_957_);
lean_dec(v_a_957_);
return v_res_959_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getRounds(lean_object* v_a_960_, lean_object* v_a_961_, lean_object* v_a_962_, lean_object* v_a_963_, lean_object* v_a_964_, lean_object* v_a_965_, lean_object* v_a_966_, lean_object* v_a_967_, lean_object* v_a_968_, lean_object* v_a_969_, lean_object* v_a_970_, lean_object* v_a_971_, lean_object* v_a_972_, lean_object* v_a_973_){
_start:
{
lean_object* v___x_975_; lean_object* v_roundBudget_976_; lean_object* v___x_977_; 
v___x_975_ = lean_st_ref_get(v_a_961_);
v_roundBudget_976_ = lean_ctor_get(v___x_975_, 5);
lean_inc(v_roundBudget_976_);
lean_dec(v___x_975_);
v___x_977_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_977_, 0, v_roundBudget_976_);
return v___x_977_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getRounds___boxed(lean_object* v_a_978_, lean_object* v_a_979_, lean_object* v_a_980_, lean_object* v_a_981_, lean_object* v_a_982_, lean_object* v_a_983_, lean_object* v_a_984_, lean_object* v_a_985_, lean_object* v_a_986_, lean_object* v_a_987_, lean_object* v_a_988_, lean_object* v_a_989_, lean_object* v_a_990_, lean_object* v_a_991_, lean_object* v_a_992_){
_start:
{
lean_object* v_res_993_; 
v_res_993_ = l_Lean_Meta_Tactic_BVDecide_CegarM_getRounds(v_a_978_, v_a_979_, v_a_980_, v_a_981_, v_a_982_, v_a_983_, v_a_984_, v_a_985_, v_a_986_, v_a_987_, v_a_988_, v_a_989_, v_a_990_, v_a_991_);
lean_dec(v_a_991_);
lean_dec_ref(v_a_990_);
lean_dec(v_a_989_);
lean_dec_ref(v_a_988_);
lean_dec(v_a_987_);
lean_dec_ref(v_a_986_);
lean_dec(v_a_985_);
lean_dec_ref(v_a_984_);
lean_dec(v_a_983_);
lean_dec(v_a_982_);
lean_dec_ref(v_a_981_);
lean_dec(v_a_980_);
lean_dec(v_a_979_);
lean_dec_ref(v_a_978_);
return v_res_993_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_takePreProcessCaches___redArg(lean_object* v_a_994_){
_start:
{
lean_object* v___x_996_; lean_object* v_theoryState_997_; lean_object* v_satExpr_998_; lean_object* v_hypQueue_999_; lean_object* v_usedHyps_1000_; uint8_t v_didChange_1001_; lean_object* v_solverTimeBudgetMs_1002_; lean_object* v_roundBudget_1003_; lean_object* v___x_1005_; uint8_t v_isShared_1006_; uint8_t v_isSharedCheck_1025_; 
v___x_996_ = lean_st_ref_take(v_a_994_);
v_theoryState_997_ = lean_ctor_get(v___x_996_, 3);
v_satExpr_998_ = lean_ctor_get(v___x_996_, 0);
v_hypQueue_999_ = lean_ctor_get(v___x_996_, 1);
v_usedHyps_1000_ = lean_ctor_get(v___x_996_, 2);
v_didChange_1001_ = lean_ctor_get_uint8(v___x_996_, sizeof(void*)*6);
v_solverTimeBudgetMs_1002_ = lean_ctor_get(v___x_996_, 4);
v_roundBudget_1003_ = lean_ctor_get(v___x_996_, 5);
v_isSharedCheck_1025_ = !lean_is_exclusive(v___x_996_);
if (v_isSharedCheck_1025_ == 0)
{
v___x_1005_ = v___x_996_;
v_isShared_1006_ = v_isSharedCheck_1025_;
goto v_resetjp_1004_;
}
else
{
lean_inc(v_roundBudget_1003_);
lean_inc(v_solverTimeBudgetMs_1002_);
lean_inc(v_theoryState_997_);
lean_inc(v_usedHyps_1000_);
lean_inc(v_hypQueue_999_);
lean_inc(v_satExpr_998_);
lean_dec(v___x_996_);
v___x_1005_ = lean_box(0);
v_isShared_1006_ = v_isSharedCheck_1025_;
goto v_resetjp_1004_;
}
v_resetjp_1004_:
{
lean_object* v_funState_1007_; lean_object* v_bitvecState_1008_; lean_object* v_eprState_1009_; lean_object* v_preprocessCaches_1010_; lean_object* v_satSolver_1011_; lean_object* v___x_1013_; uint8_t v_isShared_1014_; uint8_t v_isSharedCheck_1024_; 
v_funState_1007_ = lean_ctor_get(v_theoryState_997_, 0);
v_bitvecState_1008_ = lean_ctor_get(v_theoryState_997_, 1);
v_eprState_1009_ = lean_ctor_get(v_theoryState_997_, 2);
v_preprocessCaches_1010_ = lean_ctor_get(v_theoryState_997_, 3);
v_satSolver_1011_ = lean_ctor_get(v_theoryState_997_, 4);
v_isSharedCheck_1024_ = !lean_is_exclusive(v_theoryState_997_);
if (v_isSharedCheck_1024_ == 0)
{
v___x_1013_ = v_theoryState_997_;
v_isShared_1014_ = v_isSharedCheck_1024_;
goto v_resetjp_1012_;
}
else
{
lean_inc(v_satSolver_1011_);
lean_inc(v_preprocessCaches_1010_);
lean_inc(v_eprState_1009_);
lean_inc(v_bitvecState_1008_);
lean_inc(v_funState_1007_);
lean_dec(v_theoryState_997_);
v___x_1013_ = lean_box(0);
v_isShared_1014_ = v_isSharedCheck_1024_;
goto v_resetjp_1012_;
}
v_resetjp_1012_:
{
lean_object* v___x_1015_; lean_object* v___x_1017_; 
v___x_1015_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6);
if (v_isShared_1014_ == 0)
{
lean_ctor_set(v___x_1013_, 3, v___x_1015_);
v___x_1017_ = v___x_1013_;
goto v_reusejp_1016_;
}
else
{
lean_object* v_reuseFailAlloc_1023_; 
v_reuseFailAlloc_1023_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1023_, 0, v_funState_1007_);
lean_ctor_set(v_reuseFailAlloc_1023_, 1, v_bitvecState_1008_);
lean_ctor_set(v_reuseFailAlloc_1023_, 2, v_eprState_1009_);
lean_ctor_set(v_reuseFailAlloc_1023_, 3, v___x_1015_);
lean_ctor_set(v_reuseFailAlloc_1023_, 4, v_satSolver_1011_);
v___x_1017_ = v_reuseFailAlloc_1023_;
goto v_reusejp_1016_;
}
v_reusejp_1016_:
{
lean_object* v___x_1019_; 
if (v_isShared_1006_ == 0)
{
lean_ctor_set(v___x_1005_, 3, v___x_1017_);
v___x_1019_ = v___x_1005_;
goto v_reusejp_1018_;
}
else
{
lean_object* v_reuseFailAlloc_1022_; 
v_reuseFailAlloc_1022_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1022_, 0, v_satExpr_998_);
lean_ctor_set(v_reuseFailAlloc_1022_, 1, v_hypQueue_999_);
lean_ctor_set(v_reuseFailAlloc_1022_, 2, v_usedHyps_1000_);
lean_ctor_set(v_reuseFailAlloc_1022_, 3, v___x_1017_);
lean_ctor_set(v_reuseFailAlloc_1022_, 4, v_solverTimeBudgetMs_1002_);
lean_ctor_set(v_reuseFailAlloc_1022_, 5, v_roundBudget_1003_);
lean_ctor_set_uint8(v_reuseFailAlloc_1022_, sizeof(void*)*6, v_didChange_1001_);
v___x_1019_ = v_reuseFailAlloc_1022_;
goto v_reusejp_1018_;
}
v_reusejp_1018_:
{
lean_object* v___x_1020_; lean_object* v___x_1021_; 
v___x_1020_ = lean_st_ref_put(v_a_994_, v___x_1019_);
v___x_1021_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1021_, 0, v_preprocessCaches_1010_);
return v___x_1021_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_takePreProcessCaches___redArg___boxed(lean_object* v_a_1026_, lean_object* v_a_1027_){
_start:
{
lean_object* v_res_1028_; 
v_res_1028_ = l_Lean_Meta_Tactic_BVDecide_CegarM_takePreProcessCaches___redArg(v_a_1026_);
lean_dec(v_a_1026_);
return v_res_1028_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_takePreProcessCaches(lean_object* v_a_1029_, lean_object* v_a_1030_, lean_object* v_a_1031_, lean_object* v_a_1032_, lean_object* v_a_1033_, lean_object* v_a_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_, lean_object* v_a_1038_, lean_object* v_a_1039_, lean_object* v_a_1040_, lean_object* v_a_1041_, lean_object* v_a_1042_){
_start:
{
lean_object* v___x_1044_; lean_object* v_theoryState_1045_; lean_object* v_satExpr_1046_; lean_object* v_hypQueue_1047_; lean_object* v_usedHyps_1048_; uint8_t v_didChange_1049_; lean_object* v_solverTimeBudgetMs_1050_; lean_object* v_roundBudget_1051_; lean_object* v___x_1053_; uint8_t v_isShared_1054_; uint8_t v_isSharedCheck_1073_; 
v___x_1044_ = lean_st_ref_take(v_a_1030_);
v_theoryState_1045_ = lean_ctor_get(v___x_1044_, 3);
v_satExpr_1046_ = lean_ctor_get(v___x_1044_, 0);
v_hypQueue_1047_ = lean_ctor_get(v___x_1044_, 1);
v_usedHyps_1048_ = lean_ctor_get(v___x_1044_, 2);
v_didChange_1049_ = lean_ctor_get_uint8(v___x_1044_, sizeof(void*)*6);
v_solverTimeBudgetMs_1050_ = lean_ctor_get(v___x_1044_, 4);
v_roundBudget_1051_ = lean_ctor_get(v___x_1044_, 5);
v_isSharedCheck_1073_ = !lean_is_exclusive(v___x_1044_);
if (v_isSharedCheck_1073_ == 0)
{
v___x_1053_ = v___x_1044_;
v_isShared_1054_ = v_isSharedCheck_1073_;
goto v_resetjp_1052_;
}
else
{
lean_inc(v_roundBudget_1051_);
lean_inc(v_solverTimeBudgetMs_1050_);
lean_inc(v_theoryState_1045_);
lean_inc(v_usedHyps_1048_);
lean_inc(v_hypQueue_1047_);
lean_inc(v_satExpr_1046_);
lean_dec(v___x_1044_);
v___x_1053_ = lean_box(0);
v_isShared_1054_ = v_isSharedCheck_1073_;
goto v_resetjp_1052_;
}
v_resetjp_1052_:
{
lean_object* v_funState_1055_; lean_object* v_bitvecState_1056_; lean_object* v_eprState_1057_; lean_object* v_preprocessCaches_1058_; lean_object* v_satSolver_1059_; lean_object* v___x_1061_; uint8_t v_isShared_1062_; uint8_t v_isSharedCheck_1072_; 
v_funState_1055_ = lean_ctor_get(v_theoryState_1045_, 0);
v_bitvecState_1056_ = lean_ctor_get(v_theoryState_1045_, 1);
v_eprState_1057_ = lean_ctor_get(v_theoryState_1045_, 2);
v_preprocessCaches_1058_ = lean_ctor_get(v_theoryState_1045_, 3);
v_satSolver_1059_ = lean_ctor_get(v_theoryState_1045_, 4);
v_isSharedCheck_1072_ = !lean_is_exclusive(v_theoryState_1045_);
if (v_isSharedCheck_1072_ == 0)
{
v___x_1061_ = v_theoryState_1045_;
v_isShared_1062_ = v_isSharedCheck_1072_;
goto v_resetjp_1060_;
}
else
{
lean_inc(v_satSolver_1059_);
lean_inc(v_preprocessCaches_1058_);
lean_inc(v_eprState_1057_);
lean_inc(v_bitvecState_1056_);
lean_inc(v_funState_1055_);
lean_dec(v_theoryState_1045_);
v___x_1061_ = lean_box(0);
v_isShared_1062_ = v_isSharedCheck_1072_;
goto v_resetjp_1060_;
}
v_resetjp_1060_:
{
lean_object* v___x_1063_; lean_object* v___x_1065_; 
v___x_1063_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6);
if (v_isShared_1062_ == 0)
{
lean_ctor_set(v___x_1061_, 3, v___x_1063_);
v___x_1065_ = v___x_1061_;
goto v_reusejp_1064_;
}
else
{
lean_object* v_reuseFailAlloc_1071_; 
v_reuseFailAlloc_1071_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1071_, 0, v_funState_1055_);
lean_ctor_set(v_reuseFailAlloc_1071_, 1, v_bitvecState_1056_);
lean_ctor_set(v_reuseFailAlloc_1071_, 2, v_eprState_1057_);
lean_ctor_set(v_reuseFailAlloc_1071_, 3, v___x_1063_);
lean_ctor_set(v_reuseFailAlloc_1071_, 4, v_satSolver_1059_);
v___x_1065_ = v_reuseFailAlloc_1071_;
goto v_reusejp_1064_;
}
v_reusejp_1064_:
{
lean_object* v___x_1067_; 
if (v_isShared_1054_ == 0)
{
lean_ctor_set(v___x_1053_, 3, v___x_1065_);
v___x_1067_ = v___x_1053_;
goto v_reusejp_1066_;
}
else
{
lean_object* v_reuseFailAlloc_1070_; 
v_reuseFailAlloc_1070_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1070_, 0, v_satExpr_1046_);
lean_ctor_set(v_reuseFailAlloc_1070_, 1, v_hypQueue_1047_);
lean_ctor_set(v_reuseFailAlloc_1070_, 2, v_usedHyps_1048_);
lean_ctor_set(v_reuseFailAlloc_1070_, 3, v___x_1065_);
lean_ctor_set(v_reuseFailAlloc_1070_, 4, v_solverTimeBudgetMs_1050_);
lean_ctor_set(v_reuseFailAlloc_1070_, 5, v_roundBudget_1051_);
lean_ctor_set_uint8(v_reuseFailAlloc_1070_, sizeof(void*)*6, v_didChange_1049_);
v___x_1067_ = v_reuseFailAlloc_1070_;
goto v_reusejp_1066_;
}
v_reusejp_1066_:
{
lean_object* v___x_1068_; lean_object* v___x_1069_; 
v___x_1068_ = lean_st_ref_put(v_a_1030_, v___x_1067_);
v___x_1069_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1069_, 0, v_preprocessCaches_1058_);
return v___x_1069_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_takePreProcessCaches___boxed(lean_object* v_a_1074_, lean_object* v_a_1075_, lean_object* v_a_1076_, lean_object* v_a_1077_, lean_object* v_a_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_, lean_object* v_a_1084_, lean_object* v_a_1085_, lean_object* v_a_1086_, lean_object* v_a_1087_, lean_object* v_a_1088_){
_start:
{
lean_object* v_res_1089_; 
v_res_1089_ = l_Lean_Meta_Tactic_BVDecide_CegarM_takePreProcessCaches(v_a_1074_, v_a_1075_, v_a_1076_, v_a_1077_, v_a_1078_, v_a_1079_, v_a_1080_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_, v_a_1085_, v_a_1086_, v_a_1087_);
lean_dec(v_a_1087_);
lean_dec_ref(v_a_1086_);
lean_dec(v_a_1085_);
lean_dec_ref(v_a_1084_);
lean_dec(v_a_1083_);
lean_dec_ref(v_a_1082_);
lean_dec(v_a_1081_);
lean_dec_ref(v_a_1080_);
lean_dec(v_a_1079_);
lean_dec(v_a_1078_);
lean_dec_ref(v_a_1077_);
lean_dec(v_a_1076_);
lean_dec(v_a_1075_);
lean_dec_ref(v_a_1074_);
return v_res_1089_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_setPreProcessCaches___redArg(lean_object* v_caches_1090_, lean_object* v_a_1091_){
_start:
{
lean_object* v___x_1093_; lean_object* v_theoryState_1094_; lean_object* v_satExpr_1095_; lean_object* v_hypQueue_1096_; lean_object* v_usedHyps_1097_; uint8_t v_didChange_1098_; lean_object* v_solverTimeBudgetMs_1099_; lean_object* v_roundBudget_1100_; lean_object* v___x_1102_; uint8_t v_isShared_1103_; uint8_t v_isSharedCheck_1122_; 
v___x_1093_ = lean_st_ref_take(v_a_1091_);
v_theoryState_1094_ = lean_ctor_get(v___x_1093_, 3);
v_satExpr_1095_ = lean_ctor_get(v___x_1093_, 0);
v_hypQueue_1096_ = lean_ctor_get(v___x_1093_, 1);
v_usedHyps_1097_ = lean_ctor_get(v___x_1093_, 2);
v_didChange_1098_ = lean_ctor_get_uint8(v___x_1093_, sizeof(void*)*6);
v_solverTimeBudgetMs_1099_ = lean_ctor_get(v___x_1093_, 4);
v_roundBudget_1100_ = lean_ctor_get(v___x_1093_, 5);
v_isSharedCheck_1122_ = !lean_is_exclusive(v___x_1093_);
if (v_isSharedCheck_1122_ == 0)
{
v___x_1102_ = v___x_1093_;
v_isShared_1103_ = v_isSharedCheck_1122_;
goto v_resetjp_1101_;
}
else
{
lean_inc(v_roundBudget_1100_);
lean_inc(v_solverTimeBudgetMs_1099_);
lean_inc(v_theoryState_1094_);
lean_inc(v_usedHyps_1097_);
lean_inc(v_hypQueue_1096_);
lean_inc(v_satExpr_1095_);
lean_dec(v___x_1093_);
v___x_1102_ = lean_box(0);
v_isShared_1103_ = v_isSharedCheck_1122_;
goto v_resetjp_1101_;
}
v_resetjp_1101_:
{
lean_object* v_funState_1104_; lean_object* v_bitvecState_1105_; lean_object* v_eprState_1106_; lean_object* v_satSolver_1107_; lean_object* v___x_1109_; uint8_t v_isShared_1110_; uint8_t v_isSharedCheck_1120_; 
v_funState_1104_ = lean_ctor_get(v_theoryState_1094_, 0);
v_bitvecState_1105_ = lean_ctor_get(v_theoryState_1094_, 1);
v_eprState_1106_ = lean_ctor_get(v_theoryState_1094_, 2);
v_satSolver_1107_ = lean_ctor_get(v_theoryState_1094_, 4);
v_isSharedCheck_1120_ = !lean_is_exclusive(v_theoryState_1094_);
if (v_isSharedCheck_1120_ == 0)
{
lean_object* v_unused_1121_; 
v_unused_1121_ = lean_ctor_get(v_theoryState_1094_, 3);
lean_dec(v_unused_1121_);
v___x_1109_ = v_theoryState_1094_;
v_isShared_1110_ = v_isSharedCheck_1120_;
goto v_resetjp_1108_;
}
else
{
lean_inc(v_satSolver_1107_);
lean_inc(v_eprState_1106_);
lean_inc(v_bitvecState_1105_);
lean_inc(v_funState_1104_);
lean_dec(v_theoryState_1094_);
v___x_1109_ = lean_box(0);
v_isShared_1110_ = v_isSharedCheck_1120_;
goto v_resetjp_1108_;
}
v_resetjp_1108_:
{
lean_object* v___x_1111_; lean_object* v___x_1113_; 
v___x_1111_ = lean_box(0);
if (v_isShared_1110_ == 0)
{
lean_ctor_set(v___x_1109_, 3, v_caches_1090_);
v___x_1113_ = v___x_1109_;
goto v_reusejp_1112_;
}
else
{
lean_object* v_reuseFailAlloc_1119_; 
v_reuseFailAlloc_1119_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1119_, 0, v_funState_1104_);
lean_ctor_set(v_reuseFailAlloc_1119_, 1, v_bitvecState_1105_);
lean_ctor_set(v_reuseFailAlloc_1119_, 2, v_eprState_1106_);
lean_ctor_set(v_reuseFailAlloc_1119_, 3, v_caches_1090_);
lean_ctor_set(v_reuseFailAlloc_1119_, 4, v_satSolver_1107_);
v___x_1113_ = v_reuseFailAlloc_1119_;
goto v_reusejp_1112_;
}
v_reusejp_1112_:
{
lean_object* v___x_1115_; 
if (v_isShared_1103_ == 0)
{
lean_ctor_set(v___x_1102_, 3, v___x_1113_);
v___x_1115_ = v___x_1102_;
goto v_reusejp_1114_;
}
else
{
lean_object* v_reuseFailAlloc_1118_; 
v_reuseFailAlloc_1118_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1118_, 0, v_satExpr_1095_);
lean_ctor_set(v_reuseFailAlloc_1118_, 1, v_hypQueue_1096_);
lean_ctor_set(v_reuseFailAlloc_1118_, 2, v_usedHyps_1097_);
lean_ctor_set(v_reuseFailAlloc_1118_, 3, v___x_1113_);
lean_ctor_set(v_reuseFailAlloc_1118_, 4, v_solverTimeBudgetMs_1099_);
lean_ctor_set(v_reuseFailAlloc_1118_, 5, v_roundBudget_1100_);
lean_ctor_set_uint8(v_reuseFailAlloc_1118_, sizeof(void*)*6, v_didChange_1098_);
v___x_1115_ = v_reuseFailAlloc_1118_;
goto v_reusejp_1114_;
}
v_reusejp_1114_:
{
lean_object* v___x_1116_; lean_object* v___x_1117_; 
v___x_1116_ = lean_st_ref_put(v_a_1091_, v___x_1115_);
v___x_1117_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1117_, 0, v___x_1111_);
return v___x_1117_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_setPreProcessCaches___redArg___boxed(lean_object* v_caches_1123_, lean_object* v_a_1124_, lean_object* v_a_1125_){
_start:
{
lean_object* v_res_1126_; 
v_res_1126_ = l_Lean_Meta_Tactic_BVDecide_CegarM_setPreProcessCaches___redArg(v_caches_1123_, v_a_1124_);
lean_dec(v_a_1124_);
return v_res_1126_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_setPreProcessCaches(lean_object* v_caches_1127_, lean_object* v_a_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_, lean_object* v_a_1135_, lean_object* v_a_1136_, lean_object* v_a_1137_, lean_object* v_a_1138_, lean_object* v_a_1139_, lean_object* v_a_1140_, lean_object* v_a_1141_){
_start:
{
lean_object* v___x_1143_; lean_object* v_theoryState_1144_; lean_object* v_satExpr_1145_; lean_object* v_hypQueue_1146_; lean_object* v_usedHyps_1147_; uint8_t v_didChange_1148_; lean_object* v_solverTimeBudgetMs_1149_; lean_object* v_roundBudget_1150_; lean_object* v___x_1152_; uint8_t v_isShared_1153_; uint8_t v_isSharedCheck_1172_; 
v___x_1143_ = lean_st_ref_take(v_a_1129_);
v_theoryState_1144_ = lean_ctor_get(v___x_1143_, 3);
v_satExpr_1145_ = lean_ctor_get(v___x_1143_, 0);
v_hypQueue_1146_ = lean_ctor_get(v___x_1143_, 1);
v_usedHyps_1147_ = lean_ctor_get(v___x_1143_, 2);
v_didChange_1148_ = lean_ctor_get_uint8(v___x_1143_, sizeof(void*)*6);
v_solverTimeBudgetMs_1149_ = lean_ctor_get(v___x_1143_, 4);
v_roundBudget_1150_ = lean_ctor_get(v___x_1143_, 5);
v_isSharedCheck_1172_ = !lean_is_exclusive(v___x_1143_);
if (v_isSharedCheck_1172_ == 0)
{
v___x_1152_ = v___x_1143_;
v_isShared_1153_ = v_isSharedCheck_1172_;
goto v_resetjp_1151_;
}
else
{
lean_inc(v_roundBudget_1150_);
lean_inc(v_solverTimeBudgetMs_1149_);
lean_inc(v_theoryState_1144_);
lean_inc(v_usedHyps_1147_);
lean_inc(v_hypQueue_1146_);
lean_inc(v_satExpr_1145_);
lean_dec(v___x_1143_);
v___x_1152_ = lean_box(0);
v_isShared_1153_ = v_isSharedCheck_1172_;
goto v_resetjp_1151_;
}
v_resetjp_1151_:
{
lean_object* v_funState_1154_; lean_object* v_bitvecState_1155_; lean_object* v_eprState_1156_; lean_object* v_satSolver_1157_; lean_object* v___x_1159_; uint8_t v_isShared_1160_; uint8_t v_isSharedCheck_1170_; 
v_funState_1154_ = lean_ctor_get(v_theoryState_1144_, 0);
v_bitvecState_1155_ = lean_ctor_get(v_theoryState_1144_, 1);
v_eprState_1156_ = lean_ctor_get(v_theoryState_1144_, 2);
v_satSolver_1157_ = lean_ctor_get(v_theoryState_1144_, 4);
v_isSharedCheck_1170_ = !lean_is_exclusive(v_theoryState_1144_);
if (v_isSharedCheck_1170_ == 0)
{
lean_object* v_unused_1171_; 
v_unused_1171_ = lean_ctor_get(v_theoryState_1144_, 3);
lean_dec(v_unused_1171_);
v___x_1159_ = v_theoryState_1144_;
v_isShared_1160_ = v_isSharedCheck_1170_;
goto v_resetjp_1158_;
}
else
{
lean_inc(v_satSolver_1157_);
lean_inc(v_eprState_1156_);
lean_inc(v_bitvecState_1155_);
lean_inc(v_funState_1154_);
lean_dec(v_theoryState_1144_);
v___x_1159_ = lean_box(0);
v_isShared_1160_ = v_isSharedCheck_1170_;
goto v_resetjp_1158_;
}
v_resetjp_1158_:
{
lean_object* v___x_1161_; lean_object* v___x_1163_; 
v___x_1161_ = lean_box(0);
if (v_isShared_1160_ == 0)
{
lean_ctor_set(v___x_1159_, 3, v_caches_1127_);
v___x_1163_ = v___x_1159_;
goto v_reusejp_1162_;
}
else
{
lean_object* v_reuseFailAlloc_1169_; 
v_reuseFailAlloc_1169_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1169_, 0, v_funState_1154_);
lean_ctor_set(v_reuseFailAlloc_1169_, 1, v_bitvecState_1155_);
lean_ctor_set(v_reuseFailAlloc_1169_, 2, v_eprState_1156_);
lean_ctor_set(v_reuseFailAlloc_1169_, 3, v_caches_1127_);
lean_ctor_set(v_reuseFailAlloc_1169_, 4, v_satSolver_1157_);
v___x_1163_ = v_reuseFailAlloc_1169_;
goto v_reusejp_1162_;
}
v_reusejp_1162_:
{
lean_object* v___x_1165_; 
if (v_isShared_1153_ == 0)
{
lean_ctor_set(v___x_1152_, 3, v___x_1163_);
v___x_1165_ = v___x_1152_;
goto v_reusejp_1164_;
}
else
{
lean_object* v_reuseFailAlloc_1168_; 
v_reuseFailAlloc_1168_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1168_, 0, v_satExpr_1145_);
lean_ctor_set(v_reuseFailAlloc_1168_, 1, v_hypQueue_1146_);
lean_ctor_set(v_reuseFailAlloc_1168_, 2, v_usedHyps_1147_);
lean_ctor_set(v_reuseFailAlloc_1168_, 3, v___x_1163_);
lean_ctor_set(v_reuseFailAlloc_1168_, 4, v_solverTimeBudgetMs_1149_);
lean_ctor_set(v_reuseFailAlloc_1168_, 5, v_roundBudget_1150_);
lean_ctor_set_uint8(v_reuseFailAlloc_1168_, sizeof(void*)*6, v_didChange_1148_);
v___x_1165_ = v_reuseFailAlloc_1168_;
goto v_reusejp_1164_;
}
v_reusejp_1164_:
{
lean_object* v___x_1166_; lean_object* v___x_1167_; 
v___x_1166_ = lean_st_ref_put(v_a_1129_, v___x_1165_);
v___x_1167_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1167_, 0, v___x_1161_);
return v___x_1167_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_setPreProcessCaches___boxed(lean_object* v_caches_1173_, lean_object* v_a_1174_, lean_object* v_a_1175_, lean_object* v_a_1176_, lean_object* v_a_1177_, lean_object* v_a_1178_, lean_object* v_a_1179_, lean_object* v_a_1180_, lean_object* v_a_1181_, lean_object* v_a_1182_, lean_object* v_a_1183_, lean_object* v_a_1184_, lean_object* v_a_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_){
_start:
{
lean_object* v_res_1189_; 
v_res_1189_ = l_Lean_Meta_Tactic_BVDecide_CegarM_setPreProcessCaches(v_caches_1173_, v_a_1174_, v_a_1175_, v_a_1176_, v_a_1177_, v_a_1178_, v_a_1179_, v_a_1180_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_, v_a_1185_, v_a_1186_, v_a_1187_);
lean_dec(v_a_1187_);
lean_dec_ref(v_a_1186_);
lean_dec(v_a_1185_);
lean_dec_ref(v_a_1184_);
lean_dec(v_a_1183_);
lean_dec_ref(v_a_1182_);
lean_dec(v_a_1181_);
lean_dec_ref(v_a_1180_);
lean_dec(v_a_1179_);
lean_dec(v_a_1178_);
lean_dec_ref(v_a_1177_);
lean_dec(v_a_1176_);
lean_dec(v_a_1175_);
lean_dec_ref(v_a_1174_);
return v_res_1189_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_run___redArg(lean_object* v_ctx_1190_, lean_object* v_x_1191_, lean_object* v_goal_1192_, lean_object* v_reflectionResult_1193_, lean_object* v_a_1194_, lean_object* v_a_1195_, lean_object* v_a_1196_, lean_object* v_a_1197_, lean_object* v_a_1198_, lean_object* v_a_1199_, lean_object* v_a_1200_, lean_object* v_a_1201_, lean_object* v_a_1202_, lean_object* v_a_1203_, lean_object* v_a_1204_, lean_object* v_a_1205_){
_start:
{
lean_object* v___x_1207_; lean_object* v_theoryState_1208_; lean_object* v_eprState_1209_; lean_object* v___x_1210_; lean_object* v_config_1211_; lean_object* v_satExpr_1212_; lean_object* v_unusedHypotheses_1213_; lean_object* v_timeout_1214_; lean_object* v_cegarRounds_1215_; lean_object* v___x_1216_; uint8_t v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; 
v___x_1207_ = lean_st_ref_get(v_a_1196_);
v_theoryState_1208_ = lean_ctor_get(v___x_1207_, 4);
lean_inc_ref(v_theoryState_1208_);
lean_dec(v___x_1207_);
v_eprState_1209_ = lean_ctor_get(v_theoryState_1208_, 1);
lean_inc_ref(v_eprState_1209_);
lean_dec_ref(v_theoryState_1208_);
v___x_1210_ = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new(v_eprState_1209_);
lean_dec_ref(v_eprState_1209_);
v_config_1211_ = lean_ctor_get(v_ctx_1190_, 5);
v_satExpr_1212_ = lean_ctor_get(v_reflectionResult_1193_, 0);
v_unusedHypotheses_1213_ = lean_ctor_get(v_reflectionResult_1193_, 1);
v_timeout_1214_ = lean_ctor_get(v_config_1211_, 0);
v_cegarRounds_1215_ = lean_ctor_get(v_config_1211_, 2);
v___x_1216_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___redArg___closed__0));
v___x_1217_ = 1;
v___x_1218_ = lean_unsigned_to_nat(1000u);
v___x_1219_ = lean_nat_mul(v_timeout_1214_, v___x_1218_);
lean_inc(v_cegarRounds_1215_);
lean_inc_ref(v_satExpr_1212_);
v___x_1220_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v___x_1220_, 0, v_satExpr_1212_);
lean_ctor_set(v___x_1220_, 1, v___x_1216_);
lean_ctor_set(v___x_1220_, 2, v___x_1216_);
lean_ctor_set(v___x_1220_, 3, v___x_1210_);
lean_ctor_set(v___x_1220_, 4, v___x_1219_);
lean_ctor_set(v___x_1220_, 5, v_cegarRounds_1215_);
lean_ctor_set_uint8(v___x_1220_, sizeof(void*)*6, v___x_1217_);
lean_inc_ref(v_unusedHypotheses_1213_);
v___x_1221_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1221_, 0, v_goal_1192_);
lean_ctor_set(v___x_1221_, 1, v_unusedHypotheses_1213_);
lean_ctor_set(v___x_1221_, 2, v_ctx_1190_);
v___x_1222_ = lean_st_mk_ref(v___x_1220_);
lean_inc(v_a_1205_);
lean_inc_ref(v_a_1204_);
lean_inc(v_a_1203_);
lean_inc_ref(v_a_1202_);
lean_inc(v_a_1201_);
lean_inc_ref(v_a_1200_);
lean_inc(v_a_1199_);
lean_inc_ref(v_a_1198_);
lean_inc(v_a_1197_);
lean_inc(v_a_1196_);
lean_inc_ref(v_a_1195_);
lean_inc(v_a_1194_);
lean_inc(v___x_1222_);
v___x_1223_ = lean_apply_15(v_x_1191_, v___x_1221_, v___x_1222_, v_a_1194_, v_a_1195_, v_a_1196_, v_a_1197_, v_a_1198_, v_a_1199_, v_a_1200_, v_a_1201_, v_a_1202_, v_a_1203_, v_a_1204_, v_a_1205_, lean_box(0));
if (lean_ptr_tag(v___x_1223_) == 0)
{
lean_object* v_a_1224_; lean_object* v___x_1226_; uint8_t v_isShared_1227_; uint8_t v_isSharedCheck_1232_; 
v_a_1224_ = lean_ctor_get(v___x_1223_, 0);
v_isSharedCheck_1232_ = !lean_is_exclusive(v___x_1223_);
if (v_isSharedCheck_1232_ == 0)
{
v___x_1226_ = v___x_1223_;
v_isShared_1227_ = v_isSharedCheck_1232_;
goto v_resetjp_1225_;
}
else
{
lean_inc(v_a_1224_);
lean_dec(v___x_1223_);
v___x_1226_ = lean_box(0);
v_isShared_1227_ = v_isSharedCheck_1232_;
goto v_resetjp_1225_;
}
v_resetjp_1225_:
{
lean_object* v___x_1228_; lean_object* v___x_1230_; 
v___x_1228_ = lean_st_ref_get(v___x_1222_);
lean_dec(v___x_1222_);
lean_dec(v___x_1228_);
if (v_isShared_1227_ == 0)
{
v___x_1230_ = v___x_1226_;
goto v_reusejp_1229_;
}
else
{
lean_object* v_reuseFailAlloc_1231_; 
v_reuseFailAlloc_1231_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1231_, 0, v_a_1224_);
v___x_1230_ = v_reuseFailAlloc_1231_;
goto v_reusejp_1229_;
}
v_reusejp_1229_:
{
return v___x_1230_;
}
}
}
else
{
lean_dec(v___x_1222_);
return v___x_1223_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_run___redArg___boxed(lean_object** _args){
lean_object* v_ctx_1233_ = _args[0];
lean_object* v_x_1234_ = _args[1];
lean_object* v_goal_1235_ = _args[2];
lean_object* v_reflectionResult_1236_ = _args[3];
lean_object* v_a_1237_ = _args[4];
lean_object* v_a_1238_ = _args[5];
lean_object* v_a_1239_ = _args[6];
lean_object* v_a_1240_ = _args[7];
lean_object* v_a_1241_ = _args[8];
lean_object* v_a_1242_ = _args[9];
lean_object* v_a_1243_ = _args[10];
lean_object* v_a_1244_ = _args[11];
lean_object* v_a_1245_ = _args[12];
lean_object* v_a_1246_ = _args[13];
lean_object* v_a_1247_ = _args[14];
lean_object* v_a_1248_ = _args[15];
lean_object* v_a_1249_ = _args[16];
_start:
{
lean_object* v_res_1250_; 
v_res_1250_ = l_Lean_Meta_Tactic_BVDecide_CegarM_run___redArg(v_ctx_1233_, v_x_1234_, v_goal_1235_, v_reflectionResult_1236_, v_a_1237_, v_a_1238_, v_a_1239_, v_a_1240_, v_a_1241_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_);
lean_dec(v_a_1248_);
lean_dec_ref(v_a_1247_);
lean_dec(v_a_1246_);
lean_dec_ref(v_a_1245_);
lean_dec(v_a_1244_);
lean_dec_ref(v_a_1243_);
lean_dec(v_a_1242_);
lean_dec_ref(v_a_1241_);
lean_dec(v_a_1240_);
lean_dec(v_a_1239_);
lean_dec_ref(v_a_1238_);
lean_dec(v_a_1237_);
lean_dec_ref(v_reflectionResult_1236_);
return v_res_1250_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_run(lean_object* v_00_u03b1_1251_, lean_object* v_ctx_1252_, lean_object* v_x_1253_, lean_object* v_goal_1254_, lean_object* v_reflectionResult_1255_, lean_object* v_a_1256_, lean_object* v_a_1257_, lean_object* v_a_1258_, lean_object* v_a_1259_, lean_object* v_a_1260_, lean_object* v_a_1261_, lean_object* v_a_1262_, lean_object* v_a_1263_, lean_object* v_a_1264_, lean_object* v_a_1265_, lean_object* v_a_1266_, lean_object* v_a_1267_){
_start:
{
lean_object* v___x_1269_; lean_object* v_theoryState_1270_; lean_object* v_eprState_1271_; lean_object* v___x_1272_; lean_object* v_config_1273_; lean_object* v_satExpr_1274_; lean_object* v_unusedHypotheses_1275_; lean_object* v_timeout_1276_; lean_object* v_cegarRounds_1277_; lean_object* v___x_1278_; uint8_t v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; 
v___x_1269_ = lean_st_ref_get(v_a_1258_);
v_theoryState_1270_ = lean_ctor_get(v___x_1269_, 4);
lean_inc_ref(v_theoryState_1270_);
lean_dec(v___x_1269_);
v_eprState_1271_ = lean_ctor_get(v_theoryState_1270_, 1);
lean_inc_ref(v_eprState_1271_);
lean_dec_ref(v_theoryState_1270_);
v___x_1272_ = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new(v_eprState_1271_);
lean_dec_ref(v_eprState_1271_);
v_config_1273_ = lean_ctor_get(v_ctx_1252_, 5);
v_satExpr_1274_ = lean_ctor_get(v_reflectionResult_1255_, 0);
v_unusedHypotheses_1275_ = lean_ctor_get(v_reflectionResult_1255_, 1);
v_timeout_1276_ = lean_ctor_get(v_config_1273_, 0);
v_cegarRounds_1277_ = lean_ctor_get(v_config_1273_, 2);
v___x_1278_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___redArg___closed__0));
v___x_1279_ = 1;
v___x_1280_ = lean_unsigned_to_nat(1000u);
v___x_1281_ = lean_nat_mul(v_timeout_1276_, v___x_1280_);
lean_inc(v_cegarRounds_1277_);
lean_inc_ref(v_satExpr_1274_);
v___x_1282_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v___x_1282_, 0, v_satExpr_1274_);
lean_ctor_set(v___x_1282_, 1, v___x_1278_);
lean_ctor_set(v___x_1282_, 2, v___x_1278_);
lean_ctor_set(v___x_1282_, 3, v___x_1272_);
lean_ctor_set(v___x_1282_, 4, v___x_1281_);
lean_ctor_set(v___x_1282_, 5, v_cegarRounds_1277_);
lean_ctor_set_uint8(v___x_1282_, sizeof(void*)*6, v___x_1279_);
lean_inc_ref(v_unusedHypotheses_1275_);
v___x_1283_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1283_, 0, v_goal_1254_);
lean_ctor_set(v___x_1283_, 1, v_unusedHypotheses_1275_);
lean_ctor_set(v___x_1283_, 2, v_ctx_1252_);
v___x_1284_ = lean_st_mk_ref(v___x_1282_);
lean_inc(v_a_1267_);
lean_inc_ref(v_a_1266_);
lean_inc(v_a_1265_);
lean_inc_ref(v_a_1264_);
lean_inc(v_a_1263_);
lean_inc_ref(v_a_1262_);
lean_inc(v_a_1261_);
lean_inc_ref(v_a_1260_);
lean_inc(v_a_1259_);
lean_inc(v_a_1258_);
lean_inc_ref(v_a_1257_);
lean_inc(v_a_1256_);
lean_inc(v___x_1284_);
v___x_1285_ = lean_apply_15(v_x_1253_, v___x_1283_, v___x_1284_, v_a_1256_, v_a_1257_, v_a_1258_, v_a_1259_, v_a_1260_, v_a_1261_, v_a_1262_, v_a_1263_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, lean_box(0));
if (lean_ptr_tag(v___x_1285_) == 0)
{
lean_object* v_a_1286_; lean_object* v___x_1288_; uint8_t v_isShared_1289_; uint8_t v_isSharedCheck_1294_; 
v_a_1286_ = lean_ctor_get(v___x_1285_, 0);
v_isSharedCheck_1294_ = !lean_is_exclusive(v___x_1285_);
if (v_isSharedCheck_1294_ == 0)
{
v___x_1288_ = v___x_1285_;
v_isShared_1289_ = v_isSharedCheck_1294_;
goto v_resetjp_1287_;
}
else
{
lean_inc(v_a_1286_);
lean_dec(v___x_1285_);
v___x_1288_ = lean_box(0);
v_isShared_1289_ = v_isSharedCheck_1294_;
goto v_resetjp_1287_;
}
v_resetjp_1287_:
{
lean_object* v___x_1290_; lean_object* v___x_1292_; 
v___x_1290_ = lean_st_ref_get(v___x_1284_);
lean_dec(v___x_1284_);
lean_dec(v___x_1290_);
if (v_isShared_1289_ == 0)
{
v___x_1292_ = v___x_1288_;
goto v_reusejp_1291_;
}
else
{
lean_object* v_reuseFailAlloc_1293_; 
v_reuseFailAlloc_1293_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1293_, 0, v_a_1286_);
v___x_1292_ = v_reuseFailAlloc_1293_;
goto v_reusejp_1291_;
}
v_reusejp_1291_:
{
return v___x_1292_;
}
}
}
else
{
lean_dec(v___x_1284_);
return v___x_1285_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_run___boxed(lean_object** _args){
lean_object* v_00_u03b1_1295_ = _args[0];
lean_object* v_ctx_1296_ = _args[1];
lean_object* v_x_1297_ = _args[2];
lean_object* v_goal_1298_ = _args[3];
lean_object* v_reflectionResult_1299_ = _args[4];
lean_object* v_a_1300_ = _args[5];
lean_object* v_a_1301_ = _args[6];
lean_object* v_a_1302_ = _args[7];
lean_object* v_a_1303_ = _args[8];
lean_object* v_a_1304_ = _args[9];
lean_object* v_a_1305_ = _args[10];
lean_object* v_a_1306_ = _args[11];
lean_object* v_a_1307_ = _args[12];
lean_object* v_a_1308_ = _args[13];
lean_object* v_a_1309_ = _args[14];
lean_object* v_a_1310_ = _args[15];
lean_object* v_a_1311_ = _args[16];
lean_object* v_a_1312_ = _args[17];
_start:
{
lean_object* v_res_1313_; 
v_res_1313_ = l_Lean_Meta_Tactic_BVDecide_CegarM_run(v_00_u03b1_1295_, v_ctx_1296_, v_x_1297_, v_goal_1298_, v_reflectionResult_1299_, v_a_1300_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_, v_a_1307_, v_a_1308_, v_a_1309_, v_a_1310_, v_a_1311_);
lean_dec(v_a_1311_);
lean_dec_ref(v_a_1310_);
lean_dec(v_a_1309_);
lean_dec_ref(v_a_1308_);
lean_dec(v_a_1307_);
lean_dec_ref(v_a_1306_);
lean_dec(v_a_1305_);
lean_dec_ref(v_a_1304_);
lean_dec(v_a_1303_);
lean_dec(v_a_1302_);
lean_dec_ref(v_a_1301_);
lean_dec(v_a_1300_);
lean_dec_ref(v_reflectionResult_1299_);
return v_res_1313_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getSatSolver___redArg(lean_object* v_a_1314_){
_start:
{
lean_object* v___x_1316_; lean_object* v_theoryState_1317_; lean_object* v_satSolver_1318_; lean_object* v___x_1319_; 
v___x_1316_ = lean_st_ref_get(v_a_1314_);
v_theoryState_1317_ = lean_ctor_get(v___x_1316_, 3);
lean_inc_ref(v_theoryState_1317_);
lean_dec(v___x_1316_);
v_satSolver_1318_ = lean_ctor_get(v_theoryState_1317_, 4);
lean_inc_ref(v_satSolver_1318_);
lean_dec_ref(v_theoryState_1317_);
v___x_1319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1319_, 0, v_satSolver_1318_);
return v___x_1319_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getSatSolver___redArg___boxed(lean_object* v_a_1320_, lean_object* v_a_1321_){
_start:
{
lean_object* v_res_1322_; 
v_res_1322_ = l_Lean_Meta_Tactic_BVDecide_CegarM_getSatSolver___redArg(v_a_1320_);
lean_dec(v_a_1320_);
return v_res_1322_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getSatSolver(lean_object* v_a_1323_, lean_object* v_a_1324_, lean_object* v_a_1325_, lean_object* v_a_1326_, lean_object* v_a_1327_, lean_object* v_a_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_, lean_object* v_a_1331_, lean_object* v_a_1332_, lean_object* v_a_1333_, lean_object* v_a_1334_, lean_object* v_a_1335_, lean_object* v_a_1336_){
_start:
{
lean_object* v___x_1338_; 
v___x_1338_ = l_Lean_Meta_Tactic_BVDecide_CegarM_getSatSolver___redArg(v_a_1324_);
return v___x_1338_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_getSatSolver___boxed(lean_object* v_a_1339_, lean_object* v_a_1340_, lean_object* v_a_1341_, lean_object* v_a_1342_, lean_object* v_a_1343_, lean_object* v_a_1344_, lean_object* v_a_1345_, lean_object* v_a_1346_, lean_object* v_a_1347_, lean_object* v_a_1348_, lean_object* v_a_1349_, lean_object* v_a_1350_, lean_object* v_a_1351_, lean_object* v_a_1352_, lean_object* v_a_1353_){
_start:
{
lean_object* v_res_1354_; 
v_res_1354_ = l_Lean_Meta_Tactic_BVDecide_CegarM_getSatSolver(v_a_1339_, v_a_1340_, v_a_1341_, v_a_1342_, v_a_1343_, v_a_1344_, v_a_1345_, v_a_1346_, v_a_1347_, v_a_1348_, v_a_1349_, v_a_1350_, v_a_1351_, v_a_1352_);
lean_dec(v_a_1352_);
lean_dec_ref(v_a_1351_);
lean_dec(v_a_1350_);
lean_dec_ref(v_a_1349_);
lean_dec(v_a_1348_);
lean_dec_ref(v_a_1347_);
lean_dec(v_a_1346_);
lean_dec_ref(v_a_1345_);
lean_dec(v_a_1344_);
lean_dec(v_a_1343_);
lean_dec_ref(v_a_1342_);
lean_dec(v_a_1341_);
lean_dec(v_a_1340_);
lean_dec_ref(v_a_1339_);
return v_res_1354_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__1(void){
_start:
{
lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; 
v___x_1358_ = lean_box(0);
v___x_1359_ = lean_unsigned_to_nat(16u);
v___x_1360_ = lean_mk_array(v___x_1359_, v___x_1358_);
return v___x_1360_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__2(void){
_start:
{
lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; 
v___x_1361_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__1);
v___x_1362_ = lean_unsigned_to_nat(0u);
v___x_1363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1363_, 0, v___x_1362_);
lean_ctor_set(v___x_1363_, 1, v___x_1361_);
return v___x_1363_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__3(void){
_start:
{
lean_object* v___x_1364_; lean_object* v___x_1365_; 
v___x_1364_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__2);
v___x_1365_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1365_, 0, v___x_1364_);
lean_ctor_set(v___x_1365_, 1, v___x_1364_);
lean_ctor_set(v___x_1365_, 2, v___x_1364_);
lean_ctor_set(v___x_1365_, 3, v___x_1364_);
return v___x_1365_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__6(void){
_start:
{
lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; 
v___x_1370_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__5));
v___x_1371_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__2);
v___x_1372_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_1372_, 0, v___x_1371_);
lean_ctor_set(v___x_1372_, 1, v___x_1371_);
lean_ctor_set(v___x_1372_, 2, v___x_1371_);
lean_ctor_set(v___x_1372_, 3, v___x_1371_);
lean_ctor_set(v___x_1372_, 4, v___x_1370_);
lean_ctor_set(v___x_1372_, 5, v___x_1370_);
lean_ctor_set(v___x_1372_, 6, v___x_1371_);
return v___x_1372_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg(lean_object* v_x_1373_, lean_object* v_a_1374_, lean_object* v_a_1375_, lean_object* v_a_1376_, lean_object* v_a_1377_, lean_object* v_a_1378_, lean_object* v_a_1379_, lean_object* v_a_1380_, lean_object* v_a_1381_, lean_object* v_a_1382_, lean_object* v_a_1383_, lean_object* v_a_1384_){
_start:
{
lean_object* v_goal_1386_; lean_object* v_tacticContext_1387_; lean_object* v___x_1388_; lean_object* v_config_1389_; lean_object* v_mode_1390_; lean_object* v_timeout_1391_; uint8_t v_trimProofs_1392_; uint8_t v_binaryProofs_1393_; uint8_t v_acNf_1394_; uint8_t v_andFlattening_1395_; uint8_t v_embeddedConstraintSubst_1396_; uint8_t v_graphviz_1397_; lean_object* v_maxSteps_1398_; uint8_t v_solverMode_1399_; uint8_t v_uf_1400_; lean_object* v_cegarRounds_1401_; uint8_t v_eprSymBreak_1402_; uint8_t v_eprProjections_1403_; uint8_t v_eprRepairStratification_1404_; lean_object* v___x_1406_; uint8_t v_isShared_1407_; uint8_t v_isSharedCheck_1503_; 
v_goal_1386_ = lean_ctor_get(v_a_1374_, 0);
v_tacticContext_1387_ = lean_ctor_get(v_a_1374_, 2);
lean_inc_ref(v_tacticContext_1387_);
v___x_1388_ = l_Lean_Meta_Tactic_BVDecide_TacticContext_preProcessContext(v_tacticContext_1387_);
v_config_1389_ = lean_ctor_get(v___x_1388_, 0);
lean_inc_ref(v_config_1389_);
v_mode_1390_ = lean_ctor_get(v___x_1388_, 1);
lean_inc(v_mode_1390_);
lean_dec_ref(v___x_1388_);
v_timeout_1391_ = lean_ctor_get(v_config_1389_, 0);
v_trimProofs_1392_ = lean_ctor_get_uint8(v_config_1389_, sizeof(void*)*3);
v_binaryProofs_1393_ = lean_ctor_get_uint8(v_config_1389_, sizeof(void*)*3 + 1);
v_acNf_1394_ = lean_ctor_get_uint8(v_config_1389_, sizeof(void*)*3 + 2);
v_andFlattening_1395_ = lean_ctor_get_uint8(v_config_1389_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_1396_ = lean_ctor_get_uint8(v_config_1389_, sizeof(void*)*3 + 4);
v_graphviz_1397_ = lean_ctor_get_uint8(v_config_1389_, sizeof(void*)*3 + 8);
v_maxSteps_1398_ = lean_ctor_get(v_config_1389_, 1);
v_solverMode_1399_ = lean_ctor_get_uint8(v_config_1389_, sizeof(void*)*3 + 10);
v_uf_1400_ = lean_ctor_get_uint8(v_config_1389_, sizeof(void*)*3 + 11);
v_cegarRounds_1401_ = lean_ctor_get(v_config_1389_, 2);
v_eprSymBreak_1402_ = lean_ctor_get_uint8(v_config_1389_, sizeof(void*)*3 + 13);
v_eprProjections_1403_ = lean_ctor_get_uint8(v_config_1389_, sizeof(void*)*3 + 14);
v_eprRepairStratification_1404_ = lean_ctor_get_uint8(v_config_1389_, sizeof(void*)*3 + 15);
v_isSharedCheck_1503_ = !lean_is_exclusive(v_config_1389_);
if (v_isSharedCheck_1503_ == 0)
{
v___x_1406_ = v_config_1389_;
v_isShared_1407_ = v_isSharedCheck_1503_;
goto v_resetjp_1405_;
}
else
{
lean_inc(v_cegarRounds_1401_);
lean_inc(v_maxSteps_1398_);
lean_inc(v_timeout_1391_);
lean_dec(v_config_1389_);
v___x_1406_ = lean_box(0);
v_isShared_1407_ = v_isSharedCheck_1503_;
goto v_resetjp_1405_;
}
v_resetjp_1405_:
{
lean_object* v___x_1408_; uint8_t v___x_1409_; lean_object* v___x_1411_; 
lean_inc(v_goal_1386_);
v___x_1408_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1408_, 0, v_goal_1386_);
v___x_1409_ = 0;
if (v_isShared_1407_ == 0)
{
v___x_1411_ = v___x_1406_;
goto v_reusejp_1410_;
}
else
{
lean_object* v_reuseFailAlloc_1502_; 
v_reuseFailAlloc_1502_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_1502_, 0, v_timeout_1391_);
lean_ctor_set(v_reuseFailAlloc_1502_, 1, v_maxSteps_1398_);
lean_ctor_set(v_reuseFailAlloc_1502_, 2, v_cegarRounds_1401_);
lean_ctor_set_uint8(v_reuseFailAlloc_1502_, sizeof(void*)*3, v_trimProofs_1392_);
lean_ctor_set_uint8(v_reuseFailAlloc_1502_, sizeof(void*)*3 + 1, v_binaryProofs_1393_);
lean_ctor_set_uint8(v_reuseFailAlloc_1502_, sizeof(void*)*3 + 2, v_acNf_1394_);
lean_ctor_set_uint8(v_reuseFailAlloc_1502_, sizeof(void*)*3 + 3, v_andFlattening_1395_);
lean_ctor_set_uint8(v_reuseFailAlloc_1502_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_1396_);
lean_ctor_set_uint8(v_reuseFailAlloc_1502_, sizeof(void*)*3 + 8, v_graphviz_1397_);
lean_ctor_set_uint8(v_reuseFailAlloc_1502_, sizeof(void*)*3 + 10, v_solverMode_1399_);
lean_ctor_set_uint8(v_reuseFailAlloc_1502_, sizeof(void*)*3 + 11, v_uf_1400_);
lean_ctor_set_uint8(v_reuseFailAlloc_1502_, sizeof(void*)*3 + 13, v_eprSymBreak_1402_);
lean_ctor_set_uint8(v_reuseFailAlloc_1502_, sizeof(void*)*3 + 14, v_eprProjections_1403_);
lean_ctor_set_uint8(v_reuseFailAlloc_1502_, sizeof(void*)*3 + 15, v_eprRepairStratification_1404_);
v___x_1411_ = v_reuseFailAlloc_1502_;
goto v_reusejp_1410_;
}
v_reusejp_1410_:
{
lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v_theoryState_1415_; lean_object* v_satExpr_1416_; lean_object* v_hypQueue_1417_; lean_object* v_usedHyps_1418_; uint8_t v_didChange_1419_; lean_object* v_solverTimeBudgetMs_1420_; lean_object* v_roundBudget_1421_; lean_object* v___x_1423_; uint8_t v_isShared_1424_; uint8_t v_isSharedCheck_1501_; 
lean_ctor_set_uint8(v___x_1411_, sizeof(void*)*3 + 5, v___x_1409_);
lean_ctor_set_uint8(v___x_1411_, sizeof(void*)*3 + 6, v___x_1409_);
lean_ctor_set_uint8(v___x_1411_, sizeof(void*)*3 + 7, v___x_1409_);
lean_ctor_set_uint8(v___x_1411_, sizeof(void*)*3 + 9, v___x_1409_);
lean_ctor_set_uint8(v___x_1411_, sizeof(void*)*3 + 12, v___x_1409_);
v___x_1412_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__0));
v___x_1413_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessContext_new(v_mode_1390_, v___x_1411_, v___x_1412_);
v___x_1414_ = lean_st_ref_take(v_a_1375_);
v_theoryState_1415_ = lean_ctor_get(v___x_1414_, 3);
v_satExpr_1416_ = lean_ctor_get(v___x_1414_, 0);
v_hypQueue_1417_ = lean_ctor_get(v___x_1414_, 1);
v_usedHyps_1418_ = lean_ctor_get(v___x_1414_, 2);
v_didChange_1419_ = lean_ctor_get_uint8(v___x_1414_, sizeof(void*)*6);
v_solverTimeBudgetMs_1420_ = lean_ctor_get(v___x_1414_, 4);
v_roundBudget_1421_ = lean_ctor_get(v___x_1414_, 5);
v_isSharedCheck_1501_ = !lean_is_exclusive(v___x_1414_);
if (v_isSharedCheck_1501_ == 0)
{
v___x_1423_ = v___x_1414_;
v_isShared_1424_ = v_isSharedCheck_1501_;
goto v_resetjp_1422_;
}
else
{
lean_inc(v_roundBudget_1421_);
lean_inc(v_solverTimeBudgetMs_1420_);
lean_inc(v_theoryState_1415_);
lean_inc(v_usedHyps_1418_);
lean_inc(v_hypQueue_1417_);
lean_inc(v_satExpr_1416_);
lean_dec(v___x_1414_);
v___x_1423_ = lean_box(0);
v_isShared_1424_ = v_isSharedCheck_1501_;
goto v_resetjp_1422_;
}
v_resetjp_1422_:
{
lean_object* v_funState_1425_; lean_object* v_bitvecState_1426_; lean_object* v_eprState_1427_; lean_object* v_preprocessCaches_1428_; lean_object* v_satSolver_1429_; lean_object* v___x_1431_; uint8_t v_isShared_1432_; uint8_t v_isSharedCheck_1500_; 
v_funState_1425_ = lean_ctor_get(v_theoryState_1415_, 0);
v_bitvecState_1426_ = lean_ctor_get(v_theoryState_1415_, 1);
v_eprState_1427_ = lean_ctor_get(v_theoryState_1415_, 2);
v_preprocessCaches_1428_ = lean_ctor_get(v_theoryState_1415_, 3);
v_satSolver_1429_ = lean_ctor_get(v_theoryState_1415_, 4);
v_isSharedCheck_1500_ = !lean_is_exclusive(v_theoryState_1415_);
if (v_isSharedCheck_1500_ == 0)
{
v___x_1431_ = v_theoryState_1415_;
v_isShared_1432_ = v_isSharedCheck_1500_;
goto v_resetjp_1430_;
}
else
{
lean_inc(v_satSolver_1429_);
lean_inc(v_preprocessCaches_1428_);
lean_inc(v_eprState_1427_);
lean_inc(v_bitvecState_1426_);
lean_inc(v_funState_1425_);
lean_dec(v_theoryState_1415_);
v___x_1431_ = lean_box(0);
v_isShared_1432_ = v_isSharedCheck_1500_;
goto v_resetjp_1430_;
}
v_resetjp_1430_:
{
lean_object* v___x_1433_; lean_object* v___x_1435_; 
v___x_1433_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6);
if (v_isShared_1432_ == 0)
{
lean_ctor_set(v___x_1431_, 3, v___x_1433_);
v___x_1435_ = v___x_1431_;
goto v_reusejp_1434_;
}
else
{
lean_object* v_reuseFailAlloc_1499_; 
v_reuseFailAlloc_1499_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1499_, 0, v_funState_1425_);
lean_ctor_set(v_reuseFailAlloc_1499_, 1, v_bitvecState_1426_);
lean_ctor_set(v_reuseFailAlloc_1499_, 2, v_eprState_1427_);
lean_ctor_set(v_reuseFailAlloc_1499_, 3, v___x_1433_);
lean_ctor_set(v_reuseFailAlloc_1499_, 4, v_satSolver_1429_);
v___x_1435_ = v_reuseFailAlloc_1499_;
goto v_reusejp_1434_;
}
v_reusejp_1434_:
{
lean_object* v___x_1437_; 
if (v_isShared_1424_ == 0)
{
lean_ctor_set(v___x_1423_, 3, v___x_1435_);
v___x_1437_ = v___x_1423_;
goto v_reusejp_1436_;
}
else
{
lean_object* v_reuseFailAlloc_1498_; 
v_reuseFailAlloc_1498_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1498_, 0, v_satExpr_1416_);
lean_ctor_set(v_reuseFailAlloc_1498_, 1, v_hypQueue_1417_);
lean_ctor_set(v_reuseFailAlloc_1498_, 2, v_usedHyps_1418_);
lean_ctor_set(v_reuseFailAlloc_1498_, 3, v___x_1435_);
lean_ctor_set(v_reuseFailAlloc_1498_, 4, v_solverTimeBudgetMs_1420_);
lean_ctor_set(v_reuseFailAlloc_1498_, 5, v_roundBudget_1421_);
lean_ctor_set_uint8(v_reuseFailAlloc_1498_, sizeof(void*)*6, v_didChange_1419_);
v___x_1437_ = v_reuseFailAlloc_1498_;
goto v_reusejp_1436_;
}
v_reusejp_1436_:
{
lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v_typeAnalysis_1445_; lean_object* v_target_1446_; lean_object* v_hypotheses_1447_; uint8_t v_didChange_1448_; lean_object* v_eprBvProblem_1449_; lean_object* v___x_1451_; uint8_t v_isShared_1452_; uint8_t v_isSharedCheck_1496_; 
v___x_1438_ = lean_st_ref_put(v_a_1375_, v___x_1437_);
v___x_1439_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__3, &l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__3);
v___x_1440_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__4));
v___x_1441_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__6, &l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__6_once, _init_l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__6);
v___x_1442_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_1442_, 0, v___x_1433_);
lean_ctor_set(v___x_1442_, 1, v___x_1439_);
lean_ctor_set(v___x_1442_, 2, v___x_1408_);
lean_ctor_set(v___x_1442_, 3, v___x_1440_);
lean_ctor_set(v___x_1442_, 4, v___x_1441_);
lean_ctor_set_uint8(v___x_1442_, sizeof(void*)*5, v___x_1409_);
v___x_1443_ = lean_st_mk_ref(v___x_1442_);
v___x_1444_ = lean_st_ref_take(v___x_1443_);
v_typeAnalysis_1445_ = lean_ctor_get(v___x_1444_, 1);
v_target_1446_ = lean_ctor_get(v___x_1444_, 2);
v_hypotheses_1447_ = lean_ctor_get(v___x_1444_, 3);
v_didChange_1448_ = lean_ctor_get_uint8(v___x_1444_, sizeof(void*)*5);
v_eprBvProblem_1449_ = lean_ctor_get(v___x_1444_, 4);
v_isSharedCheck_1496_ = !lean_is_exclusive(v___x_1444_);
if (v_isSharedCheck_1496_ == 0)
{
lean_object* v_unused_1497_; 
v_unused_1497_ = lean_ctor_get(v___x_1444_, 0);
lean_dec(v_unused_1497_);
v___x_1451_ = v___x_1444_;
v_isShared_1452_ = v_isSharedCheck_1496_;
goto v_resetjp_1450_;
}
else
{
lean_inc(v_eprBvProblem_1449_);
lean_inc(v_hypotheses_1447_);
lean_inc(v_target_1446_);
lean_inc(v_typeAnalysis_1445_);
lean_dec(v___x_1444_);
v___x_1451_ = lean_box(0);
v_isShared_1452_ = v_isSharedCheck_1496_;
goto v_resetjp_1450_;
}
v_resetjp_1450_:
{
lean_object* v___x_1454_; 
if (v_isShared_1452_ == 0)
{
lean_ctor_set(v___x_1451_, 0, v_preprocessCaches_1428_);
v___x_1454_ = v___x_1451_;
goto v_reusejp_1453_;
}
else
{
lean_object* v_reuseFailAlloc_1495_; 
v_reuseFailAlloc_1495_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1495_, 0, v_preprocessCaches_1428_);
lean_ctor_set(v_reuseFailAlloc_1495_, 1, v_typeAnalysis_1445_);
lean_ctor_set(v_reuseFailAlloc_1495_, 2, v_target_1446_);
lean_ctor_set(v_reuseFailAlloc_1495_, 3, v_hypotheses_1447_);
lean_ctor_set(v_reuseFailAlloc_1495_, 4, v_eprBvProblem_1449_);
lean_ctor_set_uint8(v_reuseFailAlloc_1495_, sizeof(void*)*5, v_didChange_1448_);
v___x_1454_ = v_reuseFailAlloc_1495_;
goto v_reusejp_1453_;
}
v_reusejp_1453_:
{
lean_object* v___x_1455_; lean_object* v___x_1456_; 
v___x_1455_ = lean_st_ref_put(v___x_1443_, v___x_1454_);
lean_inc(v_a_1384_);
lean_inc_ref(v_a_1383_);
lean_inc(v_a_1382_);
lean_inc_ref(v_a_1381_);
lean_inc(v_a_1380_);
lean_inc_ref(v_a_1379_);
lean_inc(v_a_1378_);
lean_inc_ref(v_a_1377_);
lean_inc(v_a_1376_);
lean_inc(v___x_1443_);
v___x_1456_ = lean_apply_12(v_x_1373_, v___x_1413_, v___x_1443_, v_a_1376_, v_a_1377_, v_a_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_, v_a_1383_, v_a_1384_, lean_box(0));
if (lean_ptr_tag(v___x_1456_) == 0)
{
lean_object* v_a_1457_; lean_object* v___x_1459_; uint8_t v_isShared_1460_; uint8_t v_isSharedCheck_1494_; 
v_a_1457_ = lean_ctor_get(v___x_1456_, 0);
v_isSharedCheck_1494_ = !lean_is_exclusive(v___x_1456_);
if (v_isSharedCheck_1494_ == 0)
{
v___x_1459_ = v___x_1456_;
v_isShared_1460_ = v_isSharedCheck_1494_;
goto v_resetjp_1458_;
}
else
{
lean_inc(v_a_1457_);
lean_dec(v___x_1456_);
v___x_1459_ = lean_box(0);
v_isShared_1460_ = v_isSharedCheck_1494_;
goto v_resetjp_1458_;
}
v_resetjp_1458_:
{
lean_object* v___x_1461_; lean_object* v_caches_1462_; lean_object* v___x_1463_; lean_object* v_theoryState_1464_; lean_object* v_satExpr_1465_; lean_object* v_hypQueue_1466_; lean_object* v_usedHyps_1467_; uint8_t v_didChange_1468_; lean_object* v_solverTimeBudgetMs_1469_; lean_object* v_roundBudget_1470_; lean_object* v___x_1472_; uint8_t v_isShared_1473_; uint8_t v_isSharedCheck_1493_; 
v___x_1461_ = lean_st_ref_get(v___x_1443_);
lean_dec(v___x_1443_);
v_caches_1462_ = lean_ctor_get(v___x_1461_, 0);
lean_inc_ref(v_caches_1462_);
lean_dec(v___x_1461_);
v___x_1463_ = lean_st_ref_take(v_a_1375_);
v_theoryState_1464_ = lean_ctor_get(v___x_1463_, 3);
v_satExpr_1465_ = lean_ctor_get(v___x_1463_, 0);
v_hypQueue_1466_ = lean_ctor_get(v___x_1463_, 1);
v_usedHyps_1467_ = lean_ctor_get(v___x_1463_, 2);
v_didChange_1468_ = lean_ctor_get_uint8(v___x_1463_, sizeof(void*)*6);
v_solverTimeBudgetMs_1469_ = lean_ctor_get(v___x_1463_, 4);
v_roundBudget_1470_ = lean_ctor_get(v___x_1463_, 5);
v_isSharedCheck_1493_ = !lean_is_exclusive(v___x_1463_);
if (v_isSharedCheck_1493_ == 0)
{
v___x_1472_ = v___x_1463_;
v_isShared_1473_ = v_isSharedCheck_1493_;
goto v_resetjp_1471_;
}
else
{
lean_inc(v_roundBudget_1470_);
lean_inc(v_solverTimeBudgetMs_1469_);
lean_inc(v_theoryState_1464_);
lean_inc(v_usedHyps_1467_);
lean_inc(v_hypQueue_1466_);
lean_inc(v_satExpr_1465_);
lean_dec(v___x_1463_);
v___x_1472_ = lean_box(0);
v_isShared_1473_ = v_isSharedCheck_1493_;
goto v_resetjp_1471_;
}
v_resetjp_1471_:
{
lean_object* v_funState_1474_; lean_object* v_bitvecState_1475_; lean_object* v_eprState_1476_; lean_object* v_satSolver_1477_; lean_object* v___x_1479_; uint8_t v_isShared_1480_; uint8_t v_isSharedCheck_1491_; 
v_funState_1474_ = lean_ctor_get(v_theoryState_1464_, 0);
v_bitvecState_1475_ = lean_ctor_get(v_theoryState_1464_, 1);
v_eprState_1476_ = lean_ctor_get(v_theoryState_1464_, 2);
v_satSolver_1477_ = lean_ctor_get(v_theoryState_1464_, 4);
v_isSharedCheck_1491_ = !lean_is_exclusive(v_theoryState_1464_);
if (v_isSharedCheck_1491_ == 0)
{
lean_object* v_unused_1492_; 
v_unused_1492_ = lean_ctor_get(v_theoryState_1464_, 3);
lean_dec(v_unused_1492_);
v___x_1479_ = v_theoryState_1464_;
v_isShared_1480_ = v_isSharedCheck_1491_;
goto v_resetjp_1478_;
}
else
{
lean_inc(v_satSolver_1477_);
lean_inc(v_eprState_1476_);
lean_inc(v_bitvecState_1475_);
lean_inc(v_funState_1474_);
lean_dec(v_theoryState_1464_);
v___x_1479_ = lean_box(0);
v_isShared_1480_ = v_isSharedCheck_1491_;
goto v_resetjp_1478_;
}
v_resetjp_1478_:
{
lean_object* v___x_1482_; 
if (v_isShared_1480_ == 0)
{
lean_ctor_set(v___x_1479_, 3, v_caches_1462_);
v___x_1482_ = v___x_1479_;
goto v_reusejp_1481_;
}
else
{
lean_object* v_reuseFailAlloc_1490_; 
v_reuseFailAlloc_1490_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1490_, 0, v_funState_1474_);
lean_ctor_set(v_reuseFailAlloc_1490_, 1, v_bitvecState_1475_);
lean_ctor_set(v_reuseFailAlloc_1490_, 2, v_eprState_1476_);
lean_ctor_set(v_reuseFailAlloc_1490_, 3, v_caches_1462_);
lean_ctor_set(v_reuseFailAlloc_1490_, 4, v_satSolver_1477_);
v___x_1482_ = v_reuseFailAlloc_1490_;
goto v_reusejp_1481_;
}
v_reusejp_1481_:
{
lean_object* v___x_1484_; 
if (v_isShared_1473_ == 0)
{
lean_ctor_set(v___x_1472_, 3, v___x_1482_);
v___x_1484_ = v___x_1472_;
goto v_reusejp_1483_;
}
else
{
lean_object* v_reuseFailAlloc_1489_; 
v_reuseFailAlloc_1489_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1489_, 0, v_satExpr_1465_);
lean_ctor_set(v_reuseFailAlloc_1489_, 1, v_hypQueue_1466_);
lean_ctor_set(v_reuseFailAlloc_1489_, 2, v_usedHyps_1467_);
lean_ctor_set(v_reuseFailAlloc_1489_, 3, v___x_1482_);
lean_ctor_set(v_reuseFailAlloc_1489_, 4, v_solverTimeBudgetMs_1469_);
lean_ctor_set(v_reuseFailAlloc_1489_, 5, v_roundBudget_1470_);
lean_ctor_set_uint8(v_reuseFailAlloc_1489_, sizeof(void*)*6, v_didChange_1468_);
v___x_1484_ = v_reuseFailAlloc_1489_;
goto v_reusejp_1483_;
}
v_reusejp_1483_:
{
lean_object* v___x_1485_; lean_object* v___x_1487_; 
v___x_1485_ = lean_st_ref_put(v_a_1375_, v___x_1484_);
if (v_isShared_1460_ == 0)
{
v___x_1487_ = v___x_1459_;
goto v_reusejp_1486_;
}
else
{
lean_object* v_reuseFailAlloc_1488_; 
v_reuseFailAlloc_1488_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1488_, 0, v_a_1457_);
v___x_1487_ = v_reuseFailAlloc_1488_;
goto v_reusejp_1486_;
}
v_reusejp_1486_:
{
return v___x_1487_;
}
}
}
}
}
}
}
else
{
lean_dec(v___x_1443_);
return v___x_1456_;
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
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___boxed(lean_object* v_x_1504_, lean_object* v_a_1505_, lean_object* v_a_1506_, lean_object* v_a_1507_, lean_object* v_a_1508_, lean_object* v_a_1509_, lean_object* v_a_1510_, lean_object* v_a_1511_, lean_object* v_a_1512_, lean_object* v_a_1513_, lean_object* v_a_1514_, lean_object* v_a_1515_, lean_object* v_a_1516_){
_start:
{
lean_object* v_res_1517_; 
v_res_1517_ = l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg(v_x_1504_, v_a_1505_, v_a_1506_, v_a_1507_, v_a_1508_, v_a_1509_, v_a_1510_, v_a_1511_, v_a_1512_, v_a_1513_, v_a_1514_, v_a_1515_);
lean_dec(v_a_1515_);
lean_dec_ref(v_a_1514_);
lean_dec(v_a_1513_);
lean_dec_ref(v_a_1512_);
lean_dec(v_a_1511_);
lean_dec_ref(v_a_1510_);
lean_dec(v_a_1509_);
lean_dec_ref(v_a_1508_);
lean_dec(v_a_1507_);
lean_dec(v_a_1506_);
lean_dec_ref(v_a_1505_);
return v_res_1517_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM(lean_object* v_00_u03b1_1518_, lean_object* v_x_1519_, lean_object* v_a_1520_, lean_object* v_a_1521_, lean_object* v_a_1522_, lean_object* v_a_1523_, lean_object* v_a_1524_, lean_object* v_a_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_, lean_object* v_a_1528_, lean_object* v_a_1529_, lean_object* v_a_1530_, lean_object* v_a_1531_, lean_object* v_a_1532_, lean_object* v_a_1533_){
_start:
{
lean_object* v_goal_1535_; lean_object* v_tacticContext_1536_; lean_object* v___x_1537_; lean_object* v_config_1538_; lean_object* v_mode_1539_; lean_object* v_timeout_1540_; uint8_t v_trimProofs_1541_; uint8_t v_binaryProofs_1542_; uint8_t v_acNf_1543_; uint8_t v_andFlattening_1544_; uint8_t v_embeddedConstraintSubst_1545_; uint8_t v_graphviz_1546_; lean_object* v_maxSteps_1547_; uint8_t v_solverMode_1548_; uint8_t v_uf_1549_; lean_object* v_cegarRounds_1550_; uint8_t v_eprSymBreak_1551_; uint8_t v_eprProjections_1552_; uint8_t v_eprRepairStratification_1553_; lean_object* v___x_1555_; uint8_t v_isShared_1556_; uint8_t v_isSharedCheck_1652_; 
v_goal_1535_ = lean_ctor_get(v_a_1520_, 0);
v_tacticContext_1536_ = lean_ctor_get(v_a_1520_, 2);
lean_inc_ref(v_tacticContext_1536_);
v___x_1537_ = l_Lean_Meta_Tactic_BVDecide_TacticContext_preProcessContext(v_tacticContext_1536_);
v_config_1538_ = lean_ctor_get(v___x_1537_, 0);
lean_inc_ref(v_config_1538_);
v_mode_1539_ = lean_ctor_get(v___x_1537_, 1);
lean_inc(v_mode_1539_);
lean_dec_ref(v___x_1537_);
v_timeout_1540_ = lean_ctor_get(v_config_1538_, 0);
v_trimProofs_1541_ = lean_ctor_get_uint8(v_config_1538_, sizeof(void*)*3);
v_binaryProofs_1542_ = lean_ctor_get_uint8(v_config_1538_, sizeof(void*)*3 + 1);
v_acNf_1543_ = lean_ctor_get_uint8(v_config_1538_, sizeof(void*)*3 + 2);
v_andFlattening_1544_ = lean_ctor_get_uint8(v_config_1538_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_1545_ = lean_ctor_get_uint8(v_config_1538_, sizeof(void*)*3 + 4);
v_graphviz_1546_ = lean_ctor_get_uint8(v_config_1538_, sizeof(void*)*3 + 8);
v_maxSteps_1547_ = lean_ctor_get(v_config_1538_, 1);
v_solverMode_1548_ = lean_ctor_get_uint8(v_config_1538_, sizeof(void*)*3 + 10);
v_uf_1549_ = lean_ctor_get_uint8(v_config_1538_, sizeof(void*)*3 + 11);
v_cegarRounds_1550_ = lean_ctor_get(v_config_1538_, 2);
v_eprSymBreak_1551_ = lean_ctor_get_uint8(v_config_1538_, sizeof(void*)*3 + 13);
v_eprProjections_1552_ = lean_ctor_get_uint8(v_config_1538_, sizeof(void*)*3 + 14);
v_eprRepairStratification_1553_ = lean_ctor_get_uint8(v_config_1538_, sizeof(void*)*3 + 15);
v_isSharedCheck_1652_ = !lean_is_exclusive(v_config_1538_);
if (v_isSharedCheck_1652_ == 0)
{
v___x_1555_ = v_config_1538_;
v_isShared_1556_ = v_isSharedCheck_1652_;
goto v_resetjp_1554_;
}
else
{
lean_inc(v_cegarRounds_1550_);
lean_inc(v_maxSteps_1547_);
lean_inc(v_timeout_1540_);
lean_dec(v_config_1538_);
v___x_1555_ = lean_box(0);
v_isShared_1556_ = v_isSharedCheck_1652_;
goto v_resetjp_1554_;
}
v_resetjp_1554_:
{
lean_object* v___x_1557_; uint8_t v___x_1558_; lean_object* v___x_1560_; 
lean_inc(v_goal_1535_);
v___x_1557_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1557_, 0, v_goal_1535_);
v___x_1558_ = 0;
if (v_isShared_1556_ == 0)
{
v___x_1560_ = v___x_1555_;
goto v_reusejp_1559_;
}
else
{
lean_object* v_reuseFailAlloc_1651_; 
v_reuseFailAlloc_1651_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_1651_, 0, v_timeout_1540_);
lean_ctor_set(v_reuseFailAlloc_1651_, 1, v_maxSteps_1547_);
lean_ctor_set(v_reuseFailAlloc_1651_, 2, v_cegarRounds_1550_);
lean_ctor_set_uint8(v_reuseFailAlloc_1651_, sizeof(void*)*3, v_trimProofs_1541_);
lean_ctor_set_uint8(v_reuseFailAlloc_1651_, sizeof(void*)*3 + 1, v_binaryProofs_1542_);
lean_ctor_set_uint8(v_reuseFailAlloc_1651_, sizeof(void*)*3 + 2, v_acNf_1543_);
lean_ctor_set_uint8(v_reuseFailAlloc_1651_, sizeof(void*)*3 + 3, v_andFlattening_1544_);
lean_ctor_set_uint8(v_reuseFailAlloc_1651_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_1545_);
lean_ctor_set_uint8(v_reuseFailAlloc_1651_, sizeof(void*)*3 + 8, v_graphviz_1546_);
lean_ctor_set_uint8(v_reuseFailAlloc_1651_, sizeof(void*)*3 + 10, v_solverMode_1548_);
lean_ctor_set_uint8(v_reuseFailAlloc_1651_, sizeof(void*)*3 + 11, v_uf_1549_);
lean_ctor_set_uint8(v_reuseFailAlloc_1651_, sizeof(void*)*3 + 13, v_eprSymBreak_1551_);
lean_ctor_set_uint8(v_reuseFailAlloc_1651_, sizeof(void*)*3 + 14, v_eprProjections_1552_);
lean_ctor_set_uint8(v_reuseFailAlloc_1651_, sizeof(void*)*3 + 15, v_eprRepairStratification_1553_);
v___x_1560_ = v_reuseFailAlloc_1651_;
goto v_reusejp_1559_;
}
v_reusejp_1559_:
{
lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v_theoryState_1564_; lean_object* v_satExpr_1565_; lean_object* v_hypQueue_1566_; lean_object* v_usedHyps_1567_; uint8_t v_didChange_1568_; lean_object* v_solverTimeBudgetMs_1569_; lean_object* v_roundBudget_1570_; lean_object* v___x_1572_; uint8_t v_isShared_1573_; uint8_t v_isSharedCheck_1650_; 
lean_ctor_set_uint8(v___x_1560_, sizeof(void*)*3 + 5, v___x_1558_);
lean_ctor_set_uint8(v___x_1560_, sizeof(void*)*3 + 6, v___x_1558_);
lean_ctor_set_uint8(v___x_1560_, sizeof(void*)*3 + 7, v___x_1558_);
lean_ctor_set_uint8(v___x_1560_, sizeof(void*)*3 + 9, v___x_1558_);
lean_ctor_set_uint8(v___x_1560_, sizeof(void*)*3 + 12, v___x_1558_);
v___x_1561_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__0));
v___x_1562_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessContext_new(v_mode_1539_, v___x_1560_, v___x_1561_);
v___x_1563_ = lean_st_ref_take(v_a_1521_);
v_theoryState_1564_ = lean_ctor_get(v___x_1563_, 3);
v_satExpr_1565_ = lean_ctor_get(v___x_1563_, 0);
v_hypQueue_1566_ = lean_ctor_get(v___x_1563_, 1);
v_usedHyps_1567_ = lean_ctor_get(v___x_1563_, 2);
v_didChange_1568_ = lean_ctor_get_uint8(v___x_1563_, sizeof(void*)*6);
v_solverTimeBudgetMs_1569_ = lean_ctor_get(v___x_1563_, 4);
v_roundBudget_1570_ = lean_ctor_get(v___x_1563_, 5);
v_isSharedCheck_1650_ = !lean_is_exclusive(v___x_1563_);
if (v_isSharedCheck_1650_ == 0)
{
v___x_1572_ = v___x_1563_;
v_isShared_1573_ = v_isSharedCheck_1650_;
goto v_resetjp_1571_;
}
else
{
lean_inc(v_roundBudget_1570_);
lean_inc(v_solverTimeBudgetMs_1569_);
lean_inc(v_theoryState_1564_);
lean_inc(v_usedHyps_1567_);
lean_inc(v_hypQueue_1566_);
lean_inc(v_satExpr_1565_);
lean_dec(v___x_1563_);
v___x_1572_ = lean_box(0);
v_isShared_1573_ = v_isSharedCheck_1650_;
goto v_resetjp_1571_;
}
v_resetjp_1571_:
{
lean_object* v_funState_1574_; lean_object* v_bitvecState_1575_; lean_object* v_eprState_1576_; lean_object* v_preprocessCaches_1577_; lean_object* v_satSolver_1578_; lean_object* v___x_1580_; uint8_t v_isShared_1581_; uint8_t v_isSharedCheck_1649_; 
v_funState_1574_ = lean_ctor_get(v_theoryState_1564_, 0);
v_bitvecState_1575_ = lean_ctor_get(v_theoryState_1564_, 1);
v_eprState_1576_ = lean_ctor_get(v_theoryState_1564_, 2);
v_preprocessCaches_1577_ = lean_ctor_get(v_theoryState_1564_, 3);
v_satSolver_1578_ = lean_ctor_get(v_theoryState_1564_, 4);
v_isSharedCheck_1649_ = !lean_is_exclusive(v_theoryState_1564_);
if (v_isSharedCheck_1649_ == 0)
{
v___x_1580_ = v_theoryState_1564_;
v_isShared_1581_ = v_isSharedCheck_1649_;
goto v_resetjp_1579_;
}
else
{
lean_inc(v_satSolver_1578_);
lean_inc(v_preprocessCaches_1577_);
lean_inc(v_eprState_1576_);
lean_inc(v_bitvecState_1575_);
lean_inc(v_funState_1574_);
lean_dec(v_theoryState_1564_);
v___x_1580_ = lean_box(0);
v_isShared_1581_ = v_isSharedCheck_1649_;
goto v_resetjp_1579_;
}
v_resetjp_1579_:
{
lean_object* v___x_1582_; lean_object* v___x_1584_; 
v___x_1582_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new___closed__6);
if (v_isShared_1581_ == 0)
{
lean_ctor_set(v___x_1580_, 3, v___x_1582_);
v___x_1584_ = v___x_1580_;
goto v_reusejp_1583_;
}
else
{
lean_object* v_reuseFailAlloc_1648_; 
v_reuseFailAlloc_1648_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1648_, 0, v_funState_1574_);
lean_ctor_set(v_reuseFailAlloc_1648_, 1, v_bitvecState_1575_);
lean_ctor_set(v_reuseFailAlloc_1648_, 2, v_eprState_1576_);
lean_ctor_set(v_reuseFailAlloc_1648_, 3, v___x_1582_);
lean_ctor_set(v_reuseFailAlloc_1648_, 4, v_satSolver_1578_);
v___x_1584_ = v_reuseFailAlloc_1648_;
goto v_reusejp_1583_;
}
v_reusejp_1583_:
{
lean_object* v___x_1586_; 
if (v_isShared_1573_ == 0)
{
lean_ctor_set(v___x_1572_, 3, v___x_1584_);
v___x_1586_ = v___x_1572_;
goto v_reusejp_1585_;
}
else
{
lean_object* v_reuseFailAlloc_1647_; 
v_reuseFailAlloc_1647_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1647_, 0, v_satExpr_1565_);
lean_ctor_set(v_reuseFailAlloc_1647_, 1, v_hypQueue_1566_);
lean_ctor_set(v_reuseFailAlloc_1647_, 2, v_usedHyps_1567_);
lean_ctor_set(v_reuseFailAlloc_1647_, 3, v___x_1584_);
lean_ctor_set(v_reuseFailAlloc_1647_, 4, v_solverTimeBudgetMs_1569_);
lean_ctor_set(v_reuseFailAlloc_1647_, 5, v_roundBudget_1570_);
lean_ctor_set_uint8(v_reuseFailAlloc_1647_, sizeof(void*)*6, v_didChange_1568_);
v___x_1586_ = v_reuseFailAlloc_1647_;
goto v_reusejp_1585_;
}
v_reusejp_1585_:
{
lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v_typeAnalysis_1594_; lean_object* v_target_1595_; lean_object* v_hypotheses_1596_; uint8_t v_didChange_1597_; lean_object* v_eprBvProblem_1598_; lean_object* v___x_1600_; uint8_t v_isShared_1601_; uint8_t v_isSharedCheck_1645_; 
v___x_1587_ = lean_st_ref_put(v_a_1521_, v___x_1586_);
v___x_1588_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__3, &l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__3);
v___x_1589_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__4));
v___x_1590_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__6, &l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__6_once, _init_l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM___redArg___closed__6);
v___x_1591_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_1591_, 0, v___x_1582_);
lean_ctor_set(v___x_1591_, 1, v___x_1588_);
lean_ctor_set(v___x_1591_, 2, v___x_1557_);
lean_ctor_set(v___x_1591_, 3, v___x_1589_);
lean_ctor_set(v___x_1591_, 4, v___x_1590_);
lean_ctor_set_uint8(v___x_1591_, sizeof(void*)*5, v___x_1558_);
v___x_1592_ = lean_st_mk_ref(v___x_1591_);
v___x_1593_ = lean_st_ref_take(v___x_1592_);
v_typeAnalysis_1594_ = lean_ctor_get(v___x_1593_, 1);
v_target_1595_ = lean_ctor_get(v___x_1593_, 2);
v_hypotheses_1596_ = lean_ctor_get(v___x_1593_, 3);
v_didChange_1597_ = lean_ctor_get_uint8(v___x_1593_, sizeof(void*)*5);
v_eprBvProblem_1598_ = lean_ctor_get(v___x_1593_, 4);
v_isSharedCheck_1645_ = !lean_is_exclusive(v___x_1593_);
if (v_isSharedCheck_1645_ == 0)
{
lean_object* v_unused_1646_; 
v_unused_1646_ = lean_ctor_get(v___x_1593_, 0);
lean_dec(v_unused_1646_);
v___x_1600_ = v___x_1593_;
v_isShared_1601_ = v_isSharedCheck_1645_;
goto v_resetjp_1599_;
}
else
{
lean_inc(v_eprBvProblem_1598_);
lean_inc(v_hypotheses_1596_);
lean_inc(v_target_1595_);
lean_inc(v_typeAnalysis_1594_);
lean_dec(v___x_1593_);
v___x_1600_ = lean_box(0);
v_isShared_1601_ = v_isSharedCheck_1645_;
goto v_resetjp_1599_;
}
v_resetjp_1599_:
{
lean_object* v___x_1603_; 
if (v_isShared_1601_ == 0)
{
lean_ctor_set(v___x_1600_, 0, v_preprocessCaches_1577_);
v___x_1603_ = v___x_1600_;
goto v_reusejp_1602_;
}
else
{
lean_object* v_reuseFailAlloc_1644_; 
v_reuseFailAlloc_1644_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1644_, 0, v_preprocessCaches_1577_);
lean_ctor_set(v_reuseFailAlloc_1644_, 1, v_typeAnalysis_1594_);
lean_ctor_set(v_reuseFailAlloc_1644_, 2, v_target_1595_);
lean_ctor_set(v_reuseFailAlloc_1644_, 3, v_hypotheses_1596_);
lean_ctor_set(v_reuseFailAlloc_1644_, 4, v_eprBvProblem_1598_);
lean_ctor_set_uint8(v_reuseFailAlloc_1644_, sizeof(void*)*5, v_didChange_1597_);
v___x_1603_ = v_reuseFailAlloc_1644_;
goto v_reusejp_1602_;
}
v_reusejp_1602_:
{
lean_object* v___x_1604_; lean_object* v___x_1605_; 
v___x_1604_ = lean_st_ref_put(v___x_1592_, v___x_1603_);
lean_inc(v_a_1533_);
lean_inc_ref(v_a_1532_);
lean_inc(v_a_1531_);
lean_inc_ref(v_a_1530_);
lean_inc(v_a_1529_);
lean_inc_ref(v_a_1528_);
lean_inc(v_a_1527_);
lean_inc_ref(v_a_1526_);
lean_inc(v_a_1525_);
lean_inc(v___x_1592_);
v___x_1605_ = lean_apply_12(v_x_1519_, v___x_1562_, v___x_1592_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_, v_a_1532_, v_a_1533_, lean_box(0));
if (lean_ptr_tag(v___x_1605_) == 0)
{
lean_object* v_a_1606_; lean_object* v___x_1608_; uint8_t v_isShared_1609_; uint8_t v_isSharedCheck_1643_; 
v_a_1606_ = lean_ctor_get(v___x_1605_, 0);
v_isSharedCheck_1643_ = !lean_is_exclusive(v___x_1605_);
if (v_isSharedCheck_1643_ == 0)
{
v___x_1608_ = v___x_1605_;
v_isShared_1609_ = v_isSharedCheck_1643_;
goto v_resetjp_1607_;
}
else
{
lean_inc(v_a_1606_);
lean_dec(v___x_1605_);
v___x_1608_ = lean_box(0);
v_isShared_1609_ = v_isSharedCheck_1643_;
goto v_resetjp_1607_;
}
v_resetjp_1607_:
{
lean_object* v___x_1610_; lean_object* v_caches_1611_; lean_object* v___x_1612_; lean_object* v_theoryState_1613_; lean_object* v_satExpr_1614_; lean_object* v_hypQueue_1615_; lean_object* v_usedHyps_1616_; uint8_t v_didChange_1617_; lean_object* v_solverTimeBudgetMs_1618_; lean_object* v_roundBudget_1619_; lean_object* v___x_1621_; uint8_t v_isShared_1622_; uint8_t v_isSharedCheck_1642_; 
v___x_1610_ = lean_st_ref_get(v___x_1592_);
lean_dec(v___x_1592_);
v_caches_1611_ = lean_ctor_get(v___x_1610_, 0);
lean_inc_ref(v_caches_1611_);
lean_dec(v___x_1610_);
v___x_1612_ = lean_st_ref_take(v_a_1521_);
v_theoryState_1613_ = lean_ctor_get(v___x_1612_, 3);
v_satExpr_1614_ = lean_ctor_get(v___x_1612_, 0);
v_hypQueue_1615_ = lean_ctor_get(v___x_1612_, 1);
v_usedHyps_1616_ = lean_ctor_get(v___x_1612_, 2);
v_didChange_1617_ = lean_ctor_get_uint8(v___x_1612_, sizeof(void*)*6);
v_solverTimeBudgetMs_1618_ = lean_ctor_get(v___x_1612_, 4);
v_roundBudget_1619_ = lean_ctor_get(v___x_1612_, 5);
v_isSharedCheck_1642_ = !lean_is_exclusive(v___x_1612_);
if (v_isSharedCheck_1642_ == 0)
{
v___x_1621_ = v___x_1612_;
v_isShared_1622_ = v_isSharedCheck_1642_;
goto v_resetjp_1620_;
}
else
{
lean_inc(v_roundBudget_1619_);
lean_inc(v_solverTimeBudgetMs_1618_);
lean_inc(v_theoryState_1613_);
lean_inc(v_usedHyps_1616_);
lean_inc(v_hypQueue_1615_);
lean_inc(v_satExpr_1614_);
lean_dec(v___x_1612_);
v___x_1621_ = lean_box(0);
v_isShared_1622_ = v_isSharedCheck_1642_;
goto v_resetjp_1620_;
}
v_resetjp_1620_:
{
lean_object* v_funState_1623_; lean_object* v_bitvecState_1624_; lean_object* v_eprState_1625_; lean_object* v_satSolver_1626_; lean_object* v___x_1628_; uint8_t v_isShared_1629_; uint8_t v_isSharedCheck_1640_; 
v_funState_1623_ = lean_ctor_get(v_theoryState_1613_, 0);
v_bitvecState_1624_ = lean_ctor_get(v_theoryState_1613_, 1);
v_eprState_1625_ = lean_ctor_get(v_theoryState_1613_, 2);
v_satSolver_1626_ = lean_ctor_get(v_theoryState_1613_, 4);
v_isSharedCheck_1640_ = !lean_is_exclusive(v_theoryState_1613_);
if (v_isSharedCheck_1640_ == 0)
{
lean_object* v_unused_1641_; 
v_unused_1641_ = lean_ctor_get(v_theoryState_1613_, 3);
lean_dec(v_unused_1641_);
v___x_1628_ = v_theoryState_1613_;
v_isShared_1629_ = v_isSharedCheck_1640_;
goto v_resetjp_1627_;
}
else
{
lean_inc(v_satSolver_1626_);
lean_inc(v_eprState_1625_);
lean_inc(v_bitvecState_1624_);
lean_inc(v_funState_1623_);
lean_dec(v_theoryState_1613_);
v___x_1628_ = lean_box(0);
v_isShared_1629_ = v_isSharedCheck_1640_;
goto v_resetjp_1627_;
}
v_resetjp_1627_:
{
lean_object* v___x_1631_; 
if (v_isShared_1629_ == 0)
{
lean_ctor_set(v___x_1628_, 3, v_caches_1611_);
v___x_1631_ = v___x_1628_;
goto v_reusejp_1630_;
}
else
{
lean_object* v_reuseFailAlloc_1639_; 
v_reuseFailAlloc_1639_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1639_, 0, v_funState_1623_);
lean_ctor_set(v_reuseFailAlloc_1639_, 1, v_bitvecState_1624_);
lean_ctor_set(v_reuseFailAlloc_1639_, 2, v_eprState_1625_);
lean_ctor_set(v_reuseFailAlloc_1639_, 3, v_caches_1611_);
lean_ctor_set(v_reuseFailAlloc_1639_, 4, v_satSolver_1626_);
v___x_1631_ = v_reuseFailAlloc_1639_;
goto v_reusejp_1630_;
}
v_reusejp_1630_:
{
lean_object* v___x_1633_; 
if (v_isShared_1622_ == 0)
{
lean_ctor_set(v___x_1621_, 3, v___x_1631_);
v___x_1633_ = v___x_1621_;
goto v_reusejp_1632_;
}
else
{
lean_object* v_reuseFailAlloc_1638_; 
v_reuseFailAlloc_1638_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1638_, 0, v_satExpr_1614_);
lean_ctor_set(v_reuseFailAlloc_1638_, 1, v_hypQueue_1615_);
lean_ctor_set(v_reuseFailAlloc_1638_, 2, v_usedHyps_1616_);
lean_ctor_set(v_reuseFailAlloc_1638_, 3, v___x_1631_);
lean_ctor_set(v_reuseFailAlloc_1638_, 4, v_solverTimeBudgetMs_1618_);
lean_ctor_set(v_reuseFailAlloc_1638_, 5, v_roundBudget_1619_);
lean_ctor_set_uint8(v_reuseFailAlloc_1638_, sizeof(void*)*6, v_didChange_1617_);
v___x_1633_ = v_reuseFailAlloc_1638_;
goto v_reusejp_1632_;
}
v_reusejp_1632_:
{
lean_object* v___x_1634_; lean_object* v___x_1636_; 
v___x_1634_ = lean_st_ref_put(v_a_1521_, v___x_1633_);
if (v_isShared_1609_ == 0)
{
v___x_1636_ = v___x_1608_;
goto v_reusejp_1635_;
}
else
{
lean_object* v_reuseFailAlloc_1637_; 
v_reuseFailAlloc_1637_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1637_, 0, v_a_1606_);
v___x_1636_ = v_reuseFailAlloc_1637_;
goto v_reusejp_1635_;
}
v_reusejp_1635_:
{
return v___x_1636_;
}
}
}
}
}
}
}
else
{
lean_dec(v___x_1592_);
return v___x_1605_;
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
lean_object* v_00_u03b1_1653_ = _args[0];
lean_object* v_x_1654_ = _args[1];
lean_object* v_a_1655_ = _args[2];
lean_object* v_a_1656_ = _args[3];
lean_object* v_a_1657_ = _args[4];
lean_object* v_a_1658_ = _args[5];
lean_object* v_a_1659_ = _args[6];
lean_object* v_a_1660_ = _args[7];
lean_object* v_a_1661_ = _args[8];
lean_object* v_a_1662_ = _args[9];
lean_object* v_a_1663_ = _args[10];
lean_object* v_a_1664_ = _args[11];
lean_object* v_a_1665_ = _args[12];
lean_object* v_a_1666_ = _args[13];
lean_object* v_a_1667_ = _args[14];
lean_object* v_a_1668_ = _args[15];
lean_object* v_a_1669_ = _args[16];
_start:
{
lean_object* v_res_1670_; 
v_res_1670_ = l_Lean_Meta_Tactic_BVDecide_CegarM_liftPreProcessM(v_00_u03b1_1653_, v_x_1654_, v_a_1655_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_, v_a_1660_, v_a_1661_, v_a_1662_, v_a_1663_, v_a_1664_, v_a_1665_, v_a_1666_, v_a_1667_, v_a_1668_);
lean_dec(v_a_1668_);
lean_dec_ref(v_a_1667_);
lean_dec(v_a_1666_);
lean_dec_ref(v_a_1665_);
lean_dec(v_a_1664_);
lean_dec_ref(v_a_1663_);
lean_dec(v_a_1662_);
lean_dec_ref(v_a_1661_);
lean_dec(v_a_1660_);
lean_dec(v_a_1659_);
lean_dec_ref(v_a_1658_);
lean_dec(v_a_1657_);
lean_dec(v_a_1656_);
lean_dec_ref(v_a_1655_);
return v_res_1670_;
}
}
static lean_object* _init_l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__0(void){
_start:
{
lean_object* v___x_1671_; 
v___x_1671_ = l_instMonadEIO___redArg();
return v___x_1671_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2(lean_object* v_msg_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_, lean_object* v___y_1686_, lean_object* v___y_1687_){
_start:
{
lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v_toApplicative_1691_; lean_object* v___x_1693_; uint8_t v_isShared_1694_; uint8_t v_isSharedCheck_1759_; 
v___x_1689_ = lean_obj_once(&l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__0, &l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__0_once, _init_l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__0);
v___x_1690_ = l_StateRefT_x27_instMonad___redArg(v___x_1689_);
v_toApplicative_1691_ = lean_ctor_get(v___x_1690_, 0);
v_isSharedCheck_1759_ = !lean_is_exclusive(v___x_1690_);
if (v_isSharedCheck_1759_ == 0)
{
lean_object* v_unused_1760_; 
v_unused_1760_ = lean_ctor_get(v___x_1690_, 1);
lean_dec(v_unused_1760_);
v___x_1693_ = v___x_1690_;
v_isShared_1694_ = v_isSharedCheck_1759_;
goto v_resetjp_1692_;
}
else
{
lean_inc(v_toApplicative_1691_);
lean_dec(v___x_1690_);
v___x_1693_ = lean_box(0);
v_isShared_1694_ = v_isSharedCheck_1759_;
goto v_resetjp_1692_;
}
v_resetjp_1692_:
{
lean_object* v_toFunctor_1695_; lean_object* v_toSeq_1696_; lean_object* v_toSeqLeft_1697_; lean_object* v_toSeqRight_1698_; lean_object* v___x_1700_; uint8_t v_isShared_1701_; uint8_t v_isSharedCheck_1757_; 
v_toFunctor_1695_ = lean_ctor_get(v_toApplicative_1691_, 0);
v_toSeq_1696_ = lean_ctor_get(v_toApplicative_1691_, 2);
v_toSeqLeft_1697_ = lean_ctor_get(v_toApplicative_1691_, 3);
v_toSeqRight_1698_ = lean_ctor_get(v_toApplicative_1691_, 4);
v_isSharedCheck_1757_ = !lean_is_exclusive(v_toApplicative_1691_);
if (v_isSharedCheck_1757_ == 0)
{
lean_object* v_unused_1758_; 
v_unused_1758_ = lean_ctor_get(v_toApplicative_1691_, 1);
lean_dec(v_unused_1758_);
v___x_1700_ = v_toApplicative_1691_;
v_isShared_1701_ = v_isSharedCheck_1757_;
goto v_resetjp_1699_;
}
else
{
lean_inc(v_toSeqRight_1698_);
lean_inc(v_toSeqLeft_1697_);
lean_inc(v_toSeq_1696_);
lean_inc(v_toFunctor_1695_);
lean_dec(v_toApplicative_1691_);
v___x_1700_ = lean_box(0);
v_isShared_1701_ = v_isSharedCheck_1757_;
goto v_resetjp_1699_;
}
v_resetjp_1699_:
{
lean_object* v___f_1702_; lean_object* v___f_1703_; lean_object* v___f_1704_; lean_object* v___f_1705_; lean_object* v___x_1706_; lean_object* v___f_1707_; lean_object* v___f_1708_; lean_object* v___f_1709_; lean_object* v___x_1711_; 
v___f_1702_ = ((lean_object*)(l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__1));
v___f_1703_ = ((lean_object*)(l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__2));
lean_inc_ref(v_toFunctor_1695_);
v___f_1704_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1704_, 0, v_toFunctor_1695_);
v___f_1705_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1705_, 0, v_toFunctor_1695_);
v___x_1706_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1706_, 0, v___f_1704_);
lean_ctor_set(v___x_1706_, 1, v___f_1705_);
v___f_1707_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1707_, 0, v_toSeqRight_1698_);
v___f_1708_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1708_, 0, v_toSeqLeft_1697_);
v___f_1709_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1709_, 0, v_toSeq_1696_);
if (v_isShared_1701_ == 0)
{
lean_ctor_set(v___x_1700_, 4, v___f_1707_);
lean_ctor_set(v___x_1700_, 3, v___f_1708_);
lean_ctor_set(v___x_1700_, 2, v___f_1709_);
lean_ctor_set(v___x_1700_, 1, v___f_1702_);
lean_ctor_set(v___x_1700_, 0, v___x_1706_);
v___x_1711_ = v___x_1700_;
goto v_reusejp_1710_;
}
else
{
lean_object* v_reuseFailAlloc_1756_; 
v_reuseFailAlloc_1756_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1756_, 0, v___x_1706_);
lean_ctor_set(v_reuseFailAlloc_1756_, 1, v___f_1702_);
lean_ctor_set(v_reuseFailAlloc_1756_, 2, v___f_1709_);
lean_ctor_set(v_reuseFailAlloc_1756_, 3, v___f_1708_);
lean_ctor_set(v_reuseFailAlloc_1756_, 4, v___f_1707_);
v___x_1711_ = v_reuseFailAlloc_1756_;
goto v_reusejp_1710_;
}
v_reusejp_1710_:
{
lean_object* v___x_1713_; 
if (v_isShared_1694_ == 0)
{
lean_ctor_set(v___x_1693_, 1, v___f_1703_);
lean_ctor_set(v___x_1693_, 0, v___x_1711_);
v___x_1713_ = v___x_1693_;
goto v_reusejp_1712_;
}
else
{
lean_object* v_reuseFailAlloc_1755_; 
v_reuseFailAlloc_1755_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1755_, 0, v___x_1711_);
lean_ctor_set(v_reuseFailAlloc_1755_, 1, v___f_1703_);
v___x_1713_ = v_reuseFailAlloc_1755_;
goto v_reusejp_1712_;
}
v_reusejp_1712_:
{
lean_object* v___x_1714_; lean_object* v_toApplicative_1715_; lean_object* v___x_1717_; uint8_t v_isShared_1718_; uint8_t v_isSharedCheck_1753_; 
v___x_1714_ = l_StateRefT_x27_instMonad___redArg(v___x_1713_);
v_toApplicative_1715_ = lean_ctor_get(v___x_1714_, 0);
v_isSharedCheck_1753_ = !lean_is_exclusive(v___x_1714_);
if (v_isSharedCheck_1753_ == 0)
{
lean_object* v_unused_1754_; 
v_unused_1754_ = lean_ctor_get(v___x_1714_, 1);
lean_dec(v_unused_1754_);
v___x_1717_ = v___x_1714_;
v_isShared_1718_ = v_isSharedCheck_1753_;
goto v_resetjp_1716_;
}
else
{
lean_inc(v_toApplicative_1715_);
lean_dec(v___x_1714_);
v___x_1717_ = lean_box(0);
v_isShared_1718_ = v_isSharedCheck_1753_;
goto v_resetjp_1716_;
}
v_resetjp_1716_:
{
lean_object* v_toFunctor_1719_; lean_object* v_toSeq_1720_; lean_object* v_toSeqLeft_1721_; lean_object* v_toSeqRight_1722_; lean_object* v___x_1724_; uint8_t v_isShared_1725_; uint8_t v_isSharedCheck_1751_; 
v_toFunctor_1719_ = lean_ctor_get(v_toApplicative_1715_, 0);
v_toSeq_1720_ = lean_ctor_get(v_toApplicative_1715_, 2);
v_toSeqLeft_1721_ = lean_ctor_get(v_toApplicative_1715_, 3);
v_toSeqRight_1722_ = lean_ctor_get(v_toApplicative_1715_, 4);
v_isSharedCheck_1751_ = !lean_is_exclusive(v_toApplicative_1715_);
if (v_isSharedCheck_1751_ == 0)
{
lean_object* v_unused_1752_; 
v_unused_1752_ = lean_ctor_get(v_toApplicative_1715_, 1);
lean_dec(v_unused_1752_);
v___x_1724_ = v_toApplicative_1715_;
v_isShared_1725_ = v_isSharedCheck_1751_;
goto v_resetjp_1723_;
}
else
{
lean_inc(v_toSeqRight_1722_);
lean_inc(v_toSeqLeft_1721_);
lean_inc(v_toSeq_1720_);
lean_inc(v_toFunctor_1719_);
lean_dec(v_toApplicative_1715_);
v___x_1724_ = lean_box(0);
v_isShared_1725_ = v_isSharedCheck_1751_;
goto v_resetjp_1723_;
}
v_resetjp_1723_:
{
lean_object* v___f_1726_; lean_object* v___f_1727_; lean_object* v___f_1728_; lean_object* v___f_1729_; lean_object* v___x_1730_; lean_object* v___f_1731_; lean_object* v___f_1732_; lean_object* v___f_1733_; lean_object* v___x_1735_; 
v___f_1726_ = ((lean_object*)(l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__3));
v___f_1727_ = ((lean_object*)(l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___closed__4));
lean_inc_ref(v_toFunctor_1719_);
v___f_1728_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1728_, 0, v_toFunctor_1719_);
v___f_1729_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1729_, 0, v_toFunctor_1719_);
v___x_1730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1730_, 0, v___f_1728_);
lean_ctor_set(v___x_1730_, 1, v___f_1729_);
v___f_1731_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1731_, 0, v_toSeqRight_1722_);
v___f_1732_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1732_, 0, v_toSeqLeft_1721_);
v___f_1733_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1733_, 0, v_toSeq_1720_);
if (v_isShared_1725_ == 0)
{
lean_ctor_set(v___x_1724_, 4, v___f_1731_);
lean_ctor_set(v___x_1724_, 3, v___f_1732_);
lean_ctor_set(v___x_1724_, 2, v___f_1733_);
lean_ctor_set(v___x_1724_, 1, v___f_1726_);
lean_ctor_set(v___x_1724_, 0, v___x_1730_);
v___x_1735_ = v___x_1724_;
goto v_reusejp_1734_;
}
else
{
lean_object* v_reuseFailAlloc_1750_; 
v_reuseFailAlloc_1750_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1750_, 0, v___x_1730_);
lean_ctor_set(v_reuseFailAlloc_1750_, 1, v___f_1726_);
lean_ctor_set(v_reuseFailAlloc_1750_, 2, v___f_1733_);
lean_ctor_set(v_reuseFailAlloc_1750_, 3, v___f_1732_);
lean_ctor_set(v_reuseFailAlloc_1750_, 4, v___f_1731_);
v___x_1735_ = v_reuseFailAlloc_1750_;
goto v_reusejp_1734_;
}
v_reusejp_1734_:
{
lean_object* v___x_1737_; 
if (v_isShared_1718_ == 0)
{
lean_ctor_set(v___x_1717_, 1, v___f_1727_);
lean_ctor_set(v___x_1717_, 0, v___x_1735_);
v___x_1737_ = v___x_1717_;
goto v_reusejp_1736_;
}
else
{
lean_object* v_reuseFailAlloc_1749_; 
v_reuseFailAlloc_1749_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1749_, 0, v___x_1735_);
lean_ctor_set(v_reuseFailAlloc_1749_, 1, v___f_1727_);
v___x_1737_ = v_reuseFailAlloc_1749_;
goto v_reusejp_1736_;
}
v_reusejp_1736_:
{
lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___f_1746_; lean_object* v___x_3766__overap_1747_; lean_object* v___x_1748_; 
v___x_1738_ = l_StateRefT_x27_instMonad___redArg(v___x_1737_);
v___x_1739_ = l_ReaderT_instMonad___redArg(v___x_1738_);
v___x_1740_ = l_StateRefT_x27_instMonad___redArg(v___x_1739_);
v___x_1741_ = l_ReaderT_instMonad___redArg(v___x_1740_);
v___x_1742_ = l_ReaderT_instMonad___redArg(v___x_1741_);
v___x_1743_ = l_StateRefT_x27_instMonad___redArg(v___x_1742_);
v___x_1744_ = lean_box(0);
v___x_1745_ = l_instInhabitedOfMonad___redArg(v___x_1743_, v___x_1744_);
v___f_1746_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1746_, 0, v___x_1745_);
v___x_3766__overap_1747_ = lean_panic_fn_borrowed(v___f_1746_, v_msg_1676_);
lean_dec_ref(v___f_1746_);
lean_inc(v___y_1687_);
lean_inc_ref(v___y_1686_);
lean_inc(v___y_1685_);
lean_inc_ref(v___y_1684_);
lean_inc(v___y_1683_);
lean_inc_ref(v___y_1682_);
lean_inc(v___y_1681_);
lean_inc_ref(v___y_1680_);
lean_inc(v___y_1679_);
lean_inc(v___y_1678_);
lean_inc_ref(v___y_1677_);
v___x_1748_ = lean_apply_12(v___x_3766__overap_1747_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_, v___y_1683_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_, lean_box(0));
return v___x_1748_;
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2___boxed(lean_object* v_msg_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_, lean_object* v___y_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_, lean_object* v___y_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_){
_start:
{
lean_object* v_res_1774_; 
v_res_1774_ = l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2(v_msg_1761_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_, v___y_1766_, v___y_1767_, v___y_1768_, v___y_1769_, v___y_1770_, v___y_1771_, v___y_1772_);
lean_dec(v___y_1772_);
lean_dec_ref(v___y_1771_);
lean_dec(v___y_1770_);
lean_dec_ref(v___y_1769_);
lean_dec(v___y_1768_);
lean_dec_ref(v___y_1767_);
lean_dec(v___y_1766_);
lean_dec_ref(v___y_1765_);
lean_dec(v___y_1764_);
lean_dec(v___y_1763_);
lean_dec_ref(v___y_1762_);
return v_res_1774_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5_spec__8_spec__11___redArg(lean_object* v_x_1775_, lean_object* v_x_1776_){
_start:
{
if (!lean_is_scalar(v_x_1776_))
{
lean_object* v_key_1777_; lean_object* v_value_1778_; lean_object* v_tail_1779_; lean_object* v___x_1781_; uint8_t v_isShared_1782_; uint8_t v_isSharedCheck_1802_; 
v_key_1777_ = lean_ctor_get(v_x_1776_, 0);
v_value_1778_ = lean_ctor_get(v_x_1776_, 1);
v_tail_1779_ = lean_ctor_get(v_x_1776_, 2);
v_isSharedCheck_1802_ = !lean_is_exclusive(v_x_1776_);
if (v_isSharedCheck_1802_ == 0)
{
v___x_1781_ = v_x_1776_;
v_isShared_1782_ = v_isSharedCheck_1802_;
goto v_resetjp_1780_;
}
else
{
lean_inc(v_tail_1779_);
lean_inc(v_value_1778_);
lean_inc(v_key_1777_);
lean_dec(v_x_1776_);
v___x_1781_ = lean_box(0);
v_isShared_1782_ = v_isSharedCheck_1802_;
goto v_resetjp_1780_;
}
v_resetjp_1780_:
{
lean_object* v___x_1783_; uint64_t v___x_1784_; uint64_t v___x_1785_; uint64_t v___x_1786_; uint64_t v_fold_1787_; uint64_t v___x_1788_; uint64_t v___x_1789_; uint64_t v___x_1790_; size_t v___x_1791_; size_t v___x_1792_; size_t v___x_1793_; size_t v___x_1794_; size_t v___x_1795_; lean_object* v___x_1796_; lean_object* v___x_1798_; 
v___x_1783_ = lean_array_get_size(v_x_1775_);
v___x_1784_ = l_Lean_Expr_hash(v_key_1777_);
v___x_1785_ = 32ULL;
v___x_1786_ = lean_uint64_shift_right(v___x_1784_, v___x_1785_);
v_fold_1787_ = lean_uint64_xor(v___x_1784_, v___x_1786_);
v___x_1788_ = 16ULL;
v___x_1789_ = lean_uint64_shift_right(v_fold_1787_, v___x_1788_);
v___x_1790_ = lean_uint64_xor(v_fold_1787_, v___x_1789_);
v___x_1791_ = lean_uint64_to_usize(v___x_1790_);
v___x_1792_ = lean_usize_of_nat(v___x_1783_);
v___x_1793_ = ((size_t)1ULL);
v___x_1794_ = lean_usize_sub(v___x_1792_, v___x_1793_);
v___x_1795_ = lean_usize_land(v___x_1791_, v___x_1794_);
v___x_1796_ = lean_array_uget_borrowed(v_x_1775_, v___x_1795_);
lean_inc(v___x_1796_);
if (v_isShared_1782_ == 0)
{
lean_ctor_set(v___x_1781_, 2, v___x_1796_);
v___x_1798_ = v___x_1781_;
goto v_reusejp_1797_;
}
else
{
lean_object* v_reuseFailAlloc_1801_; 
v_reuseFailAlloc_1801_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1801_, 0, v_key_1777_);
lean_ctor_set(v_reuseFailAlloc_1801_, 1, v_value_1778_);
lean_ctor_set(v_reuseFailAlloc_1801_, 2, v___x_1796_);
v___x_1798_ = v_reuseFailAlloc_1801_;
goto v_reusejp_1797_;
}
v_reusejp_1797_:
{
lean_object* v___x_1799_; 
v___x_1799_ = lean_array_uset(v_x_1775_, v___x_1795_, v___x_1798_);
v_x_1775_ = v___x_1799_;
v_x_1776_ = v_tail_1779_;
goto _start;
}
}
}
else
{
return v_x_1775_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5_spec__8___redArg(lean_object* v_i_1803_, lean_object* v_source_1804_, lean_object* v_target_1805_){
_start:
{
lean_object* v___x_1806_; uint8_t v___x_1807_; 
v___x_1806_ = lean_array_get_size(v_source_1804_);
v___x_1807_ = lean_nat_dec_lt(v_i_1803_, v___x_1806_);
if (v___x_1807_ == 0)
{
lean_dec_ref(v_source_1804_);
lean_dec(v_i_1803_);
return v_target_1805_;
}
else
{
lean_object* v_xs_1808_; lean_object* v_es_1809_; lean_object* v___x_1810_; lean_object* v_source_1811_; lean_object* v_target_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; 
v_xs_1808_ = lean_ensure_exclusive_array(v_source_1804_);
v_es_1809_ = lean_array_fget_borrowed(v_xs_1808_, v_i_1803_);
v___x_1810_ = lean_box(0);
v_source_1811_ = lean_array_fset_exclusive_no_dec(v_xs_1808_, v_i_1803_, v___x_1810_);
v_target_1812_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5_spec__8_spec__11___redArg(v_target_1805_, v_es_1809_);
v___x_1813_ = lean_unsigned_to_nat(1u);
v___x_1814_ = lean_nat_add(v_i_1803_, v___x_1813_);
lean_dec(v_i_1803_);
v_i_1803_ = v___x_1814_;
v_source_1804_ = v_source_1811_;
v_target_1805_ = v_target_1812_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5___redArg(lean_object* v_data_1816_){
_start:
{
lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v_nbuckets_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; 
v___x_1817_ = lean_array_get_size(v_data_1816_);
v___x_1818_ = lean_unsigned_to_nat(2u);
v_nbuckets_1819_ = lean_nat_mul(v___x_1817_, v___x_1818_);
v___x_1820_ = lean_unsigned_to_nat(0u);
v___x_1821_ = lean_box(0);
v___x_1822_ = lean_mk_array(v_nbuckets_1819_, v___x_1821_);
v___x_1823_ = lean_array_propagate_mark(v_data_1816_, v___x_1822_);
v___x_1824_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5_spec__8___redArg(v___x_1820_, v_data_1816_, v___x_1823_);
return v___x_1824_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__4___redArg(lean_object* v_a_1825_, lean_object* v_x_1826_){
_start:
{
if (!lean_is_scalar(v_x_1826_))
{
lean_object* v_key_1828_; lean_object* v_tail_1829_; uint8_t v___x_1830_; 
v_key_1828_ = lean_ctor_get(v_x_1826_, 0);
v_tail_1829_ = lean_ctor_get(v_x_1826_, 2);
v___x_1830_ = lean_expr_eqv(v_key_1828_, v_a_1825_);
if (v___x_1830_ == 0)
{
v_x_1826_ = v_tail_1829_;
goto _start;
}
else
{
return v___x_1830_;
}
}
else
{
uint8_t v___x_1827_; 
v___x_1827_ = 0;
return v___x_1827_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__4___redArg___boxed(lean_object* v_a_1832_, lean_object* v_x_1833_){
_start:
{
uint8_t v_res_1834_; lean_object* v_r_1835_; 
v_res_1834_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__4___redArg(v_a_1832_, v_x_1833_);
lean_dec(v_x_1833_);
lean_dec_ref(v_a_1832_);
v_r_1835_ = lean_box(v_res_1834_);
return v_r_1835_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__6___redArg(lean_object* v_a_1836_, lean_object* v_b_1837_, lean_object* v_x_1838_){
_start:
{
if (!lean_is_scalar(v_x_1838_))
{
lean_object* v_key_1839_; lean_object* v_value_1840_; lean_object* v_tail_1841_; lean_object* v___x_1843_; uint8_t v_isShared_1844_; uint8_t v_isSharedCheck_1853_; 
v_key_1839_ = lean_ctor_get(v_x_1838_, 0);
v_value_1840_ = lean_ctor_get(v_x_1838_, 1);
v_tail_1841_ = lean_ctor_get(v_x_1838_, 2);
v_isSharedCheck_1853_ = !lean_is_exclusive(v_x_1838_);
if (v_isSharedCheck_1853_ == 0)
{
v___x_1843_ = v_x_1838_;
v_isShared_1844_ = v_isSharedCheck_1853_;
goto v_resetjp_1842_;
}
else
{
lean_inc(v_tail_1841_);
lean_inc(v_value_1840_);
lean_inc(v_key_1839_);
lean_dec(v_x_1838_);
v___x_1843_ = lean_box(0);
v_isShared_1844_ = v_isSharedCheck_1853_;
goto v_resetjp_1842_;
}
v_resetjp_1842_:
{
uint8_t v___x_1845_; 
v___x_1845_ = lean_expr_eqv(v_key_1839_, v_a_1836_);
if (v___x_1845_ == 0)
{
lean_object* v___x_1846_; lean_object* v___x_1848_; 
v___x_1846_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__6___redArg(v_a_1836_, v_b_1837_, v_tail_1841_);
if (v_isShared_1844_ == 0)
{
lean_ctor_set(v___x_1843_, 2, v___x_1846_);
v___x_1848_ = v___x_1843_;
goto v_reusejp_1847_;
}
else
{
lean_object* v_reuseFailAlloc_1849_; 
v_reuseFailAlloc_1849_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1849_, 0, v_key_1839_);
lean_ctor_set(v_reuseFailAlloc_1849_, 1, v_value_1840_);
lean_ctor_set(v_reuseFailAlloc_1849_, 2, v___x_1846_);
v___x_1848_ = v_reuseFailAlloc_1849_;
goto v_reusejp_1847_;
}
v_reusejp_1847_:
{
return v___x_1848_;
}
}
else
{
lean_object* v___x_1851_; 
lean_dec(v_value_1840_);
lean_dec(v_key_1839_);
if (v_isShared_1844_ == 0)
{
lean_ctor_set(v___x_1843_, 1, v_b_1837_);
lean_ctor_set(v___x_1843_, 0, v_a_1836_);
v___x_1851_ = v___x_1843_;
goto v_reusejp_1850_;
}
else
{
lean_object* v_reuseFailAlloc_1852_; 
v_reuseFailAlloc_1852_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1852_, 0, v_a_1836_);
lean_ctor_set(v_reuseFailAlloc_1852_, 1, v_b_1837_);
lean_ctor_set(v_reuseFailAlloc_1852_, 2, v_tail_1841_);
v___x_1851_ = v_reuseFailAlloc_1852_;
goto v_reusejp_1850_;
}
v_reusejp_1850_:
{
return v___x_1851_;
}
}
}
}
else
{
lean_dec(v_b_1837_);
lean_dec_ref(v_a_1836_);
return v_x_1838_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1___redArg(lean_object* v_m_1854_, lean_object* v_a_1855_, lean_object* v_b_1856_){
_start:
{
lean_object* v_size_1857_; lean_object* v_buckets_1858_; lean_object* v___x_1860_; uint8_t v_isShared_1861_; uint8_t v_isSharedCheck_1901_; 
v_size_1857_ = lean_ctor_get(v_m_1854_, 0);
v_buckets_1858_ = lean_ctor_get(v_m_1854_, 1);
v_isSharedCheck_1901_ = !lean_is_exclusive(v_m_1854_);
if (v_isSharedCheck_1901_ == 0)
{
v___x_1860_ = v_m_1854_;
v_isShared_1861_ = v_isSharedCheck_1901_;
goto v_resetjp_1859_;
}
else
{
lean_inc(v_buckets_1858_);
lean_inc(v_size_1857_);
lean_dec(v_m_1854_);
v___x_1860_ = lean_box(0);
v_isShared_1861_ = v_isSharedCheck_1901_;
goto v_resetjp_1859_;
}
v_resetjp_1859_:
{
lean_object* v___x_1862_; uint64_t v___x_1863_; uint64_t v___x_1864_; uint64_t v___x_1865_; uint64_t v_fold_1866_; uint64_t v___x_1867_; uint64_t v___x_1868_; uint64_t v___x_1869_; size_t v___x_1870_; size_t v___x_1871_; size_t v___x_1872_; size_t v___x_1873_; size_t v___x_1874_; lean_object* v_bkt_1875_; uint8_t v___x_1876_; 
v___x_1862_ = lean_array_get_size(v_buckets_1858_);
v___x_1863_ = l_Lean_Expr_hash(v_a_1855_);
v___x_1864_ = 32ULL;
v___x_1865_ = lean_uint64_shift_right(v___x_1863_, v___x_1864_);
v_fold_1866_ = lean_uint64_xor(v___x_1863_, v___x_1865_);
v___x_1867_ = 16ULL;
v___x_1868_ = lean_uint64_shift_right(v_fold_1866_, v___x_1867_);
v___x_1869_ = lean_uint64_xor(v_fold_1866_, v___x_1868_);
v___x_1870_ = lean_uint64_to_usize(v___x_1869_);
v___x_1871_ = lean_usize_of_nat(v___x_1862_);
v___x_1872_ = ((size_t)1ULL);
v___x_1873_ = lean_usize_sub(v___x_1871_, v___x_1872_);
v___x_1874_ = lean_usize_land(v___x_1870_, v___x_1873_);
v_bkt_1875_ = lean_array_uget_borrowed(v_buckets_1858_, v___x_1874_);
v___x_1876_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__4___redArg(v_a_1855_, v_bkt_1875_);
if (v___x_1876_ == 0)
{
lean_object* v___x_1877_; lean_object* v_size_x27_1878_; lean_object* v___x_1879_; lean_object* v_buckets_x27_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; uint8_t v___x_1886_; 
v___x_1877_ = lean_unsigned_to_nat(1u);
v_size_x27_1878_ = lean_nat_add(v_size_1857_, v___x_1877_);
lean_dec(v_size_1857_);
lean_inc(v_bkt_1875_);
v___x_1879_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1879_, 0, v_a_1855_);
lean_ctor_set(v___x_1879_, 1, v_b_1856_);
lean_ctor_set(v___x_1879_, 2, v_bkt_1875_);
v_buckets_x27_1880_ = lean_array_uset(v_buckets_1858_, v___x_1874_, v___x_1879_);
v___x_1881_ = lean_unsigned_to_nat(4u);
v___x_1882_ = lean_nat_mul(v_size_x27_1878_, v___x_1881_);
v___x_1883_ = lean_unsigned_to_nat(3u);
v___x_1884_ = lean_nat_div(v___x_1882_, v___x_1883_);
lean_dec(v___x_1882_);
v___x_1885_ = lean_array_get_size(v_buckets_x27_1880_);
v___x_1886_ = lean_nat_dec_le(v___x_1884_, v___x_1885_);
lean_dec(v___x_1884_);
if (v___x_1886_ == 0)
{
lean_object* v_val_1887_; lean_object* v___x_1889_; 
v_val_1887_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5___redArg(v_buckets_x27_1880_);
if (v_isShared_1861_ == 0)
{
lean_ctor_set(v___x_1860_, 1, v_val_1887_);
lean_ctor_set(v___x_1860_, 0, v_size_x27_1878_);
v___x_1889_ = v___x_1860_;
goto v_reusejp_1888_;
}
else
{
lean_object* v_reuseFailAlloc_1890_; 
v_reuseFailAlloc_1890_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1890_, 0, v_size_x27_1878_);
lean_ctor_set(v_reuseFailAlloc_1890_, 1, v_val_1887_);
v___x_1889_ = v_reuseFailAlloc_1890_;
goto v_reusejp_1888_;
}
v_reusejp_1888_:
{
return v___x_1889_;
}
}
else
{
lean_object* v___x_1892_; 
if (v_isShared_1861_ == 0)
{
lean_ctor_set(v___x_1860_, 1, v_buckets_x27_1880_);
lean_ctor_set(v___x_1860_, 0, v_size_x27_1878_);
v___x_1892_ = v___x_1860_;
goto v_reusejp_1891_;
}
else
{
lean_object* v_reuseFailAlloc_1893_; 
v_reuseFailAlloc_1893_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1893_, 0, v_size_x27_1878_);
lean_ctor_set(v_reuseFailAlloc_1893_, 1, v_buckets_x27_1880_);
v___x_1892_ = v_reuseFailAlloc_1893_;
goto v_reusejp_1891_;
}
v_reusejp_1891_:
{
return v___x_1892_;
}
}
}
else
{
lean_object* v___x_1894_; lean_object* v_buckets_x27_1895_; lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1899_; 
lean_inc(v_bkt_1875_);
v___x_1894_ = lean_box(0);
v_buckets_x27_1895_ = lean_array_uset(v_buckets_1858_, v___x_1874_, v___x_1894_);
v___x_1896_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__6___redArg(v_a_1855_, v_b_1856_, v_bkt_1875_);
v___x_1897_ = lean_array_uset(v_buckets_x27_1895_, v___x_1874_, v___x_1896_);
if (v_isShared_1861_ == 0)
{
lean_ctor_set(v___x_1860_, 1, v___x_1897_);
v___x_1899_ = v___x_1860_;
goto v_reusejp_1898_;
}
else
{
lean_object* v_reuseFailAlloc_1900_; 
v_reuseFailAlloc_1900_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1900_, 0, v_size_1857_);
lean_ctor_set(v_reuseFailAlloc_1900_, 1, v___x_1897_);
v___x_1899_ = v_reuseFailAlloc_1900_;
goto v_reusejp_1898_;
}
v_reusejp_1898_:
{
return v___x_1899_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__2___redArg(lean_object* v_a_1902_, lean_object* v_b_1903_, lean_object* v_x_1904_){
_start:
{
if (!lean_is_scalar(v_x_1904_))
{
lean_object* v_key_1905_; lean_object* v_value_1906_; lean_object* v_tail_1907_; lean_object* v___x_1909_; uint8_t v_isShared_1910_; uint8_t v_isSharedCheck_1919_; 
v_key_1905_ = lean_ctor_get(v_x_1904_, 0);
v_value_1906_ = lean_ctor_get(v_x_1904_, 1);
v_tail_1907_ = lean_ctor_get(v_x_1904_, 2);
v_isSharedCheck_1919_ = !lean_is_exclusive(v_x_1904_);
if (v_isSharedCheck_1919_ == 0)
{
v___x_1909_ = v_x_1904_;
v_isShared_1910_ = v_isSharedCheck_1919_;
goto v_resetjp_1908_;
}
else
{
lean_inc(v_tail_1907_);
lean_inc(v_value_1906_);
lean_inc(v_key_1905_);
lean_dec(v_x_1904_);
v___x_1909_ = lean_box(0);
v_isShared_1910_ = v_isSharedCheck_1919_;
goto v_resetjp_1908_;
}
v_resetjp_1908_:
{
uint8_t v___x_1911_; 
v___x_1911_ = lean_nat_dec_eq(v_key_1905_, v_a_1902_);
if (v___x_1911_ == 0)
{
lean_object* v___x_1912_; lean_object* v___x_1914_; 
v___x_1912_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__2___redArg(v_a_1902_, v_b_1903_, v_tail_1907_);
if (v_isShared_1910_ == 0)
{
lean_ctor_set(v___x_1909_, 2, v___x_1912_);
v___x_1914_ = v___x_1909_;
goto v_reusejp_1913_;
}
else
{
lean_object* v_reuseFailAlloc_1915_; 
v_reuseFailAlloc_1915_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1915_, 0, v_key_1905_);
lean_ctor_set(v_reuseFailAlloc_1915_, 1, v_value_1906_);
lean_ctor_set(v_reuseFailAlloc_1915_, 2, v___x_1912_);
v___x_1914_ = v_reuseFailAlloc_1915_;
goto v_reusejp_1913_;
}
v_reusejp_1913_:
{
return v___x_1914_;
}
}
else
{
lean_object* v___x_1917_; 
lean_dec(v_value_1906_);
lean_dec(v_key_1905_);
if (v_isShared_1910_ == 0)
{
lean_ctor_set(v___x_1909_, 1, v_b_1903_);
lean_ctor_set(v___x_1909_, 0, v_a_1902_);
v___x_1917_ = v___x_1909_;
goto v_reusejp_1916_;
}
else
{
lean_object* v_reuseFailAlloc_1918_; 
v_reuseFailAlloc_1918_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1918_, 0, v_a_1902_);
lean_ctor_set(v_reuseFailAlloc_1918_, 1, v_b_1903_);
lean_ctor_set(v_reuseFailAlloc_1918_, 2, v_tail_1907_);
v___x_1917_ = v_reuseFailAlloc_1918_;
goto v_reusejp_1916_;
}
v_reusejp_1916_:
{
return v___x_1917_;
}
}
}
}
else
{
lean_dec(v_b_1903_);
lean_dec(v_a_1902_);
return v_x_1904_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__0___redArg(lean_object* v_a_1920_, lean_object* v_x_1921_){
_start:
{
if (!lean_is_scalar(v_x_1921_))
{
lean_object* v_key_1923_; lean_object* v_tail_1924_; uint8_t v___x_1925_; 
v_key_1923_ = lean_ctor_get(v_x_1921_, 0);
v_tail_1924_ = lean_ctor_get(v_x_1921_, 2);
v___x_1925_ = lean_nat_dec_eq(v_key_1923_, v_a_1920_);
if (v___x_1925_ == 0)
{
v_x_1921_ = v_tail_1924_;
goto _start;
}
else
{
return v___x_1925_;
}
}
else
{
uint8_t v___x_1922_; 
v___x_1922_ = 0;
return v___x_1922_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__0___redArg___boxed(lean_object* v_a_1927_, lean_object* v_x_1928_){
_start:
{
uint8_t v_res_1929_; lean_object* v_r_1930_; 
v_res_1929_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__0___redArg(v_a_1927_, v_x_1928_);
lean_dec(v_x_1928_);
lean_dec(v_a_1927_);
v_r_1930_ = lean_box(v_res_1929_);
return v_r_1930_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1_spec__3_spec__6___redArg(lean_object* v_x_1931_, lean_object* v_x_1932_){
_start:
{
if (!lean_is_scalar(v_x_1932_))
{
lean_object* v_key_1933_; lean_object* v_value_1934_; lean_object* v_tail_1935_; lean_object* v___x_1937_; uint8_t v_isShared_1938_; uint8_t v_isSharedCheck_1958_; 
v_key_1933_ = lean_ctor_get(v_x_1932_, 0);
v_value_1934_ = lean_ctor_get(v_x_1932_, 1);
v_tail_1935_ = lean_ctor_get(v_x_1932_, 2);
v_isSharedCheck_1958_ = !lean_is_exclusive(v_x_1932_);
if (v_isSharedCheck_1958_ == 0)
{
v___x_1937_ = v_x_1932_;
v_isShared_1938_ = v_isSharedCheck_1958_;
goto v_resetjp_1936_;
}
else
{
lean_inc(v_tail_1935_);
lean_inc(v_value_1934_);
lean_inc(v_key_1933_);
lean_dec(v_x_1932_);
v___x_1937_ = lean_box(0);
v_isShared_1938_ = v_isSharedCheck_1958_;
goto v_resetjp_1936_;
}
v_resetjp_1936_:
{
lean_object* v___x_1939_; uint64_t v___x_1940_; uint64_t v___x_1941_; uint64_t v___x_1942_; uint64_t v_fold_1943_; uint64_t v___x_1944_; uint64_t v___x_1945_; uint64_t v___x_1946_; size_t v___x_1947_; size_t v___x_1948_; size_t v___x_1949_; size_t v___x_1950_; size_t v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1954_; 
v___x_1939_ = lean_array_get_size(v_x_1931_);
v___x_1940_ = lean_uint64_of_nat(v_key_1933_);
v___x_1941_ = 32ULL;
v___x_1942_ = lean_uint64_shift_right(v___x_1940_, v___x_1941_);
v_fold_1943_ = lean_uint64_xor(v___x_1940_, v___x_1942_);
v___x_1944_ = 16ULL;
v___x_1945_ = lean_uint64_shift_right(v_fold_1943_, v___x_1944_);
v___x_1946_ = lean_uint64_xor(v_fold_1943_, v___x_1945_);
v___x_1947_ = lean_uint64_to_usize(v___x_1946_);
v___x_1948_ = lean_usize_of_nat(v___x_1939_);
v___x_1949_ = ((size_t)1ULL);
v___x_1950_ = lean_usize_sub(v___x_1948_, v___x_1949_);
v___x_1951_ = lean_usize_land(v___x_1947_, v___x_1950_);
v___x_1952_ = lean_array_uget_borrowed(v_x_1931_, v___x_1951_);
lean_inc(v___x_1952_);
if (v_isShared_1938_ == 0)
{
lean_ctor_set(v___x_1937_, 2, v___x_1952_);
v___x_1954_ = v___x_1937_;
goto v_reusejp_1953_;
}
else
{
lean_object* v_reuseFailAlloc_1957_; 
v_reuseFailAlloc_1957_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1957_, 0, v_key_1933_);
lean_ctor_set(v_reuseFailAlloc_1957_, 1, v_value_1934_);
lean_ctor_set(v_reuseFailAlloc_1957_, 2, v___x_1952_);
v___x_1954_ = v_reuseFailAlloc_1957_;
goto v_reusejp_1953_;
}
v_reusejp_1953_:
{
lean_object* v___x_1955_; 
v___x_1955_ = lean_array_uset(v_x_1931_, v___x_1951_, v___x_1954_);
v_x_1931_ = v___x_1955_;
v_x_1932_ = v_tail_1935_;
goto _start;
}
}
}
else
{
return v_x_1931_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1_spec__3___redArg(lean_object* v_i_1959_, lean_object* v_source_1960_, lean_object* v_target_1961_){
_start:
{
lean_object* v___x_1962_; uint8_t v___x_1963_; 
v___x_1962_ = lean_array_get_size(v_source_1960_);
v___x_1963_ = lean_nat_dec_lt(v_i_1959_, v___x_1962_);
if (v___x_1963_ == 0)
{
lean_dec_ref(v_source_1960_);
lean_dec(v_i_1959_);
return v_target_1961_;
}
else
{
lean_object* v_xs_1964_; lean_object* v_es_1965_; lean_object* v___x_1966_; lean_object* v_source_1967_; lean_object* v_target_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; 
v_xs_1964_ = lean_ensure_exclusive_array(v_source_1960_);
v_es_1965_ = lean_array_fget_borrowed(v_xs_1964_, v_i_1959_);
v___x_1966_ = lean_box(0);
v_source_1967_ = lean_array_fset_exclusive_no_dec(v_xs_1964_, v_i_1959_, v___x_1966_);
v_target_1968_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1_spec__3_spec__6___redArg(v_target_1961_, v_es_1965_);
v___x_1969_ = lean_unsigned_to_nat(1u);
v___x_1970_ = lean_nat_add(v_i_1959_, v___x_1969_);
lean_dec(v_i_1959_);
v_i_1959_ = v___x_1970_;
v_source_1960_ = v_source_1967_;
v_target_1961_ = v_target_1968_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1___redArg(lean_object* v_data_1972_){
_start:
{
lean_object* v___x_1973_; lean_object* v___x_1974_; lean_object* v_nbuckets_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; 
v___x_1973_ = lean_array_get_size(v_data_1972_);
v___x_1974_ = lean_unsigned_to_nat(2u);
v_nbuckets_1975_ = lean_nat_mul(v___x_1973_, v___x_1974_);
v___x_1976_ = lean_unsigned_to_nat(0u);
v___x_1977_ = lean_box(0);
v___x_1978_ = lean_mk_array(v_nbuckets_1975_, v___x_1977_);
v___x_1979_ = lean_array_propagate_mark(v_data_1972_, v___x_1978_);
v___x_1980_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1_spec__3___redArg(v___x_1976_, v_data_1972_, v___x_1979_);
return v___x_1980_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0___redArg(lean_object* v_m_1981_, lean_object* v_a_1982_, lean_object* v_b_1983_){
_start:
{
lean_object* v_size_1984_; lean_object* v_buckets_1985_; lean_object* v___x_1987_; uint8_t v_isShared_1988_; uint8_t v_isSharedCheck_2028_; 
v_size_1984_ = lean_ctor_get(v_m_1981_, 0);
v_buckets_1985_ = lean_ctor_get(v_m_1981_, 1);
v_isSharedCheck_2028_ = !lean_is_exclusive(v_m_1981_);
if (v_isSharedCheck_2028_ == 0)
{
v___x_1987_ = v_m_1981_;
v_isShared_1988_ = v_isSharedCheck_2028_;
goto v_resetjp_1986_;
}
else
{
lean_inc(v_buckets_1985_);
lean_inc(v_size_1984_);
lean_dec(v_m_1981_);
v___x_1987_ = lean_box(0);
v_isShared_1988_ = v_isSharedCheck_2028_;
goto v_resetjp_1986_;
}
v_resetjp_1986_:
{
lean_object* v___x_1989_; uint64_t v___x_1990_; uint64_t v___x_1991_; uint64_t v___x_1992_; uint64_t v_fold_1993_; uint64_t v___x_1994_; uint64_t v___x_1995_; uint64_t v___x_1996_; size_t v___x_1997_; size_t v___x_1998_; size_t v___x_1999_; size_t v___x_2000_; size_t v___x_2001_; lean_object* v_bkt_2002_; uint8_t v___x_2003_; 
v___x_1989_ = lean_array_get_size(v_buckets_1985_);
v___x_1990_ = lean_uint64_of_nat(v_a_1982_);
v___x_1991_ = 32ULL;
v___x_1992_ = lean_uint64_shift_right(v___x_1990_, v___x_1991_);
v_fold_1993_ = lean_uint64_xor(v___x_1990_, v___x_1992_);
v___x_1994_ = 16ULL;
v___x_1995_ = lean_uint64_shift_right(v_fold_1993_, v___x_1994_);
v___x_1996_ = lean_uint64_xor(v_fold_1993_, v___x_1995_);
v___x_1997_ = lean_uint64_to_usize(v___x_1996_);
v___x_1998_ = lean_usize_of_nat(v___x_1989_);
v___x_1999_ = ((size_t)1ULL);
v___x_2000_ = lean_usize_sub(v___x_1998_, v___x_1999_);
v___x_2001_ = lean_usize_land(v___x_1997_, v___x_2000_);
v_bkt_2002_ = lean_array_uget_borrowed(v_buckets_1985_, v___x_2001_);
v___x_2003_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__0___redArg(v_a_1982_, v_bkt_2002_);
if (v___x_2003_ == 0)
{
lean_object* v___x_2004_; lean_object* v_size_x27_2005_; lean_object* v___x_2006_; lean_object* v_buckets_x27_2007_; lean_object* v___x_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; uint8_t v___x_2013_; 
v___x_2004_ = lean_unsigned_to_nat(1u);
v_size_x27_2005_ = lean_nat_add(v_size_1984_, v___x_2004_);
lean_dec(v_size_1984_);
lean_inc(v_bkt_2002_);
v___x_2006_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2006_, 0, v_a_1982_);
lean_ctor_set(v___x_2006_, 1, v_b_1983_);
lean_ctor_set(v___x_2006_, 2, v_bkt_2002_);
v_buckets_x27_2007_ = lean_array_uset(v_buckets_1985_, v___x_2001_, v___x_2006_);
v___x_2008_ = lean_unsigned_to_nat(4u);
v___x_2009_ = lean_nat_mul(v_size_x27_2005_, v___x_2008_);
v___x_2010_ = lean_unsigned_to_nat(3u);
v___x_2011_ = lean_nat_div(v___x_2009_, v___x_2010_);
lean_dec(v___x_2009_);
v___x_2012_ = lean_array_get_size(v_buckets_x27_2007_);
v___x_2013_ = lean_nat_dec_le(v___x_2011_, v___x_2012_);
lean_dec(v___x_2011_);
if (v___x_2013_ == 0)
{
lean_object* v_val_2014_; lean_object* v___x_2016_; 
v_val_2014_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1___redArg(v_buckets_x27_2007_);
if (v_isShared_1988_ == 0)
{
lean_ctor_set(v___x_1987_, 1, v_val_2014_);
lean_ctor_set(v___x_1987_, 0, v_size_x27_2005_);
v___x_2016_ = v___x_1987_;
goto v_reusejp_2015_;
}
else
{
lean_object* v_reuseFailAlloc_2017_; 
v_reuseFailAlloc_2017_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2017_, 0, v_size_x27_2005_);
lean_ctor_set(v_reuseFailAlloc_2017_, 1, v_val_2014_);
v___x_2016_ = v_reuseFailAlloc_2017_;
goto v_reusejp_2015_;
}
v_reusejp_2015_:
{
return v___x_2016_;
}
}
else
{
lean_object* v___x_2019_; 
if (v_isShared_1988_ == 0)
{
lean_ctor_set(v___x_1987_, 1, v_buckets_x27_2007_);
lean_ctor_set(v___x_1987_, 0, v_size_x27_2005_);
v___x_2019_ = v___x_1987_;
goto v_reusejp_2018_;
}
else
{
lean_object* v_reuseFailAlloc_2020_; 
v_reuseFailAlloc_2020_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2020_, 0, v_size_x27_2005_);
lean_ctor_set(v_reuseFailAlloc_2020_, 1, v_buckets_x27_2007_);
v___x_2019_ = v_reuseFailAlloc_2020_;
goto v_reusejp_2018_;
}
v_reusejp_2018_:
{
return v___x_2019_;
}
}
}
else
{
lean_object* v___x_2021_; lean_object* v_buckets_x27_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2026_; 
lean_inc(v_bkt_2002_);
v___x_2021_ = lean_box(0);
v_buckets_x27_2022_ = lean_array_uset(v_buckets_1985_, v___x_2001_, v___x_2021_);
v___x_2023_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__2___redArg(v_a_1982_, v_b_1983_, v_bkt_2002_);
v___x_2024_ = lean_array_uset(v_buckets_x27_2022_, v___x_2001_, v___x_2023_);
if (v_isShared_1988_ == 0)
{
lean_ctor_set(v___x_1987_, 1, v___x_2024_);
v___x_2026_ = v___x_1987_;
goto v_reusejp_2025_;
}
else
{
lean_object* v_reuseFailAlloc_2027_; 
v_reuseFailAlloc_2027_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2027_, 0, v_size_1984_);
lean_ctor_set(v_reuseFailAlloc_2027_, 1, v___x_2024_);
v___x_2026_ = v_reuseFailAlloc_2027_;
goto v_reusejp_2025_;
}
v_reusejp_2025_:
{
return v___x_2026_;
}
}
}
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___closed__3(void){
_start:
{
lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; 
v___x_2032_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___closed__2));
v___x_2033_ = lean_unsigned_to_nat(48u);
v___x_2034_ = lean_unsigned_to_nat(409u);
v___x_2035_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___closed__1));
v___x_2036_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___closed__0));
v___x_2037_ = l_mkPanicMessageWithDecl(v___x_2036_, v___x_2035_, v___x_2034_, v___x_2033_, v___x_2032_);
return v___x_2037_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3(lean_object* v_as_2038_, size_t v_sz_2039_, size_t v_i_2040_, lean_object* v_b_2041_, lean_object* v___y_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_, lean_object* v___y_2047_, lean_object* v___y_2048_, lean_object* v___y_2049_, lean_object* v___y_2050_, lean_object* v___y_2051_, lean_object* v___y_2052_){
_start:
{
lean_object* v_a_2055_; uint8_t v___x_2059_; 
v___x_2059_ = lean_usize_dec_lt(v_i_2040_, v_sz_2039_);
if (v___x_2059_ == 0)
{
lean_object* v___x_2060_; 
v___x_2060_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2060_, 0, v_b_2041_);
return v___x_2060_;
}
else
{
lean_object* v_a_2061_; lean_object* v_snd_2062_; lean_object* v_fst_2063_; lean_object* v_snd_2064_; lean_object* v_fst_2065_; lean_object* v_snd_2066_; lean_object* v___x_2068_; uint8_t v_isShared_2069_; uint8_t v_isSharedCheck_2099_; 
v_a_2061_ = lean_array_uget_borrowed(v_as_2038_, v_i_2040_);
v_snd_2062_ = lean_ctor_get(v_a_2061_, 1);
v_fst_2063_ = lean_ctor_get(v_a_2061_, 0);
v_snd_2064_ = lean_ctor_get(v_snd_2062_, 1);
v_fst_2065_ = lean_ctor_get(v_b_2041_, 0);
v_snd_2066_ = lean_ctor_get(v_b_2041_, 1);
v_isSharedCheck_2099_ = !lean_is_exclusive(v_b_2041_);
if (v_isSharedCheck_2099_ == 0)
{
v___x_2068_ = v_b_2041_;
v_isShared_2069_ = v_isSharedCheck_2099_;
goto v_resetjp_2067_;
}
else
{
lean_inc(v_snd_2066_);
lean_inc(v_fst_2065_);
lean_dec(v_b_2041_);
v___x_2068_ = lean_box(0);
v_isShared_2069_ = v_isSharedCheck_2099_;
goto v_resetjp_2067_;
}
v_resetjp_2067_:
{
lean_object* v___x_2070_; 
v___x_2070_ = l_Lean_Meta_Tactic_BVDecide_ReifyM_getAtomNumber___redArg(v_fst_2063_, v___y_2043_);
if (lean_ptr_tag(v___x_2070_) == 0)
{
lean_object* v_a_2071_; 
v_a_2071_ = lean_ctor_get(v___x_2070_, 0);
lean_inc(v_a_2071_);
lean_dec_ref_known(v___x_2070_, 1);
if (lean_obj_tag(v_a_2071_) == 1)
{
lean_object* v_val_2072_; lean_object* v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2076_; 
v_val_2072_ = lean_ctor_get(v_a_2071_, 0);
lean_inc(v_val_2072_);
lean_dec_ref_known(v_a_2071_, 1);
lean_inc_n(v_snd_2064_, 2);
v___x_2073_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0___redArg(v_snd_2066_, v_val_2072_, v_snd_2064_);
lean_inc(v_fst_2063_);
v___x_2074_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1___redArg(v_fst_2065_, v_fst_2063_, v_snd_2064_);
if (v_isShared_2069_ == 0)
{
lean_ctor_set(v___x_2068_, 1, v___x_2073_);
lean_ctor_set(v___x_2068_, 0, v___x_2074_);
v___x_2076_ = v___x_2068_;
goto v_reusejp_2075_;
}
else
{
lean_object* v_reuseFailAlloc_2077_; 
v_reuseFailAlloc_2077_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2077_, 0, v___x_2074_);
lean_ctor_set(v_reuseFailAlloc_2077_, 1, v___x_2073_);
v___x_2076_ = v_reuseFailAlloc_2077_;
goto v_reusejp_2075_;
}
v_reusejp_2075_:
{
v_a_2055_ = v___x_2076_;
goto v___jp_2054_;
}
}
else
{
lean_object* v___x_2078_; lean_object* v___x_2079_; 
lean_dec(v_a_2071_);
v___x_2078_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___closed__3);
v___x_2079_ = l_panic___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__2(v___x_2078_, v___y_2042_, v___y_2043_, v___y_2044_, v___y_2045_, v___y_2046_, v___y_2047_, v___y_2048_, v___y_2049_, v___y_2050_, v___y_2051_, v___y_2052_);
if (lean_ptr_tag(v___x_2079_) == 0)
{
lean_object* v___x_2081_; 
lean_dec_ref_known(v___x_2079_, 1);
if (v_isShared_2069_ == 0)
{
v___x_2081_ = v___x_2068_;
goto v_reusejp_2080_;
}
else
{
lean_object* v_reuseFailAlloc_2082_; 
v_reuseFailAlloc_2082_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2082_, 0, v_fst_2065_);
lean_ctor_set(v_reuseFailAlloc_2082_, 1, v_snd_2066_);
v___x_2081_ = v_reuseFailAlloc_2082_;
goto v_reusejp_2080_;
}
v_reusejp_2080_:
{
v_a_2055_ = v___x_2081_;
goto v___jp_2054_;
}
}
else
{
lean_object* v_a_2083_; lean_object* v___x_2085_; uint8_t v_isShared_2086_; uint8_t v_isSharedCheck_2090_; 
lean_del_object(v___x_2068_);
lean_dec(v_snd_2066_);
lean_dec(v_fst_2065_);
v_a_2083_ = lean_ctor_get(v___x_2079_, 0);
v_isSharedCheck_2090_ = !lean_is_exclusive(v___x_2079_);
if (v_isSharedCheck_2090_ == 0)
{
v___x_2085_ = v___x_2079_;
v_isShared_2086_ = v_isSharedCheck_2090_;
goto v_resetjp_2084_;
}
else
{
lean_inc(v_a_2083_);
lean_dec(v___x_2079_);
v___x_2085_ = lean_box(0);
v_isShared_2086_ = v_isSharedCheck_2090_;
goto v_resetjp_2084_;
}
v_resetjp_2084_:
{
lean_object* v___x_2088_; 
if (v_isShared_2086_ == 0)
{
v___x_2088_ = v___x_2085_;
goto v_reusejp_2087_;
}
else
{
lean_object* v_reuseFailAlloc_2089_; 
v_reuseFailAlloc_2089_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2089_, 0, v_a_2083_);
v___x_2088_ = v_reuseFailAlloc_2089_;
goto v_reusejp_2087_;
}
v_reusejp_2087_:
{
return v___x_2088_;
}
}
}
}
}
else
{
lean_object* v_a_2091_; lean_object* v___x_2093_; uint8_t v_isShared_2094_; uint8_t v_isSharedCheck_2098_; 
lean_del_object(v___x_2068_);
lean_dec(v_snd_2066_);
lean_dec(v_fst_2065_);
v_a_2091_ = lean_ctor_get(v___x_2070_, 0);
v_isSharedCheck_2098_ = !lean_is_exclusive(v___x_2070_);
if (v_isSharedCheck_2098_ == 0)
{
v___x_2093_ = v___x_2070_;
v_isShared_2094_ = v_isSharedCheck_2098_;
goto v_resetjp_2092_;
}
else
{
lean_inc(v_a_2091_);
lean_dec(v___x_2070_);
v___x_2093_ = lean_box(0);
v_isShared_2094_ = v_isSharedCheck_2098_;
goto v_resetjp_2092_;
}
v_resetjp_2092_:
{
lean_object* v___x_2096_; 
if (v_isShared_2094_ == 0)
{
v___x_2096_ = v___x_2093_;
goto v_reusejp_2095_;
}
else
{
lean_object* v_reuseFailAlloc_2097_; 
v_reuseFailAlloc_2097_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2097_, 0, v_a_2091_);
v___x_2096_ = v_reuseFailAlloc_2097_;
goto v_reusejp_2095_;
}
v_reusejp_2095_:
{
return v___x_2096_;
}
}
}
}
}
v___jp_2054_:
{
size_t v___x_2056_; size_t v___x_2057_; 
v___x_2056_ = ((size_t)1ULL);
v___x_2057_ = lean_usize_add(v_i_2040_, v___x_2056_);
v_i_2040_ = v___x_2057_;
v_b_2041_ = v_a_2055_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3___boxed(lean_object* v_as_2100_, lean_object* v_sz_2101_, lean_object* v_i_2102_, lean_object* v_b_2103_, lean_object* v___y_2104_, lean_object* v___y_2105_, lean_object* v___y_2106_, lean_object* v___y_2107_, lean_object* v___y_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_, lean_object* v___y_2115_){
_start:
{
size_t v_sz_boxed_2116_; size_t v_i_boxed_2117_; lean_object* v_res_2118_; 
v_sz_boxed_2116_ = lean_unbox_usize(v_sz_2101_);
lean_dec(v_sz_2101_);
v_i_boxed_2117_ = lean_unbox_usize(v_i_2102_);
lean_dec(v_i_2102_);
v_res_2118_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3(v_as_2100_, v_sz_boxed_2116_, v_i_boxed_2117_, v_b_2103_, v___y_2104_, v___y_2105_, v___y_2106_, v___y_2107_, v___y_2108_, v___y_2109_, v___y_2110_, v___y_2111_, v___y_2112_, v___y_2113_, v___y_2114_);
lean_dec(v___y_2114_);
lean_dec_ref(v___y_2113_);
lean_dec(v___y_2112_);
lean_dec_ref(v___y_2111_);
lean_dec(v___y_2110_);
lean_dec_ref(v___y_2109_);
lean_dec(v___y_2108_);
lean_dec_ref(v___y_2107_);
lean_dec(v___y_2106_);
lean_dec(v___y_2105_);
lean_dec_ref(v___y_2104_);
lean_dec_ref(v_as_2100_);
return v_res_2118_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray(lean_object* v_arr_2119_, lean_object* v_a_2120_, lean_object* v_a_2121_, lean_object* v_a_2122_, lean_object* v_a_2123_, lean_object* v_a_2124_, lean_object* v_a_2125_, lean_object* v_a_2126_, lean_object* v_a_2127_, lean_object* v_a_2128_, lean_object* v_a_2129_, lean_object* v_a_2130_){
_start:
{
lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v_exprCex_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v_atomCex_2142_; lean_object* v___x_2143_; size_t v_sz_2144_; size_t v___x_2145_; lean_object* v___x_2146_; 
v___x_2132_ = lean_unsigned_to_nat(0u);
v___x_2133_ = lean_box(0);
v_exprCex_2134_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_instInhabitedFunModel_default___closed__1);
v___x_2135_ = lean_array_get_size(v_arr_2119_);
v___x_2136_ = lean_unsigned_to_nat(4u);
v___x_2137_ = lean_nat_mul(v___x_2135_, v___x_2136_);
v___x_2138_ = lean_unsigned_to_nat(3u);
v___x_2139_ = lean_nat_div(v___x_2137_, v___x_2138_);
lean_dec(v___x_2137_);
v___x_2140_ = l_Nat_nextPowerOfTwo(v___x_2139_);
lean_dec(v___x_2139_);
v___x_2141_ = lean_mk_array(v___x_2140_, v___x_2133_);
v_atomCex_2142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_atomCex_2142_, 0, v___x_2132_);
lean_ctor_set(v_atomCex_2142_, 1, v___x_2141_);
v___x_2143_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2143_, 0, v_exprCex_2134_);
lean_ctor_set(v___x_2143_, 1, v_atomCex_2142_);
v_sz_2144_ = lean_array_size(v_arr_2119_);
v___x_2145_ = ((size_t)0ULL);
v___x_2146_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__3(v_arr_2119_, v_sz_2144_, v___x_2145_, v___x_2143_, v_a_2120_, v_a_2121_, v_a_2122_, v_a_2123_, v_a_2124_, v_a_2125_, v_a_2126_, v_a_2127_, v_a_2128_, v_a_2129_, v_a_2130_);
if (lean_ptr_tag(v___x_2146_) == 0)
{
lean_object* v_a_2147_; lean_object* v___x_2149_; uint8_t v_isShared_2150_; uint8_t v_isSharedCheck_2163_; 
v_a_2147_ = lean_ctor_get(v___x_2146_, 0);
v_isSharedCheck_2163_ = !lean_is_exclusive(v___x_2146_);
if (v_isSharedCheck_2163_ == 0)
{
v___x_2149_ = v___x_2146_;
v_isShared_2150_ = v_isSharedCheck_2163_;
goto v_resetjp_2148_;
}
else
{
lean_inc(v_a_2147_);
lean_dec(v___x_2146_);
v___x_2149_ = lean_box(0);
v_isShared_2150_ = v_isSharedCheck_2163_;
goto v_resetjp_2148_;
}
v_resetjp_2148_:
{
lean_object* v_fst_2151_; lean_object* v_snd_2152_; lean_object* v___x_2154_; uint8_t v_isShared_2155_; uint8_t v_isSharedCheck_2162_; 
v_fst_2151_ = lean_ctor_get(v_a_2147_, 0);
v_snd_2152_ = lean_ctor_get(v_a_2147_, 1);
v_isSharedCheck_2162_ = !lean_is_exclusive(v_a_2147_);
if (v_isSharedCheck_2162_ == 0)
{
v___x_2154_ = v_a_2147_;
v_isShared_2155_ = v_isSharedCheck_2162_;
goto v_resetjp_2153_;
}
else
{
lean_inc(v_snd_2152_);
lean_inc(v_fst_2151_);
lean_dec(v_a_2147_);
v___x_2154_ = lean_box(0);
v_isShared_2155_ = v_isSharedCheck_2162_;
goto v_resetjp_2153_;
}
v_resetjp_2153_:
{
lean_object* v___x_2157_; 
if (v_isShared_2155_ == 0)
{
v___x_2157_ = v___x_2154_;
goto v_reusejp_2156_;
}
else
{
lean_object* v_reuseFailAlloc_2161_; 
v_reuseFailAlloc_2161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2161_, 0, v_fst_2151_);
lean_ctor_set(v_reuseFailAlloc_2161_, 1, v_snd_2152_);
v___x_2157_ = v_reuseFailAlloc_2161_;
goto v_reusejp_2156_;
}
v_reusejp_2156_:
{
lean_object* v___x_2159_; 
if (v_isShared_2150_ == 0)
{
lean_ctor_set(v___x_2149_, 0, v___x_2157_);
v___x_2159_ = v___x_2149_;
goto v_reusejp_2158_;
}
else
{
lean_object* v_reuseFailAlloc_2160_; 
v_reuseFailAlloc_2160_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2160_, 0, v___x_2157_);
v___x_2159_ = v_reuseFailAlloc_2160_;
goto v_reusejp_2158_;
}
v_reusejp_2158_:
{
return v___x_2159_;
}
}
}
}
}
else
{
lean_object* v_a_2164_; lean_object* v___x_2166_; uint8_t v_isShared_2167_; uint8_t v_isSharedCheck_2171_; 
v_a_2164_ = lean_ctor_get(v___x_2146_, 0);
v_isSharedCheck_2171_ = !lean_is_exclusive(v___x_2146_);
if (v_isSharedCheck_2171_ == 0)
{
v___x_2166_ = v___x_2146_;
v_isShared_2167_ = v_isSharedCheck_2171_;
goto v_resetjp_2165_;
}
else
{
lean_inc(v_a_2164_);
lean_dec(v___x_2146_);
v___x_2166_ = lean_box(0);
v_isShared_2167_ = v_isSharedCheck_2171_;
goto v_resetjp_2165_;
}
v_resetjp_2165_:
{
lean_object* v___x_2169_; 
if (v_isShared_2167_ == 0)
{
v___x_2169_ = v___x_2166_;
goto v_reusejp_2168_;
}
else
{
lean_object* v_reuseFailAlloc_2170_; 
v_reuseFailAlloc_2170_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2170_, 0, v_a_2164_);
v___x_2169_ = v_reuseFailAlloc_2170_;
goto v_reusejp_2168_;
}
v_reusejp_2168_:
{
return v___x_2169_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray___boxed(lean_object* v_arr_2172_, lean_object* v_a_2173_, lean_object* v_a_2174_, lean_object* v_a_2175_, lean_object* v_a_2176_, lean_object* v_a_2177_, lean_object* v_a_2178_, lean_object* v_a_2179_, lean_object* v_a_2180_, lean_object* v_a_2181_, lean_object* v_a_2182_, lean_object* v_a_2183_, lean_object* v_a_2184_){
_start:
{
lean_object* v_res_2185_; 
v_res_2185_ = l_Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray(v_arr_2172_, v_a_2173_, v_a_2174_, v_a_2175_, v_a_2176_, v_a_2177_, v_a_2178_, v_a_2179_, v_a_2180_, v_a_2181_, v_a_2182_, v_a_2183_);
lean_dec(v_a_2183_);
lean_dec_ref(v_a_2182_);
lean_dec(v_a_2181_);
lean_dec_ref(v_a_2180_);
lean_dec(v_a_2179_);
lean_dec_ref(v_a_2178_);
lean_dec(v_a_2177_);
lean_dec_ref(v_a_2176_);
lean_dec(v_a_2175_);
lean_dec(v_a_2174_);
lean_dec_ref(v_a_2173_);
lean_dec_ref(v_arr_2172_);
return v_res_2185_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0(lean_object* v_00_u03b2_2186_, lean_object* v_m_2187_, lean_object* v_a_2188_, lean_object* v_b_2189_){
_start:
{
lean_object* v___x_2190_; 
v___x_2190_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0___redArg(v_m_2187_, v_a_2188_, v_b_2189_);
return v___x_2190_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1(lean_object* v_00_u03b2_2191_, lean_object* v_m_2192_, lean_object* v_a_2193_, lean_object* v_b_2194_){
_start:
{
lean_object* v___x_2195_; 
v___x_2195_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1___redArg(v_m_2192_, v_a_2193_, v_b_2194_);
return v___x_2195_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__0(lean_object* v_00_u03b2_2196_, lean_object* v_a_2197_, lean_object* v_x_2198_){
_start:
{
uint8_t v___x_2199_; 
v___x_2199_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__0___redArg(v_a_2197_, v_x_2198_);
return v___x_2199_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2200_, lean_object* v_a_2201_, lean_object* v_x_2202_){
_start:
{
uint8_t v_res_2203_; lean_object* v_r_2204_; 
v_res_2203_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__0(v_00_u03b2_2200_, v_a_2201_, v_x_2202_);
lean_dec(v_x_2202_);
lean_dec(v_a_2201_);
v_r_2204_ = lean_box(v_res_2203_);
return v_r_2204_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1(lean_object* v_00_u03b2_2205_, lean_object* v_data_2206_){
_start:
{
lean_object* v___x_2207_; 
v___x_2207_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1___redArg(v_data_2206_);
return v___x_2207_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__2(lean_object* v_00_u03b2_2208_, lean_object* v_a_2209_, lean_object* v_b_2210_, lean_object* v_x_2211_){
_start:
{
lean_object* v___x_2212_; 
v___x_2212_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__2___redArg(v_a_2209_, v_b_2210_, v_x_2211_);
return v___x_2212_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__4(lean_object* v_00_u03b2_2213_, lean_object* v_a_2214_, lean_object* v_x_2215_){
_start:
{
uint8_t v___x_2216_; 
v___x_2216_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__4___redArg(v_a_2214_, v_x_2215_);
return v___x_2216_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__4___boxed(lean_object* v_00_u03b2_2217_, lean_object* v_a_2218_, lean_object* v_x_2219_){
_start:
{
uint8_t v_res_2220_; lean_object* v_r_2221_; 
v_res_2220_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__4(v_00_u03b2_2217_, v_a_2218_, v_x_2219_);
lean_dec(v_x_2219_);
lean_dec_ref(v_a_2218_);
v_r_2221_ = lean_box(v_res_2220_);
return v_r_2221_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5(lean_object* v_00_u03b2_2222_, lean_object* v_data_2223_){
_start:
{
lean_object* v___x_2224_; 
v___x_2224_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5___redArg(v_data_2223_);
return v___x_2224_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__6(lean_object* v_00_u03b2_2225_, lean_object* v_a_2226_, lean_object* v_b_2227_, lean_object* v_x_2228_){
_start:
{
lean_object* v___x_2229_; 
v___x_2229_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__6___redArg(v_a_2226_, v_b_2227_, v_x_2228_);
return v___x_2229_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_2230_, lean_object* v_i_2231_, lean_object* v_source_2232_, lean_object* v_target_2233_){
_start:
{
lean_object* v___x_2234_; 
v___x_2234_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1_spec__3___redArg(v_i_2231_, v_source_2232_, v_target_2233_);
return v___x_2234_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5_spec__8(lean_object* v_00_u03b2_2235_, lean_object* v_i_2236_, lean_object* v_source_2237_, lean_object* v_target_2238_){
_start:
{
lean_object* v___x_2239_; 
v___x_2239_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5_spec__8___redArg(v_i_2236_, v_source_2237_, v_target_2238_);
return v___x_2239_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1_spec__3_spec__6(lean_object* v_00_u03b2_2240_, lean_object* v_x_2241_, lean_object* v_x_2242_){
_start:
{
lean_object* v___x_2243_; 
v___x_2243_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__0_spec__1_spec__3_spec__6___redArg(v_x_2241_, v_x_2242_);
return v___x_2243_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5_spec__8_spec__11(lean_object* v_00_u03b2_2244_, lean_object* v_x_2245_, lean_object* v_x_2246_){
_start:
{
lean_object* v___x_2247_; 
v___x_2247_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray_spec__1_spec__5_spec__8_spec__11___redArg(v_x_2245_, v_x_2246_);
return v___x_2247_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarCert_ofLratCert(lean_object* v_cert_2252_){
_start:
{
lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; 
v___x_2253_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_CegarM_drainNewHyps___redArg___closed__0));
v___x_2254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2254_, 0, v_cert_2252_);
v___x_2255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2255_, 0, v___x_2253_);
lean_ctor_set(v___x_2255_, 1, v___x_2254_);
return v___x_2255_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_createCert___redArg(lean_object* v_cert_2256_, lean_object* v_a_2257_){
_start:
{
lean_object* v___x_2259_; lean_object* v_usedHyps_2260_; lean_object* v___x_2261_; lean_object* v___x_2262_; 
v___x_2259_ = lean_st_ref_get(v_a_2257_);
v_usedHyps_2260_ = lean_ctor_get(v___x_2259_, 2);
lean_inc_ref(v_usedHyps_2260_);
lean_dec(v___x_2259_);
v___x_2261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2261_, 0, v_usedHyps_2260_);
lean_ctor_set(v___x_2261_, 1, v_cert_2256_);
v___x_2262_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2262_, 0, v___x_2261_);
return v___x_2262_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_createCert___redArg___boxed(lean_object* v_cert_2263_, lean_object* v_a_2264_, lean_object* v_a_2265_){
_start:
{
lean_object* v_res_2266_; 
v_res_2266_ = l_Lean_Meta_Tactic_BVDecide_CegarM_createCert___redArg(v_cert_2263_, v_a_2264_);
lean_dec(v_a_2264_);
return v_res_2266_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_createCert(lean_object* v_cert_2267_, lean_object* v_a_2268_, lean_object* v_a_2269_, lean_object* v_a_2270_, lean_object* v_a_2271_, lean_object* v_a_2272_, lean_object* v_a_2273_, lean_object* v_a_2274_, lean_object* v_a_2275_, lean_object* v_a_2276_, lean_object* v_a_2277_, lean_object* v_a_2278_, lean_object* v_a_2279_, lean_object* v_a_2280_, lean_object* v_a_2281_){
_start:
{
lean_object* v___x_2283_; 
v___x_2283_ = l_Lean_Meta_Tactic_BVDecide_CegarM_createCert___redArg(v_cert_2267_, v_a_2269_);
return v___x_2283_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_CegarM_createCert___boxed(lean_object* v_cert_2284_, lean_object* v_a_2285_, lean_object* v_a_2286_, lean_object* v_a_2287_, lean_object* v_a_2288_, lean_object* v_a_2289_, lean_object* v_a_2290_, lean_object* v_a_2291_, lean_object* v_a_2292_, lean_object* v_a_2293_, lean_object* v_a_2294_, lean_object* v_a_2295_, lean_object* v_a_2296_, lean_object* v_a_2297_, lean_object* v_a_2298_, lean_object* v_a_2299_){
_start:
{
lean_object* v_res_2300_; 
v_res_2300_ = l_Lean_Meta_Tactic_BVDecide_CegarM_createCert(v_cert_2284_, v_a_2285_, v_a_2286_, v_a_2287_, v_a_2288_, v_a_2289_, v_a_2290_, v_a_2291_, v_a_2292_, v_a_2293_, v_a_2294_, v_a_2295_, v_a_2296_, v_a_2297_, v_a_2298_);
lean_dec(v_a_2298_);
lean_dec_ref(v_a_2297_);
lean_dec(v_a_2296_);
lean_dec_ref(v_a_2295_);
lean_dec(v_a_2294_);
lean_dec_ref(v_a_2293_);
lean_dec(v_a_2292_);
lean_dec_ref(v_a_2291_);
lean_dec(v_a_2290_);
lean_dec(v_a_2289_);
lean_dec_ref(v_a_2288_);
lean_dec(v_a_2287_);
lean_dec(v_a_2286_);
lean_dec_ref(v_a_2285_);
return v_res_2300_;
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
