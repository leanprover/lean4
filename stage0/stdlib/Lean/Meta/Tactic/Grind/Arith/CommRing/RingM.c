// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Arith.CommRing.RingM
// Imports: public import Lean.Meta.Tactic.Grind.SynthInstance public import Lean.Meta.Tactic.Grind.Arith.CommRing.Types public import Lean.Meta.Sym.Arith.Functions public import Lean.Meta.Sym.Arith.MonadVar import Lean.Meta.Sym.Arith.Poly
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
lean_object* l_StateRefT_x27_lift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_getConfig___redArg(lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_degree(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_get_x27___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_CommRing_ringExt;
struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getConfig___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reportIssue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_canon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instMonadExceptOfExceptionCoreM;
lean_object* l_StateRefT_x27_instMonadExceptOf___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_SolverExtension_markTerm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_Meta_Sym_instHashableExprPtr___lam__0___boxed(lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_getRing(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minKey_x3f___redArg(lean_object*);
uint8_t l_Lean_Meta_Grind_Arith_CommRing_EqCnstr_compare(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default;
lean_object* l_Array_rightpad___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Arith_getArithState___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadExceptOf___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadLift___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_instAddMessageContextMetaM;
lean_object* l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Core_instMonadQuotationCoreM;
lean_object* l_StateRefT_x27_instMonadFunctor___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadFunctor___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Sym_Arith_arithExt;
struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_alreadyInternalized___redArg(lean_object*, lean_object*);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_instBEqExprPtr___lam__0___boxed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_synthInstance_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadOfMonadCommRingState___redArg___lam__1(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadOfMonadCommRingState___redArg___lam__2(lean_object*, lean_object*);
lean_object* l_instMonadLiftT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_instMonadLiftTOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_checkMaxSteps___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxSteps___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_checkMaxSteps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxSteps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "ring polynomial degree "};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__1;
static const lean_string_object l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = " exceeds threshold `(ringMaxDegree := "};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__3;
static const lean_string_object l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ")`"};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_incSteps___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_incSteps___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_incSteps___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_incSteps___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_incSteps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_incSteps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_RingM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_run___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_RingM_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getRingId___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getRingId___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getRingId(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getRingId___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___closed__0_value;
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___lam__1___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___closed__0_value),((lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___closed__1_value)}};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___closed__2_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "`grind` internal error, invalid ringId"};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_withCheckCoeffDvd___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_withCheckCoeffDvd___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_withCheckCoeffDvd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_withCheckCoeffDvd___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroCharInst_x3f___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroCharInst_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroCharInst_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_charOneInst_x3f___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_charOneInst_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_charOneInst_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisorsInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisorsInst_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisors(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisors___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_hasChar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_hasChar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 60, .m_capacity = 60, .m_length = 59, .m_data = "`grind` internal error, ring does not have a characteristic"};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getCharInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getCharInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_isField(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isField___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "expression in two different rings"};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_setTermRingId(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_instBEqExprPtr___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___closed__0_value;
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_instHashableExprPtr___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 60, .m_capacity = 60, .m_length = 59, .m_data = "`grind` internal error, ring term has not been internalized"};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___boxed(lean_object**);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__0;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__1;
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__2_value;
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__3_value;
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__4_value;
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__5_value;
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadLift___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__7;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__8;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__10;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__11;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__13;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__14;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__16;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__17;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__19;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__20;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__22;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__23;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__25;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__26;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__28;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__29;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__31;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__32;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__33;
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadFunctor___redArg___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__34 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__34_value;
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_instMonadFunctor___aux__1___boxed, .m_arity = 7, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__35 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__35_value;
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_lift___boxed, .m_arity = 6, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__37;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__38_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__38;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__39_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__39;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__40_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__40;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__41_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__41;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__42_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__42;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__43_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__43;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__44_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__44;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__45_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__45;
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftT___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__46 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__46_value;
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__46_value),((lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6_value)} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__47 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__47_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__48_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__48;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__49_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__49;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__50_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__50;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__51_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__51;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__52_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__52;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__53_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__53;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__54_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__54;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__0;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Semiring"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(246, 150, 10, 46, 185, 54, 59, 167)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 49, 23, 61, 125, 46, 165, 129)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "OfNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(2, 108, 58, 34, 100, 49, 50, 216)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__7_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getOne___lam__0(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getOne(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getOne___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_checkMaxSteps___redArg(lean_object* v_a_1_, lean_object* v_a_2_, lean_object* v_a_3_){
_start:
{
lean_object* v___y_5_; uint8_t v___y_6_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_get_x27___redArg(v_a_1_, v_a_3_);
v___y_5_ = _res.v0;
v___y_6_ = _res.v1;
}
if (v___y_6_ == 0)
{
lean_object* v___y_7_; uint8_t v___y_8_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_2_);
v___y_7_ = _res.v0;
v___y_8_ = _res.v1;
}
if (v___y_8_ == 0)
{
lean_object* v_ringSteps_9_; lean_object* v_steps_10_; uint8_t v___x_11_; uint8_t v_tag_12_; lean_object* v___x_13_; 
v_ringSteps_9_ = lean_ctor_get(v___y_7_, 9);
lean_inc(v_ringSteps_9_);
lean_dec(v___y_7_);
v_steps_10_ = lean_ctor_get(v___y_5_, 8);
lean_inc(v_steps_10_);
lean_dec(v___y_5_);
v___x_11_ = lean_nat_dec_le(v_ringSteps_9_, v_steps_10_);
lean_dec(v_steps_10_);
lean_dec(v_ringSteps_9_);
v_tag_12_ = 0;
v___x_13_ = lean_box(v___x_11_);
struct lean_results_1 _res = {v___x_13_, v_tag_12_};
return _res;
}
else
{
uint8_t v_tag_14_; 
lean_dec(v___y_5_);
v_tag_14_ = 1;
struct lean_results_1 _res = {v___y_7_, v_tag_14_};
return _res;
}
}
else
{
uint8_t v_tag_15_; 
v_tag_15_ = 1;
struct lean_results_1 _res = {v___y_5_, v_tag_15_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxSteps___redArg___boxed(lean_object* v_a_16_, lean_object* v_a_17_, lean_object* v_a_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_checkMaxSteps___redArg(v_a_16_, v_a_17_, v_a_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_a_18_);
lean_dec_ref(v_a_17_);
lean_dec(v_a_16_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_checkMaxSteps(lean_object* v_a_21_, lean_object* v_a_22_, lean_object* v_a_23_, lean_object* v_a_24_, lean_object* v_a_25_, lean_object* v_a_26_, lean_object* v_a_27_, lean_object* v_a_28_, lean_object* v_a_29_, lean_object* v_a_30_){
_start:
{
return l_Lean_Meta_Grind_Arith_CommRing_checkMaxSteps___redArg(v_a_21_, v_a_23_, v_a_29_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxSteps___boxed(lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_){
_start:
{
lean_object* v_res_45_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_checkMaxSteps(v_a_34_, v_a_35_, v_a_36_, v_a_37_, v_a_38_, v_a_39_, v_a_40_, v_a_41_, v_a_42_, v_a_43_);
v_res_45_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_45_, 0, _res.v0);
}
lean_dec(v_a_43_);
lean_dec_ref(v_a_42_);
lean_dec(v_a_41_);
lean_dec_ref(v_a_40_);
lean_dec(v_a_39_);
lean_dec_ref(v_a_38_);
lean_dec(v_a_37_);
lean_dec_ref(v_a_36_);
lean_dec(v_a_35_);
lean_dec(v_a_34_);
return v_res_45_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___lam__0(uint8_t v___x_46_, lean_object* v_s_47_){
_start:
{
lean_object* v_rings_48_; lean_object* v_exprToRingId_49_; lean_object* v_semirings_50_; lean_object* v_exprToSemiringId_51_; lean_object* v_ncRings_52_; lean_object* v_exprToNCRingId_53_; lean_object* v_ncSemirings_54_; lean_object* v_exprToNCSemiringId_55_; lean_object* v_steps_56_; lean_object* v___x_58_; uint8_t v_isShared_59_; uint8_t v_isSharedCheck_63_; 
v_rings_48_ = lean_ctor_get(v_s_47_, 0);
v_exprToRingId_49_ = lean_ctor_get(v_s_47_, 1);
v_semirings_50_ = lean_ctor_get(v_s_47_, 2);
v_exprToSemiringId_51_ = lean_ctor_get(v_s_47_, 3);
v_ncRings_52_ = lean_ctor_get(v_s_47_, 4);
v_exprToNCRingId_53_ = lean_ctor_get(v_s_47_, 5);
v_ncSemirings_54_ = lean_ctor_get(v_s_47_, 6);
v_exprToNCSemiringId_55_ = lean_ctor_get(v_s_47_, 7);
v_steps_56_ = lean_ctor_get(v_s_47_, 8);
v_isSharedCheck_63_ = !lean_is_exclusive(v_s_47_);
if (v_isSharedCheck_63_ == 0)
{
v___x_58_ = v_s_47_;
v_isShared_59_ = v_isSharedCheck_63_;
goto v_resetjp_57_;
}
else
{
lean_inc(v_steps_56_);
lean_inc(v_exprToNCSemiringId_55_);
lean_inc(v_ncSemirings_54_);
lean_inc(v_exprToNCRingId_53_);
lean_inc(v_ncRings_52_);
lean_inc(v_exprToSemiringId_51_);
lean_inc(v_semirings_50_);
lean_inc(v_exprToRingId_49_);
lean_inc(v_rings_48_);
lean_dec(v_s_47_);
v___x_58_ = lean_box(0);
v_isShared_59_ = v_isSharedCheck_63_;
goto v_resetjp_57_;
}
v_resetjp_57_:
{
lean_object* v___x_61_; 
if (v_isShared_59_ == 0)
{
v___x_61_ = v___x_58_;
goto v_reusejp_60_;
}
else
{
lean_object* v_reuseFailAlloc_62_; 
v_reuseFailAlloc_62_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_62_, 0, v_rings_48_);
lean_ctor_set(v_reuseFailAlloc_62_, 1, v_exprToRingId_49_);
lean_ctor_set(v_reuseFailAlloc_62_, 2, v_semirings_50_);
lean_ctor_set(v_reuseFailAlloc_62_, 3, v_exprToSemiringId_51_);
lean_ctor_set(v_reuseFailAlloc_62_, 4, v_ncRings_52_);
lean_ctor_set(v_reuseFailAlloc_62_, 5, v_exprToNCRingId_53_);
lean_ctor_set(v_reuseFailAlloc_62_, 6, v_ncSemirings_54_);
lean_ctor_set(v_reuseFailAlloc_62_, 7, v_exprToNCSemiringId_55_);
lean_ctor_set(v_reuseFailAlloc_62_, 8, v_steps_56_);
v___x_61_ = v_reuseFailAlloc_62_;
goto v_reusejp_60_;
}
v_reusejp_60_:
{
lean_ctor_set_uint8(v___x_61_, sizeof(void*)*9, v___x_46_);
return v___x_61_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___lam__0___boxed(lean_object* v___x_64_, lean_object* v_s_65_){
_start:
{
uint8_t v___x_5353__boxed_66_; lean_object* v_res_67_; 
v___x_5353__boxed_66_ = lean_unbox(v___x_64_);
v_res_67_ = l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___lam__0(v___x_5353__boxed_66_, v_s_65_);
return v_res_67_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__1(void){
_start:
{
lean_object* v___x_69_; lean_object* v___x_70_; 
v___x_69_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__0));
v___x_70_ = l_Lean_stringToMessageData(v___x_69_);
return v___x_70_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__3(void){
_start:
{
lean_object* v___x_72_; lean_object* v___x_73_; 
v___x_72_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__2));
v___x_73_ = l_Lean_stringToMessageData(v___x_72_);
return v___x_73_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__5(void){
_start:
{
lean_object* v___x_75_; lean_object* v___x_76_; 
v___x_75_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__4));
v___x_76_ = l_Lean_stringToMessageData(v___x_75_);
return v___x_76_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg(lean_object* v_p_77_, lean_object* v_a_78_, lean_object* v_a_79_, lean_object* v_a_80_, lean_object* v_a_81_, lean_object* v_a_82_, lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_){
_start:
{
lean_object* v___y_87_; uint8_t v___y_88_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_79_);
v___y_87_ = _res.v0;
v___y_88_ = _res.v1;
}
if (v___y_88_ == 0)
{
lean_object* v_ringMaxDegree_89_; lean_object* v___x_90_; uint8_t v___x_91_; 
v_ringMaxDegree_89_ = lean_ctor_get(v___y_87_, 10);
lean_inc(v_ringMaxDegree_89_);
lean_dec(v___y_87_);
v___x_90_ = l_Lean_Grind_CommRing_Poly_degree(v_p_77_);
v___x_91_ = lean_nat_dec_le(v_ringMaxDegree_89_, v___x_90_);
lean_dec(v_ringMaxDegree_89_);
if (v___x_91_ == 0)
{
uint8_t v_tag_92_; lean_object* v___x_93_; 
lean_dec(v___x_90_);
v_tag_92_ = 0;
v___x_93_ = lean_box(v___x_91_);
struct lean_results_1 _res = {v___x_93_, v_tag_92_};
return _res;
}
else
{
lean_object* v___x_94_; lean_object* v___f_95_; lean_object* v___y_96_; uint8_t v___y_97_; 
v___x_94_ = lean_box(v___x_91_);
v___f_95_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_95_, 0, v___x_94_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_get_x27___redArg(v_a_78_, v_a_84_);
v___y_96_ = _res.v0;
v___y_97_ = _res.v1;
}
if (v___y_97_ == 0)
{
uint8_t v_reportedMaxDegreeIssue_98_; 
v_reportedMaxDegreeIssue_98_ = lean_ctor_get_uint8(v___y_96_, sizeof(void*)*9);
lean_dec(v___y_96_);
if (v_reportedMaxDegreeIssue_98_ == 0)
{
lean_object* v___x_99_; lean_object* v___y_100_; uint8_t v___y_101_; 
v___x_99_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_99_, v___f_95_, v_a_78_);
v___y_100_ = _res.v0;
v___y_101_ = _res.v1;
}
if (v___y_101_ == 0)
{
lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___y_112_; uint8_t v___y_113_; 
lean_dec(v___y_100_);
v___x_102_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__1);
v___x_103_ = l_Nat_reprFast(v___x_90_);
lean_dec(v___x_90_);
v___x_104_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_104_, 0, v___x_103_);
v___x_105_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_105_, 0, v___x_104_);
lean_inc_ref(v___x_105_);
v___x_106_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_106_, 0, v___x_102_);
lean_ctor_set(v___x_106_, 1, v___x_105_);
v___x_107_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__3, &l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__3_once, _init_l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__3);
v___x_108_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_108_, 0, v___x_106_);
lean_ctor_set(v___x_108_, 1, v___x_107_);
v___x_109_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_109_, 0, v___x_108_);
lean_ctor_set(v___x_109_, 1, v___x_105_);
v___x_110_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__5, &l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__5_once, _init_l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__5);
v___x_111_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_111_, 0, v___x_109_);
lean_ctor_set(v___x_111_, 1, v___x_110_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v_a_80_);
v___y_112_ = _res.v0;
v___y_113_ = _res.v1;
}
if (v___y_113_ == 0)
{
uint8_t v_verbose_114_; 
v_verbose_114_ = lean_ctor_get_uint8(v___y_112_, 0);
lean_dec(v___y_112_);
if (v_verbose_114_ == 0)
{
uint8_t v_tag_115_; lean_object* v___x_116_; 
lean_dec_ref_known(v___x_111_, 2);
v_tag_115_ = 0;
v___x_116_ = lean_box(v___x_91_);
struct lean_results_1 _res = {v___x_116_, v_tag_115_};
return _res;
}
else
{
lean_object* v___y_117_; uint8_t v___y_118_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_111_, v_a_80_, v_a_81_, v_a_82_, v_a_83_, v_a_84_, v_a_85_);
v___y_117_ = _res.v0;
v___y_118_ = _res.v1;
}
if (v___y_118_ == 0)
{
uint8_t v_tag_119_; lean_object* v___x_120_; 
lean_dec(v___y_117_);
v_tag_119_ = 0;
v___x_120_ = lean_box(v___x_91_);
struct lean_results_1 _res = {v___x_120_, v_tag_119_};
return _res;
}
else
{
uint8_t v_tag_121_; 
v_tag_121_ = 1;
struct lean_results_1 _res = {v___y_117_, v_tag_121_};
return _res;
}
}
}
else
{
uint8_t v_tag_122_; 
lean_dec_ref_known(v___x_111_, 2);
v_tag_122_ = 1;
struct lean_results_1 _res = {v___y_112_, v_tag_122_};
return _res;
}
}
else
{
uint8_t v_tag_123_; 
lean_dec(v___x_90_);
v_tag_123_ = 1;
struct lean_results_1 _res = {v___y_100_, v_tag_123_};
return _res;
}
}
else
{
uint8_t v_tag_124_; lean_object* v___x_125_; 
lean_dec_ref(v___f_95_);
lean_dec(v___x_90_);
v_tag_124_ = 0;
v___x_125_ = lean_box(v___x_91_);
struct lean_results_1 _res = {v___x_125_, v_tag_124_};
return _res;
}
}
else
{
uint8_t v_tag_126_; 
lean_dec_ref(v___f_95_);
lean_dec(v___x_90_);
v_tag_126_ = 1;
struct lean_results_1 _res = {v___y_96_, v_tag_126_};
return _res;
}
}
}
else
{
uint8_t v_tag_127_; 
v_tag_127_ = 1;
struct lean_results_1 _res = {v___y_87_, v_tag_127_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___boxed(lean_object* v_p_128_, lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_, lean_object* v_a_132_, lean_object* v_a_133_, lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_, lean_object* v_a_137_){
_start:
{
lean_object* v_res_138_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg(v_p_128_, v_a_129_, v_a_130_, v_a_131_, v_a_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_);
v_res_138_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_138_, 0, _res.v0);
}
lean_dec(v_a_136_);
lean_dec_ref(v_a_135_);
lean_dec(v_a_134_);
lean_dec_ref(v_a_133_);
lean_dec(v_a_132_);
lean_dec_ref(v_a_131_);
lean_dec_ref(v_a_130_);
lean_dec(v_a_129_);
lean_dec_ref(v_p_128_);
return v_res_138_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree(lean_object* v_p_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_, lean_object* v_a_146_, lean_object* v_a_147_, lean_object* v_a_148_, lean_object* v_a_149_){
_start:
{
return l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg(v_p_139_, v_a_140_, v_a_142_, v_a_144_, v_a_145_, v_a_146_, v_a_147_, v_a_148_, v_a_149_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___boxed(lean_object* v_p_153_, lean_object* v_a_154_, lean_object* v_a_155_, lean_object* v_a_156_, lean_object* v_a_157_, lean_object* v_a_158_, lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_){
_start:
{
lean_object* v_res_165_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree(v_p_153_, v_a_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_, v_a_159_, v_a_160_, v_a_161_, v_a_162_, v_a_163_);
v_res_165_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_165_, 0, _res.v0);
}
lean_dec(v_a_163_);
lean_dec_ref(v_a_162_);
lean_dec(v_a_161_);
lean_dec_ref(v_a_160_);
lean_dec(v_a_159_);
lean_dec_ref(v_a_158_);
lean_dec(v_a_157_);
lean_dec_ref(v_a_156_);
lean_dec(v_a_155_);
lean_dec(v_a_154_);
lean_dec_ref(v_p_153_);
return v_res_165_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_incSteps___redArg___lam__0(lean_object* v_n_166_, lean_object* v_s_167_){
_start:
{
lean_object* v_rings_168_; lean_object* v_exprToRingId_169_; lean_object* v_semirings_170_; lean_object* v_exprToSemiringId_171_; lean_object* v_ncRings_172_; lean_object* v_exprToNCRingId_173_; lean_object* v_ncSemirings_174_; lean_object* v_exprToNCSemiringId_175_; lean_object* v_steps_176_; uint8_t v_reportedMaxDegreeIssue_177_; lean_object* v___x_179_; uint8_t v_isShared_180_; uint8_t v_isSharedCheck_185_; 
v_rings_168_ = lean_ctor_get(v_s_167_, 0);
v_exprToRingId_169_ = lean_ctor_get(v_s_167_, 1);
v_semirings_170_ = lean_ctor_get(v_s_167_, 2);
v_exprToSemiringId_171_ = lean_ctor_get(v_s_167_, 3);
v_ncRings_172_ = lean_ctor_get(v_s_167_, 4);
v_exprToNCRingId_173_ = lean_ctor_get(v_s_167_, 5);
v_ncSemirings_174_ = lean_ctor_get(v_s_167_, 6);
v_exprToNCSemiringId_175_ = lean_ctor_get(v_s_167_, 7);
v_steps_176_ = lean_ctor_get(v_s_167_, 8);
v_reportedMaxDegreeIssue_177_ = lean_ctor_get_uint8(v_s_167_, sizeof(void*)*9);
v_isSharedCheck_185_ = !lean_is_exclusive(v_s_167_);
if (v_isSharedCheck_185_ == 0)
{
v___x_179_ = v_s_167_;
v_isShared_180_ = v_isSharedCheck_185_;
goto v_resetjp_178_;
}
else
{
lean_inc(v_steps_176_);
lean_inc(v_exprToNCSemiringId_175_);
lean_inc(v_ncSemirings_174_);
lean_inc(v_exprToNCRingId_173_);
lean_inc(v_ncRings_172_);
lean_inc(v_exprToSemiringId_171_);
lean_inc(v_semirings_170_);
lean_inc(v_exprToRingId_169_);
lean_inc(v_rings_168_);
lean_dec(v_s_167_);
v___x_179_ = lean_box(0);
v_isShared_180_ = v_isSharedCheck_185_;
goto v_resetjp_178_;
}
v_resetjp_178_:
{
lean_object* v___x_181_; lean_object* v___x_183_; 
v___x_181_ = lean_nat_add(v_steps_176_, v_n_166_);
lean_dec(v_steps_176_);
if (v_isShared_180_ == 0)
{
lean_ctor_set(v___x_179_, 8, v___x_181_);
v___x_183_ = v___x_179_;
goto v_reusejp_182_;
}
else
{
lean_object* v_reuseFailAlloc_184_; 
v_reuseFailAlloc_184_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_184_, 0, v_rings_168_);
lean_ctor_set(v_reuseFailAlloc_184_, 1, v_exprToRingId_169_);
lean_ctor_set(v_reuseFailAlloc_184_, 2, v_semirings_170_);
lean_ctor_set(v_reuseFailAlloc_184_, 3, v_exprToSemiringId_171_);
lean_ctor_set(v_reuseFailAlloc_184_, 4, v_ncRings_172_);
lean_ctor_set(v_reuseFailAlloc_184_, 5, v_exprToNCRingId_173_);
lean_ctor_set(v_reuseFailAlloc_184_, 6, v_ncSemirings_174_);
lean_ctor_set(v_reuseFailAlloc_184_, 7, v_exprToNCSemiringId_175_);
lean_ctor_set(v_reuseFailAlloc_184_, 8, v___x_181_);
lean_ctor_set_uint8(v_reuseFailAlloc_184_, sizeof(void*)*9, v_reportedMaxDegreeIssue_177_);
v___x_183_ = v_reuseFailAlloc_184_;
goto v_reusejp_182_;
}
v_reusejp_182_:
{
return v___x_183_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_incSteps___redArg___lam__0___boxed(lean_object* v_n_186_, lean_object* v_s_187_){
_start:
{
lean_object* v_res_188_; 
v_res_188_ = l_Lean_Meta_Grind_Arith_CommRing_incSteps___redArg___lam__0(v_n_186_, v_s_187_);
lean_dec(v_n_186_);
return v_res_188_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_incSteps___redArg(lean_object* v_n_189_, lean_object* v_a_190_){
_start:
{
lean_object* v___f_192_; lean_object* v___x_193_; 
v___f_192_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_incSteps___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_192_, 0, v_n_189_);
v___x_193_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_193_, v___f_192_, v_a_190_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_incSteps___redArg___boxed(lean_object* v_n_196_, lean_object* v_a_197_, lean_object* v_a_198_){
_start:
{
lean_object* v_res_199_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_incSteps___redArg(v_n_196_, v_a_197_);
v_res_199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_199_, 0, _res.v0);
}
lean_dec(v_a_197_);
return v_res_199_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_incSteps(lean_object* v_n_200_, lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_, lean_object* v_a_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_){
_start:
{
return l_Lean_Meta_Grind_Arith_CommRing_incSteps___redArg(v_n_200_, v_a_201_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_incSteps___boxed(lean_object* v_n_214_, lean_object* v_a_215_, lean_object* v_a_216_, lean_object* v_a_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_, lean_object* v_a_223_, lean_object* v_a_224_, lean_object* v_a_225_){
_start:
{
lean_object* v_res_226_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_incSteps(v_n_214_, v_a_215_, v_a_216_, v_a_217_, v_a_218_, v_a_219_, v_a_220_, v_a_221_, v_a_222_, v_a_223_, v_a_224_);
v_res_226_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_226_, 0, _res.v0);
}
lean_dec(v_a_224_);
lean_dec_ref(v_a_223_);
lean_dec(v_a_222_);
lean_dec_ref(v_a_221_);
lean_dec(v_a_220_);
lean_dec_ref(v_a_219_);
lean_dec(v_a_218_);
lean_dec_ref(v_a_217_);
lean_dec(v_a_216_);
lean_dec(v_a_215_);
return v_res_226_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_RingM_run___redArg(lean_object* v_ringId_227_, lean_object* v_x_228_, lean_object* v_a_229_, lean_object* v_a_230_, lean_object* v_a_231_, lean_object* v_a_232_, lean_object* v_a_233_, lean_object* v_a_234_, lean_object* v_a_235_, lean_object* v_a_236_, lean_object* v_a_237_, lean_object* v_a_238_){
_start:
{
uint8_t v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; 
v___x_240_ = 0;
v___x_241_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_241_, 0, v_ringId_227_);
lean_ctor_set_uint8(v___x_241_, sizeof(void*)*1, v___x_240_);
lean_inc(v_a_238_);
lean_inc_ref(v_a_237_);
lean_inc(v_a_236_);
lean_inc_ref(v_a_235_);
lean_inc(v_a_234_);
lean_inc_ref(v_a_233_);
lean_inc(v_a_232_);
lean_inc_ref(v_a_231_);
lean_inc(v_a_230_);
lean_inc(v_a_229_);
v___x_242_ = lean_apply_12(v_x_228_, v___x_241_, v_a_229_, v_a_230_, v_a_231_, v_a_232_, v_a_233_, v_a_234_, v_a_235_, v_a_236_, v_a_237_, v_a_238_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_242_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_242_);
lean_dec_ref(v___x_242_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_run___redArg___boxed(lean_object* v_ringId_243_, lean_object* v_x_244_, lean_object* v_a_245_, lean_object* v_a_246_, lean_object* v_a_247_, lean_object* v_a_248_, lean_object* v_a_249_, lean_object* v_a_250_, lean_object* v_a_251_, lean_object* v_a_252_, lean_object* v_a_253_, lean_object* v_a_254_, lean_object* v_a_255_){
_start:
{
lean_object* v_res_256_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_run___redArg(v_ringId_243_, v_x_244_, v_a_245_, v_a_246_, v_a_247_, v_a_248_, v_a_249_, v_a_250_, v_a_251_, v_a_252_, v_a_253_, v_a_254_);
v_res_256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_256_, 0, _res.v0);
}
lean_dec(v_a_254_);
lean_dec_ref(v_a_253_);
lean_dec(v_a_252_);
lean_dec_ref(v_a_251_);
lean_dec(v_a_250_);
lean_dec_ref(v_a_249_);
lean_dec(v_a_248_);
lean_dec_ref(v_a_247_);
lean_dec(v_a_246_);
lean_dec(v_a_245_);
return v_res_256_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_RingM_run(lean_object* v_00_u03b1_257_, lean_object* v_ringId_258_, lean_object* v_x_259_, lean_object* v_a_260_, lean_object* v_a_261_, lean_object* v_a_262_, lean_object* v_a_263_, lean_object* v_a_264_, lean_object* v_a_265_, lean_object* v_a_266_, lean_object* v_a_267_, lean_object* v_a_268_, lean_object* v_a_269_){
_start:
{
uint8_t v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; 
v___x_271_ = 0;
v___x_272_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_272_, 0, v_ringId_258_);
lean_ctor_set_uint8(v___x_272_, sizeof(void*)*1, v___x_271_);
lean_inc(v_a_269_);
lean_inc_ref(v_a_268_);
lean_inc(v_a_267_);
lean_inc_ref(v_a_266_);
lean_inc(v_a_265_);
lean_inc_ref(v_a_264_);
lean_inc(v_a_263_);
lean_inc_ref(v_a_262_);
lean_inc(v_a_261_);
lean_inc(v_a_260_);
v___x_273_ = lean_apply_12(v_x_259_, v___x_272_, v_a_260_, v_a_261_, v_a_262_, v_a_263_, v_a_264_, v_a_265_, v_a_266_, v_a_267_, v_a_268_, v_a_269_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_273_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_273_);
lean_dec_ref(v___x_273_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_run___boxed(lean_object* v_00_u03b1_274_, lean_object* v_ringId_275_, lean_object* v_x_276_, lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_, lean_object* v_a_280_, lean_object* v_a_281_, lean_object* v_a_282_, lean_object* v_a_283_, lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_){
_start:
{
lean_object* v_res_288_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_run(v_00_u03b1_274_, v_ringId_275_, v_x_276_, v_a_277_, v_a_278_, v_a_279_, v_a_280_, v_a_281_, v_a_282_, v_a_283_, v_a_284_, v_a_285_, v_a_286_);
v_res_288_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_288_, 0, _res.v0);
}
lean_dec(v_a_286_);
lean_dec_ref(v_a_285_);
lean_dec(v_a_284_);
lean_dec_ref(v_a_283_);
lean_dec(v_a_282_);
lean_dec_ref(v_a_281_);
lean_dec(v_a_280_);
lean_dec_ref(v_a_279_);
lean_dec(v_a_278_);
lean_dec(v_a_277_);
return v_res_288_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getRingId___redArg(lean_object* v_a_289_){
_start:
{
lean_object* v_ringId_291_; uint8_t v_tag_292_; 
v_ringId_291_ = lean_ctor_get(v_a_289_, 0);
v_tag_292_ = 0;
lean_inc(v_ringId_291_);
struct lean_results_1 _res = {v_ringId_291_, v_tag_292_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getRingId___redArg___boxed(lean_object* v_a_293_, lean_object* v_a_294_){
_start:
{
lean_object* v_res_295_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_getRingId___redArg(v_a_293_);
v_res_295_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_295_, 0, _res.v0);
}
lean_dec_ref(v_a_293_);
return v_res_295_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getRingId(lean_object* v_a_296_, lean_object* v_a_297_, lean_object* v_a_298_, lean_object* v_a_299_, lean_object* v_a_300_, lean_object* v_a_301_, lean_object* v_a_302_, lean_object* v_a_303_, lean_object* v_a_304_, lean_object* v_a_305_, lean_object* v_a_306_){
_start:
{
lean_object* v_ringId_308_; uint8_t v_tag_309_; 
v_ringId_308_ = lean_ctor_get(v_a_296_, 0);
v_tag_309_ = 0;
lean_inc(v_ringId_308_);
struct lean_results_1 _res = {v_ringId_308_, v_tag_309_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getRingId___boxed(lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_, lean_object* v_a_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_){
_start:
{
lean_object* v_res_322_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_getRingId(v_a_310_, v_a_311_, v_a_312_, v_a_313_, v_a_314_, v_a_315_, v_a_316_, v_a_317_, v_a_318_, v_a_319_, v_a_320_);
v_res_322_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_322_, 0, _res.v0);
}
lean_dec(v_a_320_);
lean_dec_ref(v_a_319_);
lean_dec(v_a_318_);
lean_dec_ref(v_a_317_);
lean_dec(v_a_316_);
lean_dec_ref(v_a_315_);
lean_dec(v_a_314_);
lean_dec_ref(v_a_313_);
lean_dec(v_a_312_);
lean_dec(v_a_311_);
lean_dec_ref(v_a_310_);
return v_res_322_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___lam__0(lean_object* v_e_323_, lean_object* v___y_324_, lean_object* v___y_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_){
_start:
{
lean_object* v___y_336_; uint8_t v___y_337_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_canon(v_e_323_, v___y_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_, v___y_334_);
v___y_336_ = _res.v0;
v___y_337_ = _res.v1;
}
if (v___y_337_ == 0)
{
return l_Lean_Meta_Sym_shareCommon(v___y_336_, v___y_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_, v___y_334_);
}
else
{
struct lean_results_1 _res = {v___y_336_, v___y_337_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___lam__0___boxed(lean_object* v_e_340_, lean_object* v___y_341_, lean_object* v___y_342_, lean_object* v___y_343_, lean_object* v___y_344_, lean_object* v___y_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_){
_start:
{
lean_object* v_res_353_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___lam__0(v_e_340_, v___y_341_, v___y_342_, v___y_343_, v___y_344_, v___y_345_, v___y_346_, v___y_347_, v___y_348_, v___y_349_, v___y_350_, v___y_351_);
v_res_353_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_353_, 0, _res.v0);
}
lean_dec(v___y_351_);
lean_dec_ref(v___y_350_);
lean_dec(v___y_349_);
lean_dec_ref(v___y_348_);
lean_dec(v___y_347_);
lean_dec_ref(v___y_346_);
lean_dec(v___y_345_);
lean_dec_ref(v___y_344_);
lean_dec(v___y_343_);
lean_dec(v___y_342_);
lean_dec_ref(v___y_341_);
return v_res_353_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___lam__1(lean_object* v_e_354_, lean_object* v___y_355_, lean_object* v___y_356_, lean_object* v___y_357_, lean_object* v___y_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_){
_start:
{
return l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_e_354_, v___y_361_, v___y_362_, v___y_363_, v___y_364_, v___y_365_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___lam__1___boxed(lean_object* v_e_369_, lean_object* v___y_370_, lean_object* v___y_371_, lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_, lean_object* v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_){
_start:
{
lean_object* v_res_382_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___lam__1(v_e_369_, v___y_370_, v___y_371_, v___y_372_, v___y_373_, v___y_374_, v___y_375_, v___y_376_, v___y_377_, v___y_378_, v___y_379_, v___y_380_);
v_res_382_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_382_, 0, _res.v0);
}
lean_dec(v___y_380_);
lean_dec_ref(v___y_379_);
lean_dec(v___y_378_);
lean_dec_ref(v___y_377_);
lean_dec(v___y_376_);
lean_dec_ref(v___y_375_);
lean_dec(v___y_374_);
lean_dec_ref(v___y_373_);
lean_dec(v___y_372_);
lean_dec(v___y_371_);
lean_dec_ref(v___y_370_);
return v_res_382_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0_spec__0(lean_object* v_msgData_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_){
_start:
{
lean_object* v___x_395_; lean_object* v_env_396_; uint8_t v___x_397_; lean_object* v_env_398_; lean_object* v___x_399_; lean_object* v_toCold_400_; lean_object* v_mctx_401_; lean_object* v_lctx_402_; lean_object* v_options_403_; lean_object* v___x_404_; lean_object* v___x_405_; uint8_t v_tag_406_; 
v___x_395_ = lean_st_ref_get(v___y_393_);
v_env_396_ = lean_ctor_get(v___x_395_, 0);
lean_inc_ref(v_env_396_);
lean_dec(v___x_395_);
v___x_397_ = 0;
v_env_398_ = l_Lean_Environment_setRecordingDeps(v_env_396_, v___x_397_);
v___x_399_ = lean_st_ref_get(v___y_391_);
v_toCold_400_ = lean_ctor_get(v___y_392_, 0);
v_mctx_401_ = lean_ctor_get(v___x_399_, 0);
lean_inc_ref(v_mctx_401_);
lean_dec(v___x_399_);
v_lctx_402_ = lean_ctor_get(v___y_390_, 2);
v_options_403_ = lean_ctor_get(v_toCold_400_, 2);
lean_inc_ref(v_options_403_);
lean_inc_ref(v_lctx_402_);
v___x_404_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_404_, 0, v_env_398_);
lean_ctor_set(v___x_404_, 1, v_mctx_401_);
lean_ctor_set(v___x_404_, 2, v_lctx_402_);
lean_ctor_set(v___x_404_, 3, v_options_403_);
v___x_405_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_405_, 0, v___x_404_);
lean_ctor_set(v___x_405_, 1, v_msgData_389_);
v_tag_406_ = 0;
struct lean_results_1 _res = {v___x_405_, v_tag_406_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0_spec__0___boxed(lean_object* v_msgData_407_, lean_object* v___y_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_){
_start:
{
lean_object* v_res_413_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0_spec__0(v_msgData_407_, v___y_408_, v___y_409_, v___y_410_, v___y_411_);
v_res_413_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_413_, 0, _res.v0);
}
lean_dec(v___y_411_);
lean_dec_ref(v___y_410_);
lean_dec(v___y_409_);
lean_dec_ref(v___y_408_);
return v_res_413_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0___redArg(lean_object* v_msg_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_){
_start:
{
lean_object* v_ref_420_; lean_object* v___y_421_; uint8_t v___y_422_; lean_object* v___x_423_; uint8_t v_tag_424_; 
v_ref_420_ = lean_ctor_get(v___y_417_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0_spec__0(v_msg_414_, v___y_415_, v___y_416_, v___y_417_, v___y_418_);
v___y_421_ = _res.v0;
v___y_422_ = _res.v1;
}
lean_inc(v_ref_420_);
v___x_423_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_423_, 0, v_ref_420_);
lean_ctor_set(v___x_423_, 1, v___y_421_);
v_tag_424_ = 1;
struct lean_results_1 _res = {v___x_423_, v_tag_424_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0___redArg___boxed(lean_object* v_msg_425_, lean_object* v___y_426_, lean_object* v___y_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_){
_start:
{
lean_object* v_res_431_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0___redArg(v_msg_425_, v___y_426_, v___y_427_, v___y_428_, v___y_429_);
v_res_431_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_431_, 0, _res.v0);
}
lean_dec(v___y_429_);
lean_dec_ref(v___y_428_);
lean_dec(v___y_427_);
lean_dec_ref(v___y_426_);
return v_res_431_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___closed__1(void){
_start:
{
lean_object* v___x_433_; lean_object* v___x_434_; 
v___x_433_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___closed__0));
v___x_434_ = l_Lean_stringToMessageData(v___x_433_);
return v___x_434_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(lean_object* v_a_435_, lean_object* v_a_436_, lean_object* v_a_437_, lean_object* v_a_438_, lean_object* v_a_439_, lean_object* v_a_440_, lean_object* v_a_441_, lean_object* v_a_442_, lean_object* v_a_443_, lean_object* v_a_444_, lean_object* v_a_445_){
_start:
{
lean_object* v___y_447_; uint8_t v___y_448_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getArithState___redArg(v_a_441_, v_a_444_);
v___y_447_ = _res.v0;
v___y_448_ = _res.v1;
}
if (v___y_448_ == 0)
{
lean_object* v_ringId_449_; lean_object* v_rings_450_; lean_object* v___x_451_; uint8_t v___x_452_; 
v_ringId_449_ = lean_ctor_get(v_a_435_, 0);
v_rings_450_ = lean_ctor_get(v___y_447_, 1);
lean_inc_ref(v_rings_450_);
lean_dec(v___y_447_);
v___x_451_ = lean_array_get_size(v_rings_450_);
v___x_452_ = lean_nat_dec_lt(v_ringId_449_, v___x_451_);
if (v___x_452_ == 0)
{
lean_object* v___x_453_; 
lean_dec_ref(v_rings_450_);
v___x_453_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0___redArg(v___x_453_, v_a_442_, v_a_443_, v_a_444_, v_a_445_);
}
else
{
lean_object* v___x_456_; uint8_t v_tag_457_; 
v___x_456_ = lean_array_fget(v_rings_450_, v_ringId_449_);
lean_dec_ref(v_rings_450_);
v_tag_457_ = 0;
struct lean_results_1 _res = {v___x_456_, v_tag_457_};
return _res;
}
}
else
{
uint8_t v_tag_458_; 
v_tag_458_ = 1;
struct lean_results_1 _res = {v___y_447_, v_tag_458_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___boxed(lean_object* v_a_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_, lean_object* v_a_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_, lean_object* v_a_467_, lean_object* v_a_468_, lean_object* v_a_469_, lean_object* v_a_470_){
_start:
{
lean_object* v_res_471_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_459_, v_a_460_, v_a_461_, v_a_462_, v_a_463_, v_a_464_, v_a_465_, v_a_466_, v_a_467_, v_a_468_, v_a_469_);
v_res_471_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_471_, 0, _res.v0);
}
lean_dec(v_a_469_);
lean_dec_ref(v_a_468_);
lean_dec(v_a_467_);
lean_dec_ref(v_a_466_);
lean_dec(v_a_465_);
lean_dec_ref(v_a_464_);
lean_dec(v_a_463_);
lean_dec_ref(v_a_462_);
lean_dec(v_a_461_);
lean_dec(v_a_460_);
lean_dec_ref(v_a_459_);
return v_res_471_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0(lean_object* v_00_u03b1_472_, lean_object* v_msg_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0___redArg(v_msg_473_, v___y_481_, v___y_482_, v___y_483_, v___y_484_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0___boxed(lean_object* v_00_u03b1_488_, lean_object* v_msg_489_, lean_object* v___y_490_, lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_){
_start:
{
lean_object* v_res_502_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0(v_00_u03b1_488_, v_msg_489_, v___y_490_, v___y_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_, v___y_498_, v___y_499_, v___y_500_);
v_res_502_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_502_, 0, _res.v0);
}
lean_dec(v___y_500_);
lean_dec_ref(v___y_499_);
lean_dec(v___y_498_);
lean_dec_ref(v___y_497_);
lean_dec(v___y_496_);
lean_dec_ref(v___y_495_);
lean_dec(v___y_494_);
lean_dec_ref(v___y_493_);
lean_dec(v___y_492_);
lean_dec(v___y_491_);
lean_dec_ref(v___y_490_);
return v_res_502_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg___lam__0(lean_object* v_ringId_503_, lean_object* v_f_504_, lean_object* v_s_505_){
_start:
{
lean_object* v_exp_506_; lean_object* v_rings_507_; lean_object* v_semirings_508_; lean_object* v_ncRings_509_; lean_object* v_ncSemirings_510_; lean_object* v_typeClassify_511_; lean_object* v_orders_512_; lean_object* v_typeOrderClassify_513_; lean_object* v_modules_514_; lean_object* v_typeModuleClassify_515_; lean_object* v___x_516_; uint8_t v___x_517_; 
v_exp_506_ = lean_ctor_get(v_s_505_, 0);
v_rings_507_ = lean_ctor_get(v_s_505_, 1);
v_semirings_508_ = lean_ctor_get(v_s_505_, 2);
v_ncRings_509_ = lean_ctor_get(v_s_505_, 3);
v_ncSemirings_510_ = lean_ctor_get(v_s_505_, 4);
v_typeClassify_511_ = lean_ctor_get(v_s_505_, 5);
v_orders_512_ = lean_ctor_get(v_s_505_, 6);
v_typeOrderClassify_513_ = lean_ctor_get(v_s_505_, 7);
v_modules_514_ = lean_ctor_get(v_s_505_, 8);
v_typeModuleClassify_515_ = lean_ctor_get(v_s_505_, 9);
v___x_516_ = lean_array_get_size(v_rings_507_);
v___x_517_ = lean_nat_dec_lt(v_ringId_503_, v___x_516_);
if (v___x_517_ == 0)
{
lean_dec_ref(v_f_504_);
return v_s_505_;
}
else
{
lean_object* v___x_519_; uint8_t v_isShared_520_; uint8_t v_isSharedCheck_530_; 
lean_inc_ref(v_typeModuleClassify_515_);
lean_inc_ref(v_modules_514_);
lean_inc_ref(v_typeOrderClassify_513_);
lean_inc_ref(v_orders_512_);
lean_inc_ref(v_typeClassify_511_);
lean_inc_ref(v_ncSemirings_510_);
lean_inc_ref(v_ncRings_509_);
lean_inc_ref(v_semirings_508_);
lean_inc_ref(v_rings_507_);
lean_inc(v_exp_506_);
v_isSharedCheck_530_ = !lean_is_exclusive(v_s_505_);
if (v_isSharedCheck_530_ == 0)
{
lean_object* v_unused_531_; lean_object* v_unused_532_; lean_object* v_unused_533_; lean_object* v_unused_534_; lean_object* v_unused_535_; lean_object* v_unused_536_; lean_object* v_unused_537_; lean_object* v_unused_538_; lean_object* v_unused_539_; lean_object* v_unused_540_; 
v_unused_531_ = lean_ctor_get(v_s_505_, 9);
lean_dec(v_unused_531_);
v_unused_532_ = lean_ctor_get(v_s_505_, 8);
lean_dec(v_unused_532_);
v_unused_533_ = lean_ctor_get(v_s_505_, 7);
lean_dec(v_unused_533_);
v_unused_534_ = lean_ctor_get(v_s_505_, 6);
lean_dec(v_unused_534_);
v_unused_535_ = lean_ctor_get(v_s_505_, 5);
lean_dec(v_unused_535_);
v_unused_536_ = lean_ctor_get(v_s_505_, 4);
lean_dec(v_unused_536_);
v_unused_537_ = lean_ctor_get(v_s_505_, 3);
lean_dec(v_unused_537_);
v_unused_538_ = lean_ctor_get(v_s_505_, 2);
lean_dec(v_unused_538_);
v_unused_539_ = lean_ctor_get(v_s_505_, 1);
lean_dec(v_unused_539_);
v_unused_540_ = lean_ctor_get(v_s_505_, 0);
lean_dec(v_unused_540_);
v___x_519_ = v_s_505_;
v_isShared_520_ = v_isSharedCheck_530_;
goto v_resetjp_518_;
}
else
{
lean_dec(v_s_505_);
v___x_519_ = lean_box(0);
v_isShared_520_ = v_isSharedCheck_530_;
goto v_resetjp_518_;
}
v_resetjp_518_:
{
lean_object* v_xs_521_; lean_object* v_v_522_; lean_object* v___x_523_; lean_object* v_xs_x27_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_528_; 
v_xs_521_ = lean_ensure_exclusive_array(v_rings_507_);
v_v_522_ = lean_array_fget_borrowed(v_xs_521_, v_ringId_503_);
v___x_523_ = lean_box(0);
v_xs_x27_524_ = lean_array_fset_exclusive_no_dec(v_xs_521_, v_ringId_503_, v___x_523_);
v___x_525_ = lean_apply_1(v_f_504_, v_v_522_);
v___x_526_ = lean_array_fset(v_xs_x27_524_, v_ringId_503_, v___x_525_);
if (v_isShared_520_ == 0)
{
lean_ctor_set(v___x_519_, 1, v___x_526_);
v___x_528_ = v___x_519_;
goto v_reusejp_527_;
}
else
{
lean_object* v_reuseFailAlloc_529_; 
v_reuseFailAlloc_529_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_529_, 0, v_exp_506_);
lean_ctor_set(v_reuseFailAlloc_529_, 1, v___x_526_);
lean_ctor_set(v_reuseFailAlloc_529_, 2, v_semirings_508_);
lean_ctor_set(v_reuseFailAlloc_529_, 3, v_ncRings_509_);
lean_ctor_set(v_reuseFailAlloc_529_, 4, v_ncSemirings_510_);
lean_ctor_set(v_reuseFailAlloc_529_, 5, v_typeClassify_511_);
lean_ctor_set(v_reuseFailAlloc_529_, 6, v_orders_512_);
lean_ctor_set(v_reuseFailAlloc_529_, 7, v_typeOrderClassify_513_);
lean_ctor_set(v_reuseFailAlloc_529_, 8, v_modules_514_);
lean_ctor_set(v_reuseFailAlloc_529_, 9, v_typeModuleClassify_515_);
v___x_528_ = v_reuseFailAlloc_529_;
goto v_reusejp_527_;
}
v_reusejp_527_:
{
return v___x_528_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg___lam__0___boxed(lean_object* v_ringId_541_, lean_object* v_f_542_, lean_object* v_s_543_){
_start:
{
lean_object* v_res_544_; 
v_res_544_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg___lam__0(v_ringId_541_, v_f_542_, v_s_543_);
lean_dec(v_ringId_541_);
return v_res_544_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(lean_object* v_f_545_, lean_object* v_a_546_, lean_object* v_a_547_){
_start:
{
lean_object* v_ringId_549_; lean_object* v___f_550_; lean_object* v___x_551_; 
v_ringId_549_ = lean_ctor_get(v_a_546_, 0);
lean_inc(v_ringId_549_);
v___f_550_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_550_, 0, v_ringId_549_);
lean_closure_set(v___f_550_, 1, v_f_545_);
v___x_551_ = l_Lean_Meta_Sym_Arith_arithExt;
return l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(v___x_551_, v___f_550_, v_a_547_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg___boxed(lean_object* v_f_554_, lean_object* v_a_555_, lean_object* v_a_556_, lean_object* v_a_557_){
_start:
{
lean_object* v_res_558_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v_f_554_, v_a_555_, v_a_556_);
v_res_558_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_558_, 0, _res.v0);
}
lean_dec(v_a_556_);
lean_dec_ref(v_a_555_);
return v_res_558_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing(lean_object* v_f_559_, lean_object* v_a_560_, lean_object* v_a_561_, lean_object* v_a_562_, lean_object* v_a_563_, lean_object* v_a_564_, lean_object* v_a_565_, lean_object* v_a_566_, lean_object* v_a_567_, lean_object* v_a_568_, lean_object* v_a_569_, lean_object* v_a_570_){
_start:
{
return l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v_f_559_, v_a_560_, v_a_566_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___boxed(lean_object* v_f_574_, lean_object* v_a_575_, lean_object* v_a_576_, lean_object* v_a_577_, lean_object* v_a_578_, lean_object* v_a_579_, lean_object* v_a_580_, lean_object* v_a_581_, lean_object* v_a_582_, lean_object* v_a_583_, lean_object* v_a_584_, lean_object* v_a_585_, lean_object* v_a_586_){
_start:
{
lean_object* v_res_587_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing(v_f_574_, v_a_575_, v_a_576_, v_a_577_, v_a_578_, v_a_579_, v_a_580_, v_a_581_, v_a_582_, v_a_583_, v_a_584_, v_a_585_);
v_res_587_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_587_, 0, _res.v0);
}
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
return v_res_587_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM___closed__1(void){
_start:
{
lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; 
v___x_589_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM___closed__0));
v___x_590_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___boxed), 12, 0);
v___x_591_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_591_, 0, v___x_590_);
lean_ctor_set(v___x_591_, 1, v___x_589_);
return v___x_591_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM(void){
_start:
{
lean_object* v___x_592_; 
v___x_592_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM___closed__1);
return v___x_592_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(lean_object* v_a_593_, lean_object* v_a_594_, lean_object* v_a_595_){
_start:
{
lean_object* v___y_597_; uint8_t v___y_598_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_get_x27___redArg(v_a_594_, v_a_595_);
v___y_597_ = _res.v0;
v___y_598_ = _res.v1;
}
if (v___y_598_ == 0)
{
lean_object* v_ringId_599_; lean_object* v___x_600_; uint8_t v_tag_601_; 
v_ringId_599_ = lean_ctor_get(v_a_593_, 0);
v___x_600_ = l_Lean_Meta_Grind_Arith_CommRing_State_getRing(v___y_597_, v_ringId_599_);
lean_dec(v___y_597_);
v_tag_601_ = 0;
struct lean_results_1 _res = {v___x_600_, v_tag_601_};
return _res;
}
else
{
uint8_t v_tag_602_; 
v_tag_602_ = 1;
struct lean_results_1 _res = {v___y_597_, v_tag_602_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg___boxed(lean_object* v_a_603_, lean_object* v_a_604_, lean_object* v_a_605_, lean_object* v_a_606_){
_start:
{
lean_object* v_res_607_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v_a_603_, v_a_604_, v_a_605_);
v_res_607_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_607_, 0, _res.v0);
}
lean_dec_ref(v_a_605_);
lean_dec(v_a_604_);
lean_dec_ref(v_a_603_);
return v_res_607_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState(lean_object* v_a_608_, lean_object* v_a_609_, lean_object* v_a_610_, lean_object* v_a_611_, lean_object* v_a_612_, lean_object* v_a_613_, lean_object* v_a_614_, lean_object* v_a_615_, lean_object* v_a_616_, lean_object* v_a_617_, lean_object* v_a_618_){
_start:
{
return l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v_a_608_, v_a_609_, v_a_617_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___boxed(lean_object* v_a_622_, lean_object* v_a_623_, lean_object* v_a_624_, lean_object* v_a_625_, lean_object* v_a_626_, lean_object* v_a_627_, lean_object* v_a_628_, lean_object* v_a_629_, lean_object* v_a_630_, lean_object* v_a_631_, lean_object* v_a_632_, lean_object* v_a_633_){
_start:
{
lean_object* v_res_634_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState(v_a_622_, v_a_623_, v_a_624_, v_a_625_, v_a_626_, v_a_627_, v_a_628_, v_a_629_, v_a_630_, v_a_631_, v_a_632_);
v_res_634_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_634_, 0, _res.v0);
}
lean_dec(v_a_632_);
lean_dec_ref(v_a_631_);
lean_dec(v_a_630_);
lean_dec_ref(v_a_629_);
lean_dec(v_a_628_);
lean_dec_ref(v_a_627_);
lean_dec(v_a_626_);
lean_dec_ref(v_a_625_);
lean_dec(v_a_624_);
lean_dec(v_a_623_);
lean_dec_ref(v_a_622_);
return v_res_634_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg___lam__0(lean_object* v_ringId_635_, lean_object* v_f_636_, lean_object* v_s_637_){
_start:
{
lean_object* v_rings_638_; lean_object* v_exprToRingId_639_; lean_object* v_semirings_640_; lean_object* v_exprToSemiringId_641_; lean_object* v_ncRings_642_; lean_object* v_exprToNCRingId_643_; lean_object* v_ncSemirings_644_; lean_object* v_exprToNCSemiringId_645_; lean_object* v_steps_646_; uint8_t v_reportedMaxDegreeIssue_647_; lean_object* v___x_649_; uint8_t v_isShared_650_; uint8_t v_isSharedCheck_669_; 
v_rings_638_ = lean_ctor_get(v_s_637_, 0);
v_exprToRingId_639_ = lean_ctor_get(v_s_637_, 1);
v_semirings_640_ = lean_ctor_get(v_s_637_, 2);
v_exprToSemiringId_641_ = lean_ctor_get(v_s_637_, 3);
v_ncRings_642_ = lean_ctor_get(v_s_637_, 4);
v_exprToNCRingId_643_ = lean_ctor_get(v_s_637_, 5);
v_ncSemirings_644_ = lean_ctor_get(v_s_637_, 6);
v_exprToNCSemiringId_645_ = lean_ctor_get(v_s_637_, 7);
v_steps_646_ = lean_ctor_get(v_s_637_, 8);
v_reportedMaxDegreeIssue_647_ = lean_ctor_get_uint8(v_s_637_, sizeof(void*)*9);
v_isSharedCheck_669_ = !lean_is_exclusive(v_s_637_);
if (v_isSharedCheck_669_ == 0)
{
v___x_649_ = v_s_637_;
v_isShared_650_ = v_isSharedCheck_669_;
goto v_resetjp_648_;
}
else
{
lean_inc(v_steps_646_);
lean_inc(v_exprToNCSemiringId_645_);
lean_inc(v_ncSemirings_644_);
lean_inc(v_exprToNCRingId_643_);
lean_inc(v_ncRings_642_);
lean_inc(v_exprToSemiringId_641_);
lean_inc(v_semirings_640_);
lean_inc(v_exprToRingId_639_);
lean_inc(v_rings_638_);
lean_dec(v_s_637_);
v___x_649_ = lean_box(0);
v_isShared_650_ = v_isSharedCheck_669_;
goto v_resetjp_648_;
}
v_resetjp_648_:
{
lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; uint8_t v___x_656_; 
v___x_651_ = lean_unsigned_to_nat(1u);
v___x_652_ = lean_nat_add(v_ringId_635_, v___x_651_);
v___x_653_ = l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default;
v___x_654_ = l_Array_rightpad___redArg(v___x_652_, v___x_653_, v_rings_638_);
lean_dec(v___x_652_);
v___x_655_ = lean_array_get_size(v___x_654_);
v___x_656_ = lean_nat_dec_lt(v_ringId_635_, v___x_655_);
if (v___x_656_ == 0)
{
lean_object* v___x_658_; 
lean_dec_ref(v_f_636_);
if (v_isShared_650_ == 0)
{
lean_ctor_set(v___x_649_, 0, v___x_654_);
v___x_658_ = v___x_649_;
goto v_reusejp_657_;
}
else
{
lean_object* v_reuseFailAlloc_659_; 
v_reuseFailAlloc_659_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_659_, 0, v___x_654_);
lean_ctor_set(v_reuseFailAlloc_659_, 1, v_exprToRingId_639_);
lean_ctor_set(v_reuseFailAlloc_659_, 2, v_semirings_640_);
lean_ctor_set(v_reuseFailAlloc_659_, 3, v_exprToSemiringId_641_);
lean_ctor_set(v_reuseFailAlloc_659_, 4, v_ncRings_642_);
lean_ctor_set(v_reuseFailAlloc_659_, 5, v_exprToNCRingId_643_);
lean_ctor_set(v_reuseFailAlloc_659_, 6, v_ncSemirings_644_);
lean_ctor_set(v_reuseFailAlloc_659_, 7, v_exprToNCSemiringId_645_);
lean_ctor_set(v_reuseFailAlloc_659_, 8, v_steps_646_);
lean_ctor_set_uint8(v_reuseFailAlloc_659_, sizeof(void*)*9, v_reportedMaxDegreeIssue_647_);
v___x_658_ = v_reuseFailAlloc_659_;
goto v_reusejp_657_;
}
v_reusejp_657_:
{
return v___x_658_;
}
}
else
{
lean_object* v_xs_660_; lean_object* v_v_661_; lean_object* v___x_662_; lean_object* v_xs_x27_663_; lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_667_; 
v_xs_660_ = lean_ensure_exclusive_array(v___x_654_);
v_v_661_ = lean_array_fget_borrowed(v_xs_660_, v_ringId_635_);
v___x_662_ = lean_box(0);
v_xs_x27_663_ = lean_array_fset_exclusive_no_dec(v_xs_660_, v_ringId_635_, v___x_662_);
v___x_664_ = lean_apply_1(v_f_636_, v_v_661_);
v___x_665_ = lean_array_fset(v_xs_x27_663_, v_ringId_635_, v___x_664_);
if (v_isShared_650_ == 0)
{
lean_ctor_set(v___x_649_, 0, v___x_665_);
v___x_667_ = v___x_649_;
goto v_reusejp_666_;
}
else
{
lean_object* v_reuseFailAlloc_668_; 
v_reuseFailAlloc_668_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_668_, 0, v___x_665_);
lean_ctor_set(v_reuseFailAlloc_668_, 1, v_exprToRingId_639_);
lean_ctor_set(v_reuseFailAlloc_668_, 2, v_semirings_640_);
lean_ctor_set(v_reuseFailAlloc_668_, 3, v_exprToSemiringId_641_);
lean_ctor_set(v_reuseFailAlloc_668_, 4, v_ncRings_642_);
lean_ctor_set(v_reuseFailAlloc_668_, 5, v_exprToNCRingId_643_);
lean_ctor_set(v_reuseFailAlloc_668_, 6, v_ncSemirings_644_);
lean_ctor_set(v_reuseFailAlloc_668_, 7, v_exprToNCSemiringId_645_);
lean_ctor_set(v_reuseFailAlloc_668_, 8, v_steps_646_);
lean_ctor_set_uint8(v_reuseFailAlloc_668_, sizeof(void*)*9, v_reportedMaxDegreeIssue_647_);
v___x_667_ = v_reuseFailAlloc_668_;
goto v_reusejp_666_;
}
v_reusejp_666_:
{
return v___x_667_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg___lam__0___boxed(lean_object* v_ringId_670_, lean_object* v_f_671_, lean_object* v_s_672_){
_start:
{
lean_object* v_res_673_; 
v_res_673_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg___lam__0(v_ringId_670_, v_f_671_, v_s_672_);
lean_dec(v_ringId_670_);
return v_res_673_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(lean_object* v_f_674_, lean_object* v_a_675_, lean_object* v_a_676_){
_start:
{
lean_object* v_ringId_678_; lean_object* v___f_679_; lean_object* v___x_680_; 
v_ringId_678_ = lean_ctor_get(v_a_675_, 0);
lean_inc(v_ringId_678_);
v___f_679_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_679_, 0, v_ringId_678_);
lean_closure_set(v___f_679_, 1, v_f_674_);
v___x_680_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_680_, v___f_679_, v_a_676_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg___boxed(lean_object* v_f_683_, lean_object* v_a_684_, lean_object* v_a_685_, lean_object* v_a_686_){
_start:
{
lean_object* v_res_687_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(v_f_683_, v_a_684_, v_a_685_);
v_res_687_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_687_, 0, _res.v0);
}
lean_dec(v_a_685_);
lean_dec_ref(v_a_684_);
return v_res_687_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState(lean_object* v_f_688_, lean_object* v_a_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_, lean_object* v_a_693_, lean_object* v_a_694_, lean_object* v_a_695_, lean_object* v_a_696_, lean_object* v_a_697_, lean_object* v_a_698_, lean_object* v_a_699_){
_start:
{
return l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(v_f_688_, v_a_689_, v_a_690_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___boxed(lean_object* v_f_703_, lean_object* v_a_704_, lean_object* v_a_705_, lean_object* v_a_706_, lean_object* v_a_707_, lean_object* v_a_708_, lean_object* v_a_709_, lean_object* v_a_710_, lean_object* v_a_711_, lean_object* v_a_712_, lean_object* v_a_713_, lean_object* v_a_714_, lean_object* v_a_715_){
_start:
{
lean_object* v_res_716_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState(v_f_703_, v_a_704_, v_a_705_, v_a_706_, v_a_707_, v_a_708_, v_a_709_, v_a_710_, v_a_711_, v_a_712_, v_a_713_, v_a_714_);
v_res_716_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_716_, 0, _res.v0);
}
lean_dec(v_a_714_);
lean_dec_ref(v_a_713_);
lean_dec(v_a_712_);
lean_dec_ref(v_a_711_);
lean_dec(v_a_710_);
lean_dec_ref(v_a_709_);
lean_dec(v_a_708_);
lean_dec_ref(v_a_707_);
lean_dec(v_a_706_);
lean_dec(v_a_705_);
lean_dec_ref(v_a_704_);
return v_res_716_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM___closed__1(void){
_start:
{
lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; 
v___x_718_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM___closed__0));
v___x_719_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___boxed), 12, 0);
v___x_720_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_720_, 0, v___x_719_);
lean_ctor_set(v___x_720_, 1, v___x_718_);
return v___x_720_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM(void){
_start:
{
lean_object* v___x_721_; 
v___x_721_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM___closed__1);
return v___x_721_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___lam__0(lean_object* v___x_722_, lean_object* v_x_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_, lean_object* v___y_727_, lean_object* v___y_728_, lean_object* v___y_729_, lean_object* v___y_730_, lean_object* v___y_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_){
_start:
{
lean_object* v___y_736_; uint8_t v___y_737_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v___y_724_, v___y_725_, v___y_733_);
v___y_736_ = _res.v0;
v___y_737_ = _res.v1;
}
if (v___y_737_ == 0)
{
lean_object* v_toRingState_738_; lean_object* v_vars_739_; lean_object* v_size_740_; uint8_t v___x_741_; 
v_toRingState_738_ = lean_ctor_get(v___y_736_, 0);
lean_inc_ref(v_toRingState_738_);
lean_dec(v___y_736_);
v_vars_739_ = lean_ctor_get(v_toRingState_738_, 0);
lean_inc_ref(v_vars_739_);
lean_dec_ref(v_toRingState_738_);
v_size_740_ = lean_ctor_get(v_vars_739_, 2);
v___x_741_ = lean_nat_dec_lt(v_x_723_, v_size_740_);
if (v___x_741_ == 0)
{
lean_object* v___x_742_; uint8_t v_tag_743_; 
lean_dec_ref(v_vars_739_);
v___x_742_ = l_outOfBounds___redArg(v___x_722_);
v_tag_743_ = 0;
struct lean_results_1 _res = {v___x_742_, v_tag_743_};
return _res;
}
else
{
lean_object* v___x_744_; uint8_t v_tag_745_; 
v___x_744_ = l_Lean_PersistentArray_get_x21___redArg(v___x_722_, v_vars_739_, v_x_723_);
lean_dec_ref(v_vars_739_);
v_tag_745_ = 0;
struct lean_results_1 _res = {v___x_744_, v_tag_745_};
return _res;
}
}
else
{
uint8_t v_tag_746_; 
v_tag_746_ = 1;
struct lean_results_1 _res = {v___y_736_, v_tag_746_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___lam__0___boxed(lean_object* v___x_747_, lean_object* v_x_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_, lean_object* v___y_755_, lean_object* v___y_756_, lean_object* v___y_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_){
_start:
{
lean_object* v_res_761_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___lam__0(v___x_747_, v_x_748_, v___y_749_, v___y_750_, v___y_751_, v___y_752_, v___y_753_, v___y_754_, v___y_755_, v___y_756_, v___y_757_, v___y_758_, v___y_759_);
v_res_761_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_761_, 0, _res.v0);
}
lean_dec(v___y_759_);
lean_dec_ref(v___y_758_);
lean_dec(v___y_757_);
lean_dec_ref(v___y_756_);
lean_dec(v___y_755_);
lean_dec_ref(v___y_754_);
lean_dec(v___y_753_);
lean_dec_ref(v___y_752_);
lean_dec(v___y_751_);
lean_dec(v___y_750_);
lean_dec_ref(v___y_749_);
lean_dec(v_x_748_);
lean_dec_ref(v___x_747_);
return v_res_761_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___closed__0(void){
_start:
{
lean_object* v___x_762_; lean_object* v___f_763_; 
v___x_762_ = l_Lean_instInhabitedExpr;
v___f_763_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___lam__0___boxed), 14, 1);
lean_closure_set(v___f_763_, 0, v___x_762_);
return v___f_763_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM(void){
_start:
{
lean_object* v___f_764_; 
v___f_764_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___closed__0, &l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___closed__0_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___closed__0);
return v___f_764_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_withCheckCoeffDvd___redArg(lean_object* v_x_765_, lean_object* v_a_766_, lean_object* v_a_767_, lean_object* v_a_768_, lean_object* v_a_769_, lean_object* v_a_770_, lean_object* v_a_771_, lean_object* v_a_772_, lean_object* v_a_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_){
_start:
{
lean_object* v_ringId_778_; uint8_t v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; 
v_ringId_778_ = lean_ctor_get(v_a_766_, 0);
v___x_779_ = 1;
lean_inc(v_ringId_778_);
v___x_780_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_780_, 0, v_ringId_778_);
lean_ctor_set_uint8(v___x_780_, sizeof(void*)*1, v___x_779_);
lean_inc(v_a_776_);
lean_inc_ref(v_a_775_);
lean_inc(v_a_774_);
lean_inc_ref(v_a_773_);
lean_inc(v_a_772_);
lean_inc_ref(v_a_771_);
lean_inc(v_a_770_);
lean_inc_ref(v_a_769_);
lean_inc(v_a_768_);
lean_inc(v_a_767_);
v___x_781_ = lean_apply_12(v_x_765_, v___x_780_, v_a_767_, v_a_768_, v_a_769_, v_a_770_, v_a_771_, v_a_772_, v_a_773_, v_a_774_, v_a_775_, v_a_776_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_781_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_781_);
lean_dec_ref(v___x_781_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_withCheckCoeffDvd___redArg___boxed(lean_object* v_x_782_, lean_object* v_a_783_, lean_object* v_a_784_, lean_object* v_a_785_, lean_object* v_a_786_, lean_object* v_a_787_, lean_object* v_a_788_, lean_object* v_a_789_, lean_object* v_a_790_, lean_object* v_a_791_, lean_object* v_a_792_, lean_object* v_a_793_, lean_object* v_a_794_){
_start:
{
lean_object* v_res_795_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_withCheckCoeffDvd___redArg(v_x_782_, v_a_783_, v_a_784_, v_a_785_, v_a_786_, v_a_787_, v_a_788_, v_a_789_, v_a_790_, v_a_791_, v_a_792_, v_a_793_);
v_res_795_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_795_, 0, _res.v0);
}
lean_dec(v_a_793_);
lean_dec_ref(v_a_792_);
lean_dec(v_a_791_);
lean_dec_ref(v_a_790_);
lean_dec(v_a_789_);
lean_dec_ref(v_a_788_);
lean_dec(v_a_787_);
lean_dec_ref(v_a_786_);
lean_dec(v_a_785_);
lean_dec(v_a_784_);
lean_dec_ref(v_a_783_);
return v_res_795_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_withCheckCoeffDvd(lean_object* v_00_u03b1_796_, lean_object* v_x_797_, lean_object* v_a_798_, lean_object* v_a_799_, lean_object* v_a_800_, lean_object* v_a_801_, lean_object* v_a_802_, lean_object* v_a_803_, lean_object* v_a_804_, lean_object* v_a_805_, lean_object* v_a_806_, lean_object* v_a_807_, lean_object* v_a_808_){
_start:
{
lean_object* v_ringId_810_; uint8_t v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; 
v_ringId_810_ = lean_ctor_get(v_a_798_, 0);
v___x_811_ = 1;
lean_inc(v_ringId_810_);
v___x_812_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_812_, 0, v_ringId_810_);
lean_ctor_set_uint8(v___x_812_, sizeof(void*)*1, v___x_811_);
lean_inc(v_a_808_);
lean_inc_ref(v_a_807_);
lean_inc(v_a_806_);
lean_inc_ref(v_a_805_);
lean_inc(v_a_804_);
lean_inc_ref(v_a_803_);
lean_inc(v_a_802_);
lean_inc_ref(v_a_801_);
lean_inc(v_a_800_);
lean_inc(v_a_799_);
v___x_813_ = lean_apply_12(v_x_797_, v___x_812_, v_a_799_, v_a_800_, v_a_801_, v_a_802_, v_a_803_, v_a_804_, v_a_805_, v_a_806_, v_a_807_, v_a_808_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_813_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_813_);
lean_dec_ref(v___x_813_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_withCheckCoeffDvd___boxed(lean_object* v_00_u03b1_814_, lean_object* v_x_815_, lean_object* v_a_816_, lean_object* v_a_817_, lean_object* v_a_818_, lean_object* v_a_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_a_822_, lean_object* v_a_823_, lean_object* v_a_824_, lean_object* v_a_825_, lean_object* v_a_826_, lean_object* v_a_827_){
_start:
{
lean_object* v_res_828_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_withCheckCoeffDvd(v_00_u03b1_814_, v_x_815_, v_a_816_, v_a_817_, v_a_818_, v_a_819_, v_a_820_, v_a_821_, v_a_822_, v_a_823_, v_a_824_, v_a_825_, v_a_826_);
v_res_828_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_828_, 0, _res.v0);
}
lean_dec(v_a_826_);
lean_dec_ref(v_a_825_);
lean_dec(v_a_824_);
lean_dec_ref(v_a_823_);
lean_dec(v_a_822_);
lean_dec_ref(v_a_821_);
lean_dec(v_a_820_);
lean_dec_ref(v_a_819_);
lean_dec(v_a_818_);
lean_dec(v_a_817_);
lean_dec_ref(v_a_816_);
return v_res_828_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd___redArg(lean_object* v_a_829_){
_start:
{
uint8_t v_checkCoeffDvd_831_; uint8_t v_tag_832_; lean_object* v___x_833_; 
v_checkCoeffDvd_831_ = lean_ctor_get_uint8(v_a_829_, sizeof(void*)*1);
v_tag_832_ = 0;
v___x_833_ = lean_box(v_checkCoeffDvd_831_);
struct lean_results_1 _res = {v___x_833_, v_tag_832_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd___redArg___boxed(lean_object* v_a_834_, lean_object* v_a_835_){
_start:
{
lean_object* v_res_836_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd___redArg(v_a_834_);
v_res_836_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_836_, 0, _res.v0);
}
lean_dec_ref(v_a_834_);
return v_res_836_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd(lean_object* v_a_837_, lean_object* v_a_838_, lean_object* v_a_839_, lean_object* v_a_840_, lean_object* v_a_841_, lean_object* v_a_842_, lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_, lean_object* v_a_846_, lean_object* v_a_847_){
_start:
{
return l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd___redArg(v_a_837_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd___boxed(lean_object* v_a_851_, lean_object* v_a_852_, lean_object* v_a_853_, lean_object* v_a_854_, lean_object* v_a_855_, lean_object* v_a_856_, lean_object* v_a_857_, lean_object* v_a_858_, lean_object* v_a_859_, lean_object* v_a_860_, lean_object* v_a_861_, lean_object* v_a_862_){
_start:
{
lean_object* v_res_863_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd(v_a_851_, v_a_852_, v_a_853_, v_a_854_, v_a_855_, v_a_856_, v_a_857_, v_a_858_, v_a_859_, v_a_860_, v_a_861_);
v_res_863_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_863_, 0, _res.v0);
}
lean_dec(v_a_861_);
lean_dec_ref(v_a_860_);
lean_dec(v_a_859_);
lean_dec_ref(v_a_858_);
lean_dec(v_a_857_);
lean_dec_ref(v_a_856_);
lean_dec(v_a_855_);
lean_dec_ref(v_a_854_);
lean_dec(v_a_853_);
lean_dec(v_a_852_);
lean_dec_ref(v_a_851_);
return v_res_863_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_864_, lean_object* v_vals_865_, lean_object* v_k_866_, lean_object* v_miss_867_, size_t v_i_868_){
_start:
{
size_t v___x_869_; uint8_t v___x_870_; 
v___x_869_ = lean_array_size(v_keys_864_);
v___x_870_ = lean_usize_dec_lt(v_i_868_, v___x_869_);
if (v___x_870_ == 0)
{
lean_inc(v_miss_867_);
return v_miss_867_;
}
else
{
lean_object* v_key_871_; size_t v___x_872_; size_t v___x_873_; uint8_t v___x_874_; 
v_key_871_ = lean_array_uget_borrowed(v_keys_864_, v_i_868_);
v___x_872_ = lean_ptr_addr(v_k_866_);
v___x_873_ = lean_ptr_addr(v_key_871_);
v___x_874_ = lean_usize_dec_eq(v___x_872_, v___x_873_);
if (v___x_874_ == 0)
{
size_t v___x_875_; size_t v___x_876_; 
v___x_875_ = ((size_t)1ULL);
v___x_876_ = lean_usize_add(v_i_868_, v___x_875_);
v_i_868_ = v___x_876_;
goto _start;
}
else
{
lean_object* v___x_878_; lean_object* v___x_879_; 
v___x_878_ = lean_array_uget_borrowed(v_vals_865_, v_i_868_);
lean_inc(v___x_878_);
v___x_879_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_879_, 0, v___x_878_);
return v___x_879_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_880_, lean_object* v_vals_881_, lean_object* v_k_882_, lean_object* v_miss_883_, lean_object* v_i_884_){
_start:
{
size_t v_i_boxed_885_; lean_object* v_res_886_; 
v_i_boxed_885_ = lean_unbox_usize(v_i_884_);
lean_dec(v_i_884_);
v_res_886_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___redArg(v_keys_880_, v_vals_881_, v_k_882_, v_miss_883_, v_i_boxed_885_);
lean_dec(v_miss_883_);
lean_dec_ref(v_k_882_);
lean_dec_ref(v_vals_881_);
lean_dec_ref(v_keys_880_);
return v_res_886_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___redArg(lean_object* v_x_887_, size_t v_x_888_, lean_object* v_x_889_){
_start:
{
if (lean_ptr_tag(v_x_887_) == 0)
{
lean_object* v_es_890_; lean_object* v___x_891_; size_t v___x_892_; size_t v___x_893_; lean_object* v_j_894_; lean_object* v___x_895_; 
v_es_890_ = lean_ctor_get(v_x_887_, 0);
v___x_891_ = lean_box(2);
v___x_892_ = ((size_t)31ULL);
v___x_893_ = lean_usize_land(v_x_888_, v___x_892_);
v_j_894_ = lean_usize_to_nat(v___x_893_);
v___x_895_ = lean_array_get_borrowed(v___x_891_, v_es_890_, v_j_894_);
lean_dec(v_j_894_);
switch(lean_obj_tag(v___x_895_))
{
case 0:
{
lean_object* v_key_896_; lean_object* v_val_897_; size_t v___x_898_; size_t v___x_899_; uint8_t v___x_900_; 
v_key_896_ = lean_ctor_get(v___x_895_, 0);
v_val_897_ = lean_ctor_get(v___x_895_, 1);
v___x_898_ = lean_ptr_addr(v_x_889_);
v___x_899_ = lean_ptr_addr(v_key_896_);
v___x_900_ = lean_usize_dec_eq(v___x_898_, v___x_899_);
if (v___x_900_ == 0)
{
lean_object* v___x_901_; 
v___x_901_ = lean_box(0);
return v___x_901_;
}
else
{
lean_object* v___x_902_; 
lean_inc(v_val_897_);
v___x_902_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_902_, 0, v_val_897_);
return v___x_902_;
}
}
case 1:
{
lean_object* v_node_903_; size_t v___x_904_; size_t v___x_905_; 
v_node_903_ = lean_ctor_get(v___x_895_, 0);
v___x_904_ = ((size_t)5ULL);
v___x_905_ = lean_usize_shift_right(v_x_888_, v___x_904_);
v_x_887_ = v_node_903_;
v_x_888_ = v___x_905_;
goto _start;
}
case 2:
{
lean_object* v___x_907_; 
v___x_907_ = lean_box(0);
return v___x_907_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_908_; lean_object* v_vs_909_; lean_object* v___x_910_; size_t v_i_911_; lean_object* v___x_912_; 
v_ks_908_ = lean_ctor_get(v_x_887_, 0);
v_vs_909_ = lean_ctor_get(v_x_887_, 1);
v___x_910_ = lean_box(0);
v_i_911_ = ((size_t)0ULL);
v___x_912_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___redArg(v_ks_908_, v_vs_909_, v_x_889_, v___x_910_, v_i_911_);
return v___x_912_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_913_, lean_object* v_x_914_, lean_object* v_x_915_){
_start:
{
size_t v_x_672__boxed_916_; lean_object* v_res_917_; 
v_x_672__boxed_916_ = lean_unbox_usize(v_x_914_);
lean_dec(v_x_914_);
v_res_917_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___redArg(v_x_913_, v_x_672__boxed_916_, v_x_915_);
lean_dec_ref(v_x_915_);
lean_dec_ref(v_x_913_);
return v_res_917_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___redArg(lean_object* v_x_918_, lean_object* v_x_919_){
_start:
{
size_t v___x_920_; size_t v___x_921_; size_t v___x_922_; uint64_t v___x_923_; size_t v___x_924_; lean_object* v___x_925_; 
v___x_920_ = lean_ptr_addr(v_x_919_);
v___x_921_ = ((size_t)3ULL);
v___x_922_ = lean_usize_shift_right(v___x_920_, v___x_921_);
v___x_923_ = lean_usize_to_uint64(v___x_922_);
v___x_924_ = lean_uint64_to_usize(v___x_923_);
v___x_925_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___redArg(v_x_918_, v___x_924_, v_x_919_);
return v___x_925_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___redArg___boxed(lean_object* v_x_926_, lean_object* v_x_927_){
_start:
{
lean_object* v_res_928_; 
v_res_928_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___redArg(v_x_926_, v_x_927_);
lean_dec_ref(v_x_927_);
lean_dec_ref(v_x_926_);
return v_res_928_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___redArg(lean_object* v_e_929_, lean_object* v_a_930_, lean_object* v_a_931_){
_start:
{
lean_object* v___y_933_; uint8_t v___y_934_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_get_x27___redArg(v_a_930_, v_a_931_);
v___y_933_ = _res.v0;
v___y_934_ = _res.v1;
}
if (v___y_934_ == 0)
{
lean_object* v_exprToRingId_935_; lean_object* v___x_936_; uint8_t v_tag_937_; 
v_exprToRingId_935_ = lean_ctor_get(v___y_933_, 1);
lean_inc_ref(v_exprToRingId_935_);
lean_dec(v___y_933_);
v___x_936_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___redArg(v_exprToRingId_935_, v_e_929_);
lean_dec_ref(v_exprToRingId_935_);
v_tag_937_ = 0;
struct lean_results_1 _res = {v___x_936_, v_tag_937_};
return _res;
}
else
{
uint8_t v_tag_938_; 
v_tag_938_ = 1;
struct lean_results_1 _res = {v___y_933_, v_tag_938_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___redArg___boxed(lean_object* v_e_939_, lean_object* v_a_940_, lean_object* v_a_941_, lean_object* v_a_942_){
_start:
{
lean_object* v_res_943_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___redArg(v_e_939_, v_a_940_, v_a_941_);
v_res_943_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_943_, 0, _res.v0);
}
lean_dec_ref(v_a_941_);
lean_dec(v_a_940_);
lean_dec_ref(v_e_939_);
return v_res_943_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f(lean_object* v_e_944_, lean_object* v_a_945_, lean_object* v_a_946_, lean_object* v_a_947_, lean_object* v_a_948_, lean_object* v_a_949_, lean_object* v_a_950_, lean_object* v_a_951_, lean_object* v_a_952_, lean_object* v_a_953_, lean_object* v_a_954_){
_start:
{
return l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___redArg(v_e_944_, v_a_945_, v_a_953_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___boxed(lean_object* v_e_958_, lean_object* v_a_959_, lean_object* v_a_960_, lean_object* v_a_961_, lean_object* v_a_962_, lean_object* v_a_963_, lean_object* v_a_964_, lean_object* v_a_965_, lean_object* v_a_966_, lean_object* v_a_967_, lean_object* v_a_968_, lean_object* v_a_969_){
_start:
{
lean_object* v_res_970_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f(v_e_958_, v_a_959_, v_a_960_, v_a_961_, v_a_962_, v_a_963_, v_a_964_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
v_res_970_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_970_, 0, _res.v0);
}
lean_dec(v_a_968_);
lean_dec_ref(v_a_967_);
lean_dec(v_a_966_);
lean_dec_ref(v_a_965_);
lean_dec(v_a_964_);
lean_dec_ref(v_a_963_);
lean_dec(v_a_962_);
lean_dec_ref(v_a_961_);
lean_dec(v_a_960_);
lean_dec(v_a_959_);
lean_dec_ref(v_e_958_);
return v_res_970_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0(lean_object* v_00_u03b2_971_, lean_object* v_x_972_, lean_object* v_x_973_){
_start:
{
lean_object* v___x_974_; 
v___x_974_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___redArg(v_x_972_, v_x_973_);
return v___x_974_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___boxed(lean_object* v_00_u03b2_975_, lean_object* v_x_976_, lean_object* v_x_977_){
_start:
{
lean_object* v_res_978_; 
v_res_978_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0(v_00_u03b2_975_, v_x_976_, v_x_977_);
lean_dec_ref(v_x_977_);
lean_dec_ref(v_x_976_);
return v_res_978_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0(lean_object* v_00_u03b2_979_, lean_object* v_x_980_, size_t v_x_981_, lean_object* v_x_982_){
_start:
{
lean_object* v___x_983_; 
v___x_983_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___redArg(v_x_980_, v_x_981_, v_x_982_);
return v___x_983_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_984_, lean_object* v_x_985_, lean_object* v_x_986_, lean_object* v_x_987_){
_start:
{
size_t v_x_775__boxed_988_; lean_object* v_res_989_; 
v_x_775__boxed_988_ = lean_unbox_usize(v_x_986_);
lean_dec(v_x_986_);
v_res_989_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0(v_00_u03b2_984_, v_x_985_, v_x_775__boxed_988_, v_x_987_);
lean_dec_ref(v_x_987_);
lean_dec_ref(v_x_985_);
return v_res_989_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_990_, lean_object* v_keys_991_, lean_object* v_vals_992_, lean_object* v_heq_993_, lean_object* v_k_994_, lean_object* v_miss_995_, size_t v_i_996_){
_start:
{
lean_object* v___x_997_; 
v___x_997_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___redArg(v_keys_991_, v_vals_992_, v_k_994_, v_miss_995_, v_i_996_);
return v___x_997_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_998_, lean_object* v_keys_999_, lean_object* v_vals_1000_, lean_object* v_heq_1001_, lean_object* v_k_1002_, lean_object* v_miss_1003_, lean_object* v_i_1004_){
_start:
{
size_t v_i_boxed_1005_; lean_object* v_res_1006_; 
v_i_boxed_1005_ = lean_unbox_usize(v_i_1004_);
lean_dec(v_i_1004_);
v_res_1006_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1(v_00_u03b2_998_, v_keys_999_, v_vals_1000_, v_heq_1001_, v_k_1002_, v_miss_1003_, v_i_boxed_1005_);
lean_dec(v_miss_1003_);
lean_dec_ref(v_k_1002_);
lean_dec_ref(v_vals_1000_);
lean_dec_ref(v_keys_999_);
return v_res_1006_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___redArg___lam__0(lean_object* v_toPure_1007_, lean_object* v_____do__lift_1008_){
_start:
{
lean_object* v_charInst_x3f_1012_; 
v_charInst_x3f_1012_ = lean_ctor_get(v_____do__lift_1008_, 5);
lean_inc(v_charInst_x3f_1012_);
lean_dec_ref(v_____do__lift_1008_);
if (lean_obj_tag(v_charInst_x3f_1012_) == 1)
{
lean_object* v_val_1013_; lean_object* v___x_1015_; uint8_t v_isShared_1016_; uint8_t v_isSharedCheck_1024_; 
v_val_1013_ = lean_ctor_get(v_charInst_x3f_1012_, 0);
v_isSharedCheck_1024_ = !lean_is_exclusive(v_charInst_x3f_1012_);
if (v_isSharedCheck_1024_ == 0)
{
v___x_1015_ = v_charInst_x3f_1012_;
v_isShared_1016_ = v_isSharedCheck_1024_;
goto v_resetjp_1014_;
}
else
{
lean_inc(v_val_1013_);
lean_dec(v_charInst_x3f_1012_);
v___x_1015_ = lean_box(0);
v_isShared_1016_ = v_isSharedCheck_1024_;
goto v_resetjp_1014_;
}
v_resetjp_1014_:
{
lean_object* v_snd_1017_; lean_object* v___x_1018_; uint8_t v___x_1019_; 
v_snd_1017_ = lean_ctor_get(v_val_1013_, 1);
lean_inc(v_snd_1017_);
lean_dec(v_val_1013_);
v___x_1018_ = lean_unsigned_to_nat(0u);
v___x_1019_ = lean_nat_dec_eq(v_snd_1017_, v___x_1018_);
if (v___x_1019_ == 0)
{
lean_object* v___x_1021_; 
if (v_isShared_1016_ == 0)
{
lean_ctor_set(v___x_1015_, 0, v_snd_1017_);
v___x_1021_ = v___x_1015_;
goto v_reusejp_1020_;
}
else
{
lean_object* v_reuseFailAlloc_1023_; 
v_reuseFailAlloc_1023_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1023_, 0, v_snd_1017_);
v___x_1021_ = v_reuseFailAlloc_1023_;
goto v_reusejp_1020_;
}
v_reusejp_1020_:
{
lean_object* v___x_1022_; 
v___x_1022_ = lean_apply_2(v_toPure_1007_, lean_box(0), v___x_1021_);
return v___x_1022_;
}
}
else
{
lean_dec(v_snd_1017_);
lean_del_object(v___x_1015_);
goto v___jp_1009_;
}
}
}
else
{
lean_dec(v_charInst_x3f_1012_);
goto v___jp_1009_;
}
v___jp_1009_:
{
lean_object* v___x_1010_; lean_object* v___x_1011_; 
v___x_1010_ = lean_box(0);
v___x_1011_ = lean_apply_2(v_toPure_1007_, lean_box(0), v___x_1010_);
return v___x_1011_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___redArg(lean_object* v_inst_1025_, lean_object* v_inst_1026_){
_start:
{
lean_object* v_toApplicative_1027_; lean_object* v_toBind_1028_; lean_object* v_getRing_1029_; lean_object* v_toPure_1030_; lean_object* v___f_1031_; lean_object* v___x_1032_; 
v_toApplicative_1027_ = lean_ctor_get(v_inst_1025_, 0);
lean_inc_ref(v_toApplicative_1027_);
v_toBind_1028_ = lean_ctor_get(v_inst_1025_, 1);
lean_inc(v_toBind_1028_);
lean_dec_ref(v_inst_1025_);
v_getRing_1029_ = lean_ctor_get(v_inst_1026_, 0);
lean_inc(v_getRing_1029_);
lean_dec_ref(v_inst_1026_);
v_toPure_1030_ = lean_ctor_get(v_toApplicative_1027_, 1);
lean_inc(v_toPure_1030_);
lean_dec_ref(v_toApplicative_1027_);
v___f_1031_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1031_, 0, v_toPure_1030_);
v___x_1032_ = lean_apply_4(v_toBind_1028_, lean_box(0), lean_box(0), v_getRing_1029_, v___f_1031_);
return v___x_1032_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f(lean_object* v_m_1033_, lean_object* v_inst_1034_, lean_object* v_inst_1035_){
_start:
{
lean_object* v___x_1036_; 
v___x_1036_ = l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___redArg(v_inst_1034_, v_inst_1035_);
return v___x_1036_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroCharInst_x3f___redArg___lam__0(lean_object* v_toPure_1037_, lean_object* v_____do__lift_1038_){
_start:
{
lean_object* v_charInst_x3f_1042_; 
v_charInst_x3f_1042_ = lean_ctor_get(v_____do__lift_1038_, 5);
lean_inc(v_charInst_x3f_1042_);
lean_dec_ref(v_____do__lift_1038_);
if (lean_obj_tag(v_charInst_x3f_1042_) == 1)
{
lean_object* v_val_1043_; lean_object* v_snd_1044_; lean_object* v___x_1045_; uint8_t v___x_1046_; 
v_val_1043_ = lean_ctor_get(v_charInst_x3f_1042_, 0);
v_snd_1044_ = lean_ctor_get(v_val_1043_, 1);
v___x_1045_ = lean_unsigned_to_nat(0u);
v___x_1046_ = lean_nat_dec_eq(v_snd_1044_, v___x_1045_);
if (v___x_1046_ == 0)
{
lean_object* v___x_1047_; 
v___x_1047_ = lean_apply_2(v_toPure_1037_, lean_box(0), v_charInst_x3f_1042_);
return v___x_1047_;
}
else
{
lean_dec_ref_known(v_charInst_x3f_1042_, 1);
goto v___jp_1039_;
}
}
else
{
lean_dec(v_charInst_x3f_1042_);
goto v___jp_1039_;
}
v___jp_1039_:
{
lean_object* v___x_1040_; lean_object* v___x_1041_; 
v___x_1040_ = lean_box(0);
v___x_1041_ = lean_apply_2(v_toPure_1037_, lean_box(0), v___x_1040_);
return v___x_1041_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroCharInst_x3f___redArg(lean_object* v_inst_1048_, lean_object* v_inst_1049_){
_start:
{
lean_object* v_toApplicative_1050_; lean_object* v_toBind_1051_; lean_object* v_getRing_1052_; lean_object* v_toPure_1053_; lean_object* v___f_1054_; lean_object* v___x_1055_; 
v_toApplicative_1050_ = lean_ctor_get(v_inst_1048_, 0);
lean_inc_ref(v_toApplicative_1050_);
v_toBind_1051_ = lean_ctor_get(v_inst_1048_, 1);
lean_inc(v_toBind_1051_);
lean_dec_ref(v_inst_1048_);
v_getRing_1052_ = lean_ctor_get(v_inst_1049_, 0);
lean_inc(v_getRing_1052_);
lean_dec_ref(v_inst_1049_);
v_toPure_1053_ = lean_ctor_get(v_toApplicative_1050_, 1);
lean_inc(v_toPure_1053_);
lean_dec_ref(v_toApplicative_1050_);
v___f_1054_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_nonzeroCharInst_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1054_, 0, v_toPure_1053_);
v___x_1055_ = lean_apply_4(v_toBind_1051_, lean_box(0), lean_box(0), v_getRing_1052_, v___f_1054_);
return v___x_1055_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroCharInst_x3f(lean_object* v_m_1056_, lean_object* v_inst_1057_, lean_object* v_inst_1058_){
_start:
{
lean_object* v___x_1059_; 
v___x_1059_ = l_Lean_Meta_Grind_Arith_CommRing_nonzeroCharInst_x3f___redArg(v_inst_1057_, v_inst_1058_);
return v___x_1059_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_charOneInst_x3f___redArg___lam__0(lean_object* v_toPure_1060_, lean_object* v_____do__lift_1061_){
_start:
{
lean_object* v_charInst_x3f_1065_; 
v_charInst_x3f_1065_ = lean_ctor_get(v_____do__lift_1061_, 5);
lean_inc(v_charInst_x3f_1065_);
lean_dec_ref(v_____do__lift_1061_);
if (lean_obj_tag(v_charInst_x3f_1065_) == 1)
{
lean_object* v_val_1066_; lean_object* v___x_1068_; uint8_t v_isShared_1069_; uint8_t v_isSharedCheck_1078_; 
v_val_1066_ = lean_ctor_get(v_charInst_x3f_1065_, 0);
v_isSharedCheck_1078_ = !lean_is_exclusive(v_charInst_x3f_1065_);
if (v_isSharedCheck_1078_ == 0)
{
v___x_1068_ = v_charInst_x3f_1065_;
v_isShared_1069_ = v_isSharedCheck_1078_;
goto v_resetjp_1067_;
}
else
{
lean_inc(v_val_1066_);
lean_dec(v_charInst_x3f_1065_);
v___x_1068_ = lean_box(0);
v_isShared_1069_ = v_isSharedCheck_1078_;
goto v_resetjp_1067_;
}
v_resetjp_1067_:
{
lean_object* v_fst_1070_; lean_object* v_snd_1071_; lean_object* v___x_1072_; uint8_t v___x_1073_; 
v_fst_1070_ = lean_ctor_get(v_val_1066_, 0);
lean_inc(v_fst_1070_);
v_snd_1071_ = lean_ctor_get(v_val_1066_, 1);
lean_inc(v_snd_1071_);
lean_dec(v_val_1066_);
v___x_1072_ = lean_unsigned_to_nat(1u);
v___x_1073_ = lean_nat_dec_eq(v_snd_1071_, v___x_1072_);
lean_dec(v_snd_1071_);
if (v___x_1073_ == 0)
{
lean_dec(v_fst_1070_);
lean_del_object(v___x_1068_);
goto v___jp_1062_;
}
else
{
lean_object* v___x_1075_; 
if (v_isShared_1069_ == 0)
{
lean_ctor_set(v___x_1068_, 0, v_fst_1070_);
v___x_1075_ = v___x_1068_;
goto v_reusejp_1074_;
}
else
{
lean_object* v_reuseFailAlloc_1077_; 
v_reuseFailAlloc_1077_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1077_, 0, v_fst_1070_);
v___x_1075_ = v_reuseFailAlloc_1077_;
goto v_reusejp_1074_;
}
v_reusejp_1074_:
{
lean_object* v___x_1076_; 
v___x_1076_ = lean_apply_2(v_toPure_1060_, lean_box(0), v___x_1075_);
return v___x_1076_;
}
}
}
}
else
{
lean_dec(v_charInst_x3f_1065_);
goto v___jp_1062_;
}
v___jp_1062_:
{
lean_object* v___x_1063_; lean_object* v___x_1064_; 
v___x_1063_ = lean_box(0);
v___x_1064_ = lean_apply_2(v_toPure_1060_, lean_box(0), v___x_1063_);
return v___x_1064_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_charOneInst_x3f___redArg(lean_object* v_inst_1079_, lean_object* v_inst_1080_){
_start:
{
lean_object* v_toApplicative_1081_; lean_object* v_toBind_1082_; lean_object* v_getRing_1083_; lean_object* v_toPure_1084_; lean_object* v___f_1085_; lean_object* v___x_1086_; 
v_toApplicative_1081_ = lean_ctor_get(v_inst_1079_, 0);
lean_inc_ref(v_toApplicative_1081_);
v_toBind_1082_ = lean_ctor_get(v_inst_1079_, 1);
lean_inc(v_toBind_1082_);
lean_dec_ref(v_inst_1079_);
v_getRing_1083_ = lean_ctor_get(v_inst_1080_, 0);
lean_inc(v_getRing_1083_);
lean_dec_ref(v_inst_1080_);
v_toPure_1084_ = lean_ctor_get(v_toApplicative_1081_, 1);
lean_inc(v_toPure_1084_);
lean_dec_ref(v_toApplicative_1081_);
v___f_1085_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_charOneInst_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1085_, 0, v_toPure_1084_);
v___x_1086_ = lean_apply_4(v_toBind_1082_, lean_box(0), lean_box(0), v_getRing_1083_, v___f_1085_);
return v___x_1086_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_charOneInst_x3f(lean_object* v_m_1087_, lean_object* v_inst_1088_, lean_object* v_inst_1089_){
_start:
{
lean_object* v___x_1090_; 
v___x_1090_ = l_Lean_Meta_Grind_Arith_CommRing_charOneInst_x3f___redArg(v_inst_1088_, v_inst_1089_);
return v___x_1090_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisorsInst_x3f(lean_object* v_a_1091_, lean_object* v_a_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_, lean_object* v_a_1098_, lean_object* v_a_1099_, lean_object* v_a_1100_, lean_object* v_a_1101_){
_start:
{
lean_object* v___y_1103_; uint8_t v___y_1104_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_1091_, v_a_1092_, v_a_1093_, v_a_1094_, v_a_1095_, v_a_1096_, v_a_1097_, v_a_1098_, v_a_1099_, v_a_1100_, v_a_1101_);
v___y_1103_ = _res.v0;
v___y_1104_ = _res.v1;
}
if (v___y_1104_ == 0)
{
lean_object* v_noZeroDivInst_x3f_1105_; uint8_t v_tag_1106_; 
v_noZeroDivInst_x3f_1105_ = lean_ctor_get(v___y_1103_, 7);
lean_inc(v_noZeroDivInst_x3f_1105_);
lean_dec(v___y_1103_);
v_tag_1106_ = 0;
struct lean_results_1 _res = {v_noZeroDivInst_x3f_1105_, v_tag_1106_};
return _res;
}
else
{
uint8_t v_tag_1107_; 
v_tag_1107_ = 1;
struct lean_results_1 _res = {v___y_1103_, v_tag_1107_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisorsInst_x3f___boxed(lean_object* v_a_1108_, lean_object* v_a_1109_, lean_object* v_a_1110_, lean_object* v_a_1111_, lean_object* v_a_1112_, lean_object* v_a_1113_, lean_object* v_a_1114_, lean_object* v_a_1115_, lean_object* v_a_1116_, lean_object* v_a_1117_, lean_object* v_a_1118_, lean_object* v_a_1119_){
_start:
{
lean_object* v_res_1120_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisorsInst_x3f(v_a_1108_, v_a_1109_, v_a_1110_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_, v_a_1115_, v_a_1116_, v_a_1117_, v_a_1118_);
v_res_1120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1120_, 0, _res.v0);
}
lean_dec(v_a_1118_);
lean_dec_ref(v_a_1117_);
lean_dec(v_a_1116_);
lean_dec_ref(v_a_1115_);
lean_dec(v_a_1114_);
lean_dec_ref(v_a_1113_);
lean_dec(v_a_1112_);
lean_dec_ref(v_a_1111_);
lean_dec(v_a_1110_);
lean_dec(v_a_1109_);
lean_dec_ref(v_a_1108_);
return v_res_1120_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisors(lean_object* v_a_1121_, lean_object* v_a_1122_, lean_object* v_a_1123_, lean_object* v_a_1124_, lean_object* v_a_1125_, lean_object* v_a_1126_, lean_object* v_a_1127_, lean_object* v_a_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_){
_start:
{
lean_object* v___y_1133_; uint8_t v___y_1134_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_1121_, v_a_1122_, v_a_1123_, v_a_1124_, v_a_1125_, v_a_1126_, v_a_1127_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_);
v___y_1133_ = _res.v0;
v___y_1134_ = _res.v1;
}
if (v___y_1134_ == 0)
{
lean_object* v_noZeroDivInst_x3f_1135_; 
v_noZeroDivInst_x3f_1135_ = lean_ctor_get(v___y_1133_, 7);
lean_inc(v_noZeroDivInst_x3f_1135_);
lean_dec(v___y_1133_);
if (!lean_is_scalar(v_noZeroDivInst_x3f_1135_))
{
uint8_t v___x_1139_; uint8_t v_tag_1140_; lean_object* v___x_1141_; 
lean_dec_ref_known(v_noZeroDivInst_x3f_1135_, 1);
v___x_1139_ = 1;
v_tag_1140_ = 0;
v___x_1141_ = lean_box(v___x_1139_);
struct lean_results_1 _res = {v___x_1141_, v_tag_1140_};
return _res;
}
else
{
uint8_t v___x_1136_; uint8_t v_tag_1137_; lean_object* v___x_1138_; 
v___x_1136_ = 0;
v_tag_1137_ = 0;
v___x_1138_ = lean_box(v___x_1136_);
struct lean_results_1 _res = {v___x_1138_, v_tag_1137_};
return _res;
}
}
else
{
uint8_t v_tag_1142_; 
v_tag_1142_ = 1;
struct lean_results_1 _res = {v___y_1133_, v_tag_1142_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisors___boxed(lean_object* v_a_1143_, lean_object* v_a_1144_, lean_object* v_a_1145_, lean_object* v_a_1146_, lean_object* v_a_1147_, lean_object* v_a_1148_, lean_object* v_a_1149_, lean_object* v_a_1150_, lean_object* v_a_1151_, lean_object* v_a_1152_, lean_object* v_a_1153_, lean_object* v_a_1154_){
_start:
{
lean_object* v_res_1155_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisors(v_a_1143_, v_a_1144_, v_a_1145_, v_a_1146_, v_a_1147_, v_a_1148_, v_a_1149_, v_a_1150_, v_a_1151_, v_a_1152_, v_a_1153_);
v_res_1155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1155_, 0, _res.v0);
}
lean_dec(v_a_1153_);
lean_dec_ref(v_a_1152_);
lean_dec(v_a_1151_);
lean_dec_ref(v_a_1150_);
lean_dec(v_a_1149_);
lean_dec_ref(v_a_1148_);
lean_dec(v_a_1147_);
lean_dec_ref(v_a_1146_);
lean_dec(v_a_1145_);
lean_dec(v_a_1144_);
lean_dec_ref(v_a_1143_);
return v_res_1155_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_hasChar(lean_object* v_a_1156_, lean_object* v_a_1157_, lean_object* v_a_1158_, lean_object* v_a_1159_, lean_object* v_a_1160_, lean_object* v_a_1161_, lean_object* v_a_1162_, lean_object* v_a_1163_, lean_object* v_a_1164_, lean_object* v_a_1165_, lean_object* v_a_1166_){
_start:
{
lean_object* v___y_1168_; uint8_t v___y_1169_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_1156_, v_a_1157_, v_a_1158_, v_a_1159_, v_a_1160_, v_a_1161_, v_a_1162_, v_a_1163_, v_a_1164_, v_a_1165_, v_a_1166_);
v___y_1168_ = _res.v0;
v___y_1169_ = _res.v1;
}
if (v___y_1169_ == 0)
{
lean_object* v_toRing_1170_; lean_object* v_charInst_x3f_1171_; 
v_toRing_1170_ = lean_ctor_get(v___y_1168_, 0);
lean_inc_ref(v_toRing_1170_);
lean_dec(v___y_1168_);
v_charInst_x3f_1171_ = lean_ctor_get(v_toRing_1170_, 5);
lean_inc(v_charInst_x3f_1171_);
lean_dec_ref(v_toRing_1170_);
if (!lean_is_scalar(v_charInst_x3f_1171_))
{
uint8_t v___x_1175_; uint8_t v_tag_1176_; lean_object* v___x_1177_; 
lean_dec_ref_known(v_charInst_x3f_1171_, 1);
v___x_1175_ = 1;
v_tag_1176_ = 0;
v___x_1177_ = lean_box(v___x_1175_);
struct lean_results_1 _res = {v___x_1177_, v_tag_1176_};
return _res;
}
else
{
uint8_t v___x_1172_; uint8_t v_tag_1173_; lean_object* v___x_1174_; 
v___x_1172_ = 0;
v_tag_1173_ = 0;
v___x_1174_ = lean_box(v___x_1172_);
struct lean_results_1 _res = {v___x_1174_, v_tag_1173_};
return _res;
}
}
else
{
uint8_t v_tag_1178_; 
v_tag_1178_ = 1;
struct lean_results_1 _res = {v___y_1168_, v_tag_1178_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_hasChar___boxed(lean_object* v_a_1179_, lean_object* v_a_1180_, lean_object* v_a_1181_, lean_object* v_a_1182_, lean_object* v_a_1183_, lean_object* v_a_1184_, lean_object* v_a_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_){
_start:
{
lean_object* v_res_1191_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_hasChar(v_a_1179_, v_a_1180_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_, v_a_1185_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_);
v_res_1191_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1191_, 0, _res.v0);
}
lean_dec(v_a_1189_);
lean_dec_ref(v_a_1188_);
lean_dec(v_a_1187_);
lean_dec_ref(v_a_1186_);
lean_dec(v_a_1185_);
lean_dec_ref(v_a_1184_);
lean_dec(v_a_1183_);
lean_dec_ref(v_a_1182_);
lean_dec(v_a_1181_);
lean_dec(v_a_1180_);
lean_dec_ref(v_a_1179_);
return v_res_1191_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__1(void){
_start:
{
lean_object* v___x_1193_; lean_object* v___x_1194_; 
v___x_1193_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__0));
v___x_1194_ = l_Lean_stringToMessageData(v___x_1193_);
return v___x_1194_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getCharInst(lean_object* v_a_1195_, lean_object* v_a_1196_, lean_object* v_a_1197_, lean_object* v_a_1198_, lean_object* v_a_1199_, lean_object* v_a_1200_, lean_object* v_a_1201_, lean_object* v_a_1202_, lean_object* v_a_1203_, lean_object* v_a_1204_, lean_object* v_a_1205_){
_start:
{
lean_object* v___y_1207_; uint8_t v___y_1208_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_1195_, v_a_1196_, v_a_1197_, v_a_1198_, v_a_1199_, v_a_1200_, v_a_1201_, v_a_1202_, v_a_1203_, v_a_1204_, v_a_1205_);
v___y_1207_ = _res.v0;
v___y_1208_ = _res.v1;
}
if (v___y_1208_ == 0)
{
lean_object* v_toRing_1209_; lean_object* v_charInst_x3f_1210_; 
v_toRing_1209_ = lean_ctor_get(v___y_1207_, 0);
lean_inc_ref(v_toRing_1209_);
lean_dec(v___y_1207_);
v_charInst_x3f_1210_ = lean_ctor_get(v_toRing_1209_, 5);
lean_inc(v_charInst_x3f_1210_);
lean_dec_ref(v_toRing_1209_);
if (lean_obj_tag(v_charInst_x3f_1210_) == 1)
{
lean_object* v_val_1211_; uint8_t v_tag_1212_; 
v_val_1211_ = lean_ctor_get(v_charInst_x3f_1210_, 0);
lean_inc(v_val_1211_);
lean_dec_ref_known(v_charInst_x3f_1210_, 1);
v_tag_1212_ = 0;
struct lean_results_1 _res = {v_val_1211_, v_tag_1212_};
return _res;
}
else
{
lean_object* v___x_1213_; 
lean_dec(v_charInst_x3f_1210_);
v___x_1213_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0___redArg(v___x_1213_, v_a_1202_, v_a_1203_, v_a_1204_, v_a_1205_);
}
}
else
{
uint8_t v_tag_1216_; 
v_tag_1216_ = 1;
struct lean_results_1 _res = {v___y_1207_, v_tag_1216_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getCharInst___boxed(lean_object* v_a_1217_, lean_object* v_a_1218_, lean_object* v_a_1219_, lean_object* v_a_1220_, lean_object* v_a_1221_, lean_object* v_a_1222_, lean_object* v_a_1223_, lean_object* v_a_1224_, lean_object* v_a_1225_, lean_object* v_a_1226_, lean_object* v_a_1227_, lean_object* v_a_1228_){
_start:
{
lean_object* v_res_1229_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_getCharInst(v_a_1217_, v_a_1218_, v_a_1219_, v_a_1220_, v_a_1221_, v_a_1222_, v_a_1223_, v_a_1224_, v_a_1225_, v_a_1226_, v_a_1227_);
v_res_1229_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1229_, 0, _res.v0);
}
lean_dec(v_a_1227_);
lean_dec_ref(v_a_1226_);
lean_dec(v_a_1225_);
lean_dec_ref(v_a_1224_);
lean_dec(v_a_1223_);
lean_dec_ref(v_a_1222_);
lean_dec(v_a_1221_);
lean_dec_ref(v_a_1220_);
lean_dec(v_a_1219_);
lean_dec(v_a_1218_);
lean_dec_ref(v_a_1217_);
return v_res_1229_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_isField(lean_object* v_a_1230_, lean_object* v_a_1231_, lean_object* v_a_1232_, lean_object* v_a_1233_, lean_object* v_a_1234_, lean_object* v_a_1235_, lean_object* v_a_1236_, lean_object* v_a_1237_, lean_object* v_a_1238_, lean_object* v_a_1239_, lean_object* v_a_1240_){
_start:
{
lean_object* v___y_1242_; uint8_t v___y_1243_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_1230_, v_a_1231_, v_a_1232_, v_a_1233_, v_a_1234_, v_a_1235_, v_a_1236_, v_a_1237_, v_a_1238_, v_a_1239_, v_a_1240_);
v___y_1242_ = _res.v0;
v___y_1243_ = _res.v1;
}
if (v___y_1243_ == 0)
{
lean_object* v_fieldInst_x3f_1244_; 
v_fieldInst_x3f_1244_ = lean_ctor_get(v___y_1242_, 8);
lean_inc(v_fieldInst_x3f_1244_);
lean_dec(v___y_1242_);
if (!lean_is_scalar(v_fieldInst_x3f_1244_))
{
uint8_t v___x_1248_; uint8_t v_tag_1249_; lean_object* v___x_1250_; 
lean_dec_ref_known(v_fieldInst_x3f_1244_, 1);
v___x_1248_ = 1;
v_tag_1249_ = 0;
v___x_1250_ = lean_box(v___x_1248_);
struct lean_results_1 _res = {v___x_1250_, v_tag_1249_};
return _res;
}
else
{
uint8_t v___x_1245_; uint8_t v_tag_1246_; lean_object* v___x_1247_; 
v___x_1245_ = 0;
v_tag_1246_ = 0;
v___x_1247_ = lean_box(v___x_1245_);
struct lean_results_1 _res = {v___x_1247_, v_tag_1246_};
return _res;
}
}
else
{
uint8_t v_tag_1251_; 
v_tag_1251_ = 1;
struct lean_results_1 _res = {v___y_1242_, v_tag_1251_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isField___boxed(lean_object* v_a_1252_, lean_object* v_a_1253_, lean_object* v_a_1254_, lean_object* v_a_1255_, lean_object* v_a_1256_, lean_object* v_a_1257_, lean_object* v_a_1258_, lean_object* v_a_1259_, lean_object* v_a_1260_, lean_object* v_a_1261_, lean_object* v_a_1262_, lean_object* v_a_1263_){
_start:
{
lean_object* v_res_1264_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_isField(v_a_1252_, v_a_1253_, v_a_1254_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_, v_a_1259_, v_a_1260_, v_a_1261_, v_a_1262_);
v_res_1264_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1264_, 0, _res.v0);
}
lean_dec(v_a_1262_);
lean_dec_ref(v_a_1261_);
lean_dec(v_a_1260_);
lean_dec_ref(v_a_1259_);
lean_dec(v_a_1258_);
lean_dec_ref(v_a_1257_);
lean_dec(v_a_1256_);
lean_dec_ref(v_a_1255_);
lean_dec(v_a_1254_);
lean_dec(v_a_1253_);
lean_dec_ref(v_a_1252_);
return v_res_1264_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty___redArg(lean_object* v_a_1265_, lean_object* v_a_1266_, lean_object* v_a_1267_){
_start:
{
lean_object* v___y_1269_; uint8_t v___y_1270_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v_a_1265_, v_a_1266_, v_a_1267_);
v___y_1269_ = _res.v0;
v___y_1270_ = _res.v1;
}
if (v___y_1270_ == 0)
{
lean_object* v_queue_1271_; 
v_queue_1271_ = lean_ctor_get(v___y_1269_, 4);
lean_inc(v_queue_1271_);
lean_dec(v___y_1269_);
if (!lean_is_scalar(v_queue_1271_))
{
uint8_t v___x_1272_; uint8_t v_tag_1273_; lean_object* v___x_1274_; 
lean_dec_ref_known(v_queue_1271_, 5);
v___x_1272_ = 0;
v_tag_1273_ = 0;
v___x_1274_ = lean_box(v___x_1272_);
struct lean_results_1 _res = {v___x_1274_, v_tag_1273_};
return _res;
}
else
{
uint8_t v___x_1275_; uint8_t v_tag_1276_; lean_object* v___x_1277_; 
v___x_1275_ = 1;
v_tag_1276_ = 0;
v___x_1277_ = lean_box(v___x_1275_);
struct lean_results_1 _res = {v___x_1277_, v_tag_1276_};
return _res;
}
}
else
{
uint8_t v_tag_1278_; 
v_tag_1278_ = 1;
struct lean_results_1 _res = {v___y_1269_, v_tag_1278_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty___redArg___boxed(lean_object* v_a_1279_, lean_object* v_a_1280_, lean_object* v_a_1281_, lean_object* v_a_1282_){
_start:
{
lean_object* v_res_1283_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty___redArg(v_a_1279_, v_a_1280_, v_a_1281_);
v_res_1283_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1283_, 0, _res.v0);
}
lean_dec_ref(v_a_1281_);
lean_dec(v_a_1280_);
lean_dec_ref(v_a_1279_);
return v_res_1283_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty(lean_object* v_a_1284_, lean_object* v_a_1285_, lean_object* v_a_1286_, lean_object* v_a_1287_, lean_object* v_a_1288_, lean_object* v_a_1289_, lean_object* v_a_1290_, lean_object* v_a_1291_, lean_object* v_a_1292_, lean_object* v_a_1293_, lean_object* v_a_1294_){
_start:
{
return l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty___redArg(v_a_1284_, v_a_1285_, v_a_1293_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty___boxed(lean_object* v_a_1298_, lean_object* v_a_1299_, lean_object* v_a_1300_, lean_object* v_a_1301_, lean_object* v_a_1302_, lean_object* v_a_1303_, lean_object* v_a_1304_, lean_object* v_a_1305_, lean_object* v_a_1306_, lean_object* v_a_1307_, lean_object* v_a_1308_, lean_object* v_a_1309_){
_start:
{
lean_object* v_res_1310_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty(v_a_1298_, v_a_1299_, v_a_1300_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_, v_a_1307_, v_a_1308_);
v_res_1310_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1310_, 0, _res.v0);
}
lean_dec(v_a_1308_);
lean_dec_ref(v_a_1307_);
lean_dec(v_a_1306_);
lean_dec_ref(v_a_1305_);
lean_dec(v_a_1304_);
lean_dec_ref(v_a_1303_);
lean_dec(v_a_1302_);
lean_dec_ref(v_a_1301_);
lean_dec(v_a_1300_);
lean_dec(v_a_1299_);
lean_dec_ref(v_a_1298_);
return v_res_1310_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg(lean_object* v_k_1311_, lean_object* v_t_1312_){
_start:
{
if (!lean_is_scalar(v_t_1312_))
{
lean_object* v_k_1313_; lean_object* v_v_1314_; lean_object* v_l_1315_; lean_object* v_r_1316_; lean_object* v___x_1318_; uint8_t v_isShared_1319_; uint8_t v_isSharedCheck_1943_; 
v_k_1313_ = lean_ctor_get(v_t_1312_, 1);
v_v_1314_ = lean_ctor_get(v_t_1312_, 2);
v_l_1315_ = lean_ctor_get(v_t_1312_, 3);
v_r_1316_ = lean_ctor_get(v_t_1312_, 4);
v_isSharedCheck_1943_ = !lean_is_exclusive(v_t_1312_);
if (v_isSharedCheck_1943_ == 0)
{
lean_object* v_unused_1944_; 
v_unused_1944_ = lean_ctor_get(v_t_1312_, 0);
lean_dec(v_unused_1944_);
v___x_1318_ = v_t_1312_;
v_isShared_1319_ = v_isSharedCheck_1943_;
goto v_resetjp_1317_;
}
else
{
lean_inc(v_r_1316_);
lean_inc(v_l_1315_);
lean_inc(v_v_1314_);
lean_inc(v_k_1313_);
lean_dec(v_t_1312_);
v___x_1318_ = lean_box(0);
v_isShared_1319_ = v_isSharedCheck_1943_;
goto v_resetjp_1317_;
}
v_resetjp_1317_:
{
uint8_t v___x_1320_; 
v___x_1320_ = l_Lean_Meta_Grind_Arith_CommRing_EqCnstr_compare(v_k_1311_, v_k_1313_);
switch(v___x_1320_)
{
case 0:
{
lean_object* v_impl_1321_; lean_object* v___x_1322_; 
v_impl_1321_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg(v_k_1311_, v_l_1315_);
v___x_1322_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_1321_))
{
if (!lean_is_scalar(v_r_1316_))
{
lean_object* v_size_1323_; lean_object* v_size_1324_; lean_object* v_k_1325_; lean_object* v_v_1326_; lean_object* v_l_1327_; lean_object* v_r_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; uint8_t v___x_1331_; 
v_size_1323_ = lean_ctor_get(v_impl_1321_, 0);
v_size_1324_ = lean_ctor_get(v_r_1316_, 0);
v_k_1325_ = lean_ctor_get(v_r_1316_, 1);
v_v_1326_ = lean_ctor_get(v_r_1316_, 2);
v_l_1327_ = lean_ctor_get(v_r_1316_, 3);
lean_inc(v_l_1327_);
v_r_1328_ = lean_ctor_get(v_r_1316_, 4);
v___x_1329_ = lean_unsigned_to_nat(3u);
v___x_1330_ = lean_nat_mul(v___x_1329_, v_size_1323_);
v___x_1331_ = lean_nat_dec_lt(v___x_1330_, v_size_1324_);
lean_dec(v___x_1330_);
if (v___x_1331_ == 0)
{
lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1335_; 
lean_dec(v_l_1327_);
v___x_1332_ = lean_nat_add(v___x_1322_, v_size_1323_);
v___x_1333_ = lean_nat_add(v___x_1332_, v_size_1324_);
lean_dec(v___x_1332_);
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 3, v_impl_1321_);
lean_ctor_set(v___x_1318_, 0, v___x_1333_);
v___x_1335_ = v___x_1318_;
goto v_reusejp_1334_;
}
else
{
lean_object* v_reuseFailAlloc_1336_; 
v_reuseFailAlloc_1336_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1336_, 0, v___x_1333_);
lean_ctor_set(v_reuseFailAlloc_1336_, 1, v_k_1313_);
lean_ctor_set(v_reuseFailAlloc_1336_, 2, v_v_1314_);
lean_ctor_set(v_reuseFailAlloc_1336_, 3, v_impl_1321_);
lean_ctor_set(v_reuseFailAlloc_1336_, 4, v_r_1316_);
v___x_1335_ = v_reuseFailAlloc_1336_;
goto v_reusejp_1334_;
}
v_reusejp_1334_:
{
return v___x_1335_;
}
}
else
{
lean_object* v___x_1338_; uint8_t v_isShared_1339_; uint8_t v_isSharedCheck_1391_; 
lean_inc(v_r_1328_);
lean_inc(v_v_1326_);
lean_inc(v_k_1325_);
lean_inc(v_size_1324_);
v_isSharedCheck_1391_ = !lean_is_exclusive(v_r_1316_);
if (v_isSharedCheck_1391_ == 0)
{
lean_object* v_unused_1392_; lean_object* v_unused_1393_; lean_object* v_unused_1394_; lean_object* v_unused_1395_; lean_object* v_unused_1396_; 
v_unused_1392_ = lean_ctor_get(v_r_1316_, 4);
lean_dec(v_unused_1392_);
v_unused_1393_ = lean_ctor_get(v_r_1316_, 3);
lean_dec(v_unused_1393_);
v_unused_1394_ = lean_ctor_get(v_r_1316_, 2);
lean_dec(v_unused_1394_);
v_unused_1395_ = lean_ctor_get(v_r_1316_, 1);
lean_dec(v_unused_1395_);
v_unused_1396_ = lean_ctor_get(v_r_1316_, 0);
lean_dec(v_unused_1396_);
v___x_1338_ = v_r_1316_;
v_isShared_1339_ = v_isSharedCheck_1391_;
goto v_resetjp_1337_;
}
else
{
lean_dec(v_r_1316_);
v___x_1338_ = lean_box(0);
v_isShared_1339_ = v_isSharedCheck_1391_;
goto v_resetjp_1337_;
}
v_resetjp_1337_:
{
lean_object* v_size_1340_; lean_object* v_k_1341_; lean_object* v_v_1342_; lean_object* v_l_1343_; lean_object* v_r_1344_; lean_object* v_size_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; uint8_t v___x_1348_; 
v_size_1340_ = lean_ctor_get(v_l_1327_, 0);
v_k_1341_ = lean_ctor_get(v_l_1327_, 1);
v_v_1342_ = lean_ctor_get(v_l_1327_, 2);
v_l_1343_ = lean_ctor_get(v_l_1327_, 3);
v_r_1344_ = lean_ctor_get(v_l_1327_, 4);
v_size_1345_ = lean_ctor_get(v_r_1328_, 0);
v___x_1346_ = lean_unsigned_to_nat(2u);
v___x_1347_ = lean_nat_mul(v___x_1346_, v_size_1345_);
v___x_1348_ = lean_nat_dec_lt(v_size_1340_, v___x_1347_);
lean_dec(v___x_1347_);
if (v___x_1348_ == 0)
{
lean_object* v___x_1350_; uint8_t v_isShared_1351_; uint8_t v_isSharedCheck_1376_; 
lean_inc(v_r_1344_);
lean_inc(v_l_1343_);
lean_inc(v_v_1342_);
lean_inc(v_k_1341_);
v_isSharedCheck_1376_ = !lean_is_exclusive(v_l_1327_);
if (v_isSharedCheck_1376_ == 0)
{
lean_object* v_unused_1377_; lean_object* v_unused_1378_; lean_object* v_unused_1379_; lean_object* v_unused_1380_; lean_object* v_unused_1381_; 
v_unused_1377_ = lean_ctor_get(v_l_1327_, 4);
lean_dec(v_unused_1377_);
v_unused_1378_ = lean_ctor_get(v_l_1327_, 3);
lean_dec(v_unused_1378_);
v_unused_1379_ = lean_ctor_get(v_l_1327_, 2);
lean_dec(v_unused_1379_);
v_unused_1380_ = lean_ctor_get(v_l_1327_, 1);
lean_dec(v_unused_1380_);
v_unused_1381_ = lean_ctor_get(v_l_1327_, 0);
lean_dec(v_unused_1381_);
v___x_1350_ = v_l_1327_;
v_isShared_1351_ = v_isSharedCheck_1376_;
goto v_resetjp_1349_;
}
else
{
lean_dec(v_l_1327_);
v___x_1350_ = lean_box(0);
v_isShared_1351_ = v_isSharedCheck_1376_;
goto v_resetjp_1349_;
}
v_resetjp_1349_:
{
lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___y_1355_; lean_object* v___y_1356_; lean_object* v___y_1357_; lean_object* v___y_1366_; 
v___x_1352_ = lean_nat_add(v___x_1322_, v_size_1323_);
v___x_1353_ = lean_nat_add(v___x_1352_, v_size_1324_);
lean_dec(v_size_1324_);
if (!lean_is_scalar(v_l_1343_))
{
lean_object* v_size_1374_; 
v_size_1374_ = lean_ctor_get(v_l_1343_, 0);
lean_inc(v_size_1374_);
v___y_1366_ = v_size_1374_;
goto v___jp_1365_;
}
else
{
lean_object* v___x_1375_; 
v___x_1375_ = lean_unsigned_to_nat(0u);
v___y_1366_ = v___x_1375_;
goto v___jp_1365_;
}
v___jp_1354_:
{
lean_object* v___x_1358_; lean_object* v___x_1360_; 
v___x_1358_ = lean_nat_add(v___y_1356_, v___y_1357_);
lean_dec(v___y_1357_);
lean_dec(v___y_1356_);
if (v_isShared_1351_ == 0)
{
lean_ctor_set(v___x_1350_, 4, v_r_1328_);
lean_ctor_set(v___x_1350_, 3, v_r_1344_);
lean_ctor_set(v___x_1350_, 2, v_v_1326_);
lean_ctor_set(v___x_1350_, 1, v_k_1325_);
lean_ctor_set(v___x_1350_, 0, v___x_1358_);
v___x_1360_ = v___x_1350_;
goto v_reusejp_1359_;
}
else
{
lean_object* v_reuseFailAlloc_1364_; 
v_reuseFailAlloc_1364_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1364_, 0, v___x_1358_);
lean_ctor_set(v_reuseFailAlloc_1364_, 1, v_k_1325_);
lean_ctor_set(v_reuseFailAlloc_1364_, 2, v_v_1326_);
lean_ctor_set(v_reuseFailAlloc_1364_, 3, v_r_1344_);
lean_ctor_set(v_reuseFailAlloc_1364_, 4, v_r_1328_);
v___x_1360_ = v_reuseFailAlloc_1364_;
goto v_reusejp_1359_;
}
v_reusejp_1359_:
{
lean_object* v___x_1362_; 
if (v_isShared_1339_ == 0)
{
lean_ctor_set(v___x_1338_, 4, v___x_1360_);
lean_ctor_set(v___x_1338_, 3, v___y_1355_);
lean_ctor_set(v___x_1338_, 2, v_v_1342_);
lean_ctor_set(v___x_1338_, 1, v_k_1341_);
lean_ctor_set(v___x_1338_, 0, v___x_1353_);
v___x_1362_ = v___x_1338_;
goto v_reusejp_1361_;
}
else
{
lean_object* v_reuseFailAlloc_1363_; 
v_reuseFailAlloc_1363_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1363_, 0, v___x_1353_);
lean_ctor_set(v_reuseFailAlloc_1363_, 1, v_k_1341_);
lean_ctor_set(v_reuseFailAlloc_1363_, 2, v_v_1342_);
lean_ctor_set(v_reuseFailAlloc_1363_, 3, v___y_1355_);
lean_ctor_set(v_reuseFailAlloc_1363_, 4, v___x_1360_);
v___x_1362_ = v_reuseFailAlloc_1363_;
goto v_reusejp_1361_;
}
v_reusejp_1361_:
{
return v___x_1362_;
}
}
}
v___jp_1365_:
{
lean_object* v___x_1367_; lean_object* v___x_1369_; 
v___x_1367_ = lean_nat_add(v___x_1352_, v___y_1366_);
lean_dec(v___y_1366_);
lean_dec(v___x_1352_);
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 4, v_l_1343_);
lean_ctor_set(v___x_1318_, 3, v_impl_1321_);
lean_ctor_set(v___x_1318_, 0, v___x_1367_);
v___x_1369_ = v___x_1318_;
goto v_reusejp_1368_;
}
else
{
lean_object* v_reuseFailAlloc_1373_; 
v_reuseFailAlloc_1373_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1373_, 0, v___x_1367_);
lean_ctor_set(v_reuseFailAlloc_1373_, 1, v_k_1313_);
lean_ctor_set(v_reuseFailAlloc_1373_, 2, v_v_1314_);
lean_ctor_set(v_reuseFailAlloc_1373_, 3, v_impl_1321_);
lean_ctor_set(v_reuseFailAlloc_1373_, 4, v_l_1343_);
v___x_1369_ = v_reuseFailAlloc_1373_;
goto v_reusejp_1368_;
}
v_reusejp_1368_:
{
lean_object* v___x_1370_; 
v___x_1370_ = lean_nat_add(v___x_1322_, v_size_1345_);
if (!lean_is_scalar(v_r_1344_))
{
lean_object* v_size_1371_; 
v_size_1371_ = lean_ctor_get(v_r_1344_, 0);
lean_inc(v_size_1371_);
v___y_1355_ = v___x_1369_;
v___y_1356_ = v___x_1370_;
v___y_1357_ = v_size_1371_;
goto v___jp_1354_;
}
else
{
lean_object* v___x_1372_; 
v___x_1372_ = lean_unsigned_to_nat(0u);
v___y_1355_ = v___x_1369_;
v___y_1356_ = v___x_1370_;
v___y_1357_ = v___x_1372_;
goto v___jp_1354_;
}
}
}
}
}
else
{
lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1386_; 
v___x_1382_ = lean_nat_add(v___x_1322_, v_size_1323_);
v___x_1383_ = lean_nat_add(v___x_1382_, v_size_1324_);
lean_dec(v_size_1324_);
v___x_1384_ = lean_nat_add(v___x_1382_, v_size_1340_);
lean_dec(v___x_1382_);
if (v_isShared_1339_ == 0)
{
lean_ctor_set(v___x_1338_, 4, v_l_1327_);
lean_ctor_set(v___x_1338_, 3, v_impl_1321_);
lean_ctor_set(v___x_1338_, 2, v_v_1314_);
lean_ctor_set(v___x_1338_, 1, v_k_1313_);
lean_ctor_set(v___x_1338_, 0, v___x_1384_);
v___x_1386_ = v___x_1338_;
goto v_reusejp_1385_;
}
else
{
lean_object* v_reuseFailAlloc_1390_; 
v_reuseFailAlloc_1390_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1390_, 0, v___x_1384_);
lean_ctor_set(v_reuseFailAlloc_1390_, 1, v_k_1313_);
lean_ctor_set(v_reuseFailAlloc_1390_, 2, v_v_1314_);
lean_ctor_set(v_reuseFailAlloc_1390_, 3, v_impl_1321_);
lean_ctor_set(v_reuseFailAlloc_1390_, 4, v_l_1327_);
v___x_1386_ = v_reuseFailAlloc_1390_;
goto v_reusejp_1385_;
}
v_reusejp_1385_:
{
lean_object* v___x_1388_; 
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 4, v_r_1328_);
lean_ctor_set(v___x_1318_, 3, v___x_1386_);
lean_ctor_set(v___x_1318_, 2, v_v_1326_);
lean_ctor_set(v___x_1318_, 1, v_k_1325_);
lean_ctor_set(v___x_1318_, 0, v___x_1383_);
v___x_1388_ = v___x_1318_;
goto v_reusejp_1387_;
}
else
{
lean_object* v_reuseFailAlloc_1389_; 
v_reuseFailAlloc_1389_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1389_, 0, v___x_1383_);
lean_ctor_set(v_reuseFailAlloc_1389_, 1, v_k_1325_);
lean_ctor_set(v_reuseFailAlloc_1389_, 2, v_v_1326_);
lean_ctor_set(v_reuseFailAlloc_1389_, 3, v___x_1386_);
lean_ctor_set(v_reuseFailAlloc_1389_, 4, v_r_1328_);
v___x_1388_ = v_reuseFailAlloc_1389_;
goto v_reusejp_1387_;
}
v_reusejp_1387_:
{
return v___x_1388_;
}
}
}
}
}
}
else
{
lean_object* v_size_1397_; lean_object* v___x_1398_; lean_object* v___x_1400_; 
v_size_1397_ = lean_ctor_get(v_impl_1321_, 0);
v___x_1398_ = lean_nat_add(v___x_1322_, v_size_1397_);
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 3, v_impl_1321_);
lean_ctor_set(v___x_1318_, 0, v___x_1398_);
v___x_1400_ = v___x_1318_;
goto v_reusejp_1399_;
}
else
{
lean_object* v_reuseFailAlloc_1401_; 
v_reuseFailAlloc_1401_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1401_, 0, v___x_1398_);
lean_ctor_set(v_reuseFailAlloc_1401_, 1, v_k_1313_);
lean_ctor_set(v_reuseFailAlloc_1401_, 2, v_v_1314_);
lean_ctor_set(v_reuseFailAlloc_1401_, 3, v_impl_1321_);
lean_ctor_set(v_reuseFailAlloc_1401_, 4, v_r_1316_);
v___x_1400_ = v_reuseFailAlloc_1401_;
goto v_reusejp_1399_;
}
v_reusejp_1399_:
{
return v___x_1400_;
}
}
}
else
{
if (!lean_is_scalar(v_r_1316_))
{
lean_object* v_l_1402_; 
v_l_1402_ = lean_ctor_get(v_r_1316_, 3);
lean_inc(v_l_1402_);
if (!lean_is_scalar(v_l_1402_))
{
lean_object* v_r_1403_; 
v_r_1403_ = lean_ctor_get(v_r_1316_, 4);
lean_inc(v_r_1403_);
if (!lean_is_scalar(v_r_1403_))
{
lean_object* v_size_1404_; lean_object* v_k_1405_; lean_object* v_v_1406_; lean_object* v___x_1408_; uint8_t v_isShared_1409_; uint8_t v_isSharedCheck_1419_; 
v_size_1404_ = lean_ctor_get(v_r_1316_, 0);
v_k_1405_ = lean_ctor_get(v_r_1316_, 1);
v_v_1406_ = lean_ctor_get(v_r_1316_, 2);
v_isSharedCheck_1419_ = !lean_is_exclusive(v_r_1316_);
if (v_isSharedCheck_1419_ == 0)
{
lean_object* v_unused_1420_; lean_object* v_unused_1421_; 
v_unused_1420_ = lean_ctor_get(v_r_1316_, 4);
lean_dec(v_unused_1420_);
v_unused_1421_ = lean_ctor_get(v_r_1316_, 3);
lean_dec(v_unused_1421_);
v___x_1408_ = v_r_1316_;
v_isShared_1409_ = v_isSharedCheck_1419_;
goto v_resetjp_1407_;
}
else
{
lean_inc(v_v_1406_);
lean_inc(v_k_1405_);
lean_inc(v_size_1404_);
lean_dec(v_r_1316_);
v___x_1408_ = lean_box(0);
v_isShared_1409_ = v_isSharedCheck_1419_;
goto v_resetjp_1407_;
}
v_resetjp_1407_:
{
lean_object* v_size_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1414_; 
v_size_1410_ = lean_ctor_get(v_l_1402_, 0);
v___x_1411_ = lean_nat_add(v___x_1322_, v_size_1404_);
lean_dec(v_size_1404_);
v___x_1412_ = lean_nat_add(v___x_1322_, v_size_1410_);
if (v_isShared_1409_ == 0)
{
lean_ctor_set(v___x_1408_, 4, v_l_1402_);
lean_ctor_set(v___x_1408_, 3, v_impl_1321_);
lean_ctor_set(v___x_1408_, 2, v_v_1314_);
lean_ctor_set(v___x_1408_, 1, v_k_1313_);
lean_ctor_set(v___x_1408_, 0, v___x_1412_);
v___x_1414_ = v___x_1408_;
goto v_reusejp_1413_;
}
else
{
lean_object* v_reuseFailAlloc_1418_; 
v_reuseFailAlloc_1418_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1418_, 0, v___x_1412_);
lean_ctor_set(v_reuseFailAlloc_1418_, 1, v_k_1313_);
lean_ctor_set(v_reuseFailAlloc_1418_, 2, v_v_1314_);
lean_ctor_set(v_reuseFailAlloc_1418_, 3, v_impl_1321_);
lean_ctor_set(v_reuseFailAlloc_1418_, 4, v_l_1402_);
v___x_1414_ = v_reuseFailAlloc_1418_;
goto v_reusejp_1413_;
}
v_reusejp_1413_:
{
lean_object* v___x_1416_; 
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 4, v_r_1403_);
lean_ctor_set(v___x_1318_, 3, v___x_1414_);
lean_ctor_set(v___x_1318_, 2, v_v_1406_);
lean_ctor_set(v___x_1318_, 1, v_k_1405_);
lean_ctor_set(v___x_1318_, 0, v___x_1411_);
v___x_1416_ = v___x_1318_;
goto v_reusejp_1415_;
}
else
{
lean_object* v_reuseFailAlloc_1417_; 
v_reuseFailAlloc_1417_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1417_, 0, v___x_1411_);
lean_ctor_set(v_reuseFailAlloc_1417_, 1, v_k_1405_);
lean_ctor_set(v_reuseFailAlloc_1417_, 2, v_v_1406_);
lean_ctor_set(v_reuseFailAlloc_1417_, 3, v___x_1414_);
lean_ctor_set(v_reuseFailAlloc_1417_, 4, v_r_1403_);
v___x_1416_ = v_reuseFailAlloc_1417_;
goto v_reusejp_1415_;
}
v_reusejp_1415_:
{
return v___x_1416_;
}
}
}
}
else
{
lean_object* v_k_1422_; lean_object* v_v_1423_; lean_object* v___x_1425_; uint8_t v_isShared_1426_; uint8_t v_isSharedCheck_1446_; 
v_k_1422_ = lean_ctor_get(v_r_1316_, 1);
v_v_1423_ = lean_ctor_get(v_r_1316_, 2);
v_isSharedCheck_1446_ = !lean_is_exclusive(v_r_1316_);
if (v_isSharedCheck_1446_ == 0)
{
lean_object* v_unused_1447_; lean_object* v_unused_1448_; lean_object* v_unused_1449_; 
v_unused_1447_ = lean_ctor_get(v_r_1316_, 4);
lean_dec(v_unused_1447_);
v_unused_1448_ = lean_ctor_get(v_r_1316_, 3);
lean_dec(v_unused_1448_);
v_unused_1449_ = lean_ctor_get(v_r_1316_, 0);
lean_dec(v_unused_1449_);
v___x_1425_ = v_r_1316_;
v_isShared_1426_ = v_isSharedCheck_1446_;
goto v_resetjp_1424_;
}
else
{
lean_inc(v_v_1423_);
lean_inc(v_k_1422_);
lean_dec(v_r_1316_);
v___x_1425_ = lean_box(0);
v_isShared_1426_ = v_isSharedCheck_1446_;
goto v_resetjp_1424_;
}
v_resetjp_1424_:
{
lean_object* v_k_1427_; lean_object* v_v_1428_; lean_object* v___x_1430_; uint8_t v_isShared_1431_; uint8_t v_isSharedCheck_1442_; 
v_k_1427_ = lean_ctor_get(v_l_1402_, 1);
v_v_1428_ = lean_ctor_get(v_l_1402_, 2);
v_isSharedCheck_1442_ = !lean_is_exclusive(v_l_1402_);
if (v_isSharedCheck_1442_ == 0)
{
lean_object* v_unused_1443_; lean_object* v_unused_1444_; lean_object* v_unused_1445_; 
v_unused_1443_ = lean_ctor_get(v_l_1402_, 4);
lean_dec(v_unused_1443_);
v_unused_1444_ = lean_ctor_get(v_l_1402_, 3);
lean_dec(v_unused_1444_);
v_unused_1445_ = lean_ctor_get(v_l_1402_, 0);
lean_dec(v_unused_1445_);
v___x_1430_ = v_l_1402_;
v_isShared_1431_ = v_isSharedCheck_1442_;
goto v_resetjp_1429_;
}
else
{
lean_inc(v_v_1428_);
lean_inc(v_k_1427_);
lean_dec(v_l_1402_);
v___x_1430_ = lean_box(0);
v_isShared_1431_ = v_isSharedCheck_1442_;
goto v_resetjp_1429_;
}
v_resetjp_1429_:
{
lean_object* v___x_1432_; lean_object* v___x_1434_; 
v___x_1432_ = lean_unsigned_to_nat(3u);
if (v_isShared_1431_ == 0)
{
lean_ctor_set(v___x_1430_, 4, v_r_1403_);
lean_ctor_set(v___x_1430_, 3, v_r_1403_);
lean_ctor_set(v___x_1430_, 2, v_v_1314_);
lean_ctor_set(v___x_1430_, 1, v_k_1313_);
lean_ctor_set(v___x_1430_, 0, v___x_1322_);
v___x_1434_ = v___x_1430_;
goto v_reusejp_1433_;
}
else
{
lean_object* v_reuseFailAlloc_1441_; 
v_reuseFailAlloc_1441_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1441_, 0, v___x_1322_);
lean_ctor_set(v_reuseFailAlloc_1441_, 1, v_k_1313_);
lean_ctor_set(v_reuseFailAlloc_1441_, 2, v_v_1314_);
lean_ctor_set(v_reuseFailAlloc_1441_, 3, v_r_1403_);
lean_ctor_set(v_reuseFailAlloc_1441_, 4, v_r_1403_);
v___x_1434_ = v_reuseFailAlloc_1441_;
goto v_reusejp_1433_;
}
v_reusejp_1433_:
{
lean_object* v___x_1436_; 
if (v_isShared_1426_ == 0)
{
lean_ctor_set(v___x_1425_, 3, v_r_1403_);
lean_ctor_set(v___x_1425_, 0, v___x_1322_);
v___x_1436_ = v___x_1425_;
goto v_reusejp_1435_;
}
else
{
lean_object* v_reuseFailAlloc_1440_; 
v_reuseFailAlloc_1440_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1440_, 0, v___x_1322_);
lean_ctor_set(v_reuseFailAlloc_1440_, 1, v_k_1422_);
lean_ctor_set(v_reuseFailAlloc_1440_, 2, v_v_1423_);
lean_ctor_set(v_reuseFailAlloc_1440_, 3, v_r_1403_);
lean_ctor_set(v_reuseFailAlloc_1440_, 4, v_r_1403_);
v___x_1436_ = v_reuseFailAlloc_1440_;
goto v_reusejp_1435_;
}
v_reusejp_1435_:
{
lean_object* v___x_1438_; 
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 4, v___x_1436_);
lean_ctor_set(v___x_1318_, 3, v___x_1434_);
lean_ctor_set(v___x_1318_, 2, v_v_1428_);
lean_ctor_set(v___x_1318_, 1, v_k_1427_);
lean_ctor_set(v___x_1318_, 0, v___x_1432_);
v___x_1438_ = v___x_1318_;
goto v_reusejp_1437_;
}
else
{
lean_object* v_reuseFailAlloc_1439_; 
v_reuseFailAlloc_1439_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1439_, 0, v___x_1432_);
lean_ctor_set(v_reuseFailAlloc_1439_, 1, v_k_1427_);
lean_ctor_set(v_reuseFailAlloc_1439_, 2, v_v_1428_);
lean_ctor_set(v_reuseFailAlloc_1439_, 3, v___x_1434_);
lean_ctor_set(v_reuseFailAlloc_1439_, 4, v___x_1436_);
v___x_1438_ = v_reuseFailAlloc_1439_;
goto v_reusejp_1437_;
}
v_reusejp_1437_:
{
return v___x_1438_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_1450_; 
v_r_1450_ = lean_ctor_get(v_r_1316_, 4);
lean_inc(v_r_1450_);
if (!lean_is_scalar(v_r_1450_))
{
lean_object* v_k_1451_; lean_object* v_v_1452_; lean_object* v___x_1454_; uint8_t v_isShared_1455_; uint8_t v_isSharedCheck_1463_; 
v_k_1451_ = lean_ctor_get(v_r_1316_, 1);
v_v_1452_ = lean_ctor_get(v_r_1316_, 2);
v_isSharedCheck_1463_ = !lean_is_exclusive(v_r_1316_);
if (v_isSharedCheck_1463_ == 0)
{
lean_object* v_unused_1464_; lean_object* v_unused_1465_; lean_object* v_unused_1466_; 
v_unused_1464_ = lean_ctor_get(v_r_1316_, 4);
lean_dec(v_unused_1464_);
v_unused_1465_ = lean_ctor_get(v_r_1316_, 3);
lean_dec(v_unused_1465_);
v_unused_1466_ = lean_ctor_get(v_r_1316_, 0);
lean_dec(v_unused_1466_);
v___x_1454_ = v_r_1316_;
v_isShared_1455_ = v_isSharedCheck_1463_;
goto v_resetjp_1453_;
}
else
{
lean_inc(v_v_1452_);
lean_inc(v_k_1451_);
lean_dec(v_r_1316_);
v___x_1454_ = lean_box(0);
v_isShared_1455_ = v_isSharedCheck_1463_;
goto v_resetjp_1453_;
}
v_resetjp_1453_:
{
lean_object* v___x_1456_; lean_object* v___x_1458_; 
v___x_1456_ = lean_unsigned_to_nat(3u);
if (v_isShared_1455_ == 0)
{
lean_ctor_set(v___x_1454_, 4, v_l_1402_);
lean_ctor_set(v___x_1454_, 2, v_v_1314_);
lean_ctor_set(v___x_1454_, 1, v_k_1313_);
lean_ctor_set(v___x_1454_, 0, v___x_1322_);
v___x_1458_ = v___x_1454_;
goto v_reusejp_1457_;
}
else
{
lean_object* v_reuseFailAlloc_1462_; 
v_reuseFailAlloc_1462_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1462_, 0, v___x_1322_);
lean_ctor_set(v_reuseFailAlloc_1462_, 1, v_k_1313_);
lean_ctor_set(v_reuseFailAlloc_1462_, 2, v_v_1314_);
lean_ctor_set(v_reuseFailAlloc_1462_, 3, v_l_1402_);
lean_ctor_set(v_reuseFailAlloc_1462_, 4, v_l_1402_);
v___x_1458_ = v_reuseFailAlloc_1462_;
goto v_reusejp_1457_;
}
v_reusejp_1457_:
{
lean_object* v___x_1460_; 
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 4, v_r_1450_);
lean_ctor_set(v___x_1318_, 3, v___x_1458_);
lean_ctor_set(v___x_1318_, 2, v_v_1452_);
lean_ctor_set(v___x_1318_, 1, v_k_1451_);
lean_ctor_set(v___x_1318_, 0, v___x_1456_);
v___x_1460_ = v___x_1318_;
goto v_reusejp_1459_;
}
else
{
lean_object* v_reuseFailAlloc_1461_; 
v_reuseFailAlloc_1461_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1461_, 0, v___x_1456_);
lean_ctor_set(v_reuseFailAlloc_1461_, 1, v_k_1451_);
lean_ctor_set(v_reuseFailAlloc_1461_, 2, v_v_1452_);
lean_ctor_set(v_reuseFailAlloc_1461_, 3, v___x_1458_);
lean_ctor_set(v_reuseFailAlloc_1461_, 4, v_r_1450_);
v___x_1460_ = v_reuseFailAlloc_1461_;
goto v_reusejp_1459_;
}
v_reusejp_1459_:
{
return v___x_1460_;
}
}
}
}
else
{
lean_object* v_size_1467_; lean_object* v_k_1468_; lean_object* v_v_1469_; lean_object* v___x_1471_; uint8_t v_isShared_1472_; uint8_t v_isSharedCheck_1480_; 
v_size_1467_ = lean_ctor_get(v_r_1316_, 0);
v_k_1468_ = lean_ctor_get(v_r_1316_, 1);
v_v_1469_ = lean_ctor_get(v_r_1316_, 2);
v_isSharedCheck_1480_ = !lean_is_exclusive(v_r_1316_);
if (v_isSharedCheck_1480_ == 0)
{
lean_object* v_unused_1481_; lean_object* v_unused_1482_; 
v_unused_1481_ = lean_ctor_get(v_r_1316_, 4);
lean_dec(v_unused_1481_);
v_unused_1482_ = lean_ctor_get(v_r_1316_, 3);
lean_dec(v_unused_1482_);
v___x_1471_ = v_r_1316_;
v_isShared_1472_ = v_isSharedCheck_1480_;
goto v_resetjp_1470_;
}
else
{
lean_inc(v_v_1469_);
lean_inc(v_k_1468_);
lean_inc(v_size_1467_);
lean_dec(v_r_1316_);
v___x_1471_ = lean_box(0);
v_isShared_1472_ = v_isSharedCheck_1480_;
goto v_resetjp_1470_;
}
v_resetjp_1470_:
{
lean_object* v___x_1474_; 
if (v_isShared_1472_ == 0)
{
lean_ctor_set(v___x_1471_, 3, v_r_1450_);
v___x_1474_ = v___x_1471_;
goto v_reusejp_1473_;
}
else
{
lean_object* v_reuseFailAlloc_1479_; 
v_reuseFailAlloc_1479_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1479_, 0, v_size_1467_);
lean_ctor_set(v_reuseFailAlloc_1479_, 1, v_k_1468_);
lean_ctor_set(v_reuseFailAlloc_1479_, 2, v_v_1469_);
lean_ctor_set(v_reuseFailAlloc_1479_, 3, v_r_1450_);
lean_ctor_set(v_reuseFailAlloc_1479_, 4, v_r_1450_);
v___x_1474_ = v_reuseFailAlloc_1479_;
goto v_reusejp_1473_;
}
v_reusejp_1473_:
{
lean_object* v___x_1475_; lean_object* v___x_1477_; 
v___x_1475_ = lean_unsigned_to_nat(2u);
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 4, v___x_1474_);
lean_ctor_set(v___x_1318_, 3, v_r_1450_);
lean_ctor_set(v___x_1318_, 0, v___x_1475_);
v___x_1477_ = v___x_1318_;
goto v_reusejp_1476_;
}
else
{
lean_object* v_reuseFailAlloc_1478_; 
v_reuseFailAlloc_1478_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1478_, 0, v___x_1475_);
lean_ctor_set(v_reuseFailAlloc_1478_, 1, v_k_1313_);
lean_ctor_set(v_reuseFailAlloc_1478_, 2, v_v_1314_);
lean_ctor_set(v_reuseFailAlloc_1478_, 3, v_r_1450_);
lean_ctor_set(v_reuseFailAlloc_1478_, 4, v___x_1474_);
v___x_1477_ = v_reuseFailAlloc_1478_;
goto v_reusejp_1476_;
}
v_reusejp_1476_:
{
return v___x_1477_;
}
}
}
}
}
}
else
{
lean_object* v___x_1484_; 
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 3, v_r_1316_);
lean_ctor_set(v___x_1318_, 0, v___x_1322_);
v___x_1484_ = v___x_1318_;
goto v_reusejp_1483_;
}
else
{
lean_object* v_reuseFailAlloc_1485_; 
v_reuseFailAlloc_1485_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1485_, 0, v___x_1322_);
lean_ctor_set(v_reuseFailAlloc_1485_, 1, v_k_1313_);
lean_ctor_set(v_reuseFailAlloc_1485_, 2, v_v_1314_);
lean_ctor_set(v_reuseFailAlloc_1485_, 3, v_r_1316_);
lean_ctor_set(v_reuseFailAlloc_1485_, 4, v_r_1316_);
v___x_1484_ = v_reuseFailAlloc_1485_;
goto v_reusejp_1483_;
}
v_reusejp_1483_:
{
return v___x_1484_;
}
}
}
}
case 1:
{
lean_del_object(v___x_1318_);
lean_dec(v_v_1314_);
lean_dec(v_k_1313_);
if (!lean_is_scalar(v_l_1315_))
{
if (!lean_is_scalar(v_r_1316_))
{
lean_object* v_size_1486_; lean_object* v_k_1487_; lean_object* v_v_1488_; lean_object* v_l_1489_; lean_object* v_r_1490_; lean_object* v_size_1491_; lean_object* v_k_1492_; lean_object* v_v_1493_; lean_object* v_l_1494_; lean_object* v_r_1495_; lean_object* v___x_1496_; uint8_t v___x_1497_; 
v_size_1486_ = lean_ctor_get(v_l_1315_, 0);
v_k_1487_ = lean_ctor_get(v_l_1315_, 1);
v_v_1488_ = lean_ctor_get(v_l_1315_, 2);
v_l_1489_ = lean_ctor_get(v_l_1315_, 3);
v_r_1490_ = lean_ctor_get(v_l_1315_, 4);
lean_inc(v_r_1490_);
v_size_1491_ = lean_ctor_get(v_r_1316_, 0);
v_k_1492_ = lean_ctor_get(v_r_1316_, 1);
v_v_1493_ = lean_ctor_get(v_r_1316_, 2);
v_l_1494_ = lean_ctor_get(v_r_1316_, 3);
lean_inc(v_l_1494_);
v_r_1495_ = lean_ctor_get(v_r_1316_, 4);
v___x_1496_ = lean_unsigned_to_nat(1u);
v___x_1497_ = lean_nat_dec_lt(v_size_1486_, v_size_1491_);
if (v___x_1497_ == 0)
{
lean_object* v___x_1499_; uint8_t v_isShared_1500_; uint8_t v_isSharedCheck_1633_; 
lean_inc(v_l_1489_);
lean_inc(v_v_1488_);
lean_inc(v_k_1487_);
v_isSharedCheck_1633_ = !lean_is_exclusive(v_l_1315_);
if (v_isSharedCheck_1633_ == 0)
{
lean_object* v_unused_1634_; lean_object* v_unused_1635_; lean_object* v_unused_1636_; lean_object* v_unused_1637_; lean_object* v_unused_1638_; 
v_unused_1634_ = lean_ctor_get(v_l_1315_, 4);
lean_dec(v_unused_1634_);
v_unused_1635_ = lean_ctor_get(v_l_1315_, 3);
lean_dec(v_unused_1635_);
v_unused_1636_ = lean_ctor_get(v_l_1315_, 2);
lean_dec(v_unused_1636_);
v_unused_1637_ = lean_ctor_get(v_l_1315_, 1);
lean_dec(v_unused_1637_);
v_unused_1638_ = lean_ctor_get(v_l_1315_, 0);
lean_dec(v_unused_1638_);
v___x_1499_ = v_l_1315_;
v_isShared_1500_ = v_isSharedCheck_1633_;
goto v_resetjp_1498_;
}
else
{
lean_dec(v_l_1315_);
v___x_1499_ = lean_box(0);
v_isShared_1500_ = v_isSharedCheck_1633_;
goto v_resetjp_1498_;
}
v_resetjp_1498_:
{
lean_object* v___x_1501_; lean_object* v_tree_1502_; 
v___x_1501_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_1487_, v_v_1488_, v_l_1489_, v_r_1490_);
v_tree_1502_ = lean_ctor_get(v___x_1501_, 2);
if (!lean_is_scalar(v_tree_1502_))
{
lean_object* v_k_1503_; lean_object* v_v_1504_; lean_object* v_size_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; uint8_t v___x_1508_; 
lean_inc_ref(v_tree_1502_);
v_k_1503_ = lean_ctor_get(v___x_1501_, 0);
lean_inc(v_k_1503_);
v_v_1504_ = lean_ctor_get(v___x_1501_, 1);
lean_inc(v_v_1504_);
lean_dec_ref(v___x_1501_);
v_size_1505_ = lean_ctor_get(v_tree_1502_, 0);
v___x_1506_ = lean_unsigned_to_nat(3u);
v___x_1507_ = lean_nat_mul(v___x_1506_, v_size_1505_);
v___x_1508_ = lean_nat_dec_lt(v___x_1507_, v_size_1491_);
lean_dec(v___x_1507_);
if (v___x_1508_ == 0)
{
lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1512_; 
lean_dec(v_l_1494_);
v___x_1509_ = lean_nat_add(v___x_1496_, v_size_1505_);
v___x_1510_ = lean_nat_add(v___x_1509_, v_size_1491_);
lean_dec(v___x_1509_);
if (v_isShared_1500_ == 0)
{
lean_ctor_set(v___x_1499_, 4, v_r_1316_);
lean_ctor_set(v___x_1499_, 3, v_tree_1502_);
lean_ctor_set(v___x_1499_, 2, v_v_1504_);
lean_ctor_set(v___x_1499_, 1, v_k_1503_);
lean_ctor_set(v___x_1499_, 0, v___x_1510_);
v___x_1512_ = v___x_1499_;
goto v_reusejp_1511_;
}
else
{
lean_object* v_reuseFailAlloc_1513_; 
v_reuseFailAlloc_1513_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1513_, 0, v___x_1510_);
lean_ctor_set(v_reuseFailAlloc_1513_, 1, v_k_1503_);
lean_ctor_set(v_reuseFailAlloc_1513_, 2, v_v_1504_);
lean_ctor_set(v_reuseFailAlloc_1513_, 3, v_tree_1502_);
lean_ctor_set(v_reuseFailAlloc_1513_, 4, v_r_1316_);
v___x_1512_ = v_reuseFailAlloc_1513_;
goto v_reusejp_1511_;
}
v_reusejp_1511_:
{
return v___x_1512_;
}
}
else
{
lean_object* v___x_1515_; uint8_t v_isShared_1516_; uint8_t v_isSharedCheck_1568_; 
lean_inc(v_r_1495_);
lean_inc(v_v_1493_);
lean_inc(v_k_1492_);
lean_inc(v_size_1491_);
v_isSharedCheck_1568_ = !lean_is_exclusive(v_r_1316_);
if (v_isSharedCheck_1568_ == 0)
{
lean_object* v_unused_1569_; lean_object* v_unused_1570_; lean_object* v_unused_1571_; lean_object* v_unused_1572_; lean_object* v_unused_1573_; 
v_unused_1569_ = lean_ctor_get(v_r_1316_, 4);
lean_dec(v_unused_1569_);
v_unused_1570_ = lean_ctor_get(v_r_1316_, 3);
lean_dec(v_unused_1570_);
v_unused_1571_ = lean_ctor_get(v_r_1316_, 2);
lean_dec(v_unused_1571_);
v_unused_1572_ = lean_ctor_get(v_r_1316_, 1);
lean_dec(v_unused_1572_);
v_unused_1573_ = lean_ctor_get(v_r_1316_, 0);
lean_dec(v_unused_1573_);
v___x_1515_ = v_r_1316_;
v_isShared_1516_ = v_isSharedCheck_1568_;
goto v_resetjp_1514_;
}
else
{
lean_dec(v_r_1316_);
v___x_1515_ = lean_box(0);
v_isShared_1516_ = v_isSharedCheck_1568_;
goto v_resetjp_1514_;
}
v_resetjp_1514_:
{
lean_object* v_size_1517_; lean_object* v_k_1518_; lean_object* v_v_1519_; lean_object* v_l_1520_; lean_object* v_r_1521_; lean_object* v_size_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; uint8_t v___x_1525_; 
v_size_1517_ = lean_ctor_get(v_l_1494_, 0);
v_k_1518_ = lean_ctor_get(v_l_1494_, 1);
v_v_1519_ = lean_ctor_get(v_l_1494_, 2);
v_l_1520_ = lean_ctor_get(v_l_1494_, 3);
v_r_1521_ = lean_ctor_get(v_l_1494_, 4);
v_size_1522_ = lean_ctor_get(v_r_1495_, 0);
v___x_1523_ = lean_unsigned_to_nat(2u);
v___x_1524_ = lean_nat_mul(v___x_1523_, v_size_1522_);
v___x_1525_ = lean_nat_dec_lt(v_size_1517_, v___x_1524_);
lean_dec(v___x_1524_);
if (v___x_1525_ == 0)
{
lean_object* v___x_1527_; uint8_t v_isShared_1528_; uint8_t v_isSharedCheck_1553_; 
lean_inc(v_r_1521_);
lean_inc(v_l_1520_);
lean_inc(v_v_1519_);
lean_inc(v_k_1518_);
v_isSharedCheck_1553_ = !lean_is_exclusive(v_l_1494_);
if (v_isSharedCheck_1553_ == 0)
{
lean_object* v_unused_1554_; lean_object* v_unused_1555_; lean_object* v_unused_1556_; lean_object* v_unused_1557_; lean_object* v_unused_1558_; 
v_unused_1554_ = lean_ctor_get(v_l_1494_, 4);
lean_dec(v_unused_1554_);
v_unused_1555_ = lean_ctor_get(v_l_1494_, 3);
lean_dec(v_unused_1555_);
v_unused_1556_ = lean_ctor_get(v_l_1494_, 2);
lean_dec(v_unused_1556_);
v_unused_1557_ = lean_ctor_get(v_l_1494_, 1);
lean_dec(v_unused_1557_);
v_unused_1558_ = lean_ctor_get(v_l_1494_, 0);
lean_dec(v_unused_1558_);
v___x_1527_ = v_l_1494_;
v_isShared_1528_ = v_isSharedCheck_1553_;
goto v_resetjp_1526_;
}
else
{
lean_dec(v_l_1494_);
v___x_1527_ = lean_box(0);
v_isShared_1528_ = v_isSharedCheck_1553_;
goto v_resetjp_1526_;
}
v_resetjp_1526_:
{
lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___y_1532_; lean_object* v___y_1533_; lean_object* v___y_1534_; lean_object* v___y_1543_; 
v___x_1529_ = lean_nat_add(v___x_1496_, v_size_1505_);
v___x_1530_ = lean_nat_add(v___x_1529_, v_size_1491_);
lean_dec(v_size_1491_);
if (!lean_is_scalar(v_l_1520_))
{
lean_object* v_size_1551_; 
v_size_1551_ = lean_ctor_get(v_l_1520_, 0);
lean_inc(v_size_1551_);
v___y_1543_ = v_size_1551_;
goto v___jp_1542_;
}
else
{
lean_object* v___x_1552_; 
v___x_1552_ = lean_unsigned_to_nat(0u);
v___y_1543_ = v___x_1552_;
goto v___jp_1542_;
}
v___jp_1531_:
{
lean_object* v___x_1535_; lean_object* v___x_1537_; 
v___x_1535_ = lean_nat_add(v___y_1533_, v___y_1534_);
lean_dec(v___y_1534_);
lean_dec(v___y_1533_);
if (v_isShared_1528_ == 0)
{
lean_ctor_set(v___x_1527_, 4, v_r_1495_);
lean_ctor_set(v___x_1527_, 3, v_r_1521_);
lean_ctor_set(v___x_1527_, 2, v_v_1493_);
lean_ctor_set(v___x_1527_, 1, v_k_1492_);
lean_ctor_set(v___x_1527_, 0, v___x_1535_);
v___x_1537_ = v___x_1527_;
goto v_reusejp_1536_;
}
else
{
lean_object* v_reuseFailAlloc_1541_; 
v_reuseFailAlloc_1541_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1541_, 0, v___x_1535_);
lean_ctor_set(v_reuseFailAlloc_1541_, 1, v_k_1492_);
lean_ctor_set(v_reuseFailAlloc_1541_, 2, v_v_1493_);
lean_ctor_set(v_reuseFailAlloc_1541_, 3, v_r_1521_);
lean_ctor_set(v_reuseFailAlloc_1541_, 4, v_r_1495_);
v___x_1537_ = v_reuseFailAlloc_1541_;
goto v_reusejp_1536_;
}
v_reusejp_1536_:
{
lean_object* v___x_1539_; 
if (v_isShared_1516_ == 0)
{
lean_ctor_set(v___x_1515_, 4, v___x_1537_);
lean_ctor_set(v___x_1515_, 3, v___y_1532_);
lean_ctor_set(v___x_1515_, 2, v_v_1519_);
lean_ctor_set(v___x_1515_, 1, v_k_1518_);
lean_ctor_set(v___x_1515_, 0, v___x_1530_);
v___x_1539_ = v___x_1515_;
goto v_reusejp_1538_;
}
else
{
lean_object* v_reuseFailAlloc_1540_; 
v_reuseFailAlloc_1540_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1540_, 0, v___x_1530_);
lean_ctor_set(v_reuseFailAlloc_1540_, 1, v_k_1518_);
lean_ctor_set(v_reuseFailAlloc_1540_, 2, v_v_1519_);
lean_ctor_set(v_reuseFailAlloc_1540_, 3, v___y_1532_);
lean_ctor_set(v_reuseFailAlloc_1540_, 4, v___x_1537_);
v___x_1539_ = v_reuseFailAlloc_1540_;
goto v_reusejp_1538_;
}
v_reusejp_1538_:
{
return v___x_1539_;
}
}
}
v___jp_1542_:
{
lean_object* v___x_1544_; lean_object* v___x_1546_; 
v___x_1544_ = lean_nat_add(v___x_1529_, v___y_1543_);
lean_dec(v___y_1543_);
lean_dec(v___x_1529_);
if (v_isShared_1500_ == 0)
{
lean_ctor_set(v___x_1499_, 4, v_l_1520_);
lean_ctor_set(v___x_1499_, 3, v_tree_1502_);
lean_ctor_set(v___x_1499_, 2, v_v_1504_);
lean_ctor_set(v___x_1499_, 1, v_k_1503_);
lean_ctor_set(v___x_1499_, 0, v___x_1544_);
v___x_1546_ = v___x_1499_;
goto v_reusejp_1545_;
}
else
{
lean_object* v_reuseFailAlloc_1550_; 
v_reuseFailAlloc_1550_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1550_, 0, v___x_1544_);
lean_ctor_set(v_reuseFailAlloc_1550_, 1, v_k_1503_);
lean_ctor_set(v_reuseFailAlloc_1550_, 2, v_v_1504_);
lean_ctor_set(v_reuseFailAlloc_1550_, 3, v_tree_1502_);
lean_ctor_set(v_reuseFailAlloc_1550_, 4, v_l_1520_);
v___x_1546_ = v_reuseFailAlloc_1550_;
goto v_reusejp_1545_;
}
v_reusejp_1545_:
{
lean_object* v___x_1547_; 
v___x_1547_ = lean_nat_add(v___x_1496_, v_size_1522_);
if (!lean_is_scalar(v_r_1521_))
{
lean_object* v_size_1548_; 
v_size_1548_ = lean_ctor_get(v_r_1521_, 0);
lean_inc(v_size_1548_);
v___y_1532_ = v___x_1546_;
v___y_1533_ = v___x_1547_;
v___y_1534_ = v_size_1548_;
goto v___jp_1531_;
}
else
{
lean_object* v___x_1549_; 
v___x_1549_ = lean_unsigned_to_nat(0u);
v___y_1532_ = v___x_1546_;
v___y_1533_ = v___x_1547_;
v___y_1534_ = v___x_1549_;
goto v___jp_1531_;
}
}
}
}
}
else
{
lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1563_; 
v___x_1559_ = lean_nat_add(v___x_1496_, v_size_1505_);
v___x_1560_ = lean_nat_add(v___x_1559_, v_size_1491_);
lean_dec(v_size_1491_);
v___x_1561_ = lean_nat_add(v___x_1559_, v_size_1517_);
lean_dec(v___x_1559_);
if (v_isShared_1516_ == 0)
{
lean_ctor_set(v___x_1515_, 4, v_l_1494_);
lean_ctor_set(v___x_1515_, 3, v_tree_1502_);
lean_ctor_set(v___x_1515_, 2, v_v_1504_);
lean_ctor_set(v___x_1515_, 1, v_k_1503_);
lean_ctor_set(v___x_1515_, 0, v___x_1561_);
v___x_1563_ = v___x_1515_;
goto v_reusejp_1562_;
}
else
{
lean_object* v_reuseFailAlloc_1567_; 
v_reuseFailAlloc_1567_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1567_, 0, v___x_1561_);
lean_ctor_set(v_reuseFailAlloc_1567_, 1, v_k_1503_);
lean_ctor_set(v_reuseFailAlloc_1567_, 2, v_v_1504_);
lean_ctor_set(v_reuseFailAlloc_1567_, 3, v_tree_1502_);
lean_ctor_set(v_reuseFailAlloc_1567_, 4, v_l_1494_);
v___x_1563_ = v_reuseFailAlloc_1567_;
goto v_reusejp_1562_;
}
v_reusejp_1562_:
{
lean_object* v___x_1565_; 
if (v_isShared_1500_ == 0)
{
lean_ctor_set(v___x_1499_, 4, v_r_1495_);
lean_ctor_set(v___x_1499_, 3, v___x_1563_);
lean_ctor_set(v___x_1499_, 2, v_v_1493_);
lean_ctor_set(v___x_1499_, 1, v_k_1492_);
lean_ctor_set(v___x_1499_, 0, v___x_1560_);
v___x_1565_ = v___x_1499_;
goto v_reusejp_1564_;
}
else
{
lean_object* v_reuseFailAlloc_1566_; 
v_reuseFailAlloc_1566_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1566_, 0, v___x_1560_);
lean_ctor_set(v_reuseFailAlloc_1566_, 1, v_k_1492_);
lean_ctor_set(v_reuseFailAlloc_1566_, 2, v_v_1493_);
lean_ctor_set(v_reuseFailAlloc_1566_, 3, v___x_1563_);
lean_ctor_set(v_reuseFailAlloc_1566_, 4, v_r_1495_);
v___x_1565_ = v_reuseFailAlloc_1566_;
goto v_reusejp_1564_;
}
v_reusejp_1564_:
{
return v___x_1565_;
}
}
}
}
}
}
else
{
lean_object* v___x_1575_; uint8_t v_isShared_1576_; uint8_t v_isSharedCheck_1627_; 
lean_inc(v_r_1495_);
lean_inc(v_v_1493_);
lean_inc(v_k_1492_);
lean_inc(v_size_1491_);
v_isSharedCheck_1627_ = !lean_is_exclusive(v_r_1316_);
if (v_isSharedCheck_1627_ == 0)
{
lean_object* v_unused_1628_; lean_object* v_unused_1629_; lean_object* v_unused_1630_; lean_object* v_unused_1631_; lean_object* v_unused_1632_; 
v_unused_1628_ = lean_ctor_get(v_r_1316_, 4);
lean_dec(v_unused_1628_);
v_unused_1629_ = lean_ctor_get(v_r_1316_, 3);
lean_dec(v_unused_1629_);
v_unused_1630_ = lean_ctor_get(v_r_1316_, 2);
lean_dec(v_unused_1630_);
v_unused_1631_ = lean_ctor_get(v_r_1316_, 1);
lean_dec(v_unused_1631_);
v_unused_1632_ = lean_ctor_get(v_r_1316_, 0);
lean_dec(v_unused_1632_);
v___x_1575_ = v_r_1316_;
v_isShared_1576_ = v_isSharedCheck_1627_;
goto v_resetjp_1574_;
}
else
{
lean_dec(v_r_1316_);
v___x_1575_ = lean_box(0);
v_isShared_1576_ = v_isSharedCheck_1627_;
goto v_resetjp_1574_;
}
v_resetjp_1574_:
{
if (!lean_is_scalar(v_l_1494_))
{
if (!lean_is_scalar(v_r_1495_))
{
lean_object* v_k_1577_; lean_object* v_v_1578_; lean_object* v_size_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1583_; 
lean_inc(v_tree_1502_);
v_k_1577_ = lean_ctor_get(v___x_1501_, 0);
lean_inc(v_k_1577_);
v_v_1578_ = lean_ctor_get(v___x_1501_, 1);
lean_inc(v_v_1578_);
lean_dec_ref(v___x_1501_);
v_size_1579_ = lean_ctor_get(v_l_1494_, 0);
v___x_1580_ = lean_nat_add(v___x_1496_, v_size_1491_);
lean_dec(v_size_1491_);
v___x_1581_ = lean_nat_add(v___x_1496_, v_size_1579_);
if (v_isShared_1576_ == 0)
{
lean_ctor_set(v___x_1575_, 4, v_l_1494_);
lean_ctor_set(v___x_1575_, 3, v_tree_1502_);
lean_ctor_set(v___x_1575_, 2, v_v_1578_);
lean_ctor_set(v___x_1575_, 1, v_k_1577_);
lean_ctor_set(v___x_1575_, 0, v___x_1581_);
v___x_1583_ = v___x_1575_;
goto v_reusejp_1582_;
}
else
{
lean_object* v_reuseFailAlloc_1587_; 
v_reuseFailAlloc_1587_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1587_, 0, v___x_1581_);
lean_ctor_set(v_reuseFailAlloc_1587_, 1, v_k_1577_);
lean_ctor_set(v_reuseFailAlloc_1587_, 2, v_v_1578_);
lean_ctor_set(v_reuseFailAlloc_1587_, 3, v_tree_1502_);
lean_ctor_set(v_reuseFailAlloc_1587_, 4, v_l_1494_);
v___x_1583_ = v_reuseFailAlloc_1587_;
goto v_reusejp_1582_;
}
v_reusejp_1582_:
{
lean_object* v___x_1585_; 
if (v_isShared_1500_ == 0)
{
lean_ctor_set(v___x_1499_, 4, v_r_1495_);
lean_ctor_set(v___x_1499_, 3, v___x_1583_);
lean_ctor_set(v___x_1499_, 2, v_v_1493_);
lean_ctor_set(v___x_1499_, 1, v_k_1492_);
lean_ctor_set(v___x_1499_, 0, v___x_1580_);
v___x_1585_ = v___x_1499_;
goto v_reusejp_1584_;
}
else
{
lean_object* v_reuseFailAlloc_1586_; 
v_reuseFailAlloc_1586_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1586_, 0, v___x_1580_);
lean_ctor_set(v_reuseFailAlloc_1586_, 1, v_k_1492_);
lean_ctor_set(v_reuseFailAlloc_1586_, 2, v_v_1493_);
lean_ctor_set(v_reuseFailAlloc_1586_, 3, v___x_1583_);
lean_ctor_set(v_reuseFailAlloc_1586_, 4, v_r_1495_);
v___x_1585_ = v_reuseFailAlloc_1586_;
goto v_reusejp_1584_;
}
v_reusejp_1584_:
{
return v___x_1585_;
}
}
}
else
{
lean_object* v_k_1588_; lean_object* v_v_1589_; lean_object* v_k_1590_; lean_object* v_v_1591_; lean_object* v___x_1593_; uint8_t v_isShared_1594_; uint8_t v_isSharedCheck_1605_; 
lean_dec(v_size_1491_);
v_k_1588_ = lean_ctor_get(v___x_1501_, 0);
lean_inc(v_k_1588_);
v_v_1589_ = lean_ctor_get(v___x_1501_, 1);
lean_inc(v_v_1589_);
lean_dec_ref(v___x_1501_);
v_k_1590_ = lean_ctor_get(v_l_1494_, 1);
v_v_1591_ = lean_ctor_get(v_l_1494_, 2);
v_isSharedCheck_1605_ = !lean_is_exclusive(v_l_1494_);
if (v_isSharedCheck_1605_ == 0)
{
lean_object* v_unused_1606_; lean_object* v_unused_1607_; lean_object* v_unused_1608_; 
v_unused_1606_ = lean_ctor_get(v_l_1494_, 4);
lean_dec(v_unused_1606_);
v_unused_1607_ = lean_ctor_get(v_l_1494_, 3);
lean_dec(v_unused_1607_);
v_unused_1608_ = lean_ctor_get(v_l_1494_, 0);
lean_dec(v_unused_1608_);
v___x_1593_ = v_l_1494_;
v_isShared_1594_ = v_isSharedCheck_1605_;
goto v_resetjp_1592_;
}
else
{
lean_inc(v_v_1591_);
lean_inc(v_k_1590_);
lean_dec(v_l_1494_);
v___x_1593_ = lean_box(0);
v_isShared_1594_ = v_isSharedCheck_1605_;
goto v_resetjp_1592_;
}
v_resetjp_1592_:
{
lean_object* v___x_1595_; lean_object* v___x_1597_; 
v___x_1595_ = lean_unsigned_to_nat(3u);
if (v_isShared_1594_ == 0)
{
lean_ctor_set(v___x_1593_, 4, v_r_1495_);
lean_ctor_set(v___x_1593_, 3, v_r_1495_);
lean_ctor_set(v___x_1593_, 2, v_v_1589_);
lean_ctor_set(v___x_1593_, 1, v_k_1588_);
lean_ctor_set(v___x_1593_, 0, v___x_1496_);
v___x_1597_ = v___x_1593_;
goto v_reusejp_1596_;
}
else
{
lean_object* v_reuseFailAlloc_1604_; 
v_reuseFailAlloc_1604_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1604_, 0, v___x_1496_);
lean_ctor_set(v_reuseFailAlloc_1604_, 1, v_k_1588_);
lean_ctor_set(v_reuseFailAlloc_1604_, 2, v_v_1589_);
lean_ctor_set(v_reuseFailAlloc_1604_, 3, v_r_1495_);
lean_ctor_set(v_reuseFailAlloc_1604_, 4, v_r_1495_);
v___x_1597_ = v_reuseFailAlloc_1604_;
goto v_reusejp_1596_;
}
v_reusejp_1596_:
{
lean_object* v___x_1599_; 
if (v_isShared_1576_ == 0)
{
lean_ctor_set(v___x_1575_, 3, v_r_1495_);
lean_ctor_set(v___x_1575_, 0, v___x_1496_);
v___x_1599_ = v___x_1575_;
goto v_reusejp_1598_;
}
else
{
lean_object* v_reuseFailAlloc_1603_; 
v_reuseFailAlloc_1603_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1603_, 0, v___x_1496_);
lean_ctor_set(v_reuseFailAlloc_1603_, 1, v_k_1492_);
lean_ctor_set(v_reuseFailAlloc_1603_, 2, v_v_1493_);
lean_ctor_set(v_reuseFailAlloc_1603_, 3, v_r_1495_);
lean_ctor_set(v_reuseFailAlloc_1603_, 4, v_r_1495_);
v___x_1599_ = v_reuseFailAlloc_1603_;
goto v_reusejp_1598_;
}
v_reusejp_1598_:
{
lean_object* v___x_1601_; 
if (v_isShared_1500_ == 0)
{
lean_ctor_set(v___x_1499_, 4, v___x_1599_);
lean_ctor_set(v___x_1499_, 3, v___x_1597_);
lean_ctor_set(v___x_1499_, 2, v_v_1591_);
lean_ctor_set(v___x_1499_, 1, v_k_1590_);
lean_ctor_set(v___x_1499_, 0, v___x_1595_);
v___x_1601_ = v___x_1499_;
goto v_reusejp_1600_;
}
else
{
lean_object* v_reuseFailAlloc_1602_; 
v_reuseFailAlloc_1602_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1602_, 0, v___x_1595_);
lean_ctor_set(v_reuseFailAlloc_1602_, 1, v_k_1590_);
lean_ctor_set(v_reuseFailAlloc_1602_, 2, v_v_1591_);
lean_ctor_set(v_reuseFailAlloc_1602_, 3, v___x_1597_);
lean_ctor_set(v_reuseFailAlloc_1602_, 4, v___x_1599_);
v___x_1601_ = v_reuseFailAlloc_1602_;
goto v_reusejp_1600_;
}
v_reusejp_1600_:
{
return v___x_1601_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_1495_))
{
lean_object* v_k_1609_; lean_object* v_v_1610_; lean_object* v___x_1611_; lean_object* v___x_1613_; 
lean_dec(v_size_1491_);
v_k_1609_ = lean_ctor_get(v___x_1501_, 0);
lean_inc(v_k_1609_);
v_v_1610_ = lean_ctor_get(v___x_1501_, 1);
lean_inc(v_v_1610_);
lean_dec_ref(v___x_1501_);
v___x_1611_ = lean_unsigned_to_nat(3u);
if (v_isShared_1576_ == 0)
{
lean_ctor_set(v___x_1575_, 4, v_l_1494_);
lean_ctor_set(v___x_1575_, 2, v_v_1610_);
lean_ctor_set(v___x_1575_, 1, v_k_1609_);
lean_ctor_set(v___x_1575_, 0, v___x_1496_);
v___x_1613_ = v___x_1575_;
goto v_reusejp_1612_;
}
else
{
lean_object* v_reuseFailAlloc_1617_; 
v_reuseFailAlloc_1617_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1617_, 0, v___x_1496_);
lean_ctor_set(v_reuseFailAlloc_1617_, 1, v_k_1609_);
lean_ctor_set(v_reuseFailAlloc_1617_, 2, v_v_1610_);
lean_ctor_set(v_reuseFailAlloc_1617_, 3, v_l_1494_);
lean_ctor_set(v_reuseFailAlloc_1617_, 4, v_l_1494_);
v___x_1613_ = v_reuseFailAlloc_1617_;
goto v_reusejp_1612_;
}
v_reusejp_1612_:
{
lean_object* v___x_1615_; 
if (v_isShared_1500_ == 0)
{
lean_ctor_set(v___x_1499_, 4, v_r_1495_);
lean_ctor_set(v___x_1499_, 3, v___x_1613_);
lean_ctor_set(v___x_1499_, 2, v_v_1493_);
lean_ctor_set(v___x_1499_, 1, v_k_1492_);
lean_ctor_set(v___x_1499_, 0, v___x_1611_);
v___x_1615_ = v___x_1499_;
goto v_reusejp_1614_;
}
else
{
lean_object* v_reuseFailAlloc_1616_; 
v_reuseFailAlloc_1616_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1616_, 0, v___x_1611_);
lean_ctor_set(v_reuseFailAlloc_1616_, 1, v_k_1492_);
lean_ctor_set(v_reuseFailAlloc_1616_, 2, v_v_1493_);
lean_ctor_set(v_reuseFailAlloc_1616_, 3, v___x_1613_);
lean_ctor_set(v_reuseFailAlloc_1616_, 4, v_r_1495_);
v___x_1615_ = v_reuseFailAlloc_1616_;
goto v_reusejp_1614_;
}
v_reusejp_1614_:
{
return v___x_1615_;
}
}
}
else
{
lean_object* v_k_1618_; lean_object* v_v_1619_; lean_object* v___x_1621_; 
v_k_1618_ = lean_ctor_get(v___x_1501_, 0);
lean_inc(v_k_1618_);
v_v_1619_ = lean_ctor_get(v___x_1501_, 1);
lean_inc(v_v_1619_);
lean_dec_ref(v___x_1501_);
if (v_isShared_1576_ == 0)
{
lean_ctor_set(v___x_1575_, 3, v_r_1495_);
v___x_1621_ = v___x_1575_;
goto v_reusejp_1620_;
}
else
{
lean_object* v_reuseFailAlloc_1626_; 
v_reuseFailAlloc_1626_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1626_, 0, v_size_1491_);
lean_ctor_set(v_reuseFailAlloc_1626_, 1, v_k_1492_);
lean_ctor_set(v_reuseFailAlloc_1626_, 2, v_v_1493_);
lean_ctor_set(v_reuseFailAlloc_1626_, 3, v_r_1495_);
lean_ctor_set(v_reuseFailAlloc_1626_, 4, v_r_1495_);
v___x_1621_ = v_reuseFailAlloc_1626_;
goto v_reusejp_1620_;
}
v_reusejp_1620_:
{
lean_object* v___x_1622_; lean_object* v___x_1624_; 
v___x_1622_ = lean_unsigned_to_nat(2u);
if (v_isShared_1500_ == 0)
{
lean_ctor_set(v___x_1499_, 4, v___x_1621_);
lean_ctor_set(v___x_1499_, 3, v_r_1495_);
lean_ctor_set(v___x_1499_, 2, v_v_1619_);
lean_ctor_set(v___x_1499_, 1, v_k_1618_);
lean_ctor_set(v___x_1499_, 0, v___x_1622_);
v___x_1624_ = v___x_1499_;
goto v_reusejp_1623_;
}
else
{
lean_object* v_reuseFailAlloc_1625_; 
v_reuseFailAlloc_1625_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1625_, 0, v___x_1622_);
lean_ctor_set(v_reuseFailAlloc_1625_, 1, v_k_1618_);
lean_ctor_set(v_reuseFailAlloc_1625_, 2, v_v_1619_);
lean_ctor_set(v_reuseFailAlloc_1625_, 3, v_r_1495_);
lean_ctor_set(v_reuseFailAlloc_1625_, 4, v___x_1621_);
v___x_1624_ = v_reuseFailAlloc_1625_;
goto v_reusejp_1623_;
}
v_reusejp_1623_:
{
return v___x_1624_;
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
lean_object* v___x_1640_; uint8_t v_isShared_1641_; uint8_t v_isSharedCheck_1782_; 
lean_inc(v_r_1495_);
lean_inc(v_v_1493_);
lean_inc(v_k_1492_);
v_isSharedCheck_1782_ = !lean_is_exclusive(v_r_1316_);
if (v_isSharedCheck_1782_ == 0)
{
lean_object* v_unused_1783_; lean_object* v_unused_1784_; lean_object* v_unused_1785_; lean_object* v_unused_1786_; lean_object* v_unused_1787_; 
v_unused_1783_ = lean_ctor_get(v_r_1316_, 4);
lean_dec(v_unused_1783_);
v_unused_1784_ = lean_ctor_get(v_r_1316_, 3);
lean_dec(v_unused_1784_);
v_unused_1785_ = lean_ctor_get(v_r_1316_, 2);
lean_dec(v_unused_1785_);
v_unused_1786_ = lean_ctor_get(v_r_1316_, 1);
lean_dec(v_unused_1786_);
v_unused_1787_ = lean_ctor_get(v_r_1316_, 0);
lean_dec(v_unused_1787_);
v___x_1640_ = v_r_1316_;
v_isShared_1641_ = v_isSharedCheck_1782_;
goto v_resetjp_1639_;
}
else
{
lean_dec(v_r_1316_);
v___x_1640_ = lean_box(0);
v_isShared_1641_ = v_isSharedCheck_1782_;
goto v_resetjp_1639_;
}
v_resetjp_1639_:
{
lean_object* v___x_1642_; lean_object* v_tree_1643_; 
v___x_1642_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_1492_, v_v_1493_, v_l_1494_, v_r_1495_);
v_tree_1643_ = lean_ctor_get(v___x_1642_, 2);
if (!lean_is_scalar(v_tree_1643_))
{
lean_object* v_k_1644_; lean_object* v_v_1645_; lean_object* v_size_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; uint8_t v___x_1649_; 
lean_inc_ref(v_tree_1643_);
v_k_1644_ = lean_ctor_get(v___x_1642_, 0);
lean_inc(v_k_1644_);
v_v_1645_ = lean_ctor_get(v___x_1642_, 1);
lean_inc(v_v_1645_);
lean_dec_ref(v___x_1642_);
v_size_1646_ = lean_ctor_get(v_tree_1643_, 0);
v___x_1647_ = lean_unsigned_to_nat(3u);
v___x_1648_ = lean_nat_mul(v___x_1647_, v_size_1646_);
v___x_1649_ = lean_nat_dec_lt(v___x_1648_, v_size_1486_);
lean_dec(v___x_1648_);
if (v___x_1649_ == 0)
{
lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1653_; 
lean_dec(v_r_1490_);
v___x_1650_ = lean_nat_add(v___x_1496_, v_size_1486_);
v___x_1651_ = lean_nat_add(v___x_1650_, v_size_1646_);
lean_dec(v___x_1650_);
if (v_isShared_1641_ == 0)
{
lean_ctor_set(v___x_1640_, 4, v_tree_1643_);
lean_ctor_set(v___x_1640_, 3, v_l_1315_);
lean_ctor_set(v___x_1640_, 2, v_v_1645_);
lean_ctor_set(v___x_1640_, 1, v_k_1644_);
lean_ctor_set(v___x_1640_, 0, v___x_1651_);
v___x_1653_ = v___x_1640_;
goto v_reusejp_1652_;
}
else
{
lean_object* v_reuseFailAlloc_1654_; 
v_reuseFailAlloc_1654_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1654_, 0, v___x_1651_);
lean_ctor_set(v_reuseFailAlloc_1654_, 1, v_k_1644_);
lean_ctor_set(v_reuseFailAlloc_1654_, 2, v_v_1645_);
lean_ctor_set(v_reuseFailAlloc_1654_, 3, v_l_1315_);
lean_ctor_set(v_reuseFailAlloc_1654_, 4, v_tree_1643_);
v___x_1653_ = v_reuseFailAlloc_1654_;
goto v_reusejp_1652_;
}
v_reusejp_1652_:
{
return v___x_1653_;
}
}
else
{
lean_object* v___x_1656_; uint8_t v_isShared_1657_; uint8_t v_isSharedCheck_1711_; 
lean_inc(v_l_1489_);
lean_inc(v_v_1488_);
lean_inc(v_k_1487_);
lean_inc(v_size_1486_);
v_isSharedCheck_1711_ = !lean_is_exclusive(v_l_1315_);
if (v_isSharedCheck_1711_ == 0)
{
lean_object* v_unused_1712_; lean_object* v_unused_1713_; lean_object* v_unused_1714_; lean_object* v_unused_1715_; lean_object* v_unused_1716_; 
v_unused_1712_ = lean_ctor_get(v_l_1315_, 4);
lean_dec(v_unused_1712_);
v_unused_1713_ = lean_ctor_get(v_l_1315_, 3);
lean_dec(v_unused_1713_);
v_unused_1714_ = lean_ctor_get(v_l_1315_, 2);
lean_dec(v_unused_1714_);
v_unused_1715_ = lean_ctor_get(v_l_1315_, 1);
lean_dec(v_unused_1715_);
v_unused_1716_ = lean_ctor_get(v_l_1315_, 0);
lean_dec(v_unused_1716_);
v___x_1656_ = v_l_1315_;
v_isShared_1657_ = v_isSharedCheck_1711_;
goto v_resetjp_1655_;
}
else
{
lean_dec(v_l_1315_);
v___x_1656_ = lean_box(0);
v_isShared_1657_ = v_isSharedCheck_1711_;
goto v_resetjp_1655_;
}
v_resetjp_1655_:
{
lean_object* v_size_1658_; lean_object* v_size_1659_; lean_object* v_k_1660_; lean_object* v_v_1661_; lean_object* v_l_1662_; lean_object* v_r_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; uint8_t v___x_1666_; 
v_size_1658_ = lean_ctor_get(v_l_1489_, 0);
v_size_1659_ = lean_ctor_get(v_r_1490_, 0);
v_k_1660_ = lean_ctor_get(v_r_1490_, 1);
v_v_1661_ = lean_ctor_get(v_r_1490_, 2);
v_l_1662_ = lean_ctor_get(v_r_1490_, 3);
v_r_1663_ = lean_ctor_get(v_r_1490_, 4);
v___x_1664_ = lean_unsigned_to_nat(2u);
v___x_1665_ = lean_nat_mul(v___x_1664_, v_size_1658_);
v___x_1666_ = lean_nat_dec_lt(v_size_1659_, v___x_1665_);
lean_dec(v___x_1665_);
if (v___x_1666_ == 0)
{
lean_object* v___x_1668_; uint8_t v_isShared_1669_; uint8_t v_isSharedCheck_1695_; 
lean_inc(v_r_1663_);
lean_inc(v_l_1662_);
lean_inc(v_v_1661_);
lean_inc(v_k_1660_);
v_isSharedCheck_1695_ = !lean_is_exclusive(v_r_1490_);
if (v_isSharedCheck_1695_ == 0)
{
lean_object* v_unused_1696_; lean_object* v_unused_1697_; lean_object* v_unused_1698_; lean_object* v_unused_1699_; lean_object* v_unused_1700_; 
v_unused_1696_ = lean_ctor_get(v_r_1490_, 4);
lean_dec(v_unused_1696_);
v_unused_1697_ = lean_ctor_get(v_r_1490_, 3);
lean_dec(v_unused_1697_);
v_unused_1698_ = lean_ctor_get(v_r_1490_, 2);
lean_dec(v_unused_1698_);
v_unused_1699_ = lean_ctor_get(v_r_1490_, 1);
lean_dec(v_unused_1699_);
v_unused_1700_ = lean_ctor_get(v_r_1490_, 0);
lean_dec(v_unused_1700_);
v___x_1668_ = v_r_1490_;
v_isShared_1669_ = v_isSharedCheck_1695_;
goto v_resetjp_1667_;
}
else
{
lean_dec(v_r_1490_);
v___x_1668_ = lean_box(0);
v_isShared_1669_ = v_isSharedCheck_1695_;
goto v_resetjp_1667_;
}
v_resetjp_1667_:
{
lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___y_1673_; lean_object* v___y_1674_; lean_object* v___y_1675_; lean_object* v___x_1683_; lean_object* v___y_1685_; 
v___x_1670_ = lean_nat_add(v___x_1496_, v_size_1486_);
lean_dec(v_size_1486_);
v___x_1671_ = lean_nat_add(v___x_1670_, v_size_1646_);
lean_dec(v___x_1670_);
v___x_1683_ = lean_nat_add(v___x_1496_, v_size_1658_);
if (!lean_is_scalar(v_l_1662_))
{
lean_object* v_size_1693_; 
v_size_1693_ = lean_ctor_get(v_l_1662_, 0);
lean_inc(v_size_1693_);
v___y_1685_ = v_size_1693_;
goto v___jp_1684_;
}
else
{
lean_object* v___x_1694_; 
v___x_1694_ = lean_unsigned_to_nat(0u);
v___y_1685_ = v___x_1694_;
goto v___jp_1684_;
}
v___jp_1672_:
{
lean_object* v___x_1676_; lean_object* v___x_1678_; 
v___x_1676_ = lean_nat_add(v___y_1673_, v___y_1675_);
lean_dec(v___y_1675_);
lean_dec(v___y_1673_);
if (v_isShared_1669_ == 0)
{
lean_ctor_set(v___x_1668_, 4, v_tree_1643_);
lean_ctor_set(v___x_1668_, 3, v_r_1663_);
lean_ctor_set(v___x_1668_, 2, v_v_1645_);
lean_ctor_set(v___x_1668_, 1, v_k_1644_);
lean_ctor_set(v___x_1668_, 0, v___x_1676_);
v___x_1678_ = v___x_1668_;
goto v_reusejp_1677_;
}
else
{
lean_object* v_reuseFailAlloc_1682_; 
v_reuseFailAlloc_1682_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1682_, 0, v___x_1676_);
lean_ctor_set(v_reuseFailAlloc_1682_, 1, v_k_1644_);
lean_ctor_set(v_reuseFailAlloc_1682_, 2, v_v_1645_);
lean_ctor_set(v_reuseFailAlloc_1682_, 3, v_r_1663_);
lean_ctor_set(v_reuseFailAlloc_1682_, 4, v_tree_1643_);
v___x_1678_ = v_reuseFailAlloc_1682_;
goto v_reusejp_1677_;
}
v_reusejp_1677_:
{
lean_object* v___x_1680_; 
if (v_isShared_1641_ == 0)
{
lean_ctor_set(v___x_1640_, 4, v___x_1678_);
lean_ctor_set(v___x_1640_, 3, v___y_1674_);
lean_ctor_set(v___x_1640_, 2, v_v_1661_);
lean_ctor_set(v___x_1640_, 1, v_k_1660_);
lean_ctor_set(v___x_1640_, 0, v___x_1671_);
v___x_1680_ = v___x_1640_;
goto v_reusejp_1679_;
}
else
{
lean_object* v_reuseFailAlloc_1681_; 
v_reuseFailAlloc_1681_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1681_, 0, v___x_1671_);
lean_ctor_set(v_reuseFailAlloc_1681_, 1, v_k_1660_);
lean_ctor_set(v_reuseFailAlloc_1681_, 2, v_v_1661_);
lean_ctor_set(v_reuseFailAlloc_1681_, 3, v___y_1674_);
lean_ctor_set(v_reuseFailAlloc_1681_, 4, v___x_1678_);
v___x_1680_ = v_reuseFailAlloc_1681_;
goto v_reusejp_1679_;
}
v_reusejp_1679_:
{
return v___x_1680_;
}
}
}
v___jp_1684_:
{
lean_object* v___x_1686_; lean_object* v___x_1688_; 
v___x_1686_ = lean_nat_add(v___x_1683_, v___y_1685_);
lean_dec(v___y_1685_);
lean_dec(v___x_1683_);
if (v_isShared_1657_ == 0)
{
lean_ctor_set(v___x_1656_, 4, v_l_1662_);
lean_ctor_set(v___x_1656_, 0, v___x_1686_);
v___x_1688_ = v___x_1656_;
goto v_reusejp_1687_;
}
else
{
lean_object* v_reuseFailAlloc_1692_; 
v_reuseFailAlloc_1692_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1692_, 0, v___x_1686_);
lean_ctor_set(v_reuseFailAlloc_1692_, 1, v_k_1487_);
lean_ctor_set(v_reuseFailAlloc_1692_, 2, v_v_1488_);
lean_ctor_set(v_reuseFailAlloc_1692_, 3, v_l_1489_);
lean_ctor_set(v_reuseFailAlloc_1692_, 4, v_l_1662_);
v___x_1688_ = v_reuseFailAlloc_1692_;
goto v_reusejp_1687_;
}
v_reusejp_1687_:
{
lean_object* v___x_1689_; 
v___x_1689_ = lean_nat_add(v___x_1496_, v_size_1646_);
if (!lean_is_scalar(v_r_1663_))
{
lean_object* v_size_1690_; 
v_size_1690_ = lean_ctor_get(v_r_1663_, 0);
lean_inc(v_size_1690_);
v___y_1673_ = v___x_1689_;
v___y_1674_ = v___x_1688_;
v___y_1675_ = v_size_1690_;
goto v___jp_1672_;
}
else
{
lean_object* v___x_1691_; 
v___x_1691_ = lean_unsigned_to_nat(0u);
v___y_1673_ = v___x_1689_;
v___y_1674_ = v___x_1688_;
v___y_1675_ = v___x_1691_;
goto v___jp_1672_;
}
}
}
}
}
else
{
lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1706_; 
v___x_1701_ = lean_nat_add(v___x_1496_, v_size_1486_);
lean_dec(v_size_1486_);
v___x_1702_ = lean_nat_add(v___x_1701_, v_size_1646_);
lean_dec(v___x_1701_);
v___x_1703_ = lean_nat_add(v___x_1496_, v_size_1646_);
v___x_1704_ = lean_nat_add(v___x_1703_, v_size_1659_);
lean_dec(v___x_1703_);
if (v_isShared_1641_ == 0)
{
lean_ctor_set(v___x_1640_, 4, v_tree_1643_);
lean_ctor_set(v___x_1640_, 3, v_r_1490_);
lean_ctor_set(v___x_1640_, 2, v_v_1645_);
lean_ctor_set(v___x_1640_, 1, v_k_1644_);
lean_ctor_set(v___x_1640_, 0, v___x_1704_);
v___x_1706_ = v___x_1640_;
goto v_reusejp_1705_;
}
else
{
lean_object* v_reuseFailAlloc_1710_; 
v_reuseFailAlloc_1710_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1710_, 0, v___x_1704_);
lean_ctor_set(v_reuseFailAlloc_1710_, 1, v_k_1644_);
lean_ctor_set(v_reuseFailAlloc_1710_, 2, v_v_1645_);
lean_ctor_set(v_reuseFailAlloc_1710_, 3, v_r_1490_);
lean_ctor_set(v_reuseFailAlloc_1710_, 4, v_tree_1643_);
v___x_1706_ = v_reuseFailAlloc_1710_;
goto v_reusejp_1705_;
}
v_reusejp_1705_:
{
lean_object* v___x_1708_; 
if (v_isShared_1657_ == 0)
{
lean_ctor_set(v___x_1656_, 4, v___x_1706_);
lean_ctor_set(v___x_1656_, 0, v___x_1702_);
v___x_1708_ = v___x_1656_;
goto v_reusejp_1707_;
}
else
{
lean_object* v_reuseFailAlloc_1709_; 
v_reuseFailAlloc_1709_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1709_, 0, v___x_1702_);
lean_ctor_set(v_reuseFailAlloc_1709_, 1, v_k_1487_);
lean_ctor_set(v_reuseFailAlloc_1709_, 2, v_v_1488_);
lean_ctor_set(v_reuseFailAlloc_1709_, 3, v_l_1489_);
lean_ctor_set(v_reuseFailAlloc_1709_, 4, v___x_1706_);
v___x_1708_ = v_reuseFailAlloc_1709_;
goto v_reusejp_1707_;
}
v_reusejp_1707_:
{
return v___x_1708_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_l_1489_))
{
lean_object* v___x_1718_; uint8_t v_isShared_1719_; uint8_t v_isSharedCheck_1740_; 
lean_inc_ref(v_l_1489_);
lean_inc(v_v_1488_);
lean_inc(v_k_1487_);
lean_inc(v_size_1486_);
v_isSharedCheck_1740_ = !lean_is_exclusive(v_l_1315_);
if (v_isSharedCheck_1740_ == 0)
{
lean_object* v_unused_1741_; lean_object* v_unused_1742_; lean_object* v_unused_1743_; lean_object* v_unused_1744_; lean_object* v_unused_1745_; 
v_unused_1741_ = lean_ctor_get(v_l_1315_, 4);
lean_dec(v_unused_1741_);
v_unused_1742_ = lean_ctor_get(v_l_1315_, 3);
lean_dec(v_unused_1742_);
v_unused_1743_ = lean_ctor_get(v_l_1315_, 2);
lean_dec(v_unused_1743_);
v_unused_1744_ = lean_ctor_get(v_l_1315_, 1);
lean_dec(v_unused_1744_);
v_unused_1745_ = lean_ctor_get(v_l_1315_, 0);
lean_dec(v_unused_1745_);
v___x_1718_ = v_l_1315_;
v_isShared_1719_ = v_isSharedCheck_1740_;
goto v_resetjp_1717_;
}
else
{
lean_dec(v_l_1315_);
v___x_1718_ = lean_box(0);
v_isShared_1719_ = v_isSharedCheck_1740_;
goto v_resetjp_1717_;
}
v_resetjp_1717_:
{
if (!lean_is_scalar(v_r_1490_))
{
lean_object* v_k_1720_; lean_object* v_v_1721_; lean_object* v_size_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; lean_object* v___x_1726_; 
lean_inc(v_tree_1643_);
v_k_1720_ = lean_ctor_get(v___x_1642_, 0);
lean_inc(v_k_1720_);
v_v_1721_ = lean_ctor_get(v___x_1642_, 1);
lean_inc(v_v_1721_);
lean_dec_ref(v___x_1642_);
v_size_1722_ = lean_ctor_get(v_r_1490_, 0);
v___x_1723_ = lean_nat_add(v___x_1496_, v_size_1486_);
lean_dec(v_size_1486_);
v___x_1724_ = lean_nat_add(v___x_1496_, v_size_1722_);
if (v_isShared_1641_ == 0)
{
lean_ctor_set(v___x_1640_, 4, v_tree_1643_);
lean_ctor_set(v___x_1640_, 3, v_r_1490_);
lean_ctor_set(v___x_1640_, 2, v_v_1721_);
lean_ctor_set(v___x_1640_, 1, v_k_1720_);
lean_ctor_set(v___x_1640_, 0, v___x_1724_);
v___x_1726_ = v___x_1640_;
goto v_reusejp_1725_;
}
else
{
lean_object* v_reuseFailAlloc_1730_; 
v_reuseFailAlloc_1730_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1730_, 0, v___x_1724_);
lean_ctor_set(v_reuseFailAlloc_1730_, 1, v_k_1720_);
lean_ctor_set(v_reuseFailAlloc_1730_, 2, v_v_1721_);
lean_ctor_set(v_reuseFailAlloc_1730_, 3, v_r_1490_);
lean_ctor_set(v_reuseFailAlloc_1730_, 4, v_tree_1643_);
v___x_1726_ = v_reuseFailAlloc_1730_;
goto v_reusejp_1725_;
}
v_reusejp_1725_:
{
lean_object* v___x_1728_; 
if (v_isShared_1719_ == 0)
{
lean_ctor_set(v___x_1718_, 4, v___x_1726_);
lean_ctor_set(v___x_1718_, 0, v___x_1723_);
v___x_1728_ = v___x_1718_;
goto v_reusejp_1727_;
}
else
{
lean_object* v_reuseFailAlloc_1729_; 
v_reuseFailAlloc_1729_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1729_, 0, v___x_1723_);
lean_ctor_set(v_reuseFailAlloc_1729_, 1, v_k_1487_);
lean_ctor_set(v_reuseFailAlloc_1729_, 2, v_v_1488_);
lean_ctor_set(v_reuseFailAlloc_1729_, 3, v_l_1489_);
lean_ctor_set(v_reuseFailAlloc_1729_, 4, v___x_1726_);
v___x_1728_ = v_reuseFailAlloc_1729_;
goto v_reusejp_1727_;
}
v_reusejp_1727_:
{
return v___x_1728_;
}
}
}
else
{
lean_object* v_k_1731_; lean_object* v_v_1732_; lean_object* v___x_1733_; lean_object* v___x_1735_; 
lean_dec(v_size_1486_);
v_k_1731_ = lean_ctor_get(v___x_1642_, 0);
lean_inc(v_k_1731_);
v_v_1732_ = lean_ctor_get(v___x_1642_, 1);
lean_inc(v_v_1732_);
lean_dec_ref(v___x_1642_);
v___x_1733_ = lean_unsigned_to_nat(3u);
if (v_isShared_1641_ == 0)
{
lean_ctor_set(v___x_1640_, 4, v_r_1490_);
lean_ctor_set(v___x_1640_, 3, v_r_1490_);
lean_ctor_set(v___x_1640_, 2, v_v_1732_);
lean_ctor_set(v___x_1640_, 1, v_k_1731_);
lean_ctor_set(v___x_1640_, 0, v___x_1496_);
v___x_1735_ = v___x_1640_;
goto v_reusejp_1734_;
}
else
{
lean_object* v_reuseFailAlloc_1739_; 
v_reuseFailAlloc_1739_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1739_, 0, v___x_1496_);
lean_ctor_set(v_reuseFailAlloc_1739_, 1, v_k_1731_);
lean_ctor_set(v_reuseFailAlloc_1739_, 2, v_v_1732_);
lean_ctor_set(v_reuseFailAlloc_1739_, 3, v_r_1490_);
lean_ctor_set(v_reuseFailAlloc_1739_, 4, v_r_1490_);
v___x_1735_ = v_reuseFailAlloc_1739_;
goto v_reusejp_1734_;
}
v_reusejp_1734_:
{
lean_object* v___x_1737_; 
if (v_isShared_1719_ == 0)
{
lean_ctor_set(v___x_1718_, 4, v___x_1735_);
lean_ctor_set(v___x_1718_, 0, v___x_1733_);
v___x_1737_ = v___x_1718_;
goto v_reusejp_1736_;
}
else
{
lean_object* v_reuseFailAlloc_1738_; 
v_reuseFailAlloc_1738_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1738_, 0, v___x_1733_);
lean_ctor_set(v_reuseFailAlloc_1738_, 1, v_k_1487_);
lean_ctor_set(v_reuseFailAlloc_1738_, 2, v_v_1488_);
lean_ctor_set(v_reuseFailAlloc_1738_, 3, v_l_1489_);
lean_ctor_set(v_reuseFailAlloc_1738_, 4, v___x_1735_);
v___x_1737_ = v_reuseFailAlloc_1738_;
goto v_reusejp_1736_;
}
v_reusejp_1736_:
{
return v___x_1737_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_1490_))
{
lean_object* v___x_1747_; uint8_t v_isShared_1748_; uint8_t v_isSharedCheck_1770_; 
lean_inc(v_l_1489_);
lean_inc(v_v_1488_);
lean_inc(v_k_1487_);
v_isSharedCheck_1770_ = !lean_is_exclusive(v_l_1315_);
if (v_isSharedCheck_1770_ == 0)
{
lean_object* v_unused_1771_; lean_object* v_unused_1772_; lean_object* v_unused_1773_; lean_object* v_unused_1774_; lean_object* v_unused_1775_; 
v_unused_1771_ = lean_ctor_get(v_l_1315_, 4);
lean_dec(v_unused_1771_);
v_unused_1772_ = lean_ctor_get(v_l_1315_, 3);
lean_dec(v_unused_1772_);
v_unused_1773_ = lean_ctor_get(v_l_1315_, 2);
lean_dec(v_unused_1773_);
v_unused_1774_ = lean_ctor_get(v_l_1315_, 1);
lean_dec(v_unused_1774_);
v_unused_1775_ = lean_ctor_get(v_l_1315_, 0);
lean_dec(v_unused_1775_);
v___x_1747_ = v_l_1315_;
v_isShared_1748_ = v_isSharedCheck_1770_;
goto v_resetjp_1746_;
}
else
{
lean_dec(v_l_1315_);
v___x_1747_ = lean_box(0);
v_isShared_1748_ = v_isSharedCheck_1770_;
goto v_resetjp_1746_;
}
v_resetjp_1746_:
{
lean_object* v_k_1749_; lean_object* v_v_1750_; lean_object* v_k_1751_; lean_object* v_v_1752_; lean_object* v___x_1754_; uint8_t v_isShared_1755_; uint8_t v_isSharedCheck_1766_; 
v_k_1749_ = lean_ctor_get(v___x_1642_, 0);
lean_inc(v_k_1749_);
v_v_1750_ = lean_ctor_get(v___x_1642_, 1);
lean_inc(v_v_1750_);
lean_dec_ref(v___x_1642_);
v_k_1751_ = lean_ctor_get(v_r_1490_, 1);
v_v_1752_ = lean_ctor_get(v_r_1490_, 2);
v_isSharedCheck_1766_ = !lean_is_exclusive(v_r_1490_);
if (v_isSharedCheck_1766_ == 0)
{
lean_object* v_unused_1767_; lean_object* v_unused_1768_; lean_object* v_unused_1769_; 
v_unused_1767_ = lean_ctor_get(v_r_1490_, 4);
lean_dec(v_unused_1767_);
v_unused_1768_ = lean_ctor_get(v_r_1490_, 3);
lean_dec(v_unused_1768_);
v_unused_1769_ = lean_ctor_get(v_r_1490_, 0);
lean_dec(v_unused_1769_);
v___x_1754_ = v_r_1490_;
v_isShared_1755_ = v_isSharedCheck_1766_;
goto v_resetjp_1753_;
}
else
{
lean_inc(v_v_1752_);
lean_inc(v_k_1751_);
lean_dec(v_r_1490_);
v___x_1754_ = lean_box(0);
v_isShared_1755_ = v_isSharedCheck_1766_;
goto v_resetjp_1753_;
}
v_resetjp_1753_:
{
lean_object* v___x_1756_; lean_object* v___x_1758_; 
v___x_1756_ = lean_unsigned_to_nat(3u);
if (v_isShared_1755_ == 0)
{
lean_ctor_set(v___x_1754_, 4, v_l_1489_);
lean_ctor_set(v___x_1754_, 3, v_l_1489_);
lean_ctor_set(v___x_1754_, 2, v_v_1488_);
lean_ctor_set(v___x_1754_, 1, v_k_1487_);
lean_ctor_set(v___x_1754_, 0, v___x_1496_);
v___x_1758_ = v___x_1754_;
goto v_reusejp_1757_;
}
else
{
lean_object* v_reuseFailAlloc_1765_; 
v_reuseFailAlloc_1765_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1765_, 0, v___x_1496_);
lean_ctor_set(v_reuseFailAlloc_1765_, 1, v_k_1487_);
lean_ctor_set(v_reuseFailAlloc_1765_, 2, v_v_1488_);
lean_ctor_set(v_reuseFailAlloc_1765_, 3, v_l_1489_);
lean_ctor_set(v_reuseFailAlloc_1765_, 4, v_l_1489_);
v___x_1758_ = v_reuseFailAlloc_1765_;
goto v_reusejp_1757_;
}
v_reusejp_1757_:
{
lean_object* v___x_1760_; 
if (v_isShared_1641_ == 0)
{
lean_ctor_set(v___x_1640_, 4, v_l_1489_);
lean_ctor_set(v___x_1640_, 3, v_l_1489_);
lean_ctor_set(v___x_1640_, 2, v_v_1750_);
lean_ctor_set(v___x_1640_, 1, v_k_1749_);
lean_ctor_set(v___x_1640_, 0, v___x_1496_);
v___x_1760_ = v___x_1640_;
goto v_reusejp_1759_;
}
else
{
lean_object* v_reuseFailAlloc_1764_; 
v_reuseFailAlloc_1764_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1764_, 0, v___x_1496_);
lean_ctor_set(v_reuseFailAlloc_1764_, 1, v_k_1749_);
lean_ctor_set(v_reuseFailAlloc_1764_, 2, v_v_1750_);
lean_ctor_set(v_reuseFailAlloc_1764_, 3, v_l_1489_);
lean_ctor_set(v_reuseFailAlloc_1764_, 4, v_l_1489_);
v___x_1760_ = v_reuseFailAlloc_1764_;
goto v_reusejp_1759_;
}
v_reusejp_1759_:
{
lean_object* v___x_1762_; 
if (v_isShared_1748_ == 0)
{
lean_ctor_set(v___x_1747_, 4, v___x_1760_);
lean_ctor_set(v___x_1747_, 3, v___x_1758_);
lean_ctor_set(v___x_1747_, 2, v_v_1752_);
lean_ctor_set(v___x_1747_, 1, v_k_1751_);
lean_ctor_set(v___x_1747_, 0, v___x_1756_);
v___x_1762_ = v___x_1747_;
goto v_reusejp_1761_;
}
else
{
lean_object* v_reuseFailAlloc_1763_; 
v_reuseFailAlloc_1763_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1763_, 0, v___x_1756_);
lean_ctor_set(v_reuseFailAlloc_1763_, 1, v_k_1751_);
lean_ctor_set(v_reuseFailAlloc_1763_, 2, v_v_1752_);
lean_ctor_set(v_reuseFailAlloc_1763_, 3, v___x_1758_);
lean_ctor_set(v_reuseFailAlloc_1763_, 4, v___x_1760_);
v___x_1762_ = v_reuseFailAlloc_1763_;
goto v_reusejp_1761_;
}
v_reusejp_1761_:
{
return v___x_1762_;
}
}
}
}
}
}
else
{
lean_object* v_k_1776_; lean_object* v_v_1777_; lean_object* v___x_1778_; lean_object* v___x_1780_; 
v_k_1776_ = lean_ctor_get(v___x_1642_, 0);
lean_inc(v_k_1776_);
v_v_1777_ = lean_ctor_get(v___x_1642_, 1);
lean_inc(v_v_1777_);
lean_dec_ref(v___x_1642_);
v___x_1778_ = lean_unsigned_to_nat(2u);
if (v_isShared_1641_ == 0)
{
lean_ctor_set(v___x_1640_, 4, v_r_1490_);
lean_ctor_set(v___x_1640_, 3, v_l_1315_);
lean_ctor_set(v___x_1640_, 2, v_v_1777_);
lean_ctor_set(v___x_1640_, 1, v_k_1776_);
lean_ctor_set(v___x_1640_, 0, v___x_1778_);
v___x_1780_ = v___x_1640_;
goto v_reusejp_1779_;
}
else
{
lean_object* v_reuseFailAlloc_1781_; 
v_reuseFailAlloc_1781_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1781_, 0, v___x_1778_);
lean_ctor_set(v_reuseFailAlloc_1781_, 1, v_k_1776_);
lean_ctor_set(v_reuseFailAlloc_1781_, 2, v_v_1777_);
lean_ctor_set(v_reuseFailAlloc_1781_, 3, v_l_1315_);
lean_ctor_set(v_reuseFailAlloc_1781_, 4, v_r_1490_);
v___x_1780_ = v_reuseFailAlloc_1781_;
goto v_reusejp_1779_;
}
v_reusejp_1779_:
{
return v___x_1780_;
}
}
}
}
}
}
}
else
{
return v_l_1315_;
}
}
else
{
return v_r_1316_;
}
}
case 2:
{
lean_object* v_impl_1788_; lean_object* v___x_1789_; 
v_impl_1788_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg(v_k_1311_, v_r_1316_);
v___x_1789_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_1788_))
{
if (!lean_is_scalar(v_l_1315_))
{
lean_object* v_size_1790_; lean_object* v_size_1791_; lean_object* v_k_1792_; lean_object* v_v_1793_; lean_object* v_l_1794_; lean_object* v_r_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; uint8_t v___x_1798_; 
v_size_1790_ = lean_ctor_get(v_impl_1788_, 0);
v_size_1791_ = lean_ctor_get(v_l_1315_, 0);
v_k_1792_ = lean_ctor_get(v_l_1315_, 1);
v_v_1793_ = lean_ctor_get(v_l_1315_, 2);
v_l_1794_ = lean_ctor_get(v_l_1315_, 3);
v_r_1795_ = lean_ctor_get(v_l_1315_, 4);
lean_inc(v_r_1795_);
v___x_1796_ = lean_unsigned_to_nat(3u);
v___x_1797_ = lean_nat_mul(v___x_1796_, v_size_1790_);
v___x_1798_ = lean_nat_dec_lt(v___x_1797_, v_size_1791_);
lean_dec(v___x_1797_);
if (v___x_1798_ == 0)
{
lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1802_; 
lean_dec(v_r_1795_);
v___x_1799_ = lean_nat_add(v___x_1789_, v_size_1791_);
v___x_1800_ = lean_nat_add(v___x_1799_, v_size_1790_);
lean_dec(v___x_1799_);
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 4, v_impl_1788_);
lean_ctor_set(v___x_1318_, 0, v___x_1800_);
v___x_1802_ = v___x_1318_;
goto v_reusejp_1801_;
}
else
{
lean_object* v_reuseFailAlloc_1803_; 
v_reuseFailAlloc_1803_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1803_, 0, v___x_1800_);
lean_ctor_set(v_reuseFailAlloc_1803_, 1, v_k_1313_);
lean_ctor_set(v_reuseFailAlloc_1803_, 2, v_v_1314_);
lean_ctor_set(v_reuseFailAlloc_1803_, 3, v_l_1315_);
lean_ctor_set(v_reuseFailAlloc_1803_, 4, v_impl_1788_);
v___x_1802_ = v_reuseFailAlloc_1803_;
goto v_reusejp_1801_;
}
v_reusejp_1801_:
{
return v___x_1802_;
}
}
else
{
lean_object* v___x_1805_; uint8_t v_isShared_1806_; uint8_t v_isSharedCheck_1860_; 
lean_inc(v_l_1794_);
lean_inc(v_v_1793_);
lean_inc(v_k_1792_);
lean_inc(v_size_1791_);
v_isSharedCheck_1860_ = !lean_is_exclusive(v_l_1315_);
if (v_isSharedCheck_1860_ == 0)
{
lean_object* v_unused_1861_; lean_object* v_unused_1862_; lean_object* v_unused_1863_; lean_object* v_unused_1864_; lean_object* v_unused_1865_; 
v_unused_1861_ = lean_ctor_get(v_l_1315_, 4);
lean_dec(v_unused_1861_);
v_unused_1862_ = lean_ctor_get(v_l_1315_, 3);
lean_dec(v_unused_1862_);
v_unused_1863_ = lean_ctor_get(v_l_1315_, 2);
lean_dec(v_unused_1863_);
v_unused_1864_ = lean_ctor_get(v_l_1315_, 1);
lean_dec(v_unused_1864_);
v_unused_1865_ = lean_ctor_get(v_l_1315_, 0);
lean_dec(v_unused_1865_);
v___x_1805_ = v_l_1315_;
v_isShared_1806_ = v_isSharedCheck_1860_;
goto v_resetjp_1804_;
}
else
{
lean_dec(v_l_1315_);
v___x_1805_ = lean_box(0);
v_isShared_1806_ = v_isSharedCheck_1860_;
goto v_resetjp_1804_;
}
v_resetjp_1804_:
{
lean_object* v_size_1807_; lean_object* v_size_1808_; lean_object* v_k_1809_; lean_object* v_v_1810_; lean_object* v_l_1811_; lean_object* v_r_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; uint8_t v___x_1815_; 
v_size_1807_ = lean_ctor_get(v_l_1794_, 0);
v_size_1808_ = lean_ctor_get(v_r_1795_, 0);
v_k_1809_ = lean_ctor_get(v_r_1795_, 1);
v_v_1810_ = lean_ctor_get(v_r_1795_, 2);
v_l_1811_ = lean_ctor_get(v_r_1795_, 3);
v_r_1812_ = lean_ctor_get(v_r_1795_, 4);
v___x_1813_ = lean_unsigned_to_nat(2u);
v___x_1814_ = lean_nat_mul(v___x_1813_, v_size_1807_);
v___x_1815_ = lean_nat_dec_lt(v_size_1808_, v___x_1814_);
lean_dec(v___x_1814_);
if (v___x_1815_ == 0)
{
lean_object* v___x_1817_; uint8_t v_isShared_1818_; uint8_t v_isSharedCheck_1844_; 
lean_inc(v_r_1812_);
lean_inc(v_l_1811_);
lean_inc(v_v_1810_);
lean_inc(v_k_1809_);
v_isSharedCheck_1844_ = !lean_is_exclusive(v_r_1795_);
if (v_isSharedCheck_1844_ == 0)
{
lean_object* v_unused_1845_; lean_object* v_unused_1846_; lean_object* v_unused_1847_; lean_object* v_unused_1848_; lean_object* v_unused_1849_; 
v_unused_1845_ = lean_ctor_get(v_r_1795_, 4);
lean_dec(v_unused_1845_);
v_unused_1846_ = lean_ctor_get(v_r_1795_, 3);
lean_dec(v_unused_1846_);
v_unused_1847_ = lean_ctor_get(v_r_1795_, 2);
lean_dec(v_unused_1847_);
v_unused_1848_ = lean_ctor_get(v_r_1795_, 1);
lean_dec(v_unused_1848_);
v_unused_1849_ = lean_ctor_get(v_r_1795_, 0);
lean_dec(v_unused_1849_);
v___x_1817_ = v_r_1795_;
v_isShared_1818_ = v_isSharedCheck_1844_;
goto v_resetjp_1816_;
}
else
{
lean_dec(v_r_1795_);
v___x_1817_ = lean_box(0);
v_isShared_1818_ = v_isSharedCheck_1844_;
goto v_resetjp_1816_;
}
v_resetjp_1816_:
{
lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v___y_1822_; lean_object* v___y_1823_; lean_object* v___y_1824_; lean_object* v___x_1832_; lean_object* v___y_1834_; 
v___x_1819_ = lean_nat_add(v___x_1789_, v_size_1791_);
lean_dec(v_size_1791_);
v___x_1820_ = lean_nat_add(v___x_1819_, v_size_1790_);
lean_dec(v___x_1819_);
v___x_1832_ = lean_nat_add(v___x_1789_, v_size_1807_);
if (!lean_is_scalar(v_l_1811_))
{
lean_object* v_size_1842_; 
v_size_1842_ = lean_ctor_get(v_l_1811_, 0);
lean_inc(v_size_1842_);
v___y_1834_ = v_size_1842_;
goto v___jp_1833_;
}
else
{
lean_object* v___x_1843_; 
v___x_1843_ = lean_unsigned_to_nat(0u);
v___y_1834_ = v___x_1843_;
goto v___jp_1833_;
}
v___jp_1821_:
{
lean_object* v___x_1825_; lean_object* v___x_1827_; 
v___x_1825_ = lean_nat_add(v___y_1823_, v___y_1824_);
lean_dec(v___y_1824_);
lean_dec(v___y_1823_);
if (v_isShared_1818_ == 0)
{
lean_ctor_set(v___x_1817_, 4, v_impl_1788_);
lean_ctor_set(v___x_1817_, 3, v_r_1812_);
lean_ctor_set(v___x_1817_, 2, v_v_1314_);
lean_ctor_set(v___x_1817_, 1, v_k_1313_);
lean_ctor_set(v___x_1817_, 0, v___x_1825_);
v___x_1827_ = v___x_1817_;
goto v_reusejp_1826_;
}
else
{
lean_object* v_reuseFailAlloc_1831_; 
v_reuseFailAlloc_1831_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1831_, 0, v___x_1825_);
lean_ctor_set(v_reuseFailAlloc_1831_, 1, v_k_1313_);
lean_ctor_set(v_reuseFailAlloc_1831_, 2, v_v_1314_);
lean_ctor_set(v_reuseFailAlloc_1831_, 3, v_r_1812_);
lean_ctor_set(v_reuseFailAlloc_1831_, 4, v_impl_1788_);
v___x_1827_ = v_reuseFailAlloc_1831_;
goto v_reusejp_1826_;
}
v_reusejp_1826_:
{
lean_object* v___x_1829_; 
if (v_isShared_1806_ == 0)
{
lean_ctor_set(v___x_1805_, 4, v___x_1827_);
lean_ctor_set(v___x_1805_, 3, v___y_1822_);
lean_ctor_set(v___x_1805_, 2, v_v_1810_);
lean_ctor_set(v___x_1805_, 1, v_k_1809_);
lean_ctor_set(v___x_1805_, 0, v___x_1820_);
v___x_1829_ = v___x_1805_;
goto v_reusejp_1828_;
}
else
{
lean_object* v_reuseFailAlloc_1830_; 
v_reuseFailAlloc_1830_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1830_, 0, v___x_1820_);
lean_ctor_set(v_reuseFailAlloc_1830_, 1, v_k_1809_);
lean_ctor_set(v_reuseFailAlloc_1830_, 2, v_v_1810_);
lean_ctor_set(v_reuseFailAlloc_1830_, 3, v___y_1822_);
lean_ctor_set(v_reuseFailAlloc_1830_, 4, v___x_1827_);
v___x_1829_ = v_reuseFailAlloc_1830_;
goto v_reusejp_1828_;
}
v_reusejp_1828_:
{
return v___x_1829_;
}
}
}
v___jp_1833_:
{
lean_object* v___x_1835_; lean_object* v___x_1837_; 
v___x_1835_ = lean_nat_add(v___x_1832_, v___y_1834_);
lean_dec(v___y_1834_);
lean_dec(v___x_1832_);
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 4, v_l_1811_);
lean_ctor_set(v___x_1318_, 3, v_l_1794_);
lean_ctor_set(v___x_1318_, 2, v_v_1793_);
lean_ctor_set(v___x_1318_, 1, v_k_1792_);
lean_ctor_set(v___x_1318_, 0, v___x_1835_);
v___x_1837_ = v___x_1318_;
goto v_reusejp_1836_;
}
else
{
lean_object* v_reuseFailAlloc_1841_; 
v_reuseFailAlloc_1841_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1841_, 0, v___x_1835_);
lean_ctor_set(v_reuseFailAlloc_1841_, 1, v_k_1792_);
lean_ctor_set(v_reuseFailAlloc_1841_, 2, v_v_1793_);
lean_ctor_set(v_reuseFailAlloc_1841_, 3, v_l_1794_);
lean_ctor_set(v_reuseFailAlloc_1841_, 4, v_l_1811_);
v___x_1837_ = v_reuseFailAlloc_1841_;
goto v_reusejp_1836_;
}
v_reusejp_1836_:
{
lean_object* v___x_1838_; 
v___x_1838_ = lean_nat_add(v___x_1789_, v_size_1790_);
if (!lean_is_scalar(v_r_1812_))
{
lean_object* v_size_1839_; 
v_size_1839_ = lean_ctor_get(v_r_1812_, 0);
lean_inc(v_size_1839_);
v___y_1822_ = v___x_1837_;
v___y_1823_ = v___x_1838_;
v___y_1824_ = v_size_1839_;
goto v___jp_1821_;
}
else
{
lean_object* v___x_1840_; 
v___x_1840_ = lean_unsigned_to_nat(0u);
v___y_1822_ = v___x_1837_;
v___y_1823_ = v___x_1838_;
v___y_1824_ = v___x_1840_;
goto v___jp_1821_;
}
}
}
}
}
else
{
lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1855_; 
v___x_1850_ = lean_nat_add(v___x_1789_, v_size_1791_);
lean_dec(v_size_1791_);
v___x_1851_ = lean_nat_add(v___x_1850_, v_size_1790_);
lean_dec(v___x_1850_);
v___x_1852_ = lean_nat_add(v___x_1789_, v_size_1790_);
v___x_1853_ = lean_nat_add(v___x_1852_, v_size_1808_);
lean_dec(v___x_1852_);
if (v_isShared_1806_ == 0)
{
lean_ctor_set(v___x_1805_, 4, v_impl_1788_);
lean_ctor_set(v___x_1805_, 3, v_r_1795_);
lean_ctor_set(v___x_1805_, 2, v_v_1314_);
lean_ctor_set(v___x_1805_, 1, v_k_1313_);
lean_ctor_set(v___x_1805_, 0, v___x_1853_);
v___x_1855_ = v___x_1805_;
goto v_reusejp_1854_;
}
else
{
lean_object* v_reuseFailAlloc_1859_; 
v_reuseFailAlloc_1859_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1859_, 0, v___x_1853_);
lean_ctor_set(v_reuseFailAlloc_1859_, 1, v_k_1313_);
lean_ctor_set(v_reuseFailAlloc_1859_, 2, v_v_1314_);
lean_ctor_set(v_reuseFailAlloc_1859_, 3, v_r_1795_);
lean_ctor_set(v_reuseFailAlloc_1859_, 4, v_impl_1788_);
v___x_1855_ = v_reuseFailAlloc_1859_;
goto v_reusejp_1854_;
}
v_reusejp_1854_:
{
lean_object* v___x_1857_; 
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 4, v___x_1855_);
lean_ctor_set(v___x_1318_, 3, v_l_1794_);
lean_ctor_set(v___x_1318_, 2, v_v_1793_);
lean_ctor_set(v___x_1318_, 1, v_k_1792_);
lean_ctor_set(v___x_1318_, 0, v___x_1851_);
v___x_1857_ = v___x_1318_;
goto v_reusejp_1856_;
}
else
{
lean_object* v_reuseFailAlloc_1858_; 
v_reuseFailAlloc_1858_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1858_, 0, v___x_1851_);
lean_ctor_set(v_reuseFailAlloc_1858_, 1, v_k_1792_);
lean_ctor_set(v_reuseFailAlloc_1858_, 2, v_v_1793_);
lean_ctor_set(v_reuseFailAlloc_1858_, 3, v_l_1794_);
lean_ctor_set(v_reuseFailAlloc_1858_, 4, v___x_1855_);
v___x_1857_ = v_reuseFailAlloc_1858_;
goto v_reusejp_1856_;
}
v_reusejp_1856_:
{
return v___x_1857_;
}
}
}
}
}
}
else
{
lean_object* v_size_1866_; lean_object* v___x_1867_; lean_object* v___x_1869_; 
v_size_1866_ = lean_ctor_get(v_impl_1788_, 0);
v___x_1867_ = lean_nat_add(v___x_1789_, v_size_1866_);
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 4, v_impl_1788_);
lean_ctor_set(v___x_1318_, 0, v___x_1867_);
v___x_1869_ = v___x_1318_;
goto v_reusejp_1868_;
}
else
{
lean_object* v_reuseFailAlloc_1870_; 
v_reuseFailAlloc_1870_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1870_, 0, v___x_1867_);
lean_ctor_set(v_reuseFailAlloc_1870_, 1, v_k_1313_);
lean_ctor_set(v_reuseFailAlloc_1870_, 2, v_v_1314_);
lean_ctor_set(v_reuseFailAlloc_1870_, 3, v_l_1315_);
lean_ctor_set(v_reuseFailAlloc_1870_, 4, v_impl_1788_);
v___x_1869_ = v_reuseFailAlloc_1870_;
goto v_reusejp_1868_;
}
v_reusejp_1868_:
{
return v___x_1869_;
}
}
}
else
{
if (!lean_is_scalar(v_l_1315_))
{
lean_object* v_l_1871_; 
v_l_1871_ = lean_ctor_get(v_l_1315_, 3);
if (!lean_is_scalar(v_l_1871_))
{
lean_object* v_r_1872_; 
lean_inc_ref(v_l_1871_);
v_r_1872_ = lean_ctor_get(v_l_1315_, 4);
lean_inc(v_r_1872_);
if (!lean_is_scalar(v_r_1872_))
{
lean_object* v_size_1873_; lean_object* v_k_1874_; lean_object* v_v_1875_; lean_object* v___x_1877_; uint8_t v_isShared_1878_; uint8_t v_isSharedCheck_1888_; 
v_size_1873_ = lean_ctor_get(v_l_1315_, 0);
v_k_1874_ = lean_ctor_get(v_l_1315_, 1);
v_v_1875_ = lean_ctor_get(v_l_1315_, 2);
v_isSharedCheck_1888_ = !lean_is_exclusive(v_l_1315_);
if (v_isSharedCheck_1888_ == 0)
{
lean_object* v_unused_1889_; lean_object* v_unused_1890_; 
v_unused_1889_ = lean_ctor_get(v_l_1315_, 4);
lean_dec(v_unused_1889_);
v_unused_1890_ = lean_ctor_get(v_l_1315_, 3);
lean_dec(v_unused_1890_);
v___x_1877_ = v_l_1315_;
v_isShared_1878_ = v_isSharedCheck_1888_;
goto v_resetjp_1876_;
}
else
{
lean_inc(v_v_1875_);
lean_inc(v_k_1874_);
lean_inc(v_size_1873_);
lean_dec(v_l_1315_);
v___x_1877_ = lean_box(0);
v_isShared_1878_ = v_isSharedCheck_1888_;
goto v_resetjp_1876_;
}
v_resetjp_1876_:
{
lean_object* v_size_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1883_; 
v_size_1879_ = lean_ctor_get(v_r_1872_, 0);
v___x_1880_ = lean_nat_add(v___x_1789_, v_size_1873_);
lean_dec(v_size_1873_);
v___x_1881_ = lean_nat_add(v___x_1789_, v_size_1879_);
if (v_isShared_1878_ == 0)
{
lean_ctor_set(v___x_1877_, 4, v_impl_1788_);
lean_ctor_set(v___x_1877_, 3, v_r_1872_);
lean_ctor_set(v___x_1877_, 2, v_v_1314_);
lean_ctor_set(v___x_1877_, 1, v_k_1313_);
lean_ctor_set(v___x_1877_, 0, v___x_1881_);
v___x_1883_ = v___x_1877_;
goto v_reusejp_1882_;
}
else
{
lean_object* v_reuseFailAlloc_1887_; 
v_reuseFailAlloc_1887_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1887_, 0, v___x_1881_);
lean_ctor_set(v_reuseFailAlloc_1887_, 1, v_k_1313_);
lean_ctor_set(v_reuseFailAlloc_1887_, 2, v_v_1314_);
lean_ctor_set(v_reuseFailAlloc_1887_, 3, v_r_1872_);
lean_ctor_set(v_reuseFailAlloc_1887_, 4, v_impl_1788_);
v___x_1883_ = v_reuseFailAlloc_1887_;
goto v_reusejp_1882_;
}
v_reusejp_1882_:
{
lean_object* v___x_1885_; 
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 4, v___x_1883_);
lean_ctor_set(v___x_1318_, 3, v_l_1871_);
lean_ctor_set(v___x_1318_, 2, v_v_1875_);
lean_ctor_set(v___x_1318_, 1, v_k_1874_);
lean_ctor_set(v___x_1318_, 0, v___x_1880_);
v___x_1885_ = v___x_1318_;
goto v_reusejp_1884_;
}
else
{
lean_object* v_reuseFailAlloc_1886_; 
v_reuseFailAlloc_1886_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1886_, 0, v___x_1880_);
lean_ctor_set(v_reuseFailAlloc_1886_, 1, v_k_1874_);
lean_ctor_set(v_reuseFailAlloc_1886_, 2, v_v_1875_);
lean_ctor_set(v_reuseFailAlloc_1886_, 3, v_l_1871_);
lean_ctor_set(v_reuseFailAlloc_1886_, 4, v___x_1883_);
v___x_1885_ = v_reuseFailAlloc_1886_;
goto v_reusejp_1884_;
}
v_reusejp_1884_:
{
return v___x_1885_;
}
}
}
}
else
{
lean_object* v_k_1891_; lean_object* v_v_1892_; lean_object* v___x_1894_; uint8_t v_isShared_1895_; uint8_t v_isSharedCheck_1903_; 
v_k_1891_ = lean_ctor_get(v_l_1315_, 1);
v_v_1892_ = lean_ctor_get(v_l_1315_, 2);
v_isSharedCheck_1903_ = !lean_is_exclusive(v_l_1315_);
if (v_isSharedCheck_1903_ == 0)
{
lean_object* v_unused_1904_; lean_object* v_unused_1905_; lean_object* v_unused_1906_; 
v_unused_1904_ = lean_ctor_get(v_l_1315_, 4);
lean_dec(v_unused_1904_);
v_unused_1905_ = lean_ctor_get(v_l_1315_, 3);
lean_dec(v_unused_1905_);
v_unused_1906_ = lean_ctor_get(v_l_1315_, 0);
lean_dec(v_unused_1906_);
v___x_1894_ = v_l_1315_;
v_isShared_1895_ = v_isSharedCheck_1903_;
goto v_resetjp_1893_;
}
else
{
lean_inc(v_v_1892_);
lean_inc(v_k_1891_);
lean_dec(v_l_1315_);
v___x_1894_ = lean_box(0);
v_isShared_1895_ = v_isSharedCheck_1903_;
goto v_resetjp_1893_;
}
v_resetjp_1893_:
{
lean_object* v___x_1896_; lean_object* v___x_1898_; 
v___x_1896_ = lean_unsigned_to_nat(3u);
if (v_isShared_1895_ == 0)
{
lean_ctor_set(v___x_1894_, 3, v_r_1872_);
lean_ctor_set(v___x_1894_, 2, v_v_1314_);
lean_ctor_set(v___x_1894_, 1, v_k_1313_);
lean_ctor_set(v___x_1894_, 0, v___x_1789_);
v___x_1898_ = v___x_1894_;
goto v_reusejp_1897_;
}
else
{
lean_object* v_reuseFailAlloc_1902_; 
v_reuseFailAlloc_1902_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1902_, 0, v___x_1789_);
lean_ctor_set(v_reuseFailAlloc_1902_, 1, v_k_1313_);
lean_ctor_set(v_reuseFailAlloc_1902_, 2, v_v_1314_);
lean_ctor_set(v_reuseFailAlloc_1902_, 3, v_r_1872_);
lean_ctor_set(v_reuseFailAlloc_1902_, 4, v_r_1872_);
v___x_1898_ = v_reuseFailAlloc_1902_;
goto v_reusejp_1897_;
}
v_reusejp_1897_:
{
lean_object* v___x_1900_; 
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 4, v___x_1898_);
lean_ctor_set(v___x_1318_, 3, v_l_1871_);
lean_ctor_set(v___x_1318_, 2, v_v_1892_);
lean_ctor_set(v___x_1318_, 1, v_k_1891_);
lean_ctor_set(v___x_1318_, 0, v___x_1896_);
v___x_1900_ = v___x_1318_;
goto v_reusejp_1899_;
}
else
{
lean_object* v_reuseFailAlloc_1901_; 
v_reuseFailAlloc_1901_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1901_, 0, v___x_1896_);
lean_ctor_set(v_reuseFailAlloc_1901_, 1, v_k_1891_);
lean_ctor_set(v_reuseFailAlloc_1901_, 2, v_v_1892_);
lean_ctor_set(v_reuseFailAlloc_1901_, 3, v_l_1871_);
lean_ctor_set(v_reuseFailAlloc_1901_, 4, v___x_1898_);
v___x_1900_ = v_reuseFailAlloc_1901_;
goto v_reusejp_1899_;
}
v_reusejp_1899_:
{
return v___x_1900_;
}
}
}
}
}
else
{
lean_object* v_r_1907_; 
v_r_1907_ = lean_ctor_get(v_l_1315_, 4);
lean_inc(v_r_1907_);
if (!lean_is_scalar(v_r_1907_))
{
lean_object* v_k_1908_; lean_object* v_v_1909_; lean_object* v___x_1911_; uint8_t v_isShared_1912_; uint8_t v_isSharedCheck_1932_; 
lean_inc(v_l_1871_);
v_k_1908_ = lean_ctor_get(v_l_1315_, 1);
v_v_1909_ = lean_ctor_get(v_l_1315_, 2);
v_isSharedCheck_1932_ = !lean_is_exclusive(v_l_1315_);
if (v_isSharedCheck_1932_ == 0)
{
lean_object* v_unused_1933_; lean_object* v_unused_1934_; lean_object* v_unused_1935_; 
v_unused_1933_ = lean_ctor_get(v_l_1315_, 4);
lean_dec(v_unused_1933_);
v_unused_1934_ = lean_ctor_get(v_l_1315_, 3);
lean_dec(v_unused_1934_);
v_unused_1935_ = lean_ctor_get(v_l_1315_, 0);
lean_dec(v_unused_1935_);
v___x_1911_ = v_l_1315_;
v_isShared_1912_ = v_isSharedCheck_1932_;
goto v_resetjp_1910_;
}
else
{
lean_inc(v_v_1909_);
lean_inc(v_k_1908_);
lean_dec(v_l_1315_);
v___x_1911_ = lean_box(0);
v_isShared_1912_ = v_isSharedCheck_1932_;
goto v_resetjp_1910_;
}
v_resetjp_1910_:
{
lean_object* v_k_1913_; lean_object* v_v_1914_; lean_object* v___x_1916_; uint8_t v_isShared_1917_; uint8_t v_isSharedCheck_1928_; 
v_k_1913_ = lean_ctor_get(v_r_1907_, 1);
v_v_1914_ = lean_ctor_get(v_r_1907_, 2);
v_isSharedCheck_1928_ = !lean_is_exclusive(v_r_1907_);
if (v_isSharedCheck_1928_ == 0)
{
lean_object* v_unused_1929_; lean_object* v_unused_1930_; lean_object* v_unused_1931_; 
v_unused_1929_ = lean_ctor_get(v_r_1907_, 4);
lean_dec(v_unused_1929_);
v_unused_1930_ = lean_ctor_get(v_r_1907_, 3);
lean_dec(v_unused_1930_);
v_unused_1931_ = lean_ctor_get(v_r_1907_, 0);
lean_dec(v_unused_1931_);
v___x_1916_ = v_r_1907_;
v_isShared_1917_ = v_isSharedCheck_1928_;
goto v_resetjp_1915_;
}
else
{
lean_inc(v_v_1914_);
lean_inc(v_k_1913_);
lean_dec(v_r_1907_);
v___x_1916_ = lean_box(0);
v_isShared_1917_ = v_isSharedCheck_1928_;
goto v_resetjp_1915_;
}
v_resetjp_1915_:
{
lean_object* v___x_1918_; lean_object* v___x_1920_; 
v___x_1918_ = lean_unsigned_to_nat(3u);
if (v_isShared_1917_ == 0)
{
lean_ctor_set(v___x_1916_, 4, v_l_1871_);
lean_ctor_set(v___x_1916_, 3, v_l_1871_);
lean_ctor_set(v___x_1916_, 2, v_v_1909_);
lean_ctor_set(v___x_1916_, 1, v_k_1908_);
lean_ctor_set(v___x_1916_, 0, v___x_1789_);
v___x_1920_ = v___x_1916_;
goto v_reusejp_1919_;
}
else
{
lean_object* v_reuseFailAlloc_1927_; 
v_reuseFailAlloc_1927_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1927_, 0, v___x_1789_);
lean_ctor_set(v_reuseFailAlloc_1927_, 1, v_k_1908_);
lean_ctor_set(v_reuseFailAlloc_1927_, 2, v_v_1909_);
lean_ctor_set(v_reuseFailAlloc_1927_, 3, v_l_1871_);
lean_ctor_set(v_reuseFailAlloc_1927_, 4, v_l_1871_);
v___x_1920_ = v_reuseFailAlloc_1927_;
goto v_reusejp_1919_;
}
v_reusejp_1919_:
{
lean_object* v___x_1922_; 
if (v_isShared_1912_ == 0)
{
lean_ctor_set(v___x_1911_, 4, v_l_1871_);
lean_ctor_set(v___x_1911_, 2, v_v_1314_);
lean_ctor_set(v___x_1911_, 1, v_k_1313_);
lean_ctor_set(v___x_1911_, 0, v___x_1789_);
v___x_1922_ = v___x_1911_;
goto v_reusejp_1921_;
}
else
{
lean_object* v_reuseFailAlloc_1926_; 
v_reuseFailAlloc_1926_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1926_, 0, v___x_1789_);
lean_ctor_set(v_reuseFailAlloc_1926_, 1, v_k_1313_);
lean_ctor_set(v_reuseFailAlloc_1926_, 2, v_v_1314_);
lean_ctor_set(v_reuseFailAlloc_1926_, 3, v_l_1871_);
lean_ctor_set(v_reuseFailAlloc_1926_, 4, v_l_1871_);
v___x_1922_ = v_reuseFailAlloc_1926_;
goto v_reusejp_1921_;
}
v_reusejp_1921_:
{
lean_object* v___x_1924_; 
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 4, v___x_1922_);
lean_ctor_set(v___x_1318_, 3, v___x_1920_);
lean_ctor_set(v___x_1318_, 2, v_v_1914_);
lean_ctor_set(v___x_1318_, 1, v_k_1913_);
lean_ctor_set(v___x_1318_, 0, v___x_1918_);
v___x_1924_ = v___x_1318_;
goto v_reusejp_1923_;
}
else
{
lean_object* v_reuseFailAlloc_1925_; 
v_reuseFailAlloc_1925_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1925_, 0, v___x_1918_);
lean_ctor_set(v_reuseFailAlloc_1925_, 1, v_k_1913_);
lean_ctor_set(v_reuseFailAlloc_1925_, 2, v_v_1914_);
lean_ctor_set(v_reuseFailAlloc_1925_, 3, v___x_1920_);
lean_ctor_set(v_reuseFailAlloc_1925_, 4, v___x_1922_);
v___x_1924_ = v_reuseFailAlloc_1925_;
goto v_reusejp_1923_;
}
v_reusejp_1923_:
{
return v___x_1924_;
}
}
}
}
}
}
else
{
lean_object* v___x_1936_; lean_object* v___x_1938_; 
v___x_1936_ = lean_unsigned_to_nat(2u);
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 4, v_r_1907_);
lean_ctor_set(v___x_1318_, 0, v___x_1936_);
v___x_1938_ = v___x_1318_;
goto v_reusejp_1937_;
}
else
{
lean_object* v_reuseFailAlloc_1939_; 
v_reuseFailAlloc_1939_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1939_, 0, v___x_1936_);
lean_ctor_set(v_reuseFailAlloc_1939_, 1, v_k_1313_);
lean_ctor_set(v_reuseFailAlloc_1939_, 2, v_v_1314_);
lean_ctor_set(v_reuseFailAlloc_1939_, 3, v_l_1315_);
lean_ctor_set(v_reuseFailAlloc_1939_, 4, v_r_1907_);
v___x_1938_ = v_reuseFailAlloc_1939_;
goto v_reusejp_1937_;
}
v_reusejp_1937_:
{
return v___x_1938_;
}
}
}
}
else
{
lean_object* v___x_1941_; 
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 4, v_l_1315_);
lean_ctor_set(v___x_1318_, 0, v___x_1789_);
v___x_1941_ = v___x_1318_;
goto v_reusejp_1940_;
}
else
{
lean_object* v_reuseFailAlloc_1942_; 
v_reuseFailAlloc_1942_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1942_, 0, v___x_1789_);
lean_ctor_set(v_reuseFailAlloc_1942_, 1, v_k_1313_);
lean_ctor_set(v_reuseFailAlloc_1942_, 2, v_v_1314_);
lean_ctor_set(v_reuseFailAlloc_1942_, 3, v_l_1315_);
lean_ctor_set(v_reuseFailAlloc_1942_, 4, v_l_1315_);
v___x_1941_ = v_reuseFailAlloc_1942_;
goto v_reusejp_1940_;
}
v_reusejp_1940_:
{
return v___x_1941_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
return v_t_1312_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg___boxed(lean_object* v_k_1945_, lean_object* v_t_1946_){
_start:
{
lean_object* v_res_1947_; 
v_res_1947_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg(v_k_1945_, v_t_1946_);
lean_dec_ref(v_k_1945_);
return v_res_1947_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg___lam__0(lean_object* v_val_1948_, lean_object* v_s_1949_){
_start:
{
lean_object* v_toRingState_1950_; lean_object* v_denoteEntries_1951_; lean_object* v_nextId_1952_; lean_object* v_steps_1953_; lean_object* v_queue_1954_; lean_object* v_basis_1955_; lean_object* v_diseqs_1956_; uint8_t v_recheck_1957_; lean_object* v_invSet_1958_; lean_object* v_powIdentityVarCount_1959_; lean_object* v_numEq0_x3f_1960_; uint8_t v_numEq0Updated_1961_; lean_object* v___x_1963_; uint8_t v_isShared_1964_; uint8_t v_isSharedCheck_1969_; 
v_toRingState_1950_ = lean_ctor_get(v_s_1949_, 0);
v_denoteEntries_1951_ = lean_ctor_get(v_s_1949_, 1);
v_nextId_1952_ = lean_ctor_get(v_s_1949_, 2);
v_steps_1953_ = lean_ctor_get(v_s_1949_, 3);
v_queue_1954_ = lean_ctor_get(v_s_1949_, 4);
v_basis_1955_ = lean_ctor_get(v_s_1949_, 5);
v_diseqs_1956_ = lean_ctor_get(v_s_1949_, 6);
v_recheck_1957_ = lean_ctor_get_uint8(v_s_1949_, sizeof(void*)*10);
v_invSet_1958_ = lean_ctor_get(v_s_1949_, 7);
v_powIdentityVarCount_1959_ = lean_ctor_get(v_s_1949_, 8);
v_numEq0_x3f_1960_ = lean_ctor_get(v_s_1949_, 9);
v_numEq0Updated_1961_ = lean_ctor_get_uint8(v_s_1949_, sizeof(void*)*10 + 1);
v_isSharedCheck_1969_ = !lean_is_exclusive(v_s_1949_);
if (v_isSharedCheck_1969_ == 0)
{
v___x_1963_ = v_s_1949_;
v_isShared_1964_ = v_isSharedCheck_1969_;
goto v_resetjp_1962_;
}
else
{
lean_inc(v_numEq0_x3f_1960_);
lean_inc(v_powIdentityVarCount_1959_);
lean_inc(v_invSet_1958_);
lean_inc(v_diseqs_1956_);
lean_inc(v_basis_1955_);
lean_inc(v_queue_1954_);
lean_inc(v_steps_1953_);
lean_inc(v_nextId_1952_);
lean_inc(v_denoteEntries_1951_);
lean_inc(v_toRingState_1950_);
lean_dec(v_s_1949_);
v___x_1963_ = lean_box(0);
v_isShared_1964_ = v_isSharedCheck_1969_;
goto v_resetjp_1962_;
}
v_resetjp_1962_:
{
lean_object* v___x_1965_; lean_object* v___x_1967_; 
v___x_1965_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg(v_val_1948_, v_queue_1954_);
if (v_isShared_1964_ == 0)
{
lean_ctor_set(v___x_1963_, 4, v___x_1965_);
v___x_1967_ = v___x_1963_;
goto v_reusejp_1966_;
}
else
{
lean_object* v_reuseFailAlloc_1968_; 
v_reuseFailAlloc_1968_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v_reuseFailAlloc_1968_, 0, v_toRingState_1950_);
lean_ctor_set(v_reuseFailAlloc_1968_, 1, v_denoteEntries_1951_);
lean_ctor_set(v_reuseFailAlloc_1968_, 2, v_nextId_1952_);
lean_ctor_set(v_reuseFailAlloc_1968_, 3, v_steps_1953_);
lean_ctor_set(v_reuseFailAlloc_1968_, 4, v___x_1965_);
lean_ctor_set(v_reuseFailAlloc_1968_, 5, v_basis_1955_);
lean_ctor_set(v_reuseFailAlloc_1968_, 6, v_diseqs_1956_);
lean_ctor_set(v_reuseFailAlloc_1968_, 7, v_invSet_1958_);
lean_ctor_set(v_reuseFailAlloc_1968_, 8, v_powIdentityVarCount_1959_);
lean_ctor_set(v_reuseFailAlloc_1968_, 9, v_numEq0_x3f_1960_);
lean_ctor_set_uint8(v_reuseFailAlloc_1968_, sizeof(void*)*10, v_recheck_1957_);
lean_ctor_set_uint8(v_reuseFailAlloc_1968_, sizeof(void*)*10 + 1, v_numEq0Updated_1961_);
v___x_1967_ = v_reuseFailAlloc_1968_;
goto v_reusejp_1966_;
}
v_reusejp_1966_:
{
return v___x_1967_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg___lam__0___boxed(lean_object* v_val_1970_, lean_object* v_s_1971_){
_start:
{
lean_object* v_res_1972_; 
v_res_1972_ = l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg___lam__0(v_val_1970_, v_s_1971_);
lean_dec_ref(v_val_1970_);
return v_res_1972_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg(lean_object* v_a_1973_, lean_object* v_a_1974_, lean_object* v_a_1975_){
_start:
{
lean_object* v___y_1977_; uint8_t v___y_1978_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v_a_1973_, v_a_1974_, v_a_1975_);
v___y_1977_ = _res.v0;
v___y_1978_ = _res.v1;
}
if (v___y_1978_ == 0)
{
lean_object* v_queue_1979_; lean_object* v___x_1980_; 
v_queue_1979_ = lean_ctor_get(v___y_1977_, 4);
lean_inc(v_queue_1979_);
lean_dec(v___y_1977_);
v___x_1980_ = l_Std_DTreeMap_Internal_Impl_minKey_x3f___redArg(v_queue_1979_);
lean_dec(v_queue_1979_);
if (lean_obj_tag(v___x_1980_) == 1)
{
lean_object* v_val_1981_; lean_object* v___f_1982_; lean_object* v___y_1983_; uint8_t v___y_1984_; 
v_val_1981_ = lean_ctor_get(v___x_1980_, 0);
lean_inc(v_val_1981_);
v___f_1982_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1982_, 0, v_val_1981_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(v___f_1982_, v_a_1973_, v_a_1974_);
v___y_1983_ = _res.v0;
v___y_1984_ = _res.v1;
}
if (v___y_1984_ == 0)
{
lean_object* v___x_1985_; lean_object* v___y_1986_; uint8_t v___y_1987_; 
lean_dec(v___y_1983_);
v___x_1985_ = lean_unsigned_to_nat(1u);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_incSteps___redArg(v___x_1985_, v_a_1974_);
v___y_1986_ = _res.v0;
v___y_1987_ = _res.v1;
}
if (v___y_1987_ == 0)
{
uint8_t v_tag_1988_; 
lean_dec(v___y_1986_);
v_tag_1988_ = 0;
struct lean_results_1 _res = {v___x_1980_, v_tag_1988_};
return _res;
}
else
{
uint8_t v_tag_1989_; 
lean_dec_ref_known(v___x_1980_, 1);
v_tag_1989_ = 1;
struct lean_results_1 _res = {v___y_1986_, v_tag_1989_};
return _res;
}
}
else
{
uint8_t v_tag_1990_; 
lean_dec_ref_known(v___x_1980_, 1);
v_tag_1990_ = 1;
struct lean_results_1 _res = {v___y_1983_, v_tag_1990_};
return _res;
}
}
else
{
lean_object* v___x_1991_; uint8_t v_tag_1992_; 
lean_dec(v___x_1980_);
v___x_1991_ = lean_box(0);
v_tag_1992_ = 0;
struct lean_results_1 _res = {v___x_1991_, v_tag_1992_};
return _res;
}
}
else
{
uint8_t v_tag_1993_; 
v_tag_1993_ = 1;
struct lean_results_1 _res = {v___y_1977_, v_tag_1993_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg___boxed(lean_object* v_a_1994_, lean_object* v_a_1995_, lean_object* v_a_1996_, lean_object* v_a_1997_){
_start:
{
lean_object* v_res_1998_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg(v_a_1994_, v_a_1995_, v_a_1996_);
v_res_1998_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1998_, 0, _res.v0);
}
lean_dec_ref(v_a_1996_);
lean_dec(v_a_1995_);
lean_dec_ref(v_a_1994_);
return v_res_1998_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f(lean_object* v_a_1999_, lean_object* v_a_2000_, lean_object* v_a_2001_, lean_object* v_a_2002_, lean_object* v_a_2003_, lean_object* v_a_2004_, lean_object* v_a_2005_, lean_object* v_a_2006_, lean_object* v_a_2007_, lean_object* v_a_2008_, lean_object* v_a_2009_){
_start:
{
return l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg(v_a_1999_, v_a_2000_, v_a_2008_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___boxed(lean_object* v_a_2013_, lean_object* v_a_2014_, lean_object* v_a_2015_, lean_object* v_a_2016_, lean_object* v_a_2017_, lean_object* v_a_2018_, lean_object* v_a_2019_, lean_object* v_a_2020_, lean_object* v_a_2021_, lean_object* v_a_2022_, lean_object* v_a_2023_, lean_object* v_a_2024_){
_start:
{
lean_object* v_res_2025_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f(v_a_2013_, v_a_2014_, v_a_2015_, v_a_2016_, v_a_2017_, v_a_2018_, v_a_2019_, v_a_2020_, v_a_2021_, v_a_2022_, v_a_2023_);
v_res_2025_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2025_, 0, _res.v0);
}
lean_dec(v_a_2023_);
lean_dec_ref(v_a_2022_);
lean_dec(v_a_2021_);
lean_dec_ref(v_a_2020_);
lean_dec(v_a_2019_);
lean_dec_ref(v_a_2018_);
lean_dec(v_a_2017_);
lean_dec_ref(v_a_2016_);
lean_dec(v_a_2015_);
lean_dec(v_a_2014_);
lean_dec_ref(v_a_2013_);
return v_res_2025_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0(lean_object* v_00_u03b2_2026_, lean_object* v_k_2027_, lean_object* v_t_2028_, lean_object* v_h_2029_){
_start:
{
lean_object* v___x_2030_; 
v___x_2030_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg(v_k_2027_, v_t_2028_);
return v___x_2030_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___boxed(lean_object* v_00_u03b2_2031_, lean_object* v_k_2032_, lean_object* v_t_2033_, lean_object* v_h_2034_){
_start:
{
lean_object* v_res_2035_; 
v_res_2035_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0(v_00_u03b2_2031_, v_k_2032_, v_t_2033_, v_h_2034_);
lean_dec_ref(v_k_2032_);
return v_res_2035_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_x_2036_, lean_object* v_x_2037_, lean_object* v_x_2038_, lean_object* v_x_2039_){
_start:
{
lean_object* v_ks_2040_; lean_object* v_vs_2041_; lean_object* v___x_2043_; uint8_t v_isShared_2044_; uint8_t v_isSharedCheck_2067_; 
v_ks_2040_ = lean_ctor_get(v_x_2036_, 0);
v_vs_2041_ = lean_ctor_get(v_x_2036_, 1);
v_isSharedCheck_2067_ = !lean_is_exclusive(v_x_2036_);
if (v_isSharedCheck_2067_ == 0)
{
v___x_2043_ = v_x_2036_;
v_isShared_2044_ = v_isSharedCheck_2067_;
goto v_resetjp_2042_;
}
else
{
lean_inc(v_vs_2041_);
lean_inc(v_ks_2040_);
lean_dec(v_x_2036_);
v___x_2043_ = lean_box(0);
v_isShared_2044_ = v_isSharedCheck_2067_;
goto v_resetjp_2042_;
}
v_resetjp_2042_:
{
lean_object* v___x_2045_; uint8_t v___x_2046_; 
v___x_2045_ = lean_array_get_size(v_ks_2040_);
v___x_2046_ = lean_nat_dec_lt(v_x_2037_, v___x_2045_);
if (v___x_2046_ == 0)
{
lean_object* v___x_2047_; lean_object* v___x_2048_; lean_object* v___x_2050_; 
lean_dec(v_x_2037_);
v___x_2047_ = lean_array_push(v_ks_2040_, v_x_2038_);
v___x_2048_ = lean_array_push(v_vs_2041_, v_x_2039_);
if (v_isShared_2044_ == 0)
{
lean_ctor_set(v___x_2043_, 1, v___x_2048_);
lean_ctor_set(v___x_2043_, 0, v___x_2047_);
v___x_2050_ = v___x_2043_;
goto v_reusejp_2049_;
}
else
{
lean_object* v_reuseFailAlloc_2051_; 
v_reuseFailAlloc_2051_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2051_, 0, v___x_2047_);
lean_ctor_set(v_reuseFailAlloc_2051_, 1, v___x_2048_);
v___x_2050_ = v_reuseFailAlloc_2051_;
goto v_reusejp_2049_;
}
v_reusejp_2049_:
{
return v___x_2050_;
}
}
else
{
lean_object* v_k_x27_2052_; size_t v___x_2053_; size_t v___x_2054_; uint8_t v___x_2055_; 
v_k_x27_2052_ = lean_array_fget_borrowed(v_ks_2040_, v_x_2037_);
v___x_2053_ = lean_ptr_addr(v_x_2038_);
v___x_2054_ = lean_ptr_addr(v_k_x27_2052_);
v___x_2055_ = lean_usize_dec_eq(v___x_2053_, v___x_2054_);
if (v___x_2055_ == 0)
{
lean_object* v___x_2057_; 
if (v_isShared_2044_ == 0)
{
v___x_2057_ = v___x_2043_;
goto v_reusejp_2056_;
}
else
{
lean_object* v_reuseFailAlloc_2061_; 
v_reuseFailAlloc_2061_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2061_, 0, v_ks_2040_);
lean_ctor_set(v_reuseFailAlloc_2061_, 1, v_vs_2041_);
v___x_2057_ = v_reuseFailAlloc_2061_;
goto v_reusejp_2056_;
}
v_reusejp_2056_:
{
lean_object* v___x_2058_; lean_object* v___x_2059_; 
v___x_2058_ = lean_unsigned_to_nat(1u);
v___x_2059_ = lean_nat_add(v_x_2037_, v___x_2058_);
lean_dec(v_x_2037_);
v_x_2036_ = v___x_2057_;
v_x_2037_ = v___x_2059_;
goto _start;
}
}
else
{
lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2065_; 
v___x_2062_ = lean_array_fset(v_ks_2040_, v_x_2037_, v_x_2038_);
v___x_2063_ = lean_array_fset(v_vs_2041_, v_x_2037_, v_x_2039_);
lean_dec(v_x_2037_);
if (v_isShared_2044_ == 0)
{
lean_ctor_set(v___x_2043_, 1, v___x_2063_);
lean_ctor_set(v___x_2043_, 0, v___x_2062_);
v___x_2065_ = v___x_2043_;
goto v_reusejp_2064_;
}
else
{
lean_object* v_reuseFailAlloc_2066_; 
v_reuseFailAlloc_2066_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2066_, 0, v___x_2062_);
lean_ctor_set(v_reuseFailAlloc_2066_, 1, v___x_2063_);
v___x_2065_ = v_reuseFailAlloc_2066_;
goto v_reusejp_2064_;
}
v_reusejp_2064_:
{
return v___x_2065_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1___redArg(lean_object* v_n_2068_, lean_object* v_k_2069_, lean_object* v_v_2070_){
_start:
{
lean_object* v___x_2071_; lean_object* v___x_2072_; 
v___x_2071_ = lean_unsigned_to_nat(0u);
v___x_2072_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1_spec__2___redArg(v_n_2068_, v___x_2071_, v_k_2069_, v_v_2070_);
return v___x_2072_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_2073_; 
v___x_2073_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_2073_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg(lean_object* v_x_2074_, size_t v_x_2075_, size_t v_x_2076_, lean_object* v_x_2077_, lean_object* v_x_2078_){
_start:
{
if (lean_ptr_tag(v_x_2074_) == 0)
{
lean_object* v_es_2079_; size_t v___x_2080_; size_t v___x_2081_; lean_object* v_j_2082_; lean_object* v___x_2083_; uint8_t v___x_2084_; 
v_es_2079_ = lean_ctor_get(v_x_2074_, 0);
v___x_2080_ = ((size_t)31ULL);
v___x_2081_ = lean_usize_land(v_x_2075_, v___x_2080_);
v_j_2082_ = lean_usize_to_nat(v___x_2081_);
v___x_2083_ = lean_array_get_size(v_es_2079_);
v___x_2084_ = lean_nat_dec_lt(v_j_2082_, v___x_2083_);
if (v___x_2084_ == 0)
{
lean_dec(v_j_2082_);
lean_dec(v_x_2078_);
lean_dec_ref(v_x_2077_);
return v_x_2074_;
}
else
{
lean_object* v___x_2086_; uint8_t v_isShared_2087_; uint8_t v_isSharedCheck_2126_; 
lean_inc_ref(v_es_2079_);
v_isSharedCheck_2126_ = !lean_is_exclusive(v_x_2074_);
if (v_isSharedCheck_2126_ == 0)
{
lean_object* v_unused_2127_; 
v_unused_2127_ = lean_ctor_get(v_x_2074_, 0);
lean_dec(v_unused_2127_);
v___x_2086_ = v_x_2074_;
v_isShared_2087_ = v_isSharedCheck_2126_;
goto v_resetjp_2085_;
}
else
{
lean_dec(v_x_2074_);
v___x_2086_ = lean_box(0);
v_isShared_2087_ = v_isSharedCheck_2126_;
goto v_resetjp_2085_;
}
v_resetjp_2085_:
{
lean_object* v_xs_2088_; lean_object* v_v_2089_; lean_object* v___x_2090_; lean_object* v_xs_x27_2091_; lean_object* v___y_2093_; 
v_xs_2088_ = lean_ensure_exclusive_array(v_es_2079_);
v_v_2089_ = lean_array_fget_borrowed(v_xs_2088_, v_j_2082_);
v___x_2090_ = lean_box(0);
v_xs_x27_2091_ = lean_array_fset_exclusive_no_dec(v_xs_2088_, v_j_2082_, v___x_2090_);
switch(lean_obj_tag(v_v_2089_))
{
case 0:
{
lean_object* v_key_2098_; lean_object* v_val_2099_; lean_object* v___x_2101_; uint8_t v_isShared_2102_; uint8_t v_isSharedCheck_2111_; 
v_key_2098_ = lean_ctor_get(v_v_2089_, 0);
v_val_2099_ = lean_ctor_get(v_v_2089_, 1);
v_isSharedCheck_2111_ = !lean_is_exclusive(v_v_2089_);
if (v_isSharedCheck_2111_ == 0)
{
v___x_2101_ = v_v_2089_;
v_isShared_2102_ = v_isSharedCheck_2111_;
goto v_resetjp_2100_;
}
else
{
lean_inc(v_val_2099_);
lean_inc(v_key_2098_);
lean_dec(v_v_2089_);
v___x_2101_ = lean_box(0);
v_isShared_2102_ = v_isSharedCheck_2111_;
goto v_resetjp_2100_;
}
v_resetjp_2100_:
{
size_t v___x_2103_; size_t v___x_2104_; uint8_t v___x_2105_; 
v___x_2103_ = lean_ptr_addr(v_x_2077_);
v___x_2104_ = lean_ptr_addr(v_key_2098_);
v___x_2105_ = lean_usize_dec_eq(v___x_2103_, v___x_2104_);
if (v___x_2105_ == 0)
{
lean_object* v___x_2106_; lean_object* v___x_2107_; 
lean_del_object(v___x_2101_);
v___x_2106_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_2098_, v_val_2099_, v_x_2077_, v_x_2078_);
v___x_2107_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2107_, 0, v___x_2106_);
v___y_2093_ = v___x_2107_;
goto v___jp_2092_;
}
else
{
lean_object* v___x_2109_; 
lean_dec(v_val_2099_);
lean_dec(v_key_2098_);
if (v_isShared_2102_ == 0)
{
lean_ctor_set(v___x_2101_, 1, v_x_2078_);
lean_ctor_set(v___x_2101_, 0, v_x_2077_);
v___x_2109_ = v___x_2101_;
goto v_reusejp_2108_;
}
else
{
lean_object* v_reuseFailAlloc_2110_; 
v_reuseFailAlloc_2110_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2110_, 0, v_x_2077_);
lean_ctor_set(v_reuseFailAlloc_2110_, 1, v_x_2078_);
v___x_2109_ = v_reuseFailAlloc_2110_;
goto v_reusejp_2108_;
}
v_reusejp_2108_:
{
v___y_2093_ = v___x_2109_;
goto v___jp_2092_;
}
}
}
}
case 1:
{
lean_object* v_node_2112_; lean_object* v___x_2114_; uint8_t v_isShared_2115_; uint8_t v_isSharedCheck_2124_; 
v_node_2112_ = lean_ctor_get(v_v_2089_, 0);
v_isSharedCheck_2124_ = !lean_is_exclusive(v_v_2089_);
if (v_isSharedCheck_2124_ == 0)
{
v___x_2114_ = v_v_2089_;
v_isShared_2115_ = v_isSharedCheck_2124_;
goto v_resetjp_2113_;
}
else
{
lean_inc(v_node_2112_);
lean_dec(v_v_2089_);
v___x_2114_ = lean_box(0);
v_isShared_2115_ = v_isSharedCheck_2124_;
goto v_resetjp_2113_;
}
v_resetjp_2113_:
{
size_t v___x_2116_; size_t v___x_2117_; size_t v___x_2118_; size_t v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2122_; 
v___x_2116_ = ((size_t)5ULL);
v___x_2117_ = lean_usize_shift_right(v_x_2075_, v___x_2116_);
v___x_2118_ = ((size_t)1ULL);
v___x_2119_ = lean_usize_add(v_x_2076_, v___x_2118_);
v___x_2120_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg(v_node_2112_, v___x_2117_, v___x_2119_, v_x_2077_, v_x_2078_);
if (v_isShared_2115_ == 0)
{
lean_ctor_set(v___x_2114_, 0, v___x_2120_);
v___x_2122_ = v___x_2114_;
goto v_reusejp_2121_;
}
else
{
lean_object* v_reuseFailAlloc_2123_; 
v_reuseFailAlloc_2123_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2123_, 0, v___x_2120_);
v___x_2122_ = v_reuseFailAlloc_2123_;
goto v_reusejp_2121_;
}
v_reusejp_2121_:
{
v___y_2093_ = v___x_2122_;
goto v___jp_2092_;
}
}
}
case 2:
{
lean_object* v___x_2125_; 
v___x_2125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2125_, 0, v_x_2077_);
lean_ctor_set(v___x_2125_, 1, v_x_2078_);
v___y_2093_ = v___x_2125_;
goto v___jp_2092_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2092_:
{
lean_object* v___x_2094_; lean_object* v___x_2096_; 
v___x_2094_ = lean_array_fset(v_xs_x27_2091_, v_j_2082_, v___y_2093_);
lean_dec(v_j_2082_);
if (v_isShared_2087_ == 0)
{
lean_ctor_set(v___x_2086_, 0, v___x_2094_);
v___x_2096_ = v___x_2086_;
goto v_reusejp_2095_;
}
else
{
lean_object* v_reuseFailAlloc_2097_; 
v_reuseFailAlloc_2097_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2097_, 0, v___x_2094_);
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
else
{
lean_object* v_ks_2128_; lean_object* v_vs_2129_; lean_object* v___x_2131_; uint8_t v_isShared_2132_; uint8_t v_isSharedCheck_2147_; 
v_ks_2128_ = lean_ctor_get(v_x_2074_, 0);
v_vs_2129_ = lean_ctor_get(v_x_2074_, 1);
v_isSharedCheck_2147_ = !lean_is_exclusive(v_x_2074_);
if (v_isSharedCheck_2147_ == 0)
{
v___x_2131_ = v_x_2074_;
v_isShared_2132_ = v_isSharedCheck_2147_;
goto v_resetjp_2130_;
}
else
{
lean_inc(v_vs_2129_);
lean_inc(v_ks_2128_);
lean_dec(v_x_2074_);
v___x_2131_ = lean_box(0);
v_isShared_2132_ = v_isSharedCheck_2147_;
goto v_resetjp_2130_;
}
v_resetjp_2130_:
{
lean_object* v___x_2134_; 
if (v_isShared_2132_ == 0)
{
v___x_2134_ = v___x_2131_;
goto v_reusejp_2133_;
}
else
{
lean_object* v_reuseFailAlloc_2146_; 
v_reuseFailAlloc_2146_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2146_, 0, v_ks_2128_);
lean_ctor_set(v_reuseFailAlloc_2146_, 1, v_vs_2129_);
v___x_2134_ = v_reuseFailAlloc_2146_;
goto v_reusejp_2133_;
}
v_reusejp_2133_:
{
lean_object* v_newNode_2135_; size_t v___x_2136_; uint8_t v___x_2137_; 
v_newNode_2135_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1___redArg(v___x_2134_, v_x_2077_, v_x_2078_);
v___x_2136_ = ((size_t)7ULL);
v___x_2137_ = lean_usize_dec_le(v___x_2136_, v_x_2076_);
if (v___x_2137_ == 0)
{
lean_object* v___x_2138_; lean_object* v___x_2139_; uint8_t v___x_2140_; 
v___x_2138_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_2135_);
v___x_2139_ = lean_unsigned_to_nat(4u);
v___x_2140_ = lean_nat_dec_lt(v___x_2138_, v___x_2139_);
lean_dec(v___x_2138_);
if (v___x_2140_ == 0)
{
lean_object* v_ks_2141_; lean_object* v_vs_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; 
v_ks_2141_ = lean_ctor_get(v_newNode_2135_, 0);
lean_inc_ref(v_ks_2141_);
v_vs_2142_ = lean_ctor_get(v_newNode_2135_, 1);
lean_inc_ref(v_vs_2142_);
lean_dec_ref(v_newNode_2135_);
v___x_2143_ = lean_unsigned_to_nat(0u);
v___x_2144_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg___closed__0);
v___x_2145_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2___redArg(v_x_2076_, v_ks_2141_, v_vs_2142_, v___x_2143_, v___x_2144_);
lean_dec_ref(v_vs_2142_);
lean_dec_ref(v_ks_2141_);
return v___x_2145_;
}
else
{
return v_newNode_2135_;
}
}
else
{
return v_newNode_2135_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2___redArg(size_t v_depth_2148_, lean_object* v_keys_2149_, lean_object* v_vals_2150_, lean_object* v_i_2151_, lean_object* v_entries_2152_){
_start:
{
lean_object* v___x_2153_; uint8_t v___x_2154_; 
v___x_2153_ = lean_array_get_size(v_keys_2149_);
v___x_2154_ = lean_nat_dec_lt(v_i_2151_, v___x_2153_);
if (v___x_2154_ == 0)
{
lean_dec(v_i_2151_);
return v_entries_2152_;
}
else
{
lean_object* v_k_2155_; lean_object* v_v_2156_; size_t v___x_2157_; size_t v___x_2158_; size_t v___x_2159_; uint64_t v___x_2160_; size_t v_h_2161_; size_t v___x_2162_; lean_object* v___x_2163_; size_t v___x_2164_; size_t v___x_2165_; size_t v___x_2166_; size_t v_h_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; 
v_k_2155_ = lean_array_fget_borrowed(v_keys_2149_, v_i_2151_);
v_v_2156_ = lean_array_fget_borrowed(v_vals_2150_, v_i_2151_);
v___x_2157_ = lean_ptr_addr(v_k_2155_);
v___x_2158_ = ((size_t)3ULL);
v___x_2159_ = lean_usize_shift_right(v___x_2157_, v___x_2158_);
v___x_2160_ = lean_usize_to_uint64(v___x_2159_);
v_h_2161_ = lean_uint64_to_usize(v___x_2160_);
v___x_2162_ = ((size_t)5ULL);
v___x_2163_ = lean_unsigned_to_nat(1u);
v___x_2164_ = ((size_t)1ULL);
v___x_2165_ = lean_usize_sub(v_depth_2148_, v___x_2164_);
v___x_2166_ = lean_usize_mul(v___x_2162_, v___x_2165_);
v_h_2167_ = lean_usize_shift_right(v_h_2161_, v___x_2166_);
v___x_2168_ = lean_nat_add(v_i_2151_, v___x_2163_);
lean_dec(v_i_2151_);
lean_inc(v_v_2156_);
lean_inc(v_k_2155_);
v___x_2169_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg(v_entries_2152_, v_h_2167_, v_depth_2148_, v_k_2155_, v_v_2156_);
v_i_2151_ = v___x_2168_;
v_entries_2152_ = v___x_2169_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_2171_, lean_object* v_keys_2172_, lean_object* v_vals_2173_, lean_object* v_i_2174_, lean_object* v_entries_2175_){
_start:
{
size_t v_depth_boxed_2176_; lean_object* v_res_2177_; 
v_depth_boxed_2176_ = lean_unbox_usize(v_depth_2171_);
lean_dec(v_depth_2171_);
v_res_2177_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2___redArg(v_depth_boxed_2176_, v_keys_2172_, v_vals_2173_, v_i_2174_, v_entries_2175_);
lean_dec_ref(v_vals_2173_);
lean_dec_ref(v_keys_2172_);
return v_res_2177_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg___boxed(lean_object* v_x_2178_, lean_object* v_x_2179_, lean_object* v_x_2180_, lean_object* v_x_2181_, lean_object* v_x_2182_){
_start:
{
size_t v_x_6077__boxed_2183_; size_t v_x_6078__boxed_2184_; lean_object* v_res_2185_; 
v_x_6077__boxed_2183_ = lean_unbox_usize(v_x_2179_);
lean_dec(v_x_2179_);
v_x_6078__boxed_2184_ = lean_unbox_usize(v_x_2180_);
lean_dec(v_x_2180_);
v_res_2185_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg(v_x_2178_, v_x_6077__boxed_2183_, v_x_6078__boxed_2184_, v_x_2181_, v_x_2182_);
return v_res_2185_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0___redArg(lean_object* v_x_2186_, lean_object* v_x_2187_, lean_object* v_x_2188_){
_start:
{
size_t v___x_2189_; size_t v___x_2190_; size_t v___x_2191_; uint64_t v___x_2192_; size_t v___x_2193_; size_t v___x_2194_; lean_object* v___x_2195_; 
v___x_2189_ = lean_ptr_addr(v_x_2187_);
v___x_2190_ = ((size_t)3ULL);
v___x_2191_ = lean_usize_shift_right(v___x_2189_, v___x_2190_);
v___x_2192_ = lean_usize_to_uint64(v___x_2191_);
v___x_2193_ = lean_uint64_to_usize(v___x_2192_);
v___x_2194_ = ((size_t)1ULL);
v___x_2195_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg(v_x_2186_, v___x_2193_, v___x_2194_, v_x_2187_, v_x_2188_);
return v___x_2195_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___lam__0(lean_object* v_e_2196_, lean_object* v_ringId_2197_, lean_object* v_s_2198_){
_start:
{
lean_object* v_rings_2199_; lean_object* v_exprToRingId_2200_; lean_object* v_semirings_2201_; lean_object* v_exprToSemiringId_2202_; lean_object* v_ncRings_2203_; lean_object* v_exprToNCRingId_2204_; lean_object* v_ncSemirings_2205_; lean_object* v_exprToNCSemiringId_2206_; lean_object* v_steps_2207_; uint8_t v_reportedMaxDegreeIssue_2208_; lean_object* v___x_2210_; uint8_t v_isShared_2211_; uint8_t v_isSharedCheck_2216_; 
v_rings_2199_ = lean_ctor_get(v_s_2198_, 0);
v_exprToRingId_2200_ = lean_ctor_get(v_s_2198_, 1);
v_semirings_2201_ = lean_ctor_get(v_s_2198_, 2);
v_exprToSemiringId_2202_ = lean_ctor_get(v_s_2198_, 3);
v_ncRings_2203_ = lean_ctor_get(v_s_2198_, 4);
v_exprToNCRingId_2204_ = lean_ctor_get(v_s_2198_, 5);
v_ncSemirings_2205_ = lean_ctor_get(v_s_2198_, 6);
v_exprToNCSemiringId_2206_ = lean_ctor_get(v_s_2198_, 7);
v_steps_2207_ = lean_ctor_get(v_s_2198_, 8);
v_reportedMaxDegreeIssue_2208_ = lean_ctor_get_uint8(v_s_2198_, sizeof(void*)*9);
v_isSharedCheck_2216_ = !lean_is_exclusive(v_s_2198_);
if (v_isSharedCheck_2216_ == 0)
{
v___x_2210_ = v_s_2198_;
v_isShared_2211_ = v_isSharedCheck_2216_;
goto v_resetjp_2209_;
}
else
{
lean_inc(v_steps_2207_);
lean_inc(v_exprToNCSemiringId_2206_);
lean_inc(v_ncSemirings_2205_);
lean_inc(v_exprToNCRingId_2204_);
lean_inc(v_ncRings_2203_);
lean_inc(v_exprToSemiringId_2202_);
lean_inc(v_semirings_2201_);
lean_inc(v_exprToRingId_2200_);
lean_inc(v_rings_2199_);
lean_dec(v_s_2198_);
v___x_2210_ = lean_box(0);
v_isShared_2211_ = v_isSharedCheck_2216_;
goto v_resetjp_2209_;
}
v_resetjp_2209_:
{
lean_object* v___x_2212_; lean_object* v___x_2214_; 
v___x_2212_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0___redArg(v_exprToRingId_2200_, v_e_2196_, v_ringId_2197_);
if (v_isShared_2211_ == 0)
{
lean_ctor_set(v___x_2210_, 1, v___x_2212_);
v___x_2214_ = v___x_2210_;
goto v_reusejp_2213_;
}
else
{
lean_object* v_reuseFailAlloc_2215_; 
v_reuseFailAlloc_2215_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_2215_, 0, v_rings_2199_);
lean_ctor_set(v_reuseFailAlloc_2215_, 1, v___x_2212_);
lean_ctor_set(v_reuseFailAlloc_2215_, 2, v_semirings_2201_);
lean_ctor_set(v_reuseFailAlloc_2215_, 3, v_exprToSemiringId_2202_);
lean_ctor_set(v_reuseFailAlloc_2215_, 4, v_ncRings_2203_);
lean_ctor_set(v_reuseFailAlloc_2215_, 5, v_exprToNCRingId_2204_);
lean_ctor_set(v_reuseFailAlloc_2215_, 6, v_ncSemirings_2205_);
lean_ctor_set(v_reuseFailAlloc_2215_, 7, v_exprToNCSemiringId_2206_);
lean_ctor_set(v_reuseFailAlloc_2215_, 8, v_steps_2207_);
lean_ctor_set_uint8(v_reuseFailAlloc_2215_, sizeof(void*)*9, v_reportedMaxDegreeIssue_2208_);
v___x_2214_ = v_reuseFailAlloc_2215_;
goto v_reusejp_2213_;
}
v_reusejp_2213_:
{
return v___x_2214_;
}
}
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___closed__1(void){
_start:
{
lean_object* v___x_2218_; lean_object* v___x_2219_; 
v___x_2218_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___closed__0));
v___x_2219_ = l_Lean_stringToMessageData(v___x_2218_);
return v___x_2219_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg(lean_object* v_e_2220_, lean_object* v_a_2221_, lean_object* v_a_2222_, lean_object* v_a_2223_, lean_object* v_a_2224_, lean_object* v_a_2225_, lean_object* v_a_2226_, lean_object* v_a_2227_, lean_object* v_a_2228_){
_start:
{
lean_object* v_ringId_2233_; lean_object* v___f_2234_; lean_object* v___y_2235_; uint8_t v___y_2236_; 
v_ringId_2233_ = lean_ctor_get(v_a_2221_, 0);
lean_inc(v_ringId_2233_);
lean_inc_ref(v_e_2220_);
v___f_2234_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2234_, 0, v_e_2220_);
lean_closure_set(v___f_2234_, 1, v_ringId_2233_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___redArg(v_e_2220_, v_a_2222_, v_a_2227_);
v___y_2235_ = _res.v0;
v___y_2236_ = _res.v1;
}
if (v___y_2236_ == 0)
{
if (lean_obj_tag(v___y_2235_) == 1)
{
lean_object* v_val_2237_; uint8_t v___x_2238_; 
lean_dec_ref(v___f_2234_);
v_val_2237_ = lean_ctor_get(v___y_2235_, 0);
lean_inc(v_val_2237_);
lean_dec_ref_known(v___y_2235_, 1);
v___x_2238_ = lean_nat_dec_eq(v_val_2237_, v_ringId_2233_);
lean_dec(v_val_2237_);
if (v___x_2238_ == 0)
{
lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; lean_object* v___y_2242_; uint8_t v___y_2243_; 
v___x_2239_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___closed__1);
v___x_2240_ = l_Lean_indentExpr(v_e_2220_);
v___x_2241_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2241_, 0, v___x_2239_);
lean_ctor_set(v___x_2241_, 1, v___x_2240_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v_a_2223_);
v___y_2242_ = _res.v0;
v___y_2243_ = _res.v1;
}
if (v___y_2243_ == 0)
{
uint8_t v_verbose_2244_; 
v_verbose_2244_ = lean_ctor_get_uint8(v___y_2242_, 0);
lean_dec(v___y_2242_);
if (v_verbose_2244_ == 0)
{
lean_dec_ref_known(v___x_2241_, 2);
goto v___jp_2230_;
}
else
{
lean_object* v___y_2245_; uint8_t v___y_2246_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_2241_, v_a_2223_, v_a_2224_, v_a_2225_, v_a_2226_, v_a_2227_, v_a_2228_);
v___y_2245_ = _res.v0;
v___y_2246_ = _res.v1;
}
if (v___y_2246_ == 0)
{
lean_dec(v___y_2245_);
goto v___jp_2230_;
}
else
{
struct lean_results_1 _res = {v___y_2245_, v___y_2246_};
return _res;
}
}
}
else
{
uint8_t v_tag_2247_; 
lean_dec_ref_known(v___x_2241_, 2);
v_tag_2247_ = 1;
struct lean_results_1 _res = {v___y_2242_, v_tag_2247_};
return _res;
}
}
else
{
lean_dec_ref(v_e_2220_);
goto v___jp_2230_;
}
}
else
{
lean_object* v___x_2248_; 
lean_dec(v___y_2235_);
lean_dec_ref(v_e_2220_);
v___x_2248_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_2248_, v___f_2234_, v_a_2222_);
}
}
else
{
uint8_t v_tag_2251_; 
lean_dec_ref(v___f_2234_);
lean_dec_ref(v_e_2220_);
v_tag_2251_ = 1;
struct lean_results_1 _res = {v___y_2235_, v_tag_2251_};
return _res;
}
v___jp_2230_:
{
lean_object* v___x_2231_; uint8_t v_tag_2232_; 
v___x_2231_ = lean_box(0);
v_tag_2232_ = 0;
struct lean_results_1 _res = {v___x_2231_, v_tag_2232_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___boxed(lean_object* v_e_2252_, lean_object* v_a_2253_, lean_object* v_a_2254_, lean_object* v_a_2255_, lean_object* v_a_2256_, lean_object* v_a_2257_, lean_object* v_a_2258_, lean_object* v_a_2259_, lean_object* v_a_2260_, lean_object* v_a_2261_){
_start:
{
lean_object* v_res_2262_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg(v_e_2252_, v_a_2253_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_, v_a_2260_);
v_res_2262_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2262_, 0, _res.v0);
}
lean_dec(v_a_2260_);
lean_dec_ref(v_a_2259_);
lean_dec(v_a_2258_);
lean_dec_ref(v_a_2257_);
lean_dec(v_a_2256_);
lean_dec_ref(v_a_2255_);
lean_dec(v_a_2254_);
lean_dec_ref(v_a_2253_);
return v_res_2262_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_setTermRingId(lean_object* v_e_2263_, lean_object* v_a_2264_, lean_object* v_a_2265_, lean_object* v_a_2266_, lean_object* v_a_2267_, lean_object* v_a_2268_, lean_object* v_a_2269_, lean_object* v_a_2270_, lean_object* v_a_2271_, lean_object* v_a_2272_, lean_object* v_a_2273_, lean_object* v_a_2274_){
_start:
{
return l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg(v_e_2263_, v_a_2264_, v_a_2265_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_, v_a_2273_, v_a_2274_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___boxed(lean_object* v_e_2278_, lean_object* v_a_2279_, lean_object* v_a_2280_, lean_object* v_a_2281_, lean_object* v_a_2282_, lean_object* v_a_2283_, lean_object* v_a_2284_, lean_object* v_a_2285_, lean_object* v_a_2286_, lean_object* v_a_2287_, lean_object* v_a_2288_, lean_object* v_a_2289_, lean_object* v_a_2290_){
_start:
{
lean_object* v_res_2291_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_setTermRingId(v_e_2278_, v_a_2279_, v_a_2280_, v_a_2281_, v_a_2282_, v_a_2283_, v_a_2284_, v_a_2285_, v_a_2286_, v_a_2287_, v_a_2288_, v_a_2289_);
v_res_2291_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2291_, 0, _res.v0);
}
lean_dec(v_a_2289_);
lean_dec_ref(v_a_2288_);
lean_dec(v_a_2287_);
lean_dec_ref(v_a_2286_);
lean_dec(v_a_2285_);
lean_dec_ref(v_a_2284_);
lean_dec(v_a_2283_);
lean_dec_ref(v_a_2282_);
lean_dec(v_a_2281_);
lean_dec(v_a_2280_);
lean_dec_ref(v_a_2279_);
return v_res_2291_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0(lean_object* v_00_u03b2_2292_, lean_object* v_x_2293_, lean_object* v_x_2294_, lean_object* v_x_2295_){
_start:
{
lean_object* v___x_2296_; 
v___x_2296_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0___redArg(v_x_2293_, v_x_2294_, v_x_2295_);
return v___x_2296_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0(lean_object* v_00_u03b2_2297_, lean_object* v_x_2298_, size_t v_x_2299_, size_t v_x_2300_, lean_object* v_x_2301_, lean_object* v_x_2302_){
_start:
{
lean_object* v___x_2303_; 
v___x_2303_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg(v_x_2298_, v_x_2299_, v_x_2300_, v_x_2301_, v_x_2302_);
return v___x_2303_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2304_, lean_object* v_x_2305_, lean_object* v_x_2306_, lean_object* v_x_2307_, lean_object* v_x_2308_, lean_object* v_x_2309_){
_start:
{
size_t v_x_6354__boxed_2310_; size_t v_x_6355__boxed_2311_; lean_object* v_res_2312_; 
v_x_6354__boxed_2310_ = lean_unbox_usize(v_x_2306_);
lean_dec(v_x_2306_);
v_x_6355__boxed_2311_ = lean_unbox_usize(v_x_2307_);
lean_dec(v_x_2307_);
v_res_2312_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0(v_00_u03b2_2304_, v_x_2305_, v_x_6354__boxed_2310_, v_x_6355__boxed_2311_, v_x_2308_, v_x_2309_);
return v_res_2312_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2313_, lean_object* v_n_2314_, lean_object* v_k_2315_, lean_object* v_v_2316_){
_start:
{
lean_object* v___x_2317_; 
v___x_2317_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1___redArg(v_n_2314_, v_k_2315_, v_v_2316_);
return v___x_2317_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_2318_, size_t v_depth_2319_, lean_object* v_keys_2320_, lean_object* v_vals_2321_, lean_object* v_heq_2322_, lean_object* v_i_2323_, lean_object* v_entries_2324_){
_start:
{
lean_object* v___x_2325_; 
v___x_2325_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2___redArg(v_depth_2319_, v_keys_2320_, v_vals_2321_, v_i_2323_, v_entries_2324_);
return v___x_2325_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_2326_, lean_object* v_depth_2327_, lean_object* v_keys_2328_, lean_object* v_vals_2329_, lean_object* v_heq_2330_, lean_object* v_i_2331_, lean_object* v_entries_2332_){
_start:
{
size_t v_depth_boxed_2333_; lean_object* v_res_2334_; 
v_depth_boxed_2333_ = lean_unbox_usize(v_depth_2327_);
lean_dec(v_depth_2327_);
v_res_2334_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2(v_00_u03b2_2326_, v_depth_boxed_2333_, v_keys_2328_, v_vals_2329_, v_heq_2330_, v_i_2331_, v_entries_2332_);
lean_dec_ref(v_vals_2329_);
lean_dec_ref(v_keys_2328_);
return v_res_2334_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_2335_, lean_object* v_x_2336_, lean_object* v_x_2337_, lean_object* v_x_2338_, lean_object* v_x_2339_){
_start:
{
lean_object* v___x_2340_; 
v___x_2340_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1_spec__2___redArg(v_x_2336_, v_x_2337_, v_x_2338_, v_x_2339_);
return v___x_2340_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__0(lean_object* v_e_2341_, lean_object* v___f_2342_, lean_object* v___f_2343_, lean_object* v_size_2344_, lean_object* v_s_2345_){
_start:
{
lean_object* v_vars_2346_; lean_object* v_varMap_2347_; lean_object* v_denote_2348_; lean_object* v_natCastSet_2349_; lean_object* v_natCasts_2350_; uint8_t v_hasIntCast_2351_; lean_object* v___x_2353_; uint8_t v_isShared_2354_; uint8_t v_isSharedCheck_2360_; 
v_vars_2346_ = lean_ctor_get(v_s_2345_, 0);
v_varMap_2347_ = lean_ctor_get(v_s_2345_, 1);
v_denote_2348_ = lean_ctor_get(v_s_2345_, 2);
v_natCastSet_2349_ = lean_ctor_get(v_s_2345_, 3);
v_natCasts_2350_ = lean_ctor_get(v_s_2345_, 4);
v_hasIntCast_2351_ = lean_ctor_get_uint8(v_s_2345_, sizeof(void*)*5);
v_isSharedCheck_2360_ = !lean_is_exclusive(v_s_2345_);
if (v_isSharedCheck_2360_ == 0)
{
v___x_2353_ = v_s_2345_;
v_isShared_2354_ = v_isSharedCheck_2360_;
goto v_resetjp_2352_;
}
else
{
lean_inc(v_natCasts_2350_);
lean_inc(v_natCastSet_2349_);
lean_inc(v_denote_2348_);
lean_inc(v_varMap_2347_);
lean_inc(v_vars_2346_);
lean_dec(v_s_2345_);
v___x_2353_ = lean_box(0);
v_isShared_2354_ = v_isSharedCheck_2360_;
goto v_resetjp_2352_;
}
v_resetjp_2352_:
{
lean_object* v___x_2355_; lean_object* v___x_2356_; lean_object* v___x_2358_; 
lean_inc_ref(v_e_2341_);
v___x_2355_ = l_Lean_PersistentArray_push___redArg(v_vars_2346_, v_e_2341_);
v___x_2356_ = l_Lean_PersistentHashMap_insert___redArg(v___f_2342_, v___f_2343_, v_varMap_2347_, v_e_2341_, v_size_2344_);
if (v_isShared_2354_ == 0)
{
lean_ctor_set(v___x_2353_, 1, v___x_2356_);
lean_ctor_set(v___x_2353_, 0, v___x_2355_);
v___x_2358_ = v___x_2353_;
goto v_reusejp_2357_;
}
else
{
lean_object* v_reuseFailAlloc_2359_; 
v_reuseFailAlloc_2359_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2359_, 0, v___x_2355_);
lean_ctor_set(v_reuseFailAlloc_2359_, 1, v___x_2356_);
lean_ctor_set(v_reuseFailAlloc_2359_, 2, v_denote_2348_);
lean_ctor_set(v_reuseFailAlloc_2359_, 3, v_natCastSet_2349_);
lean_ctor_set(v_reuseFailAlloc_2359_, 4, v_natCasts_2350_);
lean_ctor_set_uint8(v_reuseFailAlloc_2359_, sizeof(void*)*5, v_hasIntCast_2351_);
v___x_2358_ = v_reuseFailAlloc_2359_;
goto v_reusejp_2357_;
}
v_reusejp_2357_:
{
return v___x_2358_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__1(lean_object* v_toPure_2361_, lean_object* v_size_2362_, lean_object* v_____r_2363_){
_start:
{
lean_object* v___x_2364_; 
v___x_2364_ = lean_apply_2(v_toPure_2361_, lean_box(0), v_size_2362_);
return v___x_2364_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__2(lean_object* v_e_2365_, lean_object* v_inst_2366_, lean_object* v_toBind_2367_, lean_object* v___f_2368_, lean_object* v_____r_2369_){
_start:
{
lean_object* v___x_2370_; lean_object* v___x_2371_; lean_object* v___x_2372_; lean_object* v___x_2373_; 
v___x_2370_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
v___x_2371_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_SolverExtension_markTerm___boxed), 14, 3);
lean_closure_set(v___x_2371_, 0, lean_box(0));
lean_closure_set(v___x_2371_, 1, v___x_2370_);
lean_closure_set(v___x_2371_, 2, v_e_2365_);
v___x_2372_ = lean_apply_2(v_inst_2366_, lean_box(0), v___x_2371_);
v___x_2373_ = lean_apply_4(v_toBind_2367_, lean_box(0), lean_box(0), v___x_2372_, v___f_2368_);
return v___x_2373_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__3(lean_object* v_inst_2374_, lean_object* v_e_2375_, lean_object* v_toBind_2376_, lean_object* v___f_2377_, lean_object* v_____r_2378_){
_start:
{
lean_object* v___x_2379_; lean_object* v___x_2380_; 
v___x_2379_ = lean_apply_1(v_inst_2374_, v_e_2375_);
v___x_2380_ = lean_apply_4(v_toBind_2376_, lean_box(0), lean_box(0), v___x_2379_, v___f_2377_);
return v___x_2380_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__4(lean_object* v___f_2381_, lean_object* v___f_2382_, lean_object* v_e_2383_, lean_object* v_toPure_2384_, lean_object* v_inst_2385_, lean_object* v_toBind_2386_, lean_object* v_inst_2387_, lean_object* v_modifyRingState_2388_, lean_object* v_s_2389_){
_start:
{
lean_object* v_vars_2390_; lean_object* v_varMap_2391_; lean_object* v___x_2392_; 
v_vars_2390_ = lean_ctor_get(v_s_2389_, 0);
lean_inc_ref(v_vars_2390_);
v_varMap_2391_ = lean_ctor_get(v_s_2389_, 1);
lean_inc_ref(v_varMap_2391_);
lean_dec_ref(v_s_2389_);
lean_inc_ref(v_e_2383_);
lean_inc_ref(v___f_2382_);
lean_inc_ref(v___f_2381_);
v___x_2392_ = l_Lean_PersistentHashMap_find_x3f___redArg(v___f_2381_, v___f_2382_, v_varMap_2391_, v_e_2383_);
lean_dec_ref(v_varMap_2391_);
if (lean_obj_tag(v___x_2392_) == 1)
{
lean_object* v_val_2393_; lean_object* v___x_2394_; 
lean_dec_ref(v_vars_2390_);
lean_dec(v_modifyRingState_2388_);
lean_dec(v_inst_2387_);
lean_dec(v_toBind_2386_);
lean_dec(v_inst_2385_);
lean_dec_ref(v_e_2383_);
lean_dec_ref(v___f_2382_);
lean_dec_ref(v___f_2381_);
v_val_2393_ = lean_ctor_get(v___x_2392_, 0);
lean_inc(v_val_2393_);
lean_dec_ref_known(v___x_2392_, 1);
v___x_2394_ = lean_apply_2(v_toPure_2384_, lean_box(0), v_val_2393_);
return v___x_2394_;
}
else
{
lean_object* v_size_2395_; lean_object* v___f_2396_; lean_object* v___f_2397_; lean_object* v___f_2398_; lean_object* v___f_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; 
lean_dec(v___x_2392_);
v_size_2395_ = lean_ctor_get(v_vars_2390_, 2);
lean_inc_n(v_size_2395_, 2);
lean_dec_ref(v_vars_2390_);
lean_inc_ref_n(v_e_2383_, 2);
v___f_2396_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__0), 5, 4);
lean_closure_set(v___f_2396_, 0, v_e_2383_);
lean_closure_set(v___f_2396_, 1, v___f_2381_);
lean_closure_set(v___f_2396_, 2, v___f_2382_);
lean_closure_set(v___f_2396_, 3, v_size_2395_);
v___f_2397_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2397_, 0, v_toPure_2384_);
lean_closure_set(v___f_2397_, 1, v_size_2395_);
lean_inc_n(v_toBind_2386_, 2);
v___f_2398_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__2), 5, 4);
lean_closure_set(v___f_2398_, 0, v_e_2383_);
lean_closure_set(v___f_2398_, 1, v_inst_2385_);
lean_closure_set(v___f_2398_, 2, v_toBind_2386_);
lean_closure_set(v___f_2398_, 3, v___f_2397_);
v___f_2399_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__3), 5, 4);
lean_closure_set(v___f_2399_, 0, v_inst_2387_);
lean_closure_set(v___f_2399_, 1, v_e_2383_);
lean_closure_set(v___f_2399_, 2, v_toBind_2386_);
lean_closure_set(v___f_2399_, 3, v___f_2398_);
v___x_2400_ = lean_apply_1(v_modifyRingState_2388_, v___f_2396_);
v___x_2401_ = lean_apply_4(v_toBind_2386_, lean_box(0), lean_box(0), v___x_2400_, v___f_2399_);
return v___x_2401_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg(lean_object* v_inst_2404_, lean_object* v_inst_2405_, lean_object* v_inst_2406_, lean_object* v_inst_2407_, lean_object* v_e_2408_){
_start:
{
lean_object* v_toApplicative_2409_; lean_object* v_toBind_2410_; lean_object* v_getRingState_2411_; lean_object* v_modifyRingState_2412_; lean_object* v_toPure_2413_; lean_object* v___f_2414_; lean_object* v___f_2415_; lean_object* v___f_2416_; lean_object* v___x_2417_; 
v_toApplicative_2409_ = lean_ctor_get(v_inst_2405_, 0);
lean_inc_ref(v_toApplicative_2409_);
v_toBind_2410_ = lean_ctor_get(v_inst_2405_, 1);
lean_inc_n(v_toBind_2410_, 2);
lean_dec_ref(v_inst_2405_);
v_getRingState_2411_ = lean_ctor_get(v_inst_2406_, 0);
lean_inc(v_getRingState_2411_);
v_modifyRingState_2412_ = lean_ctor_get(v_inst_2406_, 1);
lean_inc(v_modifyRingState_2412_);
lean_dec_ref(v_inst_2406_);
v_toPure_2413_ = lean_ctor_get(v_toApplicative_2409_, 1);
lean_inc(v_toPure_2413_);
lean_dec_ref(v_toApplicative_2409_);
v___f_2414_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___closed__0));
v___f_2415_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___closed__1));
v___f_2416_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__4), 9, 8);
lean_closure_set(v___f_2416_, 0, v___f_2414_);
lean_closure_set(v___f_2416_, 1, v___f_2415_);
lean_closure_set(v___f_2416_, 2, v_e_2408_);
lean_closure_set(v___f_2416_, 3, v_toPure_2413_);
lean_closure_set(v___f_2416_, 4, v_inst_2404_);
lean_closure_set(v___f_2416_, 5, v_toBind_2410_);
lean_closure_set(v___f_2416_, 6, v_inst_2407_);
lean_closure_set(v___f_2416_, 7, v_modifyRingState_2412_);
v___x_2417_ = lean_apply_4(v_toBind_2410_, lean_box(0), lean_box(0), v_getRingState_2411_, v___f_2416_);
return v___x_2417_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore(lean_object* v_m_2418_, lean_object* v_inst_2419_, lean_object* v_inst_2420_, lean_object* v_inst_2421_, lean_object* v_inst_2422_, lean_object* v_e_2423_){
_start:
{
lean_object* v___x_2424_; 
v___x_2424_ = l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg(v_inst_2419_, v_inst_2420_, v_inst_2421_, v_inst_2422_, v_e_2423_);
return v___x_2424_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___lam__0(lean_object* v_e_2425_, lean_object* v___y_2426_, lean_object* v___y_2427_, lean_object* v___y_2428_, lean_object* v___y_2429_, lean_object* v___y_2430_, lean_object* v___y_2431_, lean_object* v___y_2432_, lean_object* v___y_2433_, lean_object* v___y_2434_, lean_object* v___y_2435_, lean_object* v___y_2436_){
_start:
{
return l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg(v_e_2425_, v___y_2426_, v___y_2427_, v___y_2431_, v___y_2432_, v___y_2433_, v___y_2434_, v___y_2435_, v___y_2436_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___lam__0___boxed(lean_object* v_e_2440_, lean_object* v___y_2441_, lean_object* v___y_2442_, lean_object* v___y_2443_, lean_object* v___y_2444_, lean_object* v___y_2445_, lean_object* v___y_2446_, lean_object* v___y_2447_, lean_object* v___y_2448_, lean_object* v___y_2449_, lean_object* v___y_2450_, lean_object* v___y_2451_, lean_object* v___y_2452_){
_start:
{
lean_object* v_res_2453_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___lam__0(v_e_2440_, v___y_2441_, v___y_2442_, v___y_2443_, v___y_2444_, v___y_2445_, v___y_2446_, v___y_2447_, v___y_2448_, v___y_2449_, v___y_2450_, v___y_2451_);
v_res_2453_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2453_, 0, _res.v0);
}
lean_dec(v___y_2451_);
lean_dec_ref(v___y_2450_);
lean_dec(v___y_2449_);
lean_dec_ref(v___y_2448_);
lean_dec(v___y_2447_);
lean_dec_ref(v___y_2446_);
lean_dec(v___y_2445_);
lean_dec_ref(v___y_2444_);
lean_dec(v___y_2443_);
lean_dec(v___y_2442_);
lean_dec_ref(v___y_2441_);
return v_res_2453_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2457_; lean_object* v___x_2458_; 
v___x_2457_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__0));
v___x_2458_ = l_Lean_stringToMessageData(v___x_2457_);
return v___x_2458_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0(lean_object* v___x_2459_, lean_object* v___x_2460_, lean_object* v___f_2461_, lean_object* v___x_2462_, lean_object* v___f_2463_, lean_object* v_e_2464_, lean_object* v___y_2465_, lean_object* v___y_2466_, lean_object* v___y_2467_, lean_object* v___y_2468_, lean_object* v___y_2469_, lean_object* v___y_2470_, lean_object* v___y_2471_, lean_object* v___y_2472_, lean_object* v___y_2473_, lean_object* v___y_2474_, lean_object* v___y_2475_){
_start:
{
lean_object* v___y_2477_; uint8_t v___y_2478_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_e_2464_, v___y_2466_);
v___y_2477_ = _res.v0;
v___y_2478_ = _res.v1;
}
if (v___y_2478_ == 0)
{
uint8_t v___x_2479_; 
v___x_2479_ = lean_unbox(v___y_2477_);
lean_dec(v___y_2477_);
if (v___x_2479_ == 0)
{
lean_object* v___x_2480_; lean_object* v___x_2481_; lean_object* v___x_2482_; lean_object* v___x_1339__overap_2483_; lean_object* v___x_2484_; 
v___x_2480_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__1);
lean_inc_ref(v_e_2464_);
v___x_2481_ = l_Lean_indentExpr(v_e_2464_);
v___x_2482_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2482_, 0, v___x_2480_);
lean_ctor_set(v___x_2482_, 1, v___x_2481_);
lean_inc_ref(v___x_2459_);
v___x_1339__overap_2483_ = l_Lean_throwError___redArg(v___x_2459_, v___x_2460_, v___x_2482_);
lean_inc(v___y_2475_);
lean_inc_ref(v___y_2474_);
lean_inc(v___y_2473_);
lean_inc_ref(v___y_2472_);
lean_inc(v___y_2471_);
lean_inc_ref(v___y_2470_);
lean_inc(v___y_2469_);
lean_inc_ref(v___y_2468_);
lean_inc(v___y_2467_);
lean_inc(v___y_2466_);
lean_inc_ref(v___y_2465_);
v___x_2484_ = lean_apply_12(v___x_1339__overap_2483_, v___y_2465_, v___y_2466_, v___y_2467_, v___y_2468_, v___y_2469_, v___y_2470_, v___y_2471_, v___y_2472_, v___y_2473_, v___y_2474_, v___y_2475_, lean_box(0));
if (lean_obj_tag(v___x_2484_) == 0)
{
lean_object* v___x_1342__overap_2485_; lean_object* v___x_2486_; 
lean_dec_ref_known(v___x_2484_, 1);
v___x_1342__overap_2485_ = l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg(v___f_2461_, v___x_2459_, v___x_2462_, v___f_2463_, v_e_2464_);
lean_inc(v___y_2475_);
lean_inc_ref(v___y_2474_);
lean_inc(v___y_2473_);
lean_inc_ref(v___y_2472_);
lean_inc(v___y_2471_);
lean_inc_ref(v___y_2470_);
lean_inc(v___y_2469_);
lean_inc_ref(v___y_2468_);
lean_inc(v___y_2467_);
lean_inc(v___y_2466_);
lean_inc_ref(v___y_2465_);
v___x_2486_ = lean_apply_12(v___x_1342__overap_2485_, v___y_2465_, v___y_2466_, v___y_2467_, v___y_2468_, v___y_2469_, v___y_2470_, v___y_2471_, v___y_2472_, v___y_2473_, v___y_2474_, v___y_2475_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2486_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2486_);
lean_dec_ref(v___x_2486_);
return _res;
}
else
{
lean_object* v_a_2487_; uint8_t v_tag_2488_; 
lean_dec_ref(v_e_2464_);
lean_dec_ref(v___f_2463_);
lean_dec_ref(v___x_2462_);
lean_dec(v___f_2461_);
lean_dec_ref(v___x_2459_);
v_a_2487_ = lean_ctor_get(v___x_2484_, 0);
lean_inc(v_a_2487_);
lean_dec_ref_known(v___x_2484_, 1);
v_tag_2488_ = 1;
struct lean_results_1 _res = {v_a_2487_, v_tag_2488_};
return _res;
}
}
else
{
lean_object* v___x_1346__overap_2489_; lean_object* v___x_2490_; 
lean_dec_ref(v___x_2460_);
v___x_1346__overap_2489_ = l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg(v___f_2461_, v___x_2459_, v___x_2462_, v___f_2463_, v_e_2464_);
lean_inc(v___y_2475_);
lean_inc_ref(v___y_2474_);
lean_inc(v___y_2473_);
lean_inc_ref(v___y_2472_);
lean_inc(v___y_2471_);
lean_inc_ref(v___y_2470_);
lean_inc(v___y_2469_);
lean_inc_ref(v___y_2468_);
lean_inc(v___y_2467_);
lean_inc(v___y_2466_);
lean_inc_ref(v___y_2465_);
v___x_2490_ = lean_apply_12(v___x_1346__overap_2489_, v___y_2465_, v___y_2466_, v___y_2467_, v___y_2468_, v___y_2469_, v___y_2470_, v___y_2471_, v___y_2472_, v___y_2473_, v___y_2474_, v___y_2475_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2490_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2490_);
lean_dec_ref(v___x_2490_);
return _res;
}
}
else
{
uint8_t v_tag_2491_; 
lean_dec_ref(v_e_2464_);
lean_dec_ref(v___f_2463_);
lean_dec_ref(v___x_2462_);
lean_dec(v___f_2461_);
lean_dec_ref(v___x_2460_);
lean_dec_ref(v___x_2459_);
v_tag_2491_ = 1;
struct lean_results_1 _res = {v___y_2477_, v_tag_2491_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___boxed(lean_object** _args){
lean_object* v___x_2492_ = _args[0];
lean_object* v___x_2493_ = _args[1];
lean_object* v___f_2494_ = _args[2];
lean_object* v___x_2495_ = _args[3];
lean_object* v___f_2496_ = _args[4];
lean_object* v_e_2497_ = _args[5];
lean_object* v___y_2498_ = _args[6];
lean_object* v___y_2499_ = _args[7];
lean_object* v___y_2500_ = _args[8];
lean_object* v___y_2501_ = _args[9];
lean_object* v___y_2502_ = _args[10];
lean_object* v___y_2503_ = _args[11];
lean_object* v___y_2504_ = _args[12];
lean_object* v___y_2505_ = _args[13];
lean_object* v___y_2506_ = _args[14];
lean_object* v___y_2507_ = _args[15];
lean_object* v___y_2508_ = _args[16];
lean_object* v___y_2509_ = _args[17];
_start:
{
lean_object* v_res_2510_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0(v___x_2492_, v___x_2493_, v___f_2494_, v___x_2495_, v___f_2496_, v_e_2497_, v___y_2498_, v___y_2499_, v___y_2500_, v___y_2501_, v___y_2502_, v___y_2503_, v___y_2504_, v___y_2505_, v___y_2506_, v___y_2507_, v___y_2508_);
v_res_2510_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2510_, 0, _res.v0);
}
lean_dec(v___y_2508_);
lean_dec_ref(v___y_2507_);
lean_dec(v___y_2506_);
lean_dec_ref(v___y_2505_);
lean_dec(v___y_2504_);
lean_dec_ref(v___y_2503_);
lean_dec(v___y_2502_);
lean_dec_ref(v___y_2501_);
lean_dec(v___y_2500_);
lean_dec(v___y_2499_);
lean_dec_ref(v___y_2498_);
return v_res_2510_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__0(void){
_start:
{
lean_object* v___x_2511_; 
v___x_2511_ = l_instMonadEIO___redArg();
return v___x_2511_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__1(void){
_start:
{
lean_object* v___x_2512_; lean_object* v___x_2513_; 
v___x_2512_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__0, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__0_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__0);
v___x_2513_ = l_StateRefT_x27_instMonad___redArg(v___x_2512_);
return v___x_2513_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__7(void){
_start:
{
lean_object* v___x_2519_; lean_object* v___f_2520_; 
v___x_2519_ = l_Lean_instMonadExceptOfExceptionCoreM;
v___f_2520_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2520_, 0, v___x_2519_);
return v___f_2520_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__8(void){
_start:
{
lean_object* v___x_2521_; lean_object* v___f_2522_; 
v___x_2521_ = l_Lean_instMonadExceptOfExceptionCoreM;
v___f_2522_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2522_, 0, v___x_2521_);
return v___f_2522_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9(void){
_start:
{
lean_object* v___f_2523_; lean_object* v___f_2524_; lean_object* v___x_2525_; 
v___f_2523_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__8, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__8_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__8);
v___f_2524_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__7, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__7_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__7);
v___x_2525_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2525_, 0, v___f_2524_);
lean_ctor_set(v___x_2525_, 1, v___f_2523_);
return v___x_2525_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__10(void){
_start:
{
lean_object* v___x_2526_; lean_object* v___f_2527_; 
v___x_2526_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9);
v___f_2527_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2527_, 0, v___x_2526_);
return v___f_2527_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__11(void){
_start:
{
lean_object* v___x_2528_; lean_object* v___f_2529_; 
v___x_2528_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9);
v___f_2529_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2529_, 0, v___x_2528_);
return v___f_2529_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12(void){
_start:
{
lean_object* v___f_2530_; lean_object* v___f_2531_; lean_object* v___x_2532_; 
v___f_2530_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__11, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__11_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__11);
v___f_2531_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__10, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__10_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__10);
v___x_2532_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2532_, 0, v___f_2531_);
lean_ctor_set(v___x_2532_, 1, v___f_2530_);
return v___x_2532_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__13(void){
_start:
{
lean_object* v___x_2533_; lean_object* v___f_2534_; 
v___x_2533_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12);
v___f_2534_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2534_, 0, v___x_2533_);
return v___f_2534_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__14(void){
_start:
{
lean_object* v___x_2535_; lean_object* v___f_2536_; 
v___x_2535_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12);
v___f_2536_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2536_, 0, v___x_2535_);
return v___f_2536_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15(void){
_start:
{
lean_object* v___f_2537_; lean_object* v___f_2538_; lean_object* v___x_2539_; 
v___f_2537_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__14, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__14_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__14);
v___f_2538_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__13, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__13_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__13);
v___x_2539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2539_, 0, v___f_2538_);
lean_ctor_set(v___x_2539_, 1, v___f_2537_);
return v___x_2539_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__16(void){
_start:
{
lean_object* v___x_2540_; lean_object* v___f_2541_; 
v___x_2540_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15);
v___f_2541_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2541_, 0, v___x_2540_);
return v___f_2541_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__17(void){
_start:
{
lean_object* v___x_2542_; lean_object* v___f_2543_; 
v___x_2542_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15);
v___f_2543_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2543_, 0, v___x_2542_);
return v___f_2543_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18(void){
_start:
{
lean_object* v___f_2544_; lean_object* v___f_2545_; lean_object* v___x_2546_; 
v___f_2544_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__17, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__17_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__17);
v___f_2545_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__16, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__16_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__16);
v___x_2546_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2546_, 0, v___f_2545_);
lean_ctor_set(v___x_2546_, 1, v___f_2544_);
return v___x_2546_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__19(void){
_start:
{
lean_object* v___x_2547_; lean_object* v___f_2548_; 
v___x_2547_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18);
v___f_2548_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2548_, 0, v___x_2547_);
return v___f_2548_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__20(void){
_start:
{
lean_object* v___x_2549_; lean_object* v___f_2550_; 
v___x_2549_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18);
v___f_2550_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2550_, 0, v___x_2549_);
return v___f_2550_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21(void){
_start:
{
lean_object* v___f_2551_; lean_object* v___f_2552_; lean_object* v___x_2553_; 
v___f_2551_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__20, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__20_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__20);
v___f_2552_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__19, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__19_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__19);
v___x_2553_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2553_, 0, v___f_2552_);
lean_ctor_set(v___x_2553_, 1, v___f_2551_);
return v___x_2553_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__22(void){
_start:
{
lean_object* v___x_2554_; lean_object* v___f_2555_; 
v___x_2554_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21);
v___f_2555_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2555_, 0, v___x_2554_);
return v___f_2555_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__23(void){
_start:
{
lean_object* v___x_2556_; lean_object* v___f_2557_; 
v___x_2556_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21);
v___f_2557_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2557_, 0, v___x_2556_);
return v___f_2557_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24(void){
_start:
{
lean_object* v___f_2558_; lean_object* v___f_2559_; lean_object* v___x_2560_; 
v___f_2558_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__23, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__23_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__23);
v___f_2559_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__22, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__22_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__22);
v___x_2560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2560_, 0, v___f_2559_);
lean_ctor_set(v___x_2560_, 1, v___f_2558_);
return v___x_2560_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__25(void){
_start:
{
lean_object* v___x_2561_; lean_object* v___f_2562_; 
v___x_2561_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24);
v___f_2562_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2562_, 0, v___x_2561_);
return v___f_2562_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__26(void){
_start:
{
lean_object* v___x_2563_; lean_object* v___f_2564_; 
v___x_2563_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24);
v___f_2564_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2564_, 0, v___x_2563_);
return v___f_2564_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27(void){
_start:
{
lean_object* v___f_2565_; lean_object* v___f_2566_; lean_object* v___x_2567_; 
v___f_2565_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__26, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__26_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__26);
v___f_2566_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__25, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__25_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__25);
v___x_2567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2567_, 0, v___f_2566_);
lean_ctor_set(v___x_2567_, 1, v___f_2565_);
return v___x_2567_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__28(void){
_start:
{
lean_object* v___x_2568_; lean_object* v___f_2569_; 
v___x_2568_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27);
v___f_2569_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2569_, 0, v___x_2568_);
return v___f_2569_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__29(void){
_start:
{
lean_object* v___x_2570_; lean_object* v___f_2571_; 
v___x_2570_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27);
v___f_2571_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2571_, 0, v___x_2570_);
return v___f_2571_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30(void){
_start:
{
lean_object* v___f_2572_; lean_object* v___f_2573_; lean_object* v___x_2574_; 
v___f_2572_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__29, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__29_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__29);
v___f_2573_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__28, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__28_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__28);
v___x_2574_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2574_, 0, v___f_2573_);
lean_ctor_set(v___x_2574_, 1, v___f_2572_);
return v___x_2574_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__31(void){
_start:
{
lean_object* v___x_2575_; lean_object* v___f_2576_; 
v___x_2575_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30);
v___f_2576_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2576_, 0, v___x_2575_);
return v___f_2576_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__32(void){
_start:
{
lean_object* v___x_2577_; lean_object* v___f_2578_; 
v___x_2577_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30);
v___f_2578_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2578_, 0, v___x_2577_);
return v___f_2578_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__33(void){
_start:
{
lean_object* v___f_2579_; lean_object* v___f_2580_; lean_object* v___x_2581_; 
v___f_2579_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__32, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__32_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__32);
v___f_2580_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__31, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__31_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__31);
v___x_2581_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2581_, 0, v___f_2580_);
lean_ctor_set(v___x_2581_, 1, v___f_2579_);
return v___x_2581_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__37(void){
_start:
{
lean_object* v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2587_; lean_object* v___x_2588_; 
v___x_2585_ = l_Lean_Core_instMonadQuotationCoreM;
v___x_2586_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36));
v___x_2587_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__35));
v___x_2588_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_2587_, v___x_2586_, v___x_2585_);
return v___x_2588_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__38(void){
_start:
{
lean_object* v___x_2589_; lean_object* v___f_2590_; lean_object* v___f_2591_; lean_object* v___x_2592_; 
v___x_2589_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__37, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__37_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__37);
v___f_2590_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2591_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__34));
v___x_2592_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2591_, v___f_2590_, v___x_2589_);
return v___x_2592_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__39(void){
_start:
{
lean_object* v___x_2593_; lean_object* v___x_2594_; lean_object* v___x_2595_; lean_object* v___x_2596_; 
v___x_2593_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__38, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__38_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__38);
v___x_2594_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36));
v___x_2595_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__35));
v___x_2596_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_2595_, v___x_2594_, v___x_2593_);
return v___x_2596_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__40(void){
_start:
{
lean_object* v___x_2597_; lean_object* v___f_2598_; lean_object* v___f_2599_; lean_object* v___x_2600_; 
v___x_2597_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__39, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__39_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__39);
v___f_2598_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2599_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__34));
v___x_2600_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2599_, v___f_2598_, v___x_2597_);
return v___x_2600_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__41(void){
_start:
{
lean_object* v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; 
v___x_2601_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__40, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__40_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__40);
v___x_2602_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36));
v___x_2603_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__35));
v___x_2604_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_2603_, v___x_2602_, v___x_2601_);
return v___x_2604_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__42(void){
_start:
{
lean_object* v___x_2605_; lean_object* v___f_2606_; lean_object* v___f_2607_; lean_object* v___x_2608_; 
v___x_2605_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__41, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__41_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__41);
v___f_2606_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2607_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__34));
v___x_2608_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2607_, v___f_2606_, v___x_2605_);
return v___x_2608_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__43(void){
_start:
{
lean_object* v___x_2609_; lean_object* v___f_2610_; lean_object* v___f_2611_; lean_object* v___x_2612_; 
v___x_2609_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__42, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__42_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__42);
v___f_2610_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2611_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__34));
v___x_2612_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2611_, v___f_2610_, v___x_2609_);
return v___x_2612_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__44(void){
_start:
{
lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; 
v___x_2613_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__43, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__43_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__43);
v___x_2614_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36));
v___x_2615_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__35));
v___x_2616_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_2615_, v___x_2614_, v___x_2613_);
return v___x_2616_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__45(void){
_start:
{
lean_object* v___x_2617_; lean_object* v___f_2618_; lean_object* v___f_2619_; lean_object* v___x_2620_; 
v___x_2617_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__44, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__44_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__44);
v___f_2618_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2619_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__34));
v___x_2620_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2619_, v___f_2618_, v___x_2617_);
return v___x_2620_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__48(void){
_start:
{
lean_object* v___x_2625_; lean_object* v___x_2626_; lean_object* v___f_2627_; 
v___x_2625_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36));
v___x_2626_ = l_Lean_Meta_instAddMessageContextMetaM;
v___f_2627_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2627_, 0, v___x_2626_);
lean_closure_set(v___f_2627_, 1, v___x_2625_);
return v___f_2627_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__49(void){
_start:
{
lean_object* v___f_2628_; lean_object* v___f_2629_; lean_object* v___f_2630_; 
v___f_2628_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2629_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__48, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__48_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__48);
v___f_2630_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2630_, 0, v___f_2629_);
lean_closure_set(v___f_2630_, 1, v___f_2628_);
return v___f_2630_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__50(void){
_start:
{
lean_object* v___x_2631_; lean_object* v___f_2632_; lean_object* v___f_2633_; 
v___x_2631_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36));
v___f_2632_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__49, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__49_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__49);
v___f_2633_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2633_, 0, v___f_2632_);
lean_closure_set(v___f_2633_, 1, v___x_2631_);
return v___f_2633_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__51(void){
_start:
{
lean_object* v___f_2634_; lean_object* v___f_2635_; lean_object* v___f_2636_; 
v___f_2634_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2635_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__50, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__50_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__50);
v___f_2636_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2636_, 0, v___f_2635_);
lean_closure_set(v___f_2636_, 1, v___f_2634_);
return v___f_2636_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__52(void){
_start:
{
lean_object* v___f_2637_; lean_object* v___f_2638_; lean_object* v___f_2639_; 
v___f_2637_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2638_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__51, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__51_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__51);
v___f_2639_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2639_, 0, v___f_2638_);
lean_closure_set(v___f_2639_, 1, v___f_2637_);
return v___f_2639_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__53(void){
_start:
{
lean_object* v___x_2640_; lean_object* v___f_2641_; lean_object* v___f_2642_; 
v___x_2640_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36));
v___f_2641_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__52, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__52_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__52);
v___f_2642_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2642_, 0, v___f_2641_);
lean_closure_set(v___f_2642_, 1, v___x_2640_);
return v___f_2642_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__54(void){
_start:
{
lean_object* v___f_2643_; lean_object* v___f_2644_; lean_object* v___f_2645_; 
v___f_2643_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2644_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__53, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__53_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__53);
v___f_2645_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2645_, 0, v___f_2644_);
lean_closure_set(v___f_2645_, 1, v___f_2643_);
return v___f_2645_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM(void){
_start:
{
lean_object* v___x_2646_; lean_object* v_toApplicative_2647_; lean_object* v_toFunctor_2648_; lean_object* v_toSeq_2649_; lean_object* v_toSeqLeft_2650_; lean_object* v_toSeqRight_2651_; lean_object* v___f_2652_; lean_object* v___f_2653_; lean_object* v___f_2654_; lean_object* v___f_2655_; lean_object* v___x_2656_; lean_object* v___f_2657_; lean_object* v___f_2658_; lean_object* v___f_2659_; lean_object* v___x_2660_; lean_object* v___x_2661_; lean_object* v___x_2662_; lean_object* v_toApplicative_2663_; lean_object* v___x_2665_; uint8_t v_isShared_2666_; uint8_t v_isSharedCheck_2716_; 
v___x_2646_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__1);
v_toApplicative_2647_ = lean_ctor_get(v___x_2646_, 0);
v_toFunctor_2648_ = lean_ctor_get(v_toApplicative_2647_, 0);
v_toSeq_2649_ = lean_ctor_get(v_toApplicative_2647_, 2);
v_toSeqLeft_2650_ = lean_ctor_get(v_toApplicative_2647_, 3);
v_toSeqRight_2651_ = lean_ctor_get(v_toApplicative_2647_, 4);
v___f_2652_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__2));
v___f_2653_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__3));
lean_inc_ref_n(v_toFunctor_2648_, 2);
v___f_2654_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2654_, 0, v_toFunctor_2648_);
v___f_2655_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2655_, 0, v_toFunctor_2648_);
v___x_2656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2656_, 0, v___f_2654_);
lean_ctor_set(v___x_2656_, 1, v___f_2655_);
lean_inc(v_toSeqRight_2651_);
v___f_2657_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2657_, 0, v_toSeqRight_2651_);
lean_inc(v_toSeqLeft_2650_);
v___f_2658_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2658_, 0, v_toSeqLeft_2650_);
lean_inc(v_toSeq_2649_);
v___f_2659_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2659_, 0, v_toSeq_2649_);
v___x_2660_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2660_, 0, v___x_2656_);
lean_ctor_set(v___x_2660_, 1, v___f_2652_);
lean_ctor_set(v___x_2660_, 2, v___f_2659_);
lean_ctor_set(v___x_2660_, 3, v___f_2658_);
lean_ctor_set(v___x_2660_, 4, v___f_2657_);
v___x_2661_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2661_, 0, v___x_2660_);
lean_ctor_set(v___x_2661_, 1, v___f_2653_);
v___x_2662_ = l_StateRefT_x27_instMonad___redArg(v___x_2661_);
v_toApplicative_2663_ = lean_ctor_get(v___x_2662_, 0);
v_isSharedCheck_2716_ = !lean_is_exclusive(v___x_2662_);
if (v_isSharedCheck_2716_ == 0)
{
lean_object* v_unused_2717_; 
v_unused_2717_ = lean_ctor_get(v___x_2662_, 1);
lean_dec(v_unused_2717_);
v___x_2665_ = v___x_2662_;
v_isShared_2666_ = v_isSharedCheck_2716_;
goto v_resetjp_2664_;
}
else
{
lean_inc(v_toApplicative_2663_);
lean_dec(v___x_2662_);
v___x_2665_ = lean_box(0);
v_isShared_2666_ = v_isSharedCheck_2716_;
goto v_resetjp_2664_;
}
v_resetjp_2664_:
{
lean_object* v_toFunctor_2667_; lean_object* v_toSeq_2668_; lean_object* v_toSeqLeft_2669_; lean_object* v_toSeqRight_2670_; lean_object* v___x_2672_; uint8_t v_isShared_2673_; uint8_t v_isSharedCheck_2714_; 
v_toFunctor_2667_ = lean_ctor_get(v_toApplicative_2663_, 0);
v_toSeq_2668_ = lean_ctor_get(v_toApplicative_2663_, 2);
v_toSeqLeft_2669_ = lean_ctor_get(v_toApplicative_2663_, 3);
v_toSeqRight_2670_ = lean_ctor_get(v_toApplicative_2663_, 4);
v_isSharedCheck_2714_ = !lean_is_exclusive(v_toApplicative_2663_);
if (v_isSharedCheck_2714_ == 0)
{
lean_object* v_unused_2715_; 
v_unused_2715_ = lean_ctor_get(v_toApplicative_2663_, 1);
lean_dec(v_unused_2715_);
v___x_2672_ = v_toApplicative_2663_;
v_isShared_2673_ = v_isSharedCheck_2714_;
goto v_resetjp_2671_;
}
else
{
lean_inc(v_toSeqRight_2670_);
lean_inc(v_toSeqLeft_2669_);
lean_inc(v_toSeq_2668_);
lean_inc(v_toFunctor_2667_);
lean_dec(v_toApplicative_2663_);
v___x_2672_ = lean_box(0);
v_isShared_2673_ = v_isSharedCheck_2714_;
goto v_resetjp_2671_;
}
v_resetjp_2671_:
{
lean_object* v___f_2674_; lean_object* v___f_2675_; lean_object* v___f_2676_; lean_object* v___f_2677_; lean_object* v___x_2678_; lean_object* v___f_2679_; lean_object* v___f_2680_; lean_object* v___f_2681_; lean_object* v___x_2683_; 
v___f_2674_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__4));
v___f_2675_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__5));
lean_inc_ref(v_toFunctor_2667_);
v___f_2676_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2676_, 0, v_toFunctor_2667_);
v___f_2677_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2677_, 0, v_toFunctor_2667_);
v___x_2678_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2678_, 0, v___f_2676_);
lean_ctor_set(v___x_2678_, 1, v___f_2677_);
v___f_2679_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2679_, 0, v_toSeqRight_2670_);
v___f_2680_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2680_, 0, v_toSeqLeft_2669_);
v___f_2681_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2681_, 0, v_toSeq_2668_);
if (v_isShared_2673_ == 0)
{
lean_ctor_set(v___x_2672_, 4, v___f_2679_);
lean_ctor_set(v___x_2672_, 3, v___f_2680_);
lean_ctor_set(v___x_2672_, 2, v___f_2681_);
lean_ctor_set(v___x_2672_, 1, v___f_2674_);
lean_ctor_set(v___x_2672_, 0, v___x_2678_);
v___x_2683_ = v___x_2672_;
goto v_reusejp_2682_;
}
else
{
lean_object* v_reuseFailAlloc_2713_; 
v_reuseFailAlloc_2713_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2713_, 0, v___x_2678_);
lean_ctor_set(v_reuseFailAlloc_2713_, 1, v___f_2674_);
lean_ctor_set(v_reuseFailAlloc_2713_, 2, v___f_2681_);
lean_ctor_set(v_reuseFailAlloc_2713_, 3, v___f_2680_);
lean_ctor_set(v_reuseFailAlloc_2713_, 4, v___f_2679_);
v___x_2683_ = v_reuseFailAlloc_2713_;
goto v_reusejp_2682_;
}
v_reusejp_2682_:
{
lean_object* v___x_2685_; 
if (v_isShared_2666_ == 0)
{
lean_ctor_set(v___x_2665_, 1, v___f_2675_);
lean_ctor_set(v___x_2665_, 0, v___x_2683_);
v___x_2685_ = v___x_2665_;
goto v_reusejp_2684_;
}
else
{
lean_object* v_reuseFailAlloc_2712_; 
v_reuseFailAlloc_2712_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2712_, 0, v___x_2683_);
lean_ctor_set(v_reuseFailAlloc_2712_, 1, v___f_2675_);
v___x_2685_ = v_reuseFailAlloc_2712_;
goto v_reusejp_2684_;
}
v_reusejp_2684_:
{
lean_object* v___x_2686_; lean_object* v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; lean_object* v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; lean_object* v___x_2693_; lean_object* v_toApplicative_2694_; lean_object* v_toBind_2695_; lean_object* v_getCommRingState_2696_; lean_object* v_modifyCommRingState_2697_; lean_object* v_toPure_2698_; lean_object* v___f_2699_; lean_object* v___f_2700_; lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; lean_object* v_toMonadRef_2705_; lean_object* v___f_2706_; lean_object* v___f_2707_; lean_object* v___f_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; lean_object* v___f_2711_; 
v___x_2686_ = l_StateRefT_x27_instMonad___redArg(v___x_2685_);
v___x_2687_ = l_ReaderT_instMonad___redArg(v___x_2686_);
v___x_2688_ = l_StateRefT_x27_instMonad___redArg(v___x_2687_);
v___x_2689_ = l_ReaderT_instMonad___redArg(v___x_2688_);
v___x_2690_ = l_ReaderT_instMonad___redArg(v___x_2689_);
v___x_2691_ = l_StateRefT_x27_instMonad___redArg(v___x_2690_);
v___x_2692_ = l_ReaderT_instMonad___redArg(v___x_2691_);
v___x_2693_ = l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM;
v_toApplicative_2694_ = lean_ctor_get(v___x_2692_, 0);
v_toBind_2695_ = lean_ctor_get(v___x_2692_, 1);
v_getCommRingState_2696_ = lean_ctor_get(v___x_2693_, 0);
v_modifyCommRingState_2697_ = lean_ctor_get(v___x_2693_, 1);
v_toPure_2698_ = lean_ctor_get(v_toApplicative_2694_, 1);
lean_inc(v_modifyCommRingState_2697_);
v___f_2699_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadOfMonadCommRingState___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2699_, 0, v_modifyCommRingState_2697_);
lean_inc(v_toPure_2698_);
v___f_2700_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadOfMonadCommRingState___redArg___lam__2), 2, 1);
lean_closure_set(v___f_2700_, 0, v_toPure_2698_);
lean_inc(v_toBind_2695_);
lean_inc(v_getCommRingState_2696_);
v___x_2701_ = lean_apply_4(v_toBind_2695_, lean_box(0), lean_box(0), v_getCommRingState_2696_, v___f_2700_);
v___x_2702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2702_, 0, v___x_2701_);
lean_ctor_set(v___x_2702_, 1, v___f_2699_);
v___x_2703_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__33, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__33_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__33);
v___x_2704_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__45, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__45_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__45);
v_toMonadRef_2705_ = lean_ctor_get(v___x_2704_, 0);
v___f_2706_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__47));
v___f_2707_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___closed__0));
v___f_2708_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__54, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__54_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__54);
lean_inc_ref(v___x_2692_);
v___x_2709_ = l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg(v___f_2708_, v___x_2692_);
lean_inc_ref(v_toMonadRef_2705_);
v___x_2710_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2710_, 0, v___x_2703_);
lean_ctor_set(v___x_2710_, 1, v_toMonadRef_2705_);
lean_ctor_set(v___x_2710_, 2, v___x_2709_);
v___f_2711_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___boxed), 18, 5);
lean_closure_set(v___f_2711_, 0, v___x_2692_);
lean_closure_set(v___f_2711_, 1, v___x_2710_);
lean_closure_set(v___f_2711_, 2, v___f_2706_);
lean_closure_set(v___f_2711_, 3, v___x_2702_);
lean_closure_set(v___f_2711_, 4, v___f_2707_);
return v___f_2711_;
}
}
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__0(void){
_start:
{
lean_object* v___x_2718_; lean_object* v_n_2719_; 
v___x_2718_ = lean_unsigned_to_nat(1u);
v_n_2719_ = l_Lean_mkRawNatLit(v___x_2718_);
return v_n_2719_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg(lean_object* v_u_2733_, lean_object* v_type_2734_, lean_object* v_semiringInst_2735_, lean_object* v_a_2736_, lean_object* v_a_2737_, lean_object* v_a_2738_, lean_object* v_a_2739_, lean_object* v_a_2740_, lean_object* v_a_2741_){
_start:
{
lean_object* v_n_2743_; lean_object* v___x_2744_; lean_object* v___x_2745_; lean_object* v___x_2746_; lean_object* v___x_2747_; lean_object* v_ofNatInst_2748_; lean_object* v___x_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; lean_object* v___y_2752_; uint8_t v___y_2753_; 
v_n_2743_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__0);
v___x_2744_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__5));
v___x_2745_ = lean_box(0);
v___x_2746_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2746_, 0, v_u_2733_);
lean_ctor_set(v___x_2746_, 1, v___x_2745_);
lean_inc_ref(v___x_2746_);
v___x_2747_ = l_Lean_mkConst(v___x_2744_, v___x_2746_);
lean_inc_ref(v_type_2734_);
v_ofNatInst_2748_ = l_Lean_mkApp3(v___x_2747_, v_type_2734_, v_semiringInst_2735_, v_n_2743_);
v___x_2749_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__7));
v___x_2750_ = l_Lean_mkConst(v___x_2749_, v___x_2746_);
v___x_2751_ = l_Lean_mkApp3(v___x_2750_, v_type_2734_, v_n_2743_, v_ofNatInst_2748_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_canon(v___x_2751_, v_a_2736_, v_a_2737_, v_a_2738_, v_a_2739_, v_a_2740_, v_a_2741_);
v___y_2752_ = _res.v0;
v___y_2753_ = _res.v1;
}
if (v___y_2753_ == 0)
{
return l_Lean_Meta_Sym_shareCommon(v___y_2752_, v_a_2736_, v_a_2737_, v_a_2738_, v_a_2739_, v_a_2740_, v_a_2741_);
}
else
{
struct lean_results_1 _res = {v___y_2752_, v___y_2753_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___boxed(lean_object* v_u_2756_, lean_object* v_type_2757_, lean_object* v_semiringInst_2758_, lean_object* v_a_2759_, lean_object* v_a_2760_, lean_object* v_a_2761_, lean_object* v_a_2762_, lean_object* v_a_2763_, lean_object* v_a_2764_, lean_object* v_a_2765_){
_start:
{
lean_object* v_res_2766_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg(v_u_2756_, v_type_2757_, v_semiringInst_2758_, v_a_2759_, v_a_2760_, v_a_2761_, v_a_2762_, v_a_2763_, v_a_2764_);
v_res_2766_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2766_, 0, _res.v0);
}
lean_dec(v_a_2764_);
lean_dec_ref(v_a_2763_);
lean_dec(v_a_2762_);
lean_dec_ref(v_a_2761_);
lean_dec(v_a_2760_);
lean_dec_ref(v_a_2759_);
return v_res_2766_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne(lean_object* v_u_2767_, lean_object* v_type_2768_, lean_object* v_semiringInst_2769_, lean_object* v_a_2770_, lean_object* v_a_2771_, lean_object* v_a_2772_, lean_object* v_a_2773_, lean_object* v_a_2774_, lean_object* v_a_2775_, lean_object* v_a_2776_, lean_object* v_a_2777_, lean_object* v_a_2778_, lean_object* v_a_2779_, lean_object* v_a_2780_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg(v_u_2767_, v_type_2768_, v_semiringInst_2769_, v_a_2775_, v_a_2776_, v_a_2777_, v_a_2778_, v_a_2779_, v_a_2780_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___boxed(lean_object* v_u_2784_, lean_object* v_type_2785_, lean_object* v_semiringInst_2786_, lean_object* v_a_2787_, lean_object* v_a_2788_, lean_object* v_a_2789_, lean_object* v_a_2790_, lean_object* v_a_2791_, lean_object* v_a_2792_, lean_object* v_a_2793_, lean_object* v_a_2794_, lean_object* v_a_2795_, lean_object* v_a_2796_, lean_object* v_a_2797_, lean_object* v_a_2798_){
_start:
{
lean_object* v_res_2799_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne(v_u_2784_, v_type_2785_, v_semiringInst_2786_, v_a_2787_, v_a_2788_, v_a_2789_, v_a_2790_, v_a_2791_, v_a_2792_, v_a_2793_, v_a_2794_, v_a_2795_, v_a_2796_, v_a_2797_);
v_res_2799_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2799_, 0, _res.v0);
}
lean_dec(v_a_2797_);
lean_dec_ref(v_a_2796_);
lean_dec(v_a_2795_);
lean_dec_ref(v_a_2794_);
lean_dec(v_a_2793_);
lean_dec_ref(v_a_2792_);
lean_dec(v_a_2791_);
lean_dec_ref(v_a_2790_);
lean_dec(v_a_2789_);
lean_dec(v_a_2788_);
lean_dec_ref(v_a_2787_);
return v_res_2799_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getOne___lam__0(lean_object* v_a_2800_, lean_object* v_s_2801_){
_start:
{
lean_object* v_toRing_2802_; lean_object* v_invFn_x3f_2803_; lean_object* v_divFn_x3f_2804_; lean_object* v_zpowFn_x3f_2805_; lean_object* v_semiringId_x3f_2806_; lean_object* v_commSemiringInst_2807_; lean_object* v_commRingInst_2808_; lean_object* v_noZeroDivInst_x3f_2809_; lean_object* v_fieldInst_x3f_2810_; lean_object* v_powIdentityInst_x3f_2811_; lean_object* v___x_2813_; uint8_t v_isShared_2814_; uint8_t v_isSharedCheck_2843_; 
v_toRing_2802_ = lean_ctor_get(v_s_2801_, 0);
v_invFn_x3f_2803_ = lean_ctor_get(v_s_2801_, 1);
v_divFn_x3f_2804_ = lean_ctor_get(v_s_2801_, 2);
v_zpowFn_x3f_2805_ = lean_ctor_get(v_s_2801_, 3);
v_semiringId_x3f_2806_ = lean_ctor_get(v_s_2801_, 4);
v_commSemiringInst_2807_ = lean_ctor_get(v_s_2801_, 5);
v_commRingInst_2808_ = lean_ctor_get(v_s_2801_, 6);
v_noZeroDivInst_x3f_2809_ = lean_ctor_get(v_s_2801_, 7);
v_fieldInst_x3f_2810_ = lean_ctor_get(v_s_2801_, 8);
v_powIdentityInst_x3f_2811_ = lean_ctor_get(v_s_2801_, 9);
v_isSharedCheck_2843_ = !lean_is_exclusive(v_s_2801_);
if (v_isSharedCheck_2843_ == 0)
{
v___x_2813_ = v_s_2801_;
v_isShared_2814_ = v_isSharedCheck_2843_;
goto v_resetjp_2812_;
}
else
{
lean_inc(v_powIdentityInst_x3f_2811_);
lean_inc(v_fieldInst_x3f_2810_);
lean_inc(v_noZeroDivInst_x3f_2809_);
lean_inc(v_commRingInst_2808_);
lean_inc(v_commSemiringInst_2807_);
lean_inc(v_semiringId_x3f_2806_);
lean_inc(v_zpowFn_x3f_2805_);
lean_inc(v_divFn_x3f_2804_);
lean_inc(v_invFn_x3f_2803_);
lean_inc(v_toRing_2802_);
lean_dec(v_s_2801_);
v___x_2813_ = lean_box(0);
v_isShared_2814_ = v_isSharedCheck_2843_;
goto v_resetjp_2812_;
}
v_resetjp_2812_:
{
lean_object* v_id_2815_; lean_object* v_type_2816_; lean_object* v_u_2817_; lean_object* v_ringInst_2818_; lean_object* v_semiringInst_2819_; lean_object* v_charInst_x3f_2820_; uint8_t v_symbolicChar_2821_; lean_object* v_addFn_x3f_2822_; lean_object* v_mulFn_x3f_2823_; lean_object* v_subFn_x3f_2824_; lean_object* v_negFn_x3f_2825_; lean_object* v_powFn_x3f_2826_; lean_object* v_intCastFn_x3f_2827_; lean_object* v_natCastFn_x3f_2828_; lean_object* v_natSMulFn_x3f_2829_; lean_object* v_intSMulFn_x3f_2830_; lean_object* v___x_2832_; uint8_t v_isShared_2833_; uint8_t v_isSharedCheck_2841_; 
v_id_2815_ = lean_ctor_get(v_toRing_2802_, 0);
v_type_2816_ = lean_ctor_get(v_toRing_2802_, 1);
v_u_2817_ = lean_ctor_get(v_toRing_2802_, 2);
v_ringInst_2818_ = lean_ctor_get(v_toRing_2802_, 3);
v_semiringInst_2819_ = lean_ctor_get(v_toRing_2802_, 4);
v_charInst_x3f_2820_ = lean_ctor_get(v_toRing_2802_, 5);
v_symbolicChar_2821_ = lean_ctor_get_uint8(v_toRing_2802_, sizeof(void*)*16);
v_addFn_x3f_2822_ = lean_ctor_get(v_toRing_2802_, 6);
v_mulFn_x3f_2823_ = lean_ctor_get(v_toRing_2802_, 7);
v_subFn_x3f_2824_ = lean_ctor_get(v_toRing_2802_, 8);
v_negFn_x3f_2825_ = lean_ctor_get(v_toRing_2802_, 9);
v_powFn_x3f_2826_ = lean_ctor_get(v_toRing_2802_, 10);
v_intCastFn_x3f_2827_ = lean_ctor_get(v_toRing_2802_, 11);
v_natCastFn_x3f_2828_ = lean_ctor_get(v_toRing_2802_, 12);
v_natSMulFn_x3f_2829_ = lean_ctor_get(v_toRing_2802_, 13);
v_intSMulFn_x3f_2830_ = lean_ctor_get(v_toRing_2802_, 14);
v_isSharedCheck_2841_ = !lean_is_exclusive(v_toRing_2802_);
if (v_isSharedCheck_2841_ == 0)
{
lean_object* v_unused_2842_; 
v_unused_2842_ = lean_ctor_get(v_toRing_2802_, 15);
lean_dec(v_unused_2842_);
v___x_2832_ = v_toRing_2802_;
v_isShared_2833_ = v_isSharedCheck_2841_;
goto v_resetjp_2831_;
}
else
{
lean_inc(v_intSMulFn_x3f_2830_);
lean_inc(v_natSMulFn_x3f_2829_);
lean_inc(v_natCastFn_x3f_2828_);
lean_inc(v_intCastFn_x3f_2827_);
lean_inc(v_powFn_x3f_2826_);
lean_inc(v_negFn_x3f_2825_);
lean_inc(v_subFn_x3f_2824_);
lean_inc(v_mulFn_x3f_2823_);
lean_inc(v_addFn_x3f_2822_);
lean_inc(v_charInst_x3f_2820_);
lean_inc(v_semiringInst_2819_);
lean_inc(v_ringInst_2818_);
lean_inc(v_u_2817_);
lean_inc(v_type_2816_);
lean_inc(v_id_2815_);
lean_dec(v_toRing_2802_);
v___x_2832_ = lean_box(0);
v_isShared_2833_ = v_isSharedCheck_2841_;
goto v_resetjp_2831_;
}
v_resetjp_2831_:
{
lean_object* v___x_2834_; lean_object* v___x_2836_; 
v___x_2834_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2834_, 0, v_a_2800_);
if (v_isShared_2833_ == 0)
{
lean_ctor_set(v___x_2832_, 15, v___x_2834_);
v___x_2836_ = v___x_2832_;
goto v_reusejp_2835_;
}
else
{
lean_object* v_reuseFailAlloc_2840_; 
v_reuseFailAlloc_2840_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_2840_, 0, v_id_2815_);
lean_ctor_set(v_reuseFailAlloc_2840_, 1, v_type_2816_);
lean_ctor_set(v_reuseFailAlloc_2840_, 2, v_u_2817_);
lean_ctor_set(v_reuseFailAlloc_2840_, 3, v_ringInst_2818_);
lean_ctor_set(v_reuseFailAlloc_2840_, 4, v_semiringInst_2819_);
lean_ctor_set(v_reuseFailAlloc_2840_, 5, v_charInst_x3f_2820_);
lean_ctor_set(v_reuseFailAlloc_2840_, 6, v_addFn_x3f_2822_);
lean_ctor_set(v_reuseFailAlloc_2840_, 7, v_mulFn_x3f_2823_);
lean_ctor_set(v_reuseFailAlloc_2840_, 8, v_subFn_x3f_2824_);
lean_ctor_set(v_reuseFailAlloc_2840_, 9, v_negFn_x3f_2825_);
lean_ctor_set(v_reuseFailAlloc_2840_, 10, v_powFn_x3f_2826_);
lean_ctor_set(v_reuseFailAlloc_2840_, 11, v_intCastFn_x3f_2827_);
lean_ctor_set(v_reuseFailAlloc_2840_, 12, v_natCastFn_x3f_2828_);
lean_ctor_set(v_reuseFailAlloc_2840_, 13, v_natSMulFn_x3f_2829_);
lean_ctor_set(v_reuseFailAlloc_2840_, 14, v_intSMulFn_x3f_2830_);
lean_ctor_set(v_reuseFailAlloc_2840_, 15, v___x_2834_);
lean_ctor_set_uint8(v_reuseFailAlloc_2840_, sizeof(void*)*16, v_symbolicChar_2821_);
v___x_2836_ = v_reuseFailAlloc_2840_;
goto v_reusejp_2835_;
}
v_reusejp_2835_:
{
lean_object* v___x_2838_; 
if (v_isShared_2814_ == 0)
{
lean_ctor_set(v___x_2813_, 0, v___x_2836_);
v___x_2838_ = v___x_2813_;
goto v_reusejp_2837_;
}
else
{
lean_object* v_reuseFailAlloc_2839_; 
v_reuseFailAlloc_2839_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2839_, 0, v___x_2836_);
lean_ctor_set(v_reuseFailAlloc_2839_, 1, v_invFn_x3f_2803_);
lean_ctor_set(v_reuseFailAlloc_2839_, 2, v_divFn_x3f_2804_);
lean_ctor_set(v_reuseFailAlloc_2839_, 3, v_zpowFn_x3f_2805_);
lean_ctor_set(v_reuseFailAlloc_2839_, 4, v_semiringId_x3f_2806_);
lean_ctor_set(v_reuseFailAlloc_2839_, 5, v_commSemiringInst_2807_);
lean_ctor_set(v_reuseFailAlloc_2839_, 6, v_commRingInst_2808_);
lean_ctor_set(v_reuseFailAlloc_2839_, 7, v_noZeroDivInst_x3f_2809_);
lean_ctor_set(v_reuseFailAlloc_2839_, 8, v_fieldInst_x3f_2810_);
lean_ctor_set(v_reuseFailAlloc_2839_, 9, v_powIdentityInst_x3f_2811_);
v___x_2838_ = v_reuseFailAlloc_2839_;
goto v_reusejp_2837_;
}
v_reusejp_2837_:
{
return v___x_2838_;
}
}
}
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_2844_, lean_object* v_k_2845_, uint8_t v_miss_2846_, size_t v_i_2847_){
_start:
{
size_t v___x_2848_; uint8_t v___x_2849_; 
v___x_2848_ = lean_array_size(v_keys_2844_);
v___x_2849_ = lean_usize_dec_lt(v_i_2847_, v___x_2848_);
if (v___x_2849_ == 0)
{
return v_miss_2846_;
}
else
{
lean_object* v_key_2850_; size_t v___x_2851_; size_t v___x_2852_; uint8_t v___x_2853_; 
v_key_2850_ = lean_array_uget_borrowed(v_keys_2844_, v_i_2847_);
v___x_2851_ = lean_ptr_addr(v_k_2845_);
v___x_2852_ = lean_ptr_addr(v_key_2850_);
v___x_2853_ = lean_usize_dec_eq(v___x_2851_, v___x_2852_);
if (v___x_2853_ == 0)
{
size_t v___x_2854_; size_t v___x_2855_; 
v___x_2854_ = ((size_t)1ULL);
v___x_2855_ = lean_usize_add(v_i_2847_, v___x_2854_);
v_i_2847_ = v___x_2855_;
goto _start;
}
else
{
return v___x_2853_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_2857_, lean_object* v_k_2858_, lean_object* v_miss_2859_, lean_object* v_i_2860_){
_start:
{
uint8_t v_miss_boxed_2861_; size_t v_i_boxed_2862_; uint8_t v_res_2863_; lean_object* v_r_2864_; 
v_miss_boxed_2861_ = lean_unbox(v_miss_2859_);
v_i_boxed_2862_ = lean_unbox_usize(v_i_2860_);
lean_dec(v_i_2860_);
v_res_2863_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___redArg(v_keys_2857_, v_k_2858_, v_miss_boxed_2861_, v_i_boxed_2862_);
lean_dec_ref(v_k_2858_);
lean_dec_ref(v_keys_2857_);
v_r_2864_ = lean_box(v_res_2863_);
return v_r_2864_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___redArg(lean_object* v_x_2865_, size_t v_x_2866_, lean_object* v_x_2867_){
_start:
{
if (lean_ptr_tag(v_x_2865_) == 0)
{
lean_object* v_es_2868_; lean_object* v___x_2869_; size_t v___x_2870_; size_t v___x_2871_; lean_object* v_j_2872_; lean_object* v___x_2873_; 
v_es_2868_ = lean_ctor_get(v_x_2865_, 0);
v___x_2869_ = lean_box(2);
v___x_2870_ = ((size_t)31ULL);
v___x_2871_ = lean_usize_land(v_x_2866_, v___x_2870_);
v_j_2872_ = lean_usize_to_nat(v___x_2871_);
v___x_2873_ = lean_array_get_borrowed(v___x_2869_, v_es_2868_, v_j_2872_);
lean_dec(v_j_2872_);
switch(lean_obj_tag(v___x_2873_))
{
case 0:
{
lean_object* v_key_2874_; size_t v___x_2875_; size_t v___x_2876_; uint8_t v___x_2877_; 
v_key_2874_ = lean_ctor_get(v___x_2873_, 0);
v___x_2875_ = lean_ptr_addr(v_x_2867_);
v___x_2876_ = lean_ptr_addr(v_key_2874_);
v___x_2877_ = lean_usize_dec_eq(v___x_2875_, v___x_2876_);
return v___x_2877_;
}
case 1:
{
lean_object* v_node_2878_; size_t v___x_2879_; size_t v___x_2880_; 
v_node_2878_ = lean_ctor_get(v___x_2873_, 0);
v___x_2879_ = ((size_t)5ULL);
v___x_2880_ = lean_usize_shift_right(v_x_2866_, v___x_2879_);
v_x_2865_ = v_node_2878_;
v_x_2866_ = v___x_2880_;
goto _start;
}
case 2:
{
uint8_t v___x_2882_; 
v___x_2882_ = 0;
return v___x_2882_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_2883_; uint8_t v___x_2884_; size_t v_i_2885_; uint8_t v___x_2886_; 
v_ks_2883_ = lean_ctor_get(v_x_2865_, 0);
v___x_2884_ = 0;
v_i_2885_ = ((size_t)0ULL);
v___x_2886_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___redArg(v_ks_2883_, v_x_2867_, v___x_2884_, v_i_2885_);
return v___x_2886_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___redArg___boxed(lean_object* v_x_2887_, lean_object* v_x_2888_, lean_object* v_x_2889_){
_start:
{
size_t v_x_8320__boxed_2890_; uint8_t v_res_2891_; lean_object* v_r_2892_; 
v_x_8320__boxed_2890_ = lean_unbox_usize(v_x_2888_);
lean_dec(v_x_2888_);
v_res_2891_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___redArg(v_x_2887_, v_x_8320__boxed_2890_, v_x_2889_);
lean_dec_ref(v_x_2889_);
lean_dec_ref(v_x_2887_);
v_r_2892_ = lean_box(v_res_2891_);
return v_r_2892_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___redArg(lean_object* v_x_2893_, lean_object* v_x_2894_){
_start:
{
size_t v___x_2895_; size_t v___x_2896_; size_t v___x_2897_; uint64_t v___x_2898_; size_t v___x_2899_; uint8_t v___x_2900_; 
v___x_2895_ = lean_ptr_addr(v_x_2894_);
v___x_2896_ = ((size_t)3ULL);
v___x_2897_ = lean_usize_shift_right(v___x_2895_, v___x_2896_);
v___x_2898_ = lean_usize_to_uint64(v___x_2897_);
v___x_2899_ = lean_uint64_to_usize(v___x_2898_);
v___x_2900_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___redArg(v_x_2893_, v___x_2899_, v_x_2894_);
return v___x_2900_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___redArg___boxed(lean_object* v_x_2901_, lean_object* v_x_2902_){
_start:
{
uint8_t v_res_2903_; lean_object* v_r_2904_; 
v_res_2903_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___redArg(v_x_2901_, v_x_2902_);
lean_dec_ref(v_x_2902_);
lean_dec_ref(v_x_2901_);
v_r_2904_ = lean_box(v_res_2903_);
return v_r_2904_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getOne(lean_object* v_a_2905_, lean_object* v_a_2906_, lean_object* v_a_2907_, lean_object* v_a_2908_, lean_object* v_a_2909_, lean_object* v_a_2910_, lean_object* v_a_2911_, lean_object* v_a_2912_, lean_object* v_a_2913_, lean_object* v_a_2914_, lean_object* v_a_2915_){
_start:
{
lean_object* v_one_2918_; lean_object* v___y_2919_; lean_object* v___y_2920_; lean_object* v___y_2921_; lean_object* v___y_2922_; lean_object* v___y_2923_; lean_object* v___y_2924_; lean_object* v___y_2925_; lean_object* v___y_2926_; lean_object* v___y_2927_; lean_object* v___y_2928_; lean_object* v___y_2929_; lean_object* v___y_2943_; uint8_t v___y_2944_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_2905_, v_a_2906_, v_a_2907_, v_a_2908_, v_a_2909_, v_a_2910_, v_a_2911_, v_a_2912_, v_a_2913_, v_a_2914_, v_a_2915_);
v___y_2943_ = _res.v0;
v___y_2944_ = _res.v1;
}
if (v___y_2944_ == 0)
{
lean_object* v_toRing_2945_; lean_object* v_one_x3f_2946_; 
v_toRing_2945_ = lean_ctor_get(v___y_2943_, 0);
lean_inc_ref(v_toRing_2945_);
lean_dec(v___y_2943_);
v_one_x3f_2946_ = lean_ctor_get(v_toRing_2945_, 15);
if (lean_obj_tag(v_one_x3f_2946_) == 1)
{
lean_object* v_val_2947_; 
lean_inc_ref(v_one_x3f_2946_);
lean_dec_ref(v_toRing_2945_);
v_val_2947_ = lean_ctor_get(v_one_x3f_2946_, 0);
lean_inc(v_val_2947_);
lean_dec_ref_known(v_one_x3f_2946_, 1);
v_one_2918_ = v_val_2947_;
v___y_2919_ = v_a_2905_;
v___y_2920_ = v_a_2906_;
v___y_2921_ = v_a_2907_;
v___y_2922_ = v_a_2908_;
v___y_2923_ = v_a_2909_;
v___y_2924_ = v_a_2910_;
v___y_2925_ = v_a_2911_;
v___y_2926_ = v_a_2912_;
v___y_2927_ = v_a_2913_;
v___y_2928_ = v_a_2914_;
v___y_2929_ = v_a_2915_;
goto v___jp_2917_;
}
else
{
lean_object* v_type_2948_; lean_object* v_u_2949_; lean_object* v_semiringInst_2950_; lean_object* v___y_2951_; uint8_t v___y_2952_; 
v_type_2948_ = lean_ctor_get(v_toRing_2945_, 1);
lean_inc_ref(v_type_2948_);
v_u_2949_ = lean_ctor_get(v_toRing_2945_, 2);
lean_inc(v_u_2949_);
v_semiringInst_2950_ = lean_ctor_get(v_toRing_2945_, 4);
lean_inc_ref(v_semiringInst_2950_);
lean_dec_ref(v_toRing_2945_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg(v_u_2949_, v_type_2948_, v_semiringInst_2950_, v_a_2910_, v_a_2911_, v_a_2912_, v_a_2913_, v_a_2914_, v_a_2915_);
v___y_2951_ = _res.v0;
v___y_2952_ = _res.v1;
}
if (v___y_2952_ == 0)
{
lean_object* v___f_2953_; lean_object* v___y_2954_; uint8_t v___y_2955_; 
lean_inc(v___y_2951_);
v___f_2953_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_getOne___lam__0), 2, 1);
lean_closure_set(v___f_2953_, 0, v___y_2951_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v___f_2953_, v_a_2905_, v_a_2911_);
v___y_2954_ = _res.v0;
v___y_2955_ = _res.v1;
}
if (v___y_2955_ == 0)
{
lean_dec(v___y_2954_);
v_one_2918_ = v___y_2951_;
v___y_2919_ = v_a_2905_;
v___y_2920_ = v_a_2906_;
v___y_2921_ = v_a_2907_;
v___y_2922_ = v_a_2908_;
v___y_2923_ = v_a_2909_;
v___y_2924_ = v_a_2910_;
v___y_2925_ = v_a_2911_;
v___y_2926_ = v_a_2912_;
v___y_2927_ = v_a_2913_;
v___y_2928_ = v_a_2914_;
v___y_2929_ = v_a_2915_;
goto v___jp_2917_;
}
else
{
uint8_t v_tag_2956_; 
lean_dec(v___y_2951_);
v_tag_2956_ = 1;
struct lean_results_1 _res = {v___y_2954_, v_tag_2956_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_2951_, v___y_2952_};
return _res;
}
}
}
else
{
uint8_t v_tag_2957_; 
v_tag_2957_ = 1;
struct lean_results_1 _res = {v___y_2943_, v_tag_2957_};
return _res;
}
v___jp_2917_:
{
lean_object* v___y_2930_; uint8_t v___y_2931_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v___y_2919_, v___y_2920_, v___y_2928_);
v___y_2930_ = _res.v0;
v___y_2931_ = _res.v1;
}
if (v___y_2931_ == 0)
{
lean_object* v_toRingState_2932_; lean_object* v_denote_2933_; uint8_t v___x_2934_; 
v_toRingState_2932_ = lean_ctor_get(v___y_2930_, 0);
lean_inc_ref(v_toRingState_2932_);
lean_dec(v___y_2930_);
v_denote_2933_ = lean_ctor_get(v_toRingState_2932_, 2);
lean_inc_ref(v_denote_2933_);
lean_dec_ref(v_toRingState_2932_);
v___x_2934_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___redArg(v_denote_2933_, v_one_2918_);
lean_dec_ref(v_denote_2933_);
if (v___x_2934_ == 0)
{
lean_object* v___x_2935_; lean_object* v___x_2936_; lean_object* v___x_2937_; 
v___x_2935_ = lean_unsigned_to_nat(0u);
v___x_2936_ = lean_box(0);
lean_inc_ref(v_one_2918_);
v___x_2937_ = lean_grind_internalize(v_one_2918_, v___x_2935_, v___x_2936_, v___y_2920_, v___y_2921_, v___y_2922_, v___y_2923_, v___y_2924_, v___y_2925_, v___y_2926_, v___y_2927_, v___y_2928_, v___y_2929_);
if (lean_ptr_tag(v___x_2937_) == 0)
{
uint8_t v_tag_2938_; 
lean_dec_ref_known(v___x_2937_, 1);
v_tag_2938_ = 0;
struct lean_results_1 _res = {v_one_2918_, v_tag_2938_};
return _res;
}
else
{
lean_object* v_a_2939_; uint8_t v_tag_2940_; 
lean_dec_ref(v_one_2918_);
v_a_2939_ = lean_ctor_get(v___x_2937_, 0);
lean_inc(v_a_2939_);
lean_dec_ref_known(v___x_2937_, 1);
v_tag_2940_ = 1;
struct lean_results_1 _res = {v_a_2939_, v_tag_2940_};
return _res;
}
}
else
{
uint8_t v_tag_2941_; 
v_tag_2941_ = 0;
struct lean_results_1 _res = {v_one_2918_, v_tag_2941_};
return _res;
}
}
else
{
uint8_t v_tag_2942_; 
lean_dec_ref(v_one_2918_);
v_tag_2942_ = 1;
struct lean_results_1 _res = {v___y_2930_, v_tag_2942_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getOne___boxed(lean_object* v_a_2958_, lean_object* v_a_2959_, lean_object* v_a_2960_, lean_object* v_a_2961_, lean_object* v_a_2962_, lean_object* v_a_2963_, lean_object* v_a_2964_, lean_object* v_a_2965_, lean_object* v_a_2966_, lean_object* v_a_2967_, lean_object* v_a_2968_, lean_object* v_a_2969_){
_start:
{
lean_object* v_res_2970_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_getOne(v_a_2958_, v_a_2959_, v_a_2960_, v_a_2961_, v_a_2962_, v_a_2963_, v_a_2964_, v_a_2965_, v_a_2966_, v_a_2967_, v_a_2968_);
v_res_2970_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2970_, 0, _res.v0);
}
lean_dec(v_a_2968_);
lean_dec_ref(v_a_2967_);
lean_dec(v_a_2966_);
lean_dec_ref(v_a_2965_);
lean_dec(v_a_2964_);
lean_dec_ref(v_a_2963_);
lean_dec(v_a_2962_);
lean_dec_ref(v_a_2961_);
lean_dec(v_a_2960_);
lean_dec(v_a_2959_);
lean_dec_ref(v_a_2958_);
return v_res_2970_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0(lean_object* v_00_u03b2_2971_, lean_object* v_x_2972_, lean_object* v_x_2973_){
_start:
{
uint8_t v___x_2974_; 
v___x_2974_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___redArg(v_x_2972_, v_x_2973_);
return v___x_2974_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___boxed(lean_object* v_00_u03b2_2975_, lean_object* v_x_2976_, lean_object* v_x_2977_){
_start:
{
uint8_t v_res_2978_; lean_object* v_r_2979_; 
v_res_2978_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0(v_00_u03b2_2975_, v_x_2976_, v_x_2977_);
lean_dec_ref(v_x_2977_);
lean_dec_ref(v_x_2976_);
v_r_2979_ = lean_box(v_res_2978_);
return v_r_2979_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0(lean_object* v_00_u03b2_2980_, lean_object* v_x_2981_, size_t v_x_2982_, lean_object* v_x_2983_){
_start:
{
uint8_t v___x_2984_; 
v___x_2984_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___redArg(v_x_2981_, v_x_2982_, v_x_2983_);
return v___x_2984_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2985_, lean_object* v_x_2986_, lean_object* v_x_2987_, lean_object* v_x_2988_){
_start:
{
size_t v_x_8475__boxed_2989_; uint8_t v_res_2990_; lean_object* v_r_2991_; 
v_x_8475__boxed_2989_ = lean_unbox_usize(v_x_2987_);
lean_dec(v_x_2987_);
v_res_2990_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0(v_00_u03b2_2985_, v_x_2986_, v_x_8475__boxed_2989_, v_x_2988_);
lean_dec_ref(v_x_2988_);
lean_dec_ref(v_x_2986_);
v_r_2991_ = lean_box(v_res_2990_);
return v_r_2991_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2992_, lean_object* v_keys_2993_, lean_object* v_vals_2994_, lean_object* v_heq_2995_, lean_object* v_k_2996_, uint8_t v_miss_2997_, size_t v_i_2998_){
_start:
{
uint8_t v___x_2999_; 
v___x_2999_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___redArg(v_keys_2993_, v_k_2996_, v_miss_2997_, v_i_2998_);
return v___x_2999_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_3000_, lean_object* v_keys_3001_, lean_object* v_vals_3002_, lean_object* v_heq_3003_, lean_object* v_k_3004_, lean_object* v_miss_3005_, lean_object* v_i_3006_){
_start:
{
uint8_t v_miss_boxed_3007_; size_t v_i_boxed_3008_; uint8_t v_res_3009_; lean_object* v_r_3010_; 
v_miss_boxed_3007_ = lean_unbox(v_miss_3005_);
v_i_boxed_3008_ = lean_unbox_usize(v_i_3006_);
lean_dec(v_i_3006_);
v_res_3009_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1(v_00_u03b2_3000_, v_keys_3001_, v_vals_3002_, v_heq_3003_, v_k_3004_, v_miss_boxed_3007_, v_i_boxed_3008_);
lean_dec_ref(v_k_3004_);
lean_dec_ref(v_vals_3002_);
lean_dec_ref(v_keys_3001_);
v_r_3010_ = lean_box(v_res_3009_);
return v_r_3010_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_SynthInstance(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Arith_Functions(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Arith_MonadVar(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Arith_Poly(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Arith_Functions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Arith_MonadVar(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Arith_Poly(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM = _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM();
lean_mark_persistent(l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM);
l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM = _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM();
lean_mark_persistent(l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM);
l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM = _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM();
lean_mark_persistent(l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM);
l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM = _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM();
lean_mark_persistent(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_SynthInstance(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Arith_Functions(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Arith_MonadVar(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Arith_Poly(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Arith_Functions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Arith_MonadVar(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Arith_Poly(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM(builtin);
}
#ifdef __cplusplus
}
#endif
