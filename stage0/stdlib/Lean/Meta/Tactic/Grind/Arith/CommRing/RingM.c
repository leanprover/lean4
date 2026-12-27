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
lean_object* l_Lean_Meta_Grind_getConfig___redArg(lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_degree(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_get_x27___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_CommRing_ringExt;
lean_object* l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_Meta_Sym_getConfig___redArg(lean_object*);
lean_object* l_Lean_Meta_Sym_reportIssue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_canon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instMonadExceptOfExceptionCoreM;
lean_object* l_StateRefT_x27_instMonadExceptOf___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_SolverExtension_markTerm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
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
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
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
lean_object* l_Lean_Meta_Sym_Arith_getArithState___redArg(lean_object*, lean_object*);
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
lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_alreadyInternalized___redArg(lean_object*, lean_object*);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_instBEqExprPtr___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_synthInstance_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxSteps___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxSteps___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxSteps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_incSteps___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_incSteps___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_incSteps___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_incSteps___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_incSteps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_incSteps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_run___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getRingId___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getRingId___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getRingId(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getRingId___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___closed__0_value;
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___lam__1___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___closed__0_value),((lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___closed__1_value)}};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___closed__2_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "`grind` internal error, invalid ringId"};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_withCheckCoeffDvd___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_withCheckCoeffDvd___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_withCheckCoeffDvd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_withCheckCoeffDvd___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroCharInst_x3f___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroCharInst_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroCharInst_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_charOneInst_x3f___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_charOneInst_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_charOneInst_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisorsInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisorsInst_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisors(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisors___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_hasChar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_hasChar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 60, .m_capacity = 60, .m_length = 59, .m_data = "`grind` internal error, ring does not have a characteristic"};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getCharInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getCharInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isField(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isField___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermRingId(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 60, .m_capacity = 60, .m_length = 59, .m_data = "`grind` internal error, ring term has not been internalized"};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getOne___lam__0(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getOne(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getOne___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxSteps___redArg(lean_object* v_a_1_, lean_object* v_a_2_, lean_object* v_a_3_){
_start:
{
lean_object* v___x_5_; 
v___x_5_ = l_Lean_Meta_Grind_Arith_CommRing_get_x27___redArg(v_a_1_, v_a_3_);
if (lean_ptr_tag(v___x_5_) == 0)
{
lean_object* v_a_6_; lean_object* v___x_7_; 
v_a_6_ = lean_ctor_get(v___x_5_, 0);
lean_inc(v_a_6_);
lean_dec_ref_known(v___x_5_, 1);
v___x_7_ = l_Lean_Meta_Grind_getConfig___redArg(v_a_2_);
if (lean_ptr_tag(v___x_7_) == 0)
{
lean_object* v_a_8_; lean_object* v___x_10_; uint8_t v_isShared_11_; uint8_t v_isSharedCheck_19_; 
v_a_8_ = lean_ctor_get(v___x_7_, 0);
v_isSharedCheck_19_ = !lean_is_exclusive(v___x_7_);
if (v_isSharedCheck_19_ == 0)
{
v___x_10_ = v___x_7_;
v_isShared_11_ = v_isSharedCheck_19_;
goto v_resetjp_9_;
}
else
{
lean_inc(v_a_8_);
lean_dec(v___x_7_);
v___x_10_ = lean_box(0);
v_isShared_11_ = v_isSharedCheck_19_;
goto v_resetjp_9_;
}
v_resetjp_9_:
{
lean_object* v_ringSteps_12_; lean_object* v_steps_13_; uint8_t v___x_14_; lean_object* v___x_15_; lean_object* v___x_17_; 
v_ringSteps_12_ = lean_ctor_get(v_a_8_, 9);
lean_inc(v_ringSteps_12_);
lean_dec(v_a_8_);
v_steps_13_ = lean_ctor_get(v_a_6_, 8);
lean_inc(v_steps_13_);
lean_dec(v_a_6_);
v___x_14_ = lean_nat_dec_le(v_ringSteps_12_, v_steps_13_);
lean_dec(v_steps_13_);
lean_dec(v_ringSteps_12_);
v___x_15_ = lean_box(v___x_14_);
if (v_isShared_11_ == 0)
{
lean_ctor_set(v___x_10_, 0, v___x_15_);
v___x_17_ = v___x_10_;
goto v_reusejp_16_;
}
else
{
lean_object* v_reuseFailAlloc_18_; 
v_reuseFailAlloc_18_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_18_, 0, v___x_15_);
v___x_17_ = v_reuseFailAlloc_18_;
goto v_reusejp_16_;
}
v_reusejp_16_:
{
return v___x_17_;
}
}
}
else
{
lean_object* v_a_20_; lean_object* v___x_22_; uint8_t v_isShared_23_; uint8_t v_isSharedCheck_27_; 
lean_dec(v_a_6_);
v_a_20_ = lean_ctor_get(v___x_7_, 0);
v_isSharedCheck_27_ = !lean_is_exclusive(v___x_7_);
if (v_isSharedCheck_27_ == 0)
{
v___x_22_ = v___x_7_;
v_isShared_23_ = v_isSharedCheck_27_;
goto v_resetjp_21_;
}
else
{
lean_inc(v_a_20_);
lean_dec(v___x_7_);
v___x_22_ = lean_box(0);
v_isShared_23_ = v_isSharedCheck_27_;
goto v_resetjp_21_;
}
v_resetjp_21_:
{
lean_object* v___x_25_; 
if (v_isShared_23_ == 0)
{
v___x_25_ = v___x_22_;
goto v_reusejp_24_;
}
else
{
lean_object* v_reuseFailAlloc_26_; 
v_reuseFailAlloc_26_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_26_, 0, v_a_20_);
v___x_25_ = v_reuseFailAlloc_26_;
goto v_reusejp_24_;
}
v_reusejp_24_:
{
return v___x_25_;
}
}
}
}
else
{
lean_object* v_a_28_; lean_object* v___x_30_; uint8_t v_isShared_31_; uint8_t v_isSharedCheck_35_; 
v_a_28_ = lean_ctor_get(v___x_5_, 0);
v_isSharedCheck_35_ = !lean_is_exclusive(v___x_5_);
if (v_isSharedCheck_35_ == 0)
{
v___x_30_ = v___x_5_;
v_isShared_31_ = v_isSharedCheck_35_;
goto v_resetjp_29_;
}
else
{
lean_inc(v_a_28_);
lean_dec(v___x_5_);
v___x_30_ = lean_box(0);
v_isShared_31_ = v_isSharedCheck_35_;
goto v_resetjp_29_;
}
v_resetjp_29_:
{
lean_object* v___x_33_; 
if (v_isShared_31_ == 0)
{
v___x_33_ = v___x_30_;
goto v_reusejp_32_;
}
else
{
lean_object* v_reuseFailAlloc_34_; 
v_reuseFailAlloc_34_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_34_, 0, v_a_28_);
v___x_33_ = v_reuseFailAlloc_34_;
goto v_reusejp_32_;
}
v_reusejp_32_:
{
return v___x_33_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxSteps___redArg___boxed(lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_){
_start:
{
lean_object* v_res_40_; 
v_res_40_ = l_Lean_Meta_Grind_Arith_CommRing_checkMaxSteps___redArg(v_a_36_, v_a_37_, v_a_38_);
lean_dec_ref(v_a_38_);
lean_dec_ref(v_a_37_);
lean_dec(v_a_36_);
return v_res_40_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxSteps(lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_){
_start:
{
lean_object* v___x_52_; 
v___x_52_ = l_Lean_Meta_Grind_Arith_CommRing_checkMaxSteps___redArg(v_a_41_, v_a_43_, v_a_49_);
return v___x_52_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxSteps___boxed(lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_){
_start:
{
lean_object* v_res_64_; 
v_res_64_ = l_Lean_Meta_Grind_Arith_CommRing_checkMaxSteps(v_a_53_, v_a_54_, v_a_55_, v_a_56_, v_a_57_, v_a_58_, v_a_59_, v_a_60_, v_a_61_, v_a_62_);
lean_dec(v_a_62_);
lean_dec_ref(v_a_61_);
lean_dec(v_a_60_);
lean_dec_ref(v_a_59_);
lean_dec(v_a_58_);
lean_dec_ref(v_a_57_);
lean_dec(v_a_56_);
lean_dec_ref(v_a_55_);
lean_dec(v_a_54_);
lean_dec(v_a_53_);
return v_res_64_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___lam__0(uint8_t v___x_65_, lean_object* v_s_66_){
_start:
{
lean_object* v_rings_67_; lean_object* v_exprToRingId_68_; lean_object* v_semirings_69_; lean_object* v_exprToSemiringId_70_; lean_object* v_ncRings_71_; lean_object* v_exprToNCRingId_72_; lean_object* v_ncSemirings_73_; lean_object* v_exprToNCSemiringId_74_; lean_object* v_steps_75_; lean_object* v___x_77_; uint8_t v_isShared_78_; uint8_t v_isSharedCheck_82_; 
v_rings_67_ = lean_ctor_get(v_s_66_, 0);
v_exprToRingId_68_ = lean_ctor_get(v_s_66_, 1);
v_semirings_69_ = lean_ctor_get(v_s_66_, 2);
v_exprToSemiringId_70_ = lean_ctor_get(v_s_66_, 3);
v_ncRings_71_ = lean_ctor_get(v_s_66_, 4);
v_exprToNCRingId_72_ = lean_ctor_get(v_s_66_, 5);
v_ncSemirings_73_ = lean_ctor_get(v_s_66_, 6);
v_exprToNCSemiringId_74_ = lean_ctor_get(v_s_66_, 7);
v_steps_75_ = lean_ctor_get(v_s_66_, 8);
v_isSharedCheck_82_ = !lean_is_exclusive(v_s_66_);
if (v_isSharedCheck_82_ == 0)
{
v___x_77_ = v_s_66_;
v_isShared_78_ = v_isSharedCheck_82_;
goto v_resetjp_76_;
}
else
{
lean_inc(v_steps_75_);
lean_inc(v_exprToNCSemiringId_74_);
lean_inc(v_ncSemirings_73_);
lean_inc(v_exprToNCRingId_72_);
lean_inc(v_ncRings_71_);
lean_inc(v_exprToSemiringId_70_);
lean_inc(v_semirings_69_);
lean_inc(v_exprToRingId_68_);
lean_inc(v_rings_67_);
lean_dec(v_s_66_);
v___x_77_ = lean_box(0);
v_isShared_78_ = v_isSharedCheck_82_;
goto v_resetjp_76_;
}
v_resetjp_76_:
{
lean_object* v___x_80_; 
if (v_isShared_78_ == 0)
{
v___x_80_ = v___x_77_;
goto v_reusejp_79_;
}
else
{
lean_object* v_reuseFailAlloc_81_; 
v_reuseFailAlloc_81_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_81_, 0, v_rings_67_);
lean_ctor_set(v_reuseFailAlloc_81_, 1, v_exprToRingId_68_);
lean_ctor_set(v_reuseFailAlloc_81_, 2, v_semirings_69_);
lean_ctor_set(v_reuseFailAlloc_81_, 3, v_exprToSemiringId_70_);
lean_ctor_set(v_reuseFailAlloc_81_, 4, v_ncRings_71_);
lean_ctor_set(v_reuseFailAlloc_81_, 5, v_exprToNCRingId_72_);
lean_ctor_set(v_reuseFailAlloc_81_, 6, v_ncSemirings_73_);
lean_ctor_set(v_reuseFailAlloc_81_, 7, v_exprToNCSemiringId_74_);
lean_ctor_set(v_reuseFailAlloc_81_, 8, v_steps_75_);
v___x_80_ = v_reuseFailAlloc_81_;
goto v_reusejp_79_;
}
v_reusejp_79_:
{
lean_ctor_set_uint8(v___x_80_, sizeof(void*)*9, v___x_65_);
return v___x_80_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___lam__0___boxed(lean_object* v___x_83_, lean_object* v_s_84_){
_start:
{
uint8_t v___x_5350__boxed_85_; lean_object* v_res_86_; 
v___x_5350__boxed_85_ = lean_unbox(v___x_83_);
v_res_86_ = l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___lam__0(v___x_5350__boxed_85_, v_s_84_);
return v_res_86_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__1(void){
_start:
{
lean_object* v___x_88_; lean_object* v___x_89_; 
v___x_88_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__0));
v___x_89_ = l_Lean_stringToMessageData(v___x_88_);
return v___x_89_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__3(void){
_start:
{
lean_object* v___x_91_; lean_object* v___x_92_; 
v___x_91_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__2));
v___x_92_ = l_Lean_stringToMessageData(v___x_91_);
return v___x_92_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__5(void){
_start:
{
lean_object* v___x_94_; lean_object* v___x_95_; 
v___x_94_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__4));
v___x_95_ = l_Lean_stringToMessageData(v___x_94_);
return v___x_95_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg(lean_object* v_p_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_){
_start:
{
lean_object* v___x_106_; 
v___x_106_ = l_Lean_Meta_Grind_getConfig___redArg(v_a_98_);
if (lean_ptr_tag(v___x_106_) == 0)
{
lean_object* v_a_107_; lean_object* v___x_109_; uint8_t v_isShared_110_; uint8_t v_isSharedCheck_196_; 
v_a_107_ = lean_ctor_get(v___x_106_, 0);
v_isSharedCheck_196_ = !lean_is_exclusive(v___x_106_);
if (v_isSharedCheck_196_ == 0)
{
v___x_109_ = v___x_106_;
v_isShared_110_ = v_isSharedCheck_196_;
goto v_resetjp_108_;
}
else
{
lean_inc(v_a_107_);
lean_dec(v___x_106_);
v___x_109_ = lean_box(0);
v_isShared_110_ = v_isSharedCheck_196_;
goto v_resetjp_108_;
}
v_resetjp_108_:
{
lean_object* v_ringMaxDegree_111_; lean_object* v___x_112_; uint8_t v___x_113_; 
v_ringMaxDegree_111_ = lean_ctor_get(v_a_107_, 10);
lean_inc(v_ringMaxDegree_111_);
lean_dec(v_a_107_);
v___x_112_ = l_Lean_Grind_CommRing_Poly_degree(v_p_96_);
v___x_113_ = lean_nat_dec_le(v_ringMaxDegree_111_, v___x_112_);
lean_dec(v_ringMaxDegree_111_);
if (v___x_113_ == 0)
{
lean_object* v___x_114_; lean_object* v___x_116_; 
lean_dec(v___x_112_);
v___x_114_ = lean_box(v___x_113_);
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 0, v___x_114_);
v___x_116_ = v___x_109_;
goto v_reusejp_115_;
}
else
{
lean_object* v_reuseFailAlloc_117_; 
v_reuseFailAlloc_117_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_117_, 0, v___x_114_);
v___x_116_ = v_reuseFailAlloc_117_;
goto v_reusejp_115_;
}
v_reusejp_115_:
{
return v___x_116_;
}
}
else
{
lean_object* v___x_118_; lean_object* v___f_119_; lean_object* v___x_120_; 
lean_del_object(v___x_109_);
v___x_118_ = lean_box(v___x_113_);
v___f_119_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_119_, 0, v___x_118_);
v___x_120_ = l_Lean_Meta_Grind_Arith_CommRing_get_x27___redArg(v_a_97_, v_a_103_);
if (lean_ptr_tag(v___x_120_) == 0)
{
lean_object* v_a_121_; lean_object* v___x_123_; uint8_t v_isShared_124_; uint8_t v_isSharedCheck_187_; 
v_a_121_ = lean_ctor_get(v___x_120_, 0);
v_isSharedCheck_187_ = !lean_is_exclusive(v___x_120_);
if (v_isSharedCheck_187_ == 0)
{
v___x_123_ = v___x_120_;
v_isShared_124_ = v_isSharedCheck_187_;
goto v_resetjp_122_;
}
else
{
lean_inc(v_a_121_);
lean_dec(v___x_120_);
v___x_123_ = lean_box(0);
v_isShared_124_ = v_isSharedCheck_187_;
goto v_resetjp_122_;
}
v_resetjp_122_:
{
uint8_t v_reportedMaxDegreeIssue_125_; 
v_reportedMaxDegreeIssue_125_ = lean_ctor_get_uint8(v_a_121_, sizeof(void*)*9);
lean_dec(v_a_121_);
if (v_reportedMaxDegreeIssue_125_ == 0)
{
lean_object* v___x_126_; lean_object* v___x_127_; 
lean_del_object(v___x_123_);
v___x_126_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
v___x_127_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_126_, v___f_119_, v_a_97_);
if (lean_ptr_tag(v___x_127_) == 0)
{
lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; 
lean_dec_ref_known(v___x_127_, 1);
v___x_128_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__1);
v___x_129_ = l_Nat_reprFast(v___x_112_);
lean_dec(v___x_112_);
v___x_130_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_130_, 0, v___x_129_);
v___x_131_ = l_Lean_MessageData_ofFormat(v___x_130_);
lean_inc_ref(v___x_131_);
v___x_132_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_132_, 0, v___x_128_);
lean_ctor_set(v___x_132_, 1, v___x_131_);
v___x_133_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__3, &l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__3_once, _init_l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__3);
v___x_134_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_134_, 0, v___x_132_);
lean_ctor_set(v___x_134_, 1, v___x_133_);
v___x_135_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_135_, 0, v___x_134_);
lean_ctor_set(v___x_135_, 1, v___x_131_);
v___x_136_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__5, &l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__5_once, _init_l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___closed__5);
v___x_137_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_137_, 0, v___x_135_);
lean_ctor_set(v___x_137_, 1, v___x_136_);
v___x_138_ = l_Lean_Meta_Sym_getConfig___redArg(v_a_99_);
if (lean_ptr_tag(v___x_138_) == 0)
{
lean_object* v_a_139_; lean_object* v___x_141_; uint8_t v_isShared_142_; uint8_t v_isSharedCheck_166_; 
v_a_139_ = lean_ctor_get(v___x_138_, 0);
v_isSharedCheck_166_ = !lean_is_exclusive(v___x_138_);
if (v_isSharedCheck_166_ == 0)
{
v___x_141_ = v___x_138_;
v_isShared_142_ = v_isSharedCheck_166_;
goto v_resetjp_140_;
}
else
{
lean_inc(v_a_139_);
lean_dec(v___x_138_);
v___x_141_ = lean_box(0);
v_isShared_142_ = v_isSharedCheck_166_;
goto v_resetjp_140_;
}
v_resetjp_140_:
{
uint8_t v_verbose_143_; 
v_verbose_143_ = lean_ctor_get_uint8(v_a_139_, 0);
lean_dec(v_a_139_);
if (v_verbose_143_ == 0)
{
lean_object* v___x_144_; lean_object* v___x_146_; 
lean_dec_ref_known(v___x_137_, 2);
v___x_144_ = lean_box(v___x_113_);
if (v_isShared_142_ == 0)
{
lean_ctor_set(v___x_141_, 0, v___x_144_);
v___x_146_ = v___x_141_;
goto v_reusejp_145_;
}
else
{
lean_object* v_reuseFailAlloc_147_; 
v_reuseFailAlloc_147_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_147_, 0, v___x_144_);
v___x_146_ = v_reuseFailAlloc_147_;
goto v_reusejp_145_;
}
v_reusejp_145_:
{
return v___x_146_;
}
}
else
{
lean_object* v___x_148_; 
lean_del_object(v___x_141_);
v___x_148_ = l_Lean_Meta_Sym_reportIssue(v___x_137_, v_a_99_, v_a_100_, v_a_101_, v_a_102_, v_a_103_, v_a_104_);
if (lean_ptr_tag(v___x_148_) == 0)
{
lean_object* v___x_150_; uint8_t v_isShared_151_; uint8_t v_isSharedCheck_156_; 
v_isSharedCheck_156_ = !lean_is_exclusive(v___x_148_);
if (v_isSharedCheck_156_ == 0)
{
lean_object* v_unused_157_; 
v_unused_157_ = lean_ctor_get(v___x_148_, 0);
lean_dec(v_unused_157_);
v___x_150_ = v___x_148_;
v_isShared_151_ = v_isSharedCheck_156_;
goto v_resetjp_149_;
}
else
{
lean_dec(v___x_148_);
v___x_150_ = lean_box(0);
v_isShared_151_ = v_isSharedCheck_156_;
goto v_resetjp_149_;
}
v_resetjp_149_:
{
lean_object* v___x_152_; lean_object* v___x_154_; 
v___x_152_ = lean_box(v___x_113_);
if (v_isShared_151_ == 0)
{
lean_ctor_set(v___x_150_, 0, v___x_152_);
v___x_154_ = v___x_150_;
goto v_reusejp_153_;
}
else
{
lean_object* v_reuseFailAlloc_155_; 
v_reuseFailAlloc_155_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_155_, 0, v___x_152_);
v___x_154_ = v_reuseFailAlloc_155_;
goto v_reusejp_153_;
}
v_reusejp_153_:
{
return v___x_154_;
}
}
}
else
{
lean_object* v_a_158_; lean_object* v___x_160_; uint8_t v_isShared_161_; uint8_t v_isSharedCheck_165_; 
v_a_158_ = lean_ctor_get(v___x_148_, 0);
v_isSharedCheck_165_ = !lean_is_exclusive(v___x_148_);
if (v_isSharedCheck_165_ == 0)
{
v___x_160_ = v___x_148_;
v_isShared_161_ = v_isSharedCheck_165_;
goto v_resetjp_159_;
}
else
{
lean_inc(v_a_158_);
lean_dec(v___x_148_);
v___x_160_ = lean_box(0);
v_isShared_161_ = v_isSharedCheck_165_;
goto v_resetjp_159_;
}
v_resetjp_159_:
{
lean_object* v___x_163_; 
if (v_isShared_161_ == 0)
{
v___x_163_ = v___x_160_;
goto v_reusejp_162_;
}
else
{
lean_object* v_reuseFailAlloc_164_; 
v_reuseFailAlloc_164_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_164_, 0, v_a_158_);
v___x_163_ = v_reuseFailAlloc_164_;
goto v_reusejp_162_;
}
v_reusejp_162_:
{
return v___x_163_;
}
}
}
}
}
}
else
{
lean_object* v_a_167_; lean_object* v___x_169_; uint8_t v_isShared_170_; uint8_t v_isSharedCheck_174_; 
lean_dec_ref_known(v___x_137_, 2);
v_a_167_ = lean_ctor_get(v___x_138_, 0);
v_isSharedCheck_174_ = !lean_is_exclusive(v___x_138_);
if (v_isSharedCheck_174_ == 0)
{
v___x_169_ = v___x_138_;
v_isShared_170_ = v_isSharedCheck_174_;
goto v_resetjp_168_;
}
else
{
lean_inc(v_a_167_);
lean_dec(v___x_138_);
v___x_169_ = lean_box(0);
v_isShared_170_ = v_isSharedCheck_174_;
goto v_resetjp_168_;
}
v_resetjp_168_:
{
lean_object* v___x_172_; 
if (v_isShared_170_ == 0)
{
v___x_172_ = v___x_169_;
goto v_reusejp_171_;
}
else
{
lean_object* v_reuseFailAlloc_173_; 
v_reuseFailAlloc_173_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_173_, 0, v_a_167_);
v___x_172_ = v_reuseFailAlloc_173_;
goto v_reusejp_171_;
}
v_reusejp_171_:
{
return v___x_172_;
}
}
}
}
else
{
lean_object* v_a_175_; lean_object* v___x_177_; uint8_t v_isShared_178_; uint8_t v_isSharedCheck_182_; 
lean_dec(v___x_112_);
v_a_175_ = lean_ctor_get(v___x_127_, 0);
v_isSharedCheck_182_ = !lean_is_exclusive(v___x_127_);
if (v_isSharedCheck_182_ == 0)
{
v___x_177_ = v___x_127_;
v_isShared_178_ = v_isSharedCheck_182_;
goto v_resetjp_176_;
}
else
{
lean_inc(v_a_175_);
lean_dec(v___x_127_);
v___x_177_ = lean_box(0);
v_isShared_178_ = v_isSharedCheck_182_;
goto v_resetjp_176_;
}
v_resetjp_176_:
{
lean_object* v___x_180_; 
if (v_isShared_178_ == 0)
{
v___x_180_ = v___x_177_;
goto v_reusejp_179_;
}
else
{
lean_object* v_reuseFailAlloc_181_; 
v_reuseFailAlloc_181_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_181_, 0, v_a_175_);
v___x_180_ = v_reuseFailAlloc_181_;
goto v_reusejp_179_;
}
v_reusejp_179_:
{
return v___x_180_;
}
}
}
}
else
{
lean_object* v___x_183_; lean_object* v___x_185_; 
lean_dec_ref(v___f_119_);
lean_dec(v___x_112_);
v___x_183_ = lean_box(v___x_113_);
if (v_isShared_124_ == 0)
{
lean_ctor_set(v___x_123_, 0, v___x_183_);
v___x_185_ = v___x_123_;
goto v_reusejp_184_;
}
else
{
lean_object* v_reuseFailAlloc_186_; 
v_reuseFailAlloc_186_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_186_, 0, v___x_183_);
v___x_185_ = v_reuseFailAlloc_186_;
goto v_reusejp_184_;
}
v_reusejp_184_:
{
return v___x_185_;
}
}
}
}
else
{
lean_object* v_a_188_; lean_object* v___x_190_; uint8_t v_isShared_191_; uint8_t v_isSharedCheck_195_; 
lean_dec_ref(v___f_119_);
lean_dec(v___x_112_);
v_a_188_ = lean_ctor_get(v___x_120_, 0);
v_isSharedCheck_195_ = !lean_is_exclusive(v___x_120_);
if (v_isSharedCheck_195_ == 0)
{
v___x_190_ = v___x_120_;
v_isShared_191_ = v_isSharedCheck_195_;
goto v_resetjp_189_;
}
else
{
lean_inc(v_a_188_);
lean_dec(v___x_120_);
v___x_190_ = lean_box(0);
v_isShared_191_ = v_isSharedCheck_195_;
goto v_resetjp_189_;
}
v_resetjp_189_:
{
lean_object* v___x_193_; 
if (v_isShared_191_ == 0)
{
v___x_193_ = v___x_190_;
goto v_reusejp_192_;
}
else
{
lean_object* v_reuseFailAlloc_194_; 
v_reuseFailAlloc_194_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_194_, 0, v_a_188_);
v___x_193_ = v_reuseFailAlloc_194_;
goto v_reusejp_192_;
}
v_reusejp_192_:
{
return v___x_193_;
}
}
}
}
}
}
else
{
lean_object* v_a_197_; lean_object* v___x_199_; uint8_t v_isShared_200_; uint8_t v_isSharedCheck_204_; 
v_a_197_ = lean_ctor_get(v___x_106_, 0);
v_isSharedCheck_204_ = !lean_is_exclusive(v___x_106_);
if (v_isSharedCheck_204_ == 0)
{
v___x_199_ = v___x_106_;
v_isShared_200_ = v_isSharedCheck_204_;
goto v_resetjp_198_;
}
else
{
lean_inc(v_a_197_);
lean_dec(v___x_106_);
v___x_199_ = lean_box(0);
v_isShared_200_ = v_isSharedCheck_204_;
goto v_resetjp_198_;
}
v_resetjp_198_:
{
lean_object* v___x_202_; 
if (v_isShared_200_ == 0)
{
v___x_202_ = v___x_199_;
goto v_reusejp_201_;
}
else
{
lean_object* v_reuseFailAlloc_203_; 
v_reuseFailAlloc_203_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_203_, 0, v_a_197_);
v___x_202_ = v_reuseFailAlloc_203_;
goto v_reusejp_201_;
}
v_reusejp_201_:
{
return v___x_202_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___boxed(lean_object* v_p_205_, lean_object* v_a_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_, lean_object* v_a_213_, lean_object* v_a_214_){
_start:
{
lean_object* v_res_215_; 
v_res_215_ = l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg(v_p_205_, v_a_206_, v_a_207_, v_a_208_, v_a_209_, v_a_210_, v_a_211_, v_a_212_, v_a_213_);
lean_dec(v_a_213_);
lean_dec_ref(v_a_212_);
lean_dec(v_a_211_);
lean_dec_ref(v_a_210_);
lean_dec(v_a_209_);
lean_dec_ref(v_a_208_);
lean_dec_ref(v_a_207_);
lean_dec(v_a_206_);
lean_dec_ref(v_p_205_);
return v_res_215_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree(lean_object* v_p_216_, lean_object* v_a_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_, lean_object* v_a_223_, lean_object* v_a_224_, lean_object* v_a_225_, lean_object* v_a_226_){
_start:
{
lean_object* v___x_228_; 
v___x_228_ = l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg(v_p_216_, v_a_217_, v_a_219_, v_a_221_, v_a_222_, v_a_223_, v_a_224_, v_a_225_, v_a_226_);
return v___x_228_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___boxed(lean_object* v_p_229_, lean_object* v_a_230_, lean_object* v_a_231_, lean_object* v_a_232_, lean_object* v_a_233_, lean_object* v_a_234_, lean_object* v_a_235_, lean_object* v_a_236_, lean_object* v_a_237_, lean_object* v_a_238_, lean_object* v_a_239_, lean_object* v_a_240_){
_start:
{
lean_object* v_res_241_; 
v_res_241_ = l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree(v_p_229_, v_a_230_, v_a_231_, v_a_232_, v_a_233_, v_a_234_, v_a_235_, v_a_236_, v_a_237_, v_a_238_, v_a_239_);
lean_dec(v_a_239_);
lean_dec_ref(v_a_238_);
lean_dec(v_a_237_);
lean_dec_ref(v_a_236_);
lean_dec(v_a_235_);
lean_dec_ref(v_a_234_);
lean_dec(v_a_233_);
lean_dec_ref(v_a_232_);
lean_dec(v_a_231_);
lean_dec(v_a_230_);
lean_dec_ref(v_p_229_);
return v_res_241_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_incSteps___redArg___lam__0(lean_object* v_n_242_, lean_object* v_s_243_){
_start:
{
lean_object* v_rings_244_; lean_object* v_exprToRingId_245_; lean_object* v_semirings_246_; lean_object* v_exprToSemiringId_247_; lean_object* v_ncRings_248_; lean_object* v_exprToNCRingId_249_; lean_object* v_ncSemirings_250_; lean_object* v_exprToNCSemiringId_251_; lean_object* v_steps_252_; uint8_t v_reportedMaxDegreeIssue_253_; lean_object* v___x_255_; uint8_t v_isShared_256_; uint8_t v_isSharedCheck_261_; 
v_rings_244_ = lean_ctor_get(v_s_243_, 0);
v_exprToRingId_245_ = lean_ctor_get(v_s_243_, 1);
v_semirings_246_ = lean_ctor_get(v_s_243_, 2);
v_exprToSemiringId_247_ = lean_ctor_get(v_s_243_, 3);
v_ncRings_248_ = lean_ctor_get(v_s_243_, 4);
v_exprToNCRingId_249_ = lean_ctor_get(v_s_243_, 5);
v_ncSemirings_250_ = lean_ctor_get(v_s_243_, 6);
v_exprToNCSemiringId_251_ = lean_ctor_get(v_s_243_, 7);
v_steps_252_ = lean_ctor_get(v_s_243_, 8);
v_reportedMaxDegreeIssue_253_ = lean_ctor_get_uint8(v_s_243_, sizeof(void*)*9);
v_isSharedCheck_261_ = !lean_is_exclusive(v_s_243_);
if (v_isSharedCheck_261_ == 0)
{
v___x_255_ = v_s_243_;
v_isShared_256_ = v_isSharedCheck_261_;
goto v_resetjp_254_;
}
else
{
lean_inc(v_steps_252_);
lean_inc(v_exprToNCSemiringId_251_);
lean_inc(v_ncSemirings_250_);
lean_inc(v_exprToNCRingId_249_);
lean_inc(v_ncRings_248_);
lean_inc(v_exprToSemiringId_247_);
lean_inc(v_semirings_246_);
lean_inc(v_exprToRingId_245_);
lean_inc(v_rings_244_);
lean_dec(v_s_243_);
v___x_255_ = lean_box(0);
v_isShared_256_ = v_isSharedCheck_261_;
goto v_resetjp_254_;
}
v_resetjp_254_:
{
lean_object* v___x_257_; lean_object* v___x_259_; 
v___x_257_ = lean_nat_add(v_steps_252_, v_n_242_);
lean_dec(v_steps_252_);
if (v_isShared_256_ == 0)
{
lean_ctor_set(v___x_255_, 8, v___x_257_);
v___x_259_ = v___x_255_;
goto v_reusejp_258_;
}
else
{
lean_object* v_reuseFailAlloc_260_; 
v_reuseFailAlloc_260_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_260_, 0, v_rings_244_);
lean_ctor_set(v_reuseFailAlloc_260_, 1, v_exprToRingId_245_);
lean_ctor_set(v_reuseFailAlloc_260_, 2, v_semirings_246_);
lean_ctor_set(v_reuseFailAlloc_260_, 3, v_exprToSemiringId_247_);
lean_ctor_set(v_reuseFailAlloc_260_, 4, v_ncRings_248_);
lean_ctor_set(v_reuseFailAlloc_260_, 5, v_exprToNCRingId_249_);
lean_ctor_set(v_reuseFailAlloc_260_, 6, v_ncSemirings_250_);
lean_ctor_set(v_reuseFailAlloc_260_, 7, v_exprToNCSemiringId_251_);
lean_ctor_set(v_reuseFailAlloc_260_, 8, v___x_257_);
lean_ctor_set_uint8(v_reuseFailAlloc_260_, sizeof(void*)*9, v_reportedMaxDegreeIssue_253_);
v___x_259_ = v_reuseFailAlloc_260_;
goto v_reusejp_258_;
}
v_reusejp_258_:
{
return v___x_259_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_incSteps___redArg___lam__0___boxed(lean_object* v_n_262_, lean_object* v_s_263_){
_start:
{
lean_object* v_res_264_; 
v_res_264_ = l_Lean_Meta_Grind_Arith_CommRing_incSteps___redArg___lam__0(v_n_262_, v_s_263_);
lean_dec(v_n_262_);
return v_res_264_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_incSteps___redArg(lean_object* v_n_265_, lean_object* v_a_266_){
_start:
{
lean_object* v___f_268_; lean_object* v___x_269_; lean_object* v___x_270_; 
v___f_268_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_incSteps___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_268_, 0, v_n_265_);
v___x_269_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
v___x_270_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_269_, v___f_268_, v_a_266_);
return v___x_270_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_incSteps___redArg___boxed(lean_object* v_n_271_, lean_object* v_a_272_, lean_object* v_a_273_){
_start:
{
lean_object* v_res_274_; 
v_res_274_ = l_Lean_Meta_Grind_Arith_CommRing_incSteps___redArg(v_n_271_, v_a_272_);
lean_dec(v_a_272_);
return v_res_274_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_incSteps(lean_object* v_n_275_, lean_object* v_a_276_, lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_, lean_object* v_a_280_, lean_object* v_a_281_, lean_object* v_a_282_, lean_object* v_a_283_, lean_object* v_a_284_, lean_object* v_a_285_){
_start:
{
lean_object* v___x_287_; 
v___x_287_ = l_Lean_Meta_Grind_Arith_CommRing_incSteps___redArg(v_n_275_, v_a_276_);
return v___x_287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_incSteps___boxed(lean_object* v_n_288_, lean_object* v_a_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_, lean_object* v_a_297_, lean_object* v_a_298_, lean_object* v_a_299_){
_start:
{
lean_object* v_res_300_; 
v_res_300_ = l_Lean_Meta_Grind_Arith_CommRing_incSteps(v_n_288_, v_a_289_, v_a_290_, v_a_291_, v_a_292_, v_a_293_, v_a_294_, v_a_295_, v_a_296_, v_a_297_, v_a_298_);
lean_dec(v_a_298_);
lean_dec_ref(v_a_297_);
lean_dec(v_a_296_);
lean_dec_ref(v_a_295_);
lean_dec(v_a_294_);
lean_dec_ref(v_a_293_);
lean_dec(v_a_292_);
lean_dec_ref(v_a_291_);
lean_dec(v_a_290_);
lean_dec(v_a_289_);
return v_res_300_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_run___redArg(lean_object* v_ringId_301_, lean_object* v_x_302_, lean_object* v_a_303_, lean_object* v_a_304_, lean_object* v_a_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_){
_start:
{
uint8_t v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; 
v___x_314_ = 0;
v___x_315_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_315_, 0, v_ringId_301_);
lean_ctor_set_uint8(v___x_315_, sizeof(void*)*1, v___x_314_);
lean_inc(v_a_312_);
lean_inc_ref(v_a_311_);
lean_inc(v_a_310_);
lean_inc_ref(v_a_309_);
lean_inc(v_a_308_);
lean_inc_ref(v_a_307_);
lean_inc(v_a_306_);
lean_inc_ref(v_a_305_);
lean_inc(v_a_304_);
lean_inc(v_a_303_);
v___x_316_ = lean_apply_12(v_x_302_, v___x_315_, v_a_303_, v_a_304_, v_a_305_, v_a_306_, v_a_307_, v_a_308_, v_a_309_, v_a_310_, v_a_311_, v_a_312_, lean_box(0));
return v___x_316_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_run___redArg___boxed(lean_object* v_ringId_317_, lean_object* v_x_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_a_325_, lean_object* v_a_326_, lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_){
_start:
{
lean_object* v_res_330_; 
v_res_330_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_run___redArg(v_ringId_317_, v_x_318_, v_a_319_, v_a_320_, v_a_321_, v_a_322_, v_a_323_, v_a_324_, v_a_325_, v_a_326_, v_a_327_, v_a_328_);
lean_dec(v_a_328_);
lean_dec_ref(v_a_327_);
lean_dec(v_a_326_);
lean_dec_ref(v_a_325_);
lean_dec(v_a_324_);
lean_dec_ref(v_a_323_);
lean_dec(v_a_322_);
lean_dec_ref(v_a_321_);
lean_dec(v_a_320_);
lean_dec(v_a_319_);
return v_res_330_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_run(lean_object* v_00_u03b1_331_, lean_object* v_ringId_332_, lean_object* v_x_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_, lean_object* v_a_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_){
_start:
{
uint8_t v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; 
v___x_345_ = 0;
v___x_346_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_346_, 0, v_ringId_332_);
lean_ctor_set_uint8(v___x_346_, sizeof(void*)*1, v___x_345_);
lean_inc(v_a_343_);
lean_inc_ref(v_a_342_);
lean_inc(v_a_341_);
lean_inc_ref(v_a_340_);
lean_inc(v_a_339_);
lean_inc_ref(v_a_338_);
lean_inc(v_a_337_);
lean_inc_ref(v_a_336_);
lean_inc(v_a_335_);
lean_inc(v_a_334_);
v___x_347_ = lean_apply_12(v_x_333_, v___x_346_, v_a_334_, v_a_335_, v_a_336_, v_a_337_, v_a_338_, v_a_339_, v_a_340_, v_a_341_, v_a_342_, v_a_343_, lean_box(0));
return v___x_347_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_run___boxed(lean_object* v_00_u03b1_348_, lean_object* v_ringId_349_, lean_object* v_x_350_, lean_object* v_a_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_, lean_object* v_a_356_, lean_object* v_a_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_){
_start:
{
lean_object* v_res_362_; 
v_res_362_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_run(v_00_u03b1_348_, v_ringId_349_, v_x_350_, v_a_351_, v_a_352_, v_a_353_, v_a_354_, v_a_355_, v_a_356_, v_a_357_, v_a_358_, v_a_359_, v_a_360_);
lean_dec(v_a_360_);
lean_dec_ref(v_a_359_);
lean_dec(v_a_358_);
lean_dec_ref(v_a_357_);
lean_dec(v_a_356_);
lean_dec_ref(v_a_355_);
lean_dec(v_a_354_);
lean_dec_ref(v_a_353_);
lean_dec(v_a_352_);
lean_dec(v_a_351_);
return v_res_362_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getRingId___redArg(lean_object* v_a_363_){
_start:
{
lean_object* v_ringId_365_; lean_object* v___x_366_; 
v_ringId_365_ = lean_ctor_get(v_a_363_, 0);
lean_inc(v_ringId_365_);
v___x_366_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_366_, 0, v_ringId_365_);
return v___x_366_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getRingId___redArg___boxed(lean_object* v_a_367_, lean_object* v_a_368_){
_start:
{
lean_object* v_res_369_; 
v_res_369_ = l_Lean_Meta_Grind_Arith_CommRing_getRingId___redArg(v_a_367_);
lean_dec_ref(v_a_367_);
return v_res_369_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getRingId(lean_object* v_a_370_, lean_object* v_a_371_, lean_object* v_a_372_, lean_object* v_a_373_, lean_object* v_a_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_){
_start:
{
lean_object* v_ringId_382_; lean_object* v___x_383_; 
v_ringId_382_ = lean_ctor_get(v_a_370_, 0);
lean_inc(v_ringId_382_);
v___x_383_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_383_, 0, v_ringId_382_);
return v___x_383_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getRingId___boxed(lean_object* v_a_384_, lean_object* v_a_385_, lean_object* v_a_386_, lean_object* v_a_387_, lean_object* v_a_388_, lean_object* v_a_389_, lean_object* v_a_390_, lean_object* v_a_391_, lean_object* v_a_392_, lean_object* v_a_393_, lean_object* v_a_394_, lean_object* v_a_395_){
_start:
{
lean_object* v_res_396_; 
v_res_396_ = l_Lean_Meta_Grind_Arith_CommRing_getRingId(v_a_384_, v_a_385_, v_a_386_, v_a_387_, v_a_388_, v_a_389_, v_a_390_, v_a_391_, v_a_392_, v_a_393_, v_a_394_);
lean_dec(v_a_394_);
lean_dec_ref(v_a_393_);
lean_dec(v_a_392_);
lean_dec_ref(v_a_391_);
lean_dec(v_a_390_);
lean_dec_ref(v_a_389_);
lean_dec(v_a_388_);
lean_dec_ref(v_a_387_);
lean_dec(v_a_386_);
lean_dec(v_a_385_);
lean_dec_ref(v_a_384_);
return v_res_396_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___lam__0(lean_object* v_e_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_, lean_object* v___y_408_){
_start:
{
lean_object* v___x_410_; 
v___x_410_ = l_Lean_Meta_Sym_canon(v_e_397_, v___y_403_, v___y_404_, v___y_405_, v___y_406_, v___y_407_, v___y_408_);
if (lean_ptr_tag(v___x_410_) == 0)
{
lean_object* v_a_411_; lean_object* v___x_412_; 
v_a_411_ = lean_ctor_get(v___x_410_, 0);
lean_inc(v_a_411_);
lean_dec_ref_known(v___x_410_, 1);
v___x_412_ = l_Lean_Meta_Sym_shareCommon(v_a_411_, v___y_403_, v___y_404_, v___y_405_, v___y_406_, v___y_407_, v___y_408_);
return v___x_412_;
}
else
{
return v___x_410_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___lam__0___boxed(lean_object* v_e_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_, lean_object* v___y_425_){
_start:
{
lean_object* v_res_426_; 
v_res_426_ = l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___lam__0(v_e_413_, v___y_414_, v___y_415_, v___y_416_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_, v___y_423_, v___y_424_);
lean_dec(v___y_424_);
lean_dec_ref(v___y_423_);
lean_dec(v___y_422_);
lean_dec_ref(v___y_421_);
lean_dec(v___y_420_);
lean_dec_ref(v___y_419_);
lean_dec(v___y_418_);
lean_dec_ref(v___y_417_);
lean_dec(v___y_416_);
lean_dec(v___y_415_);
lean_dec_ref(v___y_414_);
return v_res_426_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___lam__1(lean_object* v_e_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_, lean_object* v___y_436_, lean_object* v___y_437_, lean_object* v___y_438_){
_start:
{
lean_object* v___x_440_; 
v___x_440_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_e_427_, v___y_434_, v___y_435_, v___y_436_, v___y_437_, v___y_438_);
return v___x_440_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___lam__1___boxed(lean_object* v_e_441_, lean_object* v___y_442_, lean_object* v___y_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_, lean_object* v___y_447_, lean_object* v___y_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_){
_start:
{
lean_object* v_res_454_; 
v_res_454_ = l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___lam__1(v_e_441_, v___y_442_, v___y_443_, v___y_444_, v___y_445_, v___y_446_, v___y_447_, v___y_448_, v___y_449_, v___y_450_, v___y_451_, v___y_452_);
lean_dec(v___y_452_);
lean_dec_ref(v___y_451_);
lean_dec(v___y_450_);
lean_dec_ref(v___y_449_);
lean_dec(v___y_448_);
lean_dec_ref(v___y_447_);
lean_dec(v___y_446_);
lean_dec_ref(v___y_445_);
lean_dec(v___y_444_);
lean_dec(v___y_443_);
lean_dec_ref(v___y_442_);
return v_res_454_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0_spec__0(lean_object* v_msgData_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_){
_start:
{
lean_object* v___x_467_; lean_object* v_env_468_; uint8_t v___x_469_; lean_object* v_env_470_; lean_object* v___x_471_; lean_object* v_toCold_472_; lean_object* v_mctx_473_; lean_object* v_lctx_474_; lean_object* v_options_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; 
v___x_467_ = lean_st_ref_get(v___y_465_);
v_env_468_ = lean_ctor_get(v___x_467_, 0);
lean_inc_ref(v_env_468_);
lean_dec(v___x_467_);
v___x_469_ = 0;
v_env_470_ = l_Lean_Environment_setRecordingDeps(v_env_468_, v___x_469_);
v___x_471_ = lean_st_ref_get(v___y_463_);
v_toCold_472_ = lean_ctor_get(v___y_464_, 0);
v_mctx_473_ = lean_ctor_get(v___x_471_, 0);
lean_inc_ref(v_mctx_473_);
lean_dec(v___x_471_);
v_lctx_474_ = lean_ctor_get(v___y_462_, 2);
v_options_475_ = lean_ctor_get(v_toCold_472_, 2);
lean_inc_ref(v_options_475_);
lean_inc_ref(v_lctx_474_);
v___x_476_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_476_, 0, v_env_470_);
lean_ctor_set(v___x_476_, 1, v_mctx_473_);
lean_ctor_set(v___x_476_, 2, v_lctx_474_);
lean_ctor_set(v___x_476_, 3, v_options_475_);
v___x_477_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_477_, 0, v___x_476_);
lean_ctor_set(v___x_477_, 1, v_msgData_461_);
v___x_478_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_478_, 0, v___x_477_);
return v___x_478_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0_spec__0___boxed(lean_object* v_msgData_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_){
_start:
{
lean_object* v_res_485_; 
v_res_485_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0_spec__0(v_msgData_479_, v___y_480_, v___y_481_, v___y_482_, v___y_483_);
lean_dec(v___y_483_);
lean_dec_ref(v___y_482_);
lean_dec(v___y_481_);
lean_dec_ref(v___y_480_);
return v_res_485_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0___redArg(lean_object* v_msg_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_){
_start:
{
lean_object* v_ref_492_; lean_object* v___x_493_; lean_object* v_a_494_; lean_object* v___x_496_; uint8_t v_isShared_497_; uint8_t v_isSharedCheck_502_; 
v_ref_492_ = lean_ctor_get(v___y_489_, 2);
v___x_493_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0_spec__0(v_msg_486_, v___y_487_, v___y_488_, v___y_489_, v___y_490_);
v_a_494_ = lean_ctor_get(v___x_493_, 0);
v_isSharedCheck_502_ = !lean_is_exclusive(v___x_493_);
if (v_isSharedCheck_502_ == 0)
{
v___x_496_ = v___x_493_;
v_isShared_497_ = v_isSharedCheck_502_;
goto v_resetjp_495_;
}
else
{
lean_inc(v_a_494_);
lean_dec(v___x_493_);
v___x_496_ = lean_box(0);
v_isShared_497_ = v_isSharedCheck_502_;
goto v_resetjp_495_;
}
v_resetjp_495_:
{
lean_object* v___x_498_; lean_object* v___x_500_; 
lean_inc(v_ref_492_);
v___x_498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_498_, 0, v_ref_492_);
lean_ctor_set(v___x_498_, 1, v_a_494_);
if (v_isShared_497_ == 0)
{
lean_ctor_set_tag(v___x_496_, 1);
lean_ctor_set(v___x_496_, 0, v___x_498_);
v___x_500_ = v___x_496_;
goto v_reusejp_499_;
}
else
{
lean_object* v_reuseFailAlloc_501_; 
v_reuseFailAlloc_501_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_501_, 0, v___x_498_);
v___x_500_ = v_reuseFailAlloc_501_;
goto v_reusejp_499_;
}
v_reusejp_499_:
{
return v___x_500_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0___redArg___boxed(lean_object* v_msg_503_, lean_object* v___y_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_, lean_object* v___y_508_){
_start:
{
lean_object* v_res_509_; 
v_res_509_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0___redArg(v_msg_503_, v___y_504_, v___y_505_, v___y_506_, v___y_507_);
lean_dec(v___y_507_);
lean_dec_ref(v___y_506_);
lean_dec(v___y_505_);
lean_dec_ref(v___y_504_);
return v_res_509_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___closed__1(void){
_start:
{
lean_object* v___x_511_; lean_object* v___x_512_; 
v___x_511_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___closed__0));
v___x_512_ = l_Lean_stringToMessageData(v___x_511_);
return v___x_512_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(lean_object* v_a_513_, lean_object* v_a_514_, lean_object* v_a_515_, lean_object* v_a_516_, lean_object* v_a_517_, lean_object* v_a_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_, lean_object* v_a_522_, lean_object* v_a_523_){
_start:
{
lean_object* v___x_525_; 
v___x_525_ = l_Lean_Meta_Sym_Arith_getArithState___redArg(v_a_519_, v_a_522_);
if (lean_ptr_tag(v___x_525_) == 0)
{
lean_object* v_a_526_; lean_object* v___x_528_; uint8_t v_isShared_529_; uint8_t v_isSharedCheck_540_; 
v_a_526_ = lean_ctor_get(v___x_525_, 0);
v_isSharedCheck_540_ = !lean_is_exclusive(v___x_525_);
if (v_isSharedCheck_540_ == 0)
{
v___x_528_ = v___x_525_;
v_isShared_529_ = v_isSharedCheck_540_;
goto v_resetjp_527_;
}
else
{
lean_inc(v_a_526_);
lean_dec(v___x_525_);
v___x_528_ = lean_box(0);
v_isShared_529_ = v_isSharedCheck_540_;
goto v_resetjp_527_;
}
v_resetjp_527_:
{
lean_object* v_ringId_530_; lean_object* v_rings_531_; lean_object* v___x_532_; uint8_t v___x_533_; 
v_ringId_530_ = lean_ctor_get(v_a_513_, 0);
v_rings_531_ = lean_ctor_get(v_a_526_, 1);
lean_inc_ref(v_rings_531_);
lean_dec(v_a_526_);
v___x_532_ = lean_array_get_size(v_rings_531_);
v___x_533_ = lean_nat_dec_lt(v_ringId_530_, v___x_532_);
if (v___x_533_ == 0)
{
lean_object* v___x_534_; lean_object* v___x_535_; 
lean_dec_ref(v_rings_531_);
lean_del_object(v___x_528_);
v___x_534_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___closed__1);
v___x_535_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0___redArg(v___x_534_, v_a_520_, v_a_521_, v_a_522_, v_a_523_);
return v___x_535_;
}
else
{
lean_object* v___x_536_; lean_object* v___x_538_; 
v___x_536_ = lean_array_fget(v_rings_531_, v_ringId_530_);
lean_dec_ref(v_rings_531_);
if (v_isShared_529_ == 0)
{
lean_ctor_set(v___x_528_, 0, v___x_536_);
v___x_538_ = v___x_528_;
goto v_reusejp_537_;
}
else
{
lean_object* v_reuseFailAlloc_539_; 
v_reuseFailAlloc_539_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_539_, 0, v___x_536_);
v___x_538_ = v_reuseFailAlloc_539_;
goto v_reusejp_537_;
}
v_reusejp_537_:
{
return v___x_538_;
}
}
}
}
else
{
lean_object* v_a_541_; lean_object* v___x_543_; uint8_t v_isShared_544_; uint8_t v_isSharedCheck_548_; 
v_a_541_ = lean_ctor_get(v___x_525_, 0);
v_isSharedCheck_548_ = !lean_is_exclusive(v___x_525_);
if (v_isSharedCheck_548_ == 0)
{
v___x_543_ = v___x_525_;
v_isShared_544_ = v_isSharedCheck_548_;
goto v_resetjp_542_;
}
else
{
lean_inc(v_a_541_);
lean_dec(v___x_525_);
v___x_543_ = lean_box(0);
v_isShared_544_ = v_isSharedCheck_548_;
goto v_resetjp_542_;
}
v_resetjp_542_:
{
lean_object* v___x_546_; 
if (v_isShared_544_ == 0)
{
v___x_546_ = v___x_543_;
goto v_reusejp_545_;
}
else
{
lean_object* v_reuseFailAlloc_547_; 
v_reuseFailAlloc_547_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_547_, 0, v_a_541_);
v___x_546_ = v_reuseFailAlloc_547_;
goto v_reusejp_545_;
}
v_reusejp_545_:
{
return v___x_546_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___boxed(lean_object* v_a_549_, lean_object* v_a_550_, lean_object* v_a_551_, lean_object* v_a_552_, lean_object* v_a_553_, lean_object* v_a_554_, lean_object* v_a_555_, lean_object* v_a_556_, lean_object* v_a_557_, lean_object* v_a_558_, lean_object* v_a_559_, lean_object* v_a_560_){
_start:
{
lean_object* v_res_561_; 
v_res_561_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_549_, v_a_550_, v_a_551_, v_a_552_, v_a_553_, v_a_554_, v_a_555_, v_a_556_, v_a_557_, v_a_558_, v_a_559_);
lean_dec(v_a_559_);
lean_dec_ref(v_a_558_);
lean_dec(v_a_557_);
lean_dec_ref(v_a_556_);
lean_dec(v_a_555_);
lean_dec_ref(v_a_554_);
lean_dec(v_a_553_);
lean_dec_ref(v_a_552_);
lean_dec(v_a_551_);
lean_dec(v_a_550_);
lean_dec_ref(v_a_549_);
return v_res_561_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0(lean_object* v_00_u03b1_562_, lean_object* v_msg_563_, lean_object* v___y_564_, lean_object* v___y_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_){
_start:
{
lean_object* v___x_576_; 
v___x_576_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0___redArg(v_msg_563_, v___y_571_, v___y_572_, v___y_573_, v___y_574_);
return v___x_576_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0___boxed(lean_object* v_00_u03b1_577_, lean_object* v_msg_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_){
_start:
{
lean_object* v_res_591_; 
v_res_591_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0(v_00_u03b1_577_, v_msg_578_, v___y_579_, v___y_580_, v___y_581_, v___y_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_);
lean_dec(v___y_589_);
lean_dec_ref(v___y_588_);
lean_dec(v___y_587_);
lean_dec_ref(v___y_586_);
lean_dec(v___y_585_);
lean_dec_ref(v___y_584_);
lean_dec(v___y_583_);
lean_dec_ref(v___y_582_);
lean_dec(v___y_581_);
lean_dec(v___y_580_);
lean_dec_ref(v___y_579_);
return v_res_591_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg___lam__0(lean_object* v_ringId_592_, lean_object* v_f_593_, lean_object* v_s_594_){
_start:
{
lean_object* v_exp_595_; lean_object* v_rings_596_; lean_object* v_semirings_597_; lean_object* v_ncRings_598_; lean_object* v_ncSemirings_599_; lean_object* v_typeClassify_600_; lean_object* v_orders_601_; lean_object* v_typeOrderClassify_602_; lean_object* v_modules_603_; lean_object* v_typeModuleClassify_604_; lean_object* v___x_605_; uint8_t v___x_606_; 
v_exp_595_ = lean_ctor_get(v_s_594_, 0);
v_rings_596_ = lean_ctor_get(v_s_594_, 1);
v_semirings_597_ = lean_ctor_get(v_s_594_, 2);
v_ncRings_598_ = lean_ctor_get(v_s_594_, 3);
v_ncSemirings_599_ = lean_ctor_get(v_s_594_, 4);
v_typeClassify_600_ = lean_ctor_get(v_s_594_, 5);
v_orders_601_ = lean_ctor_get(v_s_594_, 6);
v_typeOrderClassify_602_ = lean_ctor_get(v_s_594_, 7);
v_modules_603_ = lean_ctor_get(v_s_594_, 8);
v_typeModuleClassify_604_ = lean_ctor_get(v_s_594_, 9);
v___x_605_ = lean_array_get_size(v_rings_596_);
v___x_606_ = lean_nat_dec_lt(v_ringId_592_, v___x_605_);
if (v___x_606_ == 0)
{
lean_dec_ref(v_f_593_);
return v_s_594_;
}
else
{
lean_object* v___x_608_; uint8_t v_isShared_609_; uint8_t v_isSharedCheck_619_; 
lean_inc_ref(v_typeModuleClassify_604_);
lean_inc_ref(v_modules_603_);
lean_inc_ref(v_typeOrderClassify_602_);
lean_inc_ref(v_orders_601_);
lean_inc_ref(v_typeClassify_600_);
lean_inc_ref(v_ncSemirings_599_);
lean_inc_ref(v_ncRings_598_);
lean_inc_ref(v_semirings_597_);
lean_inc_ref(v_rings_596_);
lean_inc(v_exp_595_);
v_isSharedCheck_619_ = !lean_is_exclusive(v_s_594_);
if (v_isSharedCheck_619_ == 0)
{
lean_object* v_unused_620_; lean_object* v_unused_621_; lean_object* v_unused_622_; lean_object* v_unused_623_; lean_object* v_unused_624_; lean_object* v_unused_625_; lean_object* v_unused_626_; lean_object* v_unused_627_; lean_object* v_unused_628_; lean_object* v_unused_629_; 
v_unused_620_ = lean_ctor_get(v_s_594_, 9);
lean_dec(v_unused_620_);
v_unused_621_ = lean_ctor_get(v_s_594_, 8);
lean_dec(v_unused_621_);
v_unused_622_ = lean_ctor_get(v_s_594_, 7);
lean_dec(v_unused_622_);
v_unused_623_ = lean_ctor_get(v_s_594_, 6);
lean_dec(v_unused_623_);
v_unused_624_ = lean_ctor_get(v_s_594_, 5);
lean_dec(v_unused_624_);
v_unused_625_ = lean_ctor_get(v_s_594_, 4);
lean_dec(v_unused_625_);
v_unused_626_ = lean_ctor_get(v_s_594_, 3);
lean_dec(v_unused_626_);
v_unused_627_ = lean_ctor_get(v_s_594_, 2);
lean_dec(v_unused_627_);
v_unused_628_ = lean_ctor_get(v_s_594_, 1);
lean_dec(v_unused_628_);
v_unused_629_ = lean_ctor_get(v_s_594_, 0);
lean_dec(v_unused_629_);
v___x_608_ = v_s_594_;
v_isShared_609_ = v_isSharedCheck_619_;
goto v_resetjp_607_;
}
else
{
lean_dec(v_s_594_);
v___x_608_ = lean_box(0);
v_isShared_609_ = v_isSharedCheck_619_;
goto v_resetjp_607_;
}
v_resetjp_607_:
{
lean_object* v_xs_610_; lean_object* v_v_611_; lean_object* v___x_612_; lean_object* v_xs_x27_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_617_; 
v_xs_610_ = lean_ensure_exclusive_array(v_rings_596_);
v_v_611_ = lean_array_fget_borrowed(v_xs_610_, v_ringId_592_);
v___x_612_ = lean_box(0);
v_xs_x27_613_ = lean_array_fset_exclusive_no_dec(v_xs_610_, v_ringId_592_, v___x_612_);
v___x_614_ = lean_apply_1(v_f_593_, v_v_611_);
v___x_615_ = lean_array_fset(v_xs_x27_613_, v_ringId_592_, v___x_614_);
if (v_isShared_609_ == 0)
{
lean_ctor_set(v___x_608_, 1, v___x_615_);
v___x_617_ = v___x_608_;
goto v_reusejp_616_;
}
else
{
lean_object* v_reuseFailAlloc_618_; 
v_reuseFailAlloc_618_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_618_, 0, v_exp_595_);
lean_ctor_set(v_reuseFailAlloc_618_, 1, v___x_615_);
lean_ctor_set(v_reuseFailAlloc_618_, 2, v_semirings_597_);
lean_ctor_set(v_reuseFailAlloc_618_, 3, v_ncRings_598_);
lean_ctor_set(v_reuseFailAlloc_618_, 4, v_ncSemirings_599_);
lean_ctor_set(v_reuseFailAlloc_618_, 5, v_typeClassify_600_);
lean_ctor_set(v_reuseFailAlloc_618_, 6, v_orders_601_);
lean_ctor_set(v_reuseFailAlloc_618_, 7, v_typeOrderClassify_602_);
lean_ctor_set(v_reuseFailAlloc_618_, 8, v_modules_603_);
lean_ctor_set(v_reuseFailAlloc_618_, 9, v_typeModuleClassify_604_);
v___x_617_ = v_reuseFailAlloc_618_;
goto v_reusejp_616_;
}
v_reusejp_616_:
{
return v___x_617_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg___lam__0___boxed(lean_object* v_ringId_630_, lean_object* v_f_631_, lean_object* v_s_632_){
_start:
{
lean_object* v_res_633_; 
v_res_633_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg___lam__0(v_ringId_630_, v_f_631_, v_s_632_);
lean_dec(v_ringId_630_);
return v_res_633_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(lean_object* v_f_634_, lean_object* v_a_635_, lean_object* v_a_636_){
_start:
{
lean_object* v_ringId_638_; lean_object* v___f_639_; lean_object* v___x_640_; lean_object* v___x_641_; 
v_ringId_638_ = lean_ctor_get(v_a_635_, 0);
lean_inc(v_ringId_638_);
v___f_639_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_639_, 0, v_ringId_638_);
lean_closure_set(v___f_639_, 1, v_f_634_);
v___x_640_ = l_Lean_Meta_Sym_Arith_arithExt;
v___x_641_ = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(v___x_640_, v___f_639_, v_a_636_);
return v___x_641_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg___boxed(lean_object* v_f_642_, lean_object* v_a_643_, lean_object* v_a_644_, lean_object* v_a_645_){
_start:
{
lean_object* v_res_646_; 
v_res_646_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v_f_642_, v_a_643_, v_a_644_);
lean_dec(v_a_644_);
lean_dec_ref(v_a_643_);
return v_res_646_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing(lean_object* v_f_647_, lean_object* v_a_648_, lean_object* v_a_649_, lean_object* v_a_650_, lean_object* v_a_651_, lean_object* v_a_652_, lean_object* v_a_653_, lean_object* v_a_654_, lean_object* v_a_655_, lean_object* v_a_656_, lean_object* v_a_657_, lean_object* v_a_658_){
_start:
{
lean_object* v___x_660_; 
v___x_660_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v_f_647_, v_a_648_, v_a_654_);
return v___x_660_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___boxed(lean_object* v_f_661_, lean_object* v_a_662_, lean_object* v_a_663_, lean_object* v_a_664_, lean_object* v_a_665_, lean_object* v_a_666_, lean_object* v_a_667_, lean_object* v_a_668_, lean_object* v_a_669_, lean_object* v_a_670_, lean_object* v_a_671_, lean_object* v_a_672_, lean_object* v_a_673_){
_start:
{
lean_object* v_res_674_; 
v_res_674_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing(v_f_661_, v_a_662_, v_a_663_, v_a_664_, v_a_665_, v_a_666_, v_a_667_, v_a_668_, v_a_669_, v_a_670_, v_a_671_, v_a_672_);
lean_dec(v_a_672_);
lean_dec_ref(v_a_671_);
lean_dec(v_a_670_);
lean_dec_ref(v_a_669_);
lean_dec(v_a_668_);
lean_dec_ref(v_a_667_);
lean_dec(v_a_666_);
lean_dec_ref(v_a_665_);
lean_dec(v_a_664_);
lean_dec(v_a_663_);
lean_dec_ref(v_a_662_);
return v_res_674_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM___closed__1(void){
_start:
{
lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; 
v___x_676_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM___closed__0));
v___x_677_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___boxed), 12, 0);
v___x_678_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_678_, 0, v___x_677_);
lean_ctor_set(v___x_678_, 1, v___x_676_);
return v___x_678_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM(void){
_start:
{
lean_object* v___x_679_; 
v___x_679_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM___closed__1);
return v___x_679_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(lean_object* v_a_680_, lean_object* v_a_681_, lean_object* v_a_682_){
_start:
{
lean_object* v___x_684_; 
v___x_684_ = l_Lean_Meta_Grind_Arith_CommRing_get_x27___redArg(v_a_681_, v_a_682_);
if (lean_ptr_tag(v___x_684_) == 0)
{
lean_object* v_a_685_; lean_object* v___x_687_; uint8_t v_isShared_688_; uint8_t v_isSharedCheck_694_; 
v_a_685_ = lean_ctor_get(v___x_684_, 0);
v_isSharedCheck_694_ = !lean_is_exclusive(v___x_684_);
if (v_isSharedCheck_694_ == 0)
{
v___x_687_ = v___x_684_;
v_isShared_688_ = v_isSharedCheck_694_;
goto v_resetjp_686_;
}
else
{
lean_inc(v_a_685_);
lean_dec(v___x_684_);
v___x_687_ = lean_box(0);
v_isShared_688_ = v_isSharedCheck_694_;
goto v_resetjp_686_;
}
v_resetjp_686_:
{
lean_object* v_ringId_689_; lean_object* v___x_690_; lean_object* v___x_692_; 
v_ringId_689_ = lean_ctor_get(v_a_680_, 0);
v___x_690_ = l_Lean_Meta_Grind_Arith_CommRing_State_getRing(v_a_685_, v_ringId_689_);
lean_dec(v_a_685_);
if (v_isShared_688_ == 0)
{
lean_ctor_set(v___x_687_, 0, v___x_690_);
v___x_692_ = v___x_687_;
goto v_reusejp_691_;
}
else
{
lean_object* v_reuseFailAlloc_693_; 
v_reuseFailAlloc_693_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_693_, 0, v___x_690_);
v___x_692_ = v_reuseFailAlloc_693_;
goto v_reusejp_691_;
}
v_reusejp_691_:
{
return v___x_692_;
}
}
}
else
{
lean_object* v_a_695_; lean_object* v___x_697_; uint8_t v_isShared_698_; uint8_t v_isSharedCheck_702_; 
v_a_695_ = lean_ctor_get(v___x_684_, 0);
v_isSharedCheck_702_ = !lean_is_exclusive(v___x_684_);
if (v_isSharedCheck_702_ == 0)
{
v___x_697_ = v___x_684_;
v_isShared_698_ = v_isSharedCheck_702_;
goto v_resetjp_696_;
}
else
{
lean_inc(v_a_695_);
lean_dec(v___x_684_);
v___x_697_ = lean_box(0);
v_isShared_698_ = v_isSharedCheck_702_;
goto v_resetjp_696_;
}
v_resetjp_696_:
{
lean_object* v___x_700_; 
if (v_isShared_698_ == 0)
{
v___x_700_ = v___x_697_;
goto v_reusejp_699_;
}
else
{
lean_object* v_reuseFailAlloc_701_; 
v_reuseFailAlloc_701_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_701_, 0, v_a_695_);
v___x_700_ = v_reuseFailAlloc_701_;
goto v_reusejp_699_;
}
v_reusejp_699_:
{
return v___x_700_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg___boxed(lean_object* v_a_703_, lean_object* v_a_704_, lean_object* v_a_705_, lean_object* v_a_706_){
_start:
{
lean_object* v_res_707_; 
v_res_707_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v_a_703_, v_a_704_, v_a_705_);
lean_dec_ref(v_a_705_);
lean_dec(v_a_704_);
lean_dec_ref(v_a_703_);
return v_res_707_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState(lean_object* v_a_708_, lean_object* v_a_709_, lean_object* v_a_710_, lean_object* v_a_711_, lean_object* v_a_712_, lean_object* v_a_713_, lean_object* v_a_714_, lean_object* v_a_715_, lean_object* v_a_716_, lean_object* v_a_717_, lean_object* v_a_718_){
_start:
{
lean_object* v___x_720_; 
v___x_720_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v_a_708_, v_a_709_, v_a_717_);
return v___x_720_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___boxed(lean_object* v_a_721_, lean_object* v_a_722_, lean_object* v_a_723_, lean_object* v_a_724_, lean_object* v_a_725_, lean_object* v_a_726_, lean_object* v_a_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_){
_start:
{
lean_object* v_res_733_; 
v_res_733_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState(v_a_721_, v_a_722_, v_a_723_, v_a_724_, v_a_725_, v_a_726_, v_a_727_, v_a_728_, v_a_729_, v_a_730_, v_a_731_);
lean_dec(v_a_731_);
lean_dec_ref(v_a_730_);
lean_dec(v_a_729_);
lean_dec_ref(v_a_728_);
lean_dec(v_a_727_);
lean_dec_ref(v_a_726_);
lean_dec(v_a_725_);
lean_dec_ref(v_a_724_);
lean_dec(v_a_723_);
lean_dec(v_a_722_);
lean_dec_ref(v_a_721_);
return v_res_733_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg___lam__0(lean_object* v_ringId_734_, lean_object* v_f_735_, lean_object* v_s_736_){
_start:
{
lean_object* v_rings_737_; lean_object* v_exprToRingId_738_; lean_object* v_semirings_739_; lean_object* v_exprToSemiringId_740_; lean_object* v_ncRings_741_; lean_object* v_exprToNCRingId_742_; lean_object* v_ncSemirings_743_; lean_object* v_exprToNCSemiringId_744_; lean_object* v_steps_745_; uint8_t v_reportedMaxDegreeIssue_746_; lean_object* v___x_748_; uint8_t v_isShared_749_; uint8_t v_isSharedCheck_768_; 
v_rings_737_ = lean_ctor_get(v_s_736_, 0);
v_exprToRingId_738_ = lean_ctor_get(v_s_736_, 1);
v_semirings_739_ = lean_ctor_get(v_s_736_, 2);
v_exprToSemiringId_740_ = lean_ctor_get(v_s_736_, 3);
v_ncRings_741_ = lean_ctor_get(v_s_736_, 4);
v_exprToNCRingId_742_ = lean_ctor_get(v_s_736_, 5);
v_ncSemirings_743_ = lean_ctor_get(v_s_736_, 6);
v_exprToNCSemiringId_744_ = lean_ctor_get(v_s_736_, 7);
v_steps_745_ = lean_ctor_get(v_s_736_, 8);
v_reportedMaxDegreeIssue_746_ = lean_ctor_get_uint8(v_s_736_, sizeof(void*)*9);
v_isSharedCheck_768_ = !lean_is_exclusive(v_s_736_);
if (v_isSharedCheck_768_ == 0)
{
v___x_748_ = v_s_736_;
v_isShared_749_ = v_isSharedCheck_768_;
goto v_resetjp_747_;
}
else
{
lean_inc(v_steps_745_);
lean_inc(v_exprToNCSemiringId_744_);
lean_inc(v_ncSemirings_743_);
lean_inc(v_exprToNCRingId_742_);
lean_inc(v_ncRings_741_);
lean_inc(v_exprToSemiringId_740_);
lean_inc(v_semirings_739_);
lean_inc(v_exprToRingId_738_);
lean_inc(v_rings_737_);
lean_dec(v_s_736_);
v___x_748_ = lean_box(0);
v_isShared_749_ = v_isSharedCheck_768_;
goto v_resetjp_747_;
}
v_resetjp_747_:
{
lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; uint8_t v___x_755_; 
v___x_750_ = lean_unsigned_to_nat(1u);
v___x_751_ = lean_nat_add(v_ringId_734_, v___x_750_);
v___x_752_ = l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default;
v___x_753_ = l_Array_rightpad___redArg(v___x_751_, v___x_752_, v_rings_737_);
lean_dec(v___x_751_);
v___x_754_ = lean_array_get_size(v___x_753_);
v___x_755_ = lean_nat_dec_lt(v_ringId_734_, v___x_754_);
if (v___x_755_ == 0)
{
lean_object* v___x_757_; 
lean_dec_ref(v_f_735_);
if (v_isShared_749_ == 0)
{
lean_ctor_set(v___x_748_, 0, v___x_753_);
v___x_757_ = v___x_748_;
goto v_reusejp_756_;
}
else
{
lean_object* v_reuseFailAlloc_758_; 
v_reuseFailAlloc_758_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_758_, 0, v___x_753_);
lean_ctor_set(v_reuseFailAlloc_758_, 1, v_exprToRingId_738_);
lean_ctor_set(v_reuseFailAlloc_758_, 2, v_semirings_739_);
lean_ctor_set(v_reuseFailAlloc_758_, 3, v_exprToSemiringId_740_);
lean_ctor_set(v_reuseFailAlloc_758_, 4, v_ncRings_741_);
lean_ctor_set(v_reuseFailAlloc_758_, 5, v_exprToNCRingId_742_);
lean_ctor_set(v_reuseFailAlloc_758_, 6, v_ncSemirings_743_);
lean_ctor_set(v_reuseFailAlloc_758_, 7, v_exprToNCSemiringId_744_);
lean_ctor_set(v_reuseFailAlloc_758_, 8, v_steps_745_);
lean_ctor_set_uint8(v_reuseFailAlloc_758_, sizeof(void*)*9, v_reportedMaxDegreeIssue_746_);
v___x_757_ = v_reuseFailAlloc_758_;
goto v_reusejp_756_;
}
v_reusejp_756_:
{
return v___x_757_;
}
}
else
{
lean_object* v_xs_759_; lean_object* v_v_760_; lean_object* v___x_761_; lean_object* v_xs_x27_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_766_; 
v_xs_759_ = lean_ensure_exclusive_array(v___x_753_);
v_v_760_ = lean_array_fget_borrowed(v_xs_759_, v_ringId_734_);
v___x_761_ = lean_box(0);
v_xs_x27_762_ = lean_array_fset_exclusive_no_dec(v_xs_759_, v_ringId_734_, v___x_761_);
v___x_763_ = lean_apply_1(v_f_735_, v_v_760_);
v___x_764_ = lean_array_fset(v_xs_x27_762_, v_ringId_734_, v___x_763_);
if (v_isShared_749_ == 0)
{
lean_ctor_set(v___x_748_, 0, v___x_764_);
v___x_766_ = v___x_748_;
goto v_reusejp_765_;
}
else
{
lean_object* v_reuseFailAlloc_767_; 
v_reuseFailAlloc_767_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_767_, 0, v___x_764_);
lean_ctor_set(v_reuseFailAlloc_767_, 1, v_exprToRingId_738_);
lean_ctor_set(v_reuseFailAlloc_767_, 2, v_semirings_739_);
lean_ctor_set(v_reuseFailAlloc_767_, 3, v_exprToSemiringId_740_);
lean_ctor_set(v_reuseFailAlloc_767_, 4, v_ncRings_741_);
lean_ctor_set(v_reuseFailAlloc_767_, 5, v_exprToNCRingId_742_);
lean_ctor_set(v_reuseFailAlloc_767_, 6, v_ncSemirings_743_);
lean_ctor_set(v_reuseFailAlloc_767_, 7, v_exprToNCSemiringId_744_);
lean_ctor_set(v_reuseFailAlloc_767_, 8, v_steps_745_);
lean_ctor_set_uint8(v_reuseFailAlloc_767_, sizeof(void*)*9, v_reportedMaxDegreeIssue_746_);
v___x_766_ = v_reuseFailAlloc_767_;
goto v_reusejp_765_;
}
v_reusejp_765_:
{
return v___x_766_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg___lam__0___boxed(lean_object* v_ringId_769_, lean_object* v_f_770_, lean_object* v_s_771_){
_start:
{
lean_object* v_res_772_; 
v_res_772_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg___lam__0(v_ringId_769_, v_f_770_, v_s_771_);
lean_dec(v_ringId_769_);
return v_res_772_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(lean_object* v_f_773_, lean_object* v_a_774_, lean_object* v_a_775_){
_start:
{
lean_object* v_ringId_777_; lean_object* v___f_778_; lean_object* v___x_779_; lean_object* v___x_780_; 
v_ringId_777_ = lean_ctor_get(v_a_774_, 0);
lean_inc(v_ringId_777_);
v___f_778_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_778_, 0, v_ringId_777_);
lean_closure_set(v___f_778_, 1, v_f_773_);
v___x_779_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
v___x_780_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_779_, v___f_778_, v_a_775_);
return v___x_780_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg___boxed(lean_object* v_f_781_, lean_object* v_a_782_, lean_object* v_a_783_, lean_object* v_a_784_){
_start:
{
lean_object* v_res_785_; 
v_res_785_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(v_f_781_, v_a_782_, v_a_783_);
lean_dec(v_a_783_);
lean_dec_ref(v_a_782_);
return v_res_785_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState(lean_object* v_f_786_, lean_object* v_a_787_, lean_object* v_a_788_, lean_object* v_a_789_, lean_object* v_a_790_, lean_object* v_a_791_, lean_object* v_a_792_, lean_object* v_a_793_, lean_object* v_a_794_, lean_object* v_a_795_, lean_object* v_a_796_, lean_object* v_a_797_){
_start:
{
lean_object* v___x_799_; 
v___x_799_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(v_f_786_, v_a_787_, v_a_788_);
return v___x_799_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___boxed(lean_object* v_f_800_, lean_object* v_a_801_, lean_object* v_a_802_, lean_object* v_a_803_, lean_object* v_a_804_, lean_object* v_a_805_, lean_object* v_a_806_, lean_object* v_a_807_, lean_object* v_a_808_, lean_object* v_a_809_, lean_object* v_a_810_, lean_object* v_a_811_, lean_object* v_a_812_){
_start:
{
lean_object* v_res_813_; 
v_res_813_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState(v_f_800_, v_a_801_, v_a_802_, v_a_803_, v_a_804_, v_a_805_, v_a_806_, v_a_807_, v_a_808_, v_a_809_, v_a_810_, v_a_811_);
lean_dec(v_a_811_);
lean_dec_ref(v_a_810_);
lean_dec(v_a_809_);
lean_dec_ref(v_a_808_);
lean_dec(v_a_807_);
lean_dec_ref(v_a_806_);
lean_dec(v_a_805_);
lean_dec_ref(v_a_804_);
lean_dec(v_a_803_);
lean_dec(v_a_802_);
lean_dec_ref(v_a_801_);
return v_res_813_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM___closed__1(void){
_start:
{
lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; 
v___x_815_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM___closed__0));
v___x_816_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___boxed), 12, 0);
v___x_817_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_817_, 0, v___x_816_);
lean_ctor_set(v___x_817_, 1, v___x_815_);
return v___x_817_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM(void){
_start:
{
lean_object* v___x_818_; 
v___x_818_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM___closed__1);
return v___x_818_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___lam__0(lean_object* v___x_819_, lean_object* v_x_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_, lean_object* v___y_830_, lean_object* v___y_831_){
_start:
{
lean_object* v___x_833_; 
v___x_833_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v___y_821_, v___y_822_, v___y_830_);
if (lean_ptr_tag(v___x_833_) == 0)
{
lean_object* v_a_834_; lean_object* v___x_836_; uint8_t v_isShared_837_; uint8_t v_isSharedCheck_850_; 
v_a_834_ = lean_ctor_get(v___x_833_, 0);
v_isSharedCheck_850_ = !lean_is_exclusive(v___x_833_);
if (v_isSharedCheck_850_ == 0)
{
v___x_836_ = v___x_833_;
v_isShared_837_ = v_isSharedCheck_850_;
goto v_resetjp_835_;
}
else
{
lean_inc(v_a_834_);
lean_dec(v___x_833_);
v___x_836_ = lean_box(0);
v_isShared_837_ = v_isSharedCheck_850_;
goto v_resetjp_835_;
}
v_resetjp_835_:
{
lean_object* v_toRingState_838_; lean_object* v_vars_839_; lean_object* v_size_840_; uint8_t v___x_841_; 
v_toRingState_838_ = lean_ctor_get(v_a_834_, 0);
lean_inc_ref(v_toRingState_838_);
lean_dec(v_a_834_);
v_vars_839_ = lean_ctor_get(v_toRingState_838_, 0);
lean_inc_ref(v_vars_839_);
lean_dec_ref(v_toRingState_838_);
v_size_840_ = lean_ctor_get(v_vars_839_, 2);
v___x_841_ = lean_nat_dec_lt(v_x_820_, v_size_840_);
if (v___x_841_ == 0)
{
lean_object* v___x_842_; lean_object* v___x_844_; 
lean_dec_ref(v_vars_839_);
v___x_842_ = l_outOfBounds___redArg(v___x_819_);
if (v_isShared_837_ == 0)
{
lean_ctor_set(v___x_836_, 0, v___x_842_);
v___x_844_ = v___x_836_;
goto v_reusejp_843_;
}
else
{
lean_object* v_reuseFailAlloc_845_; 
v_reuseFailAlloc_845_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_845_, 0, v___x_842_);
v___x_844_ = v_reuseFailAlloc_845_;
goto v_reusejp_843_;
}
v_reusejp_843_:
{
return v___x_844_;
}
}
else
{
lean_object* v___x_846_; lean_object* v___x_848_; 
v___x_846_ = l_Lean_PersistentArray_get_x21___redArg(v___x_819_, v_vars_839_, v_x_820_);
lean_dec_ref(v_vars_839_);
if (v_isShared_837_ == 0)
{
lean_ctor_set(v___x_836_, 0, v___x_846_);
v___x_848_ = v___x_836_;
goto v_reusejp_847_;
}
else
{
lean_object* v_reuseFailAlloc_849_; 
v_reuseFailAlloc_849_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_849_, 0, v___x_846_);
v___x_848_ = v_reuseFailAlloc_849_;
goto v_reusejp_847_;
}
v_reusejp_847_:
{
return v___x_848_;
}
}
}
}
else
{
lean_object* v_a_851_; lean_object* v___x_853_; uint8_t v_isShared_854_; uint8_t v_isSharedCheck_858_; 
v_a_851_ = lean_ctor_get(v___x_833_, 0);
v_isSharedCheck_858_ = !lean_is_exclusive(v___x_833_);
if (v_isSharedCheck_858_ == 0)
{
v___x_853_ = v___x_833_;
v_isShared_854_ = v_isSharedCheck_858_;
goto v_resetjp_852_;
}
else
{
lean_inc(v_a_851_);
lean_dec(v___x_833_);
v___x_853_ = lean_box(0);
v_isShared_854_ = v_isSharedCheck_858_;
goto v_resetjp_852_;
}
v_resetjp_852_:
{
lean_object* v___x_856_; 
if (v_isShared_854_ == 0)
{
v___x_856_ = v___x_853_;
goto v_reusejp_855_;
}
else
{
lean_object* v_reuseFailAlloc_857_; 
v_reuseFailAlloc_857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_857_, 0, v_a_851_);
v___x_856_ = v_reuseFailAlloc_857_;
goto v_reusejp_855_;
}
v_reusejp_855_:
{
return v___x_856_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___lam__0___boxed(lean_object* v___x_859_, lean_object* v_x_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_){
_start:
{
lean_object* v_res_873_; 
v_res_873_ = l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___lam__0(v___x_859_, v_x_860_, v___y_861_, v___y_862_, v___y_863_, v___y_864_, v___y_865_, v___y_866_, v___y_867_, v___y_868_, v___y_869_, v___y_870_, v___y_871_);
lean_dec(v___y_871_);
lean_dec_ref(v___y_870_);
lean_dec(v___y_869_);
lean_dec_ref(v___y_868_);
lean_dec(v___y_867_);
lean_dec_ref(v___y_866_);
lean_dec(v___y_865_);
lean_dec_ref(v___y_864_);
lean_dec(v___y_863_);
lean_dec(v___y_862_);
lean_dec_ref(v___y_861_);
lean_dec(v_x_860_);
lean_dec_ref(v___x_859_);
return v_res_873_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___closed__0(void){
_start:
{
lean_object* v___x_874_; lean_object* v___f_875_; 
v___x_874_ = l_Lean_instInhabitedExpr;
v___f_875_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___lam__0___boxed), 14, 1);
lean_closure_set(v___f_875_, 0, v___x_874_);
return v___f_875_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM(void){
_start:
{
lean_object* v___f_876_; 
v___f_876_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___closed__0, &l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___closed__0_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___closed__0);
return v___f_876_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_withCheckCoeffDvd___redArg(lean_object* v_x_877_, lean_object* v_a_878_, lean_object* v_a_879_, lean_object* v_a_880_, lean_object* v_a_881_, lean_object* v_a_882_, lean_object* v_a_883_, lean_object* v_a_884_, lean_object* v_a_885_, lean_object* v_a_886_, lean_object* v_a_887_, lean_object* v_a_888_){
_start:
{
lean_object* v_ringId_890_; uint8_t v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; 
v_ringId_890_ = lean_ctor_get(v_a_878_, 0);
v___x_891_ = 1;
lean_inc(v_ringId_890_);
v___x_892_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_892_, 0, v_ringId_890_);
lean_ctor_set_uint8(v___x_892_, sizeof(void*)*1, v___x_891_);
lean_inc(v_a_888_);
lean_inc_ref(v_a_887_);
lean_inc(v_a_886_);
lean_inc_ref(v_a_885_);
lean_inc(v_a_884_);
lean_inc_ref(v_a_883_);
lean_inc(v_a_882_);
lean_inc_ref(v_a_881_);
lean_inc(v_a_880_);
lean_inc(v_a_879_);
v___x_893_ = lean_apply_12(v_x_877_, v___x_892_, v_a_879_, v_a_880_, v_a_881_, v_a_882_, v_a_883_, v_a_884_, v_a_885_, v_a_886_, v_a_887_, v_a_888_, lean_box(0));
return v___x_893_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_withCheckCoeffDvd___redArg___boxed(lean_object* v_x_894_, lean_object* v_a_895_, lean_object* v_a_896_, lean_object* v_a_897_, lean_object* v_a_898_, lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_, lean_object* v_a_903_, lean_object* v_a_904_, lean_object* v_a_905_, lean_object* v_a_906_){
_start:
{
lean_object* v_res_907_; 
v_res_907_ = l_Lean_Meta_Grind_Arith_CommRing_withCheckCoeffDvd___redArg(v_x_894_, v_a_895_, v_a_896_, v_a_897_, v_a_898_, v_a_899_, v_a_900_, v_a_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_);
lean_dec(v_a_905_);
lean_dec_ref(v_a_904_);
lean_dec(v_a_903_);
lean_dec_ref(v_a_902_);
lean_dec(v_a_901_);
lean_dec_ref(v_a_900_);
lean_dec(v_a_899_);
lean_dec_ref(v_a_898_);
lean_dec(v_a_897_);
lean_dec(v_a_896_);
lean_dec_ref(v_a_895_);
return v_res_907_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_withCheckCoeffDvd(lean_object* v_00_u03b1_908_, lean_object* v_x_909_, lean_object* v_a_910_, lean_object* v_a_911_, lean_object* v_a_912_, lean_object* v_a_913_, lean_object* v_a_914_, lean_object* v_a_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_, lean_object* v_a_919_, lean_object* v_a_920_){
_start:
{
lean_object* v_ringId_922_; uint8_t v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; 
v_ringId_922_ = lean_ctor_get(v_a_910_, 0);
v___x_923_ = 1;
lean_inc(v_ringId_922_);
v___x_924_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_924_, 0, v_ringId_922_);
lean_ctor_set_uint8(v___x_924_, sizeof(void*)*1, v___x_923_);
lean_inc(v_a_920_);
lean_inc_ref(v_a_919_);
lean_inc(v_a_918_);
lean_inc_ref(v_a_917_);
lean_inc(v_a_916_);
lean_inc_ref(v_a_915_);
lean_inc(v_a_914_);
lean_inc_ref(v_a_913_);
lean_inc(v_a_912_);
lean_inc(v_a_911_);
v___x_925_ = lean_apply_12(v_x_909_, v___x_924_, v_a_911_, v_a_912_, v_a_913_, v_a_914_, v_a_915_, v_a_916_, v_a_917_, v_a_918_, v_a_919_, v_a_920_, lean_box(0));
return v___x_925_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_withCheckCoeffDvd___boxed(lean_object* v_00_u03b1_926_, lean_object* v_x_927_, lean_object* v_a_928_, lean_object* v_a_929_, lean_object* v_a_930_, lean_object* v_a_931_, lean_object* v_a_932_, lean_object* v_a_933_, lean_object* v_a_934_, lean_object* v_a_935_, lean_object* v_a_936_, lean_object* v_a_937_, lean_object* v_a_938_, lean_object* v_a_939_){
_start:
{
lean_object* v_res_940_; 
v_res_940_ = l_Lean_Meta_Grind_Arith_CommRing_withCheckCoeffDvd(v_00_u03b1_926_, v_x_927_, v_a_928_, v_a_929_, v_a_930_, v_a_931_, v_a_932_, v_a_933_, v_a_934_, v_a_935_, v_a_936_, v_a_937_, v_a_938_);
lean_dec(v_a_938_);
lean_dec_ref(v_a_937_);
lean_dec(v_a_936_);
lean_dec_ref(v_a_935_);
lean_dec(v_a_934_);
lean_dec_ref(v_a_933_);
lean_dec(v_a_932_);
lean_dec_ref(v_a_931_);
lean_dec(v_a_930_);
lean_dec(v_a_929_);
lean_dec_ref(v_a_928_);
return v_res_940_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd___redArg(lean_object* v_a_941_){
_start:
{
uint8_t v_checkCoeffDvd_943_; lean_object* v___x_944_; lean_object* v___x_945_; 
v_checkCoeffDvd_943_ = lean_ctor_get_uint8(v_a_941_, sizeof(void*)*1);
v___x_944_ = lean_box(v_checkCoeffDvd_943_);
v___x_945_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_945_, 0, v___x_944_);
return v___x_945_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd___redArg___boxed(lean_object* v_a_946_, lean_object* v_a_947_){
_start:
{
lean_object* v_res_948_; 
v_res_948_ = l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd___redArg(v_a_946_);
lean_dec_ref(v_a_946_);
return v_res_948_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd(lean_object* v_a_949_, lean_object* v_a_950_, lean_object* v_a_951_, lean_object* v_a_952_, lean_object* v_a_953_, lean_object* v_a_954_, lean_object* v_a_955_, lean_object* v_a_956_, lean_object* v_a_957_, lean_object* v_a_958_, lean_object* v_a_959_){
_start:
{
lean_object* v___x_961_; 
v___x_961_ = l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd___redArg(v_a_949_);
return v___x_961_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd___boxed(lean_object* v_a_962_, lean_object* v_a_963_, lean_object* v_a_964_, lean_object* v_a_965_, lean_object* v_a_966_, lean_object* v_a_967_, lean_object* v_a_968_, lean_object* v_a_969_, lean_object* v_a_970_, lean_object* v_a_971_, lean_object* v_a_972_, lean_object* v_a_973_){
_start:
{
lean_object* v_res_974_; 
v_res_974_ = l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd(v_a_962_, v_a_963_, v_a_964_, v_a_965_, v_a_966_, v_a_967_, v_a_968_, v_a_969_, v_a_970_, v_a_971_, v_a_972_);
lean_dec(v_a_972_);
lean_dec_ref(v_a_971_);
lean_dec(v_a_970_);
lean_dec_ref(v_a_969_);
lean_dec(v_a_968_);
lean_dec_ref(v_a_967_);
lean_dec(v_a_966_);
lean_dec_ref(v_a_965_);
lean_dec(v_a_964_);
lean_dec(v_a_963_);
lean_dec_ref(v_a_962_);
return v_res_974_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_975_, lean_object* v_vals_976_, lean_object* v_i_977_, lean_object* v_k_978_){
_start:
{
lean_object* v___x_979_; uint8_t v___x_980_; 
v___x_979_ = lean_array_get_size(v_keys_975_);
v___x_980_ = lean_nat_dec_lt(v_i_977_, v___x_979_);
if (v___x_980_ == 0)
{
lean_object* v___x_981_; 
lean_dec(v_i_977_);
v___x_981_ = lean_box(0);
return v___x_981_;
}
else
{
lean_object* v_k_x27_982_; size_t v___x_983_; size_t v___x_984_; uint8_t v___x_985_; 
v_k_x27_982_ = lean_array_fget_borrowed(v_keys_975_, v_i_977_);
v___x_983_ = lean_ptr_addr(v_k_978_);
v___x_984_ = lean_ptr_addr(v_k_x27_982_);
v___x_985_ = lean_usize_dec_eq(v___x_983_, v___x_984_);
if (v___x_985_ == 0)
{
lean_object* v___x_986_; lean_object* v___x_987_; 
v___x_986_ = lean_unsigned_to_nat(1u);
v___x_987_ = lean_nat_add(v_i_977_, v___x_986_);
lean_dec(v_i_977_);
v_i_977_ = v___x_987_;
goto _start;
}
else
{
lean_object* v___x_989_; lean_object* v___x_990_; 
v___x_989_ = lean_array_fget_borrowed(v_vals_976_, v_i_977_);
lean_dec(v_i_977_);
lean_inc(v___x_989_);
v___x_990_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_990_, 0, v___x_989_);
return v___x_990_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_991_, lean_object* v_vals_992_, lean_object* v_i_993_, lean_object* v_k_994_){
_start:
{
lean_object* v_res_995_; 
v_res_995_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___redArg(v_keys_991_, v_vals_992_, v_i_993_, v_k_994_);
lean_dec_ref(v_k_994_);
lean_dec_ref(v_vals_992_);
lean_dec_ref(v_keys_991_);
return v_res_995_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___redArg(lean_object* v_x_996_, size_t v_x_997_, lean_object* v_x_998_){
_start:
{
if (lean_ptr_tag(v_x_996_) == 0)
{
lean_object* v_es_999_; lean_object* v___x_1000_; size_t v___x_1001_; size_t v___x_1002_; lean_object* v_j_1003_; lean_object* v___x_1004_; 
v_es_999_ = lean_ctor_get(v_x_996_, 0);
v___x_1000_ = lean_box(2);
v___x_1001_ = ((size_t)31ULL);
v___x_1002_ = lean_usize_land(v_x_997_, v___x_1001_);
v_j_1003_ = lean_usize_to_nat(v___x_1002_);
v___x_1004_ = lean_array_get_borrowed(v___x_1000_, v_es_999_, v_j_1003_);
lean_dec(v_j_1003_);
switch(lean_obj_tag(v___x_1004_))
{
case 0:
{
lean_object* v_key_1005_; lean_object* v_val_1006_; size_t v___x_1007_; size_t v___x_1008_; uint8_t v___x_1009_; 
v_key_1005_ = lean_ctor_get(v___x_1004_, 0);
v_val_1006_ = lean_ctor_get(v___x_1004_, 1);
v___x_1007_ = lean_ptr_addr(v_x_998_);
v___x_1008_ = lean_ptr_addr(v_key_1005_);
v___x_1009_ = lean_usize_dec_eq(v___x_1007_, v___x_1008_);
if (v___x_1009_ == 0)
{
lean_object* v___x_1010_; 
v___x_1010_ = lean_box(0);
return v___x_1010_;
}
else
{
lean_object* v___x_1011_; 
lean_inc(v_val_1006_);
v___x_1011_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1011_, 0, v_val_1006_);
return v___x_1011_;
}
}
case 1:
{
lean_object* v_node_1012_; size_t v___x_1013_; size_t v___x_1014_; 
v_node_1012_ = lean_ctor_get(v___x_1004_, 0);
v___x_1013_ = ((size_t)5ULL);
v___x_1014_ = lean_usize_shift_right(v_x_997_, v___x_1013_);
v_x_996_ = v_node_1012_;
v_x_997_ = v___x_1014_;
goto _start;
}
default: 
{
lean_object* v___x_1016_; 
v___x_1016_ = lean_box(0);
return v___x_1016_;
}
}
}
else
{
lean_object* v_ks_1017_; lean_object* v_vs_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; 
v_ks_1017_ = lean_ctor_get(v_x_996_, 0);
v_vs_1018_ = lean_ctor_get(v_x_996_, 1);
v___x_1019_ = lean_unsigned_to_nat(0u);
v___x_1020_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___redArg(v_ks_1017_, v_vs_1018_, v___x_1019_, v_x_998_);
return v___x_1020_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_1021_, lean_object* v_x_1022_, lean_object* v_x_1023_){
_start:
{
size_t v_x_653__boxed_1024_; lean_object* v_res_1025_; 
v_x_653__boxed_1024_ = lean_unbox_usize(v_x_1022_);
lean_dec(v_x_1022_);
v_res_1025_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___redArg(v_x_1021_, v_x_653__boxed_1024_, v_x_1023_);
lean_dec_ref(v_x_1023_);
lean_dec_ref(v_x_1021_);
return v_res_1025_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___redArg(lean_object* v_x_1026_, lean_object* v_x_1027_){
_start:
{
size_t v___x_1028_; size_t v___x_1029_; size_t v___x_1030_; uint64_t v___x_1031_; size_t v___x_1032_; lean_object* v___x_1033_; 
v___x_1028_ = lean_ptr_addr(v_x_1027_);
v___x_1029_ = ((size_t)3ULL);
v___x_1030_ = lean_usize_shift_right(v___x_1028_, v___x_1029_);
v___x_1031_ = lean_usize_to_uint64(v___x_1030_);
v___x_1032_ = lean_uint64_to_usize(v___x_1031_);
v___x_1033_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___redArg(v_x_1026_, v___x_1032_, v_x_1027_);
return v___x_1033_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___redArg___boxed(lean_object* v_x_1034_, lean_object* v_x_1035_){
_start:
{
lean_object* v_res_1036_; 
v_res_1036_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___redArg(v_x_1034_, v_x_1035_);
lean_dec_ref(v_x_1035_);
lean_dec_ref(v_x_1034_);
return v_res_1036_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___redArg(lean_object* v_e_1037_, lean_object* v_a_1038_, lean_object* v_a_1039_){
_start:
{
lean_object* v___x_1041_; 
v___x_1041_ = l_Lean_Meta_Grind_Arith_CommRing_get_x27___redArg(v_a_1038_, v_a_1039_);
if (lean_ptr_tag(v___x_1041_) == 0)
{
lean_object* v_a_1042_; lean_object* v___x_1044_; uint8_t v_isShared_1045_; uint8_t v_isSharedCheck_1051_; 
v_a_1042_ = lean_ctor_get(v___x_1041_, 0);
v_isSharedCheck_1051_ = !lean_is_exclusive(v___x_1041_);
if (v_isSharedCheck_1051_ == 0)
{
v___x_1044_ = v___x_1041_;
v_isShared_1045_ = v_isSharedCheck_1051_;
goto v_resetjp_1043_;
}
else
{
lean_inc(v_a_1042_);
lean_dec(v___x_1041_);
v___x_1044_ = lean_box(0);
v_isShared_1045_ = v_isSharedCheck_1051_;
goto v_resetjp_1043_;
}
v_resetjp_1043_:
{
lean_object* v_exprToRingId_1046_; lean_object* v___x_1047_; lean_object* v___x_1049_; 
v_exprToRingId_1046_ = lean_ctor_get(v_a_1042_, 1);
lean_inc_ref(v_exprToRingId_1046_);
lean_dec(v_a_1042_);
v___x_1047_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___redArg(v_exprToRingId_1046_, v_e_1037_);
lean_dec_ref(v_exprToRingId_1046_);
if (v_isShared_1045_ == 0)
{
lean_ctor_set(v___x_1044_, 0, v___x_1047_);
v___x_1049_ = v___x_1044_;
goto v_reusejp_1048_;
}
else
{
lean_object* v_reuseFailAlloc_1050_; 
v_reuseFailAlloc_1050_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1050_, 0, v___x_1047_);
v___x_1049_ = v_reuseFailAlloc_1050_;
goto v_reusejp_1048_;
}
v_reusejp_1048_:
{
return v___x_1049_;
}
}
}
else
{
lean_object* v_a_1052_; lean_object* v___x_1054_; uint8_t v_isShared_1055_; uint8_t v_isSharedCheck_1059_; 
v_a_1052_ = lean_ctor_get(v___x_1041_, 0);
v_isSharedCheck_1059_ = !lean_is_exclusive(v___x_1041_);
if (v_isSharedCheck_1059_ == 0)
{
v___x_1054_ = v___x_1041_;
v_isShared_1055_ = v_isSharedCheck_1059_;
goto v_resetjp_1053_;
}
else
{
lean_inc(v_a_1052_);
lean_dec(v___x_1041_);
v___x_1054_ = lean_box(0);
v_isShared_1055_ = v_isSharedCheck_1059_;
goto v_resetjp_1053_;
}
v_resetjp_1053_:
{
lean_object* v___x_1057_; 
if (v_isShared_1055_ == 0)
{
v___x_1057_ = v___x_1054_;
goto v_reusejp_1056_;
}
else
{
lean_object* v_reuseFailAlloc_1058_; 
v_reuseFailAlloc_1058_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1058_, 0, v_a_1052_);
v___x_1057_ = v_reuseFailAlloc_1058_;
goto v_reusejp_1056_;
}
v_reusejp_1056_:
{
return v___x_1057_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___redArg___boxed(lean_object* v_e_1060_, lean_object* v_a_1061_, lean_object* v_a_1062_, lean_object* v_a_1063_){
_start:
{
lean_object* v_res_1064_; 
v_res_1064_ = l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___redArg(v_e_1060_, v_a_1061_, v_a_1062_);
lean_dec_ref(v_a_1062_);
lean_dec(v_a_1061_);
lean_dec_ref(v_e_1060_);
return v_res_1064_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f(lean_object* v_e_1065_, lean_object* v_a_1066_, lean_object* v_a_1067_, lean_object* v_a_1068_, lean_object* v_a_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_, lean_object* v_a_1073_, lean_object* v_a_1074_, lean_object* v_a_1075_){
_start:
{
lean_object* v___x_1077_; 
v___x_1077_ = l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___redArg(v_e_1065_, v_a_1066_, v_a_1074_);
return v___x_1077_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___boxed(lean_object* v_e_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_, lean_object* v_a_1084_, lean_object* v_a_1085_, lean_object* v_a_1086_, lean_object* v_a_1087_, lean_object* v_a_1088_, lean_object* v_a_1089_){
_start:
{
lean_object* v_res_1090_; 
v_res_1090_ = l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f(v_e_1078_, v_a_1079_, v_a_1080_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_, v_a_1085_, v_a_1086_, v_a_1087_, v_a_1088_);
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
lean_dec_ref(v_e_1078_);
return v_res_1090_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0(lean_object* v_00_u03b2_1091_, lean_object* v_x_1092_, lean_object* v_x_1093_){
_start:
{
lean_object* v___x_1094_; 
v___x_1094_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___redArg(v_x_1092_, v_x_1093_);
return v___x_1094_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___boxed(lean_object* v_00_u03b2_1095_, lean_object* v_x_1096_, lean_object* v_x_1097_){
_start:
{
lean_object* v_res_1098_; 
v_res_1098_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0(v_00_u03b2_1095_, v_x_1096_, v_x_1097_);
lean_dec_ref(v_x_1097_);
lean_dec_ref(v_x_1096_);
return v_res_1098_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0(lean_object* v_00_u03b2_1099_, lean_object* v_x_1100_, size_t v_x_1101_, lean_object* v_x_1102_){
_start:
{
lean_object* v___x_1103_; 
v___x_1103_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___redArg(v_x_1100_, v_x_1101_, v_x_1102_);
return v___x_1103_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1104_, lean_object* v_x_1105_, lean_object* v_x_1106_, lean_object* v_x_1107_){
_start:
{
size_t v_x_774__boxed_1108_; lean_object* v_res_1109_; 
v_x_774__boxed_1108_ = lean_unbox_usize(v_x_1106_);
lean_dec(v_x_1106_);
v_res_1109_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0(v_00_u03b2_1104_, v_x_1105_, v_x_774__boxed_1108_, v_x_1107_);
lean_dec_ref(v_x_1107_);
lean_dec_ref(v_x_1105_);
return v_res_1109_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1110_, lean_object* v_keys_1111_, lean_object* v_vals_1112_, lean_object* v_heq_1113_, lean_object* v_i_1114_, lean_object* v_k_1115_){
_start:
{
lean_object* v___x_1116_; 
v___x_1116_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___redArg(v_keys_1111_, v_vals_1112_, v_i_1114_, v_k_1115_);
return v___x_1116_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1117_, lean_object* v_keys_1118_, lean_object* v_vals_1119_, lean_object* v_heq_1120_, lean_object* v_i_1121_, lean_object* v_k_1122_){
_start:
{
lean_object* v_res_1123_; 
v_res_1123_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1(v_00_u03b2_1117_, v_keys_1118_, v_vals_1119_, v_heq_1120_, v_i_1121_, v_k_1122_);
lean_dec_ref(v_k_1122_);
lean_dec_ref(v_vals_1119_);
lean_dec_ref(v_keys_1118_);
return v_res_1123_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___redArg___lam__0(lean_object* v_toPure_1124_, lean_object* v_____do__lift_1125_){
_start:
{
lean_object* v_charInst_x3f_1129_; 
v_charInst_x3f_1129_ = lean_ctor_get(v_____do__lift_1125_, 5);
lean_inc(v_charInst_x3f_1129_);
lean_dec_ref(v_____do__lift_1125_);
if (lean_obj_tag(v_charInst_x3f_1129_) == 1)
{
lean_object* v_val_1130_; lean_object* v___x_1132_; uint8_t v_isShared_1133_; uint8_t v_isSharedCheck_1141_; 
v_val_1130_ = lean_ctor_get(v_charInst_x3f_1129_, 0);
v_isSharedCheck_1141_ = !lean_is_exclusive(v_charInst_x3f_1129_);
if (v_isSharedCheck_1141_ == 0)
{
v___x_1132_ = v_charInst_x3f_1129_;
v_isShared_1133_ = v_isSharedCheck_1141_;
goto v_resetjp_1131_;
}
else
{
lean_inc(v_val_1130_);
lean_dec(v_charInst_x3f_1129_);
v___x_1132_ = lean_box(0);
v_isShared_1133_ = v_isSharedCheck_1141_;
goto v_resetjp_1131_;
}
v_resetjp_1131_:
{
lean_object* v_snd_1134_; lean_object* v___x_1135_; uint8_t v___x_1136_; 
v_snd_1134_ = lean_ctor_get(v_val_1130_, 1);
lean_inc(v_snd_1134_);
lean_dec(v_val_1130_);
v___x_1135_ = lean_unsigned_to_nat(0u);
v___x_1136_ = lean_nat_dec_eq(v_snd_1134_, v___x_1135_);
if (v___x_1136_ == 0)
{
lean_object* v___x_1138_; 
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 0, v_snd_1134_);
v___x_1138_ = v___x_1132_;
goto v_reusejp_1137_;
}
else
{
lean_object* v_reuseFailAlloc_1140_; 
v_reuseFailAlloc_1140_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1140_, 0, v_snd_1134_);
v___x_1138_ = v_reuseFailAlloc_1140_;
goto v_reusejp_1137_;
}
v_reusejp_1137_:
{
lean_object* v___x_1139_; 
v___x_1139_ = lean_apply_2(v_toPure_1124_, lean_box(0), v___x_1138_);
return v___x_1139_;
}
}
else
{
lean_dec(v_snd_1134_);
lean_del_object(v___x_1132_);
goto v___jp_1126_;
}
}
}
else
{
lean_dec(v_charInst_x3f_1129_);
goto v___jp_1126_;
}
v___jp_1126_:
{
lean_object* v___x_1127_; lean_object* v___x_1128_; 
v___x_1127_ = lean_box(0);
v___x_1128_ = lean_apply_2(v_toPure_1124_, lean_box(0), v___x_1127_);
return v___x_1128_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___redArg(lean_object* v_inst_1142_, lean_object* v_inst_1143_){
_start:
{
lean_object* v_toApplicative_1144_; lean_object* v_toBind_1145_; lean_object* v_getRing_1146_; lean_object* v_toPure_1147_; lean_object* v___f_1148_; lean_object* v___x_1149_; 
v_toApplicative_1144_ = lean_ctor_get(v_inst_1142_, 0);
lean_inc_ref(v_toApplicative_1144_);
v_toBind_1145_ = lean_ctor_get(v_inst_1142_, 1);
lean_inc(v_toBind_1145_);
lean_dec_ref(v_inst_1142_);
v_getRing_1146_ = lean_ctor_get(v_inst_1143_, 0);
lean_inc(v_getRing_1146_);
lean_dec_ref(v_inst_1143_);
v_toPure_1147_ = lean_ctor_get(v_toApplicative_1144_, 1);
lean_inc(v_toPure_1147_);
lean_dec_ref(v_toApplicative_1144_);
v___f_1148_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1148_, 0, v_toPure_1147_);
v___x_1149_ = lean_apply_4(v_toBind_1145_, lean_box(0), lean_box(0), v_getRing_1146_, v___f_1148_);
return v___x_1149_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f(lean_object* v_m_1150_, lean_object* v_inst_1151_, lean_object* v_inst_1152_){
_start:
{
lean_object* v___x_1153_; 
v___x_1153_ = l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___redArg(v_inst_1151_, v_inst_1152_);
return v___x_1153_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroCharInst_x3f___redArg___lam__0(lean_object* v_toPure_1154_, lean_object* v_____do__lift_1155_){
_start:
{
lean_object* v_charInst_x3f_1159_; 
v_charInst_x3f_1159_ = lean_ctor_get(v_____do__lift_1155_, 5);
lean_inc(v_charInst_x3f_1159_);
lean_dec_ref(v_____do__lift_1155_);
if (lean_obj_tag(v_charInst_x3f_1159_) == 1)
{
lean_object* v_val_1160_; lean_object* v_snd_1161_; lean_object* v___x_1162_; uint8_t v___x_1163_; 
v_val_1160_ = lean_ctor_get(v_charInst_x3f_1159_, 0);
v_snd_1161_ = lean_ctor_get(v_val_1160_, 1);
v___x_1162_ = lean_unsigned_to_nat(0u);
v___x_1163_ = lean_nat_dec_eq(v_snd_1161_, v___x_1162_);
if (v___x_1163_ == 0)
{
lean_object* v___x_1164_; 
v___x_1164_ = lean_apply_2(v_toPure_1154_, lean_box(0), v_charInst_x3f_1159_);
return v___x_1164_;
}
else
{
lean_dec_ref_known(v_charInst_x3f_1159_, 1);
goto v___jp_1156_;
}
}
else
{
lean_dec(v_charInst_x3f_1159_);
goto v___jp_1156_;
}
v___jp_1156_:
{
lean_object* v___x_1157_; lean_object* v___x_1158_; 
v___x_1157_ = lean_box(0);
v___x_1158_ = lean_apply_2(v_toPure_1154_, lean_box(0), v___x_1157_);
return v___x_1158_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroCharInst_x3f___redArg(lean_object* v_inst_1165_, lean_object* v_inst_1166_){
_start:
{
lean_object* v_toApplicative_1167_; lean_object* v_toBind_1168_; lean_object* v_getRing_1169_; lean_object* v_toPure_1170_; lean_object* v___f_1171_; lean_object* v___x_1172_; 
v_toApplicative_1167_ = lean_ctor_get(v_inst_1165_, 0);
lean_inc_ref(v_toApplicative_1167_);
v_toBind_1168_ = lean_ctor_get(v_inst_1165_, 1);
lean_inc(v_toBind_1168_);
lean_dec_ref(v_inst_1165_);
v_getRing_1169_ = lean_ctor_get(v_inst_1166_, 0);
lean_inc(v_getRing_1169_);
lean_dec_ref(v_inst_1166_);
v_toPure_1170_ = lean_ctor_get(v_toApplicative_1167_, 1);
lean_inc(v_toPure_1170_);
lean_dec_ref(v_toApplicative_1167_);
v___f_1171_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_nonzeroCharInst_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1171_, 0, v_toPure_1170_);
v___x_1172_ = lean_apply_4(v_toBind_1168_, lean_box(0), lean_box(0), v_getRing_1169_, v___f_1171_);
return v___x_1172_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroCharInst_x3f(lean_object* v_m_1173_, lean_object* v_inst_1174_, lean_object* v_inst_1175_){
_start:
{
lean_object* v___x_1176_; 
v___x_1176_ = l_Lean_Meta_Grind_Arith_CommRing_nonzeroCharInst_x3f___redArg(v_inst_1174_, v_inst_1175_);
return v___x_1176_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_charOneInst_x3f___redArg___lam__0(lean_object* v_toPure_1177_, lean_object* v_____do__lift_1178_){
_start:
{
lean_object* v_charInst_x3f_1182_; 
v_charInst_x3f_1182_ = lean_ctor_get(v_____do__lift_1178_, 5);
lean_inc(v_charInst_x3f_1182_);
lean_dec_ref(v_____do__lift_1178_);
if (lean_obj_tag(v_charInst_x3f_1182_) == 1)
{
lean_object* v_val_1183_; lean_object* v___x_1185_; uint8_t v_isShared_1186_; uint8_t v_isSharedCheck_1195_; 
v_val_1183_ = lean_ctor_get(v_charInst_x3f_1182_, 0);
v_isSharedCheck_1195_ = !lean_is_exclusive(v_charInst_x3f_1182_);
if (v_isSharedCheck_1195_ == 0)
{
v___x_1185_ = v_charInst_x3f_1182_;
v_isShared_1186_ = v_isSharedCheck_1195_;
goto v_resetjp_1184_;
}
else
{
lean_inc(v_val_1183_);
lean_dec(v_charInst_x3f_1182_);
v___x_1185_ = lean_box(0);
v_isShared_1186_ = v_isSharedCheck_1195_;
goto v_resetjp_1184_;
}
v_resetjp_1184_:
{
lean_object* v_fst_1187_; lean_object* v_snd_1188_; lean_object* v___x_1189_; uint8_t v___x_1190_; 
v_fst_1187_ = lean_ctor_get(v_val_1183_, 0);
lean_inc(v_fst_1187_);
v_snd_1188_ = lean_ctor_get(v_val_1183_, 1);
lean_inc(v_snd_1188_);
lean_dec(v_val_1183_);
v___x_1189_ = lean_unsigned_to_nat(1u);
v___x_1190_ = lean_nat_dec_eq(v_snd_1188_, v___x_1189_);
lean_dec(v_snd_1188_);
if (v___x_1190_ == 0)
{
lean_dec(v_fst_1187_);
lean_del_object(v___x_1185_);
goto v___jp_1179_;
}
else
{
lean_object* v___x_1192_; 
if (v_isShared_1186_ == 0)
{
lean_ctor_set(v___x_1185_, 0, v_fst_1187_);
v___x_1192_ = v___x_1185_;
goto v_reusejp_1191_;
}
else
{
lean_object* v_reuseFailAlloc_1194_; 
v_reuseFailAlloc_1194_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1194_, 0, v_fst_1187_);
v___x_1192_ = v_reuseFailAlloc_1194_;
goto v_reusejp_1191_;
}
v_reusejp_1191_:
{
lean_object* v___x_1193_; 
v___x_1193_ = lean_apply_2(v_toPure_1177_, lean_box(0), v___x_1192_);
return v___x_1193_;
}
}
}
}
else
{
lean_dec(v_charInst_x3f_1182_);
goto v___jp_1179_;
}
v___jp_1179_:
{
lean_object* v___x_1180_; lean_object* v___x_1181_; 
v___x_1180_ = lean_box(0);
v___x_1181_ = lean_apply_2(v_toPure_1177_, lean_box(0), v___x_1180_);
return v___x_1181_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_charOneInst_x3f___redArg(lean_object* v_inst_1196_, lean_object* v_inst_1197_){
_start:
{
lean_object* v_toApplicative_1198_; lean_object* v_toBind_1199_; lean_object* v_getRing_1200_; lean_object* v_toPure_1201_; lean_object* v___f_1202_; lean_object* v___x_1203_; 
v_toApplicative_1198_ = lean_ctor_get(v_inst_1196_, 0);
lean_inc_ref(v_toApplicative_1198_);
v_toBind_1199_ = lean_ctor_get(v_inst_1196_, 1);
lean_inc(v_toBind_1199_);
lean_dec_ref(v_inst_1196_);
v_getRing_1200_ = lean_ctor_get(v_inst_1197_, 0);
lean_inc(v_getRing_1200_);
lean_dec_ref(v_inst_1197_);
v_toPure_1201_ = lean_ctor_get(v_toApplicative_1198_, 1);
lean_inc(v_toPure_1201_);
lean_dec_ref(v_toApplicative_1198_);
v___f_1202_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_charOneInst_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1202_, 0, v_toPure_1201_);
v___x_1203_ = lean_apply_4(v_toBind_1199_, lean_box(0), lean_box(0), v_getRing_1200_, v___f_1202_);
return v___x_1203_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_charOneInst_x3f(lean_object* v_m_1204_, lean_object* v_inst_1205_, lean_object* v_inst_1206_){
_start:
{
lean_object* v___x_1207_; 
v___x_1207_ = l_Lean_Meta_Grind_Arith_CommRing_charOneInst_x3f___redArg(v_inst_1205_, v_inst_1206_);
return v___x_1207_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisorsInst_x3f(lean_object* v_a_1208_, lean_object* v_a_1209_, lean_object* v_a_1210_, lean_object* v_a_1211_, lean_object* v_a_1212_, lean_object* v_a_1213_, lean_object* v_a_1214_, lean_object* v_a_1215_, lean_object* v_a_1216_, lean_object* v_a_1217_, lean_object* v_a_1218_){
_start:
{
lean_object* v___x_1220_; 
v___x_1220_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_1208_, v_a_1209_, v_a_1210_, v_a_1211_, v_a_1212_, v_a_1213_, v_a_1214_, v_a_1215_, v_a_1216_, v_a_1217_, v_a_1218_);
if (lean_ptr_tag(v___x_1220_) == 0)
{
lean_object* v_a_1221_; lean_object* v___x_1223_; uint8_t v_isShared_1224_; uint8_t v_isSharedCheck_1229_; 
v_a_1221_ = lean_ctor_get(v___x_1220_, 0);
v_isSharedCheck_1229_ = !lean_is_exclusive(v___x_1220_);
if (v_isSharedCheck_1229_ == 0)
{
v___x_1223_ = v___x_1220_;
v_isShared_1224_ = v_isSharedCheck_1229_;
goto v_resetjp_1222_;
}
else
{
lean_inc(v_a_1221_);
lean_dec(v___x_1220_);
v___x_1223_ = lean_box(0);
v_isShared_1224_ = v_isSharedCheck_1229_;
goto v_resetjp_1222_;
}
v_resetjp_1222_:
{
lean_object* v_noZeroDivInst_x3f_1225_; lean_object* v___x_1227_; 
v_noZeroDivInst_x3f_1225_ = lean_ctor_get(v_a_1221_, 7);
lean_inc(v_noZeroDivInst_x3f_1225_);
lean_dec(v_a_1221_);
if (v_isShared_1224_ == 0)
{
lean_ctor_set(v___x_1223_, 0, v_noZeroDivInst_x3f_1225_);
v___x_1227_ = v___x_1223_;
goto v_reusejp_1226_;
}
else
{
lean_object* v_reuseFailAlloc_1228_; 
v_reuseFailAlloc_1228_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1228_, 0, v_noZeroDivInst_x3f_1225_);
v___x_1227_ = v_reuseFailAlloc_1228_;
goto v_reusejp_1226_;
}
v_reusejp_1226_:
{
return v___x_1227_;
}
}
}
else
{
lean_object* v_a_1230_; lean_object* v___x_1232_; uint8_t v_isShared_1233_; uint8_t v_isSharedCheck_1237_; 
v_a_1230_ = lean_ctor_get(v___x_1220_, 0);
v_isSharedCheck_1237_ = !lean_is_exclusive(v___x_1220_);
if (v_isSharedCheck_1237_ == 0)
{
v___x_1232_ = v___x_1220_;
v_isShared_1233_ = v_isSharedCheck_1237_;
goto v_resetjp_1231_;
}
else
{
lean_inc(v_a_1230_);
lean_dec(v___x_1220_);
v___x_1232_ = lean_box(0);
v_isShared_1233_ = v_isSharedCheck_1237_;
goto v_resetjp_1231_;
}
v_resetjp_1231_:
{
lean_object* v___x_1235_; 
if (v_isShared_1233_ == 0)
{
v___x_1235_ = v___x_1232_;
goto v_reusejp_1234_;
}
else
{
lean_object* v_reuseFailAlloc_1236_; 
v_reuseFailAlloc_1236_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1236_, 0, v_a_1230_);
v___x_1235_ = v_reuseFailAlloc_1236_;
goto v_reusejp_1234_;
}
v_reusejp_1234_:
{
return v___x_1235_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisorsInst_x3f___boxed(lean_object* v_a_1238_, lean_object* v_a_1239_, lean_object* v_a_1240_, lean_object* v_a_1241_, lean_object* v_a_1242_, lean_object* v_a_1243_, lean_object* v_a_1244_, lean_object* v_a_1245_, lean_object* v_a_1246_, lean_object* v_a_1247_, lean_object* v_a_1248_, lean_object* v_a_1249_){
_start:
{
lean_object* v_res_1250_; 
v_res_1250_ = l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisorsInst_x3f(v_a_1238_, v_a_1239_, v_a_1240_, v_a_1241_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_);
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
return v_res_1250_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisors(lean_object* v_a_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_, lean_object* v_a_1254_, lean_object* v_a_1255_, lean_object* v_a_1256_, lean_object* v_a_1257_, lean_object* v_a_1258_, lean_object* v_a_1259_, lean_object* v_a_1260_, lean_object* v_a_1261_){
_start:
{
lean_object* v___x_1263_; 
v___x_1263_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_1251_, v_a_1252_, v_a_1253_, v_a_1254_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_, v_a_1259_, v_a_1260_, v_a_1261_);
if (lean_ptr_tag(v___x_1263_) == 0)
{
lean_object* v_a_1264_; lean_object* v___x_1266_; uint8_t v_isShared_1267_; uint8_t v_isSharedCheck_1279_; 
v_a_1264_ = lean_ctor_get(v___x_1263_, 0);
v_isSharedCheck_1279_ = !lean_is_exclusive(v___x_1263_);
if (v_isSharedCheck_1279_ == 0)
{
v___x_1266_ = v___x_1263_;
v_isShared_1267_ = v_isSharedCheck_1279_;
goto v_resetjp_1265_;
}
else
{
lean_inc(v_a_1264_);
lean_dec(v___x_1263_);
v___x_1266_ = lean_box(0);
v_isShared_1267_ = v_isSharedCheck_1279_;
goto v_resetjp_1265_;
}
v_resetjp_1265_:
{
lean_object* v_noZeroDivInst_x3f_1268_; 
v_noZeroDivInst_x3f_1268_ = lean_ctor_get(v_a_1264_, 7);
lean_inc(v_noZeroDivInst_x3f_1268_);
lean_dec(v_a_1264_);
if (!lean_is_scalar(v_noZeroDivInst_x3f_1268_))
{
uint8_t v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1277_; 
lean_dec_ref_known(v_noZeroDivInst_x3f_1268_, 1);
v___x_1274_ = 1;
v___x_1275_ = lean_box(v___x_1274_);
if (v_isShared_1267_ == 0)
{
lean_ctor_set(v___x_1266_, 0, v___x_1275_);
v___x_1277_ = v___x_1266_;
goto v_reusejp_1276_;
}
else
{
lean_object* v_reuseFailAlloc_1278_; 
v_reuseFailAlloc_1278_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1278_, 0, v___x_1275_);
v___x_1277_ = v_reuseFailAlloc_1278_;
goto v_reusejp_1276_;
}
v_reusejp_1276_:
{
return v___x_1277_;
}
}
else
{
uint8_t v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1272_; 
v___x_1269_ = 0;
v___x_1270_ = lean_box(v___x_1269_);
if (v_isShared_1267_ == 0)
{
lean_ctor_set(v___x_1266_, 0, v___x_1270_);
v___x_1272_ = v___x_1266_;
goto v_reusejp_1271_;
}
else
{
lean_object* v_reuseFailAlloc_1273_; 
v_reuseFailAlloc_1273_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1273_, 0, v___x_1270_);
v___x_1272_ = v_reuseFailAlloc_1273_;
goto v_reusejp_1271_;
}
v_reusejp_1271_:
{
return v___x_1272_;
}
}
}
}
else
{
lean_object* v_a_1280_; lean_object* v___x_1282_; uint8_t v_isShared_1283_; uint8_t v_isSharedCheck_1287_; 
v_a_1280_ = lean_ctor_get(v___x_1263_, 0);
v_isSharedCheck_1287_ = !lean_is_exclusive(v___x_1263_);
if (v_isSharedCheck_1287_ == 0)
{
v___x_1282_ = v___x_1263_;
v_isShared_1283_ = v_isSharedCheck_1287_;
goto v_resetjp_1281_;
}
else
{
lean_inc(v_a_1280_);
lean_dec(v___x_1263_);
v___x_1282_ = lean_box(0);
v_isShared_1283_ = v_isSharedCheck_1287_;
goto v_resetjp_1281_;
}
v_resetjp_1281_:
{
lean_object* v___x_1285_; 
if (v_isShared_1283_ == 0)
{
v___x_1285_ = v___x_1282_;
goto v_reusejp_1284_;
}
else
{
lean_object* v_reuseFailAlloc_1286_; 
v_reuseFailAlloc_1286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1286_, 0, v_a_1280_);
v___x_1285_ = v_reuseFailAlloc_1286_;
goto v_reusejp_1284_;
}
v_reusejp_1284_:
{
return v___x_1285_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisors___boxed(lean_object* v_a_1288_, lean_object* v_a_1289_, lean_object* v_a_1290_, lean_object* v_a_1291_, lean_object* v_a_1292_, lean_object* v_a_1293_, lean_object* v_a_1294_, lean_object* v_a_1295_, lean_object* v_a_1296_, lean_object* v_a_1297_, lean_object* v_a_1298_, lean_object* v_a_1299_){
_start:
{
lean_object* v_res_1300_; 
v_res_1300_ = l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisors(v_a_1288_, v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_, v_a_1294_, v_a_1295_, v_a_1296_, v_a_1297_, v_a_1298_);
lean_dec(v_a_1298_);
lean_dec_ref(v_a_1297_);
lean_dec(v_a_1296_);
lean_dec_ref(v_a_1295_);
lean_dec(v_a_1294_);
lean_dec_ref(v_a_1293_);
lean_dec(v_a_1292_);
lean_dec_ref(v_a_1291_);
lean_dec(v_a_1290_);
lean_dec(v_a_1289_);
lean_dec_ref(v_a_1288_);
return v_res_1300_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_hasChar(lean_object* v_a_1301_, lean_object* v_a_1302_, lean_object* v_a_1303_, lean_object* v_a_1304_, lean_object* v_a_1305_, lean_object* v_a_1306_, lean_object* v_a_1307_, lean_object* v_a_1308_, lean_object* v_a_1309_, lean_object* v_a_1310_, lean_object* v_a_1311_){
_start:
{
lean_object* v___x_1313_; 
v___x_1313_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_, v_a_1307_, v_a_1308_, v_a_1309_, v_a_1310_, v_a_1311_);
if (lean_ptr_tag(v___x_1313_) == 0)
{
lean_object* v_a_1314_; lean_object* v___x_1316_; uint8_t v_isShared_1317_; uint8_t v_isSharedCheck_1330_; 
v_a_1314_ = lean_ctor_get(v___x_1313_, 0);
v_isSharedCheck_1330_ = !lean_is_exclusive(v___x_1313_);
if (v_isSharedCheck_1330_ == 0)
{
v___x_1316_ = v___x_1313_;
v_isShared_1317_ = v_isSharedCheck_1330_;
goto v_resetjp_1315_;
}
else
{
lean_inc(v_a_1314_);
lean_dec(v___x_1313_);
v___x_1316_ = lean_box(0);
v_isShared_1317_ = v_isSharedCheck_1330_;
goto v_resetjp_1315_;
}
v_resetjp_1315_:
{
lean_object* v_toRing_1318_; lean_object* v_charInst_x3f_1319_; 
v_toRing_1318_ = lean_ctor_get(v_a_1314_, 0);
lean_inc_ref(v_toRing_1318_);
lean_dec(v_a_1314_);
v_charInst_x3f_1319_ = lean_ctor_get(v_toRing_1318_, 5);
lean_inc(v_charInst_x3f_1319_);
lean_dec_ref(v_toRing_1318_);
if (!lean_is_scalar(v_charInst_x3f_1319_))
{
uint8_t v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1328_; 
lean_dec_ref_known(v_charInst_x3f_1319_, 1);
v___x_1325_ = 1;
v___x_1326_ = lean_box(v___x_1325_);
if (v_isShared_1317_ == 0)
{
lean_ctor_set(v___x_1316_, 0, v___x_1326_);
v___x_1328_ = v___x_1316_;
goto v_reusejp_1327_;
}
else
{
lean_object* v_reuseFailAlloc_1329_; 
v_reuseFailAlloc_1329_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1329_, 0, v___x_1326_);
v___x_1328_ = v_reuseFailAlloc_1329_;
goto v_reusejp_1327_;
}
v_reusejp_1327_:
{
return v___x_1328_;
}
}
else
{
uint8_t v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1323_; 
v___x_1320_ = 0;
v___x_1321_ = lean_box(v___x_1320_);
if (v_isShared_1317_ == 0)
{
lean_ctor_set(v___x_1316_, 0, v___x_1321_);
v___x_1323_ = v___x_1316_;
goto v_reusejp_1322_;
}
else
{
lean_object* v_reuseFailAlloc_1324_; 
v_reuseFailAlloc_1324_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1324_, 0, v___x_1321_);
v___x_1323_ = v_reuseFailAlloc_1324_;
goto v_reusejp_1322_;
}
v_reusejp_1322_:
{
return v___x_1323_;
}
}
}
}
else
{
lean_object* v_a_1331_; lean_object* v___x_1333_; uint8_t v_isShared_1334_; uint8_t v_isSharedCheck_1338_; 
v_a_1331_ = lean_ctor_get(v___x_1313_, 0);
v_isSharedCheck_1338_ = !lean_is_exclusive(v___x_1313_);
if (v_isSharedCheck_1338_ == 0)
{
v___x_1333_ = v___x_1313_;
v_isShared_1334_ = v_isSharedCheck_1338_;
goto v_resetjp_1332_;
}
else
{
lean_inc(v_a_1331_);
lean_dec(v___x_1313_);
v___x_1333_ = lean_box(0);
v_isShared_1334_ = v_isSharedCheck_1338_;
goto v_resetjp_1332_;
}
v_resetjp_1332_:
{
lean_object* v___x_1336_; 
if (v_isShared_1334_ == 0)
{
v___x_1336_ = v___x_1333_;
goto v_reusejp_1335_;
}
else
{
lean_object* v_reuseFailAlloc_1337_; 
v_reuseFailAlloc_1337_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1337_, 0, v_a_1331_);
v___x_1336_ = v_reuseFailAlloc_1337_;
goto v_reusejp_1335_;
}
v_reusejp_1335_:
{
return v___x_1336_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_hasChar___boxed(lean_object* v_a_1339_, lean_object* v_a_1340_, lean_object* v_a_1341_, lean_object* v_a_1342_, lean_object* v_a_1343_, lean_object* v_a_1344_, lean_object* v_a_1345_, lean_object* v_a_1346_, lean_object* v_a_1347_, lean_object* v_a_1348_, lean_object* v_a_1349_, lean_object* v_a_1350_){
_start:
{
lean_object* v_res_1351_; 
v_res_1351_ = l_Lean_Meta_Grind_Arith_CommRing_hasChar(v_a_1339_, v_a_1340_, v_a_1341_, v_a_1342_, v_a_1343_, v_a_1344_, v_a_1345_, v_a_1346_, v_a_1347_, v_a_1348_, v_a_1349_);
lean_dec(v_a_1349_);
lean_dec_ref(v_a_1348_);
lean_dec(v_a_1347_);
lean_dec_ref(v_a_1346_);
lean_dec(v_a_1345_);
lean_dec_ref(v_a_1344_);
lean_dec(v_a_1343_);
lean_dec_ref(v_a_1342_);
lean_dec(v_a_1341_);
lean_dec(v_a_1340_);
lean_dec_ref(v_a_1339_);
return v_res_1351_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__1(void){
_start:
{
lean_object* v___x_1353_; lean_object* v___x_1354_; 
v___x_1353_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__0));
v___x_1354_ = l_Lean_stringToMessageData(v___x_1353_);
return v___x_1354_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getCharInst(lean_object* v_a_1355_, lean_object* v_a_1356_, lean_object* v_a_1357_, lean_object* v_a_1358_, lean_object* v_a_1359_, lean_object* v_a_1360_, lean_object* v_a_1361_, lean_object* v_a_1362_, lean_object* v_a_1363_, lean_object* v_a_1364_, lean_object* v_a_1365_){
_start:
{
lean_object* v___x_1367_; 
v___x_1367_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_, v_a_1359_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_, v_a_1365_);
if (lean_ptr_tag(v___x_1367_) == 0)
{
lean_object* v_a_1368_; lean_object* v___x_1370_; uint8_t v_isShared_1371_; uint8_t v_isSharedCheck_1380_; 
v_a_1368_ = lean_ctor_get(v___x_1367_, 0);
v_isSharedCheck_1380_ = !lean_is_exclusive(v___x_1367_);
if (v_isSharedCheck_1380_ == 0)
{
v___x_1370_ = v___x_1367_;
v_isShared_1371_ = v_isSharedCheck_1380_;
goto v_resetjp_1369_;
}
else
{
lean_inc(v_a_1368_);
lean_dec(v___x_1367_);
v___x_1370_ = lean_box(0);
v_isShared_1371_ = v_isSharedCheck_1380_;
goto v_resetjp_1369_;
}
v_resetjp_1369_:
{
lean_object* v_toRing_1372_; lean_object* v_charInst_x3f_1373_; 
v_toRing_1372_ = lean_ctor_get(v_a_1368_, 0);
lean_inc_ref(v_toRing_1372_);
lean_dec(v_a_1368_);
v_charInst_x3f_1373_ = lean_ctor_get(v_toRing_1372_, 5);
lean_inc(v_charInst_x3f_1373_);
lean_dec_ref(v_toRing_1372_);
if (lean_obj_tag(v_charInst_x3f_1373_) == 1)
{
lean_object* v_val_1374_; lean_object* v___x_1376_; 
v_val_1374_ = lean_ctor_get(v_charInst_x3f_1373_, 0);
lean_inc(v_val_1374_);
lean_dec_ref_known(v_charInst_x3f_1373_, 1);
if (v_isShared_1371_ == 0)
{
lean_ctor_set(v___x_1370_, 0, v_val_1374_);
v___x_1376_ = v___x_1370_;
goto v_reusejp_1375_;
}
else
{
lean_object* v_reuseFailAlloc_1377_; 
v_reuseFailAlloc_1377_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1377_, 0, v_val_1374_);
v___x_1376_ = v_reuseFailAlloc_1377_;
goto v_reusejp_1375_;
}
v_reusejp_1375_:
{
return v___x_1376_;
}
}
else
{
lean_object* v___x_1378_; lean_object* v___x_1379_; 
lean_dec(v_charInst_x3f_1373_);
lean_del_object(v___x_1370_);
v___x_1378_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__1);
v___x_1379_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0___redArg(v___x_1378_, v_a_1362_, v_a_1363_, v_a_1364_, v_a_1365_);
return v___x_1379_;
}
}
}
else
{
lean_object* v_a_1381_; lean_object* v___x_1383_; uint8_t v_isShared_1384_; uint8_t v_isSharedCheck_1388_; 
v_a_1381_ = lean_ctor_get(v___x_1367_, 0);
v_isSharedCheck_1388_ = !lean_is_exclusive(v___x_1367_);
if (v_isSharedCheck_1388_ == 0)
{
v___x_1383_ = v___x_1367_;
v_isShared_1384_ = v_isSharedCheck_1388_;
goto v_resetjp_1382_;
}
else
{
lean_inc(v_a_1381_);
lean_dec(v___x_1367_);
v___x_1383_ = lean_box(0);
v_isShared_1384_ = v_isSharedCheck_1388_;
goto v_resetjp_1382_;
}
v_resetjp_1382_:
{
lean_object* v___x_1386_; 
if (v_isShared_1384_ == 0)
{
v___x_1386_ = v___x_1383_;
goto v_reusejp_1385_;
}
else
{
lean_object* v_reuseFailAlloc_1387_; 
v_reuseFailAlloc_1387_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1387_, 0, v_a_1381_);
v___x_1386_ = v_reuseFailAlloc_1387_;
goto v_reusejp_1385_;
}
v_reusejp_1385_:
{
return v___x_1386_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getCharInst___boxed(lean_object* v_a_1389_, lean_object* v_a_1390_, lean_object* v_a_1391_, lean_object* v_a_1392_, lean_object* v_a_1393_, lean_object* v_a_1394_, lean_object* v_a_1395_, lean_object* v_a_1396_, lean_object* v_a_1397_, lean_object* v_a_1398_, lean_object* v_a_1399_, lean_object* v_a_1400_){
_start:
{
lean_object* v_res_1401_; 
v_res_1401_ = l_Lean_Meta_Grind_Arith_CommRing_getCharInst(v_a_1389_, v_a_1390_, v_a_1391_, v_a_1392_, v_a_1393_, v_a_1394_, v_a_1395_, v_a_1396_, v_a_1397_, v_a_1398_, v_a_1399_);
lean_dec(v_a_1399_);
lean_dec_ref(v_a_1398_);
lean_dec(v_a_1397_);
lean_dec_ref(v_a_1396_);
lean_dec(v_a_1395_);
lean_dec_ref(v_a_1394_);
lean_dec(v_a_1393_);
lean_dec_ref(v_a_1392_);
lean_dec(v_a_1391_);
lean_dec(v_a_1390_);
lean_dec_ref(v_a_1389_);
return v_res_1401_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isField(lean_object* v_a_1402_, lean_object* v_a_1403_, lean_object* v_a_1404_, lean_object* v_a_1405_, lean_object* v_a_1406_, lean_object* v_a_1407_, lean_object* v_a_1408_, lean_object* v_a_1409_, lean_object* v_a_1410_, lean_object* v_a_1411_, lean_object* v_a_1412_){
_start:
{
lean_object* v___x_1414_; 
v___x_1414_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_1402_, v_a_1403_, v_a_1404_, v_a_1405_, v_a_1406_, v_a_1407_, v_a_1408_, v_a_1409_, v_a_1410_, v_a_1411_, v_a_1412_);
if (lean_ptr_tag(v___x_1414_) == 0)
{
lean_object* v_a_1415_; lean_object* v___x_1417_; uint8_t v_isShared_1418_; uint8_t v_isSharedCheck_1430_; 
v_a_1415_ = lean_ctor_get(v___x_1414_, 0);
v_isSharedCheck_1430_ = !lean_is_exclusive(v___x_1414_);
if (v_isSharedCheck_1430_ == 0)
{
v___x_1417_ = v___x_1414_;
v_isShared_1418_ = v_isSharedCheck_1430_;
goto v_resetjp_1416_;
}
else
{
lean_inc(v_a_1415_);
lean_dec(v___x_1414_);
v___x_1417_ = lean_box(0);
v_isShared_1418_ = v_isSharedCheck_1430_;
goto v_resetjp_1416_;
}
v_resetjp_1416_:
{
lean_object* v_fieldInst_x3f_1419_; 
v_fieldInst_x3f_1419_ = lean_ctor_get(v_a_1415_, 8);
lean_inc(v_fieldInst_x3f_1419_);
lean_dec(v_a_1415_);
if (!lean_is_scalar(v_fieldInst_x3f_1419_))
{
uint8_t v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1428_; 
lean_dec_ref_known(v_fieldInst_x3f_1419_, 1);
v___x_1425_ = 1;
v___x_1426_ = lean_box(v___x_1425_);
if (v_isShared_1418_ == 0)
{
lean_ctor_set(v___x_1417_, 0, v___x_1426_);
v___x_1428_ = v___x_1417_;
goto v_reusejp_1427_;
}
else
{
lean_object* v_reuseFailAlloc_1429_; 
v_reuseFailAlloc_1429_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1429_, 0, v___x_1426_);
v___x_1428_ = v_reuseFailAlloc_1429_;
goto v_reusejp_1427_;
}
v_reusejp_1427_:
{
return v___x_1428_;
}
}
else
{
uint8_t v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1423_; 
v___x_1420_ = 0;
v___x_1421_ = lean_box(v___x_1420_);
if (v_isShared_1418_ == 0)
{
lean_ctor_set(v___x_1417_, 0, v___x_1421_);
v___x_1423_ = v___x_1417_;
goto v_reusejp_1422_;
}
else
{
lean_object* v_reuseFailAlloc_1424_; 
v_reuseFailAlloc_1424_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1424_, 0, v___x_1421_);
v___x_1423_ = v_reuseFailAlloc_1424_;
goto v_reusejp_1422_;
}
v_reusejp_1422_:
{
return v___x_1423_;
}
}
}
}
else
{
lean_object* v_a_1431_; lean_object* v___x_1433_; uint8_t v_isShared_1434_; uint8_t v_isSharedCheck_1438_; 
v_a_1431_ = lean_ctor_get(v___x_1414_, 0);
v_isSharedCheck_1438_ = !lean_is_exclusive(v___x_1414_);
if (v_isSharedCheck_1438_ == 0)
{
v___x_1433_ = v___x_1414_;
v_isShared_1434_ = v_isSharedCheck_1438_;
goto v_resetjp_1432_;
}
else
{
lean_inc(v_a_1431_);
lean_dec(v___x_1414_);
v___x_1433_ = lean_box(0);
v_isShared_1434_ = v_isSharedCheck_1438_;
goto v_resetjp_1432_;
}
v_resetjp_1432_:
{
lean_object* v___x_1436_; 
if (v_isShared_1434_ == 0)
{
v___x_1436_ = v___x_1433_;
goto v_reusejp_1435_;
}
else
{
lean_object* v_reuseFailAlloc_1437_; 
v_reuseFailAlloc_1437_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1437_, 0, v_a_1431_);
v___x_1436_ = v_reuseFailAlloc_1437_;
goto v_reusejp_1435_;
}
v_reusejp_1435_:
{
return v___x_1436_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isField___boxed(lean_object* v_a_1439_, lean_object* v_a_1440_, lean_object* v_a_1441_, lean_object* v_a_1442_, lean_object* v_a_1443_, lean_object* v_a_1444_, lean_object* v_a_1445_, lean_object* v_a_1446_, lean_object* v_a_1447_, lean_object* v_a_1448_, lean_object* v_a_1449_, lean_object* v_a_1450_){
_start:
{
lean_object* v_res_1451_; 
v_res_1451_ = l_Lean_Meta_Grind_Arith_CommRing_isField(v_a_1439_, v_a_1440_, v_a_1441_, v_a_1442_, v_a_1443_, v_a_1444_, v_a_1445_, v_a_1446_, v_a_1447_, v_a_1448_, v_a_1449_);
lean_dec(v_a_1449_);
lean_dec_ref(v_a_1448_);
lean_dec(v_a_1447_);
lean_dec_ref(v_a_1446_);
lean_dec(v_a_1445_);
lean_dec_ref(v_a_1444_);
lean_dec(v_a_1443_);
lean_dec_ref(v_a_1442_);
lean_dec(v_a_1441_);
lean_dec(v_a_1440_);
lean_dec_ref(v_a_1439_);
return v_res_1451_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty___redArg(lean_object* v_a_1452_, lean_object* v_a_1453_, lean_object* v_a_1454_){
_start:
{
lean_object* v___x_1456_; 
v___x_1456_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v_a_1452_, v_a_1453_, v_a_1454_);
if (lean_ptr_tag(v___x_1456_) == 0)
{
lean_object* v_a_1457_; lean_object* v___x_1459_; uint8_t v_isShared_1460_; uint8_t v_isSharedCheck_1472_; 
v_a_1457_ = lean_ctor_get(v___x_1456_, 0);
v_isSharedCheck_1472_ = !lean_is_exclusive(v___x_1456_);
if (v_isSharedCheck_1472_ == 0)
{
v___x_1459_ = v___x_1456_;
v_isShared_1460_ = v_isSharedCheck_1472_;
goto v_resetjp_1458_;
}
else
{
lean_inc(v_a_1457_);
lean_dec(v___x_1456_);
v___x_1459_ = lean_box(0);
v_isShared_1460_ = v_isSharedCheck_1472_;
goto v_resetjp_1458_;
}
v_resetjp_1458_:
{
lean_object* v_queue_1461_; 
v_queue_1461_ = lean_ctor_get(v_a_1457_, 4);
lean_inc(v_queue_1461_);
lean_dec(v_a_1457_);
if (!lean_is_scalar(v_queue_1461_))
{
uint8_t v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1465_; 
lean_dec_ref_known(v_queue_1461_, 5);
v___x_1462_ = 0;
v___x_1463_ = lean_box(v___x_1462_);
if (v_isShared_1460_ == 0)
{
lean_ctor_set(v___x_1459_, 0, v___x_1463_);
v___x_1465_ = v___x_1459_;
goto v_reusejp_1464_;
}
else
{
lean_object* v_reuseFailAlloc_1466_; 
v_reuseFailAlloc_1466_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1466_, 0, v___x_1463_);
v___x_1465_ = v_reuseFailAlloc_1466_;
goto v_reusejp_1464_;
}
v_reusejp_1464_:
{
return v___x_1465_;
}
}
else
{
uint8_t v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1470_; 
v___x_1467_ = 1;
v___x_1468_ = lean_box(v___x_1467_);
if (v_isShared_1460_ == 0)
{
lean_ctor_set(v___x_1459_, 0, v___x_1468_);
v___x_1470_ = v___x_1459_;
goto v_reusejp_1469_;
}
else
{
lean_object* v_reuseFailAlloc_1471_; 
v_reuseFailAlloc_1471_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1471_, 0, v___x_1468_);
v___x_1470_ = v_reuseFailAlloc_1471_;
goto v_reusejp_1469_;
}
v_reusejp_1469_:
{
return v___x_1470_;
}
}
}
}
else
{
lean_object* v_a_1473_; lean_object* v___x_1475_; uint8_t v_isShared_1476_; uint8_t v_isSharedCheck_1480_; 
v_a_1473_ = lean_ctor_get(v___x_1456_, 0);
v_isSharedCheck_1480_ = !lean_is_exclusive(v___x_1456_);
if (v_isSharedCheck_1480_ == 0)
{
v___x_1475_ = v___x_1456_;
v_isShared_1476_ = v_isSharedCheck_1480_;
goto v_resetjp_1474_;
}
else
{
lean_inc(v_a_1473_);
lean_dec(v___x_1456_);
v___x_1475_ = lean_box(0);
v_isShared_1476_ = v_isSharedCheck_1480_;
goto v_resetjp_1474_;
}
v_resetjp_1474_:
{
lean_object* v___x_1478_; 
if (v_isShared_1476_ == 0)
{
v___x_1478_ = v___x_1475_;
goto v_reusejp_1477_;
}
else
{
lean_object* v_reuseFailAlloc_1479_; 
v_reuseFailAlloc_1479_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1479_, 0, v_a_1473_);
v___x_1478_ = v_reuseFailAlloc_1479_;
goto v_reusejp_1477_;
}
v_reusejp_1477_:
{
return v___x_1478_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty___redArg___boxed(lean_object* v_a_1481_, lean_object* v_a_1482_, lean_object* v_a_1483_, lean_object* v_a_1484_){
_start:
{
lean_object* v_res_1485_; 
v_res_1485_ = l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty___redArg(v_a_1481_, v_a_1482_, v_a_1483_);
lean_dec_ref(v_a_1483_);
lean_dec(v_a_1482_);
lean_dec_ref(v_a_1481_);
return v_res_1485_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty(lean_object* v_a_1486_, lean_object* v_a_1487_, lean_object* v_a_1488_, lean_object* v_a_1489_, lean_object* v_a_1490_, lean_object* v_a_1491_, lean_object* v_a_1492_, lean_object* v_a_1493_, lean_object* v_a_1494_, lean_object* v_a_1495_, lean_object* v_a_1496_){
_start:
{
lean_object* v___x_1498_; 
v___x_1498_ = l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty___redArg(v_a_1486_, v_a_1487_, v_a_1495_);
return v___x_1498_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty___boxed(lean_object* v_a_1499_, lean_object* v_a_1500_, lean_object* v_a_1501_, lean_object* v_a_1502_, lean_object* v_a_1503_, lean_object* v_a_1504_, lean_object* v_a_1505_, lean_object* v_a_1506_, lean_object* v_a_1507_, lean_object* v_a_1508_, lean_object* v_a_1509_, lean_object* v_a_1510_){
_start:
{
lean_object* v_res_1511_; 
v_res_1511_ = l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty(v_a_1499_, v_a_1500_, v_a_1501_, v_a_1502_, v_a_1503_, v_a_1504_, v_a_1505_, v_a_1506_, v_a_1507_, v_a_1508_, v_a_1509_);
lean_dec(v_a_1509_);
lean_dec_ref(v_a_1508_);
lean_dec(v_a_1507_);
lean_dec_ref(v_a_1506_);
lean_dec(v_a_1505_);
lean_dec_ref(v_a_1504_);
lean_dec(v_a_1503_);
lean_dec_ref(v_a_1502_);
lean_dec(v_a_1501_);
lean_dec(v_a_1500_);
lean_dec_ref(v_a_1499_);
return v_res_1511_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg(lean_object* v_k_1512_, lean_object* v_t_1513_){
_start:
{
if (!lean_is_scalar(v_t_1513_))
{
lean_object* v_k_1514_; lean_object* v_v_1515_; lean_object* v_l_1516_; lean_object* v_r_1517_; lean_object* v___x_1519_; uint8_t v_isShared_1520_; uint8_t v_isSharedCheck_2171_; 
v_k_1514_ = lean_ctor_get(v_t_1513_, 1);
v_v_1515_ = lean_ctor_get(v_t_1513_, 2);
v_l_1516_ = lean_ctor_get(v_t_1513_, 3);
v_r_1517_ = lean_ctor_get(v_t_1513_, 4);
v_isSharedCheck_2171_ = !lean_is_exclusive(v_t_1513_);
if (v_isSharedCheck_2171_ == 0)
{
lean_object* v_unused_2172_; 
v_unused_2172_ = lean_ctor_get(v_t_1513_, 0);
lean_dec(v_unused_2172_);
v___x_1519_ = v_t_1513_;
v_isShared_1520_ = v_isSharedCheck_2171_;
goto v_resetjp_1518_;
}
else
{
lean_inc(v_r_1517_);
lean_inc(v_l_1516_);
lean_inc(v_v_1515_);
lean_inc(v_k_1514_);
lean_dec(v_t_1513_);
v___x_1519_ = lean_box(0);
v_isShared_1520_ = v_isSharedCheck_2171_;
goto v_resetjp_1518_;
}
v_resetjp_1518_:
{
uint8_t v___x_1521_; 
v___x_1521_ = l_Lean_Meta_Grind_Arith_CommRing_EqCnstr_compare(v_k_1512_, v_k_1514_);
switch(v___x_1521_)
{
case 0:
{
lean_object* v_impl_1522_; lean_object* v___x_1523_; 
v_impl_1522_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg(v_k_1512_, v_l_1516_);
v___x_1523_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_1522_))
{
if (!lean_is_scalar(v_r_1517_))
{
lean_object* v_size_1524_; lean_object* v_size_1525_; lean_object* v_k_1526_; lean_object* v_v_1527_; lean_object* v_l_1528_; lean_object* v_r_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; uint8_t v___x_1532_; 
v_size_1524_ = lean_ctor_get(v_impl_1522_, 0);
v_size_1525_ = lean_ctor_get(v_r_1517_, 0);
v_k_1526_ = lean_ctor_get(v_r_1517_, 1);
v_v_1527_ = lean_ctor_get(v_r_1517_, 2);
v_l_1528_ = lean_ctor_get(v_r_1517_, 3);
lean_inc(v_l_1528_);
v_r_1529_ = lean_ctor_get(v_r_1517_, 4);
v___x_1530_ = lean_unsigned_to_nat(3u);
v___x_1531_ = lean_nat_mul(v___x_1530_, v_size_1524_);
v___x_1532_ = lean_nat_dec_lt(v___x_1531_, v_size_1525_);
lean_dec(v___x_1531_);
if (v___x_1532_ == 0)
{
lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1536_; 
lean_dec(v_l_1528_);
v___x_1533_ = lean_nat_add(v___x_1523_, v_size_1524_);
v___x_1534_ = lean_nat_add(v___x_1533_, v_size_1525_);
lean_dec(v___x_1533_);
if (v_isShared_1520_ == 0)
{
lean_ctor_set(v___x_1519_, 3, v_impl_1522_);
lean_ctor_set(v___x_1519_, 0, v___x_1534_);
v___x_1536_ = v___x_1519_;
goto v_reusejp_1535_;
}
else
{
lean_object* v_reuseFailAlloc_1537_; 
v_reuseFailAlloc_1537_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1537_, 0, v___x_1534_);
lean_ctor_set(v_reuseFailAlloc_1537_, 1, v_k_1514_);
lean_ctor_set(v_reuseFailAlloc_1537_, 2, v_v_1515_);
lean_ctor_set(v_reuseFailAlloc_1537_, 3, v_impl_1522_);
lean_ctor_set(v_reuseFailAlloc_1537_, 4, v_r_1517_);
v___x_1536_ = v_reuseFailAlloc_1537_;
goto v_reusejp_1535_;
}
v_reusejp_1535_:
{
return v___x_1536_;
}
}
else
{
lean_object* v___x_1539_; uint8_t v_isShared_1540_; uint8_t v_isSharedCheck_1601_; 
lean_inc(v_r_1529_);
lean_inc(v_v_1527_);
lean_inc(v_k_1526_);
lean_inc(v_size_1525_);
v_isSharedCheck_1601_ = !lean_is_exclusive(v_r_1517_);
if (v_isSharedCheck_1601_ == 0)
{
lean_object* v_unused_1602_; lean_object* v_unused_1603_; lean_object* v_unused_1604_; lean_object* v_unused_1605_; lean_object* v_unused_1606_; 
v_unused_1602_ = lean_ctor_get(v_r_1517_, 4);
lean_dec(v_unused_1602_);
v_unused_1603_ = lean_ctor_get(v_r_1517_, 3);
lean_dec(v_unused_1603_);
v_unused_1604_ = lean_ctor_get(v_r_1517_, 2);
lean_dec(v_unused_1604_);
v_unused_1605_ = lean_ctor_get(v_r_1517_, 1);
lean_dec(v_unused_1605_);
v_unused_1606_ = lean_ctor_get(v_r_1517_, 0);
lean_dec(v_unused_1606_);
v___x_1539_ = v_r_1517_;
v_isShared_1540_ = v_isSharedCheck_1601_;
goto v_resetjp_1538_;
}
else
{
lean_dec(v_r_1517_);
v___x_1539_ = lean_box(0);
v_isShared_1540_ = v_isSharedCheck_1601_;
goto v_resetjp_1538_;
}
v_resetjp_1538_:
{
lean_object* v_size_1541_; lean_object* v_k_1542_; lean_object* v_v_1543_; lean_object* v_l_1544_; lean_object* v_r_1545_; lean_object* v_size_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; uint8_t v___x_1549_; 
v_size_1541_ = lean_ctor_get(v_l_1528_, 0);
v_k_1542_ = lean_ctor_get(v_l_1528_, 1);
v_v_1543_ = lean_ctor_get(v_l_1528_, 2);
v_l_1544_ = lean_ctor_get(v_l_1528_, 3);
v_r_1545_ = lean_ctor_get(v_l_1528_, 4);
v_size_1546_ = lean_ctor_get(v_r_1529_, 0);
v___x_1547_ = lean_unsigned_to_nat(2u);
v___x_1548_ = lean_nat_mul(v___x_1547_, v_size_1546_);
v___x_1549_ = lean_nat_dec_lt(v_size_1541_, v___x_1548_);
lean_dec(v___x_1548_);
if (v___x_1549_ == 0)
{
lean_object* v___x_1551_; uint8_t v_isShared_1552_; uint8_t v_isSharedCheck_1577_; 
lean_inc(v_r_1545_);
lean_inc(v_l_1544_);
lean_inc(v_v_1543_);
lean_inc(v_k_1542_);
v_isSharedCheck_1577_ = !lean_is_exclusive(v_l_1528_);
if (v_isSharedCheck_1577_ == 0)
{
lean_object* v_unused_1578_; lean_object* v_unused_1579_; lean_object* v_unused_1580_; lean_object* v_unused_1581_; lean_object* v_unused_1582_; 
v_unused_1578_ = lean_ctor_get(v_l_1528_, 4);
lean_dec(v_unused_1578_);
v_unused_1579_ = lean_ctor_get(v_l_1528_, 3);
lean_dec(v_unused_1579_);
v_unused_1580_ = lean_ctor_get(v_l_1528_, 2);
lean_dec(v_unused_1580_);
v_unused_1581_ = lean_ctor_get(v_l_1528_, 1);
lean_dec(v_unused_1581_);
v_unused_1582_ = lean_ctor_get(v_l_1528_, 0);
lean_dec(v_unused_1582_);
v___x_1551_ = v_l_1528_;
v_isShared_1552_ = v_isSharedCheck_1577_;
goto v_resetjp_1550_;
}
else
{
lean_dec(v_l_1528_);
v___x_1551_ = lean_box(0);
v_isShared_1552_ = v_isSharedCheck_1577_;
goto v_resetjp_1550_;
}
v_resetjp_1550_:
{
lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___y_1556_; lean_object* v___y_1557_; lean_object* v___y_1558_; lean_object* v___y_1567_; 
v___x_1553_ = lean_nat_add(v___x_1523_, v_size_1524_);
v___x_1554_ = lean_nat_add(v___x_1553_, v_size_1525_);
lean_dec(v_size_1525_);
if (!lean_is_scalar(v_l_1544_))
{
lean_object* v_size_1575_; 
v_size_1575_ = lean_ctor_get(v_l_1544_, 0);
lean_inc(v_size_1575_);
v___y_1567_ = v_size_1575_;
goto v___jp_1566_;
}
else
{
lean_object* v___x_1576_; 
v___x_1576_ = lean_unsigned_to_nat(0u);
v___y_1567_ = v___x_1576_;
goto v___jp_1566_;
}
v___jp_1555_:
{
lean_object* v___x_1559_; lean_object* v___x_1561_; 
v___x_1559_ = lean_nat_add(v___y_1556_, v___y_1558_);
lean_dec(v___y_1558_);
lean_dec(v___y_1556_);
if (v_isShared_1552_ == 0)
{
lean_ctor_set(v___x_1551_, 4, v_r_1529_);
lean_ctor_set(v___x_1551_, 3, v_r_1545_);
lean_ctor_set(v___x_1551_, 2, v_v_1527_);
lean_ctor_set(v___x_1551_, 1, v_k_1526_);
lean_ctor_set(v___x_1551_, 0, v___x_1559_);
v___x_1561_ = v___x_1551_;
goto v_reusejp_1560_;
}
else
{
lean_object* v_reuseFailAlloc_1565_; 
v_reuseFailAlloc_1565_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1565_, 0, v___x_1559_);
lean_ctor_set(v_reuseFailAlloc_1565_, 1, v_k_1526_);
lean_ctor_set(v_reuseFailAlloc_1565_, 2, v_v_1527_);
lean_ctor_set(v_reuseFailAlloc_1565_, 3, v_r_1545_);
lean_ctor_set(v_reuseFailAlloc_1565_, 4, v_r_1529_);
v___x_1561_ = v_reuseFailAlloc_1565_;
goto v_reusejp_1560_;
}
v_reusejp_1560_:
{
lean_object* v___x_1563_; 
if (v_isShared_1540_ == 0)
{
lean_ctor_set(v___x_1539_, 4, v___x_1561_);
lean_ctor_set(v___x_1539_, 3, v___y_1557_);
lean_ctor_set(v___x_1539_, 2, v_v_1543_);
lean_ctor_set(v___x_1539_, 1, v_k_1542_);
lean_ctor_set(v___x_1539_, 0, v___x_1554_);
v___x_1563_ = v___x_1539_;
goto v_reusejp_1562_;
}
else
{
lean_object* v_reuseFailAlloc_1564_; 
v_reuseFailAlloc_1564_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1564_, 0, v___x_1554_);
lean_ctor_set(v_reuseFailAlloc_1564_, 1, v_k_1542_);
lean_ctor_set(v_reuseFailAlloc_1564_, 2, v_v_1543_);
lean_ctor_set(v_reuseFailAlloc_1564_, 3, v___y_1557_);
lean_ctor_set(v_reuseFailAlloc_1564_, 4, v___x_1561_);
v___x_1563_ = v_reuseFailAlloc_1564_;
goto v_reusejp_1562_;
}
v_reusejp_1562_:
{
return v___x_1563_;
}
}
}
v___jp_1566_:
{
lean_object* v___x_1568_; lean_object* v___x_1570_; 
v___x_1568_ = lean_nat_add(v___x_1553_, v___y_1567_);
lean_dec(v___y_1567_);
lean_dec(v___x_1553_);
if (v_isShared_1520_ == 0)
{
lean_ctor_set(v___x_1519_, 4, v_l_1544_);
lean_ctor_set(v___x_1519_, 3, v_impl_1522_);
lean_ctor_set(v___x_1519_, 0, v___x_1568_);
v___x_1570_ = v___x_1519_;
goto v_reusejp_1569_;
}
else
{
lean_object* v_reuseFailAlloc_1574_; 
v_reuseFailAlloc_1574_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1574_, 0, v___x_1568_);
lean_ctor_set(v_reuseFailAlloc_1574_, 1, v_k_1514_);
lean_ctor_set(v_reuseFailAlloc_1574_, 2, v_v_1515_);
lean_ctor_set(v_reuseFailAlloc_1574_, 3, v_impl_1522_);
lean_ctor_set(v_reuseFailAlloc_1574_, 4, v_l_1544_);
v___x_1570_ = v_reuseFailAlloc_1574_;
goto v_reusejp_1569_;
}
v_reusejp_1569_:
{
lean_object* v___x_1571_; 
v___x_1571_ = lean_nat_add(v___x_1523_, v_size_1546_);
if (!lean_is_scalar(v_r_1545_))
{
lean_object* v_size_1572_; 
v_size_1572_ = lean_ctor_get(v_r_1545_, 0);
lean_inc(v_size_1572_);
v___y_1556_ = v___x_1571_;
v___y_1557_ = v___x_1570_;
v___y_1558_ = v_size_1572_;
goto v___jp_1555_;
}
else
{
lean_object* v___x_1573_; 
v___x_1573_ = lean_unsigned_to_nat(0u);
v___y_1556_ = v___x_1571_;
v___y_1557_ = v___x_1570_;
v___y_1558_ = v___x_1573_;
goto v___jp_1555_;
}
}
}
}
}
else
{
lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1587_; 
lean_del_object(v___x_1519_);
v___x_1583_ = lean_nat_add(v___x_1523_, v_size_1524_);
v___x_1584_ = lean_nat_add(v___x_1583_, v_size_1525_);
lean_dec(v_size_1525_);
v___x_1585_ = lean_nat_add(v___x_1583_, v_size_1541_);
lean_dec(v___x_1583_);
lean_inc_ref(v_impl_1522_);
if (v_isShared_1540_ == 0)
{
lean_ctor_set(v___x_1539_, 4, v_l_1528_);
lean_ctor_set(v___x_1539_, 3, v_impl_1522_);
lean_ctor_set(v___x_1539_, 2, v_v_1515_);
lean_ctor_set(v___x_1539_, 1, v_k_1514_);
lean_ctor_set(v___x_1539_, 0, v___x_1585_);
v___x_1587_ = v___x_1539_;
goto v_reusejp_1586_;
}
else
{
lean_object* v_reuseFailAlloc_1600_; 
v_reuseFailAlloc_1600_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1600_, 0, v___x_1585_);
lean_ctor_set(v_reuseFailAlloc_1600_, 1, v_k_1514_);
lean_ctor_set(v_reuseFailAlloc_1600_, 2, v_v_1515_);
lean_ctor_set(v_reuseFailAlloc_1600_, 3, v_impl_1522_);
lean_ctor_set(v_reuseFailAlloc_1600_, 4, v_l_1528_);
v___x_1587_ = v_reuseFailAlloc_1600_;
goto v_reusejp_1586_;
}
v_reusejp_1586_:
{
lean_object* v___x_1589_; uint8_t v_isShared_1590_; uint8_t v_isSharedCheck_1594_; 
v_isSharedCheck_1594_ = !lean_is_exclusive(v_impl_1522_);
if (v_isSharedCheck_1594_ == 0)
{
lean_object* v_unused_1595_; lean_object* v_unused_1596_; lean_object* v_unused_1597_; lean_object* v_unused_1598_; lean_object* v_unused_1599_; 
v_unused_1595_ = lean_ctor_get(v_impl_1522_, 4);
lean_dec(v_unused_1595_);
v_unused_1596_ = lean_ctor_get(v_impl_1522_, 3);
lean_dec(v_unused_1596_);
v_unused_1597_ = lean_ctor_get(v_impl_1522_, 2);
lean_dec(v_unused_1597_);
v_unused_1598_ = lean_ctor_get(v_impl_1522_, 1);
lean_dec(v_unused_1598_);
v_unused_1599_ = lean_ctor_get(v_impl_1522_, 0);
lean_dec(v_unused_1599_);
v___x_1589_ = v_impl_1522_;
v_isShared_1590_ = v_isSharedCheck_1594_;
goto v_resetjp_1588_;
}
else
{
lean_dec(v_impl_1522_);
v___x_1589_ = lean_box(0);
v_isShared_1590_ = v_isSharedCheck_1594_;
goto v_resetjp_1588_;
}
v_resetjp_1588_:
{
lean_object* v___x_1592_; 
if (v_isShared_1590_ == 0)
{
lean_ctor_set(v___x_1589_, 4, v_r_1529_);
lean_ctor_set(v___x_1589_, 3, v___x_1587_);
lean_ctor_set(v___x_1589_, 2, v_v_1527_);
lean_ctor_set(v___x_1589_, 1, v_k_1526_);
lean_ctor_set(v___x_1589_, 0, v___x_1584_);
v___x_1592_ = v___x_1589_;
goto v_reusejp_1591_;
}
else
{
lean_object* v_reuseFailAlloc_1593_; 
v_reuseFailAlloc_1593_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1593_, 0, v___x_1584_);
lean_ctor_set(v_reuseFailAlloc_1593_, 1, v_k_1526_);
lean_ctor_set(v_reuseFailAlloc_1593_, 2, v_v_1527_);
lean_ctor_set(v_reuseFailAlloc_1593_, 3, v___x_1587_);
lean_ctor_set(v_reuseFailAlloc_1593_, 4, v_r_1529_);
v___x_1592_ = v_reuseFailAlloc_1593_;
goto v_reusejp_1591_;
}
v_reusejp_1591_:
{
return v___x_1592_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_1607_; lean_object* v___x_1608_; lean_object* v___x_1610_; 
v_size_1607_ = lean_ctor_get(v_impl_1522_, 0);
v___x_1608_ = lean_nat_add(v___x_1523_, v_size_1607_);
if (v_isShared_1520_ == 0)
{
lean_ctor_set(v___x_1519_, 3, v_impl_1522_);
lean_ctor_set(v___x_1519_, 0, v___x_1608_);
v___x_1610_ = v___x_1519_;
goto v_reusejp_1609_;
}
else
{
lean_object* v_reuseFailAlloc_1611_; 
v_reuseFailAlloc_1611_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1611_, 0, v___x_1608_);
lean_ctor_set(v_reuseFailAlloc_1611_, 1, v_k_1514_);
lean_ctor_set(v_reuseFailAlloc_1611_, 2, v_v_1515_);
lean_ctor_set(v_reuseFailAlloc_1611_, 3, v_impl_1522_);
lean_ctor_set(v_reuseFailAlloc_1611_, 4, v_r_1517_);
v___x_1610_ = v_reuseFailAlloc_1611_;
goto v_reusejp_1609_;
}
v_reusejp_1609_:
{
return v___x_1610_;
}
}
}
else
{
if (!lean_is_scalar(v_r_1517_))
{
lean_object* v_l_1612_; 
v_l_1612_ = lean_ctor_get(v_r_1517_, 3);
lean_inc(v_l_1612_);
if (!lean_is_scalar(v_l_1612_))
{
lean_object* v_r_1613_; 
v_r_1613_ = lean_ctor_get(v_r_1517_, 4);
lean_inc(v_r_1613_);
if (!lean_is_scalar(v_r_1613_))
{
lean_object* v_size_1614_; lean_object* v_k_1615_; lean_object* v_v_1616_; lean_object* v___x_1618_; uint8_t v_isShared_1619_; uint8_t v_isSharedCheck_1629_; 
v_size_1614_ = lean_ctor_get(v_r_1517_, 0);
v_k_1615_ = lean_ctor_get(v_r_1517_, 1);
v_v_1616_ = lean_ctor_get(v_r_1517_, 2);
v_isSharedCheck_1629_ = !lean_is_exclusive(v_r_1517_);
if (v_isSharedCheck_1629_ == 0)
{
lean_object* v_unused_1630_; lean_object* v_unused_1631_; 
v_unused_1630_ = lean_ctor_get(v_r_1517_, 4);
lean_dec(v_unused_1630_);
v_unused_1631_ = lean_ctor_get(v_r_1517_, 3);
lean_dec(v_unused_1631_);
v___x_1618_ = v_r_1517_;
v_isShared_1619_ = v_isSharedCheck_1629_;
goto v_resetjp_1617_;
}
else
{
lean_inc(v_v_1616_);
lean_inc(v_k_1615_);
lean_inc(v_size_1614_);
lean_dec(v_r_1517_);
v___x_1618_ = lean_box(0);
v_isShared_1619_ = v_isSharedCheck_1629_;
goto v_resetjp_1617_;
}
v_resetjp_1617_:
{
lean_object* v_size_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1624_; 
v_size_1620_ = lean_ctor_get(v_l_1612_, 0);
v___x_1621_ = lean_nat_add(v___x_1523_, v_size_1614_);
lean_dec(v_size_1614_);
v___x_1622_ = lean_nat_add(v___x_1523_, v_size_1620_);
if (v_isShared_1619_ == 0)
{
lean_ctor_set(v___x_1618_, 4, v_l_1612_);
lean_ctor_set(v___x_1618_, 3, v_impl_1522_);
lean_ctor_set(v___x_1618_, 2, v_v_1515_);
lean_ctor_set(v___x_1618_, 1, v_k_1514_);
lean_ctor_set(v___x_1618_, 0, v___x_1622_);
v___x_1624_ = v___x_1618_;
goto v_reusejp_1623_;
}
else
{
lean_object* v_reuseFailAlloc_1628_; 
v_reuseFailAlloc_1628_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1628_, 0, v___x_1622_);
lean_ctor_set(v_reuseFailAlloc_1628_, 1, v_k_1514_);
lean_ctor_set(v_reuseFailAlloc_1628_, 2, v_v_1515_);
lean_ctor_set(v_reuseFailAlloc_1628_, 3, v_impl_1522_);
lean_ctor_set(v_reuseFailAlloc_1628_, 4, v_l_1612_);
v___x_1624_ = v_reuseFailAlloc_1628_;
goto v_reusejp_1623_;
}
v_reusejp_1623_:
{
lean_object* v___x_1626_; 
if (v_isShared_1520_ == 0)
{
lean_ctor_set(v___x_1519_, 4, v_r_1613_);
lean_ctor_set(v___x_1519_, 3, v___x_1624_);
lean_ctor_set(v___x_1519_, 2, v_v_1616_);
lean_ctor_set(v___x_1519_, 1, v_k_1615_);
lean_ctor_set(v___x_1519_, 0, v___x_1621_);
v___x_1626_ = v___x_1519_;
goto v_reusejp_1625_;
}
else
{
lean_object* v_reuseFailAlloc_1627_; 
v_reuseFailAlloc_1627_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1627_, 0, v___x_1621_);
lean_ctor_set(v_reuseFailAlloc_1627_, 1, v_k_1615_);
lean_ctor_set(v_reuseFailAlloc_1627_, 2, v_v_1616_);
lean_ctor_set(v_reuseFailAlloc_1627_, 3, v___x_1624_);
lean_ctor_set(v_reuseFailAlloc_1627_, 4, v_r_1613_);
v___x_1626_ = v_reuseFailAlloc_1627_;
goto v_reusejp_1625_;
}
v_reusejp_1625_:
{
return v___x_1626_;
}
}
}
}
else
{
lean_object* v_k_1632_; lean_object* v_v_1633_; lean_object* v___x_1635_; uint8_t v_isShared_1636_; uint8_t v_isSharedCheck_1656_; 
v_k_1632_ = lean_ctor_get(v_r_1517_, 1);
v_v_1633_ = lean_ctor_get(v_r_1517_, 2);
v_isSharedCheck_1656_ = !lean_is_exclusive(v_r_1517_);
if (v_isSharedCheck_1656_ == 0)
{
lean_object* v_unused_1657_; lean_object* v_unused_1658_; lean_object* v_unused_1659_; 
v_unused_1657_ = lean_ctor_get(v_r_1517_, 4);
lean_dec(v_unused_1657_);
v_unused_1658_ = lean_ctor_get(v_r_1517_, 3);
lean_dec(v_unused_1658_);
v_unused_1659_ = lean_ctor_get(v_r_1517_, 0);
lean_dec(v_unused_1659_);
v___x_1635_ = v_r_1517_;
v_isShared_1636_ = v_isSharedCheck_1656_;
goto v_resetjp_1634_;
}
else
{
lean_inc(v_v_1633_);
lean_inc(v_k_1632_);
lean_dec(v_r_1517_);
v___x_1635_ = lean_box(0);
v_isShared_1636_ = v_isSharedCheck_1656_;
goto v_resetjp_1634_;
}
v_resetjp_1634_:
{
lean_object* v_k_1637_; lean_object* v_v_1638_; lean_object* v___x_1640_; uint8_t v_isShared_1641_; uint8_t v_isSharedCheck_1652_; 
v_k_1637_ = lean_ctor_get(v_l_1612_, 1);
v_v_1638_ = lean_ctor_get(v_l_1612_, 2);
v_isSharedCheck_1652_ = !lean_is_exclusive(v_l_1612_);
if (v_isSharedCheck_1652_ == 0)
{
lean_object* v_unused_1653_; lean_object* v_unused_1654_; lean_object* v_unused_1655_; 
v_unused_1653_ = lean_ctor_get(v_l_1612_, 4);
lean_dec(v_unused_1653_);
v_unused_1654_ = lean_ctor_get(v_l_1612_, 3);
lean_dec(v_unused_1654_);
v_unused_1655_ = lean_ctor_get(v_l_1612_, 0);
lean_dec(v_unused_1655_);
v___x_1640_ = v_l_1612_;
v_isShared_1641_ = v_isSharedCheck_1652_;
goto v_resetjp_1639_;
}
else
{
lean_inc(v_v_1638_);
lean_inc(v_k_1637_);
lean_dec(v_l_1612_);
v___x_1640_ = lean_box(0);
v_isShared_1641_ = v_isSharedCheck_1652_;
goto v_resetjp_1639_;
}
v_resetjp_1639_:
{
lean_object* v___x_1642_; lean_object* v___x_1644_; 
v___x_1642_ = lean_unsigned_to_nat(3u);
if (v_isShared_1641_ == 0)
{
lean_ctor_set(v___x_1640_, 4, v_r_1613_);
lean_ctor_set(v___x_1640_, 3, v_r_1613_);
lean_ctor_set(v___x_1640_, 2, v_v_1515_);
lean_ctor_set(v___x_1640_, 1, v_k_1514_);
lean_ctor_set(v___x_1640_, 0, v___x_1523_);
v___x_1644_ = v___x_1640_;
goto v_reusejp_1643_;
}
else
{
lean_object* v_reuseFailAlloc_1651_; 
v_reuseFailAlloc_1651_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1651_, 0, v___x_1523_);
lean_ctor_set(v_reuseFailAlloc_1651_, 1, v_k_1514_);
lean_ctor_set(v_reuseFailAlloc_1651_, 2, v_v_1515_);
lean_ctor_set(v_reuseFailAlloc_1651_, 3, v_r_1613_);
lean_ctor_set(v_reuseFailAlloc_1651_, 4, v_r_1613_);
v___x_1644_ = v_reuseFailAlloc_1651_;
goto v_reusejp_1643_;
}
v_reusejp_1643_:
{
lean_object* v___x_1646_; 
if (v_isShared_1636_ == 0)
{
lean_ctor_set(v___x_1635_, 3, v_r_1613_);
lean_ctor_set(v___x_1635_, 0, v___x_1523_);
v___x_1646_ = v___x_1635_;
goto v_reusejp_1645_;
}
else
{
lean_object* v_reuseFailAlloc_1650_; 
v_reuseFailAlloc_1650_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1650_, 0, v___x_1523_);
lean_ctor_set(v_reuseFailAlloc_1650_, 1, v_k_1632_);
lean_ctor_set(v_reuseFailAlloc_1650_, 2, v_v_1633_);
lean_ctor_set(v_reuseFailAlloc_1650_, 3, v_r_1613_);
lean_ctor_set(v_reuseFailAlloc_1650_, 4, v_r_1613_);
v___x_1646_ = v_reuseFailAlloc_1650_;
goto v_reusejp_1645_;
}
v_reusejp_1645_:
{
lean_object* v___x_1648_; 
if (v_isShared_1520_ == 0)
{
lean_ctor_set(v___x_1519_, 4, v___x_1646_);
lean_ctor_set(v___x_1519_, 3, v___x_1644_);
lean_ctor_set(v___x_1519_, 2, v_v_1638_);
lean_ctor_set(v___x_1519_, 1, v_k_1637_);
lean_ctor_set(v___x_1519_, 0, v___x_1642_);
v___x_1648_ = v___x_1519_;
goto v_reusejp_1647_;
}
else
{
lean_object* v_reuseFailAlloc_1649_; 
v_reuseFailAlloc_1649_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1649_, 0, v___x_1642_);
lean_ctor_set(v_reuseFailAlloc_1649_, 1, v_k_1637_);
lean_ctor_set(v_reuseFailAlloc_1649_, 2, v_v_1638_);
lean_ctor_set(v_reuseFailAlloc_1649_, 3, v___x_1644_);
lean_ctor_set(v_reuseFailAlloc_1649_, 4, v___x_1646_);
v___x_1648_ = v_reuseFailAlloc_1649_;
goto v_reusejp_1647_;
}
v_reusejp_1647_:
{
return v___x_1648_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_1660_; 
v_r_1660_ = lean_ctor_get(v_r_1517_, 4);
lean_inc(v_r_1660_);
if (!lean_is_scalar(v_r_1660_))
{
lean_object* v_k_1661_; lean_object* v_v_1662_; lean_object* v___x_1664_; uint8_t v_isShared_1665_; uint8_t v_isSharedCheck_1673_; 
v_k_1661_ = lean_ctor_get(v_r_1517_, 1);
v_v_1662_ = lean_ctor_get(v_r_1517_, 2);
v_isSharedCheck_1673_ = !lean_is_exclusive(v_r_1517_);
if (v_isSharedCheck_1673_ == 0)
{
lean_object* v_unused_1674_; lean_object* v_unused_1675_; lean_object* v_unused_1676_; 
v_unused_1674_ = lean_ctor_get(v_r_1517_, 4);
lean_dec(v_unused_1674_);
v_unused_1675_ = lean_ctor_get(v_r_1517_, 3);
lean_dec(v_unused_1675_);
v_unused_1676_ = lean_ctor_get(v_r_1517_, 0);
lean_dec(v_unused_1676_);
v___x_1664_ = v_r_1517_;
v_isShared_1665_ = v_isSharedCheck_1673_;
goto v_resetjp_1663_;
}
else
{
lean_inc(v_v_1662_);
lean_inc(v_k_1661_);
lean_dec(v_r_1517_);
v___x_1664_ = lean_box(0);
v_isShared_1665_ = v_isSharedCheck_1673_;
goto v_resetjp_1663_;
}
v_resetjp_1663_:
{
lean_object* v___x_1666_; lean_object* v___x_1668_; 
v___x_1666_ = lean_unsigned_to_nat(3u);
if (v_isShared_1665_ == 0)
{
lean_ctor_set(v___x_1664_, 4, v_l_1612_);
lean_ctor_set(v___x_1664_, 2, v_v_1515_);
lean_ctor_set(v___x_1664_, 1, v_k_1514_);
lean_ctor_set(v___x_1664_, 0, v___x_1523_);
v___x_1668_ = v___x_1664_;
goto v_reusejp_1667_;
}
else
{
lean_object* v_reuseFailAlloc_1672_; 
v_reuseFailAlloc_1672_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1672_, 0, v___x_1523_);
lean_ctor_set(v_reuseFailAlloc_1672_, 1, v_k_1514_);
lean_ctor_set(v_reuseFailAlloc_1672_, 2, v_v_1515_);
lean_ctor_set(v_reuseFailAlloc_1672_, 3, v_l_1612_);
lean_ctor_set(v_reuseFailAlloc_1672_, 4, v_l_1612_);
v___x_1668_ = v_reuseFailAlloc_1672_;
goto v_reusejp_1667_;
}
v_reusejp_1667_:
{
lean_object* v___x_1670_; 
if (v_isShared_1520_ == 0)
{
lean_ctor_set(v___x_1519_, 4, v_r_1660_);
lean_ctor_set(v___x_1519_, 3, v___x_1668_);
lean_ctor_set(v___x_1519_, 2, v_v_1662_);
lean_ctor_set(v___x_1519_, 1, v_k_1661_);
lean_ctor_set(v___x_1519_, 0, v___x_1666_);
v___x_1670_ = v___x_1519_;
goto v_reusejp_1669_;
}
else
{
lean_object* v_reuseFailAlloc_1671_; 
v_reuseFailAlloc_1671_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1671_, 0, v___x_1666_);
lean_ctor_set(v_reuseFailAlloc_1671_, 1, v_k_1661_);
lean_ctor_set(v_reuseFailAlloc_1671_, 2, v_v_1662_);
lean_ctor_set(v_reuseFailAlloc_1671_, 3, v___x_1668_);
lean_ctor_set(v_reuseFailAlloc_1671_, 4, v_r_1660_);
v___x_1670_ = v_reuseFailAlloc_1671_;
goto v_reusejp_1669_;
}
v_reusejp_1669_:
{
return v___x_1670_;
}
}
}
}
else
{
lean_object* v_size_1677_; lean_object* v_k_1678_; lean_object* v_v_1679_; lean_object* v___x_1681_; uint8_t v_isShared_1682_; uint8_t v_isSharedCheck_1690_; 
v_size_1677_ = lean_ctor_get(v_r_1517_, 0);
v_k_1678_ = lean_ctor_get(v_r_1517_, 1);
v_v_1679_ = lean_ctor_get(v_r_1517_, 2);
v_isSharedCheck_1690_ = !lean_is_exclusive(v_r_1517_);
if (v_isSharedCheck_1690_ == 0)
{
lean_object* v_unused_1691_; lean_object* v_unused_1692_; 
v_unused_1691_ = lean_ctor_get(v_r_1517_, 4);
lean_dec(v_unused_1691_);
v_unused_1692_ = lean_ctor_get(v_r_1517_, 3);
lean_dec(v_unused_1692_);
v___x_1681_ = v_r_1517_;
v_isShared_1682_ = v_isSharedCheck_1690_;
goto v_resetjp_1680_;
}
else
{
lean_inc(v_v_1679_);
lean_inc(v_k_1678_);
lean_inc(v_size_1677_);
lean_dec(v_r_1517_);
v___x_1681_ = lean_box(0);
v_isShared_1682_ = v_isSharedCheck_1690_;
goto v_resetjp_1680_;
}
v_resetjp_1680_:
{
lean_object* v___x_1684_; 
if (v_isShared_1682_ == 0)
{
lean_ctor_set(v___x_1681_, 3, v_r_1660_);
v___x_1684_ = v___x_1681_;
goto v_reusejp_1683_;
}
else
{
lean_object* v_reuseFailAlloc_1689_; 
v_reuseFailAlloc_1689_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1689_, 0, v_size_1677_);
lean_ctor_set(v_reuseFailAlloc_1689_, 1, v_k_1678_);
lean_ctor_set(v_reuseFailAlloc_1689_, 2, v_v_1679_);
lean_ctor_set(v_reuseFailAlloc_1689_, 3, v_r_1660_);
lean_ctor_set(v_reuseFailAlloc_1689_, 4, v_r_1660_);
v___x_1684_ = v_reuseFailAlloc_1689_;
goto v_reusejp_1683_;
}
v_reusejp_1683_:
{
lean_object* v___x_1685_; lean_object* v___x_1687_; 
v___x_1685_ = lean_unsigned_to_nat(2u);
if (v_isShared_1520_ == 0)
{
lean_ctor_set(v___x_1519_, 4, v___x_1684_);
lean_ctor_set(v___x_1519_, 3, v_r_1660_);
lean_ctor_set(v___x_1519_, 0, v___x_1685_);
v___x_1687_ = v___x_1519_;
goto v_reusejp_1686_;
}
else
{
lean_object* v_reuseFailAlloc_1688_; 
v_reuseFailAlloc_1688_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1688_, 0, v___x_1685_);
lean_ctor_set(v_reuseFailAlloc_1688_, 1, v_k_1514_);
lean_ctor_set(v_reuseFailAlloc_1688_, 2, v_v_1515_);
lean_ctor_set(v_reuseFailAlloc_1688_, 3, v_r_1660_);
lean_ctor_set(v_reuseFailAlloc_1688_, 4, v___x_1684_);
v___x_1687_ = v_reuseFailAlloc_1688_;
goto v_reusejp_1686_;
}
v_reusejp_1686_:
{
return v___x_1687_;
}
}
}
}
}
}
else
{
lean_object* v___x_1694_; 
if (v_isShared_1520_ == 0)
{
lean_ctor_set(v___x_1519_, 3, v_r_1517_);
lean_ctor_set(v___x_1519_, 0, v___x_1523_);
v___x_1694_ = v___x_1519_;
goto v_reusejp_1693_;
}
else
{
lean_object* v_reuseFailAlloc_1695_; 
v_reuseFailAlloc_1695_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1695_, 0, v___x_1523_);
lean_ctor_set(v_reuseFailAlloc_1695_, 1, v_k_1514_);
lean_ctor_set(v_reuseFailAlloc_1695_, 2, v_v_1515_);
lean_ctor_set(v_reuseFailAlloc_1695_, 3, v_r_1517_);
lean_ctor_set(v_reuseFailAlloc_1695_, 4, v_r_1517_);
v___x_1694_ = v_reuseFailAlloc_1695_;
goto v_reusejp_1693_;
}
v_reusejp_1693_:
{
return v___x_1694_;
}
}
}
}
case 1:
{
lean_del_object(v___x_1519_);
lean_dec(v_v_1515_);
lean_dec(v_k_1514_);
if (!lean_is_scalar(v_l_1516_))
{
if (!lean_is_scalar(v_r_1517_))
{
lean_object* v_size_1696_; lean_object* v_k_1697_; lean_object* v_v_1698_; lean_object* v_l_1699_; lean_object* v_r_1700_; lean_object* v_size_1701_; lean_object* v_k_1702_; lean_object* v_v_1703_; lean_object* v_l_1704_; lean_object* v_r_1705_; lean_object* v___x_1706_; uint8_t v___x_1707_; 
v_size_1696_ = lean_ctor_get(v_l_1516_, 0);
v_k_1697_ = lean_ctor_get(v_l_1516_, 1);
v_v_1698_ = lean_ctor_get(v_l_1516_, 2);
v_l_1699_ = lean_ctor_get(v_l_1516_, 3);
v_r_1700_ = lean_ctor_get(v_l_1516_, 4);
lean_inc(v_r_1700_);
v_size_1701_ = lean_ctor_get(v_r_1517_, 0);
v_k_1702_ = lean_ctor_get(v_r_1517_, 1);
v_v_1703_ = lean_ctor_get(v_r_1517_, 2);
v_l_1704_ = lean_ctor_get(v_r_1517_, 3);
lean_inc(v_l_1704_);
v_r_1705_ = lean_ctor_get(v_r_1517_, 4);
v___x_1706_ = lean_unsigned_to_nat(1u);
v___x_1707_ = lean_nat_dec_lt(v_size_1696_, v_size_1701_);
if (v___x_1707_ == 0)
{
lean_object* v___x_1709_; uint8_t v_isShared_1710_; uint8_t v_isSharedCheck_1843_; 
lean_inc(v_l_1699_);
lean_inc(v_v_1698_);
lean_inc(v_k_1697_);
v_isSharedCheck_1843_ = !lean_is_exclusive(v_l_1516_);
if (v_isSharedCheck_1843_ == 0)
{
lean_object* v_unused_1844_; lean_object* v_unused_1845_; lean_object* v_unused_1846_; lean_object* v_unused_1847_; lean_object* v_unused_1848_; 
v_unused_1844_ = lean_ctor_get(v_l_1516_, 4);
lean_dec(v_unused_1844_);
v_unused_1845_ = lean_ctor_get(v_l_1516_, 3);
lean_dec(v_unused_1845_);
v_unused_1846_ = lean_ctor_get(v_l_1516_, 2);
lean_dec(v_unused_1846_);
v_unused_1847_ = lean_ctor_get(v_l_1516_, 1);
lean_dec(v_unused_1847_);
v_unused_1848_ = lean_ctor_get(v_l_1516_, 0);
lean_dec(v_unused_1848_);
v___x_1709_ = v_l_1516_;
v_isShared_1710_ = v_isSharedCheck_1843_;
goto v_resetjp_1708_;
}
else
{
lean_dec(v_l_1516_);
v___x_1709_ = lean_box(0);
v_isShared_1710_ = v_isSharedCheck_1843_;
goto v_resetjp_1708_;
}
v_resetjp_1708_:
{
lean_object* v___x_1711_; lean_object* v_tree_1712_; 
v___x_1711_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_1697_, v_v_1698_, v_l_1699_, v_r_1700_);
v_tree_1712_ = lean_ctor_get(v___x_1711_, 2);
if (!lean_is_scalar(v_tree_1712_))
{
lean_object* v_k_1713_; lean_object* v_v_1714_; lean_object* v_size_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; uint8_t v___x_1718_; 
lean_inc_ref(v_tree_1712_);
v_k_1713_ = lean_ctor_get(v___x_1711_, 0);
lean_inc(v_k_1713_);
v_v_1714_ = lean_ctor_get(v___x_1711_, 1);
lean_inc(v_v_1714_);
lean_dec_ref(v___x_1711_);
v_size_1715_ = lean_ctor_get(v_tree_1712_, 0);
v___x_1716_ = lean_unsigned_to_nat(3u);
v___x_1717_ = lean_nat_mul(v___x_1716_, v_size_1715_);
v___x_1718_ = lean_nat_dec_lt(v___x_1717_, v_size_1701_);
lean_dec(v___x_1717_);
if (v___x_1718_ == 0)
{
lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1722_; 
lean_dec(v_l_1704_);
v___x_1719_ = lean_nat_add(v___x_1706_, v_size_1715_);
v___x_1720_ = lean_nat_add(v___x_1719_, v_size_1701_);
lean_dec(v___x_1719_);
if (v_isShared_1710_ == 0)
{
lean_ctor_set(v___x_1709_, 4, v_r_1517_);
lean_ctor_set(v___x_1709_, 3, v_tree_1712_);
lean_ctor_set(v___x_1709_, 2, v_v_1714_);
lean_ctor_set(v___x_1709_, 1, v_k_1713_);
lean_ctor_set(v___x_1709_, 0, v___x_1720_);
v___x_1722_ = v___x_1709_;
goto v_reusejp_1721_;
}
else
{
lean_object* v_reuseFailAlloc_1723_; 
v_reuseFailAlloc_1723_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1723_, 0, v___x_1720_);
lean_ctor_set(v_reuseFailAlloc_1723_, 1, v_k_1713_);
lean_ctor_set(v_reuseFailAlloc_1723_, 2, v_v_1714_);
lean_ctor_set(v_reuseFailAlloc_1723_, 3, v_tree_1712_);
lean_ctor_set(v_reuseFailAlloc_1723_, 4, v_r_1517_);
v___x_1722_ = v_reuseFailAlloc_1723_;
goto v_reusejp_1721_;
}
v_reusejp_1721_:
{
return v___x_1722_;
}
}
else
{
lean_object* v___x_1725_; uint8_t v_isShared_1726_; uint8_t v_isSharedCheck_1778_; 
lean_inc(v_r_1705_);
lean_inc(v_v_1703_);
lean_inc(v_k_1702_);
lean_inc(v_size_1701_);
v_isSharedCheck_1778_ = !lean_is_exclusive(v_r_1517_);
if (v_isSharedCheck_1778_ == 0)
{
lean_object* v_unused_1779_; lean_object* v_unused_1780_; lean_object* v_unused_1781_; lean_object* v_unused_1782_; lean_object* v_unused_1783_; 
v_unused_1779_ = lean_ctor_get(v_r_1517_, 4);
lean_dec(v_unused_1779_);
v_unused_1780_ = lean_ctor_get(v_r_1517_, 3);
lean_dec(v_unused_1780_);
v_unused_1781_ = lean_ctor_get(v_r_1517_, 2);
lean_dec(v_unused_1781_);
v_unused_1782_ = lean_ctor_get(v_r_1517_, 1);
lean_dec(v_unused_1782_);
v_unused_1783_ = lean_ctor_get(v_r_1517_, 0);
lean_dec(v_unused_1783_);
v___x_1725_ = v_r_1517_;
v_isShared_1726_ = v_isSharedCheck_1778_;
goto v_resetjp_1724_;
}
else
{
lean_dec(v_r_1517_);
v___x_1725_ = lean_box(0);
v_isShared_1726_ = v_isSharedCheck_1778_;
goto v_resetjp_1724_;
}
v_resetjp_1724_:
{
lean_object* v_size_1727_; lean_object* v_k_1728_; lean_object* v_v_1729_; lean_object* v_l_1730_; lean_object* v_r_1731_; lean_object* v_size_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; uint8_t v___x_1735_; 
v_size_1727_ = lean_ctor_get(v_l_1704_, 0);
v_k_1728_ = lean_ctor_get(v_l_1704_, 1);
v_v_1729_ = lean_ctor_get(v_l_1704_, 2);
v_l_1730_ = lean_ctor_get(v_l_1704_, 3);
v_r_1731_ = lean_ctor_get(v_l_1704_, 4);
v_size_1732_ = lean_ctor_get(v_r_1705_, 0);
v___x_1733_ = lean_unsigned_to_nat(2u);
v___x_1734_ = lean_nat_mul(v___x_1733_, v_size_1732_);
v___x_1735_ = lean_nat_dec_lt(v_size_1727_, v___x_1734_);
lean_dec(v___x_1734_);
if (v___x_1735_ == 0)
{
lean_object* v___x_1737_; uint8_t v_isShared_1738_; uint8_t v_isSharedCheck_1763_; 
lean_inc(v_r_1731_);
lean_inc(v_l_1730_);
lean_inc(v_v_1729_);
lean_inc(v_k_1728_);
v_isSharedCheck_1763_ = !lean_is_exclusive(v_l_1704_);
if (v_isSharedCheck_1763_ == 0)
{
lean_object* v_unused_1764_; lean_object* v_unused_1765_; lean_object* v_unused_1766_; lean_object* v_unused_1767_; lean_object* v_unused_1768_; 
v_unused_1764_ = lean_ctor_get(v_l_1704_, 4);
lean_dec(v_unused_1764_);
v_unused_1765_ = lean_ctor_get(v_l_1704_, 3);
lean_dec(v_unused_1765_);
v_unused_1766_ = lean_ctor_get(v_l_1704_, 2);
lean_dec(v_unused_1766_);
v_unused_1767_ = lean_ctor_get(v_l_1704_, 1);
lean_dec(v_unused_1767_);
v_unused_1768_ = lean_ctor_get(v_l_1704_, 0);
lean_dec(v_unused_1768_);
v___x_1737_ = v_l_1704_;
v_isShared_1738_ = v_isSharedCheck_1763_;
goto v_resetjp_1736_;
}
else
{
lean_dec(v_l_1704_);
v___x_1737_ = lean_box(0);
v_isShared_1738_ = v_isSharedCheck_1763_;
goto v_resetjp_1736_;
}
v_resetjp_1736_:
{
lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___y_1742_; lean_object* v___y_1743_; lean_object* v___y_1744_; lean_object* v___y_1753_; 
v___x_1739_ = lean_nat_add(v___x_1706_, v_size_1715_);
v___x_1740_ = lean_nat_add(v___x_1739_, v_size_1701_);
lean_dec(v_size_1701_);
if (!lean_is_scalar(v_l_1730_))
{
lean_object* v_size_1761_; 
v_size_1761_ = lean_ctor_get(v_l_1730_, 0);
lean_inc(v_size_1761_);
v___y_1753_ = v_size_1761_;
goto v___jp_1752_;
}
else
{
lean_object* v___x_1762_; 
v___x_1762_ = lean_unsigned_to_nat(0u);
v___y_1753_ = v___x_1762_;
goto v___jp_1752_;
}
v___jp_1741_:
{
lean_object* v___x_1745_; lean_object* v___x_1747_; 
v___x_1745_ = lean_nat_add(v___y_1742_, v___y_1744_);
lean_dec(v___y_1744_);
lean_dec(v___y_1742_);
if (v_isShared_1738_ == 0)
{
lean_ctor_set(v___x_1737_, 4, v_r_1705_);
lean_ctor_set(v___x_1737_, 3, v_r_1731_);
lean_ctor_set(v___x_1737_, 2, v_v_1703_);
lean_ctor_set(v___x_1737_, 1, v_k_1702_);
lean_ctor_set(v___x_1737_, 0, v___x_1745_);
v___x_1747_ = v___x_1737_;
goto v_reusejp_1746_;
}
else
{
lean_object* v_reuseFailAlloc_1751_; 
v_reuseFailAlloc_1751_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1751_, 0, v___x_1745_);
lean_ctor_set(v_reuseFailAlloc_1751_, 1, v_k_1702_);
lean_ctor_set(v_reuseFailAlloc_1751_, 2, v_v_1703_);
lean_ctor_set(v_reuseFailAlloc_1751_, 3, v_r_1731_);
lean_ctor_set(v_reuseFailAlloc_1751_, 4, v_r_1705_);
v___x_1747_ = v_reuseFailAlloc_1751_;
goto v_reusejp_1746_;
}
v_reusejp_1746_:
{
lean_object* v___x_1749_; 
if (v_isShared_1726_ == 0)
{
lean_ctor_set(v___x_1725_, 4, v___x_1747_);
lean_ctor_set(v___x_1725_, 3, v___y_1743_);
lean_ctor_set(v___x_1725_, 2, v_v_1729_);
lean_ctor_set(v___x_1725_, 1, v_k_1728_);
lean_ctor_set(v___x_1725_, 0, v___x_1740_);
v___x_1749_ = v___x_1725_;
goto v_reusejp_1748_;
}
else
{
lean_object* v_reuseFailAlloc_1750_; 
v_reuseFailAlloc_1750_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1750_, 0, v___x_1740_);
lean_ctor_set(v_reuseFailAlloc_1750_, 1, v_k_1728_);
lean_ctor_set(v_reuseFailAlloc_1750_, 2, v_v_1729_);
lean_ctor_set(v_reuseFailAlloc_1750_, 3, v___y_1743_);
lean_ctor_set(v_reuseFailAlloc_1750_, 4, v___x_1747_);
v___x_1749_ = v_reuseFailAlloc_1750_;
goto v_reusejp_1748_;
}
v_reusejp_1748_:
{
return v___x_1749_;
}
}
}
v___jp_1752_:
{
lean_object* v___x_1754_; lean_object* v___x_1756_; 
v___x_1754_ = lean_nat_add(v___x_1739_, v___y_1753_);
lean_dec(v___y_1753_);
lean_dec(v___x_1739_);
if (v_isShared_1710_ == 0)
{
lean_ctor_set(v___x_1709_, 4, v_l_1730_);
lean_ctor_set(v___x_1709_, 3, v_tree_1712_);
lean_ctor_set(v___x_1709_, 2, v_v_1714_);
lean_ctor_set(v___x_1709_, 1, v_k_1713_);
lean_ctor_set(v___x_1709_, 0, v___x_1754_);
v___x_1756_ = v___x_1709_;
goto v_reusejp_1755_;
}
else
{
lean_object* v_reuseFailAlloc_1760_; 
v_reuseFailAlloc_1760_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1760_, 0, v___x_1754_);
lean_ctor_set(v_reuseFailAlloc_1760_, 1, v_k_1713_);
lean_ctor_set(v_reuseFailAlloc_1760_, 2, v_v_1714_);
lean_ctor_set(v_reuseFailAlloc_1760_, 3, v_tree_1712_);
lean_ctor_set(v_reuseFailAlloc_1760_, 4, v_l_1730_);
v___x_1756_ = v_reuseFailAlloc_1760_;
goto v_reusejp_1755_;
}
v_reusejp_1755_:
{
lean_object* v___x_1757_; 
v___x_1757_ = lean_nat_add(v___x_1706_, v_size_1732_);
if (!lean_is_scalar(v_r_1731_))
{
lean_object* v_size_1758_; 
v_size_1758_ = lean_ctor_get(v_r_1731_, 0);
lean_inc(v_size_1758_);
v___y_1742_ = v___x_1757_;
v___y_1743_ = v___x_1756_;
v___y_1744_ = v_size_1758_;
goto v___jp_1741_;
}
else
{
lean_object* v___x_1759_; 
v___x_1759_ = lean_unsigned_to_nat(0u);
v___y_1742_ = v___x_1757_;
v___y_1743_ = v___x_1756_;
v___y_1744_ = v___x_1759_;
goto v___jp_1741_;
}
}
}
}
}
else
{
lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1773_; 
v___x_1769_ = lean_nat_add(v___x_1706_, v_size_1715_);
v___x_1770_ = lean_nat_add(v___x_1769_, v_size_1701_);
lean_dec(v_size_1701_);
v___x_1771_ = lean_nat_add(v___x_1769_, v_size_1727_);
lean_dec(v___x_1769_);
if (v_isShared_1726_ == 0)
{
lean_ctor_set(v___x_1725_, 4, v_l_1704_);
lean_ctor_set(v___x_1725_, 3, v_tree_1712_);
lean_ctor_set(v___x_1725_, 2, v_v_1714_);
lean_ctor_set(v___x_1725_, 1, v_k_1713_);
lean_ctor_set(v___x_1725_, 0, v___x_1771_);
v___x_1773_ = v___x_1725_;
goto v_reusejp_1772_;
}
else
{
lean_object* v_reuseFailAlloc_1777_; 
v_reuseFailAlloc_1777_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1777_, 0, v___x_1771_);
lean_ctor_set(v_reuseFailAlloc_1777_, 1, v_k_1713_);
lean_ctor_set(v_reuseFailAlloc_1777_, 2, v_v_1714_);
lean_ctor_set(v_reuseFailAlloc_1777_, 3, v_tree_1712_);
lean_ctor_set(v_reuseFailAlloc_1777_, 4, v_l_1704_);
v___x_1773_ = v_reuseFailAlloc_1777_;
goto v_reusejp_1772_;
}
v_reusejp_1772_:
{
lean_object* v___x_1775_; 
if (v_isShared_1710_ == 0)
{
lean_ctor_set(v___x_1709_, 4, v_r_1705_);
lean_ctor_set(v___x_1709_, 3, v___x_1773_);
lean_ctor_set(v___x_1709_, 2, v_v_1703_);
lean_ctor_set(v___x_1709_, 1, v_k_1702_);
lean_ctor_set(v___x_1709_, 0, v___x_1770_);
v___x_1775_ = v___x_1709_;
goto v_reusejp_1774_;
}
else
{
lean_object* v_reuseFailAlloc_1776_; 
v_reuseFailAlloc_1776_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1776_, 0, v___x_1770_);
lean_ctor_set(v_reuseFailAlloc_1776_, 1, v_k_1702_);
lean_ctor_set(v_reuseFailAlloc_1776_, 2, v_v_1703_);
lean_ctor_set(v_reuseFailAlloc_1776_, 3, v___x_1773_);
lean_ctor_set(v_reuseFailAlloc_1776_, 4, v_r_1705_);
v___x_1775_ = v_reuseFailAlloc_1776_;
goto v_reusejp_1774_;
}
v_reusejp_1774_:
{
return v___x_1775_;
}
}
}
}
}
}
else
{
lean_object* v___x_1785_; uint8_t v_isShared_1786_; uint8_t v_isSharedCheck_1837_; 
lean_inc(v_r_1705_);
lean_inc(v_v_1703_);
lean_inc(v_k_1702_);
lean_inc(v_size_1701_);
v_isSharedCheck_1837_ = !lean_is_exclusive(v_r_1517_);
if (v_isSharedCheck_1837_ == 0)
{
lean_object* v_unused_1838_; lean_object* v_unused_1839_; lean_object* v_unused_1840_; lean_object* v_unused_1841_; lean_object* v_unused_1842_; 
v_unused_1838_ = lean_ctor_get(v_r_1517_, 4);
lean_dec(v_unused_1838_);
v_unused_1839_ = lean_ctor_get(v_r_1517_, 3);
lean_dec(v_unused_1839_);
v_unused_1840_ = lean_ctor_get(v_r_1517_, 2);
lean_dec(v_unused_1840_);
v_unused_1841_ = lean_ctor_get(v_r_1517_, 1);
lean_dec(v_unused_1841_);
v_unused_1842_ = lean_ctor_get(v_r_1517_, 0);
lean_dec(v_unused_1842_);
v___x_1785_ = v_r_1517_;
v_isShared_1786_ = v_isSharedCheck_1837_;
goto v_resetjp_1784_;
}
else
{
lean_dec(v_r_1517_);
v___x_1785_ = lean_box(0);
v_isShared_1786_ = v_isSharedCheck_1837_;
goto v_resetjp_1784_;
}
v_resetjp_1784_:
{
if (!lean_is_scalar(v_l_1704_))
{
if (!lean_is_scalar(v_r_1705_))
{
lean_object* v_k_1787_; lean_object* v_v_1788_; lean_object* v_size_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; lean_object* v___x_1793_; 
lean_inc(v_tree_1712_);
v_k_1787_ = lean_ctor_get(v___x_1711_, 0);
lean_inc(v_k_1787_);
v_v_1788_ = lean_ctor_get(v___x_1711_, 1);
lean_inc(v_v_1788_);
lean_dec_ref(v___x_1711_);
v_size_1789_ = lean_ctor_get(v_l_1704_, 0);
v___x_1790_ = lean_nat_add(v___x_1706_, v_size_1701_);
lean_dec(v_size_1701_);
v___x_1791_ = lean_nat_add(v___x_1706_, v_size_1789_);
if (v_isShared_1786_ == 0)
{
lean_ctor_set(v___x_1785_, 4, v_l_1704_);
lean_ctor_set(v___x_1785_, 3, v_tree_1712_);
lean_ctor_set(v___x_1785_, 2, v_v_1788_);
lean_ctor_set(v___x_1785_, 1, v_k_1787_);
lean_ctor_set(v___x_1785_, 0, v___x_1791_);
v___x_1793_ = v___x_1785_;
goto v_reusejp_1792_;
}
else
{
lean_object* v_reuseFailAlloc_1797_; 
v_reuseFailAlloc_1797_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1797_, 0, v___x_1791_);
lean_ctor_set(v_reuseFailAlloc_1797_, 1, v_k_1787_);
lean_ctor_set(v_reuseFailAlloc_1797_, 2, v_v_1788_);
lean_ctor_set(v_reuseFailAlloc_1797_, 3, v_tree_1712_);
lean_ctor_set(v_reuseFailAlloc_1797_, 4, v_l_1704_);
v___x_1793_ = v_reuseFailAlloc_1797_;
goto v_reusejp_1792_;
}
v_reusejp_1792_:
{
lean_object* v___x_1795_; 
if (v_isShared_1710_ == 0)
{
lean_ctor_set(v___x_1709_, 4, v_r_1705_);
lean_ctor_set(v___x_1709_, 3, v___x_1793_);
lean_ctor_set(v___x_1709_, 2, v_v_1703_);
lean_ctor_set(v___x_1709_, 1, v_k_1702_);
lean_ctor_set(v___x_1709_, 0, v___x_1790_);
v___x_1795_ = v___x_1709_;
goto v_reusejp_1794_;
}
else
{
lean_object* v_reuseFailAlloc_1796_; 
v_reuseFailAlloc_1796_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1796_, 0, v___x_1790_);
lean_ctor_set(v_reuseFailAlloc_1796_, 1, v_k_1702_);
lean_ctor_set(v_reuseFailAlloc_1796_, 2, v_v_1703_);
lean_ctor_set(v_reuseFailAlloc_1796_, 3, v___x_1793_);
lean_ctor_set(v_reuseFailAlloc_1796_, 4, v_r_1705_);
v___x_1795_ = v_reuseFailAlloc_1796_;
goto v_reusejp_1794_;
}
v_reusejp_1794_:
{
return v___x_1795_;
}
}
}
else
{
lean_object* v_k_1798_; lean_object* v_v_1799_; lean_object* v_k_1800_; lean_object* v_v_1801_; lean_object* v___x_1803_; uint8_t v_isShared_1804_; uint8_t v_isSharedCheck_1815_; 
lean_dec(v_size_1701_);
v_k_1798_ = lean_ctor_get(v___x_1711_, 0);
lean_inc(v_k_1798_);
v_v_1799_ = lean_ctor_get(v___x_1711_, 1);
lean_inc(v_v_1799_);
lean_dec_ref(v___x_1711_);
v_k_1800_ = lean_ctor_get(v_l_1704_, 1);
v_v_1801_ = lean_ctor_get(v_l_1704_, 2);
v_isSharedCheck_1815_ = !lean_is_exclusive(v_l_1704_);
if (v_isSharedCheck_1815_ == 0)
{
lean_object* v_unused_1816_; lean_object* v_unused_1817_; lean_object* v_unused_1818_; 
v_unused_1816_ = lean_ctor_get(v_l_1704_, 4);
lean_dec(v_unused_1816_);
v_unused_1817_ = lean_ctor_get(v_l_1704_, 3);
lean_dec(v_unused_1817_);
v_unused_1818_ = lean_ctor_get(v_l_1704_, 0);
lean_dec(v_unused_1818_);
v___x_1803_ = v_l_1704_;
v_isShared_1804_ = v_isSharedCheck_1815_;
goto v_resetjp_1802_;
}
else
{
lean_inc(v_v_1801_);
lean_inc(v_k_1800_);
lean_dec(v_l_1704_);
v___x_1803_ = lean_box(0);
v_isShared_1804_ = v_isSharedCheck_1815_;
goto v_resetjp_1802_;
}
v_resetjp_1802_:
{
lean_object* v___x_1805_; lean_object* v___x_1807_; 
v___x_1805_ = lean_unsigned_to_nat(3u);
if (v_isShared_1804_ == 0)
{
lean_ctor_set(v___x_1803_, 4, v_r_1705_);
lean_ctor_set(v___x_1803_, 3, v_r_1705_);
lean_ctor_set(v___x_1803_, 2, v_v_1799_);
lean_ctor_set(v___x_1803_, 1, v_k_1798_);
lean_ctor_set(v___x_1803_, 0, v___x_1706_);
v___x_1807_ = v___x_1803_;
goto v_reusejp_1806_;
}
else
{
lean_object* v_reuseFailAlloc_1814_; 
v_reuseFailAlloc_1814_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1814_, 0, v___x_1706_);
lean_ctor_set(v_reuseFailAlloc_1814_, 1, v_k_1798_);
lean_ctor_set(v_reuseFailAlloc_1814_, 2, v_v_1799_);
lean_ctor_set(v_reuseFailAlloc_1814_, 3, v_r_1705_);
lean_ctor_set(v_reuseFailAlloc_1814_, 4, v_r_1705_);
v___x_1807_ = v_reuseFailAlloc_1814_;
goto v_reusejp_1806_;
}
v_reusejp_1806_:
{
lean_object* v___x_1809_; 
if (v_isShared_1786_ == 0)
{
lean_ctor_set(v___x_1785_, 3, v_r_1705_);
lean_ctor_set(v___x_1785_, 0, v___x_1706_);
v___x_1809_ = v___x_1785_;
goto v_reusejp_1808_;
}
else
{
lean_object* v_reuseFailAlloc_1813_; 
v_reuseFailAlloc_1813_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1813_, 0, v___x_1706_);
lean_ctor_set(v_reuseFailAlloc_1813_, 1, v_k_1702_);
lean_ctor_set(v_reuseFailAlloc_1813_, 2, v_v_1703_);
lean_ctor_set(v_reuseFailAlloc_1813_, 3, v_r_1705_);
lean_ctor_set(v_reuseFailAlloc_1813_, 4, v_r_1705_);
v___x_1809_ = v_reuseFailAlloc_1813_;
goto v_reusejp_1808_;
}
v_reusejp_1808_:
{
lean_object* v___x_1811_; 
if (v_isShared_1710_ == 0)
{
lean_ctor_set(v___x_1709_, 4, v___x_1809_);
lean_ctor_set(v___x_1709_, 3, v___x_1807_);
lean_ctor_set(v___x_1709_, 2, v_v_1801_);
lean_ctor_set(v___x_1709_, 1, v_k_1800_);
lean_ctor_set(v___x_1709_, 0, v___x_1805_);
v___x_1811_ = v___x_1709_;
goto v_reusejp_1810_;
}
else
{
lean_object* v_reuseFailAlloc_1812_; 
v_reuseFailAlloc_1812_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1812_, 0, v___x_1805_);
lean_ctor_set(v_reuseFailAlloc_1812_, 1, v_k_1800_);
lean_ctor_set(v_reuseFailAlloc_1812_, 2, v_v_1801_);
lean_ctor_set(v_reuseFailAlloc_1812_, 3, v___x_1807_);
lean_ctor_set(v_reuseFailAlloc_1812_, 4, v___x_1809_);
v___x_1811_ = v_reuseFailAlloc_1812_;
goto v_reusejp_1810_;
}
v_reusejp_1810_:
{
return v___x_1811_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_1705_))
{
lean_object* v_k_1819_; lean_object* v_v_1820_; lean_object* v___x_1821_; lean_object* v___x_1823_; 
lean_dec(v_size_1701_);
v_k_1819_ = lean_ctor_get(v___x_1711_, 0);
lean_inc(v_k_1819_);
v_v_1820_ = lean_ctor_get(v___x_1711_, 1);
lean_inc(v_v_1820_);
lean_dec_ref(v___x_1711_);
v___x_1821_ = lean_unsigned_to_nat(3u);
if (v_isShared_1786_ == 0)
{
lean_ctor_set(v___x_1785_, 4, v_l_1704_);
lean_ctor_set(v___x_1785_, 2, v_v_1820_);
lean_ctor_set(v___x_1785_, 1, v_k_1819_);
lean_ctor_set(v___x_1785_, 0, v___x_1706_);
v___x_1823_ = v___x_1785_;
goto v_reusejp_1822_;
}
else
{
lean_object* v_reuseFailAlloc_1827_; 
v_reuseFailAlloc_1827_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1827_, 0, v___x_1706_);
lean_ctor_set(v_reuseFailAlloc_1827_, 1, v_k_1819_);
lean_ctor_set(v_reuseFailAlloc_1827_, 2, v_v_1820_);
lean_ctor_set(v_reuseFailAlloc_1827_, 3, v_l_1704_);
lean_ctor_set(v_reuseFailAlloc_1827_, 4, v_l_1704_);
v___x_1823_ = v_reuseFailAlloc_1827_;
goto v_reusejp_1822_;
}
v_reusejp_1822_:
{
lean_object* v___x_1825_; 
if (v_isShared_1710_ == 0)
{
lean_ctor_set(v___x_1709_, 4, v_r_1705_);
lean_ctor_set(v___x_1709_, 3, v___x_1823_);
lean_ctor_set(v___x_1709_, 2, v_v_1703_);
lean_ctor_set(v___x_1709_, 1, v_k_1702_);
lean_ctor_set(v___x_1709_, 0, v___x_1821_);
v___x_1825_ = v___x_1709_;
goto v_reusejp_1824_;
}
else
{
lean_object* v_reuseFailAlloc_1826_; 
v_reuseFailAlloc_1826_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1826_, 0, v___x_1821_);
lean_ctor_set(v_reuseFailAlloc_1826_, 1, v_k_1702_);
lean_ctor_set(v_reuseFailAlloc_1826_, 2, v_v_1703_);
lean_ctor_set(v_reuseFailAlloc_1826_, 3, v___x_1823_);
lean_ctor_set(v_reuseFailAlloc_1826_, 4, v_r_1705_);
v___x_1825_ = v_reuseFailAlloc_1826_;
goto v_reusejp_1824_;
}
v_reusejp_1824_:
{
return v___x_1825_;
}
}
}
else
{
lean_object* v_k_1828_; lean_object* v_v_1829_; lean_object* v___x_1831_; 
v_k_1828_ = lean_ctor_get(v___x_1711_, 0);
lean_inc(v_k_1828_);
v_v_1829_ = lean_ctor_get(v___x_1711_, 1);
lean_inc(v_v_1829_);
lean_dec_ref(v___x_1711_);
if (v_isShared_1786_ == 0)
{
lean_ctor_set(v___x_1785_, 3, v_r_1705_);
v___x_1831_ = v___x_1785_;
goto v_reusejp_1830_;
}
else
{
lean_object* v_reuseFailAlloc_1836_; 
v_reuseFailAlloc_1836_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1836_, 0, v_size_1701_);
lean_ctor_set(v_reuseFailAlloc_1836_, 1, v_k_1702_);
lean_ctor_set(v_reuseFailAlloc_1836_, 2, v_v_1703_);
lean_ctor_set(v_reuseFailAlloc_1836_, 3, v_r_1705_);
lean_ctor_set(v_reuseFailAlloc_1836_, 4, v_r_1705_);
v___x_1831_ = v_reuseFailAlloc_1836_;
goto v_reusejp_1830_;
}
v_reusejp_1830_:
{
lean_object* v___x_1832_; lean_object* v___x_1834_; 
v___x_1832_ = lean_unsigned_to_nat(2u);
if (v_isShared_1710_ == 0)
{
lean_ctor_set(v___x_1709_, 4, v___x_1831_);
lean_ctor_set(v___x_1709_, 3, v_r_1705_);
lean_ctor_set(v___x_1709_, 2, v_v_1829_);
lean_ctor_set(v___x_1709_, 1, v_k_1828_);
lean_ctor_set(v___x_1709_, 0, v___x_1832_);
v___x_1834_ = v___x_1709_;
goto v_reusejp_1833_;
}
else
{
lean_object* v_reuseFailAlloc_1835_; 
v_reuseFailAlloc_1835_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1835_, 0, v___x_1832_);
lean_ctor_set(v_reuseFailAlloc_1835_, 1, v_k_1828_);
lean_ctor_set(v_reuseFailAlloc_1835_, 2, v_v_1829_);
lean_ctor_set(v_reuseFailAlloc_1835_, 3, v_r_1705_);
lean_ctor_set(v_reuseFailAlloc_1835_, 4, v___x_1831_);
v___x_1834_ = v_reuseFailAlloc_1835_;
goto v_reusejp_1833_;
}
v_reusejp_1833_:
{
return v___x_1834_;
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
lean_object* v___x_1850_; uint8_t v_isShared_1851_; uint8_t v_isSharedCheck_2001_; 
lean_inc(v_r_1705_);
lean_inc(v_v_1703_);
lean_inc(v_k_1702_);
v_isSharedCheck_2001_ = !lean_is_exclusive(v_r_1517_);
if (v_isSharedCheck_2001_ == 0)
{
lean_object* v_unused_2002_; lean_object* v_unused_2003_; lean_object* v_unused_2004_; lean_object* v_unused_2005_; lean_object* v_unused_2006_; 
v_unused_2002_ = lean_ctor_get(v_r_1517_, 4);
lean_dec(v_unused_2002_);
v_unused_2003_ = lean_ctor_get(v_r_1517_, 3);
lean_dec(v_unused_2003_);
v_unused_2004_ = lean_ctor_get(v_r_1517_, 2);
lean_dec(v_unused_2004_);
v_unused_2005_ = lean_ctor_get(v_r_1517_, 1);
lean_dec(v_unused_2005_);
v_unused_2006_ = lean_ctor_get(v_r_1517_, 0);
lean_dec(v_unused_2006_);
v___x_1850_ = v_r_1517_;
v_isShared_1851_ = v_isSharedCheck_2001_;
goto v_resetjp_1849_;
}
else
{
lean_dec(v_r_1517_);
v___x_1850_ = lean_box(0);
v_isShared_1851_ = v_isSharedCheck_2001_;
goto v_resetjp_1849_;
}
v_resetjp_1849_:
{
lean_object* v___x_1852_; lean_object* v_tree_1853_; 
v___x_1852_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_1702_, v_v_1703_, v_l_1704_, v_r_1705_);
v_tree_1853_ = lean_ctor_get(v___x_1852_, 2);
lean_inc(v_tree_1853_);
if (!lean_is_scalar(v_tree_1853_))
{
lean_object* v_k_1854_; lean_object* v_v_1855_; lean_object* v_size_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; uint8_t v___x_1859_; 
v_k_1854_ = lean_ctor_get(v___x_1852_, 0);
lean_inc(v_k_1854_);
v_v_1855_ = lean_ctor_get(v___x_1852_, 1);
lean_inc(v_v_1855_);
lean_dec_ref(v___x_1852_);
v_size_1856_ = lean_ctor_get(v_tree_1853_, 0);
v___x_1857_ = lean_unsigned_to_nat(3u);
v___x_1858_ = lean_nat_mul(v___x_1857_, v_size_1856_);
v___x_1859_ = lean_nat_dec_lt(v___x_1858_, v_size_1696_);
lean_dec(v___x_1858_);
if (v___x_1859_ == 0)
{
lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1863_; 
lean_dec(v_r_1700_);
v___x_1860_ = lean_nat_add(v___x_1706_, v_size_1696_);
v___x_1861_ = lean_nat_add(v___x_1860_, v_size_1856_);
lean_dec(v___x_1860_);
if (v_isShared_1851_ == 0)
{
lean_ctor_set(v___x_1850_, 4, v_tree_1853_);
lean_ctor_set(v___x_1850_, 3, v_l_1516_);
lean_ctor_set(v___x_1850_, 2, v_v_1855_);
lean_ctor_set(v___x_1850_, 1, v_k_1854_);
lean_ctor_set(v___x_1850_, 0, v___x_1861_);
v___x_1863_ = v___x_1850_;
goto v_reusejp_1862_;
}
else
{
lean_object* v_reuseFailAlloc_1864_; 
v_reuseFailAlloc_1864_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1864_, 0, v___x_1861_);
lean_ctor_set(v_reuseFailAlloc_1864_, 1, v_k_1854_);
lean_ctor_set(v_reuseFailAlloc_1864_, 2, v_v_1855_);
lean_ctor_set(v_reuseFailAlloc_1864_, 3, v_l_1516_);
lean_ctor_set(v_reuseFailAlloc_1864_, 4, v_tree_1853_);
v___x_1863_ = v_reuseFailAlloc_1864_;
goto v_reusejp_1862_;
}
v_reusejp_1862_:
{
return v___x_1863_;
}
}
else
{
lean_object* v___x_1866_; uint8_t v_isShared_1867_; uint8_t v_isSharedCheck_1930_; 
lean_inc(v_l_1699_);
lean_inc(v_v_1698_);
lean_inc(v_k_1697_);
lean_inc(v_size_1696_);
v_isSharedCheck_1930_ = !lean_is_exclusive(v_l_1516_);
if (v_isSharedCheck_1930_ == 0)
{
lean_object* v_unused_1931_; lean_object* v_unused_1932_; lean_object* v_unused_1933_; lean_object* v_unused_1934_; lean_object* v_unused_1935_; 
v_unused_1931_ = lean_ctor_get(v_l_1516_, 4);
lean_dec(v_unused_1931_);
v_unused_1932_ = lean_ctor_get(v_l_1516_, 3);
lean_dec(v_unused_1932_);
v_unused_1933_ = lean_ctor_get(v_l_1516_, 2);
lean_dec(v_unused_1933_);
v_unused_1934_ = lean_ctor_get(v_l_1516_, 1);
lean_dec(v_unused_1934_);
v_unused_1935_ = lean_ctor_get(v_l_1516_, 0);
lean_dec(v_unused_1935_);
v___x_1866_ = v_l_1516_;
v_isShared_1867_ = v_isSharedCheck_1930_;
goto v_resetjp_1865_;
}
else
{
lean_dec(v_l_1516_);
v___x_1866_ = lean_box(0);
v_isShared_1867_ = v_isSharedCheck_1930_;
goto v_resetjp_1865_;
}
v_resetjp_1865_:
{
lean_object* v_size_1868_; lean_object* v_size_1869_; lean_object* v_k_1870_; lean_object* v_v_1871_; lean_object* v_l_1872_; lean_object* v_r_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; uint8_t v___x_1876_; 
v_size_1868_ = lean_ctor_get(v_l_1699_, 0);
v_size_1869_ = lean_ctor_get(v_r_1700_, 0);
v_k_1870_ = lean_ctor_get(v_r_1700_, 1);
v_v_1871_ = lean_ctor_get(v_r_1700_, 2);
v_l_1872_ = lean_ctor_get(v_r_1700_, 3);
v_r_1873_ = lean_ctor_get(v_r_1700_, 4);
v___x_1874_ = lean_unsigned_to_nat(2u);
v___x_1875_ = lean_nat_mul(v___x_1874_, v_size_1868_);
v___x_1876_ = lean_nat_dec_lt(v_size_1869_, v___x_1875_);
lean_dec(v___x_1875_);
if (v___x_1876_ == 0)
{
lean_object* v___x_1878_; uint8_t v_isShared_1879_; uint8_t v_isSharedCheck_1914_; 
lean_inc(v_r_1873_);
lean_inc(v_l_1872_);
lean_inc(v_v_1871_);
lean_inc(v_k_1870_);
lean_del_object(v___x_1866_);
v_isSharedCheck_1914_ = !lean_is_exclusive(v_r_1700_);
if (v_isSharedCheck_1914_ == 0)
{
lean_object* v_unused_1915_; lean_object* v_unused_1916_; lean_object* v_unused_1917_; lean_object* v_unused_1918_; lean_object* v_unused_1919_; 
v_unused_1915_ = lean_ctor_get(v_r_1700_, 4);
lean_dec(v_unused_1915_);
v_unused_1916_ = lean_ctor_get(v_r_1700_, 3);
lean_dec(v_unused_1916_);
v_unused_1917_ = lean_ctor_get(v_r_1700_, 2);
lean_dec(v_unused_1917_);
v_unused_1918_ = lean_ctor_get(v_r_1700_, 1);
lean_dec(v_unused_1918_);
v_unused_1919_ = lean_ctor_get(v_r_1700_, 0);
lean_dec(v_unused_1919_);
v___x_1878_ = v_r_1700_;
v_isShared_1879_ = v_isSharedCheck_1914_;
goto v_resetjp_1877_;
}
else
{
lean_dec(v_r_1700_);
v___x_1878_ = lean_box(0);
v_isShared_1879_ = v_isSharedCheck_1914_;
goto v_resetjp_1877_;
}
v_resetjp_1877_:
{
lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___y_1883_; lean_object* v___y_1884_; lean_object* v___y_1885_; lean_object* v___x_1902_; lean_object* v___y_1904_; 
v___x_1880_ = lean_nat_add(v___x_1706_, v_size_1696_);
lean_dec(v_size_1696_);
v___x_1881_ = lean_nat_add(v___x_1880_, v_size_1856_);
lean_dec(v___x_1880_);
v___x_1902_ = lean_nat_add(v___x_1706_, v_size_1868_);
if (!lean_is_scalar(v_l_1872_))
{
lean_object* v_size_1912_; 
v_size_1912_ = lean_ctor_get(v_l_1872_, 0);
lean_inc(v_size_1912_);
v___y_1904_ = v_size_1912_;
goto v___jp_1903_;
}
else
{
lean_object* v___x_1913_; 
v___x_1913_ = lean_unsigned_to_nat(0u);
v___y_1904_ = v___x_1913_;
goto v___jp_1903_;
}
v___jp_1882_:
{
lean_object* v___x_1886_; lean_object* v___x_1888_; 
v___x_1886_ = lean_nat_add(v___y_1883_, v___y_1885_);
lean_dec(v___y_1885_);
lean_dec(v___y_1883_);
lean_inc_ref(v_tree_1853_);
if (v_isShared_1879_ == 0)
{
lean_ctor_set(v___x_1878_, 4, v_tree_1853_);
lean_ctor_set(v___x_1878_, 3, v_r_1873_);
lean_ctor_set(v___x_1878_, 2, v_v_1855_);
lean_ctor_set(v___x_1878_, 1, v_k_1854_);
lean_ctor_set(v___x_1878_, 0, v___x_1886_);
v___x_1888_ = v___x_1878_;
goto v_reusejp_1887_;
}
else
{
lean_object* v_reuseFailAlloc_1901_; 
v_reuseFailAlloc_1901_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1901_, 0, v___x_1886_);
lean_ctor_set(v_reuseFailAlloc_1901_, 1, v_k_1854_);
lean_ctor_set(v_reuseFailAlloc_1901_, 2, v_v_1855_);
lean_ctor_set(v_reuseFailAlloc_1901_, 3, v_r_1873_);
lean_ctor_set(v_reuseFailAlloc_1901_, 4, v_tree_1853_);
v___x_1888_ = v_reuseFailAlloc_1901_;
goto v_reusejp_1887_;
}
v_reusejp_1887_:
{
lean_object* v___x_1890_; uint8_t v_isShared_1891_; uint8_t v_isSharedCheck_1895_; 
v_isSharedCheck_1895_ = !lean_is_exclusive(v_tree_1853_);
if (v_isSharedCheck_1895_ == 0)
{
lean_object* v_unused_1896_; lean_object* v_unused_1897_; lean_object* v_unused_1898_; lean_object* v_unused_1899_; lean_object* v_unused_1900_; 
v_unused_1896_ = lean_ctor_get(v_tree_1853_, 4);
lean_dec(v_unused_1896_);
v_unused_1897_ = lean_ctor_get(v_tree_1853_, 3);
lean_dec(v_unused_1897_);
v_unused_1898_ = lean_ctor_get(v_tree_1853_, 2);
lean_dec(v_unused_1898_);
v_unused_1899_ = lean_ctor_get(v_tree_1853_, 1);
lean_dec(v_unused_1899_);
v_unused_1900_ = lean_ctor_get(v_tree_1853_, 0);
lean_dec(v_unused_1900_);
v___x_1890_ = v_tree_1853_;
v_isShared_1891_ = v_isSharedCheck_1895_;
goto v_resetjp_1889_;
}
else
{
lean_dec(v_tree_1853_);
v___x_1890_ = lean_box(0);
v_isShared_1891_ = v_isSharedCheck_1895_;
goto v_resetjp_1889_;
}
v_resetjp_1889_:
{
lean_object* v___x_1893_; 
if (v_isShared_1891_ == 0)
{
lean_ctor_set(v___x_1890_, 4, v___x_1888_);
lean_ctor_set(v___x_1890_, 3, v___y_1884_);
lean_ctor_set(v___x_1890_, 2, v_v_1871_);
lean_ctor_set(v___x_1890_, 1, v_k_1870_);
lean_ctor_set(v___x_1890_, 0, v___x_1881_);
v___x_1893_ = v___x_1890_;
goto v_reusejp_1892_;
}
else
{
lean_object* v_reuseFailAlloc_1894_; 
v_reuseFailAlloc_1894_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1894_, 0, v___x_1881_);
lean_ctor_set(v_reuseFailAlloc_1894_, 1, v_k_1870_);
lean_ctor_set(v_reuseFailAlloc_1894_, 2, v_v_1871_);
lean_ctor_set(v_reuseFailAlloc_1894_, 3, v___y_1884_);
lean_ctor_set(v_reuseFailAlloc_1894_, 4, v___x_1888_);
v___x_1893_ = v_reuseFailAlloc_1894_;
goto v_reusejp_1892_;
}
v_reusejp_1892_:
{
return v___x_1893_;
}
}
}
}
v___jp_1903_:
{
lean_object* v___x_1905_; lean_object* v___x_1907_; 
v___x_1905_ = lean_nat_add(v___x_1902_, v___y_1904_);
lean_dec(v___y_1904_);
lean_dec(v___x_1902_);
if (v_isShared_1851_ == 0)
{
lean_ctor_set(v___x_1850_, 4, v_l_1872_);
lean_ctor_set(v___x_1850_, 3, v_l_1699_);
lean_ctor_set(v___x_1850_, 2, v_v_1698_);
lean_ctor_set(v___x_1850_, 1, v_k_1697_);
lean_ctor_set(v___x_1850_, 0, v___x_1905_);
v___x_1907_ = v___x_1850_;
goto v_reusejp_1906_;
}
else
{
lean_object* v_reuseFailAlloc_1911_; 
v_reuseFailAlloc_1911_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1911_, 0, v___x_1905_);
lean_ctor_set(v_reuseFailAlloc_1911_, 1, v_k_1697_);
lean_ctor_set(v_reuseFailAlloc_1911_, 2, v_v_1698_);
lean_ctor_set(v_reuseFailAlloc_1911_, 3, v_l_1699_);
lean_ctor_set(v_reuseFailAlloc_1911_, 4, v_l_1872_);
v___x_1907_ = v_reuseFailAlloc_1911_;
goto v_reusejp_1906_;
}
v_reusejp_1906_:
{
lean_object* v___x_1908_; 
v___x_1908_ = lean_nat_add(v___x_1706_, v_size_1856_);
if (!lean_is_scalar(v_r_1873_))
{
lean_object* v_size_1909_; 
v_size_1909_ = lean_ctor_get(v_r_1873_, 0);
lean_inc(v_size_1909_);
v___y_1883_ = v___x_1908_;
v___y_1884_ = v___x_1907_;
v___y_1885_ = v_size_1909_;
goto v___jp_1882_;
}
else
{
lean_object* v___x_1910_; 
v___x_1910_ = lean_unsigned_to_nat(0u);
v___y_1883_ = v___x_1908_;
v___y_1884_ = v___x_1907_;
v___y_1885_ = v___x_1910_;
goto v___jp_1882_;
}
}
}
}
}
else
{
lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1925_; 
v___x_1920_ = lean_nat_add(v___x_1706_, v_size_1696_);
lean_dec(v_size_1696_);
v___x_1921_ = lean_nat_add(v___x_1920_, v_size_1856_);
lean_dec(v___x_1920_);
v___x_1922_ = lean_nat_add(v___x_1706_, v_size_1856_);
v___x_1923_ = lean_nat_add(v___x_1922_, v_size_1869_);
lean_dec(v___x_1922_);
if (v_isShared_1851_ == 0)
{
lean_ctor_set(v___x_1850_, 4, v_tree_1853_);
lean_ctor_set(v___x_1850_, 3, v_r_1700_);
lean_ctor_set(v___x_1850_, 2, v_v_1855_);
lean_ctor_set(v___x_1850_, 1, v_k_1854_);
lean_ctor_set(v___x_1850_, 0, v___x_1923_);
v___x_1925_ = v___x_1850_;
goto v_reusejp_1924_;
}
else
{
lean_object* v_reuseFailAlloc_1929_; 
v_reuseFailAlloc_1929_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1929_, 0, v___x_1923_);
lean_ctor_set(v_reuseFailAlloc_1929_, 1, v_k_1854_);
lean_ctor_set(v_reuseFailAlloc_1929_, 2, v_v_1855_);
lean_ctor_set(v_reuseFailAlloc_1929_, 3, v_r_1700_);
lean_ctor_set(v_reuseFailAlloc_1929_, 4, v_tree_1853_);
v___x_1925_ = v_reuseFailAlloc_1929_;
goto v_reusejp_1924_;
}
v_reusejp_1924_:
{
lean_object* v___x_1927_; 
if (v_isShared_1867_ == 0)
{
lean_ctor_set(v___x_1866_, 4, v___x_1925_);
lean_ctor_set(v___x_1866_, 0, v___x_1921_);
v___x_1927_ = v___x_1866_;
goto v_reusejp_1926_;
}
else
{
lean_object* v_reuseFailAlloc_1928_; 
v_reuseFailAlloc_1928_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1928_, 0, v___x_1921_);
lean_ctor_set(v_reuseFailAlloc_1928_, 1, v_k_1697_);
lean_ctor_set(v_reuseFailAlloc_1928_, 2, v_v_1698_);
lean_ctor_set(v_reuseFailAlloc_1928_, 3, v_l_1699_);
lean_ctor_set(v_reuseFailAlloc_1928_, 4, v___x_1925_);
v___x_1927_ = v_reuseFailAlloc_1928_;
goto v_reusejp_1926_;
}
v_reusejp_1926_:
{
return v___x_1927_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_l_1699_))
{
lean_object* v___x_1937_; uint8_t v_isShared_1938_; uint8_t v_isSharedCheck_1959_; 
lean_inc_ref(v_l_1699_);
lean_inc(v_v_1698_);
lean_inc(v_k_1697_);
lean_inc(v_size_1696_);
v_isSharedCheck_1959_ = !lean_is_exclusive(v_l_1516_);
if (v_isSharedCheck_1959_ == 0)
{
lean_object* v_unused_1960_; lean_object* v_unused_1961_; lean_object* v_unused_1962_; lean_object* v_unused_1963_; lean_object* v_unused_1964_; 
v_unused_1960_ = lean_ctor_get(v_l_1516_, 4);
lean_dec(v_unused_1960_);
v_unused_1961_ = lean_ctor_get(v_l_1516_, 3);
lean_dec(v_unused_1961_);
v_unused_1962_ = lean_ctor_get(v_l_1516_, 2);
lean_dec(v_unused_1962_);
v_unused_1963_ = lean_ctor_get(v_l_1516_, 1);
lean_dec(v_unused_1963_);
v_unused_1964_ = lean_ctor_get(v_l_1516_, 0);
lean_dec(v_unused_1964_);
v___x_1937_ = v_l_1516_;
v_isShared_1938_ = v_isSharedCheck_1959_;
goto v_resetjp_1936_;
}
else
{
lean_dec(v_l_1516_);
v___x_1937_ = lean_box(0);
v_isShared_1938_ = v_isSharedCheck_1959_;
goto v_resetjp_1936_;
}
v_resetjp_1936_:
{
if (!lean_is_scalar(v_r_1700_))
{
lean_object* v_k_1939_; lean_object* v_v_1940_; lean_object* v_size_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1945_; 
v_k_1939_ = lean_ctor_get(v___x_1852_, 0);
lean_inc(v_k_1939_);
v_v_1940_ = lean_ctor_get(v___x_1852_, 1);
lean_inc(v_v_1940_);
lean_dec_ref(v___x_1852_);
v_size_1941_ = lean_ctor_get(v_r_1700_, 0);
v___x_1942_ = lean_nat_add(v___x_1706_, v_size_1696_);
lean_dec(v_size_1696_);
v___x_1943_ = lean_nat_add(v___x_1706_, v_size_1941_);
if (v_isShared_1851_ == 0)
{
lean_ctor_set(v___x_1850_, 4, v_tree_1853_);
lean_ctor_set(v___x_1850_, 3, v_r_1700_);
lean_ctor_set(v___x_1850_, 2, v_v_1940_);
lean_ctor_set(v___x_1850_, 1, v_k_1939_);
lean_ctor_set(v___x_1850_, 0, v___x_1943_);
v___x_1945_ = v___x_1850_;
goto v_reusejp_1944_;
}
else
{
lean_object* v_reuseFailAlloc_1949_; 
v_reuseFailAlloc_1949_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1949_, 0, v___x_1943_);
lean_ctor_set(v_reuseFailAlloc_1949_, 1, v_k_1939_);
lean_ctor_set(v_reuseFailAlloc_1949_, 2, v_v_1940_);
lean_ctor_set(v_reuseFailAlloc_1949_, 3, v_r_1700_);
lean_ctor_set(v_reuseFailAlloc_1949_, 4, v_tree_1853_);
v___x_1945_ = v_reuseFailAlloc_1949_;
goto v_reusejp_1944_;
}
v_reusejp_1944_:
{
lean_object* v___x_1947_; 
if (v_isShared_1938_ == 0)
{
lean_ctor_set(v___x_1937_, 4, v___x_1945_);
lean_ctor_set(v___x_1937_, 0, v___x_1942_);
v___x_1947_ = v___x_1937_;
goto v_reusejp_1946_;
}
else
{
lean_object* v_reuseFailAlloc_1948_; 
v_reuseFailAlloc_1948_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1948_, 0, v___x_1942_);
lean_ctor_set(v_reuseFailAlloc_1948_, 1, v_k_1697_);
lean_ctor_set(v_reuseFailAlloc_1948_, 2, v_v_1698_);
lean_ctor_set(v_reuseFailAlloc_1948_, 3, v_l_1699_);
lean_ctor_set(v_reuseFailAlloc_1948_, 4, v___x_1945_);
v___x_1947_ = v_reuseFailAlloc_1948_;
goto v_reusejp_1946_;
}
v_reusejp_1946_:
{
return v___x_1947_;
}
}
}
else
{
lean_object* v_k_1950_; lean_object* v_v_1951_; lean_object* v___x_1952_; lean_object* v___x_1954_; 
lean_dec(v_size_1696_);
v_k_1950_ = lean_ctor_get(v___x_1852_, 0);
lean_inc(v_k_1950_);
v_v_1951_ = lean_ctor_get(v___x_1852_, 1);
lean_inc(v_v_1951_);
lean_dec_ref(v___x_1852_);
v___x_1952_ = lean_unsigned_to_nat(3u);
if (v_isShared_1851_ == 0)
{
lean_ctor_set(v___x_1850_, 4, v_r_1700_);
lean_ctor_set(v___x_1850_, 3, v_r_1700_);
lean_ctor_set(v___x_1850_, 2, v_v_1951_);
lean_ctor_set(v___x_1850_, 1, v_k_1950_);
lean_ctor_set(v___x_1850_, 0, v___x_1706_);
v___x_1954_ = v___x_1850_;
goto v_reusejp_1953_;
}
else
{
lean_object* v_reuseFailAlloc_1958_; 
v_reuseFailAlloc_1958_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1958_, 0, v___x_1706_);
lean_ctor_set(v_reuseFailAlloc_1958_, 1, v_k_1950_);
lean_ctor_set(v_reuseFailAlloc_1958_, 2, v_v_1951_);
lean_ctor_set(v_reuseFailAlloc_1958_, 3, v_r_1700_);
lean_ctor_set(v_reuseFailAlloc_1958_, 4, v_r_1700_);
v___x_1954_ = v_reuseFailAlloc_1958_;
goto v_reusejp_1953_;
}
v_reusejp_1953_:
{
lean_object* v___x_1956_; 
if (v_isShared_1938_ == 0)
{
lean_ctor_set(v___x_1937_, 4, v___x_1954_);
lean_ctor_set(v___x_1937_, 0, v___x_1952_);
v___x_1956_ = v___x_1937_;
goto v_reusejp_1955_;
}
else
{
lean_object* v_reuseFailAlloc_1957_; 
v_reuseFailAlloc_1957_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1957_, 0, v___x_1952_);
lean_ctor_set(v_reuseFailAlloc_1957_, 1, v_k_1697_);
lean_ctor_set(v_reuseFailAlloc_1957_, 2, v_v_1698_);
lean_ctor_set(v_reuseFailAlloc_1957_, 3, v_l_1699_);
lean_ctor_set(v_reuseFailAlloc_1957_, 4, v___x_1954_);
v___x_1956_ = v_reuseFailAlloc_1957_;
goto v_reusejp_1955_;
}
v_reusejp_1955_:
{
return v___x_1956_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_1700_))
{
lean_object* v___x_1966_; uint8_t v_isShared_1967_; uint8_t v_isSharedCheck_1989_; 
lean_inc(v_l_1699_);
lean_inc(v_v_1698_);
lean_inc(v_k_1697_);
v_isSharedCheck_1989_ = !lean_is_exclusive(v_l_1516_);
if (v_isSharedCheck_1989_ == 0)
{
lean_object* v_unused_1990_; lean_object* v_unused_1991_; lean_object* v_unused_1992_; lean_object* v_unused_1993_; lean_object* v_unused_1994_; 
v_unused_1990_ = lean_ctor_get(v_l_1516_, 4);
lean_dec(v_unused_1990_);
v_unused_1991_ = lean_ctor_get(v_l_1516_, 3);
lean_dec(v_unused_1991_);
v_unused_1992_ = lean_ctor_get(v_l_1516_, 2);
lean_dec(v_unused_1992_);
v_unused_1993_ = lean_ctor_get(v_l_1516_, 1);
lean_dec(v_unused_1993_);
v_unused_1994_ = lean_ctor_get(v_l_1516_, 0);
lean_dec(v_unused_1994_);
v___x_1966_ = v_l_1516_;
v_isShared_1967_ = v_isSharedCheck_1989_;
goto v_resetjp_1965_;
}
else
{
lean_dec(v_l_1516_);
v___x_1966_ = lean_box(0);
v_isShared_1967_ = v_isSharedCheck_1989_;
goto v_resetjp_1965_;
}
v_resetjp_1965_:
{
lean_object* v_k_1968_; lean_object* v_v_1969_; lean_object* v_k_1970_; lean_object* v_v_1971_; lean_object* v___x_1973_; uint8_t v_isShared_1974_; uint8_t v_isSharedCheck_1985_; 
v_k_1968_ = lean_ctor_get(v___x_1852_, 0);
lean_inc(v_k_1968_);
v_v_1969_ = lean_ctor_get(v___x_1852_, 1);
lean_inc(v_v_1969_);
lean_dec_ref(v___x_1852_);
v_k_1970_ = lean_ctor_get(v_r_1700_, 1);
v_v_1971_ = lean_ctor_get(v_r_1700_, 2);
v_isSharedCheck_1985_ = !lean_is_exclusive(v_r_1700_);
if (v_isSharedCheck_1985_ == 0)
{
lean_object* v_unused_1986_; lean_object* v_unused_1987_; lean_object* v_unused_1988_; 
v_unused_1986_ = lean_ctor_get(v_r_1700_, 4);
lean_dec(v_unused_1986_);
v_unused_1987_ = lean_ctor_get(v_r_1700_, 3);
lean_dec(v_unused_1987_);
v_unused_1988_ = lean_ctor_get(v_r_1700_, 0);
lean_dec(v_unused_1988_);
v___x_1973_ = v_r_1700_;
v_isShared_1974_ = v_isSharedCheck_1985_;
goto v_resetjp_1972_;
}
else
{
lean_inc(v_v_1971_);
lean_inc(v_k_1970_);
lean_dec(v_r_1700_);
v___x_1973_ = lean_box(0);
v_isShared_1974_ = v_isSharedCheck_1985_;
goto v_resetjp_1972_;
}
v_resetjp_1972_:
{
lean_object* v___x_1975_; lean_object* v___x_1977_; 
v___x_1975_ = lean_unsigned_to_nat(3u);
if (v_isShared_1974_ == 0)
{
lean_ctor_set(v___x_1973_, 4, v_l_1699_);
lean_ctor_set(v___x_1973_, 3, v_l_1699_);
lean_ctor_set(v___x_1973_, 2, v_v_1698_);
lean_ctor_set(v___x_1973_, 1, v_k_1697_);
lean_ctor_set(v___x_1973_, 0, v___x_1706_);
v___x_1977_ = v___x_1973_;
goto v_reusejp_1976_;
}
else
{
lean_object* v_reuseFailAlloc_1984_; 
v_reuseFailAlloc_1984_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1984_, 0, v___x_1706_);
lean_ctor_set(v_reuseFailAlloc_1984_, 1, v_k_1697_);
lean_ctor_set(v_reuseFailAlloc_1984_, 2, v_v_1698_);
lean_ctor_set(v_reuseFailAlloc_1984_, 3, v_l_1699_);
lean_ctor_set(v_reuseFailAlloc_1984_, 4, v_l_1699_);
v___x_1977_ = v_reuseFailAlloc_1984_;
goto v_reusejp_1976_;
}
v_reusejp_1976_:
{
lean_object* v___x_1979_; 
if (v_isShared_1851_ == 0)
{
lean_ctor_set(v___x_1850_, 4, v_l_1699_);
lean_ctor_set(v___x_1850_, 3, v_l_1699_);
lean_ctor_set(v___x_1850_, 2, v_v_1969_);
lean_ctor_set(v___x_1850_, 1, v_k_1968_);
lean_ctor_set(v___x_1850_, 0, v___x_1706_);
v___x_1979_ = v___x_1850_;
goto v_reusejp_1978_;
}
else
{
lean_object* v_reuseFailAlloc_1983_; 
v_reuseFailAlloc_1983_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1983_, 0, v___x_1706_);
lean_ctor_set(v_reuseFailAlloc_1983_, 1, v_k_1968_);
lean_ctor_set(v_reuseFailAlloc_1983_, 2, v_v_1969_);
lean_ctor_set(v_reuseFailAlloc_1983_, 3, v_l_1699_);
lean_ctor_set(v_reuseFailAlloc_1983_, 4, v_l_1699_);
v___x_1979_ = v_reuseFailAlloc_1983_;
goto v_reusejp_1978_;
}
v_reusejp_1978_:
{
lean_object* v___x_1981_; 
if (v_isShared_1967_ == 0)
{
lean_ctor_set(v___x_1966_, 4, v___x_1979_);
lean_ctor_set(v___x_1966_, 3, v___x_1977_);
lean_ctor_set(v___x_1966_, 2, v_v_1971_);
lean_ctor_set(v___x_1966_, 1, v_k_1970_);
lean_ctor_set(v___x_1966_, 0, v___x_1975_);
v___x_1981_ = v___x_1966_;
goto v_reusejp_1980_;
}
else
{
lean_object* v_reuseFailAlloc_1982_; 
v_reuseFailAlloc_1982_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1982_, 0, v___x_1975_);
lean_ctor_set(v_reuseFailAlloc_1982_, 1, v_k_1970_);
lean_ctor_set(v_reuseFailAlloc_1982_, 2, v_v_1971_);
lean_ctor_set(v_reuseFailAlloc_1982_, 3, v___x_1977_);
lean_ctor_set(v_reuseFailAlloc_1982_, 4, v___x_1979_);
v___x_1981_ = v_reuseFailAlloc_1982_;
goto v_reusejp_1980_;
}
v_reusejp_1980_:
{
return v___x_1981_;
}
}
}
}
}
}
else
{
lean_object* v_k_1995_; lean_object* v_v_1996_; lean_object* v___x_1997_; lean_object* v___x_1999_; 
v_k_1995_ = lean_ctor_get(v___x_1852_, 0);
lean_inc(v_k_1995_);
v_v_1996_ = lean_ctor_get(v___x_1852_, 1);
lean_inc(v_v_1996_);
lean_dec_ref(v___x_1852_);
v___x_1997_ = lean_unsigned_to_nat(2u);
if (v_isShared_1851_ == 0)
{
lean_ctor_set(v___x_1850_, 4, v_r_1700_);
lean_ctor_set(v___x_1850_, 3, v_l_1516_);
lean_ctor_set(v___x_1850_, 2, v_v_1996_);
lean_ctor_set(v___x_1850_, 1, v_k_1995_);
lean_ctor_set(v___x_1850_, 0, v___x_1997_);
v___x_1999_ = v___x_1850_;
goto v_reusejp_1998_;
}
else
{
lean_object* v_reuseFailAlloc_2000_; 
v_reuseFailAlloc_2000_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2000_, 0, v___x_1997_);
lean_ctor_set(v_reuseFailAlloc_2000_, 1, v_k_1995_);
lean_ctor_set(v_reuseFailAlloc_2000_, 2, v_v_1996_);
lean_ctor_set(v_reuseFailAlloc_2000_, 3, v_l_1516_);
lean_ctor_set(v_reuseFailAlloc_2000_, 4, v_r_1700_);
v___x_1999_ = v_reuseFailAlloc_2000_;
goto v_reusejp_1998_;
}
v_reusejp_1998_:
{
return v___x_1999_;
}
}
}
}
}
}
}
else
{
return v_l_1516_;
}
}
else
{
return v_r_1517_;
}
}
default: 
{
lean_object* v_impl_2007_; lean_object* v___x_2008_; 
v_impl_2007_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg(v_k_1512_, v_r_1517_);
v___x_2008_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_2007_))
{
if (!lean_is_scalar(v_l_1516_))
{
lean_object* v_size_2009_; lean_object* v_size_2010_; lean_object* v_k_2011_; lean_object* v_v_2012_; lean_object* v_l_2013_; lean_object* v_r_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; uint8_t v___x_2017_; 
v_size_2009_ = lean_ctor_get(v_impl_2007_, 0);
v_size_2010_ = lean_ctor_get(v_l_1516_, 0);
v_k_2011_ = lean_ctor_get(v_l_1516_, 1);
v_v_2012_ = lean_ctor_get(v_l_1516_, 2);
v_l_2013_ = lean_ctor_get(v_l_1516_, 3);
v_r_2014_ = lean_ctor_get(v_l_1516_, 4);
lean_inc(v_r_2014_);
v___x_2015_ = lean_unsigned_to_nat(3u);
v___x_2016_ = lean_nat_mul(v___x_2015_, v_size_2009_);
v___x_2017_ = lean_nat_dec_lt(v___x_2016_, v_size_2010_);
lean_dec(v___x_2016_);
if (v___x_2017_ == 0)
{
lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2021_; 
lean_dec(v_r_2014_);
v___x_2018_ = lean_nat_add(v___x_2008_, v_size_2010_);
v___x_2019_ = lean_nat_add(v___x_2018_, v_size_2009_);
lean_dec(v___x_2018_);
if (v_isShared_1520_ == 0)
{
lean_ctor_set(v___x_1519_, 4, v_impl_2007_);
lean_ctor_set(v___x_1519_, 0, v___x_2019_);
v___x_2021_ = v___x_1519_;
goto v_reusejp_2020_;
}
else
{
lean_object* v_reuseFailAlloc_2022_; 
v_reuseFailAlloc_2022_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2022_, 0, v___x_2019_);
lean_ctor_set(v_reuseFailAlloc_2022_, 1, v_k_1514_);
lean_ctor_set(v_reuseFailAlloc_2022_, 2, v_v_1515_);
lean_ctor_set(v_reuseFailAlloc_2022_, 3, v_l_1516_);
lean_ctor_set(v_reuseFailAlloc_2022_, 4, v_impl_2007_);
v___x_2021_ = v_reuseFailAlloc_2022_;
goto v_reusejp_2020_;
}
v_reusejp_2020_:
{
return v___x_2021_;
}
}
else
{
lean_object* v___x_2024_; uint8_t v_isShared_2025_; uint8_t v_isSharedCheck_2088_; 
lean_inc(v_l_2013_);
lean_inc(v_v_2012_);
lean_inc(v_k_2011_);
lean_inc(v_size_2010_);
v_isSharedCheck_2088_ = !lean_is_exclusive(v_l_1516_);
if (v_isSharedCheck_2088_ == 0)
{
lean_object* v_unused_2089_; lean_object* v_unused_2090_; lean_object* v_unused_2091_; lean_object* v_unused_2092_; lean_object* v_unused_2093_; 
v_unused_2089_ = lean_ctor_get(v_l_1516_, 4);
lean_dec(v_unused_2089_);
v_unused_2090_ = lean_ctor_get(v_l_1516_, 3);
lean_dec(v_unused_2090_);
v_unused_2091_ = lean_ctor_get(v_l_1516_, 2);
lean_dec(v_unused_2091_);
v_unused_2092_ = lean_ctor_get(v_l_1516_, 1);
lean_dec(v_unused_2092_);
v_unused_2093_ = lean_ctor_get(v_l_1516_, 0);
lean_dec(v_unused_2093_);
v___x_2024_ = v_l_1516_;
v_isShared_2025_ = v_isSharedCheck_2088_;
goto v_resetjp_2023_;
}
else
{
lean_dec(v_l_1516_);
v___x_2024_ = lean_box(0);
v_isShared_2025_ = v_isSharedCheck_2088_;
goto v_resetjp_2023_;
}
v_resetjp_2023_:
{
lean_object* v_size_2026_; lean_object* v_size_2027_; lean_object* v_k_2028_; lean_object* v_v_2029_; lean_object* v_l_2030_; lean_object* v_r_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; uint8_t v___x_2034_; 
v_size_2026_ = lean_ctor_get(v_l_2013_, 0);
v_size_2027_ = lean_ctor_get(v_r_2014_, 0);
v_k_2028_ = lean_ctor_get(v_r_2014_, 1);
v_v_2029_ = lean_ctor_get(v_r_2014_, 2);
v_l_2030_ = lean_ctor_get(v_r_2014_, 3);
v_r_2031_ = lean_ctor_get(v_r_2014_, 4);
v___x_2032_ = lean_unsigned_to_nat(2u);
v___x_2033_ = lean_nat_mul(v___x_2032_, v_size_2026_);
v___x_2034_ = lean_nat_dec_lt(v_size_2027_, v___x_2033_);
lean_dec(v___x_2033_);
if (v___x_2034_ == 0)
{
lean_object* v___x_2036_; uint8_t v_isShared_2037_; uint8_t v_isSharedCheck_2063_; 
lean_inc(v_r_2031_);
lean_inc(v_l_2030_);
lean_inc(v_v_2029_);
lean_inc(v_k_2028_);
v_isSharedCheck_2063_ = !lean_is_exclusive(v_r_2014_);
if (v_isSharedCheck_2063_ == 0)
{
lean_object* v_unused_2064_; lean_object* v_unused_2065_; lean_object* v_unused_2066_; lean_object* v_unused_2067_; lean_object* v_unused_2068_; 
v_unused_2064_ = lean_ctor_get(v_r_2014_, 4);
lean_dec(v_unused_2064_);
v_unused_2065_ = lean_ctor_get(v_r_2014_, 3);
lean_dec(v_unused_2065_);
v_unused_2066_ = lean_ctor_get(v_r_2014_, 2);
lean_dec(v_unused_2066_);
v_unused_2067_ = lean_ctor_get(v_r_2014_, 1);
lean_dec(v_unused_2067_);
v_unused_2068_ = lean_ctor_get(v_r_2014_, 0);
lean_dec(v_unused_2068_);
v___x_2036_ = v_r_2014_;
v_isShared_2037_ = v_isSharedCheck_2063_;
goto v_resetjp_2035_;
}
else
{
lean_dec(v_r_2014_);
v___x_2036_ = lean_box(0);
v_isShared_2037_ = v_isSharedCheck_2063_;
goto v_resetjp_2035_;
}
v_resetjp_2035_:
{
lean_object* v___x_2038_; lean_object* v___x_2039_; lean_object* v___y_2041_; lean_object* v___y_2042_; lean_object* v___y_2043_; lean_object* v___x_2051_; lean_object* v___y_2053_; 
v___x_2038_ = lean_nat_add(v___x_2008_, v_size_2010_);
lean_dec(v_size_2010_);
v___x_2039_ = lean_nat_add(v___x_2038_, v_size_2009_);
lean_dec(v___x_2038_);
v___x_2051_ = lean_nat_add(v___x_2008_, v_size_2026_);
if (!lean_is_scalar(v_l_2030_))
{
lean_object* v_size_2061_; 
v_size_2061_ = lean_ctor_get(v_l_2030_, 0);
lean_inc(v_size_2061_);
v___y_2053_ = v_size_2061_;
goto v___jp_2052_;
}
else
{
lean_object* v___x_2062_; 
v___x_2062_ = lean_unsigned_to_nat(0u);
v___y_2053_ = v___x_2062_;
goto v___jp_2052_;
}
v___jp_2040_:
{
lean_object* v___x_2044_; lean_object* v___x_2046_; 
v___x_2044_ = lean_nat_add(v___y_2042_, v___y_2043_);
lean_dec(v___y_2043_);
lean_dec(v___y_2042_);
if (v_isShared_2037_ == 0)
{
lean_ctor_set(v___x_2036_, 4, v_impl_2007_);
lean_ctor_set(v___x_2036_, 3, v_r_2031_);
lean_ctor_set(v___x_2036_, 2, v_v_1515_);
lean_ctor_set(v___x_2036_, 1, v_k_1514_);
lean_ctor_set(v___x_2036_, 0, v___x_2044_);
v___x_2046_ = v___x_2036_;
goto v_reusejp_2045_;
}
else
{
lean_object* v_reuseFailAlloc_2050_; 
v_reuseFailAlloc_2050_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2050_, 0, v___x_2044_);
lean_ctor_set(v_reuseFailAlloc_2050_, 1, v_k_1514_);
lean_ctor_set(v_reuseFailAlloc_2050_, 2, v_v_1515_);
lean_ctor_set(v_reuseFailAlloc_2050_, 3, v_r_2031_);
lean_ctor_set(v_reuseFailAlloc_2050_, 4, v_impl_2007_);
v___x_2046_ = v_reuseFailAlloc_2050_;
goto v_reusejp_2045_;
}
v_reusejp_2045_:
{
lean_object* v___x_2048_; 
if (v_isShared_2025_ == 0)
{
lean_ctor_set(v___x_2024_, 4, v___x_2046_);
lean_ctor_set(v___x_2024_, 3, v___y_2041_);
lean_ctor_set(v___x_2024_, 2, v_v_2029_);
lean_ctor_set(v___x_2024_, 1, v_k_2028_);
lean_ctor_set(v___x_2024_, 0, v___x_2039_);
v___x_2048_ = v___x_2024_;
goto v_reusejp_2047_;
}
else
{
lean_object* v_reuseFailAlloc_2049_; 
v_reuseFailAlloc_2049_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2049_, 0, v___x_2039_);
lean_ctor_set(v_reuseFailAlloc_2049_, 1, v_k_2028_);
lean_ctor_set(v_reuseFailAlloc_2049_, 2, v_v_2029_);
lean_ctor_set(v_reuseFailAlloc_2049_, 3, v___y_2041_);
lean_ctor_set(v_reuseFailAlloc_2049_, 4, v___x_2046_);
v___x_2048_ = v_reuseFailAlloc_2049_;
goto v_reusejp_2047_;
}
v_reusejp_2047_:
{
return v___x_2048_;
}
}
}
v___jp_2052_:
{
lean_object* v___x_2054_; lean_object* v___x_2056_; 
v___x_2054_ = lean_nat_add(v___x_2051_, v___y_2053_);
lean_dec(v___y_2053_);
lean_dec(v___x_2051_);
if (v_isShared_1520_ == 0)
{
lean_ctor_set(v___x_1519_, 4, v_l_2030_);
lean_ctor_set(v___x_1519_, 3, v_l_2013_);
lean_ctor_set(v___x_1519_, 2, v_v_2012_);
lean_ctor_set(v___x_1519_, 1, v_k_2011_);
lean_ctor_set(v___x_1519_, 0, v___x_2054_);
v___x_2056_ = v___x_1519_;
goto v_reusejp_2055_;
}
else
{
lean_object* v_reuseFailAlloc_2060_; 
v_reuseFailAlloc_2060_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2060_, 0, v___x_2054_);
lean_ctor_set(v_reuseFailAlloc_2060_, 1, v_k_2011_);
lean_ctor_set(v_reuseFailAlloc_2060_, 2, v_v_2012_);
lean_ctor_set(v_reuseFailAlloc_2060_, 3, v_l_2013_);
lean_ctor_set(v_reuseFailAlloc_2060_, 4, v_l_2030_);
v___x_2056_ = v_reuseFailAlloc_2060_;
goto v_reusejp_2055_;
}
v_reusejp_2055_:
{
lean_object* v___x_2057_; 
v___x_2057_ = lean_nat_add(v___x_2008_, v_size_2009_);
if (!lean_is_scalar(v_r_2031_))
{
lean_object* v_size_2058_; 
v_size_2058_ = lean_ctor_get(v_r_2031_, 0);
lean_inc(v_size_2058_);
v___y_2041_ = v___x_2056_;
v___y_2042_ = v___x_2057_;
v___y_2043_ = v_size_2058_;
goto v___jp_2040_;
}
else
{
lean_object* v___x_2059_; 
v___x_2059_ = lean_unsigned_to_nat(0u);
v___y_2041_ = v___x_2056_;
v___y_2042_ = v___x_2057_;
v___y_2043_ = v___x_2059_;
goto v___jp_2040_;
}
}
}
}
}
else
{
lean_object* v___x_2069_; lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2074_; 
lean_del_object(v___x_1519_);
v___x_2069_ = lean_nat_add(v___x_2008_, v_size_2010_);
lean_dec(v_size_2010_);
v___x_2070_ = lean_nat_add(v___x_2069_, v_size_2009_);
lean_dec(v___x_2069_);
v___x_2071_ = lean_nat_add(v___x_2008_, v_size_2009_);
v___x_2072_ = lean_nat_add(v___x_2071_, v_size_2027_);
lean_dec(v___x_2071_);
lean_inc_ref(v_impl_2007_);
if (v_isShared_2025_ == 0)
{
lean_ctor_set(v___x_2024_, 4, v_impl_2007_);
lean_ctor_set(v___x_2024_, 3, v_r_2014_);
lean_ctor_set(v___x_2024_, 2, v_v_1515_);
lean_ctor_set(v___x_2024_, 1, v_k_1514_);
lean_ctor_set(v___x_2024_, 0, v___x_2072_);
v___x_2074_ = v___x_2024_;
goto v_reusejp_2073_;
}
else
{
lean_object* v_reuseFailAlloc_2087_; 
v_reuseFailAlloc_2087_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2087_, 0, v___x_2072_);
lean_ctor_set(v_reuseFailAlloc_2087_, 1, v_k_1514_);
lean_ctor_set(v_reuseFailAlloc_2087_, 2, v_v_1515_);
lean_ctor_set(v_reuseFailAlloc_2087_, 3, v_r_2014_);
lean_ctor_set(v_reuseFailAlloc_2087_, 4, v_impl_2007_);
v___x_2074_ = v_reuseFailAlloc_2087_;
goto v_reusejp_2073_;
}
v_reusejp_2073_:
{
lean_object* v___x_2076_; uint8_t v_isShared_2077_; uint8_t v_isSharedCheck_2081_; 
v_isSharedCheck_2081_ = !lean_is_exclusive(v_impl_2007_);
if (v_isSharedCheck_2081_ == 0)
{
lean_object* v_unused_2082_; lean_object* v_unused_2083_; lean_object* v_unused_2084_; lean_object* v_unused_2085_; lean_object* v_unused_2086_; 
v_unused_2082_ = lean_ctor_get(v_impl_2007_, 4);
lean_dec(v_unused_2082_);
v_unused_2083_ = lean_ctor_get(v_impl_2007_, 3);
lean_dec(v_unused_2083_);
v_unused_2084_ = lean_ctor_get(v_impl_2007_, 2);
lean_dec(v_unused_2084_);
v_unused_2085_ = lean_ctor_get(v_impl_2007_, 1);
lean_dec(v_unused_2085_);
v_unused_2086_ = lean_ctor_get(v_impl_2007_, 0);
lean_dec(v_unused_2086_);
v___x_2076_ = v_impl_2007_;
v_isShared_2077_ = v_isSharedCheck_2081_;
goto v_resetjp_2075_;
}
else
{
lean_dec(v_impl_2007_);
v___x_2076_ = lean_box(0);
v_isShared_2077_ = v_isSharedCheck_2081_;
goto v_resetjp_2075_;
}
v_resetjp_2075_:
{
lean_object* v___x_2079_; 
if (v_isShared_2077_ == 0)
{
lean_ctor_set(v___x_2076_, 4, v___x_2074_);
lean_ctor_set(v___x_2076_, 3, v_l_2013_);
lean_ctor_set(v___x_2076_, 2, v_v_2012_);
lean_ctor_set(v___x_2076_, 1, v_k_2011_);
lean_ctor_set(v___x_2076_, 0, v___x_2070_);
v___x_2079_ = v___x_2076_;
goto v_reusejp_2078_;
}
else
{
lean_object* v_reuseFailAlloc_2080_; 
v_reuseFailAlloc_2080_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2080_, 0, v___x_2070_);
lean_ctor_set(v_reuseFailAlloc_2080_, 1, v_k_2011_);
lean_ctor_set(v_reuseFailAlloc_2080_, 2, v_v_2012_);
lean_ctor_set(v_reuseFailAlloc_2080_, 3, v_l_2013_);
lean_ctor_set(v_reuseFailAlloc_2080_, 4, v___x_2074_);
v___x_2079_ = v_reuseFailAlloc_2080_;
goto v_reusejp_2078_;
}
v_reusejp_2078_:
{
return v___x_2079_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_2094_; lean_object* v___x_2095_; lean_object* v___x_2097_; 
v_size_2094_ = lean_ctor_get(v_impl_2007_, 0);
v___x_2095_ = lean_nat_add(v___x_2008_, v_size_2094_);
if (v_isShared_1520_ == 0)
{
lean_ctor_set(v___x_1519_, 4, v_impl_2007_);
lean_ctor_set(v___x_1519_, 0, v___x_2095_);
v___x_2097_ = v___x_1519_;
goto v_reusejp_2096_;
}
else
{
lean_object* v_reuseFailAlloc_2098_; 
v_reuseFailAlloc_2098_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2098_, 0, v___x_2095_);
lean_ctor_set(v_reuseFailAlloc_2098_, 1, v_k_1514_);
lean_ctor_set(v_reuseFailAlloc_2098_, 2, v_v_1515_);
lean_ctor_set(v_reuseFailAlloc_2098_, 3, v_l_1516_);
lean_ctor_set(v_reuseFailAlloc_2098_, 4, v_impl_2007_);
v___x_2097_ = v_reuseFailAlloc_2098_;
goto v_reusejp_2096_;
}
v_reusejp_2096_:
{
return v___x_2097_;
}
}
}
else
{
if (!lean_is_scalar(v_l_1516_))
{
lean_object* v_l_2099_; 
v_l_2099_ = lean_ctor_get(v_l_1516_, 3);
if (!lean_is_scalar(v_l_2099_))
{
lean_object* v_r_2100_; 
lean_inc_ref(v_l_2099_);
v_r_2100_ = lean_ctor_get(v_l_1516_, 4);
lean_inc(v_r_2100_);
if (!lean_is_scalar(v_r_2100_))
{
lean_object* v_size_2101_; lean_object* v_k_2102_; lean_object* v_v_2103_; lean_object* v___x_2105_; uint8_t v_isShared_2106_; uint8_t v_isSharedCheck_2116_; 
v_size_2101_ = lean_ctor_get(v_l_1516_, 0);
v_k_2102_ = lean_ctor_get(v_l_1516_, 1);
v_v_2103_ = lean_ctor_get(v_l_1516_, 2);
v_isSharedCheck_2116_ = !lean_is_exclusive(v_l_1516_);
if (v_isSharedCheck_2116_ == 0)
{
lean_object* v_unused_2117_; lean_object* v_unused_2118_; 
v_unused_2117_ = lean_ctor_get(v_l_1516_, 4);
lean_dec(v_unused_2117_);
v_unused_2118_ = lean_ctor_get(v_l_1516_, 3);
lean_dec(v_unused_2118_);
v___x_2105_ = v_l_1516_;
v_isShared_2106_ = v_isSharedCheck_2116_;
goto v_resetjp_2104_;
}
else
{
lean_inc(v_v_2103_);
lean_inc(v_k_2102_);
lean_inc(v_size_2101_);
lean_dec(v_l_1516_);
v___x_2105_ = lean_box(0);
v_isShared_2106_ = v_isSharedCheck_2116_;
goto v_resetjp_2104_;
}
v_resetjp_2104_:
{
lean_object* v_size_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2111_; 
v_size_2107_ = lean_ctor_get(v_r_2100_, 0);
v___x_2108_ = lean_nat_add(v___x_2008_, v_size_2101_);
lean_dec(v_size_2101_);
v___x_2109_ = lean_nat_add(v___x_2008_, v_size_2107_);
if (v_isShared_2106_ == 0)
{
lean_ctor_set(v___x_2105_, 4, v_impl_2007_);
lean_ctor_set(v___x_2105_, 3, v_r_2100_);
lean_ctor_set(v___x_2105_, 2, v_v_1515_);
lean_ctor_set(v___x_2105_, 1, v_k_1514_);
lean_ctor_set(v___x_2105_, 0, v___x_2109_);
v___x_2111_ = v___x_2105_;
goto v_reusejp_2110_;
}
else
{
lean_object* v_reuseFailAlloc_2115_; 
v_reuseFailAlloc_2115_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2115_, 0, v___x_2109_);
lean_ctor_set(v_reuseFailAlloc_2115_, 1, v_k_1514_);
lean_ctor_set(v_reuseFailAlloc_2115_, 2, v_v_1515_);
lean_ctor_set(v_reuseFailAlloc_2115_, 3, v_r_2100_);
lean_ctor_set(v_reuseFailAlloc_2115_, 4, v_impl_2007_);
v___x_2111_ = v_reuseFailAlloc_2115_;
goto v_reusejp_2110_;
}
v_reusejp_2110_:
{
lean_object* v___x_2113_; 
if (v_isShared_1520_ == 0)
{
lean_ctor_set(v___x_1519_, 4, v___x_2111_);
lean_ctor_set(v___x_1519_, 3, v_l_2099_);
lean_ctor_set(v___x_1519_, 2, v_v_2103_);
lean_ctor_set(v___x_1519_, 1, v_k_2102_);
lean_ctor_set(v___x_1519_, 0, v___x_2108_);
v___x_2113_ = v___x_1519_;
goto v_reusejp_2112_;
}
else
{
lean_object* v_reuseFailAlloc_2114_; 
v_reuseFailAlloc_2114_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2114_, 0, v___x_2108_);
lean_ctor_set(v_reuseFailAlloc_2114_, 1, v_k_2102_);
lean_ctor_set(v_reuseFailAlloc_2114_, 2, v_v_2103_);
lean_ctor_set(v_reuseFailAlloc_2114_, 3, v_l_2099_);
lean_ctor_set(v_reuseFailAlloc_2114_, 4, v___x_2111_);
v___x_2113_ = v_reuseFailAlloc_2114_;
goto v_reusejp_2112_;
}
v_reusejp_2112_:
{
return v___x_2113_;
}
}
}
}
else
{
lean_object* v_k_2119_; lean_object* v_v_2120_; lean_object* v___x_2122_; uint8_t v_isShared_2123_; uint8_t v_isSharedCheck_2131_; 
v_k_2119_ = lean_ctor_get(v_l_1516_, 1);
v_v_2120_ = lean_ctor_get(v_l_1516_, 2);
v_isSharedCheck_2131_ = !lean_is_exclusive(v_l_1516_);
if (v_isSharedCheck_2131_ == 0)
{
lean_object* v_unused_2132_; lean_object* v_unused_2133_; lean_object* v_unused_2134_; 
v_unused_2132_ = lean_ctor_get(v_l_1516_, 4);
lean_dec(v_unused_2132_);
v_unused_2133_ = lean_ctor_get(v_l_1516_, 3);
lean_dec(v_unused_2133_);
v_unused_2134_ = lean_ctor_get(v_l_1516_, 0);
lean_dec(v_unused_2134_);
v___x_2122_ = v_l_1516_;
v_isShared_2123_ = v_isSharedCheck_2131_;
goto v_resetjp_2121_;
}
else
{
lean_inc(v_v_2120_);
lean_inc(v_k_2119_);
lean_dec(v_l_1516_);
v___x_2122_ = lean_box(0);
v_isShared_2123_ = v_isSharedCheck_2131_;
goto v_resetjp_2121_;
}
v_resetjp_2121_:
{
lean_object* v___x_2124_; lean_object* v___x_2126_; 
v___x_2124_ = lean_unsigned_to_nat(3u);
if (v_isShared_2123_ == 0)
{
lean_ctor_set(v___x_2122_, 3, v_r_2100_);
lean_ctor_set(v___x_2122_, 2, v_v_1515_);
lean_ctor_set(v___x_2122_, 1, v_k_1514_);
lean_ctor_set(v___x_2122_, 0, v___x_2008_);
v___x_2126_ = v___x_2122_;
goto v_reusejp_2125_;
}
else
{
lean_object* v_reuseFailAlloc_2130_; 
v_reuseFailAlloc_2130_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2130_, 0, v___x_2008_);
lean_ctor_set(v_reuseFailAlloc_2130_, 1, v_k_1514_);
lean_ctor_set(v_reuseFailAlloc_2130_, 2, v_v_1515_);
lean_ctor_set(v_reuseFailAlloc_2130_, 3, v_r_2100_);
lean_ctor_set(v_reuseFailAlloc_2130_, 4, v_r_2100_);
v___x_2126_ = v_reuseFailAlloc_2130_;
goto v_reusejp_2125_;
}
v_reusejp_2125_:
{
lean_object* v___x_2128_; 
if (v_isShared_1520_ == 0)
{
lean_ctor_set(v___x_1519_, 4, v___x_2126_);
lean_ctor_set(v___x_1519_, 3, v_l_2099_);
lean_ctor_set(v___x_1519_, 2, v_v_2120_);
lean_ctor_set(v___x_1519_, 1, v_k_2119_);
lean_ctor_set(v___x_1519_, 0, v___x_2124_);
v___x_2128_ = v___x_1519_;
goto v_reusejp_2127_;
}
else
{
lean_object* v_reuseFailAlloc_2129_; 
v_reuseFailAlloc_2129_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2129_, 0, v___x_2124_);
lean_ctor_set(v_reuseFailAlloc_2129_, 1, v_k_2119_);
lean_ctor_set(v_reuseFailAlloc_2129_, 2, v_v_2120_);
lean_ctor_set(v_reuseFailAlloc_2129_, 3, v_l_2099_);
lean_ctor_set(v_reuseFailAlloc_2129_, 4, v___x_2126_);
v___x_2128_ = v_reuseFailAlloc_2129_;
goto v_reusejp_2127_;
}
v_reusejp_2127_:
{
return v___x_2128_;
}
}
}
}
}
else
{
lean_object* v_r_2135_; 
v_r_2135_ = lean_ctor_get(v_l_1516_, 4);
lean_inc(v_r_2135_);
if (!lean_is_scalar(v_r_2135_))
{
lean_object* v_k_2136_; lean_object* v_v_2137_; lean_object* v___x_2139_; uint8_t v_isShared_2140_; uint8_t v_isSharedCheck_2160_; 
lean_inc(v_l_2099_);
v_k_2136_ = lean_ctor_get(v_l_1516_, 1);
v_v_2137_ = lean_ctor_get(v_l_1516_, 2);
v_isSharedCheck_2160_ = !lean_is_exclusive(v_l_1516_);
if (v_isSharedCheck_2160_ == 0)
{
lean_object* v_unused_2161_; lean_object* v_unused_2162_; lean_object* v_unused_2163_; 
v_unused_2161_ = lean_ctor_get(v_l_1516_, 4);
lean_dec(v_unused_2161_);
v_unused_2162_ = lean_ctor_get(v_l_1516_, 3);
lean_dec(v_unused_2162_);
v_unused_2163_ = lean_ctor_get(v_l_1516_, 0);
lean_dec(v_unused_2163_);
v___x_2139_ = v_l_1516_;
v_isShared_2140_ = v_isSharedCheck_2160_;
goto v_resetjp_2138_;
}
else
{
lean_inc(v_v_2137_);
lean_inc(v_k_2136_);
lean_dec(v_l_1516_);
v___x_2139_ = lean_box(0);
v_isShared_2140_ = v_isSharedCheck_2160_;
goto v_resetjp_2138_;
}
v_resetjp_2138_:
{
lean_object* v_k_2141_; lean_object* v_v_2142_; lean_object* v___x_2144_; uint8_t v_isShared_2145_; uint8_t v_isSharedCheck_2156_; 
v_k_2141_ = lean_ctor_get(v_r_2135_, 1);
v_v_2142_ = lean_ctor_get(v_r_2135_, 2);
v_isSharedCheck_2156_ = !lean_is_exclusive(v_r_2135_);
if (v_isSharedCheck_2156_ == 0)
{
lean_object* v_unused_2157_; lean_object* v_unused_2158_; lean_object* v_unused_2159_; 
v_unused_2157_ = lean_ctor_get(v_r_2135_, 4);
lean_dec(v_unused_2157_);
v_unused_2158_ = lean_ctor_get(v_r_2135_, 3);
lean_dec(v_unused_2158_);
v_unused_2159_ = lean_ctor_get(v_r_2135_, 0);
lean_dec(v_unused_2159_);
v___x_2144_ = v_r_2135_;
v_isShared_2145_ = v_isSharedCheck_2156_;
goto v_resetjp_2143_;
}
else
{
lean_inc(v_v_2142_);
lean_inc(v_k_2141_);
lean_dec(v_r_2135_);
v___x_2144_ = lean_box(0);
v_isShared_2145_ = v_isSharedCheck_2156_;
goto v_resetjp_2143_;
}
v_resetjp_2143_:
{
lean_object* v___x_2146_; lean_object* v___x_2148_; 
v___x_2146_ = lean_unsigned_to_nat(3u);
if (v_isShared_2145_ == 0)
{
lean_ctor_set(v___x_2144_, 4, v_l_2099_);
lean_ctor_set(v___x_2144_, 3, v_l_2099_);
lean_ctor_set(v___x_2144_, 2, v_v_2137_);
lean_ctor_set(v___x_2144_, 1, v_k_2136_);
lean_ctor_set(v___x_2144_, 0, v___x_2008_);
v___x_2148_ = v___x_2144_;
goto v_reusejp_2147_;
}
else
{
lean_object* v_reuseFailAlloc_2155_; 
v_reuseFailAlloc_2155_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2155_, 0, v___x_2008_);
lean_ctor_set(v_reuseFailAlloc_2155_, 1, v_k_2136_);
lean_ctor_set(v_reuseFailAlloc_2155_, 2, v_v_2137_);
lean_ctor_set(v_reuseFailAlloc_2155_, 3, v_l_2099_);
lean_ctor_set(v_reuseFailAlloc_2155_, 4, v_l_2099_);
v___x_2148_ = v_reuseFailAlloc_2155_;
goto v_reusejp_2147_;
}
v_reusejp_2147_:
{
lean_object* v___x_2150_; 
if (v_isShared_2140_ == 0)
{
lean_ctor_set(v___x_2139_, 4, v_l_2099_);
lean_ctor_set(v___x_2139_, 2, v_v_1515_);
lean_ctor_set(v___x_2139_, 1, v_k_1514_);
lean_ctor_set(v___x_2139_, 0, v___x_2008_);
v___x_2150_ = v___x_2139_;
goto v_reusejp_2149_;
}
else
{
lean_object* v_reuseFailAlloc_2154_; 
v_reuseFailAlloc_2154_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2154_, 0, v___x_2008_);
lean_ctor_set(v_reuseFailAlloc_2154_, 1, v_k_1514_);
lean_ctor_set(v_reuseFailAlloc_2154_, 2, v_v_1515_);
lean_ctor_set(v_reuseFailAlloc_2154_, 3, v_l_2099_);
lean_ctor_set(v_reuseFailAlloc_2154_, 4, v_l_2099_);
v___x_2150_ = v_reuseFailAlloc_2154_;
goto v_reusejp_2149_;
}
v_reusejp_2149_:
{
lean_object* v___x_2152_; 
if (v_isShared_1520_ == 0)
{
lean_ctor_set(v___x_1519_, 4, v___x_2150_);
lean_ctor_set(v___x_1519_, 3, v___x_2148_);
lean_ctor_set(v___x_1519_, 2, v_v_2142_);
lean_ctor_set(v___x_1519_, 1, v_k_2141_);
lean_ctor_set(v___x_1519_, 0, v___x_2146_);
v___x_2152_ = v___x_1519_;
goto v_reusejp_2151_;
}
else
{
lean_object* v_reuseFailAlloc_2153_; 
v_reuseFailAlloc_2153_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2153_, 0, v___x_2146_);
lean_ctor_set(v_reuseFailAlloc_2153_, 1, v_k_2141_);
lean_ctor_set(v_reuseFailAlloc_2153_, 2, v_v_2142_);
lean_ctor_set(v_reuseFailAlloc_2153_, 3, v___x_2148_);
lean_ctor_set(v_reuseFailAlloc_2153_, 4, v___x_2150_);
v___x_2152_ = v_reuseFailAlloc_2153_;
goto v_reusejp_2151_;
}
v_reusejp_2151_:
{
return v___x_2152_;
}
}
}
}
}
}
else
{
lean_object* v___x_2164_; lean_object* v___x_2166_; 
v___x_2164_ = lean_unsigned_to_nat(2u);
if (v_isShared_1520_ == 0)
{
lean_ctor_set(v___x_1519_, 4, v_r_2135_);
lean_ctor_set(v___x_1519_, 0, v___x_2164_);
v___x_2166_ = v___x_1519_;
goto v_reusejp_2165_;
}
else
{
lean_object* v_reuseFailAlloc_2167_; 
v_reuseFailAlloc_2167_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2167_, 0, v___x_2164_);
lean_ctor_set(v_reuseFailAlloc_2167_, 1, v_k_1514_);
lean_ctor_set(v_reuseFailAlloc_2167_, 2, v_v_1515_);
lean_ctor_set(v_reuseFailAlloc_2167_, 3, v_l_1516_);
lean_ctor_set(v_reuseFailAlloc_2167_, 4, v_r_2135_);
v___x_2166_ = v_reuseFailAlloc_2167_;
goto v_reusejp_2165_;
}
v_reusejp_2165_:
{
return v___x_2166_;
}
}
}
}
else
{
lean_object* v___x_2169_; 
if (v_isShared_1520_ == 0)
{
lean_ctor_set(v___x_1519_, 4, v_l_1516_);
lean_ctor_set(v___x_1519_, 0, v___x_2008_);
v___x_2169_ = v___x_1519_;
goto v_reusejp_2168_;
}
else
{
lean_object* v_reuseFailAlloc_2170_; 
v_reuseFailAlloc_2170_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2170_, 0, v___x_2008_);
lean_ctor_set(v_reuseFailAlloc_2170_, 1, v_k_1514_);
lean_ctor_set(v_reuseFailAlloc_2170_, 2, v_v_1515_);
lean_ctor_set(v_reuseFailAlloc_2170_, 3, v_l_1516_);
lean_ctor_set(v_reuseFailAlloc_2170_, 4, v_l_1516_);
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
}
}
else
{
return v_t_1513_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg___boxed(lean_object* v_k_2173_, lean_object* v_t_2174_){
_start:
{
lean_object* v_res_2175_; 
v_res_2175_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg(v_k_2173_, v_t_2174_);
lean_dec_ref(v_k_2173_);
return v_res_2175_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg___lam__0(lean_object* v_val_2176_, lean_object* v_s_2177_){
_start:
{
lean_object* v_toRingState_2178_; lean_object* v_denoteEntries_2179_; lean_object* v_nextId_2180_; lean_object* v_steps_2181_; lean_object* v_queue_2182_; lean_object* v_basis_2183_; lean_object* v_diseqs_2184_; uint8_t v_recheck_2185_; lean_object* v_invSet_2186_; lean_object* v_powIdentityVarCount_2187_; lean_object* v_numEq0_x3f_2188_; uint8_t v_numEq0Updated_2189_; lean_object* v___x_2191_; uint8_t v_isShared_2192_; uint8_t v_isSharedCheck_2197_; 
v_toRingState_2178_ = lean_ctor_get(v_s_2177_, 0);
v_denoteEntries_2179_ = lean_ctor_get(v_s_2177_, 1);
v_nextId_2180_ = lean_ctor_get(v_s_2177_, 2);
v_steps_2181_ = lean_ctor_get(v_s_2177_, 3);
v_queue_2182_ = lean_ctor_get(v_s_2177_, 4);
v_basis_2183_ = lean_ctor_get(v_s_2177_, 5);
v_diseqs_2184_ = lean_ctor_get(v_s_2177_, 6);
v_recheck_2185_ = lean_ctor_get_uint8(v_s_2177_, sizeof(void*)*10);
v_invSet_2186_ = lean_ctor_get(v_s_2177_, 7);
v_powIdentityVarCount_2187_ = lean_ctor_get(v_s_2177_, 8);
v_numEq0_x3f_2188_ = lean_ctor_get(v_s_2177_, 9);
v_numEq0Updated_2189_ = lean_ctor_get_uint8(v_s_2177_, sizeof(void*)*10 + 1);
v_isSharedCheck_2197_ = !lean_is_exclusive(v_s_2177_);
if (v_isSharedCheck_2197_ == 0)
{
v___x_2191_ = v_s_2177_;
v_isShared_2192_ = v_isSharedCheck_2197_;
goto v_resetjp_2190_;
}
else
{
lean_inc(v_numEq0_x3f_2188_);
lean_inc(v_powIdentityVarCount_2187_);
lean_inc(v_invSet_2186_);
lean_inc(v_diseqs_2184_);
lean_inc(v_basis_2183_);
lean_inc(v_queue_2182_);
lean_inc(v_steps_2181_);
lean_inc(v_nextId_2180_);
lean_inc(v_denoteEntries_2179_);
lean_inc(v_toRingState_2178_);
lean_dec(v_s_2177_);
v___x_2191_ = lean_box(0);
v_isShared_2192_ = v_isSharedCheck_2197_;
goto v_resetjp_2190_;
}
v_resetjp_2190_:
{
lean_object* v___x_2193_; lean_object* v___x_2195_; 
v___x_2193_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg(v_val_2176_, v_queue_2182_);
if (v_isShared_2192_ == 0)
{
lean_ctor_set(v___x_2191_, 4, v___x_2193_);
v___x_2195_ = v___x_2191_;
goto v_reusejp_2194_;
}
else
{
lean_object* v_reuseFailAlloc_2196_; 
v_reuseFailAlloc_2196_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v_reuseFailAlloc_2196_, 0, v_toRingState_2178_);
lean_ctor_set(v_reuseFailAlloc_2196_, 1, v_denoteEntries_2179_);
lean_ctor_set(v_reuseFailAlloc_2196_, 2, v_nextId_2180_);
lean_ctor_set(v_reuseFailAlloc_2196_, 3, v_steps_2181_);
lean_ctor_set(v_reuseFailAlloc_2196_, 4, v___x_2193_);
lean_ctor_set(v_reuseFailAlloc_2196_, 5, v_basis_2183_);
lean_ctor_set(v_reuseFailAlloc_2196_, 6, v_diseqs_2184_);
lean_ctor_set(v_reuseFailAlloc_2196_, 7, v_invSet_2186_);
lean_ctor_set(v_reuseFailAlloc_2196_, 8, v_powIdentityVarCount_2187_);
lean_ctor_set(v_reuseFailAlloc_2196_, 9, v_numEq0_x3f_2188_);
lean_ctor_set_uint8(v_reuseFailAlloc_2196_, sizeof(void*)*10, v_recheck_2185_);
lean_ctor_set_uint8(v_reuseFailAlloc_2196_, sizeof(void*)*10 + 1, v_numEq0Updated_2189_);
v___x_2195_ = v_reuseFailAlloc_2196_;
goto v_reusejp_2194_;
}
v_reusejp_2194_:
{
return v___x_2195_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg___lam__0___boxed(lean_object* v_val_2198_, lean_object* v_s_2199_){
_start:
{
lean_object* v_res_2200_; 
v_res_2200_ = l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg___lam__0(v_val_2198_, v_s_2199_);
lean_dec_ref(v_val_2198_);
return v_res_2200_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg(lean_object* v_a_2201_, lean_object* v_a_2202_, lean_object* v_a_2203_){
_start:
{
lean_object* v___x_2205_; 
v___x_2205_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v_a_2201_, v_a_2202_, v_a_2203_);
if (lean_ptr_tag(v___x_2205_) == 0)
{
lean_object* v_a_2206_; lean_object* v___x_2208_; uint8_t v_isShared_2209_; uint8_t v_isSharedCheck_2245_; 
v_a_2206_ = lean_ctor_get(v___x_2205_, 0);
v_isSharedCheck_2245_ = !lean_is_exclusive(v___x_2205_);
if (v_isSharedCheck_2245_ == 0)
{
v___x_2208_ = v___x_2205_;
v_isShared_2209_ = v_isSharedCheck_2245_;
goto v_resetjp_2207_;
}
else
{
lean_inc(v_a_2206_);
lean_dec(v___x_2205_);
v___x_2208_ = lean_box(0);
v_isShared_2209_ = v_isSharedCheck_2245_;
goto v_resetjp_2207_;
}
v_resetjp_2207_:
{
lean_object* v_queue_2210_; lean_object* v___x_2211_; 
v_queue_2210_ = lean_ctor_get(v_a_2206_, 4);
lean_inc(v_queue_2210_);
lean_dec(v_a_2206_);
v___x_2211_ = l_Std_DTreeMap_Internal_Impl_minKey_x3f___redArg(v_queue_2210_);
lean_dec(v_queue_2210_);
if (lean_obj_tag(v___x_2211_) == 1)
{
lean_object* v_val_2212_; lean_object* v___f_2213_; lean_object* v___x_2214_; 
lean_del_object(v___x_2208_);
v_val_2212_ = lean_ctor_get(v___x_2211_, 0);
lean_inc(v_val_2212_);
v___f_2213_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2213_, 0, v_val_2212_);
v___x_2214_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(v___f_2213_, v_a_2201_, v_a_2202_);
if (lean_ptr_tag(v___x_2214_) == 0)
{
lean_object* v___x_2215_; lean_object* v___x_2216_; 
lean_dec_ref_known(v___x_2214_, 1);
v___x_2215_ = lean_unsigned_to_nat(1u);
v___x_2216_ = l_Lean_Meta_Grind_Arith_CommRing_incSteps___redArg(v___x_2215_, v_a_2202_);
if (lean_ptr_tag(v___x_2216_) == 0)
{
lean_object* v___x_2218_; uint8_t v_isShared_2219_; uint8_t v_isSharedCheck_2223_; 
v_isSharedCheck_2223_ = !lean_is_exclusive(v___x_2216_);
if (v_isSharedCheck_2223_ == 0)
{
lean_object* v_unused_2224_; 
v_unused_2224_ = lean_ctor_get(v___x_2216_, 0);
lean_dec(v_unused_2224_);
v___x_2218_ = v___x_2216_;
v_isShared_2219_ = v_isSharedCheck_2223_;
goto v_resetjp_2217_;
}
else
{
lean_dec(v___x_2216_);
v___x_2218_ = lean_box(0);
v_isShared_2219_ = v_isSharedCheck_2223_;
goto v_resetjp_2217_;
}
v_resetjp_2217_:
{
lean_object* v___x_2221_; 
if (v_isShared_2219_ == 0)
{
lean_ctor_set(v___x_2218_, 0, v___x_2211_);
v___x_2221_ = v___x_2218_;
goto v_reusejp_2220_;
}
else
{
lean_object* v_reuseFailAlloc_2222_; 
v_reuseFailAlloc_2222_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2222_, 0, v___x_2211_);
v___x_2221_ = v_reuseFailAlloc_2222_;
goto v_reusejp_2220_;
}
v_reusejp_2220_:
{
return v___x_2221_;
}
}
}
else
{
lean_object* v_a_2225_; lean_object* v___x_2227_; uint8_t v_isShared_2228_; uint8_t v_isSharedCheck_2232_; 
lean_dec_ref_known(v___x_2211_, 1);
v_a_2225_ = lean_ctor_get(v___x_2216_, 0);
v_isSharedCheck_2232_ = !lean_is_exclusive(v___x_2216_);
if (v_isSharedCheck_2232_ == 0)
{
v___x_2227_ = v___x_2216_;
v_isShared_2228_ = v_isSharedCheck_2232_;
goto v_resetjp_2226_;
}
else
{
lean_inc(v_a_2225_);
lean_dec(v___x_2216_);
v___x_2227_ = lean_box(0);
v_isShared_2228_ = v_isSharedCheck_2232_;
goto v_resetjp_2226_;
}
v_resetjp_2226_:
{
lean_object* v___x_2230_; 
if (v_isShared_2228_ == 0)
{
v___x_2230_ = v___x_2227_;
goto v_reusejp_2229_;
}
else
{
lean_object* v_reuseFailAlloc_2231_; 
v_reuseFailAlloc_2231_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2231_, 0, v_a_2225_);
v___x_2230_ = v_reuseFailAlloc_2231_;
goto v_reusejp_2229_;
}
v_reusejp_2229_:
{
return v___x_2230_;
}
}
}
}
else
{
lean_object* v_a_2233_; lean_object* v___x_2235_; uint8_t v_isShared_2236_; uint8_t v_isSharedCheck_2240_; 
lean_dec_ref_known(v___x_2211_, 1);
v_a_2233_ = lean_ctor_get(v___x_2214_, 0);
v_isSharedCheck_2240_ = !lean_is_exclusive(v___x_2214_);
if (v_isSharedCheck_2240_ == 0)
{
v___x_2235_ = v___x_2214_;
v_isShared_2236_ = v_isSharedCheck_2240_;
goto v_resetjp_2234_;
}
else
{
lean_inc(v_a_2233_);
lean_dec(v___x_2214_);
v___x_2235_ = lean_box(0);
v_isShared_2236_ = v_isSharedCheck_2240_;
goto v_resetjp_2234_;
}
v_resetjp_2234_:
{
lean_object* v___x_2238_; 
if (v_isShared_2236_ == 0)
{
v___x_2238_ = v___x_2235_;
goto v_reusejp_2237_;
}
else
{
lean_object* v_reuseFailAlloc_2239_; 
v_reuseFailAlloc_2239_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2239_, 0, v_a_2233_);
v___x_2238_ = v_reuseFailAlloc_2239_;
goto v_reusejp_2237_;
}
v_reusejp_2237_:
{
return v___x_2238_;
}
}
}
}
else
{
lean_object* v___x_2241_; lean_object* v___x_2243_; 
lean_dec(v___x_2211_);
v___x_2241_ = lean_box(0);
if (v_isShared_2209_ == 0)
{
lean_ctor_set(v___x_2208_, 0, v___x_2241_);
v___x_2243_ = v___x_2208_;
goto v_reusejp_2242_;
}
else
{
lean_object* v_reuseFailAlloc_2244_; 
v_reuseFailAlloc_2244_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2244_, 0, v___x_2241_);
v___x_2243_ = v_reuseFailAlloc_2244_;
goto v_reusejp_2242_;
}
v_reusejp_2242_:
{
return v___x_2243_;
}
}
}
}
else
{
lean_object* v_a_2246_; lean_object* v___x_2248_; uint8_t v_isShared_2249_; uint8_t v_isSharedCheck_2253_; 
v_a_2246_ = lean_ctor_get(v___x_2205_, 0);
v_isSharedCheck_2253_ = !lean_is_exclusive(v___x_2205_);
if (v_isSharedCheck_2253_ == 0)
{
v___x_2248_ = v___x_2205_;
v_isShared_2249_ = v_isSharedCheck_2253_;
goto v_resetjp_2247_;
}
else
{
lean_inc(v_a_2246_);
lean_dec(v___x_2205_);
v___x_2248_ = lean_box(0);
v_isShared_2249_ = v_isSharedCheck_2253_;
goto v_resetjp_2247_;
}
v_resetjp_2247_:
{
lean_object* v___x_2251_; 
if (v_isShared_2249_ == 0)
{
v___x_2251_ = v___x_2248_;
goto v_reusejp_2250_;
}
else
{
lean_object* v_reuseFailAlloc_2252_; 
v_reuseFailAlloc_2252_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2252_, 0, v_a_2246_);
v___x_2251_ = v_reuseFailAlloc_2252_;
goto v_reusejp_2250_;
}
v_reusejp_2250_:
{
return v___x_2251_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg___boxed(lean_object* v_a_2254_, lean_object* v_a_2255_, lean_object* v_a_2256_, lean_object* v_a_2257_){
_start:
{
lean_object* v_res_2258_; 
v_res_2258_ = l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg(v_a_2254_, v_a_2255_, v_a_2256_);
lean_dec_ref(v_a_2256_);
lean_dec(v_a_2255_);
lean_dec_ref(v_a_2254_);
return v_res_2258_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f(lean_object* v_a_2259_, lean_object* v_a_2260_, lean_object* v_a_2261_, lean_object* v_a_2262_, lean_object* v_a_2263_, lean_object* v_a_2264_, lean_object* v_a_2265_, lean_object* v_a_2266_, lean_object* v_a_2267_, lean_object* v_a_2268_, lean_object* v_a_2269_){
_start:
{
lean_object* v___x_2271_; 
v___x_2271_ = l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg(v_a_2259_, v_a_2260_, v_a_2268_);
return v___x_2271_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___boxed(lean_object* v_a_2272_, lean_object* v_a_2273_, lean_object* v_a_2274_, lean_object* v_a_2275_, lean_object* v_a_2276_, lean_object* v_a_2277_, lean_object* v_a_2278_, lean_object* v_a_2279_, lean_object* v_a_2280_, lean_object* v_a_2281_, lean_object* v_a_2282_, lean_object* v_a_2283_){
_start:
{
lean_object* v_res_2284_; 
v_res_2284_ = l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f(v_a_2272_, v_a_2273_, v_a_2274_, v_a_2275_, v_a_2276_, v_a_2277_, v_a_2278_, v_a_2279_, v_a_2280_, v_a_2281_, v_a_2282_);
lean_dec(v_a_2282_);
lean_dec_ref(v_a_2281_);
lean_dec(v_a_2280_);
lean_dec_ref(v_a_2279_);
lean_dec(v_a_2278_);
lean_dec_ref(v_a_2277_);
lean_dec(v_a_2276_);
lean_dec_ref(v_a_2275_);
lean_dec(v_a_2274_);
lean_dec(v_a_2273_);
lean_dec_ref(v_a_2272_);
return v_res_2284_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0(lean_object* v_00_u03b2_2285_, lean_object* v_k_2286_, lean_object* v_t_2287_, lean_object* v_h_2288_){
_start:
{
lean_object* v___x_2289_; 
v___x_2289_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg(v_k_2286_, v_t_2287_);
return v___x_2289_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___boxed(lean_object* v_00_u03b2_2290_, lean_object* v_k_2291_, lean_object* v_t_2292_, lean_object* v_h_2293_){
_start:
{
lean_object* v_res_2294_; 
v_res_2294_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0(v_00_u03b2_2290_, v_k_2291_, v_t_2292_, v_h_2293_);
lean_dec_ref(v_k_2291_);
return v_res_2294_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_x_2295_, lean_object* v_x_2296_, lean_object* v_x_2297_, lean_object* v_x_2298_){
_start:
{
lean_object* v_ks_2299_; lean_object* v_vs_2300_; lean_object* v___x_2302_; uint8_t v_isShared_2303_; uint8_t v_isSharedCheck_2326_; 
v_ks_2299_ = lean_ctor_get(v_x_2295_, 0);
v_vs_2300_ = lean_ctor_get(v_x_2295_, 1);
v_isSharedCheck_2326_ = !lean_is_exclusive(v_x_2295_);
if (v_isSharedCheck_2326_ == 0)
{
v___x_2302_ = v_x_2295_;
v_isShared_2303_ = v_isSharedCheck_2326_;
goto v_resetjp_2301_;
}
else
{
lean_inc(v_vs_2300_);
lean_inc(v_ks_2299_);
lean_dec(v_x_2295_);
v___x_2302_ = lean_box(0);
v_isShared_2303_ = v_isSharedCheck_2326_;
goto v_resetjp_2301_;
}
v_resetjp_2301_:
{
lean_object* v___x_2304_; uint8_t v___x_2305_; 
v___x_2304_ = lean_array_get_size(v_ks_2299_);
v___x_2305_ = lean_nat_dec_lt(v_x_2296_, v___x_2304_);
if (v___x_2305_ == 0)
{
lean_object* v___x_2306_; lean_object* v___x_2307_; lean_object* v___x_2309_; 
lean_dec(v_x_2296_);
v___x_2306_ = lean_array_push(v_ks_2299_, v_x_2297_);
v___x_2307_ = lean_array_push(v_vs_2300_, v_x_2298_);
if (v_isShared_2303_ == 0)
{
lean_ctor_set(v___x_2302_, 1, v___x_2307_);
lean_ctor_set(v___x_2302_, 0, v___x_2306_);
v___x_2309_ = v___x_2302_;
goto v_reusejp_2308_;
}
else
{
lean_object* v_reuseFailAlloc_2310_; 
v_reuseFailAlloc_2310_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2310_, 0, v___x_2306_);
lean_ctor_set(v_reuseFailAlloc_2310_, 1, v___x_2307_);
v___x_2309_ = v_reuseFailAlloc_2310_;
goto v_reusejp_2308_;
}
v_reusejp_2308_:
{
return v___x_2309_;
}
}
else
{
lean_object* v_k_x27_2311_; size_t v___x_2312_; size_t v___x_2313_; uint8_t v___x_2314_; 
v_k_x27_2311_ = lean_array_fget_borrowed(v_ks_2299_, v_x_2296_);
v___x_2312_ = lean_ptr_addr(v_x_2297_);
v___x_2313_ = lean_ptr_addr(v_k_x27_2311_);
v___x_2314_ = lean_usize_dec_eq(v___x_2312_, v___x_2313_);
if (v___x_2314_ == 0)
{
lean_object* v___x_2316_; 
if (v_isShared_2303_ == 0)
{
v___x_2316_ = v___x_2302_;
goto v_reusejp_2315_;
}
else
{
lean_object* v_reuseFailAlloc_2320_; 
v_reuseFailAlloc_2320_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2320_, 0, v_ks_2299_);
lean_ctor_set(v_reuseFailAlloc_2320_, 1, v_vs_2300_);
v___x_2316_ = v_reuseFailAlloc_2320_;
goto v_reusejp_2315_;
}
v_reusejp_2315_:
{
lean_object* v___x_2317_; lean_object* v___x_2318_; 
v___x_2317_ = lean_unsigned_to_nat(1u);
v___x_2318_ = lean_nat_add(v_x_2296_, v___x_2317_);
lean_dec(v_x_2296_);
v_x_2295_ = v___x_2316_;
v_x_2296_ = v___x_2318_;
goto _start;
}
}
else
{
lean_object* v___x_2321_; lean_object* v___x_2322_; lean_object* v___x_2324_; 
v___x_2321_ = lean_array_fset(v_ks_2299_, v_x_2296_, v_x_2297_);
v___x_2322_ = lean_array_fset(v_vs_2300_, v_x_2296_, v_x_2298_);
lean_dec(v_x_2296_);
if (v_isShared_2303_ == 0)
{
lean_ctor_set(v___x_2302_, 1, v___x_2322_);
lean_ctor_set(v___x_2302_, 0, v___x_2321_);
v___x_2324_ = v___x_2302_;
goto v_reusejp_2323_;
}
else
{
lean_object* v_reuseFailAlloc_2325_; 
v_reuseFailAlloc_2325_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2325_, 0, v___x_2321_);
lean_ctor_set(v_reuseFailAlloc_2325_, 1, v___x_2322_);
v___x_2324_ = v_reuseFailAlloc_2325_;
goto v_reusejp_2323_;
}
v_reusejp_2323_:
{
return v___x_2324_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1___redArg(lean_object* v_n_2327_, lean_object* v_k_2328_, lean_object* v_v_2329_){
_start:
{
lean_object* v___x_2330_; lean_object* v___x_2331_; 
v___x_2330_ = lean_unsigned_to_nat(0u);
v___x_2331_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1_spec__2___redArg(v_n_2327_, v___x_2330_, v_k_2328_, v_v_2329_);
return v___x_2331_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_2332_; 
v___x_2332_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_2332_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg(lean_object* v_x_2333_, size_t v_x_2334_, size_t v_x_2335_, lean_object* v_x_2336_, lean_object* v_x_2337_){
_start:
{
if (lean_ptr_tag(v_x_2333_) == 0)
{
lean_object* v_es_2338_; size_t v___x_2339_; size_t v___x_2340_; lean_object* v_j_2341_; lean_object* v___x_2342_; uint8_t v___x_2343_; 
v_es_2338_ = lean_ctor_get(v_x_2333_, 0);
v___x_2339_ = ((size_t)31ULL);
v___x_2340_ = lean_usize_land(v_x_2334_, v___x_2339_);
v_j_2341_ = lean_usize_to_nat(v___x_2340_);
v___x_2342_ = lean_array_get_size(v_es_2338_);
v___x_2343_ = lean_nat_dec_lt(v_j_2341_, v___x_2342_);
if (v___x_2343_ == 0)
{
lean_dec(v_j_2341_);
lean_dec(v_x_2337_);
lean_dec_ref(v_x_2336_);
return v_x_2333_;
}
else
{
lean_object* v___x_2345_; uint8_t v_isShared_2346_; uint8_t v_isSharedCheck_2385_; 
lean_inc_ref(v_es_2338_);
v_isSharedCheck_2385_ = !lean_is_exclusive(v_x_2333_);
if (v_isSharedCheck_2385_ == 0)
{
lean_object* v_unused_2386_; 
v_unused_2386_ = lean_ctor_get(v_x_2333_, 0);
lean_dec(v_unused_2386_);
v___x_2345_ = v_x_2333_;
v_isShared_2346_ = v_isSharedCheck_2385_;
goto v_resetjp_2344_;
}
else
{
lean_dec(v_x_2333_);
v___x_2345_ = lean_box(0);
v_isShared_2346_ = v_isSharedCheck_2385_;
goto v_resetjp_2344_;
}
v_resetjp_2344_:
{
lean_object* v_xs_2347_; lean_object* v_v_2348_; lean_object* v___x_2349_; lean_object* v_xs_x27_2350_; lean_object* v___y_2352_; 
v_xs_2347_ = lean_ensure_exclusive_array(v_es_2338_);
v_v_2348_ = lean_array_fget_borrowed(v_xs_2347_, v_j_2341_);
v___x_2349_ = lean_box(0);
v_xs_x27_2350_ = lean_array_fset_exclusive_no_dec(v_xs_2347_, v_j_2341_, v___x_2349_);
switch(lean_obj_tag(v_v_2348_))
{
case 0:
{
lean_object* v_key_2357_; lean_object* v_val_2358_; lean_object* v___x_2360_; uint8_t v_isShared_2361_; uint8_t v_isSharedCheck_2370_; 
v_key_2357_ = lean_ctor_get(v_v_2348_, 0);
v_val_2358_ = lean_ctor_get(v_v_2348_, 1);
v_isSharedCheck_2370_ = !lean_is_exclusive(v_v_2348_);
if (v_isSharedCheck_2370_ == 0)
{
v___x_2360_ = v_v_2348_;
v_isShared_2361_ = v_isSharedCheck_2370_;
goto v_resetjp_2359_;
}
else
{
lean_inc(v_val_2358_);
lean_inc(v_key_2357_);
lean_dec(v_v_2348_);
v___x_2360_ = lean_box(0);
v_isShared_2361_ = v_isSharedCheck_2370_;
goto v_resetjp_2359_;
}
v_resetjp_2359_:
{
size_t v___x_2362_; size_t v___x_2363_; uint8_t v___x_2364_; 
v___x_2362_ = lean_ptr_addr(v_x_2336_);
v___x_2363_ = lean_ptr_addr(v_key_2357_);
v___x_2364_ = lean_usize_dec_eq(v___x_2362_, v___x_2363_);
if (v___x_2364_ == 0)
{
lean_object* v___x_2365_; lean_object* v___x_2366_; 
lean_del_object(v___x_2360_);
v___x_2365_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_2357_, v_val_2358_, v_x_2336_, v_x_2337_);
v___x_2366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2366_, 0, v___x_2365_);
v___y_2352_ = v___x_2366_;
goto v___jp_2351_;
}
else
{
lean_object* v___x_2368_; 
lean_dec(v_val_2358_);
lean_dec(v_key_2357_);
if (v_isShared_2361_ == 0)
{
lean_ctor_set(v___x_2360_, 1, v_x_2337_);
lean_ctor_set(v___x_2360_, 0, v_x_2336_);
v___x_2368_ = v___x_2360_;
goto v_reusejp_2367_;
}
else
{
lean_object* v_reuseFailAlloc_2369_; 
v_reuseFailAlloc_2369_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2369_, 0, v_x_2336_);
lean_ctor_set(v_reuseFailAlloc_2369_, 1, v_x_2337_);
v___x_2368_ = v_reuseFailAlloc_2369_;
goto v_reusejp_2367_;
}
v_reusejp_2367_:
{
v___y_2352_ = v___x_2368_;
goto v___jp_2351_;
}
}
}
}
case 1:
{
lean_object* v_node_2371_; lean_object* v___x_2373_; uint8_t v_isShared_2374_; uint8_t v_isSharedCheck_2383_; 
v_node_2371_ = lean_ctor_get(v_v_2348_, 0);
v_isSharedCheck_2383_ = !lean_is_exclusive(v_v_2348_);
if (v_isSharedCheck_2383_ == 0)
{
v___x_2373_ = v_v_2348_;
v_isShared_2374_ = v_isSharedCheck_2383_;
goto v_resetjp_2372_;
}
else
{
lean_inc(v_node_2371_);
lean_dec(v_v_2348_);
v___x_2373_ = lean_box(0);
v_isShared_2374_ = v_isSharedCheck_2383_;
goto v_resetjp_2372_;
}
v_resetjp_2372_:
{
size_t v___x_2375_; size_t v___x_2376_; size_t v___x_2377_; size_t v___x_2378_; lean_object* v___x_2379_; lean_object* v___x_2381_; 
v___x_2375_ = ((size_t)5ULL);
v___x_2376_ = lean_usize_shift_right(v_x_2334_, v___x_2375_);
v___x_2377_ = ((size_t)1ULL);
v___x_2378_ = lean_usize_add(v_x_2335_, v___x_2377_);
v___x_2379_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg(v_node_2371_, v___x_2376_, v___x_2378_, v_x_2336_, v_x_2337_);
if (v_isShared_2374_ == 0)
{
lean_ctor_set(v___x_2373_, 0, v___x_2379_);
v___x_2381_ = v___x_2373_;
goto v_reusejp_2380_;
}
else
{
lean_object* v_reuseFailAlloc_2382_; 
v_reuseFailAlloc_2382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2382_, 0, v___x_2379_);
v___x_2381_ = v_reuseFailAlloc_2382_;
goto v_reusejp_2380_;
}
v_reusejp_2380_:
{
v___y_2352_ = v___x_2381_;
goto v___jp_2351_;
}
}
}
default: 
{
lean_object* v___x_2384_; 
v___x_2384_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2384_, 0, v_x_2336_);
lean_ctor_set(v___x_2384_, 1, v_x_2337_);
v___y_2352_ = v___x_2384_;
goto v___jp_2351_;
}
}
v___jp_2351_:
{
lean_object* v___x_2353_; lean_object* v___x_2355_; 
v___x_2353_ = lean_array_fset(v_xs_x27_2350_, v_j_2341_, v___y_2352_);
lean_dec(v_j_2341_);
if (v_isShared_2346_ == 0)
{
lean_ctor_set(v___x_2345_, 0, v___x_2353_);
v___x_2355_ = v___x_2345_;
goto v_reusejp_2354_;
}
else
{
lean_object* v_reuseFailAlloc_2356_; 
v_reuseFailAlloc_2356_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2356_, 0, v___x_2353_);
v___x_2355_ = v_reuseFailAlloc_2356_;
goto v_reusejp_2354_;
}
v_reusejp_2354_:
{
return v___x_2355_;
}
}
}
}
}
else
{
lean_object* v_ks_2387_; lean_object* v_vs_2388_; lean_object* v___x_2390_; uint8_t v_isShared_2391_; uint8_t v_isSharedCheck_2406_; 
v_ks_2387_ = lean_ctor_get(v_x_2333_, 0);
v_vs_2388_ = lean_ctor_get(v_x_2333_, 1);
v_isSharedCheck_2406_ = !lean_is_exclusive(v_x_2333_);
if (v_isSharedCheck_2406_ == 0)
{
v___x_2390_ = v_x_2333_;
v_isShared_2391_ = v_isSharedCheck_2406_;
goto v_resetjp_2389_;
}
else
{
lean_inc(v_vs_2388_);
lean_inc(v_ks_2387_);
lean_dec(v_x_2333_);
v___x_2390_ = lean_box(0);
v_isShared_2391_ = v_isSharedCheck_2406_;
goto v_resetjp_2389_;
}
v_resetjp_2389_:
{
lean_object* v___x_2393_; 
if (v_isShared_2391_ == 0)
{
v___x_2393_ = v___x_2390_;
goto v_reusejp_2392_;
}
else
{
lean_object* v_reuseFailAlloc_2405_; 
v_reuseFailAlloc_2405_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2405_, 0, v_ks_2387_);
lean_ctor_set(v_reuseFailAlloc_2405_, 1, v_vs_2388_);
v___x_2393_ = v_reuseFailAlloc_2405_;
goto v_reusejp_2392_;
}
v_reusejp_2392_:
{
lean_object* v_newNode_2394_; size_t v___x_2395_; uint8_t v___x_2396_; 
v_newNode_2394_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1___redArg(v___x_2393_, v_x_2336_, v_x_2337_);
v___x_2395_ = ((size_t)7ULL);
v___x_2396_ = lean_usize_dec_le(v___x_2395_, v_x_2335_);
if (v___x_2396_ == 0)
{
lean_object* v___x_2397_; lean_object* v___x_2398_; uint8_t v___x_2399_; 
v___x_2397_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_2394_);
v___x_2398_ = lean_unsigned_to_nat(4u);
v___x_2399_ = lean_nat_dec_lt(v___x_2397_, v___x_2398_);
lean_dec(v___x_2397_);
if (v___x_2399_ == 0)
{
lean_object* v_ks_2400_; lean_object* v_vs_2401_; lean_object* v___x_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; 
v_ks_2400_ = lean_ctor_get(v_newNode_2394_, 0);
lean_inc_ref(v_ks_2400_);
v_vs_2401_ = lean_ctor_get(v_newNode_2394_, 1);
lean_inc_ref(v_vs_2401_);
lean_dec_ref(v_newNode_2394_);
v___x_2402_ = lean_unsigned_to_nat(0u);
v___x_2403_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg___closed__0);
v___x_2404_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2___redArg(v_x_2335_, v_ks_2400_, v_vs_2401_, v___x_2402_, v___x_2403_);
lean_dec_ref(v_vs_2401_);
lean_dec_ref(v_ks_2400_);
return v___x_2404_;
}
else
{
return v_newNode_2394_;
}
}
else
{
return v_newNode_2394_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2___redArg(size_t v_depth_2407_, lean_object* v_keys_2408_, lean_object* v_vals_2409_, lean_object* v_i_2410_, lean_object* v_entries_2411_){
_start:
{
lean_object* v___x_2412_; uint8_t v___x_2413_; 
v___x_2412_ = lean_array_get_size(v_keys_2408_);
v___x_2413_ = lean_nat_dec_lt(v_i_2410_, v___x_2412_);
if (v___x_2413_ == 0)
{
lean_dec(v_i_2410_);
return v_entries_2411_;
}
else
{
lean_object* v_k_2414_; lean_object* v_v_2415_; size_t v___x_2416_; size_t v___x_2417_; size_t v___x_2418_; uint64_t v___x_2419_; size_t v_h_2420_; size_t v___x_2421_; lean_object* v___x_2422_; size_t v___x_2423_; size_t v___x_2424_; size_t v___x_2425_; size_t v_h_2426_; lean_object* v___x_2427_; lean_object* v___x_2428_; 
v_k_2414_ = lean_array_fget_borrowed(v_keys_2408_, v_i_2410_);
v_v_2415_ = lean_array_fget_borrowed(v_vals_2409_, v_i_2410_);
v___x_2416_ = lean_ptr_addr(v_k_2414_);
v___x_2417_ = ((size_t)3ULL);
v___x_2418_ = lean_usize_shift_right(v___x_2416_, v___x_2417_);
v___x_2419_ = lean_usize_to_uint64(v___x_2418_);
v_h_2420_ = lean_uint64_to_usize(v___x_2419_);
v___x_2421_ = ((size_t)5ULL);
v___x_2422_ = lean_unsigned_to_nat(1u);
v___x_2423_ = ((size_t)1ULL);
v___x_2424_ = lean_usize_sub(v_depth_2407_, v___x_2423_);
v___x_2425_ = lean_usize_mul(v___x_2421_, v___x_2424_);
v_h_2426_ = lean_usize_shift_right(v_h_2420_, v___x_2425_);
v___x_2427_ = lean_nat_add(v_i_2410_, v___x_2422_);
lean_dec(v_i_2410_);
lean_inc(v_v_2415_);
lean_inc(v_k_2414_);
v___x_2428_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg(v_entries_2411_, v_h_2426_, v_depth_2407_, v_k_2414_, v_v_2415_);
v_i_2410_ = v___x_2427_;
v_entries_2411_ = v___x_2428_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_2430_, lean_object* v_keys_2431_, lean_object* v_vals_2432_, lean_object* v_i_2433_, lean_object* v_entries_2434_){
_start:
{
size_t v_depth_boxed_2435_; lean_object* v_res_2436_; 
v_depth_boxed_2435_ = lean_unbox_usize(v_depth_2430_);
lean_dec(v_depth_2430_);
v_res_2436_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2___redArg(v_depth_boxed_2435_, v_keys_2431_, v_vals_2432_, v_i_2433_, v_entries_2434_);
lean_dec_ref(v_vals_2432_);
lean_dec_ref(v_keys_2431_);
return v_res_2436_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg___boxed(lean_object* v_x_2437_, lean_object* v_x_2438_, lean_object* v_x_2439_, lean_object* v_x_2440_, lean_object* v_x_2441_){
_start:
{
size_t v_x_6077__boxed_2442_; size_t v_x_6078__boxed_2443_; lean_object* v_res_2444_; 
v_x_6077__boxed_2442_ = lean_unbox_usize(v_x_2438_);
lean_dec(v_x_2438_);
v_x_6078__boxed_2443_ = lean_unbox_usize(v_x_2439_);
lean_dec(v_x_2439_);
v_res_2444_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg(v_x_2437_, v_x_6077__boxed_2442_, v_x_6078__boxed_2443_, v_x_2440_, v_x_2441_);
return v_res_2444_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0___redArg(lean_object* v_x_2445_, lean_object* v_x_2446_, lean_object* v_x_2447_){
_start:
{
size_t v___x_2448_; size_t v___x_2449_; size_t v___x_2450_; uint64_t v___x_2451_; size_t v___x_2452_; size_t v___x_2453_; lean_object* v___x_2454_; 
v___x_2448_ = lean_ptr_addr(v_x_2446_);
v___x_2449_ = ((size_t)3ULL);
v___x_2450_ = lean_usize_shift_right(v___x_2448_, v___x_2449_);
v___x_2451_ = lean_usize_to_uint64(v___x_2450_);
v___x_2452_ = lean_uint64_to_usize(v___x_2451_);
v___x_2453_ = ((size_t)1ULL);
v___x_2454_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg(v_x_2445_, v___x_2452_, v___x_2453_, v_x_2446_, v_x_2447_);
return v___x_2454_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___lam__0(lean_object* v_e_2455_, lean_object* v_ringId_2456_, lean_object* v_s_2457_){
_start:
{
lean_object* v_rings_2458_; lean_object* v_exprToRingId_2459_; lean_object* v_semirings_2460_; lean_object* v_exprToSemiringId_2461_; lean_object* v_ncRings_2462_; lean_object* v_exprToNCRingId_2463_; lean_object* v_ncSemirings_2464_; lean_object* v_exprToNCSemiringId_2465_; lean_object* v_steps_2466_; uint8_t v_reportedMaxDegreeIssue_2467_; lean_object* v___x_2469_; uint8_t v_isShared_2470_; uint8_t v_isSharedCheck_2475_; 
v_rings_2458_ = lean_ctor_get(v_s_2457_, 0);
v_exprToRingId_2459_ = lean_ctor_get(v_s_2457_, 1);
v_semirings_2460_ = lean_ctor_get(v_s_2457_, 2);
v_exprToSemiringId_2461_ = lean_ctor_get(v_s_2457_, 3);
v_ncRings_2462_ = lean_ctor_get(v_s_2457_, 4);
v_exprToNCRingId_2463_ = lean_ctor_get(v_s_2457_, 5);
v_ncSemirings_2464_ = lean_ctor_get(v_s_2457_, 6);
v_exprToNCSemiringId_2465_ = lean_ctor_get(v_s_2457_, 7);
v_steps_2466_ = lean_ctor_get(v_s_2457_, 8);
v_reportedMaxDegreeIssue_2467_ = lean_ctor_get_uint8(v_s_2457_, sizeof(void*)*9);
v_isSharedCheck_2475_ = !lean_is_exclusive(v_s_2457_);
if (v_isSharedCheck_2475_ == 0)
{
v___x_2469_ = v_s_2457_;
v_isShared_2470_ = v_isSharedCheck_2475_;
goto v_resetjp_2468_;
}
else
{
lean_inc(v_steps_2466_);
lean_inc(v_exprToNCSemiringId_2465_);
lean_inc(v_ncSemirings_2464_);
lean_inc(v_exprToNCRingId_2463_);
lean_inc(v_ncRings_2462_);
lean_inc(v_exprToSemiringId_2461_);
lean_inc(v_semirings_2460_);
lean_inc(v_exprToRingId_2459_);
lean_inc(v_rings_2458_);
lean_dec(v_s_2457_);
v___x_2469_ = lean_box(0);
v_isShared_2470_ = v_isSharedCheck_2475_;
goto v_resetjp_2468_;
}
v_resetjp_2468_:
{
lean_object* v___x_2471_; lean_object* v___x_2473_; 
v___x_2471_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0___redArg(v_exprToRingId_2459_, v_e_2455_, v_ringId_2456_);
if (v_isShared_2470_ == 0)
{
lean_ctor_set(v___x_2469_, 1, v___x_2471_);
v___x_2473_ = v___x_2469_;
goto v_reusejp_2472_;
}
else
{
lean_object* v_reuseFailAlloc_2474_; 
v_reuseFailAlloc_2474_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_2474_, 0, v_rings_2458_);
lean_ctor_set(v_reuseFailAlloc_2474_, 1, v___x_2471_);
lean_ctor_set(v_reuseFailAlloc_2474_, 2, v_semirings_2460_);
lean_ctor_set(v_reuseFailAlloc_2474_, 3, v_exprToSemiringId_2461_);
lean_ctor_set(v_reuseFailAlloc_2474_, 4, v_ncRings_2462_);
lean_ctor_set(v_reuseFailAlloc_2474_, 5, v_exprToNCRingId_2463_);
lean_ctor_set(v_reuseFailAlloc_2474_, 6, v_ncSemirings_2464_);
lean_ctor_set(v_reuseFailAlloc_2474_, 7, v_exprToNCSemiringId_2465_);
lean_ctor_set(v_reuseFailAlloc_2474_, 8, v_steps_2466_);
lean_ctor_set_uint8(v_reuseFailAlloc_2474_, sizeof(void*)*9, v_reportedMaxDegreeIssue_2467_);
v___x_2473_ = v_reuseFailAlloc_2474_;
goto v_reusejp_2472_;
}
v_reusejp_2472_:
{
return v___x_2473_;
}
}
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___closed__1(void){
_start:
{
lean_object* v___x_2477_; lean_object* v___x_2478_; 
v___x_2477_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___closed__0));
v___x_2478_ = l_Lean_stringToMessageData(v___x_2477_);
return v___x_2478_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg(lean_object* v_e_2479_, lean_object* v_a_2480_, lean_object* v_a_2481_, lean_object* v_a_2482_, lean_object* v_a_2483_, lean_object* v_a_2484_, lean_object* v_a_2485_, lean_object* v_a_2486_, lean_object* v_a_2487_){
_start:
{
lean_object* v_ringId_2492_; lean_object* v___f_2493_; lean_object* v___x_2494_; 
v_ringId_2492_ = lean_ctor_get(v_a_2480_, 0);
lean_inc(v_ringId_2492_);
lean_inc_ref(v_e_2479_);
v___f_2493_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2493_, 0, v_e_2479_);
lean_closure_set(v___f_2493_, 1, v_ringId_2492_);
v___x_2494_ = l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___redArg(v_e_2479_, v_a_2481_, v_a_2486_);
if (lean_ptr_tag(v___x_2494_) == 0)
{
lean_object* v_a_2495_; 
v_a_2495_ = lean_ctor_get(v___x_2494_, 0);
lean_inc(v_a_2495_);
lean_dec_ref_known(v___x_2494_, 1);
if (lean_obj_tag(v_a_2495_) == 1)
{
lean_object* v_val_2496_; uint8_t v___x_2497_; 
lean_dec_ref(v___f_2493_);
v_val_2496_ = lean_ctor_get(v_a_2495_, 0);
lean_inc(v_val_2496_);
lean_dec_ref_known(v_a_2495_, 1);
v___x_2497_ = lean_nat_dec_eq(v_val_2496_, v_ringId_2492_);
lean_dec(v_val_2496_);
if (v___x_2497_ == 0)
{
lean_object* v___x_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; 
v___x_2498_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___closed__1);
v___x_2499_ = l_Lean_indentExpr(v_e_2479_);
v___x_2500_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2500_, 0, v___x_2498_);
lean_ctor_set(v___x_2500_, 1, v___x_2499_);
v___x_2501_ = l_Lean_Meta_Sym_getConfig___redArg(v_a_2482_);
if (lean_ptr_tag(v___x_2501_) == 0)
{
lean_object* v_a_2502_; uint8_t v_verbose_2503_; 
v_a_2502_ = lean_ctor_get(v___x_2501_, 0);
lean_inc(v_a_2502_);
lean_dec_ref_known(v___x_2501_, 1);
v_verbose_2503_ = lean_ctor_get_uint8(v_a_2502_, 0);
lean_dec(v_a_2502_);
if (v_verbose_2503_ == 0)
{
lean_dec_ref_known(v___x_2500_, 2);
goto v___jp_2489_;
}
else
{
lean_object* v___x_2504_; 
v___x_2504_ = l_Lean_Meta_Sym_reportIssue(v___x_2500_, v_a_2482_, v_a_2483_, v_a_2484_, v_a_2485_, v_a_2486_, v_a_2487_);
if (lean_ptr_tag(v___x_2504_) == 0)
{
lean_dec_ref_known(v___x_2504_, 1);
goto v___jp_2489_;
}
else
{
return v___x_2504_;
}
}
}
else
{
lean_object* v_a_2505_; lean_object* v___x_2507_; uint8_t v_isShared_2508_; uint8_t v_isSharedCheck_2512_; 
lean_dec_ref_known(v___x_2500_, 2);
v_a_2505_ = lean_ctor_get(v___x_2501_, 0);
v_isSharedCheck_2512_ = !lean_is_exclusive(v___x_2501_);
if (v_isSharedCheck_2512_ == 0)
{
v___x_2507_ = v___x_2501_;
v_isShared_2508_ = v_isSharedCheck_2512_;
goto v_resetjp_2506_;
}
else
{
lean_inc(v_a_2505_);
lean_dec(v___x_2501_);
v___x_2507_ = lean_box(0);
v_isShared_2508_ = v_isSharedCheck_2512_;
goto v_resetjp_2506_;
}
v_resetjp_2506_:
{
lean_object* v___x_2510_; 
if (v_isShared_2508_ == 0)
{
v___x_2510_ = v___x_2507_;
goto v_reusejp_2509_;
}
else
{
lean_object* v_reuseFailAlloc_2511_; 
v_reuseFailAlloc_2511_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2511_, 0, v_a_2505_);
v___x_2510_ = v_reuseFailAlloc_2511_;
goto v_reusejp_2509_;
}
v_reusejp_2509_:
{
return v___x_2510_;
}
}
}
}
else
{
lean_dec_ref(v_e_2479_);
goto v___jp_2489_;
}
}
else
{
lean_object* v___x_2513_; lean_object* v___x_2514_; 
lean_dec(v_a_2495_);
lean_dec_ref(v_e_2479_);
v___x_2513_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
v___x_2514_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_2513_, v___f_2493_, v_a_2481_);
return v___x_2514_;
}
}
else
{
lean_object* v_a_2515_; lean_object* v___x_2517_; uint8_t v_isShared_2518_; uint8_t v_isSharedCheck_2522_; 
lean_dec_ref(v___f_2493_);
lean_dec_ref(v_e_2479_);
v_a_2515_ = lean_ctor_get(v___x_2494_, 0);
v_isSharedCheck_2522_ = !lean_is_exclusive(v___x_2494_);
if (v_isSharedCheck_2522_ == 0)
{
v___x_2517_ = v___x_2494_;
v_isShared_2518_ = v_isSharedCheck_2522_;
goto v_resetjp_2516_;
}
else
{
lean_inc(v_a_2515_);
lean_dec(v___x_2494_);
v___x_2517_ = lean_box(0);
v_isShared_2518_ = v_isSharedCheck_2522_;
goto v_resetjp_2516_;
}
v_resetjp_2516_:
{
lean_object* v___x_2520_; 
if (v_isShared_2518_ == 0)
{
v___x_2520_ = v___x_2517_;
goto v_reusejp_2519_;
}
else
{
lean_object* v_reuseFailAlloc_2521_; 
v_reuseFailAlloc_2521_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2521_, 0, v_a_2515_);
v___x_2520_ = v_reuseFailAlloc_2521_;
goto v_reusejp_2519_;
}
v_reusejp_2519_:
{
return v___x_2520_;
}
}
}
v___jp_2489_:
{
lean_object* v___x_2490_; lean_object* v___x_2491_; 
v___x_2490_ = lean_box(0);
v___x_2491_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2491_, 0, v___x_2490_);
return v___x_2491_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___boxed(lean_object* v_e_2523_, lean_object* v_a_2524_, lean_object* v_a_2525_, lean_object* v_a_2526_, lean_object* v_a_2527_, lean_object* v_a_2528_, lean_object* v_a_2529_, lean_object* v_a_2530_, lean_object* v_a_2531_, lean_object* v_a_2532_){
_start:
{
lean_object* v_res_2533_; 
v_res_2533_ = l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg(v_e_2523_, v_a_2524_, v_a_2525_, v_a_2526_, v_a_2527_, v_a_2528_, v_a_2529_, v_a_2530_, v_a_2531_);
lean_dec(v_a_2531_);
lean_dec_ref(v_a_2530_);
lean_dec(v_a_2529_);
lean_dec_ref(v_a_2528_);
lean_dec(v_a_2527_);
lean_dec_ref(v_a_2526_);
lean_dec(v_a_2525_);
lean_dec_ref(v_a_2524_);
return v_res_2533_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermRingId(lean_object* v_e_2534_, lean_object* v_a_2535_, lean_object* v_a_2536_, lean_object* v_a_2537_, lean_object* v_a_2538_, lean_object* v_a_2539_, lean_object* v_a_2540_, lean_object* v_a_2541_, lean_object* v_a_2542_, lean_object* v_a_2543_, lean_object* v_a_2544_, lean_object* v_a_2545_){
_start:
{
lean_object* v___x_2547_; 
v___x_2547_ = l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg(v_e_2534_, v_a_2535_, v_a_2536_, v_a_2540_, v_a_2541_, v_a_2542_, v_a_2543_, v_a_2544_, v_a_2545_);
return v___x_2547_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___boxed(lean_object* v_e_2548_, lean_object* v_a_2549_, lean_object* v_a_2550_, lean_object* v_a_2551_, lean_object* v_a_2552_, lean_object* v_a_2553_, lean_object* v_a_2554_, lean_object* v_a_2555_, lean_object* v_a_2556_, lean_object* v_a_2557_, lean_object* v_a_2558_, lean_object* v_a_2559_, lean_object* v_a_2560_){
_start:
{
lean_object* v_res_2561_; 
v_res_2561_ = l_Lean_Meta_Grind_Arith_CommRing_setTermRingId(v_e_2548_, v_a_2549_, v_a_2550_, v_a_2551_, v_a_2552_, v_a_2553_, v_a_2554_, v_a_2555_, v_a_2556_, v_a_2557_, v_a_2558_, v_a_2559_);
lean_dec(v_a_2559_);
lean_dec_ref(v_a_2558_);
lean_dec(v_a_2557_);
lean_dec_ref(v_a_2556_);
lean_dec(v_a_2555_);
lean_dec_ref(v_a_2554_);
lean_dec(v_a_2553_);
lean_dec_ref(v_a_2552_);
lean_dec(v_a_2551_);
lean_dec(v_a_2550_);
lean_dec_ref(v_a_2549_);
return v_res_2561_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0(lean_object* v_00_u03b2_2562_, lean_object* v_x_2563_, lean_object* v_x_2564_, lean_object* v_x_2565_){
_start:
{
lean_object* v___x_2566_; 
v___x_2566_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0___redArg(v_x_2563_, v_x_2564_, v_x_2565_);
return v___x_2566_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0(lean_object* v_00_u03b2_2567_, lean_object* v_x_2568_, size_t v_x_2569_, size_t v_x_2570_, lean_object* v_x_2571_, lean_object* v_x_2572_){
_start:
{
lean_object* v___x_2573_; 
v___x_2573_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg(v_x_2568_, v_x_2569_, v_x_2570_, v_x_2571_, v_x_2572_);
return v___x_2573_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2574_, lean_object* v_x_2575_, lean_object* v_x_2576_, lean_object* v_x_2577_, lean_object* v_x_2578_, lean_object* v_x_2579_){
_start:
{
size_t v_x_6365__boxed_2580_; size_t v_x_6366__boxed_2581_; lean_object* v_res_2582_; 
v_x_6365__boxed_2580_ = lean_unbox_usize(v_x_2576_);
lean_dec(v_x_2576_);
v_x_6366__boxed_2581_ = lean_unbox_usize(v_x_2577_);
lean_dec(v_x_2577_);
v_res_2582_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0(v_00_u03b2_2574_, v_x_2575_, v_x_6365__boxed_2580_, v_x_6366__boxed_2581_, v_x_2578_, v_x_2579_);
return v_res_2582_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2583_, lean_object* v_n_2584_, lean_object* v_k_2585_, lean_object* v_v_2586_){
_start:
{
lean_object* v___x_2587_; 
v___x_2587_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1___redArg(v_n_2584_, v_k_2585_, v_v_2586_);
return v___x_2587_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_2588_, size_t v_depth_2589_, lean_object* v_keys_2590_, lean_object* v_vals_2591_, lean_object* v_heq_2592_, lean_object* v_i_2593_, lean_object* v_entries_2594_){
_start:
{
lean_object* v___x_2595_; 
v___x_2595_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2___redArg(v_depth_2589_, v_keys_2590_, v_vals_2591_, v_i_2593_, v_entries_2594_);
return v___x_2595_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_2596_, lean_object* v_depth_2597_, lean_object* v_keys_2598_, lean_object* v_vals_2599_, lean_object* v_heq_2600_, lean_object* v_i_2601_, lean_object* v_entries_2602_){
_start:
{
size_t v_depth_boxed_2603_; lean_object* v_res_2604_; 
v_depth_boxed_2603_ = lean_unbox_usize(v_depth_2597_);
lean_dec(v_depth_2597_);
v_res_2604_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2(v_00_u03b2_2596_, v_depth_boxed_2603_, v_keys_2598_, v_vals_2599_, v_heq_2600_, v_i_2601_, v_entries_2602_);
lean_dec_ref(v_vals_2599_);
lean_dec_ref(v_keys_2598_);
return v_res_2604_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_2605_, lean_object* v_x_2606_, lean_object* v_x_2607_, lean_object* v_x_2608_, lean_object* v_x_2609_){
_start:
{
lean_object* v___x_2610_; 
v___x_2610_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1_spec__2___redArg(v_x_2606_, v_x_2607_, v_x_2608_, v_x_2609_);
return v___x_2610_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__0(lean_object* v_e_2611_, lean_object* v___f_2612_, lean_object* v___f_2613_, lean_object* v_size_2614_, lean_object* v_s_2615_){
_start:
{
lean_object* v_vars_2616_; lean_object* v_varMap_2617_; lean_object* v_denote_2618_; lean_object* v_natCastSet_2619_; lean_object* v_natCasts_2620_; uint8_t v_hasIntCast_2621_; lean_object* v___x_2623_; uint8_t v_isShared_2624_; uint8_t v_isSharedCheck_2630_; 
v_vars_2616_ = lean_ctor_get(v_s_2615_, 0);
v_varMap_2617_ = lean_ctor_get(v_s_2615_, 1);
v_denote_2618_ = lean_ctor_get(v_s_2615_, 2);
v_natCastSet_2619_ = lean_ctor_get(v_s_2615_, 3);
v_natCasts_2620_ = lean_ctor_get(v_s_2615_, 4);
v_hasIntCast_2621_ = lean_ctor_get_uint8(v_s_2615_, sizeof(void*)*5);
v_isSharedCheck_2630_ = !lean_is_exclusive(v_s_2615_);
if (v_isSharedCheck_2630_ == 0)
{
v___x_2623_ = v_s_2615_;
v_isShared_2624_ = v_isSharedCheck_2630_;
goto v_resetjp_2622_;
}
else
{
lean_inc(v_natCasts_2620_);
lean_inc(v_natCastSet_2619_);
lean_inc(v_denote_2618_);
lean_inc(v_varMap_2617_);
lean_inc(v_vars_2616_);
lean_dec(v_s_2615_);
v___x_2623_ = lean_box(0);
v_isShared_2624_ = v_isSharedCheck_2630_;
goto v_resetjp_2622_;
}
v_resetjp_2622_:
{
lean_object* v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2628_; 
lean_inc_ref(v_e_2611_);
v___x_2625_ = l_Lean_PersistentArray_push___redArg(v_vars_2616_, v_e_2611_);
v___x_2626_ = l_Lean_PersistentHashMap_insert___redArg(v___f_2612_, v___f_2613_, v_varMap_2617_, v_e_2611_, v_size_2614_);
if (v_isShared_2624_ == 0)
{
lean_ctor_set(v___x_2623_, 1, v___x_2626_);
lean_ctor_set(v___x_2623_, 0, v___x_2625_);
v___x_2628_ = v___x_2623_;
goto v_reusejp_2627_;
}
else
{
lean_object* v_reuseFailAlloc_2629_; 
v_reuseFailAlloc_2629_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2629_, 0, v___x_2625_);
lean_ctor_set(v_reuseFailAlloc_2629_, 1, v___x_2626_);
lean_ctor_set(v_reuseFailAlloc_2629_, 2, v_denote_2618_);
lean_ctor_set(v_reuseFailAlloc_2629_, 3, v_natCastSet_2619_);
lean_ctor_set(v_reuseFailAlloc_2629_, 4, v_natCasts_2620_);
lean_ctor_set_uint8(v_reuseFailAlloc_2629_, sizeof(void*)*5, v_hasIntCast_2621_);
v___x_2628_ = v_reuseFailAlloc_2629_;
goto v_reusejp_2627_;
}
v_reusejp_2627_:
{
return v___x_2628_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__1(lean_object* v_toPure_2631_, lean_object* v_size_2632_, lean_object* v_____r_2633_){
_start:
{
lean_object* v___x_2634_; 
v___x_2634_ = lean_apply_2(v_toPure_2631_, lean_box(0), v_size_2632_);
return v___x_2634_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__2(lean_object* v_e_2635_, lean_object* v_inst_2636_, lean_object* v_toBind_2637_, lean_object* v___f_2638_, lean_object* v_____r_2639_){
_start:
{
lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; 
v___x_2640_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
v___x_2641_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_SolverExtension_markTerm___boxed), 14, 3);
lean_closure_set(v___x_2641_, 0, lean_box(0));
lean_closure_set(v___x_2641_, 1, v___x_2640_);
lean_closure_set(v___x_2641_, 2, v_e_2635_);
v___x_2642_ = lean_apply_2(v_inst_2636_, lean_box(0), v___x_2641_);
v___x_2643_ = lean_apply_4(v_toBind_2637_, lean_box(0), lean_box(0), v___x_2642_, v___f_2638_);
return v___x_2643_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__3(lean_object* v_inst_2644_, lean_object* v_e_2645_, lean_object* v_toBind_2646_, lean_object* v___f_2647_, lean_object* v_____r_2648_){
_start:
{
lean_object* v___x_2649_; lean_object* v___x_2650_; 
v___x_2649_ = lean_apply_1(v_inst_2644_, v_e_2645_);
v___x_2650_ = lean_apply_4(v_toBind_2646_, lean_box(0), lean_box(0), v___x_2649_, v___f_2647_);
return v___x_2650_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__4(lean_object* v___f_2651_, lean_object* v___f_2652_, lean_object* v_e_2653_, lean_object* v_toPure_2654_, lean_object* v_inst_2655_, lean_object* v_toBind_2656_, lean_object* v_inst_2657_, lean_object* v_modifyRingState_2658_, lean_object* v_s_2659_){
_start:
{
lean_object* v_vars_2660_; lean_object* v_varMap_2661_; lean_object* v___x_2662_; 
v_vars_2660_ = lean_ctor_get(v_s_2659_, 0);
lean_inc_ref(v_vars_2660_);
v_varMap_2661_ = lean_ctor_get(v_s_2659_, 1);
lean_inc_ref(v_varMap_2661_);
lean_dec_ref(v_s_2659_);
lean_inc_ref(v_e_2653_);
lean_inc_ref(v___f_2652_);
lean_inc_ref(v___f_2651_);
v___x_2662_ = l_Lean_PersistentHashMap_find_x3f___redArg(v___f_2651_, v___f_2652_, v_varMap_2661_, v_e_2653_);
lean_dec_ref(v_varMap_2661_);
if (lean_obj_tag(v___x_2662_) == 1)
{
lean_object* v_val_2663_; lean_object* v___x_2664_; 
lean_dec_ref(v_vars_2660_);
lean_dec(v_modifyRingState_2658_);
lean_dec(v_inst_2657_);
lean_dec(v_toBind_2656_);
lean_dec(v_inst_2655_);
lean_dec_ref(v_e_2653_);
lean_dec_ref(v___f_2652_);
lean_dec_ref(v___f_2651_);
v_val_2663_ = lean_ctor_get(v___x_2662_, 0);
lean_inc(v_val_2663_);
lean_dec_ref_known(v___x_2662_, 1);
v___x_2664_ = lean_apply_2(v_toPure_2654_, lean_box(0), v_val_2663_);
return v___x_2664_;
}
else
{
lean_object* v_size_2665_; lean_object* v___f_2666_; lean_object* v___f_2667_; lean_object* v___f_2668_; lean_object* v___f_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; 
lean_dec(v___x_2662_);
v_size_2665_ = lean_ctor_get(v_vars_2660_, 2);
lean_inc_n(v_size_2665_, 2);
lean_dec_ref(v_vars_2660_);
lean_inc_ref_n(v_e_2653_, 2);
v___f_2666_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__0), 5, 4);
lean_closure_set(v___f_2666_, 0, v_e_2653_);
lean_closure_set(v___f_2666_, 1, v___f_2651_);
lean_closure_set(v___f_2666_, 2, v___f_2652_);
lean_closure_set(v___f_2666_, 3, v_size_2665_);
v___f_2667_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2667_, 0, v_toPure_2654_);
lean_closure_set(v___f_2667_, 1, v_size_2665_);
lean_inc_n(v_toBind_2656_, 2);
v___f_2668_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__2), 5, 4);
lean_closure_set(v___f_2668_, 0, v_e_2653_);
lean_closure_set(v___f_2668_, 1, v_inst_2655_);
lean_closure_set(v___f_2668_, 2, v_toBind_2656_);
lean_closure_set(v___f_2668_, 3, v___f_2667_);
v___f_2669_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__3), 5, 4);
lean_closure_set(v___f_2669_, 0, v_inst_2657_);
lean_closure_set(v___f_2669_, 1, v_e_2653_);
lean_closure_set(v___f_2669_, 2, v_toBind_2656_);
lean_closure_set(v___f_2669_, 3, v___f_2668_);
v___x_2670_ = lean_apply_1(v_modifyRingState_2658_, v___f_2666_);
v___x_2671_ = lean_apply_4(v_toBind_2656_, lean_box(0), lean_box(0), v___x_2670_, v___f_2669_);
return v___x_2671_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg(lean_object* v_inst_2674_, lean_object* v_inst_2675_, lean_object* v_inst_2676_, lean_object* v_inst_2677_, lean_object* v_e_2678_){
_start:
{
lean_object* v_toApplicative_2679_; lean_object* v_toBind_2680_; lean_object* v_getRingState_2681_; lean_object* v_modifyRingState_2682_; lean_object* v_toPure_2683_; lean_object* v___f_2684_; lean_object* v___f_2685_; lean_object* v___f_2686_; lean_object* v___x_2687_; 
v_toApplicative_2679_ = lean_ctor_get(v_inst_2675_, 0);
lean_inc_ref(v_toApplicative_2679_);
v_toBind_2680_ = lean_ctor_get(v_inst_2675_, 1);
lean_inc_n(v_toBind_2680_, 2);
lean_dec_ref(v_inst_2675_);
v_getRingState_2681_ = lean_ctor_get(v_inst_2676_, 0);
lean_inc(v_getRingState_2681_);
v_modifyRingState_2682_ = lean_ctor_get(v_inst_2676_, 1);
lean_inc(v_modifyRingState_2682_);
lean_dec_ref(v_inst_2676_);
v_toPure_2683_ = lean_ctor_get(v_toApplicative_2679_, 1);
lean_inc(v_toPure_2683_);
lean_dec_ref(v_toApplicative_2679_);
v___f_2684_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___closed__0));
v___f_2685_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___closed__1));
v___f_2686_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__4), 9, 8);
lean_closure_set(v___f_2686_, 0, v___f_2684_);
lean_closure_set(v___f_2686_, 1, v___f_2685_);
lean_closure_set(v___f_2686_, 2, v_e_2678_);
lean_closure_set(v___f_2686_, 3, v_toPure_2683_);
lean_closure_set(v___f_2686_, 4, v_inst_2674_);
lean_closure_set(v___f_2686_, 5, v_toBind_2680_);
lean_closure_set(v___f_2686_, 6, v_inst_2677_);
lean_closure_set(v___f_2686_, 7, v_modifyRingState_2682_);
v___x_2687_ = lean_apply_4(v_toBind_2680_, lean_box(0), lean_box(0), v_getRingState_2681_, v___f_2686_);
return v___x_2687_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore(lean_object* v_m_2688_, lean_object* v_inst_2689_, lean_object* v_inst_2690_, lean_object* v_inst_2691_, lean_object* v_inst_2692_, lean_object* v_e_2693_){
_start:
{
lean_object* v___x_2694_; 
v___x_2694_ = l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg(v_inst_2689_, v_inst_2690_, v_inst_2691_, v_inst_2692_, v_e_2693_);
return v___x_2694_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___lam__0(lean_object* v_e_2695_, lean_object* v___y_2696_, lean_object* v___y_2697_, lean_object* v___y_2698_, lean_object* v___y_2699_, lean_object* v___y_2700_, lean_object* v___y_2701_, lean_object* v___y_2702_, lean_object* v___y_2703_, lean_object* v___y_2704_, lean_object* v___y_2705_, lean_object* v___y_2706_){
_start:
{
lean_object* v___x_2708_; 
v___x_2708_ = l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg(v_e_2695_, v___y_2696_, v___y_2697_, v___y_2701_, v___y_2702_, v___y_2703_, v___y_2704_, v___y_2705_, v___y_2706_);
return v___x_2708_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___lam__0___boxed(lean_object* v_e_2709_, lean_object* v___y_2710_, lean_object* v___y_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_, lean_object* v___y_2714_, lean_object* v___y_2715_, lean_object* v___y_2716_, lean_object* v___y_2717_, lean_object* v___y_2718_, lean_object* v___y_2719_, lean_object* v___y_2720_, lean_object* v___y_2721_){
_start:
{
lean_object* v_res_2722_; 
v_res_2722_ = l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___lam__0(v_e_2709_, v___y_2710_, v___y_2711_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_, v___y_2716_, v___y_2717_, v___y_2718_, v___y_2719_, v___y_2720_);
lean_dec(v___y_2720_);
lean_dec_ref(v___y_2719_);
lean_dec(v___y_2718_);
lean_dec_ref(v___y_2717_);
lean_dec(v___y_2716_);
lean_dec_ref(v___y_2715_);
lean_dec(v___y_2714_);
lean_dec_ref(v___y_2713_);
lean_dec(v___y_2712_);
lean_dec(v___y_2711_);
lean_dec_ref(v___y_2710_);
return v_res_2722_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2726_; lean_object* v___x_2727_; 
v___x_2726_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__0));
v___x_2727_ = l_Lean_stringToMessageData(v___x_2726_);
return v___x_2727_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0(lean_object* v___x_2728_, lean_object* v___x_2729_, lean_object* v___f_2730_, lean_object* v___x_2731_, lean_object* v___f_2732_, lean_object* v_e_2733_, lean_object* v___y_2734_, lean_object* v___y_2735_, lean_object* v___y_2736_, lean_object* v___y_2737_, lean_object* v___y_2738_, lean_object* v___y_2739_, lean_object* v___y_2740_, lean_object* v___y_2741_, lean_object* v___y_2742_, lean_object* v___y_2743_, lean_object* v___y_2744_){
_start:
{
lean_object* v___x_2746_; 
v___x_2746_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_e_2733_, v___y_2735_);
if (lean_ptr_tag(v___x_2746_) == 0)
{
lean_object* v_a_2747_; uint8_t v___x_2748_; 
v_a_2747_ = lean_ctor_get(v___x_2746_, 0);
lean_inc(v_a_2747_);
lean_dec_ref_known(v___x_2746_, 1);
v___x_2748_ = lean_unbox(v_a_2747_);
lean_dec(v_a_2747_);
if (v___x_2748_ == 0)
{
lean_object* v___x_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; lean_object* v___x_1339__overap_2752_; lean_object* v___x_2753_; 
v___x_2749_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__1);
lean_inc_ref(v_e_2733_);
v___x_2750_ = l_Lean_indentExpr(v_e_2733_);
v___x_2751_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2751_, 0, v___x_2749_);
lean_ctor_set(v___x_2751_, 1, v___x_2750_);
lean_inc_ref(v___x_2728_);
v___x_1339__overap_2752_ = l_Lean_throwError___redArg(v___x_2728_, v___x_2729_, v___x_2751_);
lean_inc(v___y_2744_);
lean_inc_ref(v___y_2743_);
lean_inc(v___y_2742_);
lean_inc_ref(v___y_2741_);
lean_inc(v___y_2740_);
lean_inc_ref(v___y_2739_);
lean_inc(v___y_2738_);
lean_inc_ref(v___y_2737_);
lean_inc(v___y_2736_);
lean_inc(v___y_2735_);
lean_inc_ref(v___y_2734_);
v___x_2753_ = lean_apply_12(v___x_1339__overap_2752_, v___y_2734_, v___y_2735_, v___y_2736_, v___y_2737_, v___y_2738_, v___y_2739_, v___y_2740_, v___y_2741_, v___y_2742_, v___y_2743_, v___y_2744_, lean_box(0));
if (lean_obj_tag(v___x_2753_) == 0)
{
lean_object* v___x_1342__overap_2754_; lean_object* v___x_2755_; 
lean_dec_ref_known(v___x_2753_, 1);
v___x_1342__overap_2754_ = l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg(v___f_2730_, v___x_2728_, v___x_2731_, v___f_2732_, v_e_2733_);
lean_inc(v___y_2744_);
lean_inc_ref(v___y_2743_);
lean_inc(v___y_2742_);
lean_inc_ref(v___y_2741_);
lean_inc(v___y_2740_);
lean_inc_ref(v___y_2739_);
lean_inc(v___y_2738_);
lean_inc_ref(v___y_2737_);
lean_inc(v___y_2736_);
lean_inc(v___y_2735_);
lean_inc_ref(v___y_2734_);
v___x_2755_ = lean_apply_12(v___x_1342__overap_2754_, v___y_2734_, v___y_2735_, v___y_2736_, v___y_2737_, v___y_2738_, v___y_2739_, v___y_2740_, v___y_2741_, v___y_2742_, v___y_2743_, v___y_2744_, lean_box(0));
return v___x_2755_;
}
else
{
lean_object* v_a_2756_; lean_object* v___x_2758_; uint8_t v_isShared_2759_; uint8_t v_isSharedCheck_2763_; 
lean_dec_ref(v_e_2733_);
lean_dec_ref(v___f_2732_);
lean_dec_ref(v___x_2731_);
lean_dec(v___f_2730_);
lean_dec_ref(v___x_2728_);
v_a_2756_ = lean_ctor_get(v___x_2753_, 0);
v_isSharedCheck_2763_ = !lean_is_exclusive(v___x_2753_);
if (v_isSharedCheck_2763_ == 0)
{
v___x_2758_ = v___x_2753_;
v_isShared_2759_ = v_isSharedCheck_2763_;
goto v_resetjp_2757_;
}
else
{
lean_inc(v_a_2756_);
lean_dec(v___x_2753_);
v___x_2758_ = lean_box(0);
v_isShared_2759_ = v_isSharedCheck_2763_;
goto v_resetjp_2757_;
}
v_resetjp_2757_:
{
lean_object* v___x_2761_; 
if (v_isShared_2759_ == 0)
{
v___x_2761_ = v___x_2758_;
goto v_reusejp_2760_;
}
else
{
lean_object* v_reuseFailAlloc_2762_; 
v_reuseFailAlloc_2762_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2762_, 0, v_a_2756_);
v___x_2761_ = v_reuseFailAlloc_2762_;
goto v_reusejp_2760_;
}
v_reusejp_2760_:
{
return v___x_2761_;
}
}
}
}
else
{
lean_object* v___x_1346__overap_2764_; lean_object* v___x_2765_; 
lean_dec_ref(v___x_2729_);
v___x_1346__overap_2764_ = l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg(v___f_2730_, v___x_2728_, v___x_2731_, v___f_2732_, v_e_2733_);
lean_inc(v___y_2744_);
lean_inc_ref(v___y_2743_);
lean_inc(v___y_2742_);
lean_inc_ref(v___y_2741_);
lean_inc(v___y_2740_);
lean_inc_ref(v___y_2739_);
lean_inc(v___y_2738_);
lean_inc_ref(v___y_2737_);
lean_inc(v___y_2736_);
lean_inc(v___y_2735_);
lean_inc_ref(v___y_2734_);
v___x_2765_ = lean_apply_12(v___x_1346__overap_2764_, v___y_2734_, v___y_2735_, v___y_2736_, v___y_2737_, v___y_2738_, v___y_2739_, v___y_2740_, v___y_2741_, v___y_2742_, v___y_2743_, v___y_2744_, lean_box(0));
return v___x_2765_;
}
}
else
{
lean_object* v_a_2766_; lean_object* v___x_2768_; uint8_t v_isShared_2769_; uint8_t v_isSharedCheck_2773_; 
lean_dec_ref(v_e_2733_);
lean_dec_ref(v___f_2732_);
lean_dec_ref(v___x_2731_);
lean_dec(v___f_2730_);
lean_dec_ref(v___x_2729_);
lean_dec_ref(v___x_2728_);
v_a_2766_ = lean_ctor_get(v___x_2746_, 0);
v_isSharedCheck_2773_ = !lean_is_exclusive(v___x_2746_);
if (v_isSharedCheck_2773_ == 0)
{
v___x_2768_ = v___x_2746_;
v_isShared_2769_ = v_isSharedCheck_2773_;
goto v_resetjp_2767_;
}
else
{
lean_inc(v_a_2766_);
lean_dec(v___x_2746_);
v___x_2768_ = lean_box(0);
v_isShared_2769_ = v_isSharedCheck_2773_;
goto v_resetjp_2767_;
}
v_resetjp_2767_:
{
lean_object* v___x_2771_; 
if (v_isShared_2769_ == 0)
{
v___x_2771_ = v___x_2768_;
goto v_reusejp_2770_;
}
else
{
lean_object* v_reuseFailAlloc_2772_; 
v_reuseFailAlloc_2772_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2772_, 0, v_a_2766_);
v___x_2771_ = v_reuseFailAlloc_2772_;
goto v_reusejp_2770_;
}
v_reusejp_2770_:
{
return v___x_2771_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___boxed(lean_object** _args){
lean_object* v___x_2774_ = _args[0];
lean_object* v___x_2775_ = _args[1];
lean_object* v___f_2776_ = _args[2];
lean_object* v___x_2777_ = _args[3];
lean_object* v___f_2778_ = _args[4];
lean_object* v_e_2779_ = _args[5];
lean_object* v___y_2780_ = _args[6];
lean_object* v___y_2781_ = _args[7];
lean_object* v___y_2782_ = _args[8];
lean_object* v___y_2783_ = _args[9];
lean_object* v___y_2784_ = _args[10];
lean_object* v___y_2785_ = _args[11];
lean_object* v___y_2786_ = _args[12];
lean_object* v___y_2787_ = _args[13];
lean_object* v___y_2788_ = _args[14];
lean_object* v___y_2789_ = _args[15];
lean_object* v___y_2790_ = _args[16];
lean_object* v___y_2791_ = _args[17];
_start:
{
lean_object* v_res_2792_; 
v_res_2792_ = l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0(v___x_2774_, v___x_2775_, v___f_2776_, v___x_2777_, v___f_2778_, v_e_2779_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_, v___y_2785_, v___y_2786_, v___y_2787_, v___y_2788_, v___y_2789_, v___y_2790_);
lean_dec(v___y_2790_);
lean_dec_ref(v___y_2789_);
lean_dec(v___y_2788_);
lean_dec_ref(v___y_2787_);
lean_dec(v___y_2786_);
lean_dec_ref(v___y_2785_);
lean_dec(v___y_2784_);
lean_dec_ref(v___y_2783_);
lean_dec(v___y_2782_);
lean_dec(v___y_2781_);
lean_dec_ref(v___y_2780_);
return v_res_2792_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__0(void){
_start:
{
lean_object* v___x_2793_; 
v___x_2793_ = l_instMonadEIO___redArg();
return v___x_2793_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__1(void){
_start:
{
lean_object* v___x_2794_; lean_object* v___x_2795_; 
v___x_2794_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__0, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__0_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__0);
v___x_2795_ = l_StateRefT_x27_instMonad___redArg(v___x_2794_);
return v___x_2795_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__7(void){
_start:
{
lean_object* v___x_2801_; lean_object* v___f_2802_; 
v___x_2801_ = l_Lean_instMonadExceptOfExceptionCoreM;
v___f_2802_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2802_, 0, v___x_2801_);
return v___f_2802_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__8(void){
_start:
{
lean_object* v___x_2803_; lean_object* v___f_2804_; 
v___x_2803_ = l_Lean_instMonadExceptOfExceptionCoreM;
v___f_2804_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2804_, 0, v___x_2803_);
return v___f_2804_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9(void){
_start:
{
lean_object* v___f_2805_; lean_object* v___f_2806_; lean_object* v___x_2807_; 
v___f_2805_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__8, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__8_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__8);
v___f_2806_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__7, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__7_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__7);
v___x_2807_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2807_, 0, v___f_2806_);
lean_ctor_set(v___x_2807_, 1, v___f_2805_);
return v___x_2807_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__10(void){
_start:
{
lean_object* v___x_2808_; lean_object* v___f_2809_; 
v___x_2808_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9);
v___f_2809_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2809_, 0, v___x_2808_);
return v___f_2809_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__11(void){
_start:
{
lean_object* v___x_2810_; lean_object* v___f_2811_; 
v___x_2810_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9);
v___f_2811_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2811_, 0, v___x_2810_);
return v___f_2811_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12(void){
_start:
{
lean_object* v___f_2812_; lean_object* v___f_2813_; lean_object* v___x_2814_; 
v___f_2812_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__11, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__11_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__11);
v___f_2813_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__10, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__10_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__10);
v___x_2814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2814_, 0, v___f_2813_);
lean_ctor_set(v___x_2814_, 1, v___f_2812_);
return v___x_2814_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__13(void){
_start:
{
lean_object* v___x_2815_; lean_object* v___f_2816_; 
v___x_2815_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12);
v___f_2816_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2816_, 0, v___x_2815_);
return v___f_2816_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__14(void){
_start:
{
lean_object* v___x_2817_; lean_object* v___f_2818_; 
v___x_2817_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12);
v___f_2818_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2818_, 0, v___x_2817_);
return v___f_2818_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15(void){
_start:
{
lean_object* v___f_2819_; lean_object* v___f_2820_; lean_object* v___x_2821_; 
v___f_2819_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__14, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__14_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__14);
v___f_2820_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__13, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__13_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__13);
v___x_2821_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2821_, 0, v___f_2820_);
lean_ctor_set(v___x_2821_, 1, v___f_2819_);
return v___x_2821_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__16(void){
_start:
{
lean_object* v___x_2822_; lean_object* v___f_2823_; 
v___x_2822_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15);
v___f_2823_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2823_, 0, v___x_2822_);
return v___f_2823_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__17(void){
_start:
{
lean_object* v___x_2824_; lean_object* v___f_2825_; 
v___x_2824_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15);
v___f_2825_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2825_, 0, v___x_2824_);
return v___f_2825_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18(void){
_start:
{
lean_object* v___f_2826_; lean_object* v___f_2827_; lean_object* v___x_2828_; 
v___f_2826_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__17, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__17_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__17);
v___f_2827_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__16, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__16_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__16);
v___x_2828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2828_, 0, v___f_2827_);
lean_ctor_set(v___x_2828_, 1, v___f_2826_);
return v___x_2828_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__19(void){
_start:
{
lean_object* v___x_2829_; lean_object* v___f_2830_; 
v___x_2829_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18);
v___f_2830_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2830_, 0, v___x_2829_);
return v___f_2830_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__20(void){
_start:
{
lean_object* v___x_2831_; lean_object* v___f_2832_; 
v___x_2831_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18);
v___f_2832_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2832_, 0, v___x_2831_);
return v___f_2832_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21(void){
_start:
{
lean_object* v___f_2833_; lean_object* v___f_2834_; lean_object* v___x_2835_; 
v___f_2833_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__20, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__20_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__20);
v___f_2834_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__19, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__19_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__19);
v___x_2835_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2835_, 0, v___f_2834_);
lean_ctor_set(v___x_2835_, 1, v___f_2833_);
return v___x_2835_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__22(void){
_start:
{
lean_object* v___x_2836_; lean_object* v___f_2837_; 
v___x_2836_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21);
v___f_2837_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2837_, 0, v___x_2836_);
return v___f_2837_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__23(void){
_start:
{
lean_object* v___x_2838_; lean_object* v___f_2839_; 
v___x_2838_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21);
v___f_2839_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2839_, 0, v___x_2838_);
return v___f_2839_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24(void){
_start:
{
lean_object* v___f_2840_; lean_object* v___f_2841_; lean_object* v___x_2842_; 
v___f_2840_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__23, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__23_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__23);
v___f_2841_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__22, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__22_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__22);
v___x_2842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2842_, 0, v___f_2841_);
lean_ctor_set(v___x_2842_, 1, v___f_2840_);
return v___x_2842_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__25(void){
_start:
{
lean_object* v___x_2843_; lean_object* v___f_2844_; 
v___x_2843_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24);
v___f_2844_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2844_, 0, v___x_2843_);
return v___f_2844_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__26(void){
_start:
{
lean_object* v___x_2845_; lean_object* v___f_2846_; 
v___x_2845_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24);
v___f_2846_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2846_, 0, v___x_2845_);
return v___f_2846_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27(void){
_start:
{
lean_object* v___f_2847_; lean_object* v___f_2848_; lean_object* v___x_2849_; 
v___f_2847_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__26, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__26_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__26);
v___f_2848_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__25, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__25_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__25);
v___x_2849_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2849_, 0, v___f_2848_);
lean_ctor_set(v___x_2849_, 1, v___f_2847_);
return v___x_2849_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__28(void){
_start:
{
lean_object* v___x_2850_; lean_object* v___f_2851_; 
v___x_2850_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27);
v___f_2851_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2851_, 0, v___x_2850_);
return v___f_2851_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__29(void){
_start:
{
lean_object* v___x_2852_; lean_object* v___f_2853_; 
v___x_2852_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27);
v___f_2853_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2853_, 0, v___x_2852_);
return v___f_2853_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30(void){
_start:
{
lean_object* v___f_2854_; lean_object* v___f_2855_; lean_object* v___x_2856_; 
v___f_2854_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__29, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__29_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__29);
v___f_2855_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__28, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__28_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__28);
v___x_2856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2856_, 0, v___f_2855_);
lean_ctor_set(v___x_2856_, 1, v___f_2854_);
return v___x_2856_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__31(void){
_start:
{
lean_object* v___x_2857_; lean_object* v___f_2858_; 
v___x_2857_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30);
v___f_2858_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2858_, 0, v___x_2857_);
return v___f_2858_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__32(void){
_start:
{
lean_object* v___x_2859_; lean_object* v___f_2860_; 
v___x_2859_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30);
v___f_2860_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2860_, 0, v___x_2859_);
return v___f_2860_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__33(void){
_start:
{
lean_object* v___f_2861_; lean_object* v___f_2862_; lean_object* v___x_2863_; 
v___f_2861_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__32, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__32_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__32);
v___f_2862_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__31, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__31_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__31);
v___x_2863_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2863_, 0, v___f_2862_);
lean_ctor_set(v___x_2863_, 1, v___f_2861_);
return v___x_2863_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__37(void){
_start:
{
lean_object* v___x_2867_; lean_object* v___x_2868_; lean_object* v___x_2869_; lean_object* v___x_2870_; 
v___x_2867_ = l_Lean_Core_instMonadQuotationCoreM;
v___x_2868_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36));
v___x_2869_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__35));
v___x_2870_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_2869_, v___x_2868_, v___x_2867_);
return v___x_2870_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__38(void){
_start:
{
lean_object* v___x_2871_; lean_object* v___f_2872_; lean_object* v___f_2873_; lean_object* v___x_2874_; 
v___x_2871_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__37, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__37_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__37);
v___f_2872_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2873_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__34));
v___x_2874_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2873_, v___f_2872_, v___x_2871_);
return v___x_2874_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__39(void){
_start:
{
lean_object* v___x_2875_; lean_object* v___x_2876_; lean_object* v___x_2877_; lean_object* v___x_2878_; 
v___x_2875_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__38, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__38_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__38);
v___x_2876_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36));
v___x_2877_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__35));
v___x_2878_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_2877_, v___x_2876_, v___x_2875_);
return v___x_2878_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__40(void){
_start:
{
lean_object* v___x_2879_; lean_object* v___f_2880_; lean_object* v___f_2881_; lean_object* v___x_2882_; 
v___x_2879_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__39, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__39_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__39);
v___f_2880_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2881_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__34));
v___x_2882_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2881_, v___f_2880_, v___x_2879_);
return v___x_2882_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__41(void){
_start:
{
lean_object* v___x_2883_; lean_object* v___x_2884_; lean_object* v___x_2885_; lean_object* v___x_2886_; 
v___x_2883_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__40, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__40_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__40);
v___x_2884_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36));
v___x_2885_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__35));
v___x_2886_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_2885_, v___x_2884_, v___x_2883_);
return v___x_2886_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__42(void){
_start:
{
lean_object* v___x_2887_; lean_object* v___f_2888_; lean_object* v___f_2889_; lean_object* v___x_2890_; 
v___x_2887_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__41, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__41_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__41);
v___f_2888_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2889_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__34));
v___x_2890_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2889_, v___f_2888_, v___x_2887_);
return v___x_2890_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__43(void){
_start:
{
lean_object* v___x_2891_; lean_object* v___f_2892_; lean_object* v___f_2893_; lean_object* v___x_2894_; 
v___x_2891_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__42, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__42_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__42);
v___f_2892_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2893_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__34));
v___x_2894_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2893_, v___f_2892_, v___x_2891_);
return v___x_2894_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__44(void){
_start:
{
lean_object* v___x_2895_; lean_object* v___x_2896_; lean_object* v___x_2897_; lean_object* v___x_2898_; 
v___x_2895_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__43, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__43_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__43);
v___x_2896_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36));
v___x_2897_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__35));
v___x_2898_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_2897_, v___x_2896_, v___x_2895_);
return v___x_2898_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__45(void){
_start:
{
lean_object* v___x_2899_; lean_object* v___f_2900_; lean_object* v___f_2901_; lean_object* v___x_2902_; 
v___x_2899_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__44, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__44_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__44);
v___f_2900_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2901_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__34));
v___x_2902_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2901_, v___f_2900_, v___x_2899_);
return v___x_2902_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__48(void){
_start:
{
lean_object* v___x_2907_; lean_object* v___x_2908_; lean_object* v___f_2909_; 
v___x_2907_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36));
v___x_2908_ = l_Lean_Meta_instAddMessageContextMetaM;
v___f_2909_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2909_, 0, v___x_2908_);
lean_closure_set(v___f_2909_, 1, v___x_2907_);
return v___f_2909_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__49(void){
_start:
{
lean_object* v___f_2910_; lean_object* v___f_2911_; lean_object* v___f_2912_; 
v___f_2910_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2911_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__48, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__48_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__48);
v___f_2912_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2912_, 0, v___f_2911_);
lean_closure_set(v___f_2912_, 1, v___f_2910_);
return v___f_2912_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__50(void){
_start:
{
lean_object* v___x_2913_; lean_object* v___f_2914_; lean_object* v___f_2915_; 
v___x_2913_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36));
v___f_2914_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__49, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__49_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__49);
v___f_2915_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2915_, 0, v___f_2914_);
lean_closure_set(v___f_2915_, 1, v___x_2913_);
return v___f_2915_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__51(void){
_start:
{
lean_object* v___f_2916_; lean_object* v___f_2917_; lean_object* v___f_2918_; 
v___f_2916_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2917_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__50, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__50_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__50);
v___f_2918_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2918_, 0, v___f_2917_);
lean_closure_set(v___f_2918_, 1, v___f_2916_);
return v___f_2918_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__52(void){
_start:
{
lean_object* v___f_2919_; lean_object* v___f_2920_; lean_object* v___f_2921_; 
v___f_2919_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2920_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__51, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__51_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__51);
v___f_2921_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2921_, 0, v___f_2920_);
lean_closure_set(v___f_2921_, 1, v___f_2919_);
return v___f_2921_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__53(void){
_start:
{
lean_object* v___x_2922_; lean_object* v___f_2923_; lean_object* v___f_2924_; 
v___x_2922_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36));
v___f_2923_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__52, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__52_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__52);
v___f_2924_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2924_, 0, v___f_2923_);
lean_closure_set(v___f_2924_, 1, v___x_2922_);
return v___f_2924_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__54(void){
_start:
{
lean_object* v___f_2925_; lean_object* v___f_2926_; lean_object* v___f_2927_; 
v___f_2925_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2926_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__53, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__53_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__53);
v___f_2927_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2927_, 0, v___f_2926_);
lean_closure_set(v___f_2927_, 1, v___f_2925_);
return v___f_2927_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM(void){
_start:
{
lean_object* v___x_2928_; lean_object* v_toApplicative_2929_; lean_object* v_toFunctor_2930_; lean_object* v_toSeq_2931_; lean_object* v_toSeqLeft_2932_; lean_object* v_toSeqRight_2933_; lean_object* v___f_2934_; lean_object* v___f_2935_; lean_object* v___f_2936_; lean_object* v___f_2937_; lean_object* v___x_2938_; lean_object* v___f_2939_; lean_object* v___f_2940_; lean_object* v___f_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v_toApplicative_2945_; lean_object* v___x_2947_; uint8_t v_isShared_2948_; uint8_t v_isSharedCheck_2998_; 
v___x_2928_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__1);
v_toApplicative_2929_ = lean_ctor_get(v___x_2928_, 0);
v_toFunctor_2930_ = lean_ctor_get(v_toApplicative_2929_, 0);
v_toSeq_2931_ = lean_ctor_get(v_toApplicative_2929_, 2);
v_toSeqLeft_2932_ = lean_ctor_get(v_toApplicative_2929_, 3);
v_toSeqRight_2933_ = lean_ctor_get(v_toApplicative_2929_, 4);
v___f_2934_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__2));
v___f_2935_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__3));
lean_inc_ref_n(v_toFunctor_2930_, 2);
v___f_2936_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2936_, 0, v_toFunctor_2930_);
v___f_2937_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2937_, 0, v_toFunctor_2930_);
v___x_2938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2938_, 0, v___f_2936_);
lean_ctor_set(v___x_2938_, 1, v___f_2937_);
lean_inc(v_toSeqRight_2933_);
v___f_2939_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2939_, 0, v_toSeqRight_2933_);
lean_inc(v_toSeqLeft_2932_);
v___f_2940_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2940_, 0, v_toSeqLeft_2932_);
lean_inc(v_toSeq_2931_);
v___f_2941_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2941_, 0, v_toSeq_2931_);
v___x_2942_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2942_, 0, v___x_2938_);
lean_ctor_set(v___x_2942_, 1, v___f_2934_);
lean_ctor_set(v___x_2942_, 2, v___f_2941_);
lean_ctor_set(v___x_2942_, 3, v___f_2940_);
lean_ctor_set(v___x_2942_, 4, v___f_2939_);
v___x_2943_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2943_, 0, v___x_2942_);
lean_ctor_set(v___x_2943_, 1, v___f_2935_);
v___x_2944_ = l_StateRefT_x27_instMonad___redArg(v___x_2943_);
v_toApplicative_2945_ = lean_ctor_get(v___x_2944_, 0);
v_isSharedCheck_2998_ = !lean_is_exclusive(v___x_2944_);
if (v_isSharedCheck_2998_ == 0)
{
lean_object* v_unused_2999_; 
v_unused_2999_ = lean_ctor_get(v___x_2944_, 1);
lean_dec(v_unused_2999_);
v___x_2947_ = v___x_2944_;
v_isShared_2948_ = v_isSharedCheck_2998_;
goto v_resetjp_2946_;
}
else
{
lean_inc(v_toApplicative_2945_);
lean_dec(v___x_2944_);
v___x_2947_ = lean_box(0);
v_isShared_2948_ = v_isSharedCheck_2998_;
goto v_resetjp_2946_;
}
v_resetjp_2946_:
{
lean_object* v_toFunctor_2949_; lean_object* v_toSeq_2950_; lean_object* v_toSeqLeft_2951_; lean_object* v_toSeqRight_2952_; lean_object* v___x_2954_; uint8_t v_isShared_2955_; uint8_t v_isSharedCheck_2996_; 
v_toFunctor_2949_ = lean_ctor_get(v_toApplicative_2945_, 0);
v_toSeq_2950_ = lean_ctor_get(v_toApplicative_2945_, 2);
v_toSeqLeft_2951_ = lean_ctor_get(v_toApplicative_2945_, 3);
v_toSeqRight_2952_ = lean_ctor_get(v_toApplicative_2945_, 4);
v_isSharedCheck_2996_ = !lean_is_exclusive(v_toApplicative_2945_);
if (v_isSharedCheck_2996_ == 0)
{
lean_object* v_unused_2997_; 
v_unused_2997_ = lean_ctor_get(v_toApplicative_2945_, 1);
lean_dec(v_unused_2997_);
v___x_2954_ = v_toApplicative_2945_;
v_isShared_2955_ = v_isSharedCheck_2996_;
goto v_resetjp_2953_;
}
else
{
lean_inc(v_toSeqRight_2952_);
lean_inc(v_toSeqLeft_2951_);
lean_inc(v_toSeq_2950_);
lean_inc(v_toFunctor_2949_);
lean_dec(v_toApplicative_2945_);
v___x_2954_ = lean_box(0);
v_isShared_2955_ = v_isSharedCheck_2996_;
goto v_resetjp_2953_;
}
v_resetjp_2953_:
{
lean_object* v___f_2956_; lean_object* v___f_2957_; lean_object* v___f_2958_; lean_object* v___f_2959_; lean_object* v___x_2960_; lean_object* v___f_2961_; lean_object* v___f_2962_; lean_object* v___f_2963_; lean_object* v___x_2965_; 
v___f_2956_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__4));
v___f_2957_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__5));
lean_inc_ref(v_toFunctor_2949_);
v___f_2958_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2958_, 0, v_toFunctor_2949_);
v___f_2959_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2959_, 0, v_toFunctor_2949_);
v___x_2960_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2960_, 0, v___f_2958_);
lean_ctor_set(v___x_2960_, 1, v___f_2959_);
v___f_2961_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2961_, 0, v_toSeqRight_2952_);
v___f_2962_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2962_, 0, v_toSeqLeft_2951_);
v___f_2963_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2963_, 0, v_toSeq_2950_);
if (v_isShared_2955_ == 0)
{
lean_ctor_set(v___x_2954_, 4, v___f_2961_);
lean_ctor_set(v___x_2954_, 3, v___f_2962_);
lean_ctor_set(v___x_2954_, 2, v___f_2963_);
lean_ctor_set(v___x_2954_, 1, v___f_2956_);
lean_ctor_set(v___x_2954_, 0, v___x_2960_);
v___x_2965_ = v___x_2954_;
goto v_reusejp_2964_;
}
else
{
lean_object* v_reuseFailAlloc_2995_; 
v_reuseFailAlloc_2995_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2995_, 0, v___x_2960_);
lean_ctor_set(v_reuseFailAlloc_2995_, 1, v___f_2956_);
lean_ctor_set(v_reuseFailAlloc_2995_, 2, v___f_2963_);
lean_ctor_set(v_reuseFailAlloc_2995_, 3, v___f_2962_);
lean_ctor_set(v_reuseFailAlloc_2995_, 4, v___f_2961_);
v___x_2965_ = v_reuseFailAlloc_2995_;
goto v_reusejp_2964_;
}
v_reusejp_2964_:
{
lean_object* v___x_2967_; 
if (v_isShared_2948_ == 0)
{
lean_ctor_set(v___x_2947_, 1, v___f_2957_);
lean_ctor_set(v___x_2947_, 0, v___x_2965_);
v___x_2967_ = v___x_2947_;
goto v_reusejp_2966_;
}
else
{
lean_object* v_reuseFailAlloc_2994_; 
v_reuseFailAlloc_2994_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2994_, 0, v___x_2965_);
lean_ctor_set(v_reuseFailAlloc_2994_, 1, v___f_2957_);
v___x_2967_ = v_reuseFailAlloc_2994_;
goto v_reusejp_2966_;
}
v_reusejp_2966_:
{
lean_object* v___x_2968_; lean_object* v___x_2969_; lean_object* v___x_2970_; lean_object* v___x_2971_; lean_object* v___x_2972_; lean_object* v___x_2973_; lean_object* v___x_2974_; lean_object* v___x_2975_; lean_object* v_toApplicative_2976_; lean_object* v_toBind_2977_; lean_object* v_getCommRingState_2978_; lean_object* v_modifyCommRingState_2979_; lean_object* v_toPure_2980_; lean_object* v___f_2981_; lean_object* v___f_2982_; lean_object* v___x_2983_; lean_object* v___x_2984_; lean_object* v___x_2985_; lean_object* v___x_2986_; lean_object* v_toMonadRef_2987_; lean_object* v___f_2988_; lean_object* v___f_2989_; lean_object* v___f_2990_; lean_object* v___x_2991_; lean_object* v___x_2992_; lean_object* v___f_2993_; 
v___x_2968_ = l_StateRefT_x27_instMonad___redArg(v___x_2967_);
v___x_2969_ = l_ReaderT_instMonad___redArg(v___x_2968_);
v___x_2970_ = l_StateRefT_x27_instMonad___redArg(v___x_2969_);
v___x_2971_ = l_ReaderT_instMonad___redArg(v___x_2970_);
v___x_2972_ = l_ReaderT_instMonad___redArg(v___x_2971_);
v___x_2973_ = l_StateRefT_x27_instMonad___redArg(v___x_2972_);
v___x_2974_ = l_ReaderT_instMonad___redArg(v___x_2973_);
v___x_2975_ = l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM;
v_toApplicative_2976_ = lean_ctor_get(v___x_2974_, 0);
v_toBind_2977_ = lean_ctor_get(v___x_2974_, 1);
v_getCommRingState_2978_ = lean_ctor_get(v___x_2975_, 0);
v_modifyCommRingState_2979_ = lean_ctor_get(v___x_2975_, 1);
v_toPure_2980_ = lean_ctor_get(v_toApplicative_2976_, 1);
lean_inc(v_modifyCommRingState_2979_);
v___f_2981_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadOfMonadCommRingState___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2981_, 0, v_modifyCommRingState_2979_);
lean_inc(v_toPure_2980_);
v___f_2982_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadOfMonadCommRingState___redArg___lam__2), 2, 1);
lean_closure_set(v___f_2982_, 0, v_toPure_2980_);
lean_inc(v_toBind_2977_);
lean_inc(v_getCommRingState_2978_);
v___x_2983_ = lean_apply_4(v_toBind_2977_, lean_box(0), lean_box(0), v_getCommRingState_2978_, v___f_2982_);
v___x_2984_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2984_, 0, v___x_2983_);
lean_ctor_set(v___x_2984_, 1, v___f_2981_);
v___x_2985_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__33, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__33_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__33);
v___x_2986_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__45, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__45_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__45);
v_toMonadRef_2987_ = lean_ctor_get(v___x_2986_, 0);
v___f_2988_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__47));
v___f_2989_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___closed__0));
v___f_2990_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__54, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__54_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__54);
lean_inc_ref(v___x_2974_);
v___x_2991_ = l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg(v___f_2990_, v___x_2974_);
lean_inc_ref(v_toMonadRef_2987_);
v___x_2992_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2992_, 0, v___x_2985_);
lean_ctor_set(v___x_2992_, 1, v_toMonadRef_2987_);
lean_ctor_set(v___x_2992_, 2, v___x_2991_);
v___f_2993_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___boxed), 18, 5);
lean_closure_set(v___f_2993_, 0, v___x_2974_);
lean_closure_set(v___f_2993_, 1, v___x_2992_);
lean_closure_set(v___f_2993_, 2, v___f_2988_);
lean_closure_set(v___f_2993_, 3, v___x_2984_);
lean_closure_set(v___f_2993_, 4, v___f_2989_);
return v___f_2993_;
}
}
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__0(void){
_start:
{
lean_object* v___x_3000_; lean_object* v_n_3001_; 
v___x_3000_ = lean_unsigned_to_nat(1u);
v_n_3001_ = l_Lean_mkRawNatLit(v___x_3000_);
return v_n_3001_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg(lean_object* v_u_3015_, lean_object* v_type_3016_, lean_object* v_semiringInst_3017_, lean_object* v_a_3018_, lean_object* v_a_3019_, lean_object* v_a_3020_, lean_object* v_a_3021_, lean_object* v_a_3022_, lean_object* v_a_3023_){
_start:
{
lean_object* v_n_3025_; lean_object* v___x_3026_; lean_object* v___x_3027_; lean_object* v___x_3028_; lean_object* v___x_3029_; lean_object* v_ofNatInst_3030_; lean_object* v___x_3031_; lean_object* v___x_3032_; lean_object* v___x_3033_; lean_object* v___x_3034_; 
v_n_3025_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__0);
v___x_3026_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__5));
v___x_3027_ = lean_box(0);
v___x_3028_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3028_, 0, v_u_3015_);
lean_ctor_set(v___x_3028_, 1, v___x_3027_);
lean_inc_ref(v___x_3028_);
v___x_3029_ = l_Lean_mkConst(v___x_3026_, v___x_3028_);
lean_inc_ref(v_type_3016_);
v_ofNatInst_3030_ = l_Lean_mkApp3(v___x_3029_, v_type_3016_, v_semiringInst_3017_, v_n_3025_);
v___x_3031_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__7));
v___x_3032_ = l_Lean_mkConst(v___x_3031_, v___x_3028_);
v___x_3033_ = l_Lean_mkApp3(v___x_3032_, v_type_3016_, v_n_3025_, v_ofNatInst_3030_);
v___x_3034_ = l_Lean_Meta_Sym_canon(v___x_3033_, v_a_3018_, v_a_3019_, v_a_3020_, v_a_3021_, v_a_3022_, v_a_3023_);
if (lean_ptr_tag(v___x_3034_) == 0)
{
lean_object* v_a_3035_; lean_object* v___x_3036_; 
v_a_3035_ = lean_ctor_get(v___x_3034_, 0);
lean_inc(v_a_3035_);
lean_dec_ref_known(v___x_3034_, 1);
v___x_3036_ = l_Lean_Meta_Sym_shareCommon(v_a_3035_, v_a_3018_, v_a_3019_, v_a_3020_, v_a_3021_, v_a_3022_, v_a_3023_);
return v___x_3036_;
}
else
{
return v___x_3034_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___boxed(lean_object* v_u_3037_, lean_object* v_type_3038_, lean_object* v_semiringInst_3039_, lean_object* v_a_3040_, lean_object* v_a_3041_, lean_object* v_a_3042_, lean_object* v_a_3043_, lean_object* v_a_3044_, lean_object* v_a_3045_, lean_object* v_a_3046_){
_start:
{
lean_object* v_res_3047_; 
v_res_3047_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg(v_u_3037_, v_type_3038_, v_semiringInst_3039_, v_a_3040_, v_a_3041_, v_a_3042_, v_a_3043_, v_a_3044_, v_a_3045_);
lean_dec(v_a_3045_);
lean_dec_ref(v_a_3044_);
lean_dec(v_a_3043_);
lean_dec_ref(v_a_3042_);
lean_dec(v_a_3041_);
lean_dec_ref(v_a_3040_);
return v_res_3047_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne(lean_object* v_u_3048_, lean_object* v_type_3049_, lean_object* v_semiringInst_3050_, lean_object* v_a_3051_, lean_object* v_a_3052_, lean_object* v_a_3053_, lean_object* v_a_3054_, lean_object* v_a_3055_, lean_object* v_a_3056_, lean_object* v_a_3057_, lean_object* v_a_3058_, lean_object* v_a_3059_, lean_object* v_a_3060_, lean_object* v_a_3061_){
_start:
{
lean_object* v___x_3063_; 
v___x_3063_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg(v_u_3048_, v_type_3049_, v_semiringInst_3050_, v_a_3056_, v_a_3057_, v_a_3058_, v_a_3059_, v_a_3060_, v_a_3061_);
return v___x_3063_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___boxed(lean_object* v_u_3064_, lean_object* v_type_3065_, lean_object* v_semiringInst_3066_, lean_object* v_a_3067_, lean_object* v_a_3068_, lean_object* v_a_3069_, lean_object* v_a_3070_, lean_object* v_a_3071_, lean_object* v_a_3072_, lean_object* v_a_3073_, lean_object* v_a_3074_, lean_object* v_a_3075_, lean_object* v_a_3076_, lean_object* v_a_3077_, lean_object* v_a_3078_){
_start:
{
lean_object* v_res_3079_; 
v_res_3079_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne(v_u_3064_, v_type_3065_, v_semiringInst_3066_, v_a_3067_, v_a_3068_, v_a_3069_, v_a_3070_, v_a_3071_, v_a_3072_, v_a_3073_, v_a_3074_, v_a_3075_, v_a_3076_, v_a_3077_);
lean_dec(v_a_3077_);
lean_dec_ref(v_a_3076_);
lean_dec(v_a_3075_);
lean_dec_ref(v_a_3074_);
lean_dec(v_a_3073_);
lean_dec_ref(v_a_3072_);
lean_dec(v_a_3071_);
lean_dec_ref(v_a_3070_);
lean_dec(v_a_3069_);
lean_dec(v_a_3068_);
lean_dec_ref(v_a_3067_);
return v_res_3079_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getOne___lam__0(lean_object* v_a_3080_, lean_object* v_s_3081_){
_start:
{
lean_object* v_toRing_3082_; lean_object* v_invFn_x3f_3083_; lean_object* v_divFn_x3f_3084_; lean_object* v_zpowFn_x3f_3085_; lean_object* v_semiringId_x3f_3086_; lean_object* v_commSemiringInst_3087_; lean_object* v_commRingInst_3088_; lean_object* v_noZeroDivInst_x3f_3089_; lean_object* v_fieldInst_x3f_3090_; lean_object* v_powIdentityInst_x3f_3091_; lean_object* v___x_3093_; uint8_t v_isShared_3094_; uint8_t v_isSharedCheck_3123_; 
v_toRing_3082_ = lean_ctor_get(v_s_3081_, 0);
v_invFn_x3f_3083_ = lean_ctor_get(v_s_3081_, 1);
v_divFn_x3f_3084_ = lean_ctor_get(v_s_3081_, 2);
v_zpowFn_x3f_3085_ = lean_ctor_get(v_s_3081_, 3);
v_semiringId_x3f_3086_ = lean_ctor_get(v_s_3081_, 4);
v_commSemiringInst_3087_ = lean_ctor_get(v_s_3081_, 5);
v_commRingInst_3088_ = lean_ctor_get(v_s_3081_, 6);
v_noZeroDivInst_x3f_3089_ = lean_ctor_get(v_s_3081_, 7);
v_fieldInst_x3f_3090_ = lean_ctor_get(v_s_3081_, 8);
v_powIdentityInst_x3f_3091_ = lean_ctor_get(v_s_3081_, 9);
v_isSharedCheck_3123_ = !lean_is_exclusive(v_s_3081_);
if (v_isSharedCheck_3123_ == 0)
{
v___x_3093_ = v_s_3081_;
v_isShared_3094_ = v_isSharedCheck_3123_;
goto v_resetjp_3092_;
}
else
{
lean_inc(v_powIdentityInst_x3f_3091_);
lean_inc(v_fieldInst_x3f_3090_);
lean_inc(v_noZeroDivInst_x3f_3089_);
lean_inc(v_commRingInst_3088_);
lean_inc(v_commSemiringInst_3087_);
lean_inc(v_semiringId_x3f_3086_);
lean_inc(v_zpowFn_x3f_3085_);
lean_inc(v_divFn_x3f_3084_);
lean_inc(v_invFn_x3f_3083_);
lean_inc(v_toRing_3082_);
lean_dec(v_s_3081_);
v___x_3093_ = lean_box(0);
v_isShared_3094_ = v_isSharedCheck_3123_;
goto v_resetjp_3092_;
}
v_resetjp_3092_:
{
lean_object* v_id_3095_; lean_object* v_type_3096_; lean_object* v_u_3097_; lean_object* v_ringInst_3098_; lean_object* v_semiringInst_3099_; lean_object* v_charInst_x3f_3100_; uint8_t v_symbolicChar_3101_; lean_object* v_addFn_x3f_3102_; lean_object* v_mulFn_x3f_3103_; lean_object* v_subFn_x3f_3104_; lean_object* v_negFn_x3f_3105_; lean_object* v_powFn_x3f_3106_; lean_object* v_intCastFn_x3f_3107_; lean_object* v_natCastFn_x3f_3108_; lean_object* v_natSMulFn_x3f_3109_; lean_object* v_intSMulFn_x3f_3110_; lean_object* v___x_3112_; uint8_t v_isShared_3113_; uint8_t v_isSharedCheck_3121_; 
v_id_3095_ = lean_ctor_get(v_toRing_3082_, 0);
v_type_3096_ = lean_ctor_get(v_toRing_3082_, 1);
v_u_3097_ = lean_ctor_get(v_toRing_3082_, 2);
v_ringInst_3098_ = lean_ctor_get(v_toRing_3082_, 3);
v_semiringInst_3099_ = lean_ctor_get(v_toRing_3082_, 4);
v_charInst_x3f_3100_ = lean_ctor_get(v_toRing_3082_, 5);
v_symbolicChar_3101_ = lean_ctor_get_uint8(v_toRing_3082_, sizeof(void*)*16);
v_addFn_x3f_3102_ = lean_ctor_get(v_toRing_3082_, 6);
v_mulFn_x3f_3103_ = lean_ctor_get(v_toRing_3082_, 7);
v_subFn_x3f_3104_ = lean_ctor_get(v_toRing_3082_, 8);
v_negFn_x3f_3105_ = lean_ctor_get(v_toRing_3082_, 9);
v_powFn_x3f_3106_ = lean_ctor_get(v_toRing_3082_, 10);
v_intCastFn_x3f_3107_ = lean_ctor_get(v_toRing_3082_, 11);
v_natCastFn_x3f_3108_ = lean_ctor_get(v_toRing_3082_, 12);
v_natSMulFn_x3f_3109_ = lean_ctor_get(v_toRing_3082_, 13);
v_intSMulFn_x3f_3110_ = lean_ctor_get(v_toRing_3082_, 14);
v_isSharedCheck_3121_ = !lean_is_exclusive(v_toRing_3082_);
if (v_isSharedCheck_3121_ == 0)
{
lean_object* v_unused_3122_; 
v_unused_3122_ = lean_ctor_get(v_toRing_3082_, 15);
lean_dec(v_unused_3122_);
v___x_3112_ = v_toRing_3082_;
v_isShared_3113_ = v_isSharedCheck_3121_;
goto v_resetjp_3111_;
}
else
{
lean_inc(v_intSMulFn_x3f_3110_);
lean_inc(v_natSMulFn_x3f_3109_);
lean_inc(v_natCastFn_x3f_3108_);
lean_inc(v_intCastFn_x3f_3107_);
lean_inc(v_powFn_x3f_3106_);
lean_inc(v_negFn_x3f_3105_);
lean_inc(v_subFn_x3f_3104_);
lean_inc(v_mulFn_x3f_3103_);
lean_inc(v_addFn_x3f_3102_);
lean_inc(v_charInst_x3f_3100_);
lean_inc(v_semiringInst_3099_);
lean_inc(v_ringInst_3098_);
lean_inc(v_u_3097_);
lean_inc(v_type_3096_);
lean_inc(v_id_3095_);
lean_dec(v_toRing_3082_);
v___x_3112_ = lean_box(0);
v_isShared_3113_ = v_isSharedCheck_3121_;
goto v_resetjp_3111_;
}
v_resetjp_3111_:
{
lean_object* v___x_3114_; lean_object* v___x_3116_; 
v___x_3114_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3114_, 0, v_a_3080_);
if (v_isShared_3113_ == 0)
{
lean_ctor_set(v___x_3112_, 15, v___x_3114_);
v___x_3116_ = v___x_3112_;
goto v_reusejp_3115_;
}
else
{
lean_object* v_reuseFailAlloc_3120_; 
v_reuseFailAlloc_3120_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_3120_, 0, v_id_3095_);
lean_ctor_set(v_reuseFailAlloc_3120_, 1, v_type_3096_);
lean_ctor_set(v_reuseFailAlloc_3120_, 2, v_u_3097_);
lean_ctor_set(v_reuseFailAlloc_3120_, 3, v_ringInst_3098_);
lean_ctor_set(v_reuseFailAlloc_3120_, 4, v_semiringInst_3099_);
lean_ctor_set(v_reuseFailAlloc_3120_, 5, v_charInst_x3f_3100_);
lean_ctor_set(v_reuseFailAlloc_3120_, 6, v_addFn_x3f_3102_);
lean_ctor_set(v_reuseFailAlloc_3120_, 7, v_mulFn_x3f_3103_);
lean_ctor_set(v_reuseFailAlloc_3120_, 8, v_subFn_x3f_3104_);
lean_ctor_set(v_reuseFailAlloc_3120_, 9, v_negFn_x3f_3105_);
lean_ctor_set(v_reuseFailAlloc_3120_, 10, v_powFn_x3f_3106_);
lean_ctor_set(v_reuseFailAlloc_3120_, 11, v_intCastFn_x3f_3107_);
lean_ctor_set(v_reuseFailAlloc_3120_, 12, v_natCastFn_x3f_3108_);
lean_ctor_set(v_reuseFailAlloc_3120_, 13, v_natSMulFn_x3f_3109_);
lean_ctor_set(v_reuseFailAlloc_3120_, 14, v_intSMulFn_x3f_3110_);
lean_ctor_set(v_reuseFailAlloc_3120_, 15, v___x_3114_);
lean_ctor_set_uint8(v_reuseFailAlloc_3120_, sizeof(void*)*16, v_symbolicChar_3101_);
v___x_3116_ = v_reuseFailAlloc_3120_;
goto v_reusejp_3115_;
}
v_reusejp_3115_:
{
lean_object* v___x_3118_; 
if (v_isShared_3094_ == 0)
{
lean_ctor_set(v___x_3093_, 0, v___x_3116_);
v___x_3118_ = v___x_3093_;
goto v_reusejp_3117_;
}
else
{
lean_object* v_reuseFailAlloc_3119_; 
v_reuseFailAlloc_3119_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3119_, 0, v___x_3116_);
lean_ctor_set(v_reuseFailAlloc_3119_, 1, v_invFn_x3f_3083_);
lean_ctor_set(v_reuseFailAlloc_3119_, 2, v_divFn_x3f_3084_);
lean_ctor_set(v_reuseFailAlloc_3119_, 3, v_zpowFn_x3f_3085_);
lean_ctor_set(v_reuseFailAlloc_3119_, 4, v_semiringId_x3f_3086_);
lean_ctor_set(v_reuseFailAlloc_3119_, 5, v_commSemiringInst_3087_);
lean_ctor_set(v_reuseFailAlloc_3119_, 6, v_commRingInst_3088_);
lean_ctor_set(v_reuseFailAlloc_3119_, 7, v_noZeroDivInst_x3f_3089_);
lean_ctor_set(v_reuseFailAlloc_3119_, 8, v_fieldInst_x3f_3090_);
lean_ctor_set(v_reuseFailAlloc_3119_, 9, v_powIdentityInst_x3f_3091_);
v___x_3118_ = v_reuseFailAlloc_3119_;
goto v_reusejp_3117_;
}
v_reusejp_3117_:
{
return v___x_3118_;
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_3124_, lean_object* v_i_3125_, lean_object* v_k_3126_){
_start:
{
lean_object* v___x_3127_; uint8_t v___x_3128_; 
v___x_3127_ = lean_array_get_size(v_keys_3124_);
v___x_3128_ = lean_nat_dec_lt(v_i_3125_, v___x_3127_);
if (v___x_3128_ == 0)
{
lean_dec(v_i_3125_);
return v___x_3128_;
}
else
{
lean_object* v_k_x27_3129_; size_t v___x_3130_; size_t v___x_3131_; uint8_t v___x_3132_; 
v_k_x27_3129_ = lean_array_fget_borrowed(v_keys_3124_, v_i_3125_);
v___x_3130_ = lean_ptr_addr(v_k_3126_);
v___x_3131_ = lean_ptr_addr(v_k_x27_3129_);
v___x_3132_ = lean_usize_dec_eq(v___x_3130_, v___x_3131_);
if (v___x_3132_ == 0)
{
lean_object* v___x_3133_; lean_object* v___x_3134_; 
v___x_3133_ = lean_unsigned_to_nat(1u);
v___x_3134_ = lean_nat_add(v_i_3125_, v___x_3133_);
lean_dec(v_i_3125_);
v_i_3125_ = v___x_3134_;
goto _start;
}
else
{
lean_dec(v_i_3125_);
return v___x_3128_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_3136_, lean_object* v_i_3137_, lean_object* v_k_3138_){
_start:
{
uint8_t v_res_3139_; lean_object* v_r_3140_; 
v_res_3139_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___redArg(v_keys_3136_, v_i_3137_, v_k_3138_);
lean_dec_ref(v_k_3138_);
lean_dec_ref(v_keys_3136_);
v_r_3140_ = lean_box(v_res_3139_);
return v_r_3140_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___redArg(lean_object* v_x_3141_, size_t v_x_3142_, lean_object* v_x_3143_){
_start:
{
if (lean_ptr_tag(v_x_3141_) == 0)
{
lean_object* v_es_3144_; lean_object* v___x_3145_; size_t v___x_3146_; size_t v___x_3147_; lean_object* v_j_3148_; lean_object* v___x_3149_; 
v_es_3144_ = lean_ctor_get(v_x_3141_, 0);
v___x_3145_ = lean_box(2);
v___x_3146_ = ((size_t)31ULL);
v___x_3147_ = lean_usize_land(v_x_3142_, v___x_3146_);
v_j_3148_ = lean_usize_to_nat(v___x_3147_);
v___x_3149_ = lean_array_get_borrowed(v___x_3145_, v_es_3144_, v_j_3148_);
lean_dec(v_j_3148_);
switch(lean_obj_tag(v___x_3149_))
{
case 0:
{
lean_object* v_key_3150_; size_t v___x_3151_; size_t v___x_3152_; uint8_t v___x_3153_; 
v_key_3150_ = lean_ctor_get(v___x_3149_, 0);
v___x_3151_ = lean_ptr_addr(v_x_3143_);
v___x_3152_ = lean_ptr_addr(v_key_3150_);
v___x_3153_ = lean_usize_dec_eq(v___x_3151_, v___x_3152_);
return v___x_3153_;
}
case 1:
{
lean_object* v_node_3154_; size_t v___x_3155_; size_t v___x_3156_; 
v_node_3154_ = lean_ctor_get(v___x_3149_, 0);
v___x_3155_ = ((size_t)5ULL);
v___x_3156_ = lean_usize_shift_right(v_x_3142_, v___x_3155_);
v_x_3141_ = v_node_3154_;
v_x_3142_ = v___x_3156_;
goto _start;
}
default: 
{
uint8_t v___x_3158_; 
v___x_3158_ = 0;
return v___x_3158_;
}
}
}
else
{
lean_object* v_ks_3159_; lean_object* v___x_3160_; uint8_t v___x_3161_; 
v_ks_3159_ = lean_ctor_get(v_x_3141_, 0);
v___x_3160_ = lean_unsigned_to_nat(0u);
v___x_3161_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___redArg(v_ks_3159_, v___x_3160_, v_x_3143_);
return v___x_3161_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___redArg___boxed(lean_object* v_x_3162_, lean_object* v_x_3163_, lean_object* v_x_3164_){
_start:
{
size_t v_x_8290__boxed_3165_; uint8_t v_res_3166_; lean_object* v_r_3167_; 
v_x_8290__boxed_3165_ = lean_unbox_usize(v_x_3163_);
lean_dec(v_x_3163_);
v_res_3166_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___redArg(v_x_3162_, v_x_8290__boxed_3165_, v_x_3164_);
lean_dec_ref(v_x_3164_);
lean_dec_ref(v_x_3162_);
v_r_3167_ = lean_box(v_res_3166_);
return v_r_3167_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___redArg(lean_object* v_x_3168_, lean_object* v_x_3169_){
_start:
{
size_t v___x_3170_; size_t v___x_3171_; size_t v___x_3172_; uint64_t v___x_3173_; size_t v___x_3174_; uint8_t v___x_3175_; 
v___x_3170_ = lean_ptr_addr(v_x_3169_);
v___x_3171_ = ((size_t)3ULL);
v___x_3172_ = lean_usize_shift_right(v___x_3170_, v___x_3171_);
v___x_3173_ = lean_usize_to_uint64(v___x_3172_);
v___x_3174_ = lean_uint64_to_usize(v___x_3173_);
v___x_3175_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___redArg(v_x_3168_, v___x_3174_, v_x_3169_);
return v___x_3175_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___redArg___boxed(lean_object* v_x_3176_, lean_object* v_x_3177_){
_start:
{
uint8_t v_res_3178_; lean_object* v_r_3179_; 
v_res_3178_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___redArg(v_x_3176_, v_x_3177_);
lean_dec_ref(v_x_3177_);
lean_dec_ref(v_x_3176_);
v_r_3179_ = lean_box(v_res_3178_);
return v_r_3179_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getOne(lean_object* v_a_3180_, lean_object* v_a_3181_, lean_object* v_a_3182_, lean_object* v_a_3183_, lean_object* v_a_3184_, lean_object* v_a_3185_, lean_object* v_a_3186_, lean_object* v_a_3187_, lean_object* v_a_3188_, lean_object* v_a_3189_, lean_object* v_a_3190_){
_start:
{
lean_object* v_one_3193_; lean_object* v___y_3194_; lean_object* v___y_3195_; lean_object* v___y_3196_; lean_object* v___y_3197_; lean_object* v___y_3198_; lean_object* v___y_3199_; lean_object* v___y_3200_; lean_object* v___y_3201_; lean_object* v___y_3202_; lean_object* v___y_3203_; lean_object* v___y_3204_; lean_object* v___x_3244_; 
v___x_3244_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_3180_, v_a_3181_, v_a_3182_, v_a_3183_, v_a_3184_, v_a_3185_, v_a_3186_, v_a_3187_, v_a_3188_, v_a_3189_, v_a_3190_);
if (lean_ptr_tag(v___x_3244_) == 0)
{
lean_object* v_a_3245_; lean_object* v_toRing_3246_; lean_object* v_one_x3f_3247_; 
v_a_3245_ = lean_ctor_get(v___x_3244_, 0);
lean_inc(v_a_3245_);
lean_dec_ref_known(v___x_3244_, 1);
v_toRing_3246_ = lean_ctor_get(v_a_3245_, 0);
lean_inc_ref(v_toRing_3246_);
lean_dec(v_a_3245_);
v_one_x3f_3247_ = lean_ctor_get(v_toRing_3246_, 15);
if (lean_obj_tag(v_one_x3f_3247_) == 1)
{
lean_object* v_val_3248_; 
lean_inc_ref(v_one_x3f_3247_);
lean_dec_ref(v_toRing_3246_);
v_val_3248_ = lean_ctor_get(v_one_x3f_3247_, 0);
lean_inc(v_val_3248_);
lean_dec_ref_known(v_one_x3f_3247_, 1);
v_one_3193_ = v_val_3248_;
v___y_3194_ = v_a_3180_;
v___y_3195_ = v_a_3181_;
v___y_3196_ = v_a_3182_;
v___y_3197_ = v_a_3183_;
v___y_3198_ = v_a_3184_;
v___y_3199_ = v_a_3185_;
v___y_3200_ = v_a_3186_;
v___y_3201_ = v_a_3187_;
v___y_3202_ = v_a_3188_;
v___y_3203_ = v_a_3189_;
v___y_3204_ = v_a_3190_;
goto v___jp_3192_;
}
else
{
lean_object* v_type_3249_; lean_object* v_u_3250_; lean_object* v_semiringInst_3251_; lean_object* v___x_3252_; 
v_type_3249_ = lean_ctor_get(v_toRing_3246_, 1);
lean_inc_ref(v_type_3249_);
v_u_3250_ = lean_ctor_get(v_toRing_3246_, 2);
lean_inc(v_u_3250_);
v_semiringInst_3251_ = lean_ctor_get(v_toRing_3246_, 4);
lean_inc_ref(v_semiringInst_3251_);
lean_dec_ref(v_toRing_3246_);
v___x_3252_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg(v_u_3250_, v_type_3249_, v_semiringInst_3251_, v_a_3185_, v_a_3186_, v_a_3187_, v_a_3188_, v_a_3189_, v_a_3190_);
if (lean_ptr_tag(v___x_3252_) == 0)
{
lean_object* v_a_3253_; lean_object* v___f_3254_; lean_object* v___x_3255_; 
v_a_3253_ = lean_ctor_get(v___x_3252_, 0);
lean_inc_n(v_a_3253_, 2);
lean_dec_ref_known(v___x_3252_, 1);
v___f_3254_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_getOne___lam__0), 2, 1);
lean_closure_set(v___f_3254_, 0, v_a_3253_);
v___x_3255_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v___f_3254_, v_a_3180_, v_a_3186_);
if (lean_ptr_tag(v___x_3255_) == 0)
{
lean_dec_ref_known(v___x_3255_, 1);
v_one_3193_ = v_a_3253_;
v___y_3194_ = v_a_3180_;
v___y_3195_ = v_a_3181_;
v___y_3196_ = v_a_3182_;
v___y_3197_ = v_a_3183_;
v___y_3198_ = v_a_3184_;
v___y_3199_ = v_a_3185_;
v___y_3200_ = v_a_3186_;
v___y_3201_ = v_a_3187_;
v___y_3202_ = v_a_3188_;
v___y_3203_ = v_a_3189_;
v___y_3204_ = v_a_3190_;
goto v___jp_3192_;
}
else
{
lean_object* v_a_3256_; lean_object* v___x_3258_; uint8_t v_isShared_3259_; uint8_t v_isSharedCheck_3263_; 
lean_dec(v_a_3253_);
v_a_3256_ = lean_ctor_get(v___x_3255_, 0);
v_isSharedCheck_3263_ = !lean_is_exclusive(v___x_3255_);
if (v_isSharedCheck_3263_ == 0)
{
v___x_3258_ = v___x_3255_;
v_isShared_3259_ = v_isSharedCheck_3263_;
goto v_resetjp_3257_;
}
else
{
lean_inc(v_a_3256_);
lean_dec(v___x_3255_);
v___x_3258_ = lean_box(0);
v_isShared_3259_ = v_isSharedCheck_3263_;
goto v_resetjp_3257_;
}
v_resetjp_3257_:
{
lean_object* v___x_3261_; 
if (v_isShared_3259_ == 0)
{
v___x_3261_ = v___x_3258_;
goto v_reusejp_3260_;
}
else
{
lean_object* v_reuseFailAlloc_3262_; 
v_reuseFailAlloc_3262_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3262_, 0, v_a_3256_);
v___x_3261_ = v_reuseFailAlloc_3262_;
goto v_reusejp_3260_;
}
v_reusejp_3260_:
{
return v___x_3261_;
}
}
}
}
else
{
return v___x_3252_;
}
}
}
else
{
lean_object* v_a_3264_; lean_object* v___x_3266_; uint8_t v_isShared_3267_; uint8_t v_isSharedCheck_3271_; 
v_a_3264_ = lean_ctor_get(v___x_3244_, 0);
v_isSharedCheck_3271_ = !lean_is_exclusive(v___x_3244_);
if (v_isSharedCheck_3271_ == 0)
{
v___x_3266_ = v___x_3244_;
v_isShared_3267_ = v_isSharedCheck_3271_;
goto v_resetjp_3265_;
}
else
{
lean_inc(v_a_3264_);
lean_dec(v___x_3244_);
v___x_3266_ = lean_box(0);
v_isShared_3267_ = v_isSharedCheck_3271_;
goto v_resetjp_3265_;
}
v_resetjp_3265_:
{
lean_object* v___x_3269_; 
if (v_isShared_3267_ == 0)
{
v___x_3269_ = v___x_3266_;
goto v_reusejp_3268_;
}
else
{
lean_object* v_reuseFailAlloc_3270_; 
v_reuseFailAlloc_3270_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3270_, 0, v_a_3264_);
v___x_3269_ = v_reuseFailAlloc_3270_;
goto v_reusejp_3268_;
}
v_reusejp_3268_:
{
return v___x_3269_;
}
}
}
v___jp_3192_:
{
lean_object* v___x_3205_; 
v___x_3205_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v___y_3194_, v___y_3195_, v___y_3203_);
if (lean_ptr_tag(v___x_3205_) == 0)
{
lean_object* v_a_3206_; lean_object* v___x_3208_; uint8_t v_isShared_3209_; uint8_t v_isSharedCheck_3235_; 
v_a_3206_ = lean_ctor_get(v___x_3205_, 0);
v_isSharedCheck_3235_ = !lean_is_exclusive(v___x_3205_);
if (v_isSharedCheck_3235_ == 0)
{
v___x_3208_ = v___x_3205_;
v_isShared_3209_ = v_isSharedCheck_3235_;
goto v_resetjp_3207_;
}
else
{
lean_inc(v_a_3206_);
lean_dec(v___x_3205_);
v___x_3208_ = lean_box(0);
v_isShared_3209_ = v_isSharedCheck_3235_;
goto v_resetjp_3207_;
}
v_resetjp_3207_:
{
lean_object* v_toRingState_3210_; lean_object* v_denote_3211_; uint8_t v___x_3212_; 
v_toRingState_3210_ = lean_ctor_get(v_a_3206_, 0);
lean_inc_ref(v_toRingState_3210_);
lean_dec(v_a_3206_);
v_denote_3211_ = lean_ctor_get(v_toRingState_3210_, 2);
lean_inc_ref(v_denote_3211_);
lean_dec_ref(v_toRingState_3210_);
v___x_3212_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___redArg(v_denote_3211_, v_one_3193_);
lean_dec_ref(v_denote_3211_);
if (v___x_3212_ == 0)
{
lean_object* v___x_3213_; lean_object* v___x_3214_; lean_object* v___x_3215_; 
lean_del_object(v___x_3208_);
v___x_3213_ = lean_unsigned_to_nat(0u);
v___x_3214_ = lean_box(0);
lean_inc_ref(v_one_3193_);
v___x_3215_ = lean_grind_internalize(v_one_3193_, v___x_3213_, v___x_3214_, v___y_3195_, v___y_3196_, v___y_3197_, v___y_3198_, v___y_3199_, v___y_3200_, v___y_3201_, v___y_3202_, v___y_3203_, v___y_3204_);
if (lean_ptr_tag(v___x_3215_) == 0)
{
lean_object* v___x_3217_; uint8_t v_isShared_3218_; uint8_t v_isSharedCheck_3222_; 
v_isSharedCheck_3222_ = !lean_is_exclusive(v___x_3215_);
if (v_isSharedCheck_3222_ == 0)
{
lean_object* v_unused_3223_; 
v_unused_3223_ = lean_ctor_get(v___x_3215_, 0);
lean_dec(v_unused_3223_);
v___x_3217_ = v___x_3215_;
v_isShared_3218_ = v_isSharedCheck_3222_;
goto v_resetjp_3216_;
}
else
{
lean_dec(v___x_3215_);
v___x_3217_ = lean_box(0);
v_isShared_3218_ = v_isSharedCheck_3222_;
goto v_resetjp_3216_;
}
v_resetjp_3216_:
{
lean_object* v___x_3220_; 
if (v_isShared_3218_ == 0)
{
lean_ctor_set(v___x_3217_, 0, v_one_3193_);
v___x_3220_ = v___x_3217_;
goto v_reusejp_3219_;
}
else
{
lean_object* v_reuseFailAlloc_3221_; 
v_reuseFailAlloc_3221_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3221_, 0, v_one_3193_);
v___x_3220_ = v_reuseFailAlloc_3221_;
goto v_reusejp_3219_;
}
v_reusejp_3219_:
{
return v___x_3220_;
}
}
}
else
{
lean_object* v_a_3224_; lean_object* v___x_3226_; uint8_t v_isShared_3227_; uint8_t v_isSharedCheck_3231_; 
lean_dec_ref(v_one_3193_);
v_a_3224_ = lean_ctor_get(v___x_3215_, 0);
v_isSharedCheck_3231_ = !lean_is_exclusive(v___x_3215_);
if (v_isSharedCheck_3231_ == 0)
{
v___x_3226_ = v___x_3215_;
v_isShared_3227_ = v_isSharedCheck_3231_;
goto v_resetjp_3225_;
}
else
{
lean_inc(v_a_3224_);
lean_dec(v___x_3215_);
v___x_3226_ = lean_box(0);
v_isShared_3227_ = v_isSharedCheck_3231_;
goto v_resetjp_3225_;
}
v_resetjp_3225_:
{
lean_object* v___x_3229_; 
if (v_isShared_3227_ == 0)
{
v___x_3229_ = v___x_3226_;
goto v_reusejp_3228_;
}
else
{
lean_object* v_reuseFailAlloc_3230_; 
v_reuseFailAlloc_3230_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3230_, 0, v_a_3224_);
v___x_3229_ = v_reuseFailAlloc_3230_;
goto v_reusejp_3228_;
}
v_reusejp_3228_:
{
return v___x_3229_;
}
}
}
}
else
{
lean_object* v___x_3233_; 
if (v_isShared_3209_ == 0)
{
lean_ctor_set(v___x_3208_, 0, v_one_3193_);
v___x_3233_ = v___x_3208_;
goto v_reusejp_3232_;
}
else
{
lean_object* v_reuseFailAlloc_3234_; 
v_reuseFailAlloc_3234_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3234_, 0, v_one_3193_);
v___x_3233_ = v_reuseFailAlloc_3234_;
goto v_reusejp_3232_;
}
v_reusejp_3232_:
{
return v___x_3233_;
}
}
}
}
else
{
lean_object* v_a_3236_; lean_object* v___x_3238_; uint8_t v_isShared_3239_; uint8_t v_isSharedCheck_3243_; 
lean_dec_ref(v_one_3193_);
v_a_3236_ = lean_ctor_get(v___x_3205_, 0);
v_isSharedCheck_3243_ = !lean_is_exclusive(v___x_3205_);
if (v_isSharedCheck_3243_ == 0)
{
v___x_3238_ = v___x_3205_;
v_isShared_3239_ = v_isSharedCheck_3243_;
goto v_resetjp_3237_;
}
else
{
lean_inc(v_a_3236_);
lean_dec(v___x_3205_);
v___x_3238_ = lean_box(0);
v_isShared_3239_ = v_isSharedCheck_3243_;
goto v_resetjp_3237_;
}
v_resetjp_3237_:
{
lean_object* v___x_3241_; 
if (v_isShared_3239_ == 0)
{
v___x_3241_ = v___x_3238_;
goto v_reusejp_3240_;
}
else
{
lean_object* v_reuseFailAlloc_3242_; 
v_reuseFailAlloc_3242_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3242_, 0, v_a_3236_);
v___x_3241_ = v_reuseFailAlloc_3242_;
goto v_reusejp_3240_;
}
v_reusejp_3240_:
{
return v___x_3241_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getOne___boxed(lean_object* v_a_3272_, lean_object* v_a_3273_, lean_object* v_a_3274_, lean_object* v_a_3275_, lean_object* v_a_3276_, lean_object* v_a_3277_, lean_object* v_a_3278_, lean_object* v_a_3279_, lean_object* v_a_3280_, lean_object* v_a_3281_, lean_object* v_a_3282_, lean_object* v_a_3283_){
_start:
{
lean_object* v_res_3284_; 
v_res_3284_ = l_Lean_Meta_Grind_Arith_CommRing_getOne(v_a_3272_, v_a_3273_, v_a_3274_, v_a_3275_, v_a_3276_, v_a_3277_, v_a_3278_, v_a_3279_, v_a_3280_, v_a_3281_, v_a_3282_);
lean_dec(v_a_3282_);
lean_dec_ref(v_a_3281_);
lean_dec(v_a_3280_);
lean_dec_ref(v_a_3279_);
lean_dec(v_a_3278_);
lean_dec_ref(v_a_3277_);
lean_dec(v_a_3276_);
lean_dec_ref(v_a_3275_);
lean_dec(v_a_3274_);
lean_dec(v_a_3273_);
lean_dec_ref(v_a_3272_);
return v_res_3284_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0(lean_object* v_00_u03b2_3285_, lean_object* v_x_3286_, lean_object* v_x_3287_){
_start:
{
uint8_t v___x_3288_; 
v___x_3288_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___redArg(v_x_3286_, v_x_3287_);
return v___x_3288_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___boxed(lean_object* v_00_u03b2_3289_, lean_object* v_x_3290_, lean_object* v_x_3291_){
_start:
{
uint8_t v_res_3292_; lean_object* v_r_3293_; 
v_res_3292_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0(v_00_u03b2_3289_, v_x_3290_, v_x_3291_);
lean_dec_ref(v_x_3291_);
lean_dec_ref(v_x_3290_);
v_r_3293_ = lean_box(v_res_3292_);
return v_r_3293_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0(lean_object* v_00_u03b2_3294_, lean_object* v_x_3295_, size_t v_x_3296_, lean_object* v_x_3297_){
_start:
{
uint8_t v___x_3298_; 
v___x_3298_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___redArg(v_x_3295_, v_x_3296_, v_x_3297_);
return v___x_3298_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3299_, lean_object* v_x_3300_, lean_object* v_x_3301_, lean_object* v_x_3302_){
_start:
{
size_t v_x_8511__boxed_3303_; uint8_t v_res_3304_; lean_object* v_r_3305_; 
v_x_8511__boxed_3303_ = lean_unbox_usize(v_x_3301_);
lean_dec(v_x_3301_);
v_res_3304_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0(v_00_u03b2_3299_, v_x_3300_, v_x_8511__boxed_3303_, v_x_3302_);
lean_dec_ref(v_x_3302_);
lean_dec_ref(v_x_3300_);
v_r_3305_ = lean_box(v_res_3304_);
return v_r_3305_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3306_, lean_object* v_keys_3307_, lean_object* v_vals_3308_, lean_object* v_heq_3309_, lean_object* v_i_3310_, lean_object* v_k_3311_){
_start:
{
uint8_t v___x_3312_; 
v___x_3312_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___redArg(v_keys_3307_, v_i_3310_, v_k_3311_);
return v___x_3312_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_3313_, lean_object* v_keys_3314_, lean_object* v_vals_3315_, lean_object* v_heq_3316_, lean_object* v_i_3317_, lean_object* v_k_3318_){
_start:
{
uint8_t v_res_3319_; lean_object* v_r_3320_; 
v_res_3319_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1(v_00_u03b2_3313_, v_keys_3314_, v_vals_3315_, v_heq_3316_, v_i_3317_, v_k_3318_);
lean_dec_ref(v_k_3318_);
lean_dec_ref(v_vals_3315_);
lean_dec_ref(v_keys_3314_);
v_r_3320_ = lean_box(v_res_3319_);
return v_r_3320_;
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
