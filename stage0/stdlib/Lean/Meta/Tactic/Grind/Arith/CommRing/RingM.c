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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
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
if (lean_obj_tag(v___x_5_) == 0)
{
lean_object* v_a_6_; lean_object* v___x_7_; 
v_a_6_ = lean_ctor_get(v___x_5_, 0);
lean_inc(v_a_6_);
lean_dec_ref_known(v___x_5_, 1);
v___x_7_ = l_Lean_Meta_Grind_getConfig___redArg(v_a_2_);
if (lean_obj_tag(v___x_7_) == 0)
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
uint8_t v___x_5932__boxed_85_; lean_object* v_res_86_; 
v___x_5932__boxed_85_ = lean_unbox(v___x_83_);
v_res_86_ = l_Lean_Meta_Grind_Arith_CommRing_checkMaxDegree___redArg___lam__0(v___x_5932__boxed_85_, v_s_84_);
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
if (lean_obj_tag(v___x_106_) == 0)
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
if (lean_obj_tag(v___x_120_) == 0)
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
if (lean_obj_tag(v___x_127_) == 0)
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
if (lean_obj_tag(v___x_138_) == 0)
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
if (lean_obj_tag(v___x_148_) == 0)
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
if (lean_obj_tag(v___x_410_) == 0)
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
if (lean_obj_tag(v___x_525_) == 0)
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
lean_object* v___x_608_; uint8_t v_isShared_609_; uint8_t v_isSharedCheck_618_; 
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
v_isSharedCheck_618_ = !lean_is_exclusive(v_s_594_);
if (v_isSharedCheck_618_ == 0)
{
lean_object* v_unused_619_; lean_object* v_unused_620_; lean_object* v_unused_621_; lean_object* v_unused_622_; lean_object* v_unused_623_; lean_object* v_unused_624_; lean_object* v_unused_625_; lean_object* v_unused_626_; lean_object* v_unused_627_; lean_object* v_unused_628_; 
v_unused_619_ = lean_ctor_get(v_s_594_, 9);
lean_dec(v_unused_619_);
v_unused_620_ = lean_ctor_get(v_s_594_, 8);
lean_dec(v_unused_620_);
v_unused_621_ = lean_ctor_get(v_s_594_, 7);
lean_dec(v_unused_621_);
v_unused_622_ = lean_ctor_get(v_s_594_, 6);
lean_dec(v_unused_622_);
v_unused_623_ = lean_ctor_get(v_s_594_, 5);
lean_dec(v_unused_623_);
v_unused_624_ = lean_ctor_get(v_s_594_, 4);
lean_dec(v_unused_624_);
v_unused_625_ = lean_ctor_get(v_s_594_, 3);
lean_dec(v_unused_625_);
v_unused_626_ = lean_ctor_get(v_s_594_, 2);
lean_dec(v_unused_626_);
v_unused_627_ = lean_ctor_get(v_s_594_, 1);
lean_dec(v_unused_627_);
v_unused_628_ = lean_ctor_get(v_s_594_, 0);
lean_dec(v_unused_628_);
v___x_608_ = v_s_594_;
v_isShared_609_ = v_isSharedCheck_618_;
goto v_resetjp_607_;
}
else
{
lean_dec(v_s_594_);
v___x_608_ = lean_box(0);
v_isShared_609_ = v_isSharedCheck_618_;
goto v_resetjp_607_;
}
v_resetjp_607_:
{
lean_object* v_v_610_; lean_object* v___x_611_; lean_object* v_xs_x27_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_616_; 
v_v_610_ = lean_array_fget(v_rings_596_, v_ringId_592_);
v___x_611_ = lean_box(0);
v_xs_x27_612_ = lean_array_fset(v_rings_596_, v_ringId_592_, v___x_611_);
v___x_613_ = lean_apply_1(v_f_593_, v_v_610_);
v___x_614_ = lean_array_fset(v_xs_x27_612_, v_ringId_592_, v___x_613_);
if (v_isShared_609_ == 0)
{
lean_ctor_set(v___x_608_, 1, v___x_614_);
v___x_616_ = v___x_608_;
goto v_reusejp_615_;
}
else
{
lean_object* v_reuseFailAlloc_617_; 
v_reuseFailAlloc_617_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_617_, 0, v_exp_595_);
lean_ctor_set(v_reuseFailAlloc_617_, 1, v___x_614_);
lean_ctor_set(v_reuseFailAlloc_617_, 2, v_semirings_597_);
lean_ctor_set(v_reuseFailAlloc_617_, 3, v_ncRings_598_);
lean_ctor_set(v_reuseFailAlloc_617_, 4, v_ncSemirings_599_);
lean_ctor_set(v_reuseFailAlloc_617_, 5, v_typeClassify_600_);
lean_ctor_set(v_reuseFailAlloc_617_, 6, v_orders_601_);
lean_ctor_set(v_reuseFailAlloc_617_, 7, v_typeOrderClassify_602_);
lean_ctor_set(v_reuseFailAlloc_617_, 8, v_modules_603_);
lean_ctor_set(v_reuseFailAlloc_617_, 9, v_typeModuleClassify_604_);
v___x_616_ = v_reuseFailAlloc_617_;
goto v_reusejp_615_;
}
v_reusejp_615_:
{
return v___x_616_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg___lam__0___boxed(lean_object* v_ringId_629_, lean_object* v_f_630_, lean_object* v_s_631_){
_start:
{
lean_object* v_res_632_; 
v_res_632_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg___lam__0(v_ringId_629_, v_f_630_, v_s_631_);
lean_dec(v_ringId_629_);
return v_res_632_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(lean_object* v_f_633_, lean_object* v_a_634_, lean_object* v_a_635_){
_start:
{
lean_object* v_ringId_637_; lean_object* v___f_638_; lean_object* v___x_639_; lean_object* v___x_640_; 
v_ringId_637_ = lean_ctor_get(v_a_634_, 0);
lean_inc(v_ringId_637_);
v___f_638_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_638_, 0, v_ringId_637_);
lean_closure_set(v___f_638_, 1, v_f_633_);
v___x_639_ = l_Lean_Meta_Sym_Arith_arithExt;
v___x_640_ = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(v___x_639_, v___f_638_, v_a_635_);
return v___x_640_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg___boxed(lean_object* v_f_641_, lean_object* v_a_642_, lean_object* v_a_643_, lean_object* v_a_644_){
_start:
{
lean_object* v_res_645_; 
v_res_645_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v_f_641_, v_a_642_, v_a_643_);
lean_dec(v_a_643_);
lean_dec_ref(v_a_642_);
return v_res_645_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing(lean_object* v_f_646_, lean_object* v_a_647_, lean_object* v_a_648_, lean_object* v_a_649_, lean_object* v_a_650_, lean_object* v_a_651_, lean_object* v_a_652_, lean_object* v_a_653_, lean_object* v_a_654_, lean_object* v_a_655_, lean_object* v_a_656_, lean_object* v_a_657_){
_start:
{
lean_object* v___x_659_; 
v___x_659_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v_f_646_, v_a_647_, v_a_653_);
return v___x_659_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___boxed(lean_object* v_f_660_, lean_object* v_a_661_, lean_object* v_a_662_, lean_object* v_a_663_, lean_object* v_a_664_, lean_object* v_a_665_, lean_object* v_a_666_, lean_object* v_a_667_, lean_object* v_a_668_, lean_object* v_a_669_, lean_object* v_a_670_, lean_object* v_a_671_, lean_object* v_a_672_){
_start:
{
lean_object* v_res_673_; 
v_res_673_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing(v_f_660_, v_a_661_, v_a_662_, v_a_663_, v_a_664_, v_a_665_, v_a_666_, v_a_667_, v_a_668_, v_a_669_, v_a_670_, v_a_671_);
lean_dec(v_a_671_);
lean_dec_ref(v_a_670_);
lean_dec(v_a_669_);
lean_dec_ref(v_a_668_);
lean_dec(v_a_667_);
lean_dec_ref(v_a_666_);
lean_dec(v_a_665_);
lean_dec_ref(v_a_664_);
lean_dec(v_a_663_);
lean_dec(v_a_662_);
lean_dec_ref(v_a_661_);
return v_res_673_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM___closed__1(void){
_start:
{
lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; 
v___x_675_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM___closed__0));
v___x_676_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___boxed), 12, 0);
v___x_677_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_677_, 0, v___x_676_);
lean_ctor_set(v___x_677_, 1, v___x_675_);
return v___x_677_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM(void){
_start:
{
lean_object* v___x_678_; 
v___x_678_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM___closed__1);
return v___x_678_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(lean_object* v_a_679_, lean_object* v_a_680_, lean_object* v_a_681_){
_start:
{
lean_object* v___x_683_; 
v___x_683_ = l_Lean_Meta_Grind_Arith_CommRing_get_x27___redArg(v_a_680_, v_a_681_);
if (lean_obj_tag(v___x_683_) == 0)
{
lean_object* v_a_684_; lean_object* v___x_686_; uint8_t v_isShared_687_; uint8_t v_isSharedCheck_693_; 
v_a_684_ = lean_ctor_get(v___x_683_, 0);
v_isSharedCheck_693_ = !lean_is_exclusive(v___x_683_);
if (v_isSharedCheck_693_ == 0)
{
v___x_686_ = v___x_683_;
v_isShared_687_ = v_isSharedCheck_693_;
goto v_resetjp_685_;
}
else
{
lean_inc(v_a_684_);
lean_dec(v___x_683_);
v___x_686_ = lean_box(0);
v_isShared_687_ = v_isSharedCheck_693_;
goto v_resetjp_685_;
}
v_resetjp_685_:
{
lean_object* v_ringId_688_; lean_object* v___x_689_; lean_object* v___x_691_; 
v_ringId_688_ = lean_ctor_get(v_a_679_, 0);
v___x_689_ = l_Lean_Meta_Grind_Arith_CommRing_State_getRing(v_a_684_, v_ringId_688_);
lean_dec(v_a_684_);
if (v_isShared_687_ == 0)
{
lean_ctor_set(v___x_686_, 0, v___x_689_);
v___x_691_ = v___x_686_;
goto v_reusejp_690_;
}
else
{
lean_object* v_reuseFailAlloc_692_; 
v_reuseFailAlloc_692_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_692_, 0, v___x_689_);
v___x_691_ = v_reuseFailAlloc_692_;
goto v_reusejp_690_;
}
v_reusejp_690_:
{
return v___x_691_;
}
}
}
else
{
lean_object* v_a_694_; lean_object* v___x_696_; uint8_t v_isShared_697_; uint8_t v_isSharedCheck_701_; 
v_a_694_ = lean_ctor_get(v___x_683_, 0);
v_isSharedCheck_701_ = !lean_is_exclusive(v___x_683_);
if (v_isSharedCheck_701_ == 0)
{
v___x_696_ = v___x_683_;
v_isShared_697_ = v_isSharedCheck_701_;
goto v_resetjp_695_;
}
else
{
lean_inc(v_a_694_);
lean_dec(v___x_683_);
v___x_696_ = lean_box(0);
v_isShared_697_ = v_isSharedCheck_701_;
goto v_resetjp_695_;
}
v_resetjp_695_:
{
lean_object* v___x_699_; 
if (v_isShared_697_ == 0)
{
v___x_699_ = v___x_696_;
goto v_reusejp_698_;
}
else
{
lean_object* v_reuseFailAlloc_700_; 
v_reuseFailAlloc_700_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_700_, 0, v_a_694_);
v___x_699_ = v_reuseFailAlloc_700_;
goto v_reusejp_698_;
}
v_reusejp_698_:
{
return v___x_699_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg___boxed(lean_object* v_a_702_, lean_object* v_a_703_, lean_object* v_a_704_, lean_object* v_a_705_){
_start:
{
lean_object* v_res_706_; 
v_res_706_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v_a_702_, v_a_703_, v_a_704_);
lean_dec_ref(v_a_704_);
lean_dec(v_a_703_);
lean_dec_ref(v_a_702_);
return v_res_706_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState(lean_object* v_a_707_, lean_object* v_a_708_, lean_object* v_a_709_, lean_object* v_a_710_, lean_object* v_a_711_, lean_object* v_a_712_, lean_object* v_a_713_, lean_object* v_a_714_, lean_object* v_a_715_, lean_object* v_a_716_, lean_object* v_a_717_){
_start:
{
lean_object* v___x_719_; 
v___x_719_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v_a_707_, v_a_708_, v_a_716_);
return v___x_719_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___boxed(lean_object* v_a_720_, lean_object* v_a_721_, lean_object* v_a_722_, lean_object* v_a_723_, lean_object* v_a_724_, lean_object* v_a_725_, lean_object* v_a_726_, lean_object* v_a_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_){
_start:
{
lean_object* v_res_732_; 
v_res_732_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState(v_a_720_, v_a_721_, v_a_722_, v_a_723_, v_a_724_, v_a_725_, v_a_726_, v_a_727_, v_a_728_, v_a_729_, v_a_730_);
lean_dec(v_a_730_);
lean_dec_ref(v_a_729_);
lean_dec(v_a_728_);
lean_dec_ref(v_a_727_);
lean_dec(v_a_726_);
lean_dec_ref(v_a_725_);
lean_dec(v_a_724_);
lean_dec_ref(v_a_723_);
lean_dec(v_a_722_);
lean_dec(v_a_721_);
lean_dec_ref(v_a_720_);
return v_res_732_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg___lam__0(lean_object* v_ringId_733_, lean_object* v_f_734_, lean_object* v_s_735_){
_start:
{
lean_object* v_rings_736_; lean_object* v_exprToRingId_737_; lean_object* v_semirings_738_; lean_object* v_exprToSemiringId_739_; lean_object* v_ncRings_740_; lean_object* v_exprToNCRingId_741_; lean_object* v_ncSemirings_742_; lean_object* v_exprToNCSemiringId_743_; lean_object* v_steps_744_; uint8_t v_reportedMaxDegreeIssue_745_; lean_object* v___x_747_; uint8_t v_isShared_748_; uint8_t v_isSharedCheck_766_; 
v_rings_736_ = lean_ctor_get(v_s_735_, 0);
v_exprToRingId_737_ = lean_ctor_get(v_s_735_, 1);
v_semirings_738_ = lean_ctor_get(v_s_735_, 2);
v_exprToSemiringId_739_ = lean_ctor_get(v_s_735_, 3);
v_ncRings_740_ = lean_ctor_get(v_s_735_, 4);
v_exprToNCRingId_741_ = lean_ctor_get(v_s_735_, 5);
v_ncSemirings_742_ = lean_ctor_get(v_s_735_, 6);
v_exprToNCSemiringId_743_ = lean_ctor_get(v_s_735_, 7);
v_steps_744_ = lean_ctor_get(v_s_735_, 8);
v_reportedMaxDegreeIssue_745_ = lean_ctor_get_uint8(v_s_735_, sizeof(void*)*9);
v_isSharedCheck_766_ = !lean_is_exclusive(v_s_735_);
if (v_isSharedCheck_766_ == 0)
{
v___x_747_ = v_s_735_;
v_isShared_748_ = v_isSharedCheck_766_;
goto v_resetjp_746_;
}
else
{
lean_inc(v_steps_744_);
lean_inc(v_exprToNCSemiringId_743_);
lean_inc(v_ncSemirings_742_);
lean_inc(v_exprToNCRingId_741_);
lean_inc(v_ncRings_740_);
lean_inc(v_exprToSemiringId_739_);
lean_inc(v_semirings_738_);
lean_inc(v_exprToRingId_737_);
lean_inc(v_rings_736_);
lean_dec(v_s_735_);
v___x_747_ = lean_box(0);
v_isShared_748_ = v_isSharedCheck_766_;
goto v_resetjp_746_;
}
v_resetjp_746_:
{
lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; uint8_t v___x_754_; 
v___x_749_ = lean_unsigned_to_nat(1u);
v___x_750_ = lean_nat_add(v_ringId_733_, v___x_749_);
v___x_751_ = l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default;
v___x_752_ = l_Array_rightpad___redArg(v___x_750_, v___x_751_, v_rings_736_);
lean_dec(v___x_750_);
v___x_753_ = lean_array_get_size(v___x_752_);
v___x_754_ = lean_nat_dec_lt(v_ringId_733_, v___x_753_);
if (v___x_754_ == 0)
{
lean_object* v___x_756_; 
lean_dec_ref(v_f_734_);
if (v_isShared_748_ == 0)
{
lean_ctor_set(v___x_747_, 0, v___x_752_);
v___x_756_ = v___x_747_;
goto v_reusejp_755_;
}
else
{
lean_object* v_reuseFailAlloc_757_; 
v_reuseFailAlloc_757_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_757_, 0, v___x_752_);
lean_ctor_set(v_reuseFailAlloc_757_, 1, v_exprToRingId_737_);
lean_ctor_set(v_reuseFailAlloc_757_, 2, v_semirings_738_);
lean_ctor_set(v_reuseFailAlloc_757_, 3, v_exprToSemiringId_739_);
lean_ctor_set(v_reuseFailAlloc_757_, 4, v_ncRings_740_);
lean_ctor_set(v_reuseFailAlloc_757_, 5, v_exprToNCRingId_741_);
lean_ctor_set(v_reuseFailAlloc_757_, 6, v_ncSemirings_742_);
lean_ctor_set(v_reuseFailAlloc_757_, 7, v_exprToNCSemiringId_743_);
lean_ctor_set(v_reuseFailAlloc_757_, 8, v_steps_744_);
lean_ctor_set_uint8(v_reuseFailAlloc_757_, sizeof(void*)*9, v_reportedMaxDegreeIssue_745_);
v___x_756_ = v_reuseFailAlloc_757_;
goto v_reusejp_755_;
}
v_reusejp_755_:
{
return v___x_756_;
}
}
else
{
lean_object* v_v_758_; lean_object* v___x_759_; lean_object* v_xs_x27_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_764_; 
v_v_758_ = lean_array_fget(v___x_752_, v_ringId_733_);
v___x_759_ = lean_box(0);
v_xs_x27_760_ = lean_array_fset(v___x_752_, v_ringId_733_, v___x_759_);
v___x_761_ = lean_apply_1(v_f_734_, v_v_758_);
v___x_762_ = lean_array_fset(v_xs_x27_760_, v_ringId_733_, v___x_761_);
if (v_isShared_748_ == 0)
{
lean_ctor_set(v___x_747_, 0, v___x_762_);
v___x_764_ = v___x_747_;
goto v_reusejp_763_;
}
else
{
lean_object* v_reuseFailAlloc_765_; 
v_reuseFailAlloc_765_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_765_, 0, v___x_762_);
lean_ctor_set(v_reuseFailAlloc_765_, 1, v_exprToRingId_737_);
lean_ctor_set(v_reuseFailAlloc_765_, 2, v_semirings_738_);
lean_ctor_set(v_reuseFailAlloc_765_, 3, v_exprToSemiringId_739_);
lean_ctor_set(v_reuseFailAlloc_765_, 4, v_ncRings_740_);
lean_ctor_set(v_reuseFailAlloc_765_, 5, v_exprToNCRingId_741_);
lean_ctor_set(v_reuseFailAlloc_765_, 6, v_ncSemirings_742_);
lean_ctor_set(v_reuseFailAlloc_765_, 7, v_exprToNCSemiringId_743_);
lean_ctor_set(v_reuseFailAlloc_765_, 8, v_steps_744_);
lean_ctor_set_uint8(v_reuseFailAlloc_765_, sizeof(void*)*9, v_reportedMaxDegreeIssue_745_);
v___x_764_ = v_reuseFailAlloc_765_;
goto v_reusejp_763_;
}
v_reusejp_763_:
{
return v___x_764_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg___lam__0___boxed(lean_object* v_ringId_767_, lean_object* v_f_768_, lean_object* v_s_769_){
_start:
{
lean_object* v_res_770_; 
v_res_770_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg___lam__0(v_ringId_767_, v_f_768_, v_s_769_);
lean_dec(v_ringId_767_);
return v_res_770_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(lean_object* v_f_771_, lean_object* v_a_772_, lean_object* v_a_773_){
_start:
{
lean_object* v_ringId_775_; lean_object* v___f_776_; lean_object* v___x_777_; lean_object* v___x_778_; 
v_ringId_775_ = lean_ctor_get(v_a_772_, 0);
lean_inc(v_ringId_775_);
v___f_776_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_776_, 0, v_ringId_775_);
lean_closure_set(v___f_776_, 1, v_f_771_);
v___x_777_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
v___x_778_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_777_, v___f_776_, v_a_773_);
return v___x_778_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg___boxed(lean_object* v_f_779_, lean_object* v_a_780_, lean_object* v_a_781_, lean_object* v_a_782_){
_start:
{
lean_object* v_res_783_; 
v_res_783_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(v_f_779_, v_a_780_, v_a_781_);
lean_dec(v_a_781_);
lean_dec_ref(v_a_780_);
return v_res_783_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState(lean_object* v_f_784_, lean_object* v_a_785_, lean_object* v_a_786_, lean_object* v_a_787_, lean_object* v_a_788_, lean_object* v_a_789_, lean_object* v_a_790_, lean_object* v_a_791_, lean_object* v_a_792_, lean_object* v_a_793_, lean_object* v_a_794_, lean_object* v_a_795_){
_start:
{
lean_object* v___x_797_; 
v___x_797_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(v_f_784_, v_a_785_, v_a_786_);
return v___x_797_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___boxed(lean_object* v_f_798_, lean_object* v_a_799_, lean_object* v_a_800_, lean_object* v_a_801_, lean_object* v_a_802_, lean_object* v_a_803_, lean_object* v_a_804_, lean_object* v_a_805_, lean_object* v_a_806_, lean_object* v_a_807_, lean_object* v_a_808_, lean_object* v_a_809_, lean_object* v_a_810_){
_start:
{
lean_object* v_res_811_; 
v_res_811_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState(v_f_798_, v_a_799_, v_a_800_, v_a_801_, v_a_802_, v_a_803_, v_a_804_, v_a_805_, v_a_806_, v_a_807_, v_a_808_, v_a_809_);
lean_dec(v_a_809_);
lean_dec_ref(v_a_808_);
lean_dec(v_a_807_);
lean_dec_ref(v_a_806_);
lean_dec(v_a_805_);
lean_dec_ref(v_a_804_);
lean_dec(v_a_803_);
lean_dec_ref(v_a_802_);
lean_dec(v_a_801_);
lean_dec(v_a_800_);
lean_dec_ref(v_a_799_);
return v_res_811_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM___closed__1(void){
_start:
{
lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; 
v___x_813_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM___closed__0));
v___x_814_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___boxed), 12, 0);
v___x_815_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_815_, 0, v___x_814_);
lean_ctor_set(v___x_815_, 1, v___x_813_);
return v___x_815_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM(void){
_start:
{
lean_object* v___x_816_; 
v___x_816_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM___closed__1);
return v___x_816_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___lam__0(lean_object* v___x_817_, lean_object* v_x_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_){
_start:
{
lean_object* v___x_831_; 
v___x_831_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v___y_819_, v___y_820_, v___y_828_);
if (lean_obj_tag(v___x_831_) == 0)
{
lean_object* v_a_832_; lean_object* v___x_834_; uint8_t v_isShared_835_; uint8_t v_isSharedCheck_848_; 
v_a_832_ = lean_ctor_get(v___x_831_, 0);
v_isSharedCheck_848_ = !lean_is_exclusive(v___x_831_);
if (v_isSharedCheck_848_ == 0)
{
v___x_834_ = v___x_831_;
v_isShared_835_ = v_isSharedCheck_848_;
goto v_resetjp_833_;
}
else
{
lean_inc(v_a_832_);
lean_dec(v___x_831_);
v___x_834_ = lean_box(0);
v_isShared_835_ = v_isSharedCheck_848_;
goto v_resetjp_833_;
}
v_resetjp_833_:
{
lean_object* v_toRingState_836_; lean_object* v_vars_837_; lean_object* v_size_838_; uint8_t v___x_839_; 
v_toRingState_836_ = lean_ctor_get(v_a_832_, 0);
lean_inc_ref(v_toRingState_836_);
lean_dec(v_a_832_);
v_vars_837_ = lean_ctor_get(v_toRingState_836_, 0);
lean_inc_ref(v_vars_837_);
lean_dec_ref(v_toRingState_836_);
v_size_838_ = lean_ctor_get(v_vars_837_, 2);
v___x_839_ = lean_nat_dec_lt(v_x_818_, v_size_838_);
if (v___x_839_ == 0)
{
lean_object* v___x_840_; lean_object* v___x_842_; 
lean_dec_ref(v_vars_837_);
v___x_840_ = l_outOfBounds___redArg(v___x_817_);
if (v_isShared_835_ == 0)
{
lean_ctor_set(v___x_834_, 0, v___x_840_);
v___x_842_ = v___x_834_;
goto v_reusejp_841_;
}
else
{
lean_object* v_reuseFailAlloc_843_; 
v_reuseFailAlloc_843_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_843_, 0, v___x_840_);
v___x_842_ = v_reuseFailAlloc_843_;
goto v_reusejp_841_;
}
v_reusejp_841_:
{
return v___x_842_;
}
}
else
{
lean_object* v___x_844_; lean_object* v___x_846_; 
v___x_844_ = l_Lean_PersistentArray_get_x21___redArg(v___x_817_, v_vars_837_, v_x_818_);
lean_dec_ref(v_vars_837_);
if (v_isShared_835_ == 0)
{
lean_ctor_set(v___x_834_, 0, v___x_844_);
v___x_846_ = v___x_834_;
goto v_reusejp_845_;
}
else
{
lean_object* v_reuseFailAlloc_847_; 
v_reuseFailAlloc_847_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_847_, 0, v___x_844_);
v___x_846_ = v_reuseFailAlloc_847_;
goto v_reusejp_845_;
}
v_reusejp_845_:
{
return v___x_846_;
}
}
}
}
else
{
lean_object* v_a_849_; lean_object* v___x_851_; uint8_t v_isShared_852_; uint8_t v_isSharedCheck_856_; 
v_a_849_ = lean_ctor_get(v___x_831_, 0);
v_isSharedCheck_856_ = !lean_is_exclusive(v___x_831_);
if (v_isSharedCheck_856_ == 0)
{
v___x_851_ = v___x_831_;
v_isShared_852_ = v_isSharedCheck_856_;
goto v_resetjp_850_;
}
else
{
lean_inc(v_a_849_);
lean_dec(v___x_831_);
v___x_851_ = lean_box(0);
v_isShared_852_ = v_isSharedCheck_856_;
goto v_resetjp_850_;
}
v_resetjp_850_:
{
lean_object* v___x_854_; 
if (v_isShared_852_ == 0)
{
v___x_854_ = v___x_851_;
goto v_reusejp_853_;
}
else
{
lean_object* v_reuseFailAlloc_855_; 
v_reuseFailAlloc_855_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_855_, 0, v_a_849_);
v___x_854_ = v_reuseFailAlloc_855_;
goto v_reusejp_853_;
}
v_reusejp_853_:
{
return v___x_854_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___lam__0___boxed(lean_object* v___x_857_, lean_object* v_x_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_){
_start:
{
lean_object* v_res_871_; 
v_res_871_ = l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___lam__0(v___x_857_, v_x_858_, v___y_859_, v___y_860_, v___y_861_, v___y_862_, v___y_863_, v___y_864_, v___y_865_, v___y_866_, v___y_867_, v___y_868_, v___y_869_);
lean_dec(v___y_869_);
lean_dec_ref(v___y_868_);
lean_dec(v___y_867_);
lean_dec_ref(v___y_866_);
lean_dec(v___y_865_);
lean_dec_ref(v___y_864_);
lean_dec(v___y_863_);
lean_dec_ref(v___y_862_);
lean_dec(v___y_861_);
lean_dec(v___y_860_);
lean_dec_ref(v___y_859_);
lean_dec(v_x_858_);
lean_dec_ref(v___x_857_);
return v_res_871_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___closed__0(void){
_start:
{
lean_object* v___x_872_; lean_object* v___f_873_; 
v___x_872_ = l_Lean_instInhabitedExpr;
v___f_873_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___lam__0___boxed), 14, 1);
lean_closure_set(v___f_873_, 0, v___x_872_);
return v___f_873_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM(void){
_start:
{
lean_object* v___f_874_; 
v___f_874_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___closed__0, &l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___closed__0_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___closed__0);
return v___f_874_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_withCheckCoeffDvd___redArg(lean_object* v_x_875_, lean_object* v_a_876_, lean_object* v_a_877_, lean_object* v_a_878_, lean_object* v_a_879_, lean_object* v_a_880_, lean_object* v_a_881_, lean_object* v_a_882_, lean_object* v_a_883_, lean_object* v_a_884_, lean_object* v_a_885_, lean_object* v_a_886_){
_start:
{
lean_object* v_ringId_888_; uint8_t v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; 
v_ringId_888_ = lean_ctor_get(v_a_876_, 0);
v___x_889_ = 1;
lean_inc(v_ringId_888_);
v___x_890_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_890_, 0, v_ringId_888_);
lean_ctor_set_uint8(v___x_890_, sizeof(void*)*1, v___x_889_);
lean_inc(v_a_886_);
lean_inc_ref(v_a_885_);
lean_inc(v_a_884_);
lean_inc_ref(v_a_883_);
lean_inc(v_a_882_);
lean_inc_ref(v_a_881_);
lean_inc(v_a_880_);
lean_inc_ref(v_a_879_);
lean_inc(v_a_878_);
lean_inc(v_a_877_);
v___x_891_ = lean_apply_12(v_x_875_, v___x_890_, v_a_877_, v_a_878_, v_a_879_, v_a_880_, v_a_881_, v_a_882_, v_a_883_, v_a_884_, v_a_885_, v_a_886_, lean_box(0));
return v___x_891_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_withCheckCoeffDvd___redArg___boxed(lean_object* v_x_892_, lean_object* v_a_893_, lean_object* v_a_894_, lean_object* v_a_895_, lean_object* v_a_896_, lean_object* v_a_897_, lean_object* v_a_898_, lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_, lean_object* v_a_903_, lean_object* v_a_904_){
_start:
{
lean_object* v_res_905_; 
v_res_905_ = l_Lean_Meta_Grind_Arith_CommRing_withCheckCoeffDvd___redArg(v_x_892_, v_a_893_, v_a_894_, v_a_895_, v_a_896_, v_a_897_, v_a_898_, v_a_899_, v_a_900_, v_a_901_, v_a_902_, v_a_903_);
lean_dec(v_a_903_);
lean_dec_ref(v_a_902_);
lean_dec(v_a_901_);
lean_dec_ref(v_a_900_);
lean_dec(v_a_899_);
lean_dec_ref(v_a_898_);
lean_dec(v_a_897_);
lean_dec_ref(v_a_896_);
lean_dec(v_a_895_);
lean_dec(v_a_894_);
lean_dec_ref(v_a_893_);
return v_res_905_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_withCheckCoeffDvd(lean_object* v_00_u03b1_906_, lean_object* v_x_907_, lean_object* v_a_908_, lean_object* v_a_909_, lean_object* v_a_910_, lean_object* v_a_911_, lean_object* v_a_912_, lean_object* v_a_913_, lean_object* v_a_914_, lean_object* v_a_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_){
_start:
{
lean_object* v_ringId_920_; uint8_t v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; 
v_ringId_920_ = lean_ctor_get(v_a_908_, 0);
v___x_921_ = 1;
lean_inc(v_ringId_920_);
v___x_922_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_922_, 0, v_ringId_920_);
lean_ctor_set_uint8(v___x_922_, sizeof(void*)*1, v___x_921_);
lean_inc(v_a_918_);
lean_inc_ref(v_a_917_);
lean_inc(v_a_916_);
lean_inc_ref(v_a_915_);
lean_inc(v_a_914_);
lean_inc_ref(v_a_913_);
lean_inc(v_a_912_);
lean_inc_ref(v_a_911_);
lean_inc(v_a_910_);
lean_inc(v_a_909_);
v___x_923_ = lean_apply_12(v_x_907_, v___x_922_, v_a_909_, v_a_910_, v_a_911_, v_a_912_, v_a_913_, v_a_914_, v_a_915_, v_a_916_, v_a_917_, v_a_918_, lean_box(0));
return v___x_923_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_withCheckCoeffDvd___boxed(lean_object* v_00_u03b1_924_, lean_object* v_x_925_, lean_object* v_a_926_, lean_object* v_a_927_, lean_object* v_a_928_, lean_object* v_a_929_, lean_object* v_a_930_, lean_object* v_a_931_, lean_object* v_a_932_, lean_object* v_a_933_, lean_object* v_a_934_, lean_object* v_a_935_, lean_object* v_a_936_, lean_object* v_a_937_){
_start:
{
lean_object* v_res_938_; 
v_res_938_ = l_Lean_Meta_Grind_Arith_CommRing_withCheckCoeffDvd(v_00_u03b1_924_, v_x_925_, v_a_926_, v_a_927_, v_a_928_, v_a_929_, v_a_930_, v_a_931_, v_a_932_, v_a_933_, v_a_934_, v_a_935_, v_a_936_);
lean_dec(v_a_936_);
lean_dec_ref(v_a_935_);
lean_dec(v_a_934_);
lean_dec_ref(v_a_933_);
lean_dec(v_a_932_);
lean_dec_ref(v_a_931_);
lean_dec(v_a_930_);
lean_dec_ref(v_a_929_);
lean_dec(v_a_928_);
lean_dec(v_a_927_);
lean_dec_ref(v_a_926_);
return v_res_938_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd___redArg(lean_object* v_a_939_){
_start:
{
uint8_t v_checkCoeffDvd_941_; lean_object* v___x_942_; lean_object* v___x_943_; 
v_checkCoeffDvd_941_ = lean_ctor_get_uint8(v_a_939_, sizeof(void*)*1);
v___x_942_ = lean_box(v_checkCoeffDvd_941_);
v___x_943_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_943_, 0, v___x_942_);
return v___x_943_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd___redArg___boxed(lean_object* v_a_944_, lean_object* v_a_945_){
_start:
{
lean_object* v_res_946_; 
v_res_946_ = l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd___redArg(v_a_944_);
lean_dec_ref(v_a_944_);
return v_res_946_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd(lean_object* v_a_947_, lean_object* v_a_948_, lean_object* v_a_949_, lean_object* v_a_950_, lean_object* v_a_951_, lean_object* v_a_952_, lean_object* v_a_953_, lean_object* v_a_954_, lean_object* v_a_955_, lean_object* v_a_956_, lean_object* v_a_957_){
_start:
{
lean_object* v___x_959_; 
v___x_959_ = l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd___redArg(v_a_947_);
return v___x_959_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd___boxed(lean_object* v_a_960_, lean_object* v_a_961_, lean_object* v_a_962_, lean_object* v_a_963_, lean_object* v_a_964_, lean_object* v_a_965_, lean_object* v_a_966_, lean_object* v_a_967_, lean_object* v_a_968_, lean_object* v_a_969_, lean_object* v_a_970_, lean_object* v_a_971_){
_start:
{
lean_object* v_res_972_; 
v_res_972_ = l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd(v_a_960_, v_a_961_, v_a_962_, v_a_963_, v_a_964_, v_a_965_, v_a_966_, v_a_967_, v_a_968_, v_a_969_, v_a_970_);
lean_dec(v_a_970_);
lean_dec_ref(v_a_969_);
lean_dec(v_a_968_);
lean_dec_ref(v_a_967_);
lean_dec(v_a_966_);
lean_dec_ref(v_a_965_);
lean_dec(v_a_964_);
lean_dec_ref(v_a_963_);
lean_dec(v_a_962_);
lean_dec(v_a_961_);
lean_dec_ref(v_a_960_);
return v_res_972_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_973_, lean_object* v_vals_974_, lean_object* v_i_975_, lean_object* v_k_976_){
_start:
{
lean_object* v___x_977_; uint8_t v___x_978_; 
v___x_977_ = lean_array_get_size(v_keys_973_);
v___x_978_ = lean_nat_dec_lt(v_i_975_, v___x_977_);
if (v___x_978_ == 0)
{
lean_object* v___x_979_; 
lean_dec(v_i_975_);
v___x_979_ = lean_box(0);
return v___x_979_;
}
else
{
lean_object* v_k_x27_980_; size_t v___x_981_; size_t v___x_982_; uint8_t v___x_983_; 
v_k_x27_980_ = lean_array_fget_borrowed(v_keys_973_, v_i_975_);
v___x_981_ = lean_ptr_addr(v_k_976_);
v___x_982_ = lean_ptr_addr(v_k_x27_980_);
v___x_983_ = lean_usize_dec_eq(v___x_981_, v___x_982_);
if (v___x_983_ == 0)
{
lean_object* v___x_984_; lean_object* v___x_985_; 
v___x_984_ = lean_unsigned_to_nat(1u);
v___x_985_ = lean_nat_add(v_i_975_, v___x_984_);
lean_dec(v_i_975_);
v_i_975_ = v___x_985_;
goto _start;
}
else
{
lean_object* v___x_987_; lean_object* v___x_988_; 
v___x_987_ = lean_array_fget_borrowed(v_vals_974_, v_i_975_);
lean_dec(v_i_975_);
lean_inc(v___x_987_);
v___x_988_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_988_, 0, v___x_987_);
return v___x_988_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_989_, lean_object* v_vals_990_, lean_object* v_i_991_, lean_object* v_k_992_){
_start:
{
lean_object* v_res_993_; 
v_res_993_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___redArg(v_keys_989_, v_vals_990_, v_i_991_, v_k_992_);
lean_dec_ref(v_k_992_);
lean_dec_ref(v_vals_990_);
lean_dec_ref(v_keys_989_);
return v_res_993_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___redArg(lean_object* v_x_994_, size_t v_x_995_, lean_object* v_x_996_){
_start:
{
if (lean_obj_tag(v_x_994_) == 0)
{
lean_object* v_es_997_; lean_object* v___x_998_; size_t v___x_999_; size_t v___x_1000_; lean_object* v_j_1001_; lean_object* v___x_1002_; 
v_es_997_ = lean_ctor_get(v_x_994_, 0);
v___x_998_ = lean_box(2);
v___x_999_ = ((size_t)31ULL);
v___x_1000_ = lean_usize_land(v_x_995_, v___x_999_);
v_j_1001_ = lean_usize_to_nat(v___x_1000_);
v___x_1002_ = lean_array_get_borrowed(v___x_998_, v_es_997_, v_j_1001_);
lean_dec(v_j_1001_);
switch(lean_obj_tag(v___x_1002_))
{
case 0:
{
lean_object* v_key_1003_; lean_object* v_val_1004_; size_t v___x_1005_; size_t v___x_1006_; uint8_t v___x_1007_; 
v_key_1003_ = lean_ctor_get(v___x_1002_, 0);
v_val_1004_ = lean_ctor_get(v___x_1002_, 1);
v___x_1005_ = lean_ptr_addr(v_x_996_);
v___x_1006_ = lean_ptr_addr(v_key_1003_);
v___x_1007_ = lean_usize_dec_eq(v___x_1005_, v___x_1006_);
if (v___x_1007_ == 0)
{
lean_object* v___x_1008_; 
v___x_1008_ = lean_box(0);
return v___x_1008_;
}
else
{
lean_object* v___x_1009_; 
lean_inc(v_val_1004_);
v___x_1009_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1009_, 0, v_val_1004_);
return v___x_1009_;
}
}
case 1:
{
lean_object* v_node_1010_; size_t v___x_1011_; size_t v___x_1012_; 
v_node_1010_ = lean_ctor_get(v___x_1002_, 0);
v___x_1011_ = ((size_t)5ULL);
v___x_1012_ = lean_usize_shift_right(v_x_995_, v___x_1011_);
v_x_994_ = v_node_1010_;
v_x_995_ = v___x_1012_;
goto _start;
}
default: 
{
lean_object* v___x_1014_; 
v___x_1014_ = lean_box(0);
return v___x_1014_;
}
}
}
else
{
lean_object* v_ks_1015_; lean_object* v_vs_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; 
v_ks_1015_ = lean_ctor_get(v_x_994_, 0);
v_vs_1016_ = lean_ctor_get(v_x_994_, 1);
v___x_1017_ = lean_unsigned_to_nat(0u);
v___x_1018_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___redArg(v_ks_1015_, v_vs_1016_, v___x_1017_, v_x_996_);
return v___x_1018_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_1019_, lean_object* v_x_1020_, lean_object* v_x_1021_){
_start:
{
size_t v_x_905__boxed_1022_; lean_object* v_res_1023_; 
v_x_905__boxed_1022_ = lean_unbox_usize(v_x_1020_);
lean_dec(v_x_1020_);
v_res_1023_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___redArg(v_x_1019_, v_x_905__boxed_1022_, v_x_1021_);
lean_dec_ref(v_x_1021_);
lean_dec_ref(v_x_1019_);
return v_res_1023_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___redArg(lean_object* v_x_1024_, lean_object* v_x_1025_){
_start:
{
size_t v___x_1026_; size_t v___x_1027_; size_t v___x_1028_; uint64_t v___x_1029_; size_t v___x_1030_; lean_object* v___x_1031_; 
v___x_1026_ = lean_ptr_addr(v_x_1025_);
v___x_1027_ = ((size_t)3ULL);
v___x_1028_ = lean_usize_shift_right(v___x_1026_, v___x_1027_);
v___x_1029_ = lean_usize_to_uint64(v___x_1028_);
v___x_1030_ = lean_uint64_to_usize(v___x_1029_);
v___x_1031_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___redArg(v_x_1024_, v___x_1030_, v_x_1025_);
return v___x_1031_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___redArg___boxed(lean_object* v_x_1032_, lean_object* v_x_1033_){
_start:
{
lean_object* v_res_1034_; 
v_res_1034_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___redArg(v_x_1032_, v_x_1033_);
lean_dec_ref(v_x_1033_);
lean_dec_ref(v_x_1032_);
return v_res_1034_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___redArg(lean_object* v_e_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_){
_start:
{
lean_object* v___x_1039_; 
v___x_1039_ = l_Lean_Meta_Grind_Arith_CommRing_get_x27___redArg(v_a_1036_, v_a_1037_);
if (lean_obj_tag(v___x_1039_) == 0)
{
lean_object* v_a_1040_; lean_object* v___x_1042_; uint8_t v_isShared_1043_; uint8_t v_isSharedCheck_1049_; 
v_a_1040_ = lean_ctor_get(v___x_1039_, 0);
v_isSharedCheck_1049_ = !lean_is_exclusive(v___x_1039_);
if (v_isSharedCheck_1049_ == 0)
{
v___x_1042_ = v___x_1039_;
v_isShared_1043_ = v_isSharedCheck_1049_;
goto v_resetjp_1041_;
}
else
{
lean_inc(v_a_1040_);
lean_dec(v___x_1039_);
v___x_1042_ = lean_box(0);
v_isShared_1043_ = v_isSharedCheck_1049_;
goto v_resetjp_1041_;
}
v_resetjp_1041_:
{
lean_object* v_exprToRingId_1044_; lean_object* v___x_1045_; lean_object* v___x_1047_; 
v_exprToRingId_1044_ = lean_ctor_get(v_a_1040_, 1);
lean_inc_ref(v_exprToRingId_1044_);
lean_dec(v_a_1040_);
v___x_1045_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___redArg(v_exprToRingId_1044_, v_e_1035_);
lean_dec_ref(v_exprToRingId_1044_);
if (v_isShared_1043_ == 0)
{
lean_ctor_set(v___x_1042_, 0, v___x_1045_);
v___x_1047_ = v___x_1042_;
goto v_reusejp_1046_;
}
else
{
lean_object* v_reuseFailAlloc_1048_; 
v_reuseFailAlloc_1048_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1048_, 0, v___x_1045_);
v___x_1047_ = v_reuseFailAlloc_1048_;
goto v_reusejp_1046_;
}
v_reusejp_1046_:
{
return v___x_1047_;
}
}
}
else
{
lean_object* v_a_1050_; lean_object* v___x_1052_; uint8_t v_isShared_1053_; uint8_t v_isSharedCheck_1057_; 
v_a_1050_ = lean_ctor_get(v___x_1039_, 0);
v_isSharedCheck_1057_ = !lean_is_exclusive(v___x_1039_);
if (v_isSharedCheck_1057_ == 0)
{
v___x_1052_ = v___x_1039_;
v_isShared_1053_ = v_isSharedCheck_1057_;
goto v_resetjp_1051_;
}
else
{
lean_inc(v_a_1050_);
lean_dec(v___x_1039_);
v___x_1052_ = lean_box(0);
v_isShared_1053_ = v_isSharedCheck_1057_;
goto v_resetjp_1051_;
}
v_resetjp_1051_:
{
lean_object* v___x_1055_; 
if (v_isShared_1053_ == 0)
{
v___x_1055_ = v___x_1052_;
goto v_reusejp_1054_;
}
else
{
lean_object* v_reuseFailAlloc_1056_; 
v_reuseFailAlloc_1056_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1056_, 0, v_a_1050_);
v___x_1055_ = v_reuseFailAlloc_1056_;
goto v_reusejp_1054_;
}
v_reusejp_1054_:
{
return v___x_1055_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___redArg___boxed(lean_object* v_e_1058_, lean_object* v_a_1059_, lean_object* v_a_1060_, lean_object* v_a_1061_){
_start:
{
lean_object* v_res_1062_; 
v_res_1062_ = l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___redArg(v_e_1058_, v_a_1059_, v_a_1060_);
lean_dec_ref(v_a_1060_);
lean_dec(v_a_1059_);
lean_dec_ref(v_e_1058_);
return v_res_1062_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f(lean_object* v_e_1063_, lean_object* v_a_1064_, lean_object* v_a_1065_, lean_object* v_a_1066_, lean_object* v_a_1067_, lean_object* v_a_1068_, lean_object* v_a_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_, lean_object* v_a_1073_){
_start:
{
lean_object* v___x_1075_; 
v___x_1075_ = l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___redArg(v_e_1063_, v_a_1064_, v_a_1072_);
return v___x_1075_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___boxed(lean_object* v_e_1076_, lean_object* v_a_1077_, lean_object* v_a_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_, lean_object* v_a_1084_, lean_object* v_a_1085_, lean_object* v_a_1086_, lean_object* v_a_1087_){
_start:
{
lean_object* v_res_1088_; 
v_res_1088_ = l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f(v_e_1076_, v_a_1077_, v_a_1078_, v_a_1079_, v_a_1080_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_, v_a_1085_, v_a_1086_);
lean_dec(v_a_1086_);
lean_dec_ref(v_a_1085_);
lean_dec(v_a_1084_);
lean_dec_ref(v_a_1083_);
lean_dec(v_a_1082_);
lean_dec_ref(v_a_1081_);
lean_dec(v_a_1080_);
lean_dec_ref(v_a_1079_);
lean_dec(v_a_1078_);
lean_dec(v_a_1077_);
lean_dec_ref(v_e_1076_);
return v_res_1088_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0(lean_object* v_00_u03b2_1089_, lean_object* v_x_1090_, lean_object* v_x_1091_){
_start:
{
lean_object* v___x_1092_; 
v___x_1092_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___redArg(v_x_1090_, v_x_1091_);
return v___x_1092_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___boxed(lean_object* v_00_u03b2_1093_, lean_object* v_x_1094_, lean_object* v_x_1095_){
_start:
{
lean_object* v_res_1096_; 
v_res_1096_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0(v_00_u03b2_1093_, v_x_1094_, v_x_1095_);
lean_dec_ref(v_x_1095_);
lean_dec_ref(v_x_1094_);
return v_res_1096_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0(lean_object* v_00_u03b2_1097_, lean_object* v_x_1098_, size_t v_x_1099_, lean_object* v_x_1100_){
_start:
{
lean_object* v___x_1101_; 
v___x_1101_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___redArg(v_x_1098_, v_x_1099_, v_x_1100_);
return v___x_1101_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1102_, lean_object* v_x_1103_, lean_object* v_x_1104_, lean_object* v_x_1105_){
_start:
{
size_t v_x_1026__boxed_1106_; lean_object* v_res_1107_; 
v_x_1026__boxed_1106_ = lean_unbox_usize(v_x_1104_);
lean_dec(v_x_1104_);
v_res_1107_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0(v_00_u03b2_1102_, v_x_1103_, v_x_1026__boxed_1106_, v_x_1105_);
lean_dec_ref(v_x_1105_);
lean_dec_ref(v_x_1103_);
return v_res_1107_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1108_, lean_object* v_keys_1109_, lean_object* v_vals_1110_, lean_object* v_heq_1111_, lean_object* v_i_1112_, lean_object* v_k_1113_){
_start:
{
lean_object* v___x_1114_; 
v___x_1114_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___redArg(v_keys_1109_, v_vals_1110_, v_i_1112_, v_k_1113_);
return v___x_1114_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1115_, lean_object* v_keys_1116_, lean_object* v_vals_1117_, lean_object* v_heq_1118_, lean_object* v_i_1119_, lean_object* v_k_1120_){
_start:
{
lean_object* v_res_1121_; 
v_res_1121_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1(v_00_u03b2_1115_, v_keys_1116_, v_vals_1117_, v_heq_1118_, v_i_1119_, v_k_1120_);
lean_dec_ref(v_k_1120_);
lean_dec_ref(v_vals_1117_);
lean_dec_ref(v_keys_1116_);
return v_res_1121_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___redArg___lam__0(lean_object* v_toPure_1122_, lean_object* v_____do__lift_1123_){
_start:
{
lean_object* v_charInst_x3f_1127_; 
v_charInst_x3f_1127_ = lean_ctor_get(v_____do__lift_1123_, 5);
lean_inc(v_charInst_x3f_1127_);
lean_dec_ref(v_____do__lift_1123_);
if (lean_obj_tag(v_charInst_x3f_1127_) == 1)
{
lean_object* v_val_1128_; lean_object* v___x_1130_; uint8_t v_isShared_1131_; uint8_t v_isSharedCheck_1139_; 
v_val_1128_ = lean_ctor_get(v_charInst_x3f_1127_, 0);
v_isSharedCheck_1139_ = !lean_is_exclusive(v_charInst_x3f_1127_);
if (v_isSharedCheck_1139_ == 0)
{
v___x_1130_ = v_charInst_x3f_1127_;
v_isShared_1131_ = v_isSharedCheck_1139_;
goto v_resetjp_1129_;
}
else
{
lean_inc(v_val_1128_);
lean_dec(v_charInst_x3f_1127_);
v___x_1130_ = lean_box(0);
v_isShared_1131_ = v_isSharedCheck_1139_;
goto v_resetjp_1129_;
}
v_resetjp_1129_:
{
lean_object* v_snd_1132_; lean_object* v___x_1133_; uint8_t v___x_1134_; 
v_snd_1132_ = lean_ctor_get(v_val_1128_, 1);
lean_inc(v_snd_1132_);
lean_dec(v_val_1128_);
v___x_1133_ = lean_unsigned_to_nat(0u);
v___x_1134_ = lean_nat_dec_eq(v_snd_1132_, v___x_1133_);
if (v___x_1134_ == 0)
{
lean_object* v___x_1136_; 
if (v_isShared_1131_ == 0)
{
lean_ctor_set(v___x_1130_, 0, v_snd_1132_);
v___x_1136_ = v___x_1130_;
goto v_reusejp_1135_;
}
else
{
lean_object* v_reuseFailAlloc_1138_; 
v_reuseFailAlloc_1138_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1138_, 0, v_snd_1132_);
v___x_1136_ = v_reuseFailAlloc_1138_;
goto v_reusejp_1135_;
}
v_reusejp_1135_:
{
lean_object* v___x_1137_; 
v___x_1137_ = lean_apply_2(v_toPure_1122_, lean_box(0), v___x_1136_);
return v___x_1137_;
}
}
else
{
lean_dec(v_snd_1132_);
lean_del_object(v___x_1130_);
goto v___jp_1124_;
}
}
}
else
{
lean_dec(v_charInst_x3f_1127_);
goto v___jp_1124_;
}
v___jp_1124_:
{
lean_object* v___x_1125_; lean_object* v___x_1126_; 
v___x_1125_ = lean_box(0);
v___x_1126_ = lean_apply_2(v_toPure_1122_, lean_box(0), v___x_1125_);
return v___x_1126_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___redArg(lean_object* v_inst_1140_, lean_object* v_inst_1141_){
_start:
{
lean_object* v_toApplicative_1142_; lean_object* v_toBind_1143_; lean_object* v_getRing_1144_; lean_object* v_toPure_1145_; lean_object* v___f_1146_; lean_object* v___x_1147_; 
v_toApplicative_1142_ = lean_ctor_get(v_inst_1140_, 0);
lean_inc_ref(v_toApplicative_1142_);
v_toBind_1143_ = lean_ctor_get(v_inst_1140_, 1);
lean_inc(v_toBind_1143_);
lean_dec_ref(v_inst_1140_);
v_getRing_1144_ = lean_ctor_get(v_inst_1141_, 0);
lean_inc(v_getRing_1144_);
lean_dec_ref(v_inst_1141_);
v_toPure_1145_ = lean_ctor_get(v_toApplicative_1142_, 1);
lean_inc(v_toPure_1145_);
lean_dec_ref(v_toApplicative_1142_);
v___f_1146_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1146_, 0, v_toPure_1145_);
v___x_1147_ = lean_apply_4(v_toBind_1143_, lean_box(0), lean_box(0), v_getRing_1144_, v___f_1146_);
return v___x_1147_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f(lean_object* v_m_1148_, lean_object* v_inst_1149_, lean_object* v_inst_1150_){
_start:
{
lean_object* v___x_1151_; 
v___x_1151_ = l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___redArg(v_inst_1149_, v_inst_1150_);
return v___x_1151_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroCharInst_x3f___redArg___lam__0(lean_object* v_toPure_1152_, lean_object* v_____do__lift_1153_){
_start:
{
lean_object* v_charInst_x3f_1157_; 
v_charInst_x3f_1157_ = lean_ctor_get(v_____do__lift_1153_, 5);
lean_inc(v_charInst_x3f_1157_);
lean_dec_ref(v_____do__lift_1153_);
if (lean_obj_tag(v_charInst_x3f_1157_) == 1)
{
lean_object* v_val_1158_; lean_object* v_snd_1159_; lean_object* v___x_1160_; uint8_t v___x_1161_; 
v_val_1158_ = lean_ctor_get(v_charInst_x3f_1157_, 0);
v_snd_1159_ = lean_ctor_get(v_val_1158_, 1);
v___x_1160_ = lean_unsigned_to_nat(0u);
v___x_1161_ = lean_nat_dec_eq(v_snd_1159_, v___x_1160_);
if (v___x_1161_ == 0)
{
lean_object* v___x_1162_; 
v___x_1162_ = lean_apply_2(v_toPure_1152_, lean_box(0), v_charInst_x3f_1157_);
return v___x_1162_;
}
else
{
lean_dec_ref_known(v_charInst_x3f_1157_, 1);
goto v___jp_1154_;
}
}
else
{
lean_dec(v_charInst_x3f_1157_);
goto v___jp_1154_;
}
v___jp_1154_:
{
lean_object* v___x_1155_; lean_object* v___x_1156_; 
v___x_1155_ = lean_box(0);
v___x_1156_ = lean_apply_2(v_toPure_1152_, lean_box(0), v___x_1155_);
return v___x_1156_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroCharInst_x3f___redArg(lean_object* v_inst_1163_, lean_object* v_inst_1164_){
_start:
{
lean_object* v_toApplicative_1165_; lean_object* v_toBind_1166_; lean_object* v_getRing_1167_; lean_object* v_toPure_1168_; lean_object* v___f_1169_; lean_object* v___x_1170_; 
v_toApplicative_1165_ = lean_ctor_get(v_inst_1163_, 0);
lean_inc_ref(v_toApplicative_1165_);
v_toBind_1166_ = lean_ctor_get(v_inst_1163_, 1);
lean_inc(v_toBind_1166_);
lean_dec_ref(v_inst_1163_);
v_getRing_1167_ = lean_ctor_get(v_inst_1164_, 0);
lean_inc(v_getRing_1167_);
lean_dec_ref(v_inst_1164_);
v_toPure_1168_ = lean_ctor_get(v_toApplicative_1165_, 1);
lean_inc(v_toPure_1168_);
lean_dec_ref(v_toApplicative_1165_);
v___f_1169_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_nonzeroCharInst_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1169_, 0, v_toPure_1168_);
v___x_1170_ = lean_apply_4(v_toBind_1166_, lean_box(0), lean_box(0), v_getRing_1167_, v___f_1169_);
return v___x_1170_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroCharInst_x3f(lean_object* v_m_1171_, lean_object* v_inst_1172_, lean_object* v_inst_1173_){
_start:
{
lean_object* v___x_1174_; 
v___x_1174_ = l_Lean_Meta_Grind_Arith_CommRing_nonzeroCharInst_x3f___redArg(v_inst_1172_, v_inst_1173_);
return v___x_1174_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_charOneInst_x3f___redArg___lam__0(lean_object* v_toPure_1175_, lean_object* v_____do__lift_1176_){
_start:
{
lean_object* v_charInst_x3f_1180_; 
v_charInst_x3f_1180_ = lean_ctor_get(v_____do__lift_1176_, 5);
lean_inc(v_charInst_x3f_1180_);
lean_dec_ref(v_____do__lift_1176_);
if (lean_obj_tag(v_charInst_x3f_1180_) == 1)
{
lean_object* v_val_1181_; lean_object* v___x_1183_; uint8_t v_isShared_1184_; uint8_t v_isSharedCheck_1193_; 
v_val_1181_ = lean_ctor_get(v_charInst_x3f_1180_, 0);
v_isSharedCheck_1193_ = !lean_is_exclusive(v_charInst_x3f_1180_);
if (v_isSharedCheck_1193_ == 0)
{
v___x_1183_ = v_charInst_x3f_1180_;
v_isShared_1184_ = v_isSharedCheck_1193_;
goto v_resetjp_1182_;
}
else
{
lean_inc(v_val_1181_);
lean_dec(v_charInst_x3f_1180_);
v___x_1183_ = lean_box(0);
v_isShared_1184_ = v_isSharedCheck_1193_;
goto v_resetjp_1182_;
}
v_resetjp_1182_:
{
lean_object* v_fst_1185_; lean_object* v_snd_1186_; lean_object* v___x_1187_; uint8_t v___x_1188_; 
v_fst_1185_ = lean_ctor_get(v_val_1181_, 0);
lean_inc(v_fst_1185_);
v_snd_1186_ = lean_ctor_get(v_val_1181_, 1);
lean_inc(v_snd_1186_);
lean_dec(v_val_1181_);
v___x_1187_ = lean_unsigned_to_nat(1u);
v___x_1188_ = lean_nat_dec_eq(v_snd_1186_, v___x_1187_);
lean_dec(v_snd_1186_);
if (v___x_1188_ == 0)
{
lean_dec(v_fst_1185_);
lean_del_object(v___x_1183_);
goto v___jp_1177_;
}
else
{
lean_object* v___x_1190_; 
if (v_isShared_1184_ == 0)
{
lean_ctor_set(v___x_1183_, 0, v_fst_1185_);
v___x_1190_ = v___x_1183_;
goto v_reusejp_1189_;
}
else
{
lean_object* v_reuseFailAlloc_1192_; 
v_reuseFailAlloc_1192_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1192_, 0, v_fst_1185_);
v___x_1190_ = v_reuseFailAlloc_1192_;
goto v_reusejp_1189_;
}
v_reusejp_1189_:
{
lean_object* v___x_1191_; 
v___x_1191_ = lean_apply_2(v_toPure_1175_, lean_box(0), v___x_1190_);
return v___x_1191_;
}
}
}
}
else
{
lean_dec(v_charInst_x3f_1180_);
goto v___jp_1177_;
}
v___jp_1177_:
{
lean_object* v___x_1178_; lean_object* v___x_1179_; 
v___x_1178_ = lean_box(0);
v___x_1179_ = lean_apply_2(v_toPure_1175_, lean_box(0), v___x_1178_);
return v___x_1179_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_charOneInst_x3f___redArg(lean_object* v_inst_1194_, lean_object* v_inst_1195_){
_start:
{
lean_object* v_toApplicative_1196_; lean_object* v_toBind_1197_; lean_object* v_getRing_1198_; lean_object* v_toPure_1199_; lean_object* v___f_1200_; lean_object* v___x_1201_; 
v_toApplicative_1196_ = lean_ctor_get(v_inst_1194_, 0);
lean_inc_ref(v_toApplicative_1196_);
v_toBind_1197_ = lean_ctor_get(v_inst_1194_, 1);
lean_inc(v_toBind_1197_);
lean_dec_ref(v_inst_1194_);
v_getRing_1198_ = lean_ctor_get(v_inst_1195_, 0);
lean_inc(v_getRing_1198_);
lean_dec_ref(v_inst_1195_);
v_toPure_1199_ = lean_ctor_get(v_toApplicative_1196_, 1);
lean_inc(v_toPure_1199_);
lean_dec_ref(v_toApplicative_1196_);
v___f_1200_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_charOneInst_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1200_, 0, v_toPure_1199_);
v___x_1201_ = lean_apply_4(v_toBind_1197_, lean_box(0), lean_box(0), v_getRing_1198_, v___f_1200_);
return v___x_1201_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_charOneInst_x3f(lean_object* v_m_1202_, lean_object* v_inst_1203_, lean_object* v_inst_1204_){
_start:
{
lean_object* v___x_1205_; 
v___x_1205_ = l_Lean_Meta_Grind_Arith_CommRing_charOneInst_x3f___redArg(v_inst_1203_, v_inst_1204_);
return v___x_1205_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisorsInst_x3f(lean_object* v_a_1206_, lean_object* v_a_1207_, lean_object* v_a_1208_, lean_object* v_a_1209_, lean_object* v_a_1210_, lean_object* v_a_1211_, lean_object* v_a_1212_, lean_object* v_a_1213_, lean_object* v_a_1214_, lean_object* v_a_1215_, lean_object* v_a_1216_){
_start:
{
lean_object* v___x_1218_; 
v___x_1218_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_1206_, v_a_1207_, v_a_1208_, v_a_1209_, v_a_1210_, v_a_1211_, v_a_1212_, v_a_1213_, v_a_1214_, v_a_1215_, v_a_1216_);
if (lean_obj_tag(v___x_1218_) == 0)
{
lean_object* v_a_1219_; lean_object* v___x_1221_; uint8_t v_isShared_1222_; uint8_t v_isSharedCheck_1227_; 
v_a_1219_ = lean_ctor_get(v___x_1218_, 0);
v_isSharedCheck_1227_ = !lean_is_exclusive(v___x_1218_);
if (v_isSharedCheck_1227_ == 0)
{
v___x_1221_ = v___x_1218_;
v_isShared_1222_ = v_isSharedCheck_1227_;
goto v_resetjp_1220_;
}
else
{
lean_inc(v_a_1219_);
lean_dec(v___x_1218_);
v___x_1221_ = lean_box(0);
v_isShared_1222_ = v_isSharedCheck_1227_;
goto v_resetjp_1220_;
}
v_resetjp_1220_:
{
lean_object* v_noZeroDivInst_x3f_1223_; lean_object* v___x_1225_; 
v_noZeroDivInst_x3f_1223_ = lean_ctor_get(v_a_1219_, 7);
lean_inc(v_noZeroDivInst_x3f_1223_);
lean_dec(v_a_1219_);
if (v_isShared_1222_ == 0)
{
lean_ctor_set(v___x_1221_, 0, v_noZeroDivInst_x3f_1223_);
v___x_1225_ = v___x_1221_;
goto v_reusejp_1224_;
}
else
{
lean_object* v_reuseFailAlloc_1226_; 
v_reuseFailAlloc_1226_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1226_, 0, v_noZeroDivInst_x3f_1223_);
v___x_1225_ = v_reuseFailAlloc_1226_;
goto v_reusejp_1224_;
}
v_reusejp_1224_:
{
return v___x_1225_;
}
}
}
else
{
lean_object* v_a_1228_; lean_object* v___x_1230_; uint8_t v_isShared_1231_; uint8_t v_isSharedCheck_1235_; 
v_a_1228_ = lean_ctor_get(v___x_1218_, 0);
v_isSharedCheck_1235_ = !lean_is_exclusive(v___x_1218_);
if (v_isSharedCheck_1235_ == 0)
{
v___x_1230_ = v___x_1218_;
v_isShared_1231_ = v_isSharedCheck_1235_;
goto v_resetjp_1229_;
}
else
{
lean_inc(v_a_1228_);
lean_dec(v___x_1218_);
v___x_1230_ = lean_box(0);
v_isShared_1231_ = v_isSharedCheck_1235_;
goto v_resetjp_1229_;
}
v_resetjp_1229_:
{
lean_object* v___x_1233_; 
if (v_isShared_1231_ == 0)
{
v___x_1233_ = v___x_1230_;
goto v_reusejp_1232_;
}
else
{
lean_object* v_reuseFailAlloc_1234_; 
v_reuseFailAlloc_1234_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1234_, 0, v_a_1228_);
v___x_1233_ = v_reuseFailAlloc_1234_;
goto v_reusejp_1232_;
}
v_reusejp_1232_:
{
return v___x_1233_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisorsInst_x3f___boxed(lean_object* v_a_1236_, lean_object* v_a_1237_, lean_object* v_a_1238_, lean_object* v_a_1239_, lean_object* v_a_1240_, lean_object* v_a_1241_, lean_object* v_a_1242_, lean_object* v_a_1243_, lean_object* v_a_1244_, lean_object* v_a_1245_, lean_object* v_a_1246_, lean_object* v_a_1247_){
_start:
{
lean_object* v_res_1248_; 
v_res_1248_ = l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisorsInst_x3f(v_a_1236_, v_a_1237_, v_a_1238_, v_a_1239_, v_a_1240_, v_a_1241_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_, v_a_1246_);
lean_dec(v_a_1246_);
lean_dec_ref(v_a_1245_);
lean_dec(v_a_1244_);
lean_dec_ref(v_a_1243_);
lean_dec(v_a_1242_);
lean_dec_ref(v_a_1241_);
lean_dec(v_a_1240_);
lean_dec_ref(v_a_1239_);
lean_dec(v_a_1238_);
lean_dec(v_a_1237_);
lean_dec_ref(v_a_1236_);
return v_res_1248_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisors(lean_object* v_a_1249_, lean_object* v_a_1250_, lean_object* v_a_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_, lean_object* v_a_1254_, lean_object* v_a_1255_, lean_object* v_a_1256_, lean_object* v_a_1257_, lean_object* v_a_1258_, lean_object* v_a_1259_){
_start:
{
lean_object* v___x_1261_; 
v___x_1261_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_1249_, v_a_1250_, v_a_1251_, v_a_1252_, v_a_1253_, v_a_1254_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_, v_a_1259_);
if (lean_obj_tag(v___x_1261_) == 0)
{
lean_object* v_a_1262_; lean_object* v___x_1264_; uint8_t v_isShared_1265_; uint8_t v_isSharedCheck_1277_; 
v_a_1262_ = lean_ctor_get(v___x_1261_, 0);
v_isSharedCheck_1277_ = !lean_is_exclusive(v___x_1261_);
if (v_isSharedCheck_1277_ == 0)
{
v___x_1264_ = v___x_1261_;
v_isShared_1265_ = v_isSharedCheck_1277_;
goto v_resetjp_1263_;
}
else
{
lean_inc(v_a_1262_);
lean_dec(v___x_1261_);
v___x_1264_ = lean_box(0);
v_isShared_1265_ = v_isSharedCheck_1277_;
goto v_resetjp_1263_;
}
v_resetjp_1263_:
{
lean_object* v_noZeroDivInst_x3f_1266_; 
v_noZeroDivInst_x3f_1266_ = lean_ctor_get(v_a_1262_, 7);
lean_inc(v_noZeroDivInst_x3f_1266_);
lean_dec(v_a_1262_);
if (lean_obj_tag(v_noZeroDivInst_x3f_1266_) == 0)
{
uint8_t v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1270_; 
v___x_1267_ = 0;
v___x_1268_ = lean_box(v___x_1267_);
if (v_isShared_1265_ == 0)
{
lean_ctor_set(v___x_1264_, 0, v___x_1268_);
v___x_1270_ = v___x_1264_;
goto v_reusejp_1269_;
}
else
{
lean_object* v_reuseFailAlloc_1271_; 
v_reuseFailAlloc_1271_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1271_, 0, v___x_1268_);
v___x_1270_ = v_reuseFailAlloc_1271_;
goto v_reusejp_1269_;
}
v_reusejp_1269_:
{
return v___x_1270_;
}
}
else
{
uint8_t v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1275_; 
lean_dec_ref_known(v_noZeroDivInst_x3f_1266_, 1);
v___x_1272_ = 1;
v___x_1273_ = lean_box(v___x_1272_);
if (v_isShared_1265_ == 0)
{
lean_ctor_set(v___x_1264_, 0, v___x_1273_);
v___x_1275_ = v___x_1264_;
goto v_reusejp_1274_;
}
else
{
lean_object* v_reuseFailAlloc_1276_; 
v_reuseFailAlloc_1276_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1276_, 0, v___x_1273_);
v___x_1275_ = v_reuseFailAlloc_1276_;
goto v_reusejp_1274_;
}
v_reusejp_1274_:
{
return v___x_1275_;
}
}
}
}
else
{
lean_object* v_a_1278_; lean_object* v___x_1280_; uint8_t v_isShared_1281_; uint8_t v_isSharedCheck_1285_; 
v_a_1278_ = lean_ctor_get(v___x_1261_, 0);
v_isSharedCheck_1285_ = !lean_is_exclusive(v___x_1261_);
if (v_isSharedCheck_1285_ == 0)
{
v___x_1280_ = v___x_1261_;
v_isShared_1281_ = v_isSharedCheck_1285_;
goto v_resetjp_1279_;
}
else
{
lean_inc(v_a_1278_);
lean_dec(v___x_1261_);
v___x_1280_ = lean_box(0);
v_isShared_1281_ = v_isSharedCheck_1285_;
goto v_resetjp_1279_;
}
v_resetjp_1279_:
{
lean_object* v___x_1283_; 
if (v_isShared_1281_ == 0)
{
v___x_1283_ = v___x_1280_;
goto v_reusejp_1282_;
}
else
{
lean_object* v_reuseFailAlloc_1284_; 
v_reuseFailAlloc_1284_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1284_, 0, v_a_1278_);
v___x_1283_ = v_reuseFailAlloc_1284_;
goto v_reusejp_1282_;
}
v_reusejp_1282_:
{
return v___x_1283_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisors___boxed(lean_object* v_a_1286_, lean_object* v_a_1287_, lean_object* v_a_1288_, lean_object* v_a_1289_, lean_object* v_a_1290_, lean_object* v_a_1291_, lean_object* v_a_1292_, lean_object* v_a_1293_, lean_object* v_a_1294_, lean_object* v_a_1295_, lean_object* v_a_1296_, lean_object* v_a_1297_){
_start:
{
lean_object* v_res_1298_; 
v_res_1298_ = l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisors(v_a_1286_, v_a_1287_, v_a_1288_, v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_, v_a_1294_, v_a_1295_, v_a_1296_);
lean_dec(v_a_1296_);
lean_dec_ref(v_a_1295_);
lean_dec(v_a_1294_);
lean_dec_ref(v_a_1293_);
lean_dec(v_a_1292_);
lean_dec_ref(v_a_1291_);
lean_dec(v_a_1290_);
lean_dec_ref(v_a_1289_);
lean_dec(v_a_1288_);
lean_dec(v_a_1287_);
lean_dec_ref(v_a_1286_);
return v_res_1298_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_hasChar(lean_object* v_a_1299_, lean_object* v_a_1300_, lean_object* v_a_1301_, lean_object* v_a_1302_, lean_object* v_a_1303_, lean_object* v_a_1304_, lean_object* v_a_1305_, lean_object* v_a_1306_, lean_object* v_a_1307_, lean_object* v_a_1308_, lean_object* v_a_1309_){
_start:
{
lean_object* v___x_1311_; 
v___x_1311_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_1299_, v_a_1300_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_, v_a_1307_, v_a_1308_, v_a_1309_);
if (lean_obj_tag(v___x_1311_) == 0)
{
lean_object* v_a_1312_; lean_object* v___x_1314_; uint8_t v_isShared_1315_; uint8_t v_isSharedCheck_1328_; 
v_a_1312_ = lean_ctor_get(v___x_1311_, 0);
v_isSharedCheck_1328_ = !lean_is_exclusive(v___x_1311_);
if (v_isSharedCheck_1328_ == 0)
{
v___x_1314_ = v___x_1311_;
v_isShared_1315_ = v_isSharedCheck_1328_;
goto v_resetjp_1313_;
}
else
{
lean_inc(v_a_1312_);
lean_dec(v___x_1311_);
v___x_1314_ = lean_box(0);
v_isShared_1315_ = v_isSharedCheck_1328_;
goto v_resetjp_1313_;
}
v_resetjp_1313_:
{
lean_object* v_toRing_1316_; lean_object* v_charInst_x3f_1317_; 
v_toRing_1316_ = lean_ctor_get(v_a_1312_, 0);
lean_inc_ref(v_toRing_1316_);
lean_dec(v_a_1312_);
v_charInst_x3f_1317_ = lean_ctor_get(v_toRing_1316_, 5);
lean_inc(v_charInst_x3f_1317_);
lean_dec_ref(v_toRing_1316_);
if (lean_obj_tag(v_charInst_x3f_1317_) == 0)
{
uint8_t v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1321_; 
v___x_1318_ = 0;
v___x_1319_ = lean_box(v___x_1318_);
if (v_isShared_1315_ == 0)
{
lean_ctor_set(v___x_1314_, 0, v___x_1319_);
v___x_1321_ = v___x_1314_;
goto v_reusejp_1320_;
}
else
{
lean_object* v_reuseFailAlloc_1322_; 
v_reuseFailAlloc_1322_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1322_, 0, v___x_1319_);
v___x_1321_ = v_reuseFailAlloc_1322_;
goto v_reusejp_1320_;
}
v_reusejp_1320_:
{
return v___x_1321_;
}
}
else
{
uint8_t v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1326_; 
lean_dec_ref_known(v_charInst_x3f_1317_, 1);
v___x_1323_ = 1;
v___x_1324_ = lean_box(v___x_1323_);
if (v_isShared_1315_ == 0)
{
lean_ctor_set(v___x_1314_, 0, v___x_1324_);
v___x_1326_ = v___x_1314_;
goto v_reusejp_1325_;
}
else
{
lean_object* v_reuseFailAlloc_1327_; 
v_reuseFailAlloc_1327_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1327_, 0, v___x_1324_);
v___x_1326_ = v_reuseFailAlloc_1327_;
goto v_reusejp_1325_;
}
v_reusejp_1325_:
{
return v___x_1326_;
}
}
}
}
else
{
lean_object* v_a_1329_; lean_object* v___x_1331_; uint8_t v_isShared_1332_; uint8_t v_isSharedCheck_1336_; 
v_a_1329_ = lean_ctor_get(v___x_1311_, 0);
v_isSharedCheck_1336_ = !lean_is_exclusive(v___x_1311_);
if (v_isSharedCheck_1336_ == 0)
{
v___x_1331_ = v___x_1311_;
v_isShared_1332_ = v_isSharedCheck_1336_;
goto v_resetjp_1330_;
}
else
{
lean_inc(v_a_1329_);
lean_dec(v___x_1311_);
v___x_1331_ = lean_box(0);
v_isShared_1332_ = v_isSharedCheck_1336_;
goto v_resetjp_1330_;
}
v_resetjp_1330_:
{
lean_object* v___x_1334_; 
if (v_isShared_1332_ == 0)
{
v___x_1334_ = v___x_1331_;
goto v_reusejp_1333_;
}
else
{
lean_object* v_reuseFailAlloc_1335_; 
v_reuseFailAlloc_1335_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1335_, 0, v_a_1329_);
v___x_1334_ = v_reuseFailAlloc_1335_;
goto v_reusejp_1333_;
}
v_reusejp_1333_:
{
return v___x_1334_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_hasChar___boxed(lean_object* v_a_1337_, lean_object* v_a_1338_, lean_object* v_a_1339_, lean_object* v_a_1340_, lean_object* v_a_1341_, lean_object* v_a_1342_, lean_object* v_a_1343_, lean_object* v_a_1344_, lean_object* v_a_1345_, lean_object* v_a_1346_, lean_object* v_a_1347_, lean_object* v_a_1348_){
_start:
{
lean_object* v_res_1349_; 
v_res_1349_ = l_Lean_Meta_Grind_Arith_CommRing_hasChar(v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v_a_1341_, v_a_1342_, v_a_1343_, v_a_1344_, v_a_1345_, v_a_1346_, v_a_1347_);
lean_dec(v_a_1347_);
lean_dec_ref(v_a_1346_);
lean_dec(v_a_1345_);
lean_dec_ref(v_a_1344_);
lean_dec(v_a_1343_);
lean_dec_ref(v_a_1342_);
lean_dec(v_a_1341_);
lean_dec_ref(v_a_1340_);
lean_dec(v_a_1339_);
lean_dec(v_a_1338_);
lean_dec_ref(v_a_1337_);
return v_res_1349_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__1(void){
_start:
{
lean_object* v___x_1351_; lean_object* v___x_1352_; 
v___x_1351_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__0));
v___x_1352_ = l_Lean_stringToMessageData(v___x_1351_);
return v___x_1352_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getCharInst(lean_object* v_a_1353_, lean_object* v_a_1354_, lean_object* v_a_1355_, lean_object* v_a_1356_, lean_object* v_a_1357_, lean_object* v_a_1358_, lean_object* v_a_1359_, lean_object* v_a_1360_, lean_object* v_a_1361_, lean_object* v_a_1362_, lean_object* v_a_1363_){
_start:
{
lean_object* v___x_1365_; 
v___x_1365_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_, v_a_1359_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_);
if (lean_obj_tag(v___x_1365_) == 0)
{
lean_object* v_a_1366_; lean_object* v___x_1368_; uint8_t v_isShared_1369_; uint8_t v_isSharedCheck_1378_; 
v_a_1366_ = lean_ctor_get(v___x_1365_, 0);
v_isSharedCheck_1378_ = !lean_is_exclusive(v___x_1365_);
if (v_isSharedCheck_1378_ == 0)
{
v___x_1368_ = v___x_1365_;
v_isShared_1369_ = v_isSharedCheck_1378_;
goto v_resetjp_1367_;
}
else
{
lean_inc(v_a_1366_);
lean_dec(v___x_1365_);
v___x_1368_ = lean_box(0);
v_isShared_1369_ = v_isSharedCheck_1378_;
goto v_resetjp_1367_;
}
v_resetjp_1367_:
{
lean_object* v_toRing_1370_; lean_object* v_charInst_x3f_1371_; 
v_toRing_1370_ = lean_ctor_get(v_a_1366_, 0);
lean_inc_ref(v_toRing_1370_);
lean_dec(v_a_1366_);
v_charInst_x3f_1371_ = lean_ctor_get(v_toRing_1370_, 5);
lean_inc(v_charInst_x3f_1371_);
lean_dec_ref(v_toRing_1370_);
if (lean_obj_tag(v_charInst_x3f_1371_) == 1)
{
lean_object* v_val_1372_; lean_object* v___x_1374_; 
v_val_1372_ = lean_ctor_get(v_charInst_x3f_1371_, 0);
lean_inc(v_val_1372_);
lean_dec_ref_known(v_charInst_x3f_1371_, 1);
if (v_isShared_1369_ == 0)
{
lean_ctor_set(v___x_1368_, 0, v_val_1372_);
v___x_1374_ = v___x_1368_;
goto v_reusejp_1373_;
}
else
{
lean_object* v_reuseFailAlloc_1375_; 
v_reuseFailAlloc_1375_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1375_, 0, v_val_1372_);
v___x_1374_ = v_reuseFailAlloc_1375_;
goto v_reusejp_1373_;
}
v_reusejp_1373_:
{
return v___x_1374_;
}
}
else
{
lean_object* v___x_1376_; lean_object* v___x_1377_; 
lean_dec(v_charInst_x3f_1371_);
lean_del_object(v___x_1368_);
v___x_1376_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__1);
v___x_1377_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0___redArg(v___x_1376_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_);
return v___x_1377_;
}
}
}
else
{
lean_object* v_a_1379_; lean_object* v___x_1381_; uint8_t v_isShared_1382_; uint8_t v_isSharedCheck_1386_; 
v_a_1379_ = lean_ctor_get(v___x_1365_, 0);
v_isSharedCheck_1386_ = !lean_is_exclusive(v___x_1365_);
if (v_isSharedCheck_1386_ == 0)
{
v___x_1381_ = v___x_1365_;
v_isShared_1382_ = v_isSharedCheck_1386_;
goto v_resetjp_1380_;
}
else
{
lean_inc(v_a_1379_);
lean_dec(v___x_1365_);
v___x_1381_ = lean_box(0);
v_isShared_1382_ = v_isSharedCheck_1386_;
goto v_resetjp_1380_;
}
v_resetjp_1380_:
{
lean_object* v___x_1384_; 
if (v_isShared_1382_ == 0)
{
v___x_1384_ = v___x_1381_;
goto v_reusejp_1383_;
}
else
{
lean_object* v_reuseFailAlloc_1385_; 
v_reuseFailAlloc_1385_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1385_, 0, v_a_1379_);
v___x_1384_ = v_reuseFailAlloc_1385_;
goto v_reusejp_1383_;
}
v_reusejp_1383_:
{
return v___x_1384_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getCharInst___boxed(lean_object* v_a_1387_, lean_object* v_a_1388_, lean_object* v_a_1389_, lean_object* v_a_1390_, lean_object* v_a_1391_, lean_object* v_a_1392_, lean_object* v_a_1393_, lean_object* v_a_1394_, lean_object* v_a_1395_, lean_object* v_a_1396_, lean_object* v_a_1397_, lean_object* v_a_1398_){
_start:
{
lean_object* v_res_1399_; 
v_res_1399_ = l_Lean_Meta_Grind_Arith_CommRing_getCharInst(v_a_1387_, v_a_1388_, v_a_1389_, v_a_1390_, v_a_1391_, v_a_1392_, v_a_1393_, v_a_1394_, v_a_1395_, v_a_1396_, v_a_1397_);
lean_dec(v_a_1397_);
lean_dec_ref(v_a_1396_);
lean_dec(v_a_1395_);
lean_dec_ref(v_a_1394_);
lean_dec(v_a_1393_);
lean_dec_ref(v_a_1392_);
lean_dec(v_a_1391_);
lean_dec_ref(v_a_1390_);
lean_dec(v_a_1389_);
lean_dec(v_a_1388_);
lean_dec_ref(v_a_1387_);
return v_res_1399_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isField(lean_object* v_a_1400_, lean_object* v_a_1401_, lean_object* v_a_1402_, lean_object* v_a_1403_, lean_object* v_a_1404_, lean_object* v_a_1405_, lean_object* v_a_1406_, lean_object* v_a_1407_, lean_object* v_a_1408_, lean_object* v_a_1409_, lean_object* v_a_1410_){
_start:
{
lean_object* v___x_1412_; 
v___x_1412_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_1400_, v_a_1401_, v_a_1402_, v_a_1403_, v_a_1404_, v_a_1405_, v_a_1406_, v_a_1407_, v_a_1408_, v_a_1409_, v_a_1410_);
if (lean_obj_tag(v___x_1412_) == 0)
{
lean_object* v_a_1413_; lean_object* v___x_1415_; uint8_t v_isShared_1416_; uint8_t v_isSharedCheck_1428_; 
v_a_1413_ = lean_ctor_get(v___x_1412_, 0);
v_isSharedCheck_1428_ = !lean_is_exclusive(v___x_1412_);
if (v_isSharedCheck_1428_ == 0)
{
v___x_1415_ = v___x_1412_;
v_isShared_1416_ = v_isSharedCheck_1428_;
goto v_resetjp_1414_;
}
else
{
lean_inc(v_a_1413_);
lean_dec(v___x_1412_);
v___x_1415_ = lean_box(0);
v_isShared_1416_ = v_isSharedCheck_1428_;
goto v_resetjp_1414_;
}
v_resetjp_1414_:
{
lean_object* v_fieldInst_x3f_1417_; 
v_fieldInst_x3f_1417_ = lean_ctor_get(v_a_1413_, 8);
lean_inc(v_fieldInst_x3f_1417_);
lean_dec(v_a_1413_);
if (lean_obj_tag(v_fieldInst_x3f_1417_) == 0)
{
uint8_t v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1421_; 
v___x_1418_ = 0;
v___x_1419_ = lean_box(v___x_1418_);
if (v_isShared_1416_ == 0)
{
lean_ctor_set(v___x_1415_, 0, v___x_1419_);
v___x_1421_ = v___x_1415_;
goto v_reusejp_1420_;
}
else
{
lean_object* v_reuseFailAlloc_1422_; 
v_reuseFailAlloc_1422_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1422_, 0, v___x_1419_);
v___x_1421_ = v_reuseFailAlloc_1422_;
goto v_reusejp_1420_;
}
v_reusejp_1420_:
{
return v___x_1421_;
}
}
else
{
uint8_t v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1426_; 
lean_dec_ref_known(v_fieldInst_x3f_1417_, 1);
v___x_1423_ = 1;
v___x_1424_ = lean_box(v___x_1423_);
if (v_isShared_1416_ == 0)
{
lean_ctor_set(v___x_1415_, 0, v___x_1424_);
v___x_1426_ = v___x_1415_;
goto v_reusejp_1425_;
}
else
{
lean_object* v_reuseFailAlloc_1427_; 
v_reuseFailAlloc_1427_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1427_, 0, v___x_1424_);
v___x_1426_ = v_reuseFailAlloc_1427_;
goto v_reusejp_1425_;
}
v_reusejp_1425_:
{
return v___x_1426_;
}
}
}
}
else
{
lean_object* v_a_1429_; lean_object* v___x_1431_; uint8_t v_isShared_1432_; uint8_t v_isSharedCheck_1436_; 
v_a_1429_ = lean_ctor_get(v___x_1412_, 0);
v_isSharedCheck_1436_ = !lean_is_exclusive(v___x_1412_);
if (v_isSharedCheck_1436_ == 0)
{
v___x_1431_ = v___x_1412_;
v_isShared_1432_ = v_isSharedCheck_1436_;
goto v_resetjp_1430_;
}
else
{
lean_inc(v_a_1429_);
lean_dec(v___x_1412_);
v___x_1431_ = lean_box(0);
v_isShared_1432_ = v_isSharedCheck_1436_;
goto v_resetjp_1430_;
}
v_resetjp_1430_:
{
lean_object* v___x_1434_; 
if (v_isShared_1432_ == 0)
{
v___x_1434_ = v___x_1431_;
goto v_reusejp_1433_;
}
else
{
lean_object* v_reuseFailAlloc_1435_; 
v_reuseFailAlloc_1435_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1435_, 0, v_a_1429_);
v___x_1434_ = v_reuseFailAlloc_1435_;
goto v_reusejp_1433_;
}
v_reusejp_1433_:
{
return v___x_1434_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isField___boxed(lean_object* v_a_1437_, lean_object* v_a_1438_, lean_object* v_a_1439_, lean_object* v_a_1440_, lean_object* v_a_1441_, lean_object* v_a_1442_, lean_object* v_a_1443_, lean_object* v_a_1444_, lean_object* v_a_1445_, lean_object* v_a_1446_, lean_object* v_a_1447_, lean_object* v_a_1448_){
_start:
{
lean_object* v_res_1449_; 
v_res_1449_ = l_Lean_Meta_Grind_Arith_CommRing_isField(v_a_1437_, v_a_1438_, v_a_1439_, v_a_1440_, v_a_1441_, v_a_1442_, v_a_1443_, v_a_1444_, v_a_1445_, v_a_1446_, v_a_1447_);
lean_dec(v_a_1447_);
lean_dec_ref(v_a_1446_);
lean_dec(v_a_1445_);
lean_dec_ref(v_a_1444_);
lean_dec(v_a_1443_);
lean_dec_ref(v_a_1442_);
lean_dec(v_a_1441_);
lean_dec_ref(v_a_1440_);
lean_dec(v_a_1439_);
lean_dec(v_a_1438_);
lean_dec_ref(v_a_1437_);
return v_res_1449_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty___redArg(lean_object* v_a_1450_, lean_object* v_a_1451_, lean_object* v_a_1452_){
_start:
{
lean_object* v___x_1454_; 
v___x_1454_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v_a_1450_, v_a_1451_, v_a_1452_);
if (lean_obj_tag(v___x_1454_) == 0)
{
lean_object* v_a_1455_; lean_object* v___x_1457_; uint8_t v_isShared_1458_; uint8_t v_isSharedCheck_1470_; 
v_a_1455_ = lean_ctor_get(v___x_1454_, 0);
v_isSharedCheck_1470_ = !lean_is_exclusive(v___x_1454_);
if (v_isSharedCheck_1470_ == 0)
{
v___x_1457_ = v___x_1454_;
v_isShared_1458_ = v_isSharedCheck_1470_;
goto v_resetjp_1456_;
}
else
{
lean_inc(v_a_1455_);
lean_dec(v___x_1454_);
v___x_1457_ = lean_box(0);
v_isShared_1458_ = v_isSharedCheck_1470_;
goto v_resetjp_1456_;
}
v_resetjp_1456_:
{
lean_object* v_queue_1459_; 
v_queue_1459_ = lean_ctor_get(v_a_1455_, 4);
lean_inc(v_queue_1459_);
lean_dec(v_a_1455_);
if (lean_obj_tag(v_queue_1459_) == 0)
{
uint8_t v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1463_; 
lean_dec_ref_known(v_queue_1459_, 5);
v___x_1460_ = 0;
v___x_1461_ = lean_box(v___x_1460_);
if (v_isShared_1458_ == 0)
{
lean_ctor_set(v___x_1457_, 0, v___x_1461_);
v___x_1463_ = v___x_1457_;
goto v_reusejp_1462_;
}
else
{
lean_object* v_reuseFailAlloc_1464_; 
v_reuseFailAlloc_1464_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1464_, 0, v___x_1461_);
v___x_1463_ = v_reuseFailAlloc_1464_;
goto v_reusejp_1462_;
}
v_reusejp_1462_:
{
return v___x_1463_;
}
}
else
{
uint8_t v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1468_; 
v___x_1465_ = 1;
v___x_1466_ = lean_box(v___x_1465_);
if (v_isShared_1458_ == 0)
{
lean_ctor_set(v___x_1457_, 0, v___x_1466_);
v___x_1468_ = v___x_1457_;
goto v_reusejp_1467_;
}
else
{
lean_object* v_reuseFailAlloc_1469_; 
v_reuseFailAlloc_1469_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1469_, 0, v___x_1466_);
v___x_1468_ = v_reuseFailAlloc_1469_;
goto v_reusejp_1467_;
}
v_reusejp_1467_:
{
return v___x_1468_;
}
}
}
}
else
{
lean_object* v_a_1471_; lean_object* v___x_1473_; uint8_t v_isShared_1474_; uint8_t v_isSharedCheck_1478_; 
v_a_1471_ = lean_ctor_get(v___x_1454_, 0);
v_isSharedCheck_1478_ = !lean_is_exclusive(v___x_1454_);
if (v_isSharedCheck_1478_ == 0)
{
v___x_1473_ = v___x_1454_;
v_isShared_1474_ = v_isSharedCheck_1478_;
goto v_resetjp_1472_;
}
else
{
lean_inc(v_a_1471_);
lean_dec(v___x_1454_);
v___x_1473_ = lean_box(0);
v_isShared_1474_ = v_isSharedCheck_1478_;
goto v_resetjp_1472_;
}
v_resetjp_1472_:
{
lean_object* v___x_1476_; 
if (v_isShared_1474_ == 0)
{
v___x_1476_ = v___x_1473_;
goto v_reusejp_1475_;
}
else
{
lean_object* v_reuseFailAlloc_1477_; 
v_reuseFailAlloc_1477_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1477_, 0, v_a_1471_);
v___x_1476_ = v_reuseFailAlloc_1477_;
goto v_reusejp_1475_;
}
v_reusejp_1475_:
{
return v___x_1476_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty___redArg___boxed(lean_object* v_a_1479_, lean_object* v_a_1480_, lean_object* v_a_1481_, lean_object* v_a_1482_){
_start:
{
lean_object* v_res_1483_; 
v_res_1483_ = l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty___redArg(v_a_1479_, v_a_1480_, v_a_1481_);
lean_dec_ref(v_a_1481_);
lean_dec(v_a_1480_);
lean_dec_ref(v_a_1479_);
return v_res_1483_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty(lean_object* v_a_1484_, lean_object* v_a_1485_, lean_object* v_a_1486_, lean_object* v_a_1487_, lean_object* v_a_1488_, lean_object* v_a_1489_, lean_object* v_a_1490_, lean_object* v_a_1491_, lean_object* v_a_1492_, lean_object* v_a_1493_, lean_object* v_a_1494_){
_start:
{
lean_object* v___x_1496_; 
v___x_1496_ = l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty___redArg(v_a_1484_, v_a_1485_, v_a_1493_);
return v___x_1496_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty___boxed(lean_object* v_a_1497_, lean_object* v_a_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_, lean_object* v_a_1501_, lean_object* v_a_1502_, lean_object* v_a_1503_, lean_object* v_a_1504_, lean_object* v_a_1505_, lean_object* v_a_1506_, lean_object* v_a_1507_, lean_object* v_a_1508_){
_start:
{
lean_object* v_res_1509_; 
v_res_1509_ = l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty(v_a_1497_, v_a_1498_, v_a_1499_, v_a_1500_, v_a_1501_, v_a_1502_, v_a_1503_, v_a_1504_, v_a_1505_, v_a_1506_, v_a_1507_);
lean_dec(v_a_1507_);
lean_dec_ref(v_a_1506_);
lean_dec(v_a_1505_);
lean_dec_ref(v_a_1504_);
lean_dec(v_a_1503_);
lean_dec_ref(v_a_1502_);
lean_dec(v_a_1501_);
lean_dec_ref(v_a_1500_);
lean_dec(v_a_1499_);
lean_dec(v_a_1498_);
lean_dec_ref(v_a_1497_);
return v_res_1509_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg(lean_object* v_k_1510_, lean_object* v_t_1511_){
_start:
{
if (lean_obj_tag(v_t_1511_) == 0)
{
lean_object* v_k_1512_; lean_object* v_v_1513_; lean_object* v_l_1514_; lean_object* v_r_1515_; lean_object* v___x_1517_; uint8_t v_isShared_1518_; uint8_t v_isSharedCheck_2169_; 
v_k_1512_ = lean_ctor_get(v_t_1511_, 1);
v_v_1513_ = lean_ctor_get(v_t_1511_, 2);
v_l_1514_ = lean_ctor_get(v_t_1511_, 3);
v_r_1515_ = lean_ctor_get(v_t_1511_, 4);
v_isSharedCheck_2169_ = !lean_is_exclusive(v_t_1511_);
if (v_isSharedCheck_2169_ == 0)
{
lean_object* v_unused_2170_; 
v_unused_2170_ = lean_ctor_get(v_t_1511_, 0);
lean_dec(v_unused_2170_);
v___x_1517_ = v_t_1511_;
v_isShared_1518_ = v_isSharedCheck_2169_;
goto v_resetjp_1516_;
}
else
{
lean_inc(v_r_1515_);
lean_inc(v_l_1514_);
lean_inc(v_v_1513_);
lean_inc(v_k_1512_);
lean_dec(v_t_1511_);
v___x_1517_ = lean_box(0);
v_isShared_1518_ = v_isSharedCheck_2169_;
goto v_resetjp_1516_;
}
v_resetjp_1516_:
{
uint8_t v___x_1519_; 
v___x_1519_ = l_Lean_Meta_Grind_Arith_CommRing_EqCnstr_compare(v_k_1510_, v_k_1512_);
switch(v___x_1519_)
{
case 0:
{
lean_object* v_impl_1520_; lean_object* v___x_1521_; 
v_impl_1520_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg(v_k_1510_, v_l_1514_);
v___x_1521_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_1520_) == 0)
{
if (lean_obj_tag(v_r_1515_) == 0)
{
lean_object* v_size_1522_; lean_object* v_size_1523_; lean_object* v_k_1524_; lean_object* v_v_1525_; lean_object* v_l_1526_; lean_object* v_r_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; uint8_t v___x_1530_; 
v_size_1522_ = lean_ctor_get(v_impl_1520_, 0);
v_size_1523_ = lean_ctor_get(v_r_1515_, 0);
v_k_1524_ = lean_ctor_get(v_r_1515_, 1);
v_v_1525_ = lean_ctor_get(v_r_1515_, 2);
v_l_1526_ = lean_ctor_get(v_r_1515_, 3);
lean_inc(v_l_1526_);
v_r_1527_ = lean_ctor_get(v_r_1515_, 4);
v___x_1528_ = lean_unsigned_to_nat(3u);
v___x_1529_ = lean_nat_mul(v___x_1528_, v_size_1522_);
v___x_1530_ = lean_nat_dec_lt(v___x_1529_, v_size_1523_);
lean_dec(v___x_1529_);
if (v___x_1530_ == 0)
{
lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1534_; 
lean_dec(v_l_1526_);
v___x_1531_ = lean_nat_add(v___x_1521_, v_size_1522_);
v___x_1532_ = lean_nat_add(v___x_1531_, v_size_1523_);
lean_dec(v___x_1531_);
if (v_isShared_1518_ == 0)
{
lean_ctor_set(v___x_1517_, 3, v_impl_1520_);
lean_ctor_set(v___x_1517_, 0, v___x_1532_);
v___x_1534_ = v___x_1517_;
goto v_reusejp_1533_;
}
else
{
lean_object* v_reuseFailAlloc_1535_; 
v_reuseFailAlloc_1535_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1535_, 0, v___x_1532_);
lean_ctor_set(v_reuseFailAlloc_1535_, 1, v_k_1512_);
lean_ctor_set(v_reuseFailAlloc_1535_, 2, v_v_1513_);
lean_ctor_set(v_reuseFailAlloc_1535_, 3, v_impl_1520_);
lean_ctor_set(v_reuseFailAlloc_1535_, 4, v_r_1515_);
v___x_1534_ = v_reuseFailAlloc_1535_;
goto v_reusejp_1533_;
}
v_reusejp_1533_:
{
return v___x_1534_;
}
}
else
{
lean_object* v___x_1537_; uint8_t v_isShared_1538_; uint8_t v_isSharedCheck_1599_; 
lean_inc(v_r_1527_);
lean_inc(v_v_1525_);
lean_inc(v_k_1524_);
lean_inc(v_size_1523_);
v_isSharedCheck_1599_ = !lean_is_exclusive(v_r_1515_);
if (v_isSharedCheck_1599_ == 0)
{
lean_object* v_unused_1600_; lean_object* v_unused_1601_; lean_object* v_unused_1602_; lean_object* v_unused_1603_; lean_object* v_unused_1604_; 
v_unused_1600_ = lean_ctor_get(v_r_1515_, 4);
lean_dec(v_unused_1600_);
v_unused_1601_ = lean_ctor_get(v_r_1515_, 3);
lean_dec(v_unused_1601_);
v_unused_1602_ = lean_ctor_get(v_r_1515_, 2);
lean_dec(v_unused_1602_);
v_unused_1603_ = lean_ctor_get(v_r_1515_, 1);
lean_dec(v_unused_1603_);
v_unused_1604_ = lean_ctor_get(v_r_1515_, 0);
lean_dec(v_unused_1604_);
v___x_1537_ = v_r_1515_;
v_isShared_1538_ = v_isSharedCheck_1599_;
goto v_resetjp_1536_;
}
else
{
lean_dec(v_r_1515_);
v___x_1537_ = lean_box(0);
v_isShared_1538_ = v_isSharedCheck_1599_;
goto v_resetjp_1536_;
}
v_resetjp_1536_:
{
lean_object* v_size_1539_; lean_object* v_k_1540_; lean_object* v_v_1541_; lean_object* v_l_1542_; lean_object* v_r_1543_; lean_object* v_size_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; uint8_t v___x_1547_; 
v_size_1539_ = lean_ctor_get(v_l_1526_, 0);
v_k_1540_ = lean_ctor_get(v_l_1526_, 1);
v_v_1541_ = lean_ctor_get(v_l_1526_, 2);
v_l_1542_ = lean_ctor_get(v_l_1526_, 3);
v_r_1543_ = lean_ctor_get(v_l_1526_, 4);
v_size_1544_ = lean_ctor_get(v_r_1527_, 0);
v___x_1545_ = lean_unsigned_to_nat(2u);
v___x_1546_ = lean_nat_mul(v___x_1545_, v_size_1544_);
v___x_1547_ = lean_nat_dec_lt(v_size_1539_, v___x_1546_);
lean_dec(v___x_1546_);
if (v___x_1547_ == 0)
{
lean_object* v___x_1549_; uint8_t v_isShared_1550_; uint8_t v_isSharedCheck_1575_; 
lean_inc(v_r_1543_);
lean_inc(v_l_1542_);
lean_inc(v_v_1541_);
lean_inc(v_k_1540_);
v_isSharedCheck_1575_ = !lean_is_exclusive(v_l_1526_);
if (v_isSharedCheck_1575_ == 0)
{
lean_object* v_unused_1576_; lean_object* v_unused_1577_; lean_object* v_unused_1578_; lean_object* v_unused_1579_; lean_object* v_unused_1580_; 
v_unused_1576_ = lean_ctor_get(v_l_1526_, 4);
lean_dec(v_unused_1576_);
v_unused_1577_ = lean_ctor_get(v_l_1526_, 3);
lean_dec(v_unused_1577_);
v_unused_1578_ = lean_ctor_get(v_l_1526_, 2);
lean_dec(v_unused_1578_);
v_unused_1579_ = lean_ctor_get(v_l_1526_, 1);
lean_dec(v_unused_1579_);
v_unused_1580_ = lean_ctor_get(v_l_1526_, 0);
lean_dec(v_unused_1580_);
v___x_1549_ = v_l_1526_;
v_isShared_1550_ = v_isSharedCheck_1575_;
goto v_resetjp_1548_;
}
else
{
lean_dec(v_l_1526_);
v___x_1549_ = lean_box(0);
v_isShared_1550_ = v_isSharedCheck_1575_;
goto v_resetjp_1548_;
}
v_resetjp_1548_:
{
lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___y_1554_; lean_object* v___y_1555_; lean_object* v___y_1556_; lean_object* v___y_1565_; 
v___x_1551_ = lean_nat_add(v___x_1521_, v_size_1522_);
v___x_1552_ = lean_nat_add(v___x_1551_, v_size_1523_);
lean_dec(v_size_1523_);
if (lean_obj_tag(v_l_1542_) == 0)
{
lean_object* v_size_1573_; 
v_size_1573_ = lean_ctor_get(v_l_1542_, 0);
lean_inc(v_size_1573_);
v___y_1565_ = v_size_1573_;
goto v___jp_1564_;
}
else
{
lean_object* v___x_1574_; 
v___x_1574_ = lean_unsigned_to_nat(0u);
v___y_1565_ = v___x_1574_;
goto v___jp_1564_;
}
v___jp_1553_:
{
lean_object* v___x_1557_; lean_object* v___x_1559_; 
v___x_1557_ = lean_nat_add(v___y_1554_, v___y_1556_);
lean_dec(v___y_1556_);
lean_dec(v___y_1554_);
if (v_isShared_1550_ == 0)
{
lean_ctor_set(v___x_1549_, 4, v_r_1527_);
lean_ctor_set(v___x_1549_, 3, v_r_1543_);
lean_ctor_set(v___x_1549_, 2, v_v_1525_);
lean_ctor_set(v___x_1549_, 1, v_k_1524_);
lean_ctor_set(v___x_1549_, 0, v___x_1557_);
v___x_1559_ = v___x_1549_;
goto v_reusejp_1558_;
}
else
{
lean_object* v_reuseFailAlloc_1563_; 
v_reuseFailAlloc_1563_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1563_, 0, v___x_1557_);
lean_ctor_set(v_reuseFailAlloc_1563_, 1, v_k_1524_);
lean_ctor_set(v_reuseFailAlloc_1563_, 2, v_v_1525_);
lean_ctor_set(v_reuseFailAlloc_1563_, 3, v_r_1543_);
lean_ctor_set(v_reuseFailAlloc_1563_, 4, v_r_1527_);
v___x_1559_ = v_reuseFailAlloc_1563_;
goto v_reusejp_1558_;
}
v_reusejp_1558_:
{
lean_object* v___x_1561_; 
if (v_isShared_1538_ == 0)
{
lean_ctor_set(v___x_1537_, 4, v___x_1559_);
lean_ctor_set(v___x_1537_, 3, v___y_1555_);
lean_ctor_set(v___x_1537_, 2, v_v_1541_);
lean_ctor_set(v___x_1537_, 1, v_k_1540_);
lean_ctor_set(v___x_1537_, 0, v___x_1552_);
v___x_1561_ = v___x_1537_;
goto v_reusejp_1560_;
}
else
{
lean_object* v_reuseFailAlloc_1562_; 
v_reuseFailAlloc_1562_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1562_, 0, v___x_1552_);
lean_ctor_set(v_reuseFailAlloc_1562_, 1, v_k_1540_);
lean_ctor_set(v_reuseFailAlloc_1562_, 2, v_v_1541_);
lean_ctor_set(v_reuseFailAlloc_1562_, 3, v___y_1555_);
lean_ctor_set(v_reuseFailAlloc_1562_, 4, v___x_1559_);
v___x_1561_ = v_reuseFailAlloc_1562_;
goto v_reusejp_1560_;
}
v_reusejp_1560_:
{
return v___x_1561_;
}
}
}
v___jp_1564_:
{
lean_object* v___x_1566_; lean_object* v___x_1568_; 
v___x_1566_ = lean_nat_add(v___x_1551_, v___y_1565_);
lean_dec(v___y_1565_);
lean_dec(v___x_1551_);
if (v_isShared_1518_ == 0)
{
lean_ctor_set(v___x_1517_, 4, v_l_1542_);
lean_ctor_set(v___x_1517_, 3, v_impl_1520_);
lean_ctor_set(v___x_1517_, 0, v___x_1566_);
v___x_1568_ = v___x_1517_;
goto v_reusejp_1567_;
}
else
{
lean_object* v_reuseFailAlloc_1572_; 
v_reuseFailAlloc_1572_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1572_, 0, v___x_1566_);
lean_ctor_set(v_reuseFailAlloc_1572_, 1, v_k_1512_);
lean_ctor_set(v_reuseFailAlloc_1572_, 2, v_v_1513_);
lean_ctor_set(v_reuseFailAlloc_1572_, 3, v_impl_1520_);
lean_ctor_set(v_reuseFailAlloc_1572_, 4, v_l_1542_);
v___x_1568_ = v_reuseFailAlloc_1572_;
goto v_reusejp_1567_;
}
v_reusejp_1567_:
{
lean_object* v___x_1569_; 
v___x_1569_ = lean_nat_add(v___x_1521_, v_size_1544_);
if (lean_obj_tag(v_r_1543_) == 0)
{
lean_object* v_size_1570_; 
v_size_1570_ = lean_ctor_get(v_r_1543_, 0);
lean_inc(v_size_1570_);
v___y_1554_ = v___x_1569_;
v___y_1555_ = v___x_1568_;
v___y_1556_ = v_size_1570_;
goto v___jp_1553_;
}
else
{
lean_object* v___x_1571_; 
v___x_1571_ = lean_unsigned_to_nat(0u);
v___y_1554_ = v___x_1569_;
v___y_1555_ = v___x_1568_;
v___y_1556_ = v___x_1571_;
goto v___jp_1553_;
}
}
}
}
}
else
{
lean_object* v___x_1581_; lean_object* v___x_1582_; lean_object* v___x_1583_; lean_object* v___x_1585_; 
lean_del_object(v___x_1517_);
v___x_1581_ = lean_nat_add(v___x_1521_, v_size_1522_);
v___x_1582_ = lean_nat_add(v___x_1581_, v_size_1523_);
lean_dec(v_size_1523_);
v___x_1583_ = lean_nat_add(v___x_1581_, v_size_1539_);
lean_dec(v___x_1581_);
lean_inc_ref(v_impl_1520_);
if (v_isShared_1538_ == 0)
{
lean_ctor_set(v___x_1537_, 4, v_l_1526_);
lean_ctor_set(v___x_1537_, 3, v_impl_1520_);
lean_ctor_set(v___x_1537_, 2, v_v_1513_);
lean_ctor_set(v___x_1537_, 1, v_k_1512_);
lean_ctor_set(v___x_1537_, 0, v___x_1583_);
v___x_1585_ = v___x_1537_;
goto v_reusejp_1584_;
}
else
{
lean_object* v_reuseFailAlloc_1598_; 
v_reuseFailAlloc_1598_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1598_, 0, v___x_1583_);
lean_ctor_set(v_reuseFailAlloc_1598_, 1, v_k_1512_);
lean_ctor_set(v_reuseFailAlloc_1598_, 2, v_v_1513_);
lean_ctor_set(v_reuseFailAlloc_1598_, 3, v_impl_1520_);
lean_ctor_set(v_reuseFailAlloc_1598_, 4, v_l_1526_);
v___x_1585_ = v_reuseFailAlloc_1598_;
goto v_reusejp_1584_;
}
v_reusejp_1584_:
{
lean_object* v___x_1587_; uint8_t v_isShared_1588_; uint8_t v_isSharedCheck_1592_; 
v_isSharedCheck_1592_ = !lean_is_exclusive(v_impl_1520_);
if (v_isSharedCheck_1592_ == 0)
{
lean_object* v_unused_1593_; lean_object* v_unused_1594_; lean_object* v_unused_1595_; lean_object* v_unused_1596_; lean_object* v_unused_1597_; 
v_unused_1593_ = lean_ctor_get(v_impl_1520_, 4);
lean_dec(v_unused_1593_);
v_unused_1594_ = lean_ctor_get(v_impl_1520_, 3);
lean_dec(v_unused_1594_);
v_unused_1595_ = lean_ctor_get(v_impl_1520_, 2);
lean_dec(v_unused_1595_);
v_unused_1596_ = lean_ctor_get(v_impl_1520_, 1);
lean_dec(v_unused_1596_);
v_unused_1597_ = lean_ctor_get(v_impl_1520_, 0);
lean_dec(v_unused_1597_);
v___x_1587_ = v_impl_1520_;
v_isShared_1588_ = v_isSharedCheck_1592_;
goto v_resetjp_1586_;
}
else
{
lean_dec(v_impl_1520_);
v___x_1587_ = lean_box(0);
v_isShared_1588_ = v_isSharedCheck_1592_;
goto v_resetjp_1586_;
}
v_resetjp_1586_:
{
lean_object* v___x_1590_; 
if (v_isShared_1588_ == 0)
{
lean_ctor_set(v___x_1587_, 4, v_r_1527_);
lean_ctor_set(v___x_1587_, 3, v___x_1585_);
lean_ctor_set(v___x_1587_, 2, v_v_1525_);
lean_ctor_set(v___x_1587_, 1, v_k_1524_);
lean_ctor_set(v___x_1587_, 0, v___x_1582_);
v___x_1590_ = v___x_1587_;
goto v_reusejp_1589_;
}
else
{
lean_object* v_reuseFailAlloc_1591_; 
v_reuseFailAlloc_1591_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1591_, 0, v___x_1582_);
lean_ctor_set(v_reuseFailAlloc_1591_, 1, v_k_1524_);
lean_ctor_set(v_reuseFailAlloc_1591_, 2, v_v_1525_);
lean_ctor_set(v_reuseFailAlloc_1591_, 3, v___x_1585_);
lean_ctor_set(v_reuseFailAlloc_1591_, 4, v_r_1527_);
v___x_1590_ = v_reuseFailAlloc_1591_;
goto v_reusejp_1589_;
}
v_reusejp_1589_:
{
return v___x_1590_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_1605_; lean_object* v___x_1606_; lean_object* v___x_1608_; 
v_size_1605_ = lean_ctor_get(v_impl_1520_, 0);
v___x_1606_ = lean_nat_add(v___x_1521_, v_size_1605_);
if (v_isShared_1518_ == 0)
{
lean_ctor_set(v___x_1517_, 3, v_impl_1520_);
lean_ctor_set(v___x_1517_, 0, v___x_1606_);
v___x_1608_ = v___x_1517_;
goto v_reusejp_1607_;
}
else
{
lean_object* v_reuseFailAlloc_1609_; 
v_reuseFailAlloc_1609_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1609_, 0, v___x_1606_);
lean_ctor_set(v_reuseFailAlloc_1609_, 1, v_k_1512_);
lean_ctor_set(v_reuseFailAlloc_1609_, 2, v_v_1513_);
lean_ctor_set(v_reuseFailAlloc_1609_, 3, v_impl_1520_);
lean_ctor_set(v_reuseFailAlloc_1609_, 4, v_r_1515_);
v___x_1608_ = v_reuseFailAlloc_1609_;
goto v_reusejp_1607_;
}
v_reusejp_1607_:
{
return v___x_1608_;
}
}
}
else
{
if (lean_obj_tag(v_r_1515_) == 0)
{
lean_object* v_l_1610_; 
v_l_1610_ = lean_ctor_get(v_r_1515_, 3);
lean_inc(v_l_1610_);
if (lean_obj_tag(v_l_1610_) == 0)
{
lean_object* v_r_1611_; 
v_r_1611_ = lean_ctor_get(v_r_1515_, 4);
lean_inc(v_r_1611_);
if (lean_obj_tag(v_r_1611_) == 0)
{
lean_object* v_size_1612_; lean_object* v_k_1613_; lean_object* v_v_1614_; lean_object* v___x_1616_; uint8_t v_isShared_1617_; uint8_t v_isSharedCheck_1627_; 
v_size_1612_ = lean_ctor_get(v_r_1515_, 0);
v_k_1613_ = lean_ctor_get(v_r_1515_, 1);
v_v_1614_ = lean_ctor_get(v_r_1515_, 2);
v_isSharedCheck_1627_ = !lean_is_exclusive(v_r_1515_);
if (v_isSharedCheck_1627_ == 0)
{
lean_object* v_unused_1628_; lean_object* v_unused_1629_; 
v_unused_1628_ = lean_ctor_get(v_r_1515_, 4);
lean_dec(v_unused_1628_);
v_unused_1629_ = lean_ctor_get(v_r_1515_, 3);
lean_dec(v_unused_1629_);
v___x_1616_ = v_r_1515_;
v_isShared_1617_ = v_isSharedCheck_1627_;
goto v_resetjp_1615_;
}
else
{
lean_inc(v_v_1614_);
lean_inc(v_k_1613_);
lean_inc(v_size_1612_);
lean_dec(v_r_1515_);
v___x_1616_ = lean_box(0);
v_isShared_1617_ = v_isSharedCheck_1627_;
goto v_resetjp_1615_;
}
v_resetjp_1615_:
{
lean_object* v_size_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1622_; 
v_size_1618_ = lean_ctor_get(v_l_1610_, 0);
v___x_1619_ = lean_nat_add(v___x_1521_, v_size_1612_);
lean_dec(v_size_1612_);
v___x_1620_ = lean_nat_add(v___x_1521_, v_size_1618_);
if (v_isShared_1617_ == 0)
{
lean_ctor_set(v___x_1616_, 4, v_l_1610_);
lean_ctor_set(v___x_1616_, 3, v_impl_1520_);
lean_ctor_set(v___x_1616_, 2, v_v_1513_);
lean_ctor_set(v___x_1616_, 1, v_k_1512_);
lean_ctor_set(v___x_1616_, 0, v___x_1620_);
v___x_1622_ = v___x_1616_;
goto v_reusejp_1621_;
}
else
{
lean_object* v_reuseFailAlloc_1626_; 
v_reuseFailAlloc_1626_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1626_, 0, v___x_1620_);
lean_ctor_set(v_reuseFailAlloc_1626_, 1, v_k_1512_);
lean_ctor_set(v_reuseFailAlloc_1626_, 2, v_v_1513_);
lean_ctor_set(v_reuseFailAlloc_1626_, 3, v_impl_1520_);
lean_ctor_set(v_reuseFailAlloc_1626_, 4, v_l_1610_);
v___x_1622_ = v_reuseFailAlloc_1626_;
goto v_reusejp_1621_;
}
v_reusejp_1621_:
{
lean_object* v___x_1624_; 
if (v_isShared_1518_ == 0)
{
lean_ctor_set(v___x_1517_, 4, v_r_1611_);
lean_ctor_set(v___x_1517_, 3, v___x_1622_);
lean_ctor_set(v___x_1517_, 2, v_v_1614_);
lean_ctor_set(v___x_1517_, 1, v_k_1613_);
lean_ctor_set(v___x_1517_, 0, v___x_1619_);
v___x_1624_ = v___x_1517_;
goto v_reusejp_1623_;
}
else
{
lean_object* v_reuseFailAlloc_1625_; 
v_reuseFailAlloc_1625_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1625_, 0, v___x_1619_);
lean_ctor_set(v_reuseFailAlloc_1625_, 1, v_k_1613_);
lean_ctor_set(v_reuseFailAlloc_1625_, 2, v_v_1614_);
lean_ctor_set(v_reuseFailAlloc_1625_, 3, v___x_1622_);
lean_ctor_set(v_reuseFailAlloc_1625_, 4, v_r_1611_);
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
else
{
lean_object* v_k_1630_; lean_object* v_v_1631_; lean_object* v___x_1633_; uint8_t v_isShared_1634_; uint8_t v_isSharedCheck_1654_; 
v_k_1630_ = lean_ctor_get(v_r_1515_, 1);
v_v_1631_ = lean_ctor_get(v_r_1515_, 2);
v_isSharedCheck_1654_ = !lean_is_exclusive(v_r_1515_);
if (v_isSharedCheck_1654_ == 0)
{
lean_object* v_unused_1655_; lean_object* v_unused_1656_; lean_object* v_unused_1657_; 
v_unused_1655_ = lean_ctor_get(v_r_1515_, 4);
lean_dec(v_unused_1655_);
v_unused_1656_ = lean_ctor_get(v_r_1515_, 3);
lean_dec(v_unused_1656_);
v_unused_1657_ = lean_ctor_get(v_r_1515_, 0);
lean_dec(v_unused_1657_);
v___x_1633_ = v_r_1515_;
v_isShared_1634_ = v_isSharedCheck_1654_;
goto v_resetjp_1632_;
}
else
{
lean_inc(v_v_1631_);
lean_inc(v_k_1630_);
lean_dec(v_r_1515_);
v___x_1633_ = lean_box(0);
v_isShared_1634_ = v_isSharedCheck_1654_;
goto v_resetjp_1632_;
}
v_resetjp_1632_:
{
lean_object* v_k_1635_; lean_object* v_v_1636_; lean_object* v___x_1638_; uint8_t v_isShared_1639_; uint8_t v_isSharedCheck_1650_; 
v_k_1635_ = lean_ctor_get(v_l_1610_, 1);
v_v_1636_ = lean_ctor_get(v_l_1610_, 2);
v_isSharedCheck_1650_ = !lean_is_exclusive(v_l_1610_);
if (v_isSharedCheck_1650_ == 0)
{
lean_object* v_unused_1651_; lean_object* v_unused_1652_; lean_object* v_unused_1653_; 
v_unused_1651_ = lean_ctor_get(v_l_1610_, 4);
lean_dec(v_unused_1651_);
v_unused_1652_ = lean_ctor_get(v_l_1610_, 3);
lean_dec(v_unused_1652_);
v_unused_1653_ = lean_ctor_get(v_l_1610_, 0);
lean_dec(v_unused_1653_);
v___x_1638_ = v_l_1610_;
v_isShared_1639_ = v_isSharedCheck_1650_;
goto v_resetjp_1637_;
}
else
{
lean_inc(v_v_1636_);
lean_inc(v_k_1635_);
lean_dec(v_l_1610_);
v___x_1638_ = lean_box(0);
v_isShared_1639_ = v_isSharedCheck_1650_;
goto v_resetjp_1637_;
}
v_resetjp_1637_:
{
lean_object* v___x_1640_; lean_object* v___x_1642_; 
v___x_1640_ = lean_unsigned_to_nat(3u);
if (v_isShared_1639_ == 0)
{
lean_ctor_set(v___x_1638_, 4, v_r_1611_);
lean_ctor_set(v___x_1638_, 3, v_r_1611_);
lean_ctor_set(v___x_1638_, 2, v_v_1513_);
lean_ctor_set(v___x_1638_, 1, v_k_1512_);
lean_ctor_set(v___x_1638_, 0, v___x_1521_);
v___x_1642_ = v___x_1638_;
goto v_reusejp_1641_;
}
else
{
lean_object* v_reuseFailAlloc_1649_; 
v_reuseFailAlloc_1649_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1649_, 0, v___x_1521_);
lean_ctor_set(v_reuseFailAlloc_1649_, 1, v_k_1512_);
lean_ctor_set(v_reuseFailAlloc_1649_, 2, v_v_1513_);
lean_ctor_set(v_reuseFailAlloc_1649_, 3, v_r_1611_);
lean_ctor_set(v_reuseFailAlloc_1649_, 4, v_r_1611_);
v___x_1642_ = v_reuseFailAlloc_1649_;
goto v_reusejp_1641_;
}
v_reusejp_1641_:
{
lean_object* v___x_1644_; 
if (v_isShared_1634_ == 0)
{
lean_ctor_set(v___x_1633_, 3, v_r_1611_);
lean_ctor_set(v___x_1633_, 0, v___x_1521_);
v___x_1644_ = v___x_1633_;
goto v_reusejp_1643_;
}
else
{
lean_object* v_reuseFailAlloc_1648_; 
v_reuseFailAlloc_1648_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1648_, 0, v___x_1521_);
lean_ctor_set(v_reuseFailAlloc_1648_, 1, v_k_1630_);
lean_ctor_set(v_reuseFailAlloc_1648_, 2, v_v_1631_);
lean_ctor_set(v_reuseFailAlloc_1648_, 3, v_r_1611_);
lean_ctor_set(v_reuseFailAlloc_1648_, 4, v_r_1611_);
v___x_1644_ = v_reuseFailAlloc_1648_;
goto v_reusejp_1643_;
}
v_reusejp_1643_:
{
lean_object* v___x_1646_; 
if (v_isShared_1518_ == 0)
{
lean_ctor_set(v___x_1517_, 4, v___x_1644_);
lean_ctor_set(v___x_1517_, 3, v___x_1642_);
lean_ctor_set(v___x_1517_, 2, v_v_1636_);
lean_ctor_set(v___x_1517_, 1, v_k_1635_);
lean_ctor_set(v___x_1517_, 0, v___x_1640_);
v___x_1646_ = v___x_1517_;
goto v_reusejp_1645_;
}
else
{
lean_object* v_reuseFailAlloc_1647_; 
v_reuseFailAlloc_1647_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1647_, 0, v___x_1640_);
lean_ctor_set(v_reuseFailAlloc_1647_, 1, v_k_1635_);
lean_ctor_set(v_reuseFailAlloc_1647_, 2, v_v_1636_);
lean_ctor_set(v_reuseFailAlloc_1647_, 3, v___x_1642_);
lean_ctor_set(v_reuseFailAlloc_1647_, 4, v___x_1644_);
v___x_1646_ = v_reuseFailAlloc_1647_;
goto v_reusejp_1645_;
}
v_reusejp_1645_:
{
return v___x_1646_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_1658_; 
v_r_1658_ = lean_ctor_get(v_r_1515_, 4);
lean_inc(v_r_1658_);
if (lean_obj_tag(v_r_1658_) == 0)
{
lean_object* v_k_1659_; lean_object* v_v_1660_; lean_object* v___x_1662_; uint8_t v_isShared_1663_; uint8_t v_isSharedCheck_1671_; 
v_k_1659_ = lean_ctor_get(v_r_1515_, 1);
v_v_1660_ = lean_ctor_get(v_r_1515_, 2);
v_isSharedCheck_1671_ = !lean_is_exclusive(v_r_1515_);
if (v_isSharedCheck_1671_ == 0)
{
lean_object* v_unused_1672_; lean_object* v_unused_1673_; lean_object* v_unused_1674_; 
v_unused_1672_ = lean_ctor_get(v_r_1515_, 4);
lean_dec(v_unused_1672_);
v_unused_1673_ = lean_ctor_get(v_r_1515_, 3);
lean_dec(v_unused_1673_);
v_unused_1674_ = lean_ctor_get(v_r_1515_, 0);
lean_dec(v_unused_1674_);
v___x_1662_ = v_r_1515_;
v_isShared_1663_ = v_isSharedCheck_1671_;
goto v_resetjp_1661_;
}
else
{
lean_inc(v_v_1660_);
lean_inc(v_k_1659_);
lean_dec(v_r_1515_);
v___x_1662_ = lean_box(0);
v_isShared_1663_ = v_isSharedCheck_1671_;
goto v_resetjp_1661_;
}
v_resetjp_1661_:
{
lean_object* v___x_1664_; lean_object* v___x_1666_; 
v___x_1664_ = lean_unsigned_to_nat(3u);
if (v_isShared_1663_ == 0)
{
lean_ctor_set(v___x_1662_, 4, v_l_1610_);
lean_ctor_set(v___x_1662_, 2, v_v_1513_);
lean_ctor_set(v___x_1662_, 1, v_k_1512_);
lean_ctor_set(v___x_1662_, 0, v___x_1521_);
v___x_1666_ = v___x_1662_;
goto v_reusejp_1665_;
}
else
{
lean_object* v_reuseFailAlloc_1670_; 
v_reuseFailAlloc_1670_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1670_, 0, v___x_1521_);
lean_ctor_set(v_reuseFailAlloc_1670_, 1, v_k_1512_);
lean_ctor_set(v_reuseFailAlloc_1670_, 2, v_v_1513_);
lean_ctor_set(v_reuseFailAlloc_1670_, 3, v_l_1610_);
lean_ctor_set(v_reuseFailAlloc_1670_, 4, v_l_1610_);
v___x_1666_ = v_reuseFailAlloc_1670_;
goto v_reusejp_1665_;
}
v_reusejp_1665_:
{
lean_object* v___x_1668_; 
if (v_isShared_1518_ == 0)
{
lean_ctor_set(v___x_1517_, 4, v_r_1658_);
lean_ctor_set(v___x_1517_, 3, v___x_1666_);
lean_ctor_set(v___x_1517_, 2, v_v_1660_);
lean_ctor_set(v___x_1517_, 1, v_k_1659_);
lean_ctor_set(v___x_1517_, 0, v___x_1664_);
v___x_1668_ = v___x_1517_;
goto v_reusejp_1667_;
}
else
{
lean_object* v_reuseFailAlloc_1669_; 
v_reuseFailAlloc_1669_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1669_, 0, v___x_1664_);
lean_ctor_set(v_reuseFailAlloc_1669_, 1, v_k_1659_);
lean_ctor_set(v_reuseFailAlloc_1669_, 2, v_v_1660_);
lean_ctor_set(v_reuseFailAlloc_1669_, 3, v___x_1666_);
lean_ctor_set(v_reuseFailAlloc_1669_, 4, v_r_1658_);
v___x_1668_ = v_reuseFailAlloc_1669_;
goto v_reusejp_1667_;
}
v_reusejp_1667_:
{
return v___x_1668_;
}
}
}
}
else
{
lean_object* v_size_1675_; lean_object* v_k_1676_; lean_object* v_v_1677_; lean_object* v___x_1679_; uint8_t v_isShared_1680_; uint8_t v_isSharedCheck_1688_; 
v_size_1675_ = lean_ctor_get(v_r_1515_, 0);
v_k_1676_ = lean_ctor_get(v_r_1515_, 1);
v_v_1677_ = lean_ctor_get(v_r_1515_, 2);
v_isSharedCheck_1688_ = !lean_is_exclusive(v_r_1515_);
if (v_isSharedCheck_1688_ == 0)
{
lean_object* v_unused_1689_; lean_object* v_unused_1690_; 
v_unused_1689_ = lean_ctor_get(v_r_1515_, 4);
lean_dec(v_unused_1689_);
v_unused_1690_ = lean_ctor_get(v_r_1515_, 3);
lean_dec(v_unused_1690_);
v___x_1679_ = v_r_1515_;
v_isShared_1680_ = v_isSharedCheck_1688_;
goto v_resetjp_1678_;
}
else
{
lean_inc(v_v_1677_);
lean_inc(v_k_1676_);
lean_inc(v_size_1675_);
lean_dec(v_r_1515_);
v___x_1679_ = lean_box(0);
v_isShared_1680_ = v_isSharedCheck_1688_;
goto v_resetjp_1678_;
}
v_resetjp_1678_:
{
lean_object* v___x_1682_; 
if (v_isShared_1680_ == 0)
{
lean_ctor_set(v___x_1679_, 3, v_r_1658_);
v___x_1682_ = v___x_1679_;
goto v_reusejp_1681_;
}
else
{
lean_object* v_reuseFailAlloc_1687_; 
v_reuseFailAlloc_1687_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1687_, 0, v_size_1675_);
lean_ctor_set(v_reuseFailAlloc_1687_, 1, v_k_1676_);
lean_ctor_set(v_reuseFailAlloc_1687_, 2, v_v_1677_);
lean_ctor_set(v_reuseFailAlloc_1687_, 3, v_r_1658_);
lean_ctor_set(v_reuseFailAlloc_1687_, 4, v_r_1658_);
v___x_1682_ = v_reuseFailAlloc_1687_;
goto v_reusejp_1681_;
}
v_reusejp_1681_:
{
lean_object* v___x_1683_; lean_object* v___x_1685_; 
v___x_1683_ = lean_unsigned_to_nat(2u);
if (v_isShared_1518_ == 0)
{
lean_ctor_set(v___x_1517_, 4, v___x_1682_);
lean_ctor_set(v___x_1517_, 3, v_r_1658_);
lean_ctor_set(v___x_1517_, 0, v___x_1683_);
v___x_1685_ = v___x_1517_;
goto v_reusejp_1684_;
}
else
{
lean_object* v_reuseFailAlloc_1686_; 
v_reuseFailAlloc_1686_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1686_, 0, v___x_1683_);
lean_ctor_set(v_reuseFailAlloc_1686_, 1, v_k_1512_);
lean_ctor_set(v_reuseFailAlloc_1686_, 2, v_v_1513_);
lean_ctor_set(v_reuseFailAlloc_1686_, 3, v_r_1658_);
lean_ctor_set(v_reuseFailAlloc_1686_, 4, v___x_1682_);
v___x_1685_ = v_reuseFailAlloc_1686_;
goto v_reusejp_1684_;
}
v_reusejp_1684_:
{
return v___x_1685_;
}
}
}
}
}
}
else
{
lean_object* v___x_1692_; 
if (v_isShared_1518_ == 0)
{
lean_ctor_set(v___x_1517_, 3, v_r_1515_);
lean_ctor_set(v___x_1517_, 0, v___x_1521_);
v___x_1692_ = v___x_1517_;
goto v_reusejp_1691_;
}
else
{
lean_object* v_reuseFailAlloc_1693_; 
v_reuseFailAlloc_1693_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1693_, 0, v___x_1521_);
lean_ctor_set(v_reuseFailAlloc_1693_, 1, v_k_1512_);
lean_ctor_set(v_reuseFailAlloc_1693_, 2, v_v_1513_);
lean_ctor_set(v_reuseFailAlloc_1693_, 3, v_r_1515_);
lean_ctor_set(v_reuseFailAlloc_1693_, 4, v_r_1515_);
v___x_1692_ = v_reuseFailAlloc_1693_;
goto v_reusejp_1691_;
}
v_reusejp_1691_:
{
return v___x_1692_;
}
}
}
}
case 1:
{
lean_del_object(v___x_1517_);
lean_dec(v_v_1513_);
lean_dec(v_k_1512_);
if (lean_obj_tag(v_l_1514_) == 0)
{
if (lean_obj_tag(v_r_1515_) == 0)
{
lean_object* v_size_1694_; lean_object* v_k_1695_; lean_object* v_v_1696_; lean_object* v_l_1697_; lean_object* v_r_1698_; lean_object* v_size_1699_; lean_object* v_k_1700_; lean_object* v_v_1701_; lean_object* v_l_1702_; lean_object* v_r_1703_; lean_object* v___x_1704_; uint8_t v___x_1705_; 
v_size_1694_ = lean_ctor_get(v_l_1514_, 0);
v_k_1695_ = lean_ctor_get(v_l_1514_, 1);
v_v_1696_ = lean_ctor_get(v_l_1514_, 2);
v_l_1697_ = lean_ctor_get(v_l_1514_, 3);
v_r_1698_ = lean_ctor_get(v_l_1514_, 4);
lean_inc(v_r_1698_);
v_size_1699_ = lean_ctor_get(v_r_1515_, 0);
v_k_1700_ = lean_ctor_get(v_r_1515_, 1);
v_v_1701_ = lean_ctor_get(v_r_1515_, 2);
v_l_1702_ = lean_ctor_get(v_r_1515_, 3);
lean_inc(v_l_1702_);
v_r_1703_ = lean_ctor_get(v_r_1515_, 4);
v___x_1704_ = lean_unsigned_to_nat(1u);
v___x_1705_ = lean_nat_dec_lt(v_size_1694_, v_size_1699_);
if (v___x_1705_ == 0)
{
lean_object* v___x_1707_; uint8_t v_isShared_1708_; uint8_t v_isSharedCheck_1841_; 
lean_inc(v_l_1697_);
lean_inc(v_v_1696_);
lean_inc(v_k_1695_);
v_isSharedCheck_1841_ = !lean_is_exclusive(v_l_1514_);
if (v_isSharedCheck_1841_ == 0)
{
lean_object* v_unused_1842_; lean_object* v_unused_1843_; lean_object* v_unused_1844_; lean_object* v_unused_1845_; lean_object* v_unused_1846_; 
v_unused_1842_ = lean_ctor_get(v_l_1514_, 4);
lean_dec(v_unused_1842_);
v_unused_1843_ = lean_ctor_get(v_l_1514_, 3);
lean_dec(v_unused_1843_);
v_unused_1844_ = lean_ctor_get(v_l_1514_, 2);
lean_dec(v_unused_1844_);
v_unused_1845_ = lean_ctor_get(v_l_1514_, 1);
lean_dec(v_unused_1845_);
v_unused_1846_ = lean_ctor_get(v_l_1514_, 0);
lean_dec(v_unused_1846_);
v___x_1707_ = v_l_1514_;
v_isShared_1708_ = v_isSharedCheck_1841_;
goto v_resetjp_1706_;
}
else
{
lean_dec(v_l_1514_);
v___x_1707_ = lean_box(0);
v_isShared_1708_ = v_isSharedCheck_1841_;
goto v_resetjp_1706_;
}
v_resetjp_1706_:
{
lean_object* v___x_1709_; lean_object* v_tree_1710_; 
v___x_1709_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_1695_, v_v_1696_, v_l_1697_, v_r_1698_);
v_tree_1710_ = lean_ctor_get(v___x_1709_, 2);
if (lean_obj_tag(v_tree_1710_) == 0)
{
lean_object* v_k_1711_; lean_object* v_v_1712_; lean_object* v_size_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; uint8_t v___x_1716_; 
lean_inc_ref(v_tree_1710_);
v_k_1711_ = lean_ctor_get(v___x_1709_, 0);
lean_inc(v_k_1711_);
v_v_1712_ = lean_ctor_get(v___x_1709_, 1);
lean_inc(v_v_1712_);
lean_dec_ref(v___x_1709_);
v_size_1713_ = lean_ctor_get(v_tree_1710_, 0);
v___x_1714_ = lean_unsigned_to_nat(3u);
v___x_1715_ = lean_nat_mul(v___x_1714_, v_size_1713_);
v___x_1716_ = lean_nat_dec_lt(v___x_1715_, v_size_1699_);
lean_dec(v___x_1715_);
if (v___x_1716_ == 0)
{
lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1720_; 
lean_dec(v_l_1702_);
v___x_1717_ = lean_nat_add(v___x_1704_, v_size_1713_);
v___x_1718_ = lean_nat_add(v___x_1717_, v_size_1699_);
lean_dec(v___x_1717_);
if (v_isShared_1708_ == 0)
{
lean_ctor_set(v___x_1707_, 4, v_r_1515_);
lean_ctor_set(v___x_1707_, 3, v_tree_1710_);
lean_ctor_set(v___x_1707_, 2, v_v_1712_);
lean_ctor_set(v___x_1707_, 1, v_k_1711_);
lean_ctor_set(v___x_1707_, 0, v___x_1718_);
v___x_1720_ = v___x_1707_;
goto v_reusejp_1719_;
}
else
{
lean_object* v_reuseFailAlloc_1721_; 
v_reuseFailAlloc_1721_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1721_, 0, v___x_1718_);
lean_ctor_set(v_reuseFailAlloc_1721_, 1, v_k_1711_);
lean_ctor_set(v_reuseFailAlloc_1721_, 2, v_v_1712_);
lean_ctor_set(v_reuseFailAlloc_1721_, 3, v_tree_1710_);
lean_ctor_set(v_reuseFailAlloc_1721_, 4, v_r_1515_);
v___x_1720_ = v_reuseFailAlloc_1721_;
goto v_reusejp_1719_;
}
v_reusejp_1719_:
{
return v___x_1720_;
}
}
else
{
lean_object* v___x_1723_; uint8_t v_isShared_1724_; uint8_t v_isSharedCheck_1776_; 
lean_inc(v_r_1703_);
lean_inc(v_v_1701_);
lean_inc(v_k_1700_);
lean_inc(v_size_1699_);
v_isSharedCheck_1776_ = !lean_is_exclusive(v_r_1515_);
if (v_isSharedCheck_1776_ == 0)
{
lean_object* v_unused_1777_; lean_object* v_unused_1778_; lean_object* v_unused_1779_; lean_object* v_unused_1780_; lean_object* v_unused_1781_; 
v_unused_1777_ = lean_ctor_get(v_r_1515_, 4);
lean_dec(v_unused_1777_);
v_unused_1778_ = lean_ctor_get(v_r_1515_, 3);
lean_dec(v_unused_1778_);
v_unused_1779_ = lean_ctor_get(v_r_1515_, 2);
lean_dec(v_unused_1779_);
v_unused_1780_ = lean_ctor_get(v_r_1515_, 1);
lean_dec(v_unused_1780_);
v_unused_1781_ = lean_ctor_get(v_r_1515_, 0);
lean_dec(v_unused_1781_);
v___x_1723_ = v_r_1515_;
v_isShared_1724_ = v_isSharedCheck_1776_;
goto v_resetjp_1722_;
}
else
{
lean_dec(v_r_1515_);
v___x_1723_ = lean_box(0);
v_isShared_1724_ = v_isSharedCheck_1776_;
goto v_resetjp_1722_;
}
v_resetjp_1722_:
{
lean_object* v_size_1725_; lean_object* v_k_1726_; lean_object* v_v_1727_; lean_object* v_l_1728_; lean_object* v_r_1729_; lean_object* v_size_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; uint8_t v___x_1733_; 
v_size_1725_ = lean_ctor_get(v_l_1702_, 0);
v_k_1726_ = lean_ctor_get(v_l_1702_, 1);
v_v_1727_ = lean_ctor_get(v_l_1702_, 2);
v_l_1728_ = lean_ctor_get(v_l_1702_, 3);
v_r_1729_ = lean_ctor_get(v_l_1702_, 4);
v_size_1730_ = lean_ctor_get(v_r_1703_, 0);
v___x_1731_ = lean_unsigned_to_nat(2u);
v___x_1732_ = lean_nat_mul(v___x_1731_, v_size_1730_);
v___x_1733_ = lean_nat_dec_lt(v_size_1725_, v___x_1732_);
lean_dec(v___x_1732_);
if (v___x_1733_ == 0)
{
lean_object* v___x_1735_; uint8_t v_isShared_1736_; uint8_t v_isSharedCheck_1761_; 
lean_inc(v_r_1729_);
lean_inc(v_l_1728_);
lean_inc(v_v_1727_);
lean_inc(v_k_1726_);
v_isSharedCheck_1761_ = !lean_is_exclusive(v_l_1702_);
if (v_isSharedCheck_1761_ == 0)
{
lean_object* v_unused_1762_; lean_object* v_unused_1763_; lean_object* v_unused_1764_; lean_object* v_unused_1765_; lean_object* v_unused_1766_; 
v_unused_1762_ = lean_ctor_get(v_l_1702_, 4);
lean_dec(v_unused_1762_);
v_unused_1763_ = lean_ctor_get(v_l_1702_, 3);
lean_dec(v_unused_1763_);
v_unused_1764_ = lean_ctor_get(v_l_1702_, 2);
lean_dec(v_unused_1764_);
v_unused_1765_ = lean_ctor_get(v_l_1702_, 1);
lean_dec(v_unused_1765_);
v_unused_1766_ = lean_ctor_get(v_l_1702_, 0);
lean_dec(v_unused_1766_);
v___x_1735_ = v_l_1702_;
v_isShared_1736_ = v_isSharedCheck_1761_;
goto v_resetjp_1734_;
}
else
{
lean_dec(v_l_1702_);
v___x_1735_ = lean_box(0);
v_isShared_1736_ = v_isSharedCheck_1761_;
goto v_resetjp_1734_;
}
v_resetjp_1734_:
{
lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___y_1740_; lean_object* v___y_1741_; lean_object* v___y_1742_; lean_object* v___y_1751_; 
v___x_1737_ = lean_nat_add(v___x_1704_, v_size_1713_);
v___x_1738_ = lean_nat_add(v___x_1737_, v_size_1699_);
lean_dec(v_size_1699_);
if (lean_obj_tag(v_l_1728_) == 0)
{
lean_object* v_size_1759_; 
v_size_1759_ = lean_ctor_get(v_l_1728_, 0);
lean_inc(v_size_1759_);
v___y_1751_ = v_size_1759_;
goto v___jp_1750_;
}
else
{
lean_object* v___x_1760_; 
v___x_1760_ = lean_unsigned_to_nat(0u);
v___y_1751_ = v___x_1760_;
goto v___jp_1750_;
}
v___jp_1739_:
{
lean_object* v___x_1743_; lean_object* v___x_1745_; 
v___x_1743_ = lean_nat_add(v___y_1740_, v___y_1742_);
lean_dec(v___y_1742_);
lean_dec(v___y_1740_);
if (v_isShared_1736_ == 0)
{
lean_ctor_set(v___x_1735_, 4, v_r_1703_);
lean_ctor_set(v___x_1735_, 3, v_r_1729_);
lean_ctor_set(v___x_1735_, 2, v_v_1701_);
lean_ctor_set(v___x_1735_, 1, v_k_1700_);
lean_ctor_set(v___x_1735_, 0, v___x_1743_);
v___x_1745_ = v___x_1735_;
goto v_reusejp_1744_;
}
else
{
lean_object* v_reuseFailAlloc_1749_; 
v_reuseFailAlloc_1749_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1749_, 0, v___x_1743_);
lean_ctor_set(v_reuseFailAlloc_1749_, 1, v_k_1700_);
lean_ctor_set(v_reuseFailAlloc_1749_, 2, v_v_1701_);
lean_ctor_set(v_reuseFailAlloc_1749_, 3, v_r_1729_);
lean_ctor_set(v_reuseFailAlloc_1749_, 4, v_r_1703_);
v___x_1745_ = v_reuseFailAlloc_1749_;
goto v_reusejp_1744_;
}
v_reusejp_1744_:
{
lean_object* v___x_1747_; 
if (v_isShared_1724_ == 0)
{
lean_ctor_set(v___x_1723_, 4, v___x_1745_);
lean_ctor_set(v___x_1723_, 3, v___y_1741_);
lean_ctor_set(v___x_1723_, 2, v_v_1727_);
lean_ctor_set(v___x_1723_, 1, v_k_1726_);
lean_ctor_set(v___x_1723_, 0, v___x_1738_);
v___x_1747_ = v___x_1723_;
goto v_reusejp_1746_;
}
else
{
lean_object* v_reuseFailAlloc_1748_; 
v_reuseFailAlloc_1748_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1748_, 0, v___x_1738_);
lean_ctor_set(v_reuseFailAlloc_1748_, 1, v_k_1726_);
lean_ctor_set(v_reuseFailAlloc_1748_, 2, v_v_1727_);
lean_ctor_set(v_reuseFailAlloc_1748_, 3, v___y_1741_);
lean_ctor_set(v_reuseFailAlloc_1748_, 4, v___x_1745_);
v___x_1747_ = v_reuseFailAlloc_1748_;
goto v_reusejp_1746_;
}
v_reusejp_1746_:
{
return v___x_1747_;
}
}
}
v___jp_1750_:
{
lean_object* v___x_1752_; lean_object* v___x_1754_; 
v___x_1752_ = lean_nat_add(v___x_1737_, v___y_1751_);
lean_dec(v___y_1751_);
lean_dec(v___x_1737_);
if (v_isShared_1708_ == 0)
{
lean_ctor_set(v___x_1707_, 4, v_l_1728_);
lean_ctor_set(v___x_1707_, 3, v_tree_1710_);
lean_ctor_set(v___x_1707_, 2, v_v_1712_);
lean_ctor_set(v___x_1707_, 1, v_k_1711_);
lean_ctor_set(v___x_1707_, 0, v___x_1752_);
v___x_1754_ = v___x_1707_;
goto v_reusejp_1753_;
}
else
{
lean_object* v_reuseFailAlloc_1758_; 
v_reuseFailAlloc_1758_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1758_, 0, v___x_1752_);
lean_ctor_set(v_reuseFailAlloc_1758_, 1, v_k_1711_);
lean_ctor_set(v_reuseFailAlloc_1758_, 2, v_v_1712_);
lean_ctor_set(v_reuseFailAlloc_1758_, 3, v_tree_1710_);
lean_ctor_set(v_reuseFailAlloc_1758_, 4, v_l_1728_);
v___x_1754_ = v_reuseFailAlloc_1758_;
goto v_reusejp_1753_;
}
v_reusejp_1753_:
{
lean_object* v___x_1755_; 
v___x_1755_ = lean_nat_add(v___x_1704_, v_size_1730_);
if (lean_obj_tag(v_r_1729_) == 0)
{
lean_object* v_size_1756_; 
v_size_1756_ = lean_ctor_get(v_r_1729_, 0);
lean_inc(v_size_1756_);
v___y_1740_ = v___x_1755_;
v___y_1741_ = v___x_1754_;
v___y_1742_ = v_size_1756_;
goto v___jp_1739_;
}
else
{
lean_object* v___x_1757_; 
v___x_1757_ = lean_unsigned_to_nat(0u);
v___y_1740_ = v___x_1755_;
v___y_1741_ = v___x_1754_;
v___y_1742_ = v___x_1757_;
goto v___jp_1739_;
}
}
}
}
}
else
{
lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1771_; 
v___x_1767_ = lean_nat_add(v___x_1704_, v_size_1713_);
v___x_1768_ = lean_nat_add(v___x_1767_, v_size_1699_);
lean_dec(v_size_1699_);
v___x_1769_ = lean_nat_add(v___x_1767_, v_size_1725_);
lean_dec(v___x_1767_);
if (v_isShared_1724_ == 0)
{
lean_ctor_set(v___x_1723_, 4, v_l_1702_);
lean_ctor_set(v___x_1723_, 3, v_tree_1710_);
lean_ctor_set(v___x_1723_, 2, v_v_1712_);
lean_ctor_set(v___x_1723_, 1, v_k_1711_);
lean_ctor_set(v___x_1723_, 0, v___x_1769_);
v___x_1771_ = v___x_1723_;
goto v_reusejp_1770_;
}
else
{
lean_object* v_reuseFailAlloc_1775_; 
v_reuseFailAlloc_1775_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1775_, 0, v___x_1769_);
lean_ctor_set(v_reuseFailAlloc_1775_, 1, v_k_1711_);
lean_ctor_set(v_reuseFailAlloc_1775_, 2, v_v_1712_);
lean_ctor_set(v_reuseFailAlloc_1775_, 3, v_tree_1710_);
lean_ctor_set(v_reuseFailAlloc_1775_, 4, v_l_1702_);
v___x_1771_ = v_reuseFailAlloc_1775_;
goto v_reusejp_1770_;
}
v_reusejp_1770_:
{
lean_object* v___x_1773_; 
if (v_isShared_1708_ == 0)
{
lean_ctor_set(v___x_1707_, 4, v_r_1703_);
lean_ctor_set(v___x_1707_, 3, v___x_1771_);
lean_ctor_set(v___x_1707_, 2, v_v_1701_);
lean_ctor_set(v___x_1707_, 1, v_k_1700_);
lean_ctor_set(v___x_1707_, 0, v___x_1768_);
v___x_1773_ = v___x_1707_;
goto v_reusejp_1772_;
}
else
{
lean_object* v_reuseFailAlloc_1774_; 
v_reuseFailAlloc_1774_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1774_, 0, v___x_1768_);
lean_ctor_set(v_reuseFailAlloc_1774_, 1, v_k_1700_);
lean_ctor_set(v_reuseFailAlloc_1774_, 2, v_v_1701_);
lean_ctor_set(v_reuseFailAlloc_1774_, 3, v___x_1771_);
lean_ctor_set(v_reuseFailAlloc_1774_, 4, v_r_1703_);
v___x_1773_ = v_reuseFailAlloc_1774_;
goto v_reusejp_1772_;
}
v_reusejp_1772_:
{
return v___x_1773_;
}
}
}
}
}
}
else
{
lean_object* v___x_1783_; uint8_t v_isShared_1784_; uint8_t v_isSharedCheck_1835_; 
lean_inc(v_r_1703_);
lean_inc(v_v_1701_);
lean_inc(v_k_1700_);
lean_inc(v_size_1699_);
v_isSharedCheck_1835_ = !lean_is_exclusive(v_r_1515_);
if (v_isSharedCheck_1835_ == 0)
{
lean_object* v_unused_1836_; lean_object* v_unused_1837_; lean_object* v_unused_1838_; lean_object* v_unused_1839_; lean_object* v_unused_1840_; 
v_unused_1836_ = lean_ctor_get(v_r_1515_, 4);
lean_dec(v_unused_1836_);
v_unused_1837_ = lean_ctor_get(v_r_1515_, 3);
lean_dec(v_unused_1837_);
v_unused_1838_ = lean_ctor_get(v_r_1515_, 2);
lean_dec(v_unused_1838_);
v_unused_1839_ = lean_ctor_get(v_r_1515_, 1);
lean_dec(v_unused_1839_);
v_unused_1840_ = lean_ctor_get(v_r_1515_, 0);
lean_dec(v_unused_1840_);
v___x_1783_ = v_r_1515_;
v_isShared_1784_ = v_isSharedCheck_1835_;
goto v_resetjp_1782_;
}
else
{
lean_dec(v_r_1515_);
v___x_1783_ = lean_box(0);
v_isShared_1784_ = v_isSharedCheck_1835_;
goto v_resetjp_1782_;
}
v_resetjp_1782_:
{
if (lean_obj_tag(v_l_1702_) == 0)
{
if (lean_obj_tag(v_r_1703_) == 0)
{
lean_object* v_k_1785_; lean_object* v_v_1786_; lean_object* v_size_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v___x_1791_; 
lean_inc(v_tree_1710_);
v_k_1785_ = lean_ctor_get(v___x_1709_, 0);
lean_inc(v_k_1785_);
v_v_1786_ = lean_ctor_get(v___x_1709_, 1);
lean_inc(v_v_1786_);
lean_dec_ref(v___x_1709_);
v_size_1787_ = lean_ctor_get(v_l_1702_, 0);
v___x_1788_ = lean_nat_add(v___x_1704_, v_size_1699_);
lean_dec(v_size_1699_);
v___x_1789_ = lean_nat_add(v___x_1704_, v_size_1787_);
if (v_isShared_1784_ == 0)
{
lean_ctor_set(v___x_1783_, 4, v_l_1702_);
lean_ctor_set(v___x_1783_, 3, v_tree_1710_);
lean_ctor_set(v___x_1783_, 2, v_v_1786_);
lean_ctor_set(v___x_1783_, 1, v_k_1785_);
lean_ctor_set(v___x_1783_, 0, v___x_1789_);
v___x_1791_ = v___x_1783_;
goto v_reusejp_1790_;
}
else
{
lean_object* v_reuseFailAlloc_1795_; 
v_reuseFailAlloc_1795_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1795_, 0, v___x_1789_);
lean_ctor_set(v_reuseFailAlloc_1795_, 1, v_k_1785_);
lean_ctor_set(v_reuseFailAlloc_1795_, 2, v_v_1786_);
lean_ctor_set(v_reuseFailAlloc_1795_, 3, v_tree_1710_);
lean_ctor_set(v_reuseFailAlloc_1795_, 4, v_l_1702_);
v___x_1791_ = v_reuseFailAlloc_1795_;
goto v_reusejp_1790_;
}
v_reusejp_1790_:
{
lean_object* v___x_1793_; 
if (v_isShared_1708_ == 0)
{
lean_ctor_set(v___x_1707_, 4, v_r_1703_);
lean_ctor_set(v___x_1707_, 3, v___x_1791_);
lean_ctor_set(v___x_1707_, 2, v_v_1701_);
lean_ctor_set(v___x_1707_, 1, v_k_1700_);
lean_ctor_set(v___x_1707_, 0, v___x_1788_);
v___x_1793_ = v___x_1707_;
goto v_reusejp_1792_;
}
else
{
lean_object* v_reuseFailAlloc_1794_; 
v_reuseFailAlloc_1794_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1794_, 0, v___x_1788_);
lean_ctor_set(v_reuseFailAlloc_1794_, 1, v_k_1700_);
lean_ctor_set(v_reuseFailAlloc_1794_, 2, v_v_1701_);
lean_ctor_set(v_reuseFailAlloc_1794_, 3, v___x_1791_);
lean_ctor_set(v_reuseFailAlloc_1794_, 4, v_r_1703_);
v___x_1793_ = v_reuseFailAlloc_1794_;
goto v_reusejp_1792_;
}
v_reusejp_1792_:
{
return v___x_1793_;
}
}
}
else
{
lean_object* v_k_1796_; lean_object* v_v_1797_; lean_object* v_k_1798_; lean_object* v_v_1799_; lean_object* v___x_1801_; uint8_t v_isShared_1802_; uint8_t v_isSharedCheck_1813_; 
lean_dec(v_size_1699_);
v_k_1796_ = lean_ctor_get(v___x_1709_, 0);
lean_inc(v_k_1796_);
v_v_1797_ = lean_ctor_get(v___x_1709_, 1);
lean_inc(v_v_1797_);
lean_dec_ref(v___x_1709_);
v_k_1798_ = lean_ctor_get(v_l_1702_, 1);
v_v_1799_ = lean_ctor_get(v_l_1702_, 2);
v_isSharedCheck_1813_ = !lean_is_exclusive(v_l_1702_);
if (v_isSharedCheck_1813_ == 0)
{
lean_object* v_unused_1814_; lean_object* v_unused_1815_; lean_object* v_unused_1816_; 
v_unused_1814_ = lean_ctor_get(v_l_1702_, 4);
lean_dec(v_unused_1814_);
v_unused_1815_ = lean_ctor_get(v_l_1702_, 3);
lean_dec(v_unused_1815_);
v_unused_1816_ = lean_ctor_get(v_l_1702_, 0);
lean_dec(v_unused_1816_);
v___x_1801_ = v_l_1702_;
v_isShared_1802_ = v_isSharedCheck_1813_;
goto v_resetjp_1800_;
}
else
{
lean_inc(v_v_1799_);
lean_inc(v_k_1798_);
lean_dec(v_l_1702_);
v___x_1801_ = lean_box(0);
v_isShared_1802_ = v_isSharedCheck_1813_;
goto v_resetjp_1800_;
}
v_resetjp_1800_:
{
lean_object* v___x_1803_; lean_object* v___x_1805_; 
v___x_1803_ = lean_unsigned_to_nat(3u);
if (v_isShared_1802_ == 0)
{
lean_ctor_set(v___x_1801_, 4, v_r_1703_);
lean_ctor_set(v___x_1801_, 3, v_r_1703_);
lean_ctor_set(v___x_1801_, 2, v_v_1797_);
lean_ctor_set(v___x_1801_, 1, v_k_1796_);
lean_ctor_set(v___x_1801_, 0, v___x_1704_);
v___x_1805_ = v___x_1801_;
goto v_reusejp_1804_;
}
else
{
lean_object* v_reuseFailAlloc_1812_; 
v_reuseFailAlloc_1812_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1812_, 0, v___x_1704_);
lean_ctor_set(v_reuseFailAlloc_1812_, 1, v_k_1796_);
lean_ctor_set(v_reuseFailAlloc_1812_, 2, v_v_1797_);
lean_ctor_set(v_reuseFailAlloc_1812_, 3, v_r_1703_);
lean_ctor_set(v_reuseFailAlloc_1812_, 4, v_r_1703_);
v___x_1805_ = v_reuseFailAlloc_1812_;
goto v_reusejp_1804_;
}
v_reusejp_1804_:
{
lean_object* v___x_1807_; 
if (v_isShared_1784_ == 0)
{
lean_ctor_set(v___x_1783_, 3, v_r_1703_);
lean_ctor_set(v___x_1783_, 0, v___x_1704_);
v___x_1807_ = v___x_1783_;
goto v_reusejp_1806_;
}
else
{
lean_object* v_reuseFailAlloc_1811_; 
v_reuseFailAlloc_1811_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1811_, 0, v___x_1704_);
lean_ctor_set(v_reuseFailAlloc_1811_, 1, v_k_1700_);
lean_ctor_set(v_reuseFailAlloc_1811_, 2, v_v_1701_);
lean_ctor_set(v_reuseFailAlloc_1811_, 3, v_r_1703_);
lean_ctor_set(v_reuseFailAlloc_1811_, 4, v_r_1703_);
v___x_1807_ = v_reuseFailAlloc_1811_;
goto v_reusejp_1806_;
}
v_reusejp_1806_:
{
lean_object* v___x_1809_; 
if (v_isShared_1708_ == 0)
{
lean_ctor_set(v___x_1707_, 4, v___x_1807_);
lean_ctor_set(v___x_1707_, 3, v___x_1805_);
lean_ctor_set(v___x_1707_, 2, v_v_1799_);
lean_ctor_set(v___x_1707_, 1, v_k_1798_);
lean_ctor_set(v___x_1707_, 0, v___x_1803_);
v___x_1809_ = v___x_1707_;
goto v_reusejp_1808_;
}
else
{
lean_object* v_reuseFailAlloc_1810_; 
v_reuseFailAlloc_1810_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1810_, 0, v___x_1803_);
lean_ctor_set(v_reuseFailAlloc_1810_, 1, v_k_1798_);
lean_ctor_set(v_reuseFailAlloc_1810_, 2, v_v_1799_);
lean_ctor_set(v_reuseFailAlloc_1810_, 3, v___x_1805_);
lean_ctor_set(v_reuseFailAlloc_1810_, 4, v___x_1807_);
v___x_1809_ = v_reuseFailAlloc_1810_;
goto v_reusejp_1808_;
}
v_reusejp_1808_:
{
return v___x_1809_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_1703_) == 0)
{
lean_object* v_k_1817_; lean_object* v_v_1818_; lean_object* v___x_1819_; lean_object* v___x_1821_; 
lean_dec(v_size_1699_);
v_k_1817_ = lean_ctor_get(v___x_1709_, 0);
lean_inc(v_k_1817_);
v_v_1818_ = lean_ctor_get(v___x_1709_, 1);
lean_inc(v_v_1818_);
lean_dec_ref(v___x_1709_);
v___x_1819_ = lean_unsigned_to_nat(3u);
if (v_isShared_1784_ == 0)
{
lean_ctor_set(v___x_1783_, 4, v_l_1702_);
lean_ctor_set(v___x_1783_, 2, v_v_1818_);
lean_ctor_set(v___x_1783_, 1, v_k_1817_);
lean_ctor_set(v___x_1783_, 0, v___x_1704_);
v___x_1821_ = v___x_1783_;
goto v_reusejp_1820_;
}
else
{
lean_object* v_reuseFailAlloc_1825_; 
v_reuseFailAlloc_1825_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1825_, 0, v___x_1704_);
lean_ctor_set(v_reuseFailAlloc_1825_, 1, v_k_1817_);
lean_ctor_set(v_reuseFailAlloc_1825_, 2, v_v_1818_);
lean_ctor_set(v_reuseFailAlloc_1825_, 3, v_l_1702_);
lean_ctor_set(v_reuseFailAlloc_1825_, 4, v_l_1702_);
v___x_1821_ = v_reuseFailAlloc_1825_;
goto v_reusejp_1820_;
}
v_reusejp_1820_:
{
lean_object* v___x_1823_; 
if (v_isShared_1708_ == 0)
{
lean_ctor_set(v___x_1707_, 4, v_r_1703_);
lean_ctor_set(v___x_1707_, 3, v___x_1821_);
lean_ctor_set(v___x_1707_, 2, v_v_1701_);
lean_ctor_set(v___x_1707_, 1, v_k_1700_);
lean_ctor_set(v___x_1707_, 0, v___x_1819_);
v___x_1823_ = v___x_1707_;
goto v_reusejp_1822_;
}
else
{
lean_object* v_reuseFailAlloc_1824_; 
v_reuseFailAlloc_1824_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1824_, 0, v___x_1819_);
lean_ctor_set(v_reuseFailAlloc_1824_, 1, v_k_1700_);
lean_ctor_set(v_reuseFailAlloc_1824_, 2, v_v_1701_);
lean_ctor_set(v_reuseFailAlloc_1824_, 3, v___x_1821_);
lean_ctor_set(v_reuseFailAlloc_1824_, 4, v_r_1703_);
v___x_1823_ = v_reuseFailAlloc_1824_;
goto v_reusejp_1822_;
}
v_reusejp_1822_:
{
return v___x_1823_;
}
}
}
else
{
lean_object* v_k_1826_; lean_object* v_v_1827_; lean_object* v___x_1829_; 
v_k_1826_ = lean_ctor_get(v___x_1709_, 0);
lean_inc(v_k_1826_);
v_v_1827_ = lean_ctor_get(v___x_1709_, 1);
lean_inc(v_v_1827_);
lean_dec_ref(v___x_1709_);
if (v_isShared_1784_ == 0)
{
lean_ctor_set(v___x_1783_, 3, v_r_1703_);
v___x_1829_ = v___x_1783_;
goto v_reusejp_1828_;
}
else
{
lean_object* v_reuseFailAlloc_1834_; 
v_reuseFailAlloc_1834_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1834_, 0, v_size_1699_);
lean_ctor_set(v_reuseFailAlloc_1834_, 1, v_k_1700_);
lean_ctor_set(v_reuseFailAlloc_1834_, 2, v_v_1701_);
lean_ctor_set(v_reuseFailAlloc_1834_, 3, v_r_1703_);
lean_ctor_set(v_reuseFailAlloc_1834_, 4, v_r_1703_);
v___x_1829_ = v_reuseFailAlloc_1834_;
goto v_reusejp_1828_;
}
v_reusejp_1828_:
{
lean_object* v___x_1830_; lean_object* v___x_1832_; 
v___x_1830_ = lean_unsigned_to_nat(2u);
if (v_isShared_1708_ == 0)
{
lean_ctor_set(v___x_1707_, 4, v___x_1829_);
lean_ctor_set(v___x_1707_, 3, v_r_1703_);
lean_ctor_set(v___x_1707_, 2, v_v_1827_);
lean_ctor_set(v___x_1707_, 1, v_k_1826_);
lean_ctor_set(v___x_1707_, 0, v___x_1830_);
v___x_1832_ = v___x_1707_;
goto v_reusejp_1831_;
}
else
{
lean_object* v_reuseFailAlloc_1833_; 
v_reuseFailAlloc_1833_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1833_, 0, v___x_1830_);
lean_ctor_set(v_reuseFailAlloc_1833_, 1, v_k_1826_);
lean_ctor_set(v_reuseFailAlloc_1833_, 2, v_v_1827_);
lean_ctor_set(v_reuseFailAlloc_1833_, 3, v_r_1703_);
lean_ctor_set(v_reuseFailAlloc_1833_, 4, v___x_1829_);
v___x_1832_ = v_reuseFailAlloc_1833_;
goto v_reusejp_1831_;
}
v_reusejp_1831_:
{
return v___x_1832_;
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
lean_object* v___x_1848_; uint8_t v_isShared_1849_; uint8_t v_isSharedCheck_1999_; 
lean_inc(v_r_1703_);
lean_inc(v_v_1701_);
lean_inc(v_k_1700_);
v_isSharedCheck_1999_ = !lean_is_exclusive(v_r_1515_);
if (v_isSharedCheck_1999_ == 0)
{
lean_object* v_unused_2000_; lean_object* v_unused_2001_; lean_object* v_unused_2002_; lean_object* v_unused_2003_; lean_object* v_unused_2004_; 
v_unused_2000_ = lean_ctor_get(v_r_1515_, 4);
lean_dec(v_unused_2000_);
v_unused_2001_ = lean_ctor_get(v_r_1515_, 3);
lean_dec(v_unused_2001_);
v_unused_2002_ = lean_ctor_get(v_r_1515_, 2);
lean_dec(v_unused_2002_);
v_unused_2003_ = lean_ctor_get(v_r_1515_, 1);
lean_dec(v_unused_2003_);
v_unused_2004_ = lean_ctor_get(v_r_1515_, 0);
lean_dec(v_unused_2004_);
v___x_1848_ = v_r_1515_;
v_isShared_1849_ = v_isSharedCheck_1999_;
goto v_resetjp_1847_;
}
else
{
lean_dec(v_r_1515_);
v___x_1848_ = lean_box(0);
v_isShared_1849_ = v_isSharedCheck_1999_;
goto v_resetjp_1847_;
}
v_resetjp_1847_:
{
lean_object* v___x_1850_; lean_object* v_tree_1851_; 
v___x_1850_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_1700_, v_v_1701_, v_l_1702_, v_r_1703_);
v_tree_1851_ = lean_ctor_get(v___x_1850_, 2);
lean_inc(v_tree_1851_);
if (lean_obj_tag(v_tree_1851_) == 0)
{
lean_object* v_k_1852_; lean_object* v_v_1853_; lean_object* v_size_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; uint8_t v___x_1857_; 
v_k_1852_ = lean_ctor_get(v___x_1850_, 0);
lean_inc(v_k_1852_);
v_v_1853_ = lean_ctor_get(v___x_1850_, 1);
lean_inc(v_v_1853_);
lean_dec_ref(v___x_1850_);
v_size_1854_ = lean_ctor_get(v_tree_1851_, 0);
v___x_1855_ = lean_unsigned_to_nat(3u);
v___x_1856_ = lean_nat_mul(v___x_1855_, v_size_1854_);
v___x_1857_ = lean_nat_dec_lt(v___x_1856_, v_size_1694_);
lean_dec(v___x_1856_);
if (v___x_1857_ == 0)
{
lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1861_; 
lean_dec(v_r_1698_);
v___x_1858_ = lean_nat_add(v___x_1704_, v_size_1694_);
v___x_1859_ = lean_nat_add(v___x_1858_, v_size_1854_);
lean_dec(v___x_1858_);
if (v_isShared_1849_ == 0)
{
lean_ctor_set(v___x_1848_, 4, v_tree_1851_);
lean_ctor_set(v___x_1848_, 3, v_l_1514_);
lean_ctor_set(v___x_1848_, 2, v_v_1853_);
lean_ctor_set(v___x_1848_, 1, v_k_1852_);
lean_ctor_set(v___x_1848_, 0, v___x_1859_);
v___x_1861_ = v___x_1848_;
goto v_reusejp_1860_;
}
else
{
lean_object* v_reuseFailAlloc_1862_; 
v_reuseFailAlloc_1862_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1862_, 0, v___x_1859_);
lean_ctor_set(v_reuseFailAlloc_1862_, 1, v_k_1852_);
lean_ctor_set(v_reuseFailAlloc_1862_, 2, v_v_1853_);
lean_ctor_set(v_reuseFailAlloc_1862_, 3, v_l_1514_);
lean_ctor_set(v_reuseFailAlloc_1862_, 4, v_tree_1851_);
v___x_1861_ = v_reuseFailAlloc_1862_;
goto v_reusejp_1860_;
}
v_reusejp_1860_:
{
return v___x_1861_;
}
}
else
{
lean_object* v___x_1864_; uint8_t v_isShared_1865_; uint8_t v_isSharedCheck_1928_; 
lean_inc(v_l_1697_);
lean_inc(v_v_1696_);
lean_inc(v_k_1695_);
lean_inc(v_size_1694_);
v_isSharedCheck_1928_ = !lean_is_exclusive(v_l_1514_);
if (v_isSharedCheck_1928_ == 0)
{
lean_object* v_unused_1929_; lean_object* v_unused_1930_; lean_object* v_unused_1931_; lean_object* v_unused_1932_; lean_object* v_unused_1933_; 
v_unused_1929_ = lean_ctor_get(v_l_1514_, 4);
lean_dec(v_unused_1929_);
v_unused_1930_ = lean_ctor_get(v_l_1514_, 3);
lean_dec(v_unused_1930_);
v_unused_1931_ = lean_ctor_get(v_l_1514_, 2);
lean_dec(v_unused_1931_);
v_unused_1932_ = lean_ctor_get(v_l_1514_, 1);
lean_dec(v_unused_1932_);
v_unused_1933_ = lean_ctor_get(v_l_1514_, 0);
lean_dec(v_unused_1933_);
v___x_1864_ = v_l_1514_;
v_isShared_1865_ = v_isSharedCheck_1928_;
goto v_resetjp_1863_;
}
else
{
lean_dec(v_l_1514_);
v___x_1864_ = lean_box(0);
v_isShared_1865_ = v_isSharedCheck_1928_;
goto v_resetjp_1863_;
}
v_resetjp_1863_:
{
lean_object* v_size_1866_; lean_object* v_size_1867_; lean_object* v_k_1868_; lean_object* v_v_1869_; lean_object* v_l_1870_; lean_object* v_r_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; uint8_t v___x_1874_; 
v_size_1866_ = lean_ctor_get(v_l_1697_, 0);
v_size_1867_ = lean_ctor_get(v_r_1698_, 0);
v_k_1868_ = lean_ctor_get(v_r_1698_, 1);
v_v_1869_ = lean_ctor_get(v_r_1698_, 2);
v_l_1870_ = lean_ctor_get(v_r_1698_, 3);
v_r_1871_ = lean_ctor_get(v_r_1698_, 4);
v___x_1872_ = lean_unsigned_to_nat(2u);
v___x_1873_ = lean_nat_mul(v___x_1872_, v_size_1866_);
v___x_1874_ = lean_nat_dec_lt(v_size_1867_, v___x_1873_);
lean_dec(v___x_1873_);
if (v___x_1874_ == 0)
{
lean_object* v___x_1876_; uint8_t v_isShared_1877_; uint8_t v_isSharedCheck_1912_; 
lean_inc(v_r_1871_);
lean_inc(v_l_1870_);
lean_inc(v_v_1869_);
lean_inc(v_k_1868_);
lean_del_object(v___x_1864_);
v_isSharedCheck_1912_ = !lean_is_exclusive(v_r_1698_);
if (v_isSharedCheck_1912_ == 0)
{
lean_object* v_unused_1913_; lean_object* v_unused_1914_; lean_object* v_unused_1915_; lean_object* v_unused_1916_; lean_object* v_unused_1917_; 
v_unused_1913_ = lean_ctor_get(v_r_1698_, 4);
lean_dec(v_unused_1913_);
v_unused_1914_ = lean_ctor_get(v_r_1698_, 3);
lean_dec(v_unused_1914_);
v_unused_1915_ = lean_ctor_get(v_r_1698_, 2);
lean_dec(v_unused_1915_);
v_unused_1916_ = lean_ctor_get(v_r_1698_, 1);
lean_dec(v_unused_1916_);
v_unused_1917_ = lean_ctor_get(v_r_1698_, 0);
lean_dec(v_unused_1917_);
v___x_1876_ = v_r_1698_;
v_isShared_1877_ = v_isSharedCheck_1912_;
goto v_resetjp_1875_;
}
else
{
lean_dec(v_r_1698_);
v___x_1876_ = lean_box(0);
v_isShared_1877_ = v_isSharedCheck_1912_;
goto v_resetjp_1875_;
}
v_resetjp_1875_:
{
lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___y_1881_; lean_object* v___y_1882_; lean_object* v___y_1883_; lean_object* v___x_1900_; lean_object* v___y_1902_; 
v___x_1878_ = lean_nat_add(v___x_1704_, v_size_1694_);
lean_dec(v_size_1694_);
v___x_1879_ = lean_nat_add(v___x_1878_, v_size_1854_);
lean_dec(v___x_1878_);
v___x_1900_ = lean_nat_add(v___x_1704_, v_size_1866_);
if (lean_obj_tag(v_l_1870_) == 0)
{
lean_object* v_size_1910_; 
v_size_1910_ = lean_ctor_get(v_l_1870_, 0);
lean_inc(v_size_1910_);
v___y_1902_ = v_size_1910_;
goto v___jp_1901_;
}
else
{
lean_object* v___x_1911_; 
v___x_1911_ = lean_unsigned_to_nat(0u);
v___y_1902_ = v___x_1911_;
goto v___jp_1901_;
}
v___jp_1880_:
{
lean_object* v___x_1884_; lean_object* v___x_1886_; 
v___x_1884_ = lean_nat_add(v___y_1882_, v___y_1883_);
lean_dec(v___y_1883_);
lean_dec(v___y_1882_);
lean_inc_ref(v_tree_1851_);
if (v_isShared_1877_ == 0)
{
lean_ctor_set(v___x_1876_, 4, v_tree_1851_);
lean_ctor_set(v___x_1876_, 3, v_r_1871_);
lean_ctor_set(v___x_1876_, 2, v_v_1853_);
lean_ctor_set(v___x_1876_, 1, v_k_1852_);
lean_ctor_set(v___x_1876_, 0, v___x_1884_);
v___x_1886_ = v___x_1876_;
goto v_reusejp_1885_;
}
else
{
lean_object* v_reuseFailAlloc_1899_; 
v_reuseFailAlloc_1899_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1899_, 0, v___x_1884_);
lean_ctor_set(v_reuseFailAlloc_1899_, 1, v_k_1852_);
lean_ctor_set(v_reuseFailAlloc_1899_, 2, v_v_1853_);
lean_ctor_set(v_reuseFailAlloc_1899_, 3, v_r_1871_);
lean_ctor_set(v_reuseFailAlloc_1899_, 4, v_tree_1851_);
v___x_1886_ = v_reuseFailAlloc_1899_;
goto v_reusejp_1885_;
}
v_reusejp_1885_:
{
lean_object* v___x_1888_; uint8_t v_isShared_1889_; uint8_t v_isSharedCheck_1893_; 
v_isSharedCheck_1893_ = !lean_is_exclusive(v_tree_1851_);
if (v_isSharedCheck_1893_ == 0)
{
lean_object* v_unused_1894_; lean_object* v_unused_1895_; lean_object* v_unused_1896_; lean_object* v_unused_1897_; lean_object* v_unused_1898_; 
v_unused_1894_ = lean_ctor_get(v_tree_1851_, 4);
lean_dec(v_unused_1894_);
v_unused_1895_ = lean_ctor_get(v_tree_1851_, 3);
lean_dec(v_unused_1895_);
v_unused_1896_ = lean_ctor_get(v_tree_1851_, 2);
lean_dec(v_unused_1896_);
v_unused_1897_ = lean_ctor_get(v_tree_1851_, 1);
lean_dec(v_unused_1897_);
v_unused_1898_ = lean_ctor_get(v_tree_1851_, 0);
lean_dec(v_unused_1898_);
v___x_1888_ = v_tree_1851_;
v_isShared_1889_ = v_isSharedCheck_1893_;
goto v_resetjp_1887_;
}
else
{
lean_dec(v_tree_1851_);
v___x_1888_ = lean_box(0);
v_isShared_1889_ = v_isSharedCheck_1893_;
goto v_resetjp_1887_;
}
v_resetjp_1887_:
{
lean_object* v___x_1891_; 
if (v_isShared_1889_ == 0)
{
lean_ctor_set(v___x_1888_, 4, v___x_1886_);
lean_ctor_set(v___x_1888_, 3, v___y_1881_);
lean_ctor_set(v___x_1888_, 2, v_v_1869_);
lean_ctor_set(v___x_1888_, 1, v_k_1868_);
lean_ctor_set(v___x_1888_, 0, v___x_1879_);
v___x_1891_ = v___x_1888_;
goto v_reusejp_1890_;
}
else
{
lean_object* v_reuseFailAlloc_1892_; 
v_reuseFailAlloc_1892_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1892_, 0, v___x_1879_);
lean_ctor_set(v_reuseFailAlloc_1892_, 1, v_k_1868_);
lean_ctor_set(v_reuseFailAlloc_1892_, 2, v_v_1869_);
lean_ctor_set(v_reuseFailAlloc_1892_, 3, v___y_1881_);
lean_ctor_set(v_reuseFailAlloc_1892_, 4, v___x_1886_);
v___x_1891_ = v_reuseFailAlloc_1892_;
goto v_reusejp_1890_;
}
v_reusejp_1890_:
{
return v___x_1891_;
}
}
}
}
v___jp_1901_:
{
lean_object* v___x_1903_; lean_object* v___x_1905_; 
v___x_1903_ = lean_nat_add(v___x_1900_, v___y_1902_);
lean_dec(v___y_1902_);
lean_dec(v___x_1900_);
if (v_isShared_1849_ == 0)
{
lean_ctor_set(v___x_1848_, 4, v_l_1870_);
lean_ctor_set(v___x_1848_, 3, v_l_1697_);
lean_ctor_set(v___x_1848_, 2, v_v_1696_);
lean_ctor_set(v___x_1848_, 1, v_k_1695_);
lean_ctor_set(v___x_1848_, 0, v___x_1903_);
v___x_1905_ = v___x_1848_;
goto v_reusejp_1904_;
}
else
{
lean_object* v_reuseFailAlloc_1909_; 
v_reuseFailAlloc_1909_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1909_, 0, v___x_1903_);
lean_ctor_set(v_reuseFailAlloc_1909_, 1, v_k_1695_);
lean_ctor_set(v_reuseFailAlloc_1909_, 2, v_v_1696_);
lean_ctor_set(v_reuseFailAlloc_1909_, 3, v_l_1697_);
lean_ctor_set(v_reuseFailAlloc_1909_, 4, v_l_1870_);
v___x_1905_ = v_reuseFailAlloc_1909_;
goto v_reusejp_1904_;
}
v_reusejp_1904_:
{
lean_object* v___x_1906_; 
v___x_1906_ = lean_nat_add(v___x_1704_, v_size_1854_);
if (lean_obj_tag(v_r_1871_) == 0)
{
lean_object* v_size_1907_; 
v_size_1907_ = lean_ctor_get(v_r_1871_, 0);
lean_inc(v_size_1907_);
v___y_1881_ = v___x_1905_;
v___y_1882_ = v___x_1906_;
v___y_1883_ = v_size_1907_;
goto v___jp_1880_;
}
else
{
lean_object* v___x_1908_; 
v___x_1908_ = lean_unsigned_to_nat(0u);
v___y_1881_ = v___x_1905_;
v___y_1882_ = v___x_1906_;
v___y_1883_ = v___x_1908_;
goto v___jp_1880_;
}
}
}
}
}
else
{
lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1923_; 
v___x_1918_ = lean_nat_add(v___x_1704_, v_size_1694_);
lean_dec(v_size_1694_);
v___x_1919_ = lean_nat_add(v___x_1918_, v_size_1854_);
lean_dec(v___x_1918_);
v___x_1920_ = lean_nat_add(v___x_1704_, v_size_1854_);
v___x_1921_ = lean_nat_add(v___x_1920_, v_size_1867_);
lean_dec(v___x_1920_);
if (v_isShared_1849_ == 0)
{
lean_ctor_set(v___x_1848_, 4, v_tree_1851_);
lean_ctor_set(v___x_1848_, 3, v_r_1698_);
lean_ctor_set(v___x_1848_, 2, v_v_1853_);
lean_ctor_set(v___x_1848_, 1, v_k_1852_);
lean_ctor_set(v___x_1848_, 0, v___x_1921_);
v___x_1923_ = v___x_1848_;
goto v_reusejp_1922_;
}
else
{
lean_object* v_reuseFailAlloc_1927_; 
v_reuseFailAlloc_1927_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1927_, 0, v___x_1921_);
lean_ctor_set(v_reuseFailAlloc_1927_, 1, v_k_1852_);
lean_ctor_set(v_reuseFailAlloc_1927_, 2, v_v_1853_);
lean_ctor_set(v_reuseFailAlloc_1927_, 3, v_r_1698_);
lean_ctor_set(v_reuseFailAlloc_1927_, 4, v_tree_1851_);
v___x_1923_ = v_reuseFailAlloc_1927_;
goto v_reusejp_1922_;
}
v_reusejp_1922_:
{
lean_object* v___x_1925_; 
if (v_isShared_1865_ == 0)
{
lean_ctor_set(v___x_1864_, 4, v___x_1923_);
lean_ctor_set(v___x_1864_, 0, v___x_1919_);
v___x_1925_ = v___x_1864_;
goto v_reusejp_1924_;
}
else
{
lean_object* v_reuseFailAlloc_1926_; 
v_reuseFailAlloc_1926_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1926_, 0, v___x_1919_);
lean_ctor_set(v_reuseFailAlloc_1926_, 1, v_k_1695_);
lean_ctor_set(v_reuseFailAlloc_1926_, 2, v_v_1696_);
lean_ctor_set(v_reuseFailAlloc_1926_, 3, v_l_1697_);
lean_ctor_set(v_reuseFailAlloc_1926_, 4, v___x_1923_);
v___x_1925_ = v_reuseFailAlloc_1926_;
goto v_reusejp_1924_;
}
v_reusejp_1924_:
{
return v___x_1925_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_l_1697_) == 0)
{
lean_object* v___x_1935_; uint8_t v_isShared_1936_; uint8_t v_isSharedCheck_1957_; 
lean_inc_ref(v_l_1697_);
lean_inc(v_v_1696_);
lean_inc(v_k_1695_);
lean_inc(v_size_1694_);
v_isSharedCheck_1957_ = !lean_is_exclusive(v_l_1514_);
if (v_isSharedCheck_1957_ == 0)
{
lean_object* v_unused_1958_; lean_object* v_unused_1959_; lean_object* v_unused_1960_; lean_object* v_unused_1961_; lean_object* v_unused_1962_; 
v_unused_1958_ = lean_ctor_get(v_l_1514_, 4);
lean_dec(v_unused_1958_);
v_unused_1959_ = lean_ctor_get(v_l_1514_, 3);
lean_dec(v_unused_1959_);
v_unused_1960_ = lean_ctor_get(v_l_1514_, 2);
lean_dec(v_unused_1960_);
v_unused_1961_ = lean_ctor_get(v_l_1514_, 1);
lean_dec(v_unused_1961_);
v_unused_1962_ = lean_ctor_get(v_l_1514_, 0);
lean_dec(v_unused_1962_);
v___x_1935_ = v_l_1514_;
v_isShared_1936_ = v_isSharedCheck_1957_;
goto v_resetjp_1934_;
}
else
{
lean_dec(v_l_1514_);
v___x_1935_ = lean_box(0);
v_isShared_1936_ = v_isSharedCheck_1957_;
goto v_resetjp_1934_;
}
v_resetjp_1934_:
{
if (lean_obj_tag(v_r_1698_) == 0)
{
lean_object* v_k_1937_; lean_object* v_v_1938_; lean_object* v_size_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v___x_1943_; 
v_k_1937_ = lean_ctor_get(v___x_1850_, 0);
lean_inc(v_k_1937_);
v_v_1938_ = lean_ctor_get(v___x_1850_, 1);
lean_inc(v_v_1938_);
lean_dec_ref(v___x_1850_);
v_size_1939_ = lean_ctor_get(v_r_1698_, 0);
v___x_1940_ = lean_nat_add(v___x_1704_, v_size_1694_);
lean_dec(v_size_1694_);
v___x_1941_ = lean_nat_add(v___x_1704_, v_size_1939_);
if (v_isShared_1849_ == 0)
{
lean_ctor_set(v___x_1848_, 4, v_tree_1851_);
lean_ctor_set(v___x_1848_, 3, v_r_1698_);
lean_ctor_set(v___x_1848_, 2, v_v_1938_);
lean_ctor_set(v___x_1848_, 1, v_k_1937_);
lean_ctor_set(v___x_1848_, 0, v___x_1941_);
v___x_1943_ = v___x_1848_;
goto v_reusejp_1942_;
}
else
{
lean_object* v_reuseFailAlloc_1947_; 
v_reuseFailAlloc_1947_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1947_, 0, v___x_1941_);
lean_ctor_set(v_reuseFailAlloc_1947_, 1, v_k_1937_);
lean_ctor_set(v_reuseFailAlloc_1947_, 2, v_v_1938_);
lean_ctor_set(v_reuseFailAlloc_1947_, 3, v_r_1698_);
lean_ctor_set(v_reuseFailAlloc_1947_, 4, v_tree_1851_);
v___x_1943_ = v_reuseFailAlloc_1947_;
goto v_reusejp_1942_;
}
v_reusejp_1942_:
{
lean_object* v___x_1945_; 
if (v_isShared_1936_ == 0)
{
lean_ctor_set(v___x_1935_, 4, v___x_1943_);
lean_ctor_set(v___x_1935_, 0, v___x_1940_);
v___x_1945_ = v___x_1935_;
goto v_reusejp_1944_;
}
else
{
lean_object* v_reuseFailAlloc_1946_; 
v_reuseFailAlloc_1946_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1946_, 0, v___x_1940_);
lean_ctor_set(v_reuseFailAlloc_1946_, 1, v_k_1695_);
lean_ctor_set(v_reuseFailAlloc_1946_, 2, v_v_1696_);
lean_ctor_set(v_reuseFailAlloc_1946_, 3, v_l_1697_);
lean_ctor_set(v_reuseFailAlloc_1946_, 4, v___x_1943_);
v___x_1945_ = v_reuseFailAlloc_1946_;
goto v_reusejp_1944_;
}
v_reusejp_1944_:
{
return v___x_1945_;
}
}
}
else
{
lean_object* v_k_1948_; lean_object* v_v_1949_; lean_object* v___x_1950_; lean_object* v___x_1952_; 
lean_dec(v_size_1694_);
v_k_1948_ = lean_ctor_get(v___x_1850_, 0);
lean_inc(v_k_1948_);
v_v_1949_ = lean_ctor_get(v___x_1850_, 1);
lean_inc(v_v_1949_);
lean_dec_ref(v___x_1850_);
v___x_1950_ = lean_unsigned_to_nat(3u);
if (v_isShared_1849_ == 0)
{
lean_ctor_set(v___x_1848_, 4, v_r_1698_);
lean_ctor_set(v___x_1848_, 3, v_r_1698_);
lean_ctor_set(v___x_1848_, 2, v_v_1949_);
lean_ctor_set(v___x_1848_, 1, v_k_1948_);
lean_ctor_set(v___x_1848_, 0, v___x_1704_);
v___x_1952_ = v___x_1848_;
goto v_reusejp_1951_;
}
else
{
lean_object* v_reuseFailAlloc_1956_; 
v_reuseFailAlloc_1956_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1956_, 0, v___x_1704_);
lean_ctor_set(v_reuseFailAlloc_1956_, 1, v_k_1948_);
lean_ctor_set(v_reuseFailAlloc_1956_, 2, v_v_1949_);
lean_ctor_set(v_reuseFailAlloc_1956_, 3, v_r_1698_);
lean_ctor_set(v_reuseFailAlloc_1956_, 4, v_r_1698_);
v___x_1952_ = v_reuseFailAlloc_1956_;
goto v_reusejp_1951_;
}
v_reusejp_1951_:
{
lean_object* v___x_1954_; 
if (v_isShared_1936_ == 0)
{
lean_ctor_set(v___x_1935_, 4, v___x_1952_);
lean_ctor_set(v___x_1935_, 0, v___x_1950_);
v___x_1954_ = v___x_1935_;
goto v_reusejp_1953_;
}
else
{
lean_object* v_reuseFailAlloc_1955_; 
v_reuseFailAlloc_1955_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1955_, 0, v___x_1950_);
lean_ctor_set(v_reuseFailAlloc_1955_, 1, v_k_1695_);
lean_ctor_set(v_reuseFailAlloc_1955_, 2, v_v_1696_);
lean_ctor_set(v_reuseFailAlloc_1955_, 3, v_l_1697_);
lean_ctor_set(v_reuseFailAlloc_1955_, 4, v___x_1952_);
v___x_1954_ = v_reuseFailAlloc_1955_;
goto v_reusejp_1953_;
}
v_reusejp_1953_:
{
return v___x_1954_;
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_1698_) == 0)
{
lean_object* v___x_1964_; uint8_t v_isShared_1965_; uint8_t v_isSharedCheck_1987_; 
lean_inc(v_l_1697_);
lean_inc(v_v_1696_);
lean_inc(v_k_1695_);
v_isSharedCheck_1987_ = !lean_is_exclusive(v_l_1514_);
if (v_isSharedCheck_1987_ == 0)
{
lean_object* v_unused_1988_; lean_object* v_unused_1989_; lean_object* v_unused_1990_; lean_object* v_unused_1991_; lean_object* v_unused_1992_; 
v_unused_1988_ = lean_ctor_get(v_l_1514_, 4);
lean_dec(v_unused_1988_);
v_unused_1989_ = lean_ctor_get(v_l_1514_, 3);
lean_dec(v_unused_1989_);
v_unused_1990_ = lean_ctor_get(v_l_1514_, 2);
lean_dec(v_unused_1990_);
v_unused_1991_ = lean_ctor_get(v_l_1514_, 1);
lean_dec(v_unused_1991_);
v_unused_1992_ = lean_ctor_get(v_l_1514_, 0);
lean_dec(v_unused_1992_);
v___x_1964_ = v_l_1514_;
v_isShared_1965_ = v_isSharedCheck_1987_;
goto v_resetjp_1963_;
}
else
{
lean_dec(v_l_1514_);
v___x_1964_ = lean_box(0);
v_isShared_1965_ = v_isSharedCheck_1987_;
goto v_resetjp_1963_;
}
v_resetjp_1963_:
{
lean_object* v_k_1966_; lean_object* v_v_1967_; lean_object* v_k_1968_; lean_object* v_v_1969_; lean_object* v___x_1971_; uint8_t v_isShared_1972_; uint8_t v_isSharedCheck_1983_; 
v_k_1966_ = lean_ctor_get(v___x_1850_, 0);
lean_inc(v_k_1966_);
v_v_1967_ = lean_ctor_get(v___x_1850_, 1);
lean_inc(v_v_1967_);
lean_dec_ref(v___x_1850_);
v_k_1968_ = lean_ctor_get(v_r_1698_, 1);
v_v_1969_ = lean_ctor_get(v_r_1698_, 2);
v_isSharedCheck_1983_ = !lean_is_exclusive(v_r_1698_);
if (v_isSharedCheck_1983_ == 0)
{
lean_object* v_unused_1984_; lean_object* v_unused_1985_; lean_object* v_unused_1986_; 
v_unused_1984_ = lean_ctor_get(v_r_1698_, 4);
lean_dec(v_unused_1984_);
v_unused_1985_ = lean_ctor_get(v_r_1698_, 3);
lean_dec(v_unused_1985_);
v_unused_1986_ = lean_ctor_get(v_r_1698_, 0);
lean_dec(v_unused_1986_);
v___x_1971_ = v_r_1698_;
v_isShared_1972_ = v_isSharedCheck_1983_;
goto v_resetjp_1970_;
}
else
{
lean_inc(v_v_1969_);
lean_inc(v_k_1968_);
lean_dec(v_r_1698_);
v___x_1971_ = lean_box(0);
v_isShared_1972_ = v_isSharedCheck_1983_;
goto v_resetjp_1970_;
}
v_resetjp_1970_:
{
lean_object* v___x_1973_; lean_object* v___x_1975_; 
v___x_1973_ = lean_unsigned_to_nat(3u);
if (v_isShared_1972_ == 0)
{
lean_ctor_set(v___x_1971_, 4, v_l_1697_);
lean_ctor_set(v___x_1971_, 3, v_l_1697_);
lean_ctor_set(v___x_1971_, 2, v_v_1696_);
lean_ctor_set(v___x_1971_, 1, v_k_1695_);
lean_ctor_set(v___x_1971_, 0, v___x_1704_);
v___x_1975_ = v___x_1971_;
goto v_reusejp_1974_;
}
else
{
lean_object* v_reuseFailAlloc_1982_; 
v_reuseFailAlloc_1982_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1982_, 0, v___x_1704_);
lean_ctor_set(v_reuseFailAlloc_1982_, 1, v_k_1695_);
lean_ctor_set(v_reuseFailAlloc_1982_, 2, v_v_1696_);
lean_ctor_set(v_reuseFailAlloc_1982_, 3, v_l_1697_);
lean_ctor_set(v_reuseFailAlloc_1982_, 4, v_l_1697_);
v___x_1975_ = v_reuseFailAlloc_1982_;
goto v_reusejp_1974_;
}
v_reusejp_1974_:
{
lean_object* v___x_1977_; 
if (v_isShared_1849_ == 0)
{
lean_ctor_set(v___x_1848_, 4, v_l_1697_);
lean_ctor_set(v___x_1848_, 3, v_l_1697_);
lean_ctor_set(v___x_1848_, 2, v_v_1967_);
lean_ctor_set(v___x_1848_, 1, v_k_1966_);
lean_ctor_set(v___x_1848_, 0, v___x_1704_);
v___x_1977_ = v___x_1848_;
goto v_reusejp_1976_;
}
else
{
lean_object* v_reuseFailAlloc_1981_; 
v_reuseFailAlloc_1981_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1981_, 0, v___x_1704_);
lean_ctor_set(v_reuseFailAlloc_1981_, 1, v_k_1966_);
lean_ctor_set(v_reuseFailAlloc_1981_, 2, v_v_1967_);
lean_ctor_set(v_reuseFailAlloc_1981_, 3, v_l_1697_);
lean_ctor_set(v_reuseFailAlloc_1981_, 4, v_l_1697_);
v___x_1977_ = v_reuseFailAlloc_1981_;
goto v_reusejp_1976_;
}
v_reusejp_1976_:
{
lean_object* v___x_1979_; 
if (v_isShared_1965_ == 0)
{
lean_ctor_set(v___x_1964_, 4, v___x_1977_);
lean_ctor_set(v___x_1964_, 3, v___x_1975_);
lean_ctor_set(v___x_1964_, 2, v_v_1969_);
lean_ctor_set(v___x_1964_, 1, v_k_1968_);
lean_ctor_set(v___x_1964_, 0, v___x_1973_);
v___x_1979_ = v___x_1964_;
goto v_reusejp_1978_;
}
else
{
lean_object* v_reuseFailAlloc_1980_; 
v_reuseFailAlloc_1980_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1980_, 0, v___x_1973_);
lean_ctor_set(v_reuseFailAlloc_1980_, 1, v_k_1968_);
lean_ctor_set(v_reuseFailAlloc_1980_, 2, v_v_1969_);
lean_ctor_set(v_reuseFailAlloc_1980_, 3, v___x_1975_);
lean_ctor_set(v_reuseFailAlloc_1980_, 4, v___x_1977_);
v___x_1979_ = v_reuseFailAlloc_1980_;
goto v_reusejp_1978_;
}
v_reusejp_1978_:
{
return v___x_1979_;
}
}
}
}
}
}
else
{
lean_object* v_k_1993_; lean_object* v_v_1994_; lean_object* v___x_1995_; lean_object* v___x_1997_; 
v_k_1993_ = lean_ctor_get(v___x_1850_, 0);
lean_inc(v_k_1993_);
v_v_1994_ = lean_ctor_get(v___x_1850_, 1);
lean_inc(v_v_1994_);
lean_dec_ref(v___x_1850_);
v___x_1995_ = lean_unsigned_to_nat(2u);
if (v_isShared_1849_ == 0)
{
lean_ctor_set(v___x_1848_, 4, v_r_1698_);
lean_ctor_set(v___x_1848_, 3, v_l_1514_);
lean_ctor_set(v___x_1848_, 2, v_v_1994_);
lean_ctor_set(v___x_1848_, 1, v_k_1993_);
lean_ctor_set(v___x_1848_, 0, v___x_1995_);
v___x_1997_ = v___x_1848_;
goto v_reusejp_1996_;
}
else
{
lean_object* v_reuseFailAlloc_1998_; 
v_reuseFailAlloc_1998_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1998_, 0, v___x_1995_);
lean_ctor_set(v_reuseFailAlloc_1998_, 1, v_k_1993_);
lean_ctor_set(v_reuseFailAlloc_1998_, 2, v_v_1994_);
lean_ctor_set(v_reuseFailAlloc_1998_, 3, v_l_1514_);
lean_ctor_set(v_reuseFailAlloc_1998_, 4, v_r_1698_);
v___x_1997_ = v_reuseFailAlloc_1998_;
goto v_reusejp_1996_;
}
v_reusejp_1996_:
{
return v___x_1997_;
}
}
}
}
}
}
}
else
{
return v_l_1514_;
}
}
else
{
return v_r_1515_;
}
}
default: 
{
lean_object* v_impl_2005_; lean_object* v___x_2006_; 
v_impl_2005_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg(v_k_1510_, v_r_1515_);
v___x_2006_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_2005_) == 0)
{
if (lean_obj_tag(v_l_1514_) == 0)
{
lean_object* v_size_2007_; lean_object* v_size_2008_; lean_object* v_k_2009_; lean_object* v_v_2010_; lean_object* v_l_2011_; lean_object* v_r_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; uint8_t v___x_2015_; 
v_size_2007_ = lean_ctor_get(v_impl_2005_, 0);
v_size_2008_ = lean_ctor_get(v_l_1514_, 0);
v_k_2009_ = lean_ctor_get(v_l_1514_, 1);
v_v_2010_ = lean_ctor_get(v_l_1514_, 2);
v_l_2011_ = lean_ctor_get(v_l_1514_, 3);
v_r_2012_ = lean_ctor_get(v_l_1514_, 4);
lean_inc(v_r_2012_);
v___x_2013_ = lean_unsigned_to_nat(3u);
v___x_2014_ = lean_nat_mul(v___x_2013_, v_size_2007_);
v___x_2015_ = lean_nat_dec_lt(v___x_2014_, v_size_2008_);
lean_dec(v___x_2014_);
if (v___x_2015_ == 0)
{
lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2019_; 
lean_dec(v_r_2012_);
v___x_2016_ = lean_nat_add(v___x_2006_, v_size_2008_);
v___x_2017_ = lean_nat_add(v___x_2016_, v_size_2007_);
lean_dec(v___x_2016_);
if (v_isShared_1518_ == 0)
{
lean_ctor_set(v___x_1517_, 4, v_impl_2005_);
lean_ctor_set(v___x_1517_, 0, v___x_2017_);
v___x_2019_ = v___x_1517_;
goto v_reusejp_2018_;
}
else
{
lean_object* v_reuseFailAlloc_2020_; 
v_reuseFailAlloc_2020_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2020_, 0, v___x_2017_);
lean_ctor_set(v_reuseFailAlloc_2020_, 1, v_k_1512_);
lean_ctor_set(v_reuseFailAlloc_2020_, 2, v_v_1513_);
lean_ctor_set(v_reuseFailAlloc_2020_, 3, v_l_1514_);
lean_ctor_set(v_reuseFailAlloc_2020_, 4, v_impl_2005_);
v___x_2019_ = v_reuseFailAlloc_2020_;
goto v_reusejp_2018_;
}
v_reusejp_2018_:
{
return v___x_2019_;
}
}
else
{
lean_object* v___x_2022_; uint8_t v_isShared_2023_; uint8_t v_isSharedCheck_2086_; 
lean_inc(v_l_2011_);
lean_inc(v_v_2010_);
lean_inc(v_k_2009_);
lean_inc(v_size_2008_);
v_isSharedCheck_2086_ = !lean_is_exclusive(v_l_1514_);
if (v_isSharedCheck_2086_ == 0)
{
lean_object* v_unused_2087_; lean_object* v_unused_2088_; lean_object* v_unused_2089_; lean_object* v_unused_2090_; lean_object* v_unused_2091_; 
v_unused_2087_ = lean_ctor_get(v_l_1514_, 4);
lean_dec(v_unused_2087_);
v_unused_2088_ = lean_ctor_get(v_l_1514_, 3);
lean_dec(v_unused_2088_);
v_unused_2089_ = lean_ctor_get(v_l_1514_, 2);
lean_dec(v_unused_2089_);
v_unused_2090_ = lean_ctor_get(v_l_1514_, 1);
lean_dec(v_unused_2090_);
v_unused_2091_ = lean_ctor_get(v_l_1514_, 0);
lean_dec(v_unused_2091_);
v___x_2022_ = v_l_1514_;
v_isShared_2023_ = v_isSharedCheck_2086_;
goto v_resetjp_2021_;
}
else
{
lean_dec(v_l_1514_);
v___x_2022_ = lean_box(0);
v_isShared_2023_ = v_isSharedCheck_2086_;
goto v_resetjp_2021_;
}
v_resetjp_2021_:
{
lean_object* v_size_2024_; lean_object* v_size_2025_; lean_object* v_k_2026_; lean_object* v_v_2027_; lean_object* v_l_2028_; lean_object* v_r_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; uint8_t v___x_2032_; 
v_size_2024_ = lean_ctor_get(v_l_2011_, 0);
v_size_2025_ = lean_ctor_get(v_r_2012_, 0);
v_k_2026_ = lean_ctor_get(v_r_2012_, 1);
v_v_2027_ = lean_ctor_get(v_r_2012_, 2);
v_l_2028_ = lean_ctor_get(v_r_2012_, 3);
v_r_2029_ = lean_ctor_get(v_r_2012_, 4);
v___x_2030_ = lean_unsigned_to_nat(2u);
v___x_2031_ = lean_nat_mul(v___x_2030_, v_size_2024_);
v___x_2032_ = lean_nat_dec_lt(v_size_2025_, v___x_2031_);
lean_dec(v___x_2031_);
if (v___x_2032_ == 0)
{
lean_object* v___x_2034_; uint8_t v_isShared_2035_; uint8_t v_isSharedCheck_2061_; 
lean_inc(v_r_2029_);
lean_inc(v_l_2028_);
lean_inc(v_v_2027_);
lean_inc(v_k_2026_);
v_isSharedCheck_2061_ = !lean_is_exclusive(v_r_2012_);
if (v_isSharedCheck_2061_ == 0)
{
lean_object* v_unused_2062_; lean_object* v_unused_2063_; lean_object* v_unused_2064_; lean_object* v_unused_2065_; lean_object* v_unused_2066_; 
v_unused_2062_ = lean_ctor_get(v_r_2012_, 4);
lean_dec(v_unused_2062_);
v_unused_2063_ = lean_ctor_get(v_r_2012_, 3);
lean_dec(v_unused_2063_);
v_unused_2064_ = lean_ctor_get(v_r_2012_, 2);
lean_dec(v_unused_2064_);
v_unused_2065_ = lean_ctor_get(v_r_2012_, 1);
lean_dec(v_unused_2065_);
v_unused_2066_ = lean_ctor_get(v_r_2012_, 0);
lean_dec(v_unused_2066_);
v___x_2034_ = v_r_2012_;
v_isShared_2035_ = v_isSharedCheck_2061_;
goto v_resetjp_2033_;
}
else
{
lean_dec(v_r_2012_);
v___x_2034_ = lean_box(0);
v_isShared_2035_ = v_isSharedCheck_2061_;
goto v_resetjp_2033_;
}
v_resetjp_2033_:
{
lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v___y_2039_; lean_object* v___y_2040_; lean_object* v___y_2041_; lean_object* v___x_2049_; lean_object* v___y_2051_; 
v___x_2036_ = lean_nat_add(v___x_2006_, v_size_2008_);
lean_dec(v_size_2008_);
v___x_2037_ = lean_nat_add(v___x_2036_, v_size_2007_);
lean_dec(v___x_2036_);
v___x_2049_ = lean_nat_add(v___x_2006_, v_size_2024_);
if (lean_obj_tag(v_l_2028_) == 0)
{
lean_object* v_size_2059_; 
v_size_2059_ = lean_ctor_get(v_l_2028_, 0);
lean_inc(v_size_2059_);
v___y_2051_ = v_size_2059_;
goto v___jp_2050_;
}
else
{
lean_object* v___x_2060_; 
v___x_2060_ = lean_unsigned_to_nat(0u);
v___y_2051_ = v___x_2060_;
goto v___jp_2050_;
}
v___jp_2038_:
{
lean_object* v___x_2042_; lean_object* v___x_2044_; 
v___x_2042_ = lean_nat_add(v___y_2040_, v___y_2041_);
lean_dec(v___y_2041_);
lean_dec(v___y_2040_);
if (v_isShared_2035_ == 0)
{
lean_ctor_set(v___x_2034_, 4, v_impl_2005_);
lean_ctor_set(v___x_2034_, 3, v_r_2029_);
lean_ctor_set(v___x_2034_, 2, v_v_1513_);
lean_ctor_set(v___x_2034_, 1, v_k_1512_);
lean_ctor_set(v___x_2034_, 0, v___x_2042_);
v___x_2044_ = v___x_2034_;
goto v_reusejp_2043_;
}
else
{
lean_object* v_reuseFailAlloc_2048_; 
v_reuseFailAlloc_2048_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2048_, 0, v___x_2042_);
lean_ctor_set(v_reuseFailAlloc_2048_, 1, v_k_1512_);
lean_ctor_set(v_reuseFailAlloc_2048_, 2, v_v_1513_);
lean_ctor_set(v_reuseFailAlloc_2048_, 3, v_r_2029_);
lean_ctor_set(v_reuseFailAlloc_2048_, 4, v_impl_2005_);
v___x_2044_ = v_reuseFailAlloc_2048_;
goto v_reusejp_2043_;
}
v_reusejp_2043_:
{
lean_object* v___x_2046_; 
if (v_isShared_2023_ == 0)
{
lean_ctor_set(v___x_2022_, 4, v___x_2044_);
lean_ctor_set(v___x_2022_, 3, v___y_2039_);
lean_ctor_set(v___x_2022_, 2, v_v_2027_);
lean_ctor_set(v___x_2022_, 1, v_k_2026_);
lean_ctor_set(v___x_2022_, 0, v___x_2037_);
v___x_2046_ = v___x_2022_;
goto v_reusejp_2045_;
}
else
{
lean_object* v_reuseFailAlloc_2047_; 
v_reuseFailAlloc_2047_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2047_, 0, v___x_2037_);
lean_ctor_set(v_reuseFailAlloc_2047_, 1, v_k_2026_);
lean_ctor_set(v_reuseFailAlloc_2047_, 2, v_v_2027_);
lean_ctor_set(v_reuseFailAlloc_2047_, 3, v___y_2039_);
lean_ctor_set(v_reuseFailAlloc_2047_, 4, v___x_2044_);
v___x_2046_ = v_reuseFailAlloc_2047_;
goto v_reusejp_2045_;
}
v_reusejp_2045_:
{
return v___x_2046_;
}
}
}
v___jp_2050_:
{
lean_object* v___x_2052_; lean_object* v___x_2054_; 
v___x_2052_ = lean_nat_add(v___x_2049_, v___y_2051_);
lean_dec(v___y_2051_);
lean_dec(v___x_2049_);
if (v_isShared_1518_ == 0)
{
lean_ctor_set(v___x_1517_, 4, v_l_2028_);
lean_ctor_set(v___x_1517_, 3, v_l_2011_);
lean_ctor_set(v___x_1517_, 2, v_v_2010_);
lean_ctor_set(v___x_1517_, 1, v_k_2009_);
lean_ctor_set(v___x_1517_, 0, v___x_2052_);
v___x_2054_ = v___x_1517_;
goto v_reusejp_2053_;
}
else
{
lean_object* v_reuseFailAlloc_2058_; 
v_reuseFailAlloc_2058_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2058_, 0, v___x_2052_);
lean_ctor_set(v_reuseFailAlloc_2058_, 1, v_k_2009_);
lean_ctor_set(v_reuseFailAlloc_2058_, 2, v_v_2010_);
lean_ctor_set(v_reuseFailAlloc_2058_, 3, v_l_2011_);
lean_ctor_set(v_reuseFailAlloc_2058_, 4, v_l_2028_);
v___x_2054_ = v_reuseFailAlloc_2058_;
goto v_reusejp_2053_;
}
v_reusejp_2053_:
{
lean_object* v___x_2055_; 
v___x_2055_ = lean_nat_add(v___x_2006_, v_size_2007_);
if (lean_obj_tag(v_r_2029_) == 0)
{
lean_object* v_size_2056_; 
v_size_2056_ = lean_ctor_get(v_r_2029_, 0);
lean_inc(v_size_2056_);
v___y_2039_ = v___x_2054_;
v___y_2040_ = v___x_2055_;
v___y_2041_ = v_size_2056_;
goto v___jp_2038_;
}
else
{
lean_object* v___x_2057_; 
v___x_2057_ = lean_unsigned_to_nat(0u);
v___y_2039_ = v___x_2054_;
v___y_2040_ = v___x_2055_;
v___y_2041_ = v___x_2057_;
goto v___jp_2038_;
}
}
}
}
}
else
{
lean_object* v___x_2067_; lean_object* v___x_2068_; lean_object* v___x_2069_; lean_object* v___x_2070_; lean_object* v___x_2072_; 
lean_del_object(v___x_1517_);
v___x_2067_ = lean_nat_add(v___x_2006_, v_size_2008_);
lean_dec(v_size_2008_);
v___x_2068_ = lean_nat_add(v___x_2067_, v_size_2007_);
lean_dec(v___x_2067_);
v___x_2069_ = lean_nat_add(v___x_2006_, v_size_2007_);
v___x_2070_ = lean_nat_add(v___x_2069_, v_size_2025_);
lean_dec(v___x_2069_);
lean_inc_ref(v_impl_2005_);
if (v_isShared_2023_ == 0)
{
lean_ctor_set(v___x_2022_, 4, v_impl_2005_);
lean_ctor_set(v___x_2022_, 3, v_r_2012_);
lean_ctor_set(v___x_2022_, 2, v_v_1513_);
lean_ctor_set(v___x_2022_, 1, v_k_1512_);
lean_ctor_set(v___x_2022_, 0, v___x_2070_);
v___x_2072_ = v___x_2022_;
goto v_reusejp_2071_;
}
else
{
lean_object* v_reuseFailAlloc_2085_; 
v_reuseFailAlloc_2085_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2085_, 0, v___x_2070_);
lean_ctor_set(v_reuseFailAlloc_2085_, 1, v_k_1512_);
lean_ctor_set(v_reuseFailAlloc_2085_, 2, v_v_1513_);
lean_ctor_set(v_reuseFailAlloc_2085_, 3, v_r_2012_);
lean_ctor_set(v_reuseFailAlloc_2085_, 4, v_impl_2005_);
v___x_2072_ = v_reuseFailAlloc_2085_;
goto v_reusejp_2071_;
}
v_reusejp_2071_:
{
lean_object* v___x_2074_; uint8_t v_isShared_2075_; uint8_t v_isSharedCheck_2079_; 
v_isSharedCheck_2079_ = !lean_is_exclusive(v_impl_2005_);
if (v_isSharedCheck_2079_ == 0)
{
lean_object* v_unused_2080_; lean_object* v_unused_2081_; lean_object* v_unused_2082_; lean_object* v_unused_2083_; lean_object* v_unused_2084_; 
v_unused_2080_ = lean_ctor_get(v_impl_2005_, 4);
lean_dec(v_unused_2080_);
v_unused_2081_ = lean_ctor_get(v_impl_2005_, 3);
lean_dec(v_unused_2081_);
v_unused_2082_ = lean_ctor_get(v_impl_2005_, 2);
lean_dec(v_unused_2082_);
v_unused_2083_ = lean_ctor_get(v_impl_2005_, 1);
lean_dec(v_unused_2083_);
v_unused_2084_ = lean_ctor_get(v_impl_2005_, 0);
lean_dec(v_unused_2084_);
v___x_2074_ = v_impl_2005_;
v_isShared_2075_ = v_isSharedCheck_2079_;
goto v_resetjp_2073_;
}
else
{
lean_dec(v_impl_2005_);
v___x_2074_ = lean_box(0);
v_isShared_2075_ = v_isSharedCheck_2079_;
goto v_resetjp_2073_;
}
v_resetjp_2073_:
{
lean_object* v___x_2077_; 
if (v_isShared_2075_ == 0)
{
lean_ctor_set(v___x_2074_, 4, v___x_2072_);
lean_ctor_set(v___x_2074_, 3, v_l_2011_);
lean_ctor_set(v___x_2074_, 2, v_v_2010_);
lean_ctor_set(v___x_2074_, 1, v_k_2009_);
lean_ctor_set(v___x_2074_, 0, v___x_2068_);
v___x_2077_ = v___x_2074_;
goto v_reusejp_2076_;
}
else
{
lean_object* v_reuseFailAlloc_2078_; 
v_reuseFailAlloc_2078_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2078_, 0, v___x_2068_);
lean_ctor_set(v_reuseFailAlloc_2078_, 1, v_k_2009_);
lean_ctor_set(v_reuseFailAlloc_2078_, 2, v_v_2010_);
lean_ctor_set(v_reuseFailAlloc_2078_, 3, v_l_2011_);
lean_ctor_set(v_reuseFailAlloc_2078_, 4, v___x_2072_);
v___x_2077_ = v_reuseFailAlloc_2078_;
goto v_reusejp_2076_;
}
v_reusejp_2076_:
{
return v___x_2077_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_2092_; lean_object* v___x_2093_; lean_object* v___x_2095_; 
v_size_2092_ = lean_ctor_get(v_impl_2005_, 0);
v___x_2093_ = lean_nat_add(v___x_2006_, v_size_2092_);
if (v_isShared_1518_ == 0)
{
lean_ctor_set(v___x_1517_, 4, v_impl_2005_);
lean_ctor_set(v___x_1517_, 0, v___x_2093_);
v___x_2095_ = v___x_1517_;
goto v_reusejp_2094_;
}
else
{
lean_object* v_reuseFailAlloc_2096_; 
v_reuseFailAlloc_2096_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2096_, 0, v___x_2093_);
lean_ctor_set(v_reuseFailAlloc_2096_, 1, v_k_1512_);
lean_ctor_set(v_reuseFailAlloc_2096_, 2, v_v_1513_);
lean_ctor_set(v_reuseFailAlloc_2096_, 3, v_l_1514_);
lean_ctor_set(v_reuseFailAlloc_2096_, 4, v_impl_2005_);
v___x_2095_ = v_reuseFailAlloc_2096_;
goto v_reusejp_2094_;
}
v_reusejp_2094_:
{
return v___x_2095_;
}
}
}
else
{
if (lean_obj_tag(v_l_1514_) == 0)
{
lean_object* v_l_2097_; 
v_l_2097_ = lean_ctor_get(v_l_1514_, 3);
if (lean_obj_tag(v_l_2097_) == 0)
{
lean_object* v_r_2098_; 
lean_inc_ref(v_l_2097_);
v_r_2098_ = lean_ctor_get(v_l_1514_, 4);
lean_inc(v_r_2098_);
if (lean_obj_tag(v_r_2098_) == 0)
{
lean_object* v_size_2099_; lean_object* v_k_2100_; lean_object* v_v_2101_; lean_object* v___x_2103_; uint8_t v_isShared_2104_; uint8_t v_isSharedCheck_2114_; 
v_size_2099_ = lean_ctor_get(v_l_1514_, 0);
v_k_2100_ = lean_ctor_get(v_l_1514_, 1);
v_v_2101_ = lean_ctor_get(v_l_1514_, 2);
v_isSharedCheck_2114_ = !lean_is_exclusive(v_l_1514_);
if (v_isSharedCheck_2114_ == 0)
{
lean_object* v_unused_2115_; lean_object* v_unused_2116_; 
v_unused_2115_ = lean_ctor_get(v_l_1514_, 4);
lean_dec(v_unused_2115_);
v_unused_2116_ = lean_ctor_get(v_l_1514_, 3);
lean_dec(v_unused_2116_);
v___x_2103_ = v_l_1514_;
v_isShared_2104_ = v_isSharedCheck_2114_;
goto v_resetjp_2102_;
}
else
{
lean_inc(v_v_2101_);
lean_inc(v_k_2100_);
lean_inc(v_size_2099_);
lean_dec(v_l_1514_);
v___x_2103_ = lean_box(0);
v_isShared_2104_ = v_isSharedCheck_2114_;
goto v_resetjp_2102_;
}
v_resetjp_2102_:
{
lean_object* v_size_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2109_; 
v_size_2105_ = lean_ctor_get(v_r_2098_, 0);
v___x_2106_ = lean_nat_add(v___x_2006_, v_size_2099_);
lean_dec(v_size_2099_);
v___x_2107_ = lean_nat_add(v___x_2006_, v_size_2105_);
if (v_isShared_2104_ == 0)
{
lean_ctor_set(v___x_2103_, 4, v_impl_2005_);
lean_ctor_set(v___x_2103_, 3, v_r_2098_);
lean_ctor_set(v___x_2103_, 2, v_v_1513_);
lean_ctor_set(v___x_2103_, 1, v_k_1512_);
lean_ctor_set(v___x_2103_, 0, v___x_2107_);
v___x_2109_ = v___x_2103_;
goto v_reusejp_2108_;
}
else
{
lean_object* v_reuseFailAlloc_2113_; 
v_reuseFailAlloc_2113_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2113_, 0, v___x_2107_);
lean_ctor_set(v_reuseFailAlloc_2113_, 1, v_k_1512_);
lean_ctor_set(v_reuseFailAlloc_2113_, 2, v_v_1513_);
lean_ctor_set(v_reuseFailAlloc_2113_, 3, v_r_2098_);
lean_ctor_set(v_reuseFailAlloc_2113_, 4, v_impl_2005_);
v___x_2109_ = v_reuseFailAlloc_2113_;
goto v_reusejp_2108_;
}
v_reusejp_2108_:
{
lean_object* v___x_2111_; 
if (v_isShared_1518_ == 0)
{
lean_ctor_set(v___x_1517_, 4, v___x_2109_);
lean_ctor_set(v___x_1517_, 3, v_l_2097_);
lean_ctor_set(v___x_1517_, 2, v_v_2101_);
lean_ctor_set(v___x_1517_, 1, v_k_2100_);
lean_ctor_set(v___x_1517_, 0, v___x_2106_);
v___x_2111_ = v___x_1517_;
goto v_reusejp_2110_;
}
else
{
lean_object* v_reuseFailAlloc_2112_; 
v_reuseFailAlloc_2112_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2112_, 0, v___x_2106_);
lean_ctor_set(v_reuseFailAlloc_2112_, 1, v_k_2100_);
lean_ctor_set(v_reuseFailAlloc_2112_, 2, v_v_2101_);
lean_ctor_set(v_reuseFailAlloc_2112_, 3, v_l_2097_);
lean_ctor_set(v_reuseFailAlloc_2112_, 4, v___x_2109_);
v___x_2111_ = v_reuseFailAlloc_2112_;
goto v_reusejp_2110_;
}
v_reusejp_2110_:
{
return v___x_2111_;
}
}
}
}
else
{
lean_object* v_k_2117_; lean_object* v_v_2118_; lean_object* v___x_2120_; uint8_t v_isShared_2121_; uint8_t v_isSharedCheck_2129_; 
v_k_2117_ = lean_ctor_get(v_l_1514_, 1);
v_v_2118_ = lean_ctor_get(v_l_1514_, 2);
v_isSharedCheck_2129_ = !lean_is_exclusive(v_l_1514_);
if (v_isSharedCheck_2129_ == 0)
{
lean_object* v_unused_2130_; lean_object* v_unused_2131_; lean_object* v_unused_2132_; 
v_unused_2130_ = lean_ctor_get(v_l_1514_, 4);
lean_dec(v_unused_2130_);
v_unused_2131_ = lean_ctor_get(v_l_1514_, 3);
lean_dec(v_unused_2131_);
v_unused_2132_ = lean_ctor_get(v_l_1514_, 0);
lean_dec(v_unused_2132_);
v___x_2120_ = v_l_1514_;
v_isShared_2121_ = v_isSharedCheck_2129_;
goto v_resetjp_2119_;
}
else
{
lean_inc(v_v_2118_);
lean_inc(v_k_2117_);
lean_dec(v_l_1514_);
v___x_2120_ = lean_box(0);
v_isShared_2121_ = v_isSharedCheck_2129_;
goto v_resetjp_2119_;
}
v_resetjp_2119_:
{
lean_object* v___x_2122_; lean_object* v___x_2124_; 
v___x_2122_ = lean_unsigned_to_nat(3u);
if (v_isShared_2121_ == 0)
{
lean_ctor_set(v___x_2120_, 3, v_r_2098_);
lean_ctor_set(v___x_2120_, 2, v_v_1513_);
lean_ctor_set(v___x_2120_, 1, v_k_1512_);
lean_ctor_set(v___x_2120_, 0, v___x_2006_);
v___x_2124_ = v___x_2120_;
goto v_reusejp_2123_;
}
else
{
lean_object* v_reuseFailAlloc_2128_; 
v_reuseFailAlloc_2128_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2128_, 0, v___x_2006_);
lean_ctor_set(v_reuseFailAlloc_2128_, 1, v_k_1512_);
lean_ctor_set(v_reuseFailAlloc_2128_, 2, v_v_1513_);
lean_ctor_set(v_reuseFailAlloc_2128_, 3, v_r_2098_);
lean_ctor_set(v_reuseFailAlloc_2128_, 4, v_r_2098_);
v___x_2124_ = v_reuseFailAlloc_2128_;
goto v_reusejp_2123_;
}
v_reusejp_2123_:
{
lean_object* v___x_2126_; 
if (v_isShared_1518_ == 0)
{
lean_ctor_set(v___x_1517_, 4, v___x_2124_);
lean_ctor_set(v___x_1517_, 3, v_l_2097_);
lean_ctor_set(v___x_1517_, 2, v_v_2118_);
lean_ctor_set(v___x_1517_, 1, v_k_2117_);
lean_ctor_set(v___x_1517_, 0, v___x_2122_);
v___x_2126_ = v___x_1517_;
goto v_reusejp_2125_;
}
else
{
lean_object* v_reuseFailAlloc_2127_; 
v_reuseFailAlloc_2127_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2127_, 0, v___x_2122_);
lean_ctor_set(v_reuseFailAlloc_2127_, 1, v_k_2117_);
lean_ctor_set(v_reuseFailAlloc_2127_, 2, v_v_2118_);
lean_ctor_set(v_reuseFailAlloc_2127_, 3, v_l_2097_);
lean_ctor_set(v_reuseFailAlloc_2127_, 4, v___x_2124_);
v___x_2126_ = v_reuseFailAlloc_2127_;
goto v_reusejp_2125_;
}
v_reusejp_2125_:
{
return v___x_2126_;
}
}
}
}
}
else
{
lean_object* v_r_2133_; 
v_r_2133_ = lean_ctor_get(v_l_1514_, 4);
lean_inc(v_r_2133_);
if (lean_obj_tag(v_r_2133_) == 0)
{
lean_object* v_k_2134_; lean_object* v_v_2135_; lean_object* v___x_2137_; uint8_t v_isShared_2138_; uint8_t v_isSharedCheck_2158_; 
lean_inc(v_l_2097_);
v_k_2134_ = lean_ctor_get(v_l_1514_, 1);
v_v_2135_ = lean_ctor_get(v_l_1514_, 2);
v_isSharedCheck_2158_ = !lean_is_exclusive(v_l_1514_);
if (v_isSharedCheck_2158_ == 0)
{
lean_object* v_unused_2159_; lean_object* v_unused_2160_; lean_object* v_unused_2161_; 
v_unused_2159_ = lean_ctor_get(v_l_1514_, 4);
lean_dec(v_unused_2159_);
v_unused_2160_ = lean_ctor_get(v_l_1514_, 3);
lean_dec(v_unused_2160_);
v_unused_2161_ = lean_ctor_get(v_l_1514_, 0);
lean_dec(v_unused_2161_);
v___x_2137_ = v_l_1514_;
v_isShared_2138_ = v_isSharedCheck_2158_;
goto v_resetjp_2136_;
}
else
{
lean_inc(v_v_2135_);
lean_inc(v_k_2134_);
lean_dec(v_l_1514_);
v___x_2137_ = lean_box(0);
v_isShared_2138_ = v_isSharedCheck_2158_;
goto v_resetjp_2136_;
}
v_resetjp_2136_:
{
lean_object* v_k_2139_; lean_object* v_v_2140_; lean_object* v___x_2142_; uint8_t v_isShared_2143_; uint8_t v_isSharedCheck_2154_; 
v_k_2139_ = lean_ctor_get(v_r_2133_, 1);
v_v_2140_ = lean_ctor_get(v_r_2133_, 2);
v_isSharedCheck_2154_ = !lean_is_exclusive(v_r_2133_);
if (v_isSharedCheck_2154_ == 0)
{
lean_object* v_unused_2155_; lean_object* v_unused_2156_; lean_object* v_unused_2157_; 
v_unused_2155_ = lean_ctor_get(v_r_2133_, 4);
lean_dec(v_unused_2155_);
v_unused_2156_ = lean_ctor_get(v_r_2133_, 3);
lean_dec(v_unused_2156_);
v_unused_2157_ = lean_ctor_get(v_r_2133_, 0);
lean_dec(v_unused_2157_);
v___x_2142_ = v_r_2133_;
v_isShared_2143_ = v_isSharedCheck_2154_;
goto v_resetjp_2141_;
}
else
{
lean_inc(v_v_2140_);
lean_inc(v_k_2139_);
lean_dec(v_r_2133_);
v___x_2142_ = lean_box(0);
v_isShared_2143_ = v_isSharedCheck_2154_;
goto v_resetjp_2141_;
}
v_resetjp_2141_:
{
lean_object* v___x_2144_; lean_object* v___x_2146_; 
v___x_2144_ = lean_unsigned_to_nat(3u);
if (v_isShared_2143_ == 0)
{
lean_ctor_set(v___x_2142_, 4, v_l_2097_);
lean_ctor_set(v___x_2142_, 3, v_l_2097_);
lean_ctor_set(v___x_2142_, 2, v_v_2135_);
lean_ctor_set(v___x_2142_, 1, v_k_2134_);
lean_ctor_set(v___x_2142_, 0, v___x_2006_);
v___x_2146_ = v___x_2142_;
goto v_reusejp_2145_;
}
else
{
lean_object* v_reuseFailAlloc_2153_; 
v_reuseFailAlloc_2153_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2153_, 0, v___x_2006_);
lean_ctor_set(v_reuseFailAlloc_2153_, 1, v_k_2134_);
lean_ctor_set(v_reuseFailAlloc_2153_, 2, v_v_2135_);
lean_ctor_set(v_reuseFailAlloc_2153_, 3, v_l_2097_);
lean_ctor_set(v_reuseFailAlloc_2153_, 4, v_l_2097_);
v___x_2146_ = v_reuseFailAlloc_2153_;
goto v_reusejp_2145_;
}
v_reusejp_2145_:
{
lean_object* v___x_2148_; 
if (v_isShared_2138_ == 0)
{
lean_ctor_set(v___x_2137_, 4, v_l_2097_);
lean_ctor_set(v___x_2137_, 2, v_v_1513_);
lean_ctor_set(v___x_2137_, 1, v_k_1512_);
lean_ctor_set(v___x_2137_, 0, v___x_2006_);
v___x_2148_ = v___x_2137_;
goto v_reusejp_2147_;
}
else
{
lean_object* v_reuseFailAlloc_2152_; 
v_reuseFailAlloc_2152_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2152_, 0, v___x_2006_);
lean_ctor_set(v_reuseFailAlloc_2152_, 1, v_k_1512_);
lean_ctor_set(v_reuseFailAlloc_2152_, 2, v_v_1513_);
lean_ctor_set(v_reuseFailAlloc_2152_, 3, v_l_2097_);
lean_ctor_set(v_reuseFailAlloc_2152_, 4, v_l_2097_);
v___x_2148_ = v_reuseFailAlloc_2152_;
goto v_reusejp_2147_;
}
v_reusejp_2147_:
{
lean_object* v___x_2150_; 
if (v_isShared_1518_ == 0)
{
lean_ctor_set(v___x_1517_, 4, v___x_2148_);
lean_ctor_set(v___x_1517_, 3, v___x_2146_);
lean_ctor_set(v___x_1517_, 2, v_v_2140_);
lean_ctor_set(v___x_1517_, 1, v_k_2139_);
lean_ctor_set(v___x_1517_, 0, v___x_2144_);
v___x_2150_ = v___x_1517_;
goto v_reusejp_2149_;
}
else
{
lean_object* v_reuseFailAlloc_2151_; 
v_reuseFailAlloc_2151_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2151_, 0, v___x_2144_);
lean_ctor_set(v_reuseFailAlloc_2151_, 1, v_k_2139_);
lean_ctor_set(v_reuseFailAlloc_2151_, 2, v_v_2140_);
lean_ctor_set(v_reuseFailAlloc_2151_, 3, v___x_2146_);
lean_ctor_set(v_reuseFailAlloc_2151_, 4, v___x_2148_);
v___x_2150_ = v_reuseFailAlloc_2151_;
goto v_reusejp_2149_;
}
v_reusejp_2149_:
{
return v___x_2150_;
}
}
}
}
}
}
else
{
lean_object* v___x_2162_; lean_object* v___x_2164_; 
v___x_2162_ = lean_unsigned_to_nat(2u);
if (v_isShared_1518_ == 0)
{
lean_ctor_set(v___x_1517_, 4, v_r_2133_);
lean_ctor_set(v___x_1517_, 0, v___x_2162_);
v___x_2164_ = v___x_1517_;
goto v_reusejp_2163_;
}
else
{
lean_object* v_reuseFailAlloc_2165_; 
v_reuseFailAlloc_2165_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2165_, 0, v___x_2162_);
lean_ctor_set(v_reuseFailAlloc_2165_, 1, v_k_1512_);
lean_ctor_set(v_reuseFailAlloc_2165_, 2, v_v_1513_);
lean_ctor_set(v_reuseFailAlloc_2165_, 3, v_l_1514_);
lean_ctor_set(v_reuseFailAlloc_2165_, 4, v_r_2133_);
v___x_2164_ = v_reuseFailAlloc_2165_;
goto v_reusejp_2163_;
}
v_reusejp_2163_:
{
return v___x_2164_;
}
}
}
}
else
{
lean_object* v___x_2167_; 
if (v_isShared_1518_ == 0)
{
lean_ctor_set(v___x_1517_, 4, v_l_1514_);
lean_ctor_set(v___x_1517_, 0, v___x_2006_);
v___x_2167_ = v___x_1517_;
goto v_reusejp_2166_;
}
else
{
lean_object* v_reuseFailAlloc_2168_; 
v_reuseFailAlloc_2168_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2168_, 0, v___x_2006_);
lean_ctor_set(v_reuseFailAlloc_2168_, 1, v_k_1512_);
lean_ctor_set(v_reuseFailAlloc_2168_, 2, v_v_1513_);
lean_ctor_set(v_reuseFailAlloc_2168_, 3, v_l_1514_);
lean_ctor_set(v_reuseFailAlloc_2168_, 4, v_l_1514_);
v___x_2167_ = v_reuseFailAlloc_2168_;
goto v_reusejp_2166_;
}
v_reusejp_2166_:
{
return v___x_2167_;
}
}
}
}
}
}
}
else
{
return v_t_1511_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg___boxed(lean_object* v_k_2171_, lean_object* v_t_2172_){
_start:
{
lean_object* v_res_2173_; 
v_res_2173_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg(v_k_2171_, v_t_2172_);
lean_dec_ref(v_k_2171_);
return v_res_2173_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg___lam__0(lean_object* v_val_2174_, lean_object* v_s_2175_){
_start:
{
lean_object* v_toRingState_2176_; lean_object* v_denoteEntries_2177_; lean_object* v_nextId_2178_; lean_object* v_steps_2179_; lean_object* v_queue_2180_; lean_object* v_basis_2181_; lean_object* v_diseqs_2182_; uint8_t v_recheck_2183_; lean_object* v_invSet_2184_; lean_object* v_powIdentityVarCount_2185_; lean_object* v_numEq0_x3f_2186_; uint8_t v_numEq0Updated_2187_; lean_object* v___x_2189_; uint8_t v_isShared_2190_; uint8_t v_isSharedCheck_2195_; 
v_toRingState_2176_ = lean_ctor_get(v_s_2175_, 0);
v_denoteEntries_2177_ = lean_ctor_get(v_s_2175_, 1);
v_nextId_2178_ = lean_ctor_get(v_s_2175_, 2);
v_steps_2179_ = lean_ctor_get(v_s_2175_, 3);
v_queue_2180_ = lean_ctor_get(v_s_2175_, 4);
v_basis_2181_ = lean_ctor_get(v_s_2175_, 5);
v_diseqs_2182_ = lean_ctor_get(v_s_2175_, 6);
v_recheck_2183_ = lean_ctor_get_uint8(v_s_2175_, sizeof(void*)*10);
v_invSet_2184_ = lean_ctor_get(v_s_2175_, 7);
v_powIdentityVarCount_2185_ = lean_ctor_get(v_s_2175_, 8);
v_numEq0_x3f_2186_ = lean_ctor_get(v_s_2175_, 9);
v_numEq0Updated_2187_ = lean_ctor_get_uint8(v_s_2175_, sizeof(void*)*10 + 1);
v_isSharedCheck_2195_ = !lean_is_exclusive(v_s_2175_);
if (v_isSharedCheck_2195_ == 0)
{
v___x_2189_ = v_s_2175_;
v_isShared_2190_ = v_isSharedCheck_2195_;
goto v_resetjp_2188_;
}
else
{
lean_inc(v_numEq0_x3f_2186_);
lean_inc(v_powIdentityVarCount_2185_);
lean_inc(v_invSet_2184_);
lean_inc(v_diseqs_2182_);
lean_inc(v_basis_2181_);
lean_inc(v_queue_2180_);
lean_inc(v_steps_2179_);
lean_inc(v_nextId_2178_);
lean_inc(v_denoteEntries_2177_);
lean_inc(v_toRingState_2176_);
lean_dec(v_s_2175_);
v___x_2189_ = lean_box(0);
v_isShared_2190_ = v_isSharedCheck_2195_;
goto v_resetjp_2188_;
}
v_resetjp_2188_:
{
lean_object* v___x_2191_; lean_object* v___x_2193_; 
v___x_2191_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg(v_val_2174_, v_queue_2180_);
if (v_isShared_2190_ == 0)
{
lean_ctor_set(v___x_2189_, 4, v___x_2191_);
v___x_2193_ = v___x_2189_;
goto v_reusejp_2192_;
}
else
{
lean_object* v_reuseFailAlloc_2194_; 
v_reuseFailAlloc_2194_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v_reuseFailAlloc_2194_, 0, v_toRingState_2176_);
lean_ctor_set(v_reuseFailAlloc_2194_, 1, v_denoteEntries_2177_);
lean_ctor_set(v_reuseFailAlloc_2194_, 2, v_nextId_2178_);
lean_ctor_set(v_reuseFailAlloc_2194_, 3, v_steps_2179_);
lean_ctor_set(v_reuseFailAlloc_2194_, 4, v___x_2191_);
lean_ctor_set(v_reuseFailAlloc_2194_, 5, v_basis_2181_);
lean_ctor_set(v_reuseFailAlloc_2194_, 6, v_diseqs_2182_);
lean_ctor_set(v_reuseFailAlloc_2194_, 7, v_invSet_2184_);
lean_ctor_set(v_reuseFailAlloc_2194_, 8, v_powIdentityVarCount_2185_);
lean_ctor_set(v_reuseFailAlloc_2194_, 9, v_numEq0_x3f_2186_);
lean_ctor_set_uint8(v_reuseFailAlloc_2194_, sizeof(void*)*10, v_recheck_2183_);
lean_ctor_set_uint8(v_reuseFailAlloc_2194_, sizeof(void*)*10 + 1, v_numEq0Updated_2187_);
v___x_2193_ = v_reuseFailAlloc_2194_;
goto v_reusejp_2192_;
}
v_reusejp_2192_:
{
return v___x_2193_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg___lam__0___boxed(lean_object* v_val_2196_, lean_object* v_s_2197_){
_start:
{
lean_object* v_res_2198_; 
v_res_2198_ = l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg___lam__0(v_val_2196_, v_s_2197_);
lean_dec_ref(v_val_2196_);
return v_res_2198_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg(lean_object* v_a_2199_, lean_object* v_a_2200_, lean_object* v_a_2201_){
_start:
{
lean_object* v___x_2203_; 
v___x_2203_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v_a_2199_, v_a_2200_, v_a_2201_);
if (lean_obj_tag(v___x_2203_) == 0)
{
lean_object* v_a_2204_; lean_object* v___x_2206_; uint8_t v_isShared_2207_; uint8_t v_isSharedCheck_2243_; 
v_a_2204_ = lean_ctor_get(v___x_2203_, 0);
v_isSharedCheck_2243_ = !lean_is_exclusive(v___x_2203_);
if (v_isSharedCheck_2243_ == 0)
{
v___x_2206_ = v___x_2203_;
v_isShared_2207_ = v_isSharedCheck_2243_;
goto v_resetjp_2205_;
}
else
{
lean_inc(v_a_2204_);
lean_dec(v___x_2203_);
v___x_2206_ = lean_box(0);
v_isShared_2207_ = v_isSharedCheck_2243_;
goto v_resetjp_2205_;
}
v_resetjp_2205_:
{
lean_object* v_queue_2208_; lean_object* v___x_2209_; 
v_queue_2208_ = lean_ctor_get(v_a_2204_, 4);
lean_inc(v_queue_2208_);
lean_dec(v_a_2204_);
v___x_2209_ = l_Std_DTreeMap_Internal_Impl_minKey_x3f___redArg(v_queue_2208_);
lean_dec(v_queue_2208_);
if (lean_obj_tag(v___x_2209_) == 1)
{
lean_object* v_val_2210_; lean_object* v___f_2211_; lean_object* v___x_2212_; 
lean_del_object(v___x_2206_);
v_val_2210_ = lean_ctor_get(v___x_2209_, 0);
lean_inc(v_val_2210_);
v___f_2211_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2211_, 0, v_val_2210_);
v___x_2212_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(v___f_2211_, v_a_2199_, v_a_2200_);
if (lean_obj_tag(v___x_2212_) == 0)
{
lean_object* v___x_2213_; lean_object* v___x_2214_; 
lean_dec_ref_known(v___x_2212_, 1);
v___x_2213_ = lean_unsigned_to_nat(1u);
v___x_2214_ = l_Lean_Meta_Grind_Arith_CommRing_incSteps___redArg(v___x_2213_, v_a_2200_);
if (lean_obj_tag(v___x_2214_) == 0)
{
lean_object* v___x_2216_; uint8_t v_isShared_2217_; uint8_t v_isSharedCheck_2221_; 
v_isSharedCheck_2221_ = !lean_is_exclusive(v___x_2214_);
if (v_isSharedCheck_2221_ == 0)
{
lean_object* v_unused_2222_; 
v_unused_2222_ = lean_ctor_get(v___x_2214_, 0);
lean_dec(v_unused_2222_);
v___x_2216_ = v___x_2214_;
v_isShared_2217_ = v_isSharedCheck_2221_;
goto v_resetjp_2215_;
}
else
{
lean_dec(v___x_2214_);
v___x_2216_ = lean_box(0);
v_isShared_2217_ = v_isSharedCheck_2221_;
goto v_resetjp_2215_;
}
v_resetjp_2215_:
{
lean_object* v___x_2219_; 
if (v_isShared_2217_ == 0)
{
lean_ctor_set(v___x_2216_, 0, v___x_2209_);
v___x_2219_ = v___x_2216_;
goto v_reusejp_2218_;
}
else
{
lean_object* v_reuseFailAlloc_2220_; 
v_reuseFailAlloc_2220_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2220_, 0, v___x_2209_);
v___x_2219_ = v_reuseFailAlloc_2220_;
goto v_reusejp_2218_;
}
v_reusejp_2218_:
{
return v___x_2219_;
}
}
}
else
{
lean_object* v_a_2223_; lean_object* v___x_2225_; uint8_t v_isShared_2226_; uint8_t v_isSharedCheck_2230_; 
lean_dec_ref_known(v___x_2209_, 1);
v_a_2223_ = lean_ctor_get(v___x_2214_, 0);
v_isSharedCheck_2230_ = !lean_is_exclusive(v___x_2214_);
if (v_isSharedCheck_2230_ == 0)
{
v___x_2225_ = v___x_2214_;
v_isShared_2226_ = v_isSharedCheck_2230_;
goto v_resetjp_2224_;
}
else
{
lean_inc(v_a_2223_);
lean_dec(v___x_2214_);
v___x_2225_ = lean_box(0);
v_isShared_2226_ = v_isSharedCheck_2230_;
goto v_resetjp_2224_;
}
v_resetjp_2224_:
{
lean_object* v___x_2228_; 
if (v_isShared_2226_ == 0)
{
v___x_2228_ = v___x_2225_;
goto v_reusejp_2227_;
}
else
{
lean_object* v_reuseFailAlloc_2229_; 
v_reuseFailAlloc_2229_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2229_, 0, v_a_2223_);
v___x_2228_ = v_reuseFailAlloc_2229_;
goto v_reusejp_2227_;
}
v_reusejp_2227_:
{
return v___x_2228_;
}
}
}
}
else
{
lean_object* v_a_2231_; lean_object* v___x_2233_; uint8_t v_isShared_2234_; uint8_t v_isSharedCheck_2238_; 
lean_dec_ref_known(v___x_2209_, 1);
v_a_2231_ = lean_ctor_get(v___x_2212_, 0);
v_isSharedCheck_2238_ = !lean_is_exclusive(v___x_2212_);
if (v_isSharedCheck_2238_ == 0)
{
v___x_2233_ = v___x_2212_;
v_isShared_2234_ = v_isSharedCheck_2238_;
goto v_resetjp_2232_;
}
else
{
lean_inc(v_a_2231_);
lean_dec(v___x_2212_);
v___x_2233_ = lean_box(0);
v_isShared_2234_ = v_isSharedCheck_2238_;
goto v_resetjp_2232_;
}
v_resetjp_2232_:
{
lean_object* v___x_2236_; 
if (v_isShared_2234_ == 0)
{
v___x_2236_ = v___x_2233_;
goto v_reusejp_2235_;
}
else
{
lean_object* v_reuseFailAlloc_2237_; 
v_reuseFailAlloc_2237_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2237_, 0, v_a_2231_);
v___x_2236_ = v_reuseFailAlloc_2237_;
goto v_reusejp_2235_;
}
v_reusejp_2235_:
{
return v___x_2236_;
}
}
}
}
else
{
lean_object* v___x_2239_; lean_object* v___x_2241_; 
lean_dec(v___x_2209_);
v___x_2239_ = lean_box(0);
if (v_isShared_2207_ == 0)
{
lean_ctor_set(v___x_2206_, 0, v___x_2239_);
v___x_2241_ = v___x_2206_;
goto v_reusejp_2240_;
}
else
{
lean_object* v_reuseFailAlloc_2242_; 
v_reuseFailAlloc_2242_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2242_, 0, v___x_2239_);
v___x_2241_ = v_reuseFailAlloc_2242_;
goto v_reusejp_2240_;
}
v_reusejp_2240_:
{
return v___x_2241_;
}
}
}
}
else
{
lean_object* v_a_2244_; lean_object* v___x_2246_; uint8_t v_isShared_2247_; uint8_t v_isSharedCheck_2251_; 
v_a_2244_ = lean_ctor_get(v___x_2203_, 0);
v_isSharedCheck_2251_ = !lean_is_exclusive(v___x_2203_);
if (v_isSharedCheck_2251_ == 0)
{
v___x_2246_ = v___x_2203_;
v_isShared_2247_ = v_isSharedCheck_2251_;
goto v_resetjp_2245_;
}
else
{
lean_inc(v_a_2244_);
lean_dec(v___x_2203_);
v___x_2246_ = lean_box(0);
v_isShared_2247_ = v_isSharedCheck_2251_;
goto v_resetjp_2245_;
}
v_resetjp_2245_:
{
lean_object* v___x_2249_; 
if (v_isShared_2247_ == 0)
{
v___x_2249_ = v___x_2246_;
goto v_reusejp_2248_;
}
else
{
lean_object* v_reuseFailAlloc_2250_; 
v_reuseFailAlloc_2250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2250_, 0, v_a_2244_);
v___x_2249_ = v_reuseFailAlloc_2250_;
goto v_reusejp_2248_;
}
v_reusejp_2248_:
{
return v___x_2249_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg___boxed(lean_object* v_a_2252_, lean_object* v_a_2253_, lean_object* v_a_2254_, lean_object* v_a_2255_){
_start:
{
lean_object* v_res_2256_; 
v_res_2256_ = l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg(v_a_2252_, v_a_2253_, v_a_2254_);
lean_dec_ref(v_a_2254_);
lean_dec(v_a_2253_);
lean_dec_ref(v_a_2252_);
return v_res_2256_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f(lean_object* v_a_2257_, lean_object* v_a_2258_, lean_object* v_a_2259_, lean_object* v_a_2260_, lean_object* v_a_2261_, lean_object* v_a_2262_, lean_object* v_a_2263_, lean_object* v_a_2264_, lean_object* v_a_2265_, lean_object* v_a_2266_, lean_object* v_a_2267_){
_start:
{
lean_object* v___x_2269_; 
v___x_2269_ = l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg(v_a_2257_, v_a_2258_, v_a_2266_);
return v___x_2269_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___boxed(lean_object* v_a_2270_, lean_object* v_a_2271_, lean_object* v_a_2272_, lean_object* v_a_2273_, lean_object* v_a_2274_, lean_object* v_a_2275_, lean_object* v_a_2276_, lean_object* v_a_2277_, lean_object* v_a_2278_, lean_object* v_a_2279_, lean_object* v_a_2280_, lean_object* v_a_2281_){
_start:
{
lean_object* v_res_2282_; 
v_res_2282_ = l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f(v_a_2270_, v_a_2271_, v_a_2272_, v_a_2273_, v_a_2274_, v_a_2275_, v_a_2276_, v_a_2277_, v_a_2278_, v_a_2279_, v_a_2280_);
lean_dec(v_a_2280_);
lean_dec_ref(v_a_2279_);
lean_dec(v_a_2278_);
lean_dec_ref(v_a_2277_);
lean_dec(v_a_2276_);
lean_dec_ref(v_a_2275_);
lean_dec(v_a_2274_);
lean_dec_ref(v_a_2273_);
lean_dec(v_a_2272_);
lean_dec(v_a_2271_);
lean_dec_ref(v_a_2270_);
return v_res_2282_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0(lean_object* v_00_u03b2_2283_, lean_object* v_k_2284_, lean_object* v_t_2285_, lean_object* v_h_2286_){
_start:
{
lean_object* v___x_2287_; 
v___x_2287_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg(v_k_2284_, v_t_2285_);
return v___x_2287_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___boxed(lean_object* v_00_u03b2_2288_, lean_object* v_k_2289_, lean_object* v_t_2290_, lean_object* v_h_2291_){
_start:
{
lean_object* v_res_2292_; 
v_res_2292_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0(v_00_u03b2_2288_, v_k_2289_, v_t_2290_, v_h_2291_);
lean_dec_ref(v_k_2289_);
return v_res_2292_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_x_2293_, lean_object* v_x_2294_, lean_object* v_x_2295_, lean_object* v_x_2296_){
_start:
{
lean_object* v_ks_2297_; lean_object* v_vs_2298_; lean_object* v___x_2300_; uint8_t v_isShared_2301_; uint8_t v_isSharedCheck_2324_; 
v_ks_2297_ = lean_ctor_get(v_x_2293_, 0);
v_vs_2298_ = lean_ctor_get(v_x_2293_, 1);
v_isSharedCheck_2324_ = !lean_is_exclusive(v_x_2293_);
if (v_isSharedCheck_2324_ == 0)
{
v___x_2300_ = v_x_2293_;
v_isShared_2301_ = v_isSharedCheck_2324_;
goto v_resetjp_2299_;
}
else
{
lean_inc(v_vs_2298_);
lean_inc(v_ks_2297_);
lean_dec(v_x_2293_);
v___x_2300_ = lean_box(0);
v_isShared_2301_ = v_isSharedCheck_2324_;
goto v_resetjp_2299_;
}
v_resetjp_2299_:
{
lean_object* v___x_2302_; uint8_t v___x_2303_; 
v___x_2302_ = lean_array_get_size(v_ks_2297_);
v___x_2303_ = lean_nat_dec_lt(v_x_2294_, v___x_2302_);
if (v___x_2303_ == 0)
{
lean_object* v___x_2304_; lean_object* v___x_2305_; lean_object* v___x_2307_; 
lean_dec(v_x_2294_);
v___x_2304_ = lean_array_push(v_ks_2297_, v_x_2295_);
v___x_2305_ = lean_array_push(v_vs_2298_, v_x_2296_);
if (v_isShared_2301_ == 0)
{
lean_ctor_set(v___x_2300_, 1, v___x_2305_);
lean_ctor_set(v___x_2300_, 0, v___x_2304_);
v___x_2307_ = v___x_2300_;
goto v_reusejp_2306_;
}
else
{
lean_object* v_reuseFailAlloc_2308_; 
v_reuseFailAlloc_2308_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2308_, 0, v___x_2304_);
lean_ctor_set(v_reuseFailAlloc_2308_, 1, v___x_2305_);
v___x_2307_ = v_reuseFailAlloc_2308_;
goto v_reusejp_2306_;
}
v_reusejp_2306_:
{
return v___x_2307_;
}
}
else
{
lean_object* v_k_x27_2309_; size_t v___x_2310_; size_t v___x_2311_; uint8_t v___x_2312_; 
v_k_x27_2309_ = lean_array_fget_borrowed(v_ks_2297_, v_x_2294_);
v___x_2310_ = lean_ptr_addr(v_x_2295_);
v___x_2311_ = lean_ptr_addr(v_k_x27_2309_);
v___x_2312_ = lean_usize_dec_eq(v___x_2310_, v___x_2311_);
if (v___x_2312_ == 0)
{
lean_object* v___x_2314_; 
if (v_isShared_2301_ == 0)
{
v___x_2314_ = v___x_2300_;
goto v_reusejp_2313_;
}
else
{
lean_object* v_reuseFailAlloc_2318_; 
v_reuseFailAlloc_2318_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2318_, 0, v_ks_2297_);
lean_ctor_set(v_reuseFailAlloc_2318_, 1, v_vs_2298_);
v___x_2314_ = v_reuseFailAlloc_2318_;
goto v_reusejp_2313_;
}
v_reusejp_2313_:
{
lean_object* v___x_2315_; lean_object* v___x_2316_; 
v___x_2315_ = lean_unsigned_to_nat(1u);
v___x_2316_ = lean_nat_add(v_x_2294_, v___x_2315_);
lean_dec(v_x_2294_);
v_x_2293_ = v___x_2314_;
v_x_2294_ = v___x_2316_;
goto _start;
}
}
else
{
lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2322_; 
v___x_2319_ = lean_array_fset(v_ks_2297_, v_x_2294_, v_x_2295_);
v___x_2320_ = lean_array_fset(v_vs_2298_, v_x_2294_, v_x_2296_);
lean_dec(v_x_2294_);
if (v_isShared_2301_ == 0)
{
lean_ctor_set(v___x_2300_, 1, v___x_2320_);
lean_ctor_set(v___x_2300_, 0, v___x_2319_);
v___x_2322_ = v___x_2300_;
goto v_reusejp_2321_;
}
else
{
lean_object* v_reuseFailAlloc_2323_; 
v_reuseFailAlloc_2323_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2323_, 0, v___x_2319_);
lean_ctor_set(v_reuseFailAlloc_2323_, 1, v___x_2320_);
v___x_2322_ = v_reuseFailAlloc_2323_;
goto v_reusejp_2321_;
}
v_reusejp_2321_:
{
return v___x_2322_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1___redArg(lean_object* v_n_2325_, lean_object* v_k_2326_, lean_object* v_v_2327_){
_start:
{
lean_object* v___x_2328_; lean_object* v___x_2329_; 
v___x_2328_ = lean_unsigned_to_nat(0u);
v___x_2329_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1_spec__2___redArg(v_n_2325_, v___x_2328_, v_k_2326_, v_v_2327_);
return v___x_2329_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_2330_; 
v___x_2330_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_2330_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg(lean_object* v_x_2331_, size_t v_x_2332_, size_t v_x_2333_, lean_object* v_x_2334_, lean_object* v_x_2335_){
_start:
{
if (lean_obj_tag(v_x_2331_) == 0)
{
lean_object* v_es_2336_; size_t v___x_2337_; size_t v___x_2338_; lean_object* v_j_2339_; lean_object* v___x_2340_; uint8_t v___x_2341_; 
v_es_2336_ = lean_ctor_get(v_x_2331_, 0);
v___x_2337_ = ((size_t)31ULL);
v___x_2338_ = lean_usize_land(v_x_2332_, v___x_2337_);
v_j_2339_ = lean_usize_to_nat(v___x_2338_);
v___x_2340_ = lean_array_get_size(v_es_2336_);
v___x_2341_ = lean_nat_dec_lt(v_j_2339_, v___x_2340_);
if (v___x_2341_ == 0)
{
lean_dec(v_j_2339_);
lean_dec(v_x_2335_);
lean_dec_ref(v_x_2334_);
return v_x_2331_;
}
else
{
lean_object* v___x_2343_; uint8_t v_isShared_2344_; uint8_t v_isSharedCheck_2382_; 
lean_inc_ref(v_es_2336_);
v_isSharedCheck_2382_ = !lean_is_exclusive(v_x_2331_);
if (v_isSharedCheck_2382_ == 0)
{
lean_object* v_unused_2383_; 
v_unused_2383_ = lean_ctor_get(v_x_2331_, 0);
lean_dec(v_unused_2383_);
v___x_2343_ = v_x_2331_;
v_isShared_2344_ = v_isSharedCheck_2382_;
goto v_resetjp_2342_;
}
else
{
lean_dec(v_x_2331_);
v___x_2343_ = lean_box(0);
v_isShared_2344_ = v_isSharedCheck_2382_;
goto v_resetjp_2342_;
}
v_resetjp_2342_:
{
lean_object* v_v_2345_; lean_object* v___x_2346_; lean_object* v_xs_x27_2347_; lean_object* v___y_2349_; 
v_v_2345_ = lean_array_fget(v_es_2336_, v_j_2339_);
v___x_2346_ = lean_box(0);
v_xs_x27_2347_ = lean_array_fset(v_es_2336_, v_j_2339_, v___x_2346_);
switch(lean_obj_tag(v_v_2345_))
{
case 0:
{
lean_object* v_key_2354_; lean_object* v_val_2355_; lean_object* v___x_2357_; uint8_t v_isShared_2358_; uint8_t v_isSharedCheck_2367_; 
v_key_2354_ = lean_ctor_get(v_v_2345_, 0);
v_val_2355_ = lean_ctor_get(v_v_2345_, 1);
v_isSharedCheck_2367_ = !lean_is_exclusive(v_v_2345_);
if (v_isSharedCheck_2367_ == 0)
{
v___x_2357_ = v_v_2345_;
v_isShared_2358_ = v_isSharedCheck_2367_;
goto v_resetjp_2356_;
}
else
{
lean_inc(v_val_2355_);
lean_inc(v_key_2354_);
lean_dec(v_v_2345_);
v___x_2357_ = lean_box(0);
v_isShared_2358_ = v_isSharedCheck_2367_;
goto v_resetjp_2356_;
}
v_resetjp_2356_:
{
size_t v___x_2359_; size_t v___x_2360_; uint8_t v___x_2361_; 
v___x_2359_ = lean_ptr_addr(v_x_2334_);
v___x_2360_ = lean_ptr_addr(v_key_2354_);
v___x_2361_ = lean_usize_dec_eq(v___x_2359_, v___x_2360_);
if (v___x_2361_ == 0)
{
lean_object* v___x_2362_; lean_object* v___x_2363_; 
lean_del_object(v___x_2357_);
v___x_2362_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_2354_, v_val_2355_, v_x_2334_, v_x_2335_);
v___x_2363_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2363_, 0, v___x_2362_);
v___y_2349_ = v___x_2363_;
goto v___jp_2348_;
}
else
{
lean_object* v___x_2365_; 
lean_dec(v_val_2355_);
lean_dec(v_key_2354_);
if (v_isShared_2358_ == 0)
{
lean_ctor_set(v___x_2357_, 1, v_x_2335_);
lean_ctor_set(v___x_2357_, 0, v_x_2334_);
v___x_2365_ = v___x_2357_;
goto v_reusejp_2364_;
}
else
{
lean_object* v_reuseFailAlloc_2366_; 
v_reuseFailAlloc_2366_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2366_, 0, v_x_2334_);
lean_ctor_set(v_reuseFailAlloc_2366_, 1, v_x_2335_);
v___x_2365_ = v_reuseFailAlloc_2366_;
goto v_reusejp_2364_;
}
v_reusejp_2364_:
{
v___y_2349_ = v___x_2365_;
goto v___jp_2348_;
}
}
}
}
case 1:
{
lean_object* v_node_2368_; lean_object* v___x_2370_; uint8_t v_isShared_2371_; uint8_t v_isSharedCheck_2380_; 
v_node_2368_ = lean_ctor_get(v_v_2345_, 0);
v_isSharedCheck_2380_ = !lean_is_exclusive(v_v_2345_);
if (v_isSharedCheck_2380_ == 0)
{
v___x_2370_ = v_v_2345_;
v_isShared_2371_ = v_isSharedCheck_2380_;
goto v_resetjp_2369_;
}
else
{
lean_inc(v_node_2368_);
lean_dec(v_v_2345_);
v___x_2370_ = lean_box(0);
v_isShared_2371_ = v_isSharedCheck_2380_;
goto v_resetjp_2369_;
}
v_resetjp_2369_:
{
size_t v___x_2372_; size_t v___x_2373_; size_t v___x_2374_; size_t v___x_2375_; lean_object* v___x_2376_; lean_object* v___x_2378_; 
v___x_2372_ = ((size_t)5ULL);
v___x_2373_ = lean_usize_shift_right(v_x_2332_, v___x_2372_);
v___x_2374_ = ((size_t)1ULL);
v___x_2375_ = lean_usize_add(v_x_2333_, v___x_2374_);
v___x_2376_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg(v_node_2368_, v___x_2373_, v___x_2375_, v_x_2334_, v_x_2335_);
if (v_isShared_2371_ == 0)
{
lean_ctor_set(v___x_2370_, 0, v___x_2376_);
v___x_2378_ = v___x_2370_;
goto v_reusejp_2377_;
}
else
{
lean_object* v_reuseFailAlloc_2379_; 
v_reuseFailAlloc_2379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2379_, 0, v___x_2376_);
v___x_2378_ = v_reuseFailAlloc_2379_;
goto v_reusejp_2377_;
}
v_reusejp_2377_:
{
v___y_2349_ = v___x_2378_;
goto v___jp_2348_;
}
}
}
default: 
{
lean_object* v___x_2381_; 
v___x_2381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2381_, 0, v_x_2334_);
lean_ctor_set(v___x_2381_, 1, v_x_2335_);
v___y_2349_ = v___x_2381_;
goto v___jp_2348_;
}
}
v___jp_2348_:
{
lean_object* v___x_2350_; lean_object* v___x_2352_; 
v___x_2350_ = lean_array_fset(v_xs_x27_2347_, v_j_2339_, v___y_2349_);
lean_dec(v_j_2339_);
if (v_isShared_2344_ == 0)
{
lean_ctor_set(v___x_2343_, 0, v___x_2350_);
v___x_2352_ = v___x_2343_;
goto v_reusejp_2351_;
}
else
{
lean_object* v_reuseFailAlloc_2353_; 
v_reuseFailAlloc_2353_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2353_, 0, v___x_2350_);
v___x_2352_ = v_reuseFailAlloc_2353_;
goto v_reusejp_2351_;
}
v_reusejp_2351_:
{
return v___x_2352_;
}
}
}
}
}
else
{
lean_object* v_ks_2384_; lean_object* v_vs_2385_; lean_object* v___x_2387_; uint8_t v_isShared_2388_; uint8_t v_isSharedCheck_2403_; 
v_ks_2384_ = lean_ctor_get(v_x_2331_, 0);
v_vs_2385_ = lean_ctor_get(v_x_2331_, 1);
v_isSharedCheck_2403_ = !lean_is_exclusive(v_x_2331_);
if (v_isSharedCheck_2403_ == 0)
{
v___x_2387_ = v_x_2331_;
v_isShared_2388_ = v_isSharedCheck_2403_;
goto v_resetjp_2386_;
}
else
{
lean_inc(v_vs_2385_);
lean_inc(v_ks_2384_);
lean_dec(v_x_2331_);
v___x_2387_ = lean_box(0);
v_isShared_2388_ = v_isSharedCheck_2403_;
goto v_resetjp_2386_;
}
v_resetjp_2386_:
{
lean_object* v___x_2390_; 
if (v_isShared_2388_ == 0)
{
v___x_2390_ = v___x_2387_;
goto v_reusejp_2389_;
}
else
{
lean_object* v_reuseFailAlloc_2402_; 
v_reuseFailAlloc_2402_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2402_, 0, v_ks_2384_);
lean_ctor_set(v_reuseFailAlloc_2402_, 1, v_vs_2385_);
v___x_2390_ = v_reuseFailAlloc_2402_;
goto v_reusejp_2389_;
}
v_reusejp_2389_:
{
lean_object* v_newNode_2391_; size_t v___x_2392_; uint8_t v___x_2393_; 
v_newNode_2391_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1___redArg(v___x_2390_, v_x_2334_, v_x_2335_);
v___x_2392_ = ((size_t)7ULL);
v___x_2393_ = lean_usize_dec_le(v___x_2392_, v_x_2333_);
if (v___x_2393_ == 0)
{
lean_object* v___x_2394_; lean_object* v___x_2395_; uint8_t v___x_2396_; 
v___x_2394_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_2391_);
v___x_2395_ = lean_unsigned_to_nat(4u);
v___x_2396_ = lean_nat_dec_lt(v___x_2394_, v___x_2395_);
lean_dec(v___x_2394_);
if (v___x_2396_ == 0)
{
lean_object* v_ks_2397_; lean_object* v_vs_2398_; lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; 
v_ks_2397_ = lean_ctor_get(v_newNode_2391_, 0);
lean_inc_ref(v_ks_2397_);
v_vs_2398_ = lean_ctor_get(v_newNode_2391_, 1);
lean_inc_ref(v_vs_2398_);
lean_dec_ref(v_newNode_2391_);
v___x_2399_ = lean_unsigned_to_nat(0u);
v___x_2400_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg___closed__0);
v___x_2401_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2___redArg(v_x_2333_, v_ks_2397_, v_vs_2398_, v___x_2399_, v___x_2400_);
lean_dec_ref(v_vs_2398_);
lean_dec_ref(v_ks_2397_);
return v___x_2401_;
}
else
{
return v_newNode_2391_;
}
}
else
{
return v_newNode_2391_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2___redArg(size_t v_depth_2404_, lean_object* v_keys_2405_, lean_object* v_vals_2406_, lean_object* v_i_2407_, lean_object* v_entries_2408_){
_start:
{
lean_object* v___x_2409_; uint8_t v___x_2410_; 
v___x_2409_ = lean_array_get_size(v_keys_2405_);
v___x_2410_ = lean_nat_dec_lt(v_i_2407_, v___x_2409_);
if (v___x_2410_ == 0)
{
lean_dec(v_i_2407_);
return v_entries_2408_;
}
else
{
lean_object* v_k_2411_; lean_object* v_v_2412_; size_t v___x_2413_; size_t v___x_2414_; size_t v___x_2415_; uint64_t v___x_2416_; size_t v_h_2417_; size_t v___x_2418_; lean_object* v___x_2419_; size_t v___x_2420_; size_t v___x_2421_; size_t v___x_2422_; size_t v_h_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; 
v_k_2411_ = lean_array_fget_borrowed(v_keys_2405_, v_i_2407_);
v_v_2412_ = lean_array_fget_borrowed(v_vals_2406_, v_i_2407_);
v___x_2413_ = lean_ptr_addr(v_k_2411_);
v___x_2414_ = ((size_t)3ULL);
v___x_2415_ = lean_usize_shift_right(v___x_2413_, v___x_2414_);
v___x_2416_ = lean_usize_to_uint64(v___x_2415_);
v_h_2417_ = lean_uint64_to_usize(v___x_2416_);
v___x_2418_ = ((size_t)5ULL);
v___x_2419_ = lean_unsigned_to_nat(1u);
v___x_2420_ = ((size_t)1ULL);
v___x_2421_ = lean_usize_sub(v_depth_2404_, v___x_2420_);
v___x_2422_ = lean_usize_mul(v___x_2418_, v___x_2421_);
v_h_2423_ = lean_usize_shift_right(v_h_2417_, v___x_2422_);
v___x_2424_ = lean_nat_add(v_i_2407_, v___x_2419_);
lean_dec(v_i_2407_);
lean_inc(v_v_2412_);
lean_inc(v_k_2411_);
v___x_2425_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg(v_entries_2408_, v_h_2423_, v_depth_2404_, v_k_2411_, v_v_2412_);
v_i_2407_ = v___x_2424_;
v_entries_2408_ = v___x_2425_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_2427_, lean_object* v_keys_2428_, lean_object* v_vals_2429_, lean_object* v_i_2430_, lean_object* v_entries_2431_){
_start:
{
size_t v_depth_boxed_2432_; lean_object* v_res_2433_; 
v_depth_boxed_2432_ = lean_unbox_usize(v_depth_2427_);
lean_dec(v_depth_2427_);
v_res_2433_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2___redArg(v_depth_boxed_2432_, v_keys_2428_, v_vals_2429_, v_i_2430_, v_entries_2431_);
lean_dec_ref(v_vals_2429_);
lean_dec_ref(v_keys_2428_);
return v_res_2433_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg___boxed(lean_object* v_x_2434_, lean_object* v_x_2435_, lean_object* v_x_2436_, lean_object* v_x_2437_, lean_object* v_x_2438_){
_start:
{
size_t v_x_6465__boxed_2439_; size_t v_x_6466__boxed_2440_; lean_object* v_res_2441_; 
v_x_6465__boxed_2439_ = lean_unbox_usize(v_x_2435_);
lean_dec(v_x_2435_);
v_x_6466__boxed_2440_ = lean_unbox_usize(v_x_2436_);
lean_dec(v_x_2436_);
v_res_2441_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg(v_x_2434_, v_x_6465__boxed_2439_, v_x_6466__boxed_2440_, v_x_2437_, v_x_2438_);
return v_res_2441_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0___redArg(lean_object* v_x_2442_, lean_object* v_x_2443_, lean_object* v_x_2444_){
_start:
{
size_t v___x_2445_; size_t v___x_2446_; size_t v___x_2447_; uint64_t v___x_2448_; size_t v___x_2449_; size_t v___x_2450_; lean_object* v___x_2451_; 
v___x_2445_ = lean_ptr_addr(v_x_2443_);
v___x_2446_ = ((size_t)3ULL);
v___x_2447_ = lean_usize_shift_right(v___x_2445_, v___x_2446_);
v___x_2448_ = lean_usize_to_uint64(v___x_2447_);
v___x_2449_ = lean_uint64_to_usize(v___x_2448_);
v___x_2450_ = ((size_t)1ULL);
v___x_2451_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg(v_x_2442_, v___x_2449_, v___x_2450_, v_x_2443_, v_x_2444_);
return v___x_2451_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___lam__0(lean_object* v_e_2452_, lean_object* v_ringId_2453_, lean_object* v_s_2454_){
_start:
{
lean_object* v_rings_2455_; lean_object* v_exprToRingId_2456_; lean_object* v_semirings_2457_; lean_object* v_exprToSemiringId_2458_; lean_object* v_ncRings_2459_; lean_object* v_exprToNCRingId_2460_; lean_object* v_ncSemirings_2461_; lean_object* v_exprToNCSemiringId_2462_; lean_object* v_steps_2463_; uint8_t v_reportedMaxDegreeIssue_2464_; lean_object* v___x_2466_; uint8_t v_isShared_2467_; uint8_t v_isSharedCheck_2472_; 
v_rings_2455_ = lean_ctor_get(v_s_2454_, 0);
v_exprToRingId_2456_ = lean_ctor_get(v_s_2454_, 1);
v_semirings_2457_ = lean_ctor_get(v_s_2454_, 2);
v_exprToSemiringId_2458_ = lean_ctor_get(v_s_2454_, 3);
v_ncRings_2459_ = lean_ctor_get(v_s_2454_, 4);
v_exprToNCRingId_2460_ = lean_ctor_get(v_s_2454_, 5);
v_ncSemirings_2461_ = lean_ctor_get(v_s_2454_, 6);
v_exprToNCSemiringId_2462_ = lean_ctor_get(v_s_2454_, 7);
v_steps_2463_ = lean_ctor_get(v_s_2454_, 8);
v_reportedMaxDegreeIssue_2464_ = lean_ctor_get_uint8(v_s_2454_, sizeof(void*)*9);
v_isSharedCheck_2472_ = !lean_is_exclusive(v_s_2454_);
if (v_isSharedCheck_2472_ == 0)
{
v___x_2466_ = v_s_2454_;
v_isShared_2467_ = v_isSharedCheck_2472_;
goto v_resetjp_2465_;
}
else
{
lean_inc(v_steps_2463_);
lean_inc(v_exprToNCSemiringId_2462_);
lean_inc(v_ncSemirings_2461_);
lean_inc(v_exprToNCRingId_2460_);
lean_inc(v_ncRings_2459_);
lean_inc(v_exprToSemiringId_2458_);
lean_inc(v_semirings_2457_);
lean_inc(v_exprToRingId_2456_);
lean_inc(v_rings_2455_);
lean_dec(v_s_2454_);
v___x_2466_ = lean_box(0);
v_isShared_2467_ = v_isSharedCheck_2472_;
goto v_resetjp_2465_;
}
v_resetjp_2465_:
{
lean_object* v___x_2468_; lean_object* v___x_2470_; 
v___x_2468_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0___redArg(v_exprToRingId_2456_, v_e_2452_, v_ringId_2453_);
if (v_isShared_2467_ == 0)
{
lean_ctor_set(v___x_2466_, 1, v___x_2468_);
v___x_2470_ = v___x_2466_;
goto v_reusejp_2469_;
}
else
{
lean_object* v_reuseFailAlloc_2471_; 
v_reuseFailAlloc_2471_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_2471_, 0, v_rings_2455_);
lean_ctor_set(v_reuseFailAlloc_2471_, 1, v___x_2468_);
lean_ctor_set(v_reuseFailAlloc_2471_, 2, v_semirings_2457_);
lean_ctor_set(v_reuseFailAlloc_2471_, 3, v_exprToSemiringId_2458_);
lean_ctor_set(v_reuseFailAlloc_2471_, 4, v_ncRings_2459_);
lean_ctor_set(v_reuseFailAlloc_2471_, 5, v_exprToNCRingId_2460_);
lean_ctor_set(v_reuseFailAlloc_2471_, 6, v_ncSemirings_2461_);
lean_ctor_set(v_reuseFailAlloc_2471_, 7, v_exprToNCSemiringId_2462_);
lean_ctor_set(v_reuseFailAlloc_2471_, 8, v_steps_2463_);
lean_ctor_set_uint8(v_reuseFailAlloc_2471_, sizeof(void*)*9, v_reportedMaxDegreeIssue_2464_);
v___x_2470_ = v_reuseFailAlloc_2471_;
goto v_reusejp_2469_;
}
v_reusejp_2469_:
{
return v___x_2470_;
}
}
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___closed__1(void){
_start:
{
lean_object* v___x_2474_; lean_object* v___x_2475_; 
v___x_2474_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___closed__0));
v___x_2475_ = l_Lean_stringToMessageData(v___x_2474_);
return v___x_2475_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg(lean_object* v_e_2476_, lean_object* v_a_2477_, lean_object* v_a_2478_, lean_object* v_a_2479_, lean_object* v_a_2480_, lean_object* v_a_2481_, lean_object* v_a_2482_, lean_object* v_a_2483_, lean_object* v_a_2484_){
_start:
{
lean_object* v_ringId_2489_; lean_object* v___f_2490_; lean_object* v___x_2491_; 
v_ringId_2489_ = lean_ctor_get(v_a_2477_, 0);
lean_inc(v_ringId_2489_);
lean_inc_ref(v_e_2476_);
v___f_2490_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2490_, 0, v_e_2476_);
lean_closure_set(v___f_2490_, 1, v_ringId_2489_);
v___x_2491_ = l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___redArg(v_e_2476_, v_a_2478_, v_a_2483_);
if (lean_obj_tag(v___x_2491_) == 0)
{
lean_object* v_a_2492_; 
v_a_2492_ = lean_ctor_get(v___x_2491_, 0);
lean_inc(v_a_2492_);
lean_dec_ref_known(v___x_2491_, 1);
if (lean_obj_tag(v_a_2492_) == 1)
{
lean_object* v_val_2493_; uint8_t v___x_2494_; 
lean_dec_ref(v___f_2490_);
v_val_2493_ = lean_ctor_get(v_a_2492_, 0);
lean_inc(v_val_2493_);
lean_dec_ref_known(v_a_2492_, 1);
v___x_2494_ = lean_nat_dec_eq(v_val_2493_, v_ringId_2489_);
lean_dec(v_val_2493_);
if (v___x_2494_ == 0)
{
lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v___x_2497_; lean_object* v___x_2498_; 
v___x_2495_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___closed__1);
v___x_2496_ = l_Lean_indentExpr(v_e_2476_);
v___x_2497_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2497_, 0, v___x_2495_);
lean_ctor_set(v___x_2497_, 1, v___x_2496_);
v___x_2498_ = l_Lean_Meta_Sym_getConfig___redArg(v_a_2479_);
if (lean_obj_tag(v___x_2498_) == 0)
{
lean_object* v_a_2499_; uint8_t v_verbose_2500_; 
v_a_2499_ = lean_ctor_get(v___x_2498_, 0);
lean_inc(v_a_2499_);
lean_dec_ref_known(v___x_2498_, 1);
v_verbose_2500_ = lean_ctor_get_uint8(v_a_2499_, 0);
lean_dec(v_a_2499_);
if (v_verbose_2500_ == 0)
{
lean_dec_ref_known(v___x_2497_, 2);
goto v___jp_2486_;
}
else
{
lean_object* v___x_2501_; 
v___x_2501_ = l_Lean_Meta_Sym_reportIssue(v___x_2497_, v_a_2479_, v_a_2480_, v_a_2481_, v_a_2482_, v_a_2483_, v_a_2484_);
if (lean_obj_tag(v___x_2501_) == 0)
{
lean_dec_ref_known(v___x_2501_, 1);
goto v___jp_2486_;
}
else
{
return v___x_2501_;
}
}
}
else
{
lean_object* v_a_2502_; lean_object* v___x_2504_; uint8_t v_isShared_2505_; uint8_t v_isSharedCheck_2509_; 
lean_dec_ref_known(v___x_2497_, 2);
v_a_2502_ = lean_ctor_get(v___x_2498_, 0);
v_isSharedCheck_2509_ = !lean_is_exclusive(v___x_2498_);
if (v_isSharedCheck_2509_ == 0)
{
v___x_2504_ = v___x_2498_;
v_isShared_2505_ = v_isSharedCheck_2509_;
goto v_resetjp_2503_;
}
else
{
lean_inc(v_a_2502_);
lean_dec(v___x_2498_);
v___x_2504_ = lean_box(0);
v_isShared_2505_ = v_isSharedCheck_2509_;
goto v_resetjp_2503_;
}
v_resetjp_2503_:
{
lean_object* v___x_2507_; 
if (v_isShared_2505_ == 0)
{
v___x_2507_ = v___x_2504_;
goto v_reusejp_2506_;
}
else
{
lean_object* v_reuseFailAlloc_2508_; 
v_reuseFailAlloc_2508_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2508_, 0, v_a_2502_);
v___x_2507_ = v_reuseFailAlloc_2508_;
goto v_reusejp_2506_;
}
v_reusejp_2506_:
{
return v___x_2507_;
}
}
}
}
else
{
lean_dec_ref(v_e_2476_);
goto v___jp_2486_;
}
}
else
{
lean_object* v___x_2510_; lean_object* v___x_2511_; 
lean_dec(v_a_2492_);
lean_dec_ref(v_e_2476_);
v___x_2510_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
v___x_2511_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_2510_, v___f_2490_, v_a_2478_);
return v___x_2511_;
}
}
else
{
lean_object* v_a_2512_; lean_object* v___x_2514_; uint8_t v_isShared_2515_; uint8_t v_isSharedCheck_2519_; 
lean_dec_ref(v___f_2490_);
lean_dec_ref(v_e_2476_);
v_a_2512_ = lean_ctor_get(v___x_2491_, 0);
v_isSharedCheck_2519_ = !lean_is_exclusive(v___x_2491_);
if (v_isSharedCheck_2519_ == 0)
{
v___x_2514_ = v___x_2491_;
v_isShared_2515_ = v_isSharedCheck_2519_;
goto v_resetjp_2513_;
}
else
{
lean_inc(v_a_2512_);
lean_dec(v___x_2491_);
v___x_2514_ = lean_box(0);
v_isShared_2515_ = v_isSharedCheck_2519_;
goto v_resetjp_2513_;
}
v_resetjp_2513_:
{
lean_object* v___x_2517_; 
if (v_isShared_2515_ == 0)
{
v___x_2517_ = v___x_2514_;
goto v_reusejp_2516_;
}
else
{
lean_object* v_reuseFailAlloc_2518_; 
v_reuseFailAlloc_2518_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2518_, 0, v_a_2512_);
v___x_2517_ = v_reuseFailAlloc_2518_;
goto v_reusejp_2516_;
}
v_reusejp_2516_:
{
return v___x_2517_;
}
}
}
v___jp_2486_:
{
lean_object* v___x_2487_; lean_object* v___x_2488_; 
v___x_2487_ = lean_box(0);
v___x_2488_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2488_, 0, v___x_2487_);
return v___x_2488_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___boxed(lean_object* v_e_2520_, lean_object* v_a_2521_, lean_object* v_a_2522_, lean_object* v_a_2523_, lean_object* v_a_2524_, lean_object* v_a_2525_, lean_object* v_a_2526_, lean_object* v_a_2527_, lean_object* v_a_2528_, lean_object* v_a_2529_){
_start:
{
lean_object* v_res_2530_; 
v_res_2530_ = l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg(v_e_2520_, v_a_2521_, v_a_2522_, v_a_2523_, v_a_2524_, v_a_2525_, v_a_2526_, v_a_2527_, v_a_2528_);
lean_dec(v_a_2528_);
lean_dec_ref(v_a_2527_);
lean_dec(v_a_2526_);
lean_dec_ref(v_a_2525_);
lean_dec(v_a_2524_);
lean_dec_ref(v_a_2523_);
lean_dec(v_a_2522_);
lean_dec_ref(v_a_2521_);
return v_res_2530_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermRingId(lean_object* v_e_2531_, lean_object* v_a_2532_, lean_object* v_a_2533_, lean_object* v_a_2534_, lean_object* v_a_2535_, lean_object* v_a_2536_, lean_object* v_a_2537_, lean_object* v_a_2538_, lean_object* v_a_2539_, lean_object* v_a_2540_, lean_object* v_a_2541_, lean_object* v_a_2542_){
_start:
{
lean_object* v___x_2544_; 
v___x_2544_ = l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg(v_e_2531_, v_a_2532_, v_a_2533_, v_a_2537_, v_a_2538_, v_a_2539_, v_a_2540_, v_a_2541_, v_a_2542_);
return v___x_2544_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___boxed(lean_object* v_e_2545_, lean_object* v_a_2546_, lean_object* v_a_2547_, lean_object* v_a_2548_, lean_object* v_a_2549_, lean_object* v_a_2550_, lean_object* v_a_2551_, lean_object* v_a_2552_, lean_object* v_a_2553_, lean_object* v_a_2554_, lean_object* v_a_2555_, lean_object* v_a_2556_, lean_object* v_a_2557_){
_start:
{
lean_object* v_res_2558_; 
v_res_2558_ = l_Lean_Meta_Grind_Arith_CommRing_setTermRingId(v_e_2545_, v_a_2546_, v_a_2547_, v_a_2548_, v_a_2549_, v_a_2550_, v_a_2551_, v_a_2552_, v_a_2553_, v_a_2554_, v_a_2555_, v_a_2556_);
lean_dec(v_a_2556_);
lean_dec_ref(v_a_2555_);
lean_dec(v_a_2554_);
lean_dec_ref(v_a_2553_);
lean_dec(v_a_2552_);
lean_dec_ref(v_a_2551_);
lean_dec(v_a_2550_);
lean_dec_ref(v_a_2549_);
lean_dec(v_a_2548_);
lean_dec(v_a_2547_);
lean_dec_ref(v_a_2546_);
return v_res_2558_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0(lean_object* v_00_u03b2_2559_, lean_object* v_x_2560_, lean_object* v_x_2561_, lean_object* v_x_2562_){
_start:
{
lean_object* v___x_2563_; 
v___x_2563_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0___redArg(v_x_2560_, v_x_2561_, v_x_2562_);
return v___x_2563_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0(lean_object* v_00_u03b2_2564_, lean_object* v_x_2565_, size_t v_x_2566_, size_t v_x_2567_, lean_object* v_x_2568_, lean_object* v_x_2569_){
_start:
{
lean_object* v___x_2570_; 
v___x_2570_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg(v_x_2565_, v_x_2566_, v_x_2567_, v_x_2568_, v_x_2569_);
return v___x_2570_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2571_, lean_object* v_x_2572_, lean_object* v_x_2573_, lean_object* v_x_2574_, lean_object* v_x_2575_, lean_object* v_x_2576_){
_start:
{
size_t v_x_6751__boxed_2577_; size_t v_x_6752__boxed_2578_; lean_object* v_res_2579_; 
v_x_6751__boxed_2577_ = lean_unbox_usize(v_x_2573_);
lean_dec(v_x_2573_);
v_x_6752__boxed_2578_ = lean_unbox_usize(v_x_2574_);
lean_dec(v_x_2574_);
v_res_2579_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0(v_00_u03b2_2571_, v_x_2572_, v_x_6751__boxed_2577_, v_x_6752__boxed_2578_, v_x_2575_, v_x_2576_);
return v_res_2579_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2580_, lean_object* v_n_2581_, lean_object* v_k_2582_, lean_object* v_v_2583_){
_start:
{
lean_object* v___x_2584_; 
v___x_2584_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1___redArg(v_n_2581_, v_k_2582_, v_v_2583_);
return v___x_2584_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_2585_, size_t v_depth_2586_, lean_object* v_keys_2587_, lean_object* v_vals_2588_, lean_object* v_heq_2589_, lean_object* v_i_2590_, lean_object* v_entries_2591_){
_start:
{
lean_object* v___x_2592_; 
v___x_2592_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2___redArg(v_depth_2586_, v_keys_2587_, v_vals_2588_, v_i_2590_, v_entries_2591_);
return v___x_2592_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_2593_, lean_object* v_depth_2594_, lean_object* v_keys_2595_, lean_object* v_vals_2596_, lean_object* v_heq_2597_, lean_object* v_i_2598_, lean_object* v_entries_2599_){
_start:
{
size_t v_depth_boxed_2600_; lean_object* v_res_2601_; 
v_depth_boxed_2600_ = lean_unbox_usize(v_depth_2594_);
lean_dec(v_depth_2594_);
v_res_2601_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2(v_00_u03b2_2593_, v_depth_boxed_2600_, v_keys_2595_, v_vals_2596_, v_heq_2597_, v_i_2598_, v_entries_2599_);
lean_dec_ref(v_vals_2596_);
lean_dec_ref(v_keys_2595_);
return v_res_2601_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_2602_, lean_object* v_x_2603_, lean_object* v_x_2604_, lean_object* v_x_2605_, lean_object* v_x_2606_){
_start:
{
lean_object* v___x_2607_; 
v___x_2607_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1_spec__2___redArg(v_x_2603_, v_x_2604_, v_x_2605_, v_x_2606_);
return v___x_2607_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__0(lean_object* v_e_2608_, lean_object* v___f_2609_, lean_object* v___f_2610_, lean_object* v_size_2611_, lean_object* v_s_2612_){
_start:
{
lean_object* v_vars_2613_; lean_object* v_varMap_2614_; lean_object* v_denote_2615_; lean_object* v_natCastSet_2616_; lean_object* v_natCasts_2617_; uint8_t v_hasIntCast_2618_; lean_object* v___x_2620_; uint8_t v_isShared_2621_; uint8_t v_isSharedCheck_2627_; 
v_vars_2613_ = lean_ctor_get(v_s_2612_, 0);
v_varMap_2614_ = lean_ctor_get(v_s_2612_, 1);
v_denote_2615_ = lean_ctor_get(v_s_2612_, 2);
v_natCastSet_2616_ = lean_ctor_get(v_s_2612_, 3);
v_natCasts_2617_ = lean_ctor_get(v_s_2612_, 4);
v_hasIntCast_2618_ = lean_ctor_get_uint8(v_s_2612_, sizeof(void*)*5);
v_isSharedCheck_2627_ = !lean_is_exclusive(v_s_2612_);
if (v_isSharedCheck_2627_ == 0)
{
v___x_2620_ = v_s_2612_;
v_isShared_2621_ = v_isSharedCheck_2627_;
goto v_resetjp_2619_;
}
else
{
lean_inc(v_natCasts_2617_);
lean_inc(v_natCastSet_2616_);
lean_inc(v_denote_2615_);
lean_inc(v_varMap_2614_);
lean_inc(v_vars_2613_);
lean_dec(v_s_2612_);
v___x_2620_ = lean_box(0);
v_isShared_2621_ = v_isSharedCheck_2627_;
goto v_resetjp_2619_;
}
v_resetjp_2619_:
{
lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2625_; 
lean_inc_ref(v_e_2608_);
v___x_2622_ = l_Lean_PersistentArray_push___redArg(v_vars_2613_, v_e_2608_);
v___x_2623_ = l_Lean_PersistentHashMap_insert___redArg(v___f_2609_, v___f_2610_, v_varMap_2614_, v_e_2608_, v_size_2611_);
if (v_isShared_2621_ == 0)
{
lean_ctor_set(v___x_2620_, 1, v___x_2623_);
lean_ctor_set(v___x_2620_, 0, v___x_2622_);
v___x_2625_ = v___x_2620_;
goto v_reusejp_2624_;
}
else
{
lean_object* v_reuseFailAlloc_2626_; 
v_reuseFailAlloc_2626_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2626_, 0, v___x_2622_);
lean_ctor_set(v_reuseFailAlloc_2626_, 1, v___x_2623_);
lean_ctor_set(v_reuseFailAlloc_2626_, 2, v_denote_2615_);
lean_ctor_set(v_reuseFailAlloc_2626_, 3, v_natCastSet_2616_);
lean_ctor_set(v_reuseFailAlloc_2626_, 4, v_natCasts_2617_);
lean_ctor_set_uint8(v_reuseFailAlloc_2626_, sizeof(void*)*5, v_hasIntCast_2618_);
v___x_2625_ = v_reuseFailAlloc_2626_;
goto v_reusejp_2624_;
}
v_reusejp_2624_:
{
return v___x_2625_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__1(lean_object* v_toPure_2628_, lean_object* v_size_2629_, lean_object* v_____r_2630_){
_start:
{
lean_object* v___x_2631_; 
v___x_2631_ = lean_apply_2(v_toPure_2628_, lean_box(0), v_size_2629_);
return v___x_2631_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__2(lean_object* v_e_2632_, lean_object* v_inst_2633_, lean_object* v_toBind_2634_, lean_object* v___f_2635_, lean_object* v_____r_2636_){
_start:
{
lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; 
v___x_2637_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
v___x_2638_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_SolverExtension_markTerm___boxed), 14, 3);
lean_closure_set(v___x_2638_, 0, lean_box(0));
lean_closure_set(v___x_2638_, 1, v___x_2637_);
lean_closure_set(v___x_2638_, 2, v_e_2632_);
v___x_2639_ = lean_apply_2(v_inst_2633_, lean_box(0), v___x_2638_);
v___x_2640_ = lean_apply_4(v_toBind_2634_, lean_box(0), lean_box(0), v___x_2639_, v___f_2635_);
return v___x_2640_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__3(lean_object* v_inst_2641_, lean_object* v_e_2642_, lean_object* v_toBind_2643_, lean_object* v___f_2644_, lean_object* v_____r_2645_){
_start:
{
lean_object* v___x_2646_; lean_object* v___x_2647_; 
v___x_2646_ = lean_apply_1(v_inst_2641_, v_e_2642_);
v___x_2647_ = lean_apply_4(v_toBind_2643_, lean_box(0), lean_box(0), v___x_2646_, v___f_2644_);
return v___x_2647_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__4(lean_object* v___f_2648_, lean_object* v___f_2649_, lean_object* v_e_2650_, lean_object* v_toPure_2651_, lean_object* v_inst_2652_, lean_object* v_toBind_2653_, lean_object* v_inst_2654_, lean_object* v_modifyRingState_2655_, lean_object* v_s_2656_){
_start:
{
lean_object* v_vars_2657_; lean_object* v_varMap_2658_; lean_object* v___x_2659_; 
v_vars_2657_ = lean_ctor_get(v_s_2656_, 0);
lean_inc_ref(v_vars_2657_);
v_varMap_2658_ = lean_ctor_get(v_s_2656_, 1);
lean_inc_ref(v_varMap_2658_);
lean_dec_ref(v_s_2656_);
lean_inc_ref(v_e_2650_);
lean_inc_ref(v___f_2649_);
lean_inc_ref(v___f_2648_);
v___x_2659_ = l_Lean_PersistentHashMap_find_x3f___redArg(v___f_2648_, v___f_2649_, v_varMap_2658_, v_e_2650_);
lean_dec_ref(v_varMap_2658_);
if (lean_obj_tag(v___x_2659_) == 1)
{
lean_object* v_val_2660_; lean_object* v___x_2661_; 
lean_dec_ref(v_vars_2657_);
lean_dec(v_modifyRingState_2655_);
lean_dec(v_inst_2654_);
lean_dec(v_toBind_2653_);
lean_dec(v_inst_2652_);
lean_dec_ref(v_e_2650_);
lean_dec_ref(v___f_2649_);
lean_dec_ref(v___f_2648_);
v_val_2660_ = lean_ctor_get(v___x_2659_, 0);
lean_inc(v_val_2660_);
lean_dec_ref_known(v___x_2659_, 1);
v___x_2661_ = lean_apply_2(v_toPure_2651_, lean_box(0), v_val_2660_);
return v___x_2661_;
}
else
{
lean_object* v_size_2662_; lean_object* v___f_2663_; lean_object* v___f_2664_; lean_object* v___f_2665_; lean_object* v___f_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; 
lean_dec(v___x_2659_);
v_size_2662_ = lean_ctor_get(v_vars_2657_, 2);
lean_inc_n(v_size_2662_, 2);
lean_dec_ref(v_vars_2657_);
lean_inc_ref_n(v_e_2650_, 2);
v___f_2663_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__0), 5, 4);
lean_closure_set(v___f_2663_, 0, v_e_2650_);
lean_closure_set(v___f_2663_, 1, v___f_2648_);
lean_closure_set(v___f_2663_, 2, v___f_2649_);
lean_closure_set(v___f_2663_, 3, v_size_2662_);
v___f_2664_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2664_, 0, v_toPure_2651_);
lean_closure_set(v___f_2664_, 1, v_size_2662_);
lean_inc_n(v_toBind_2653_, 2);
v___f_2665_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__2), 5, 4);
lean_closure_set(v___f_2665_, 0, v_e_2650_);
lean_closure_set(v___f_2665_, 1, v_inst_2652_);
lean_closure_set(v___f_2665_, 2, v_toBind_2653_);
lean_closure_set(v___f_2665_, 3, v___f_2664_);
v___f_2666_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__3), 5, 4);
lean_closure_set(v___f_2666_, 0, v_inst_2654_);
lean_closure_set(v___f_2666_, 1, v_e_2650_);
lean_closure_set(v___f_2666_, 2, v_toBind_2653_);
lean_closure_set(v___f_2666_, 3, v___f_2665_);
v___x_2667_ = lean_apply_1(v_modifyRingState_2655_, v___f_2663_);
v___x_2668_ = lean_apply_4(v_toBind_2653_, lean_box(0), lean_box(0), v___x_2667_, v___f_2666_);
return v___x_2668_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg(lean_object* v_inst_2671_, lean_object* v_inst_2672_, lean_object* v_inst_2673_, lean_object* v_inst_2674_, lean_object* v_e_2675_){
_start:
{
lean_object* v_toApplicative_2676_; lean_object* v_toBind_2677_; lean_object* v_getRingState_2678_; lean_object* v_modifyRingState_2679_; lean_object* v_toPure_2680_; lean_object* v___f_2681_; lean_object* v___f_2682_; lean_object* v___f_2683_; lean_object* v___x_2684_; 
v_toApplicative_2676_ = lean_ctor_get(v_inst_2672_, 0);
lean_inc_ref(v_toApplicative_2676_);
v_toBind_2677_ = lean_ctor_get(v_inst_2672_, 1);
lean_inc_n(v_toBind_2677_, 2);
lean_dec_ref(v_inst_2672_);
v_getRingState_2678_ = lean_ctor_get(v_inst_2673_, 0);
lean_inc(v_getRingState_2678_);
v_modifyRingState_2679_ = lean_ctor_get(v_inst_2673_, 1);
lean_inc(v_modifyRingState_2679_);
lean_dec_ref(v_inst_2673_);
v_toPure_2680_ = lean_ctor_get(v_toApplicative_2676_, 1);
lean_inc(v_toPure_2680_);
lean_dec_ref(v_toApplicative_2676_);
v___f_2681_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___closed__0));
v___f_2682_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___closed__1));
v___f_2683_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__4), 9, 8);
lean_closure_set(v___f_2683_, 0, v___f_2681_);
lean_closure_set(v___f_2683_, 1, v___f_2682_);
lean_closure_set(v___f_2683_, 2, v_e_2675_);
lean_closure_set(v___f_2683_, 3, v_toPure_2680_);
lean_closure_set(v___f_2683_, 4, v_inst_2671_);
lean_closure_set(v___f_2683_, 5, v_toBind_2677_);
lean_closure_set(v___f_2683_, 6, v_inst_2674_);
lean_closure_set(v___f_2683_, 7, v_modifyRingState_2679_);
v___x_2684_ = lean_apply_4(v_toBind_2677_, lean_box(0), lean_box(0), v_getRingState_2678_, v___f_2683_);
return v___x_2684_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore(lean_object* v_m_2685_, lean_object* v_inst_2686_, lean_object* v_inst_2687_, lean_object* v_inst_2688_, lean_object* v_inst_2689_, lean_object* v_e_2690_){
_start:
{
lean_object* v___x_2691_; 
v___x_2691_ = l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg(v_inst_2686_, v_inst_2687_, v_inst_2688_, v_inst_2689_, v_e_2690_);
return v___x_2691_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___lam__0(lean_object* v_e_2692_, lean_object* v___y_2693_, lean_object* v___y_2694_, lean_object* v___y_2695_, lean_object* v___y_2696_, lean_object* v___y_2697_, lean_object* v___y_2698_, lean_object* v___y_2699_, lean_object* v___y_2700_, lean_object* v___y_2701_, lean_object* v___y_2702_, lean_object* v___y_2703_){
_start:
{
lean_object* v___x_2705_; 
v___x_2705_ = l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg(v_e_2692_, v___y_2693_, v___y_2694_, v___y_2698_, v___y_2699_, v___y_2700_, v___y_2701_, v___y_2702_, v___y_2703_);
return v___x_2705_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___lam__0___boxed(lean_object* v_e_2706_, lean_object* v___y_2707_, lean_object* v___y_2708_, lean_object* v___y_2709_, lean_object* v___y_2710_, lean_object* v___y_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_, lean_object* v___y_2714_, lean_object* v___y_2715_, lean_object* v___y_2716_, lean_object* v___y_2717_, lean_object* v___y_2718_){
_start:
{
lean_object* v_res_2719_; 
v_res_2719_ = l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___lam__0(v_e_2706_, v___y_2707_, v___y_2708_, v___y_2709_, v___y_2710_, v___y_2711_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_, v___y_2716_, v___y_2717_);
lean_dec(v___y_2717_);
lean_dec_ref(v___y_2716_);
lean_dec(v___y_2715_);
lean_dec_ref(v___y_2714_);
lean_dec(v___y_2713_);
lean_dec_ref(v___y_2712_);
lean_dec(v___y_2711_);
lean_dec_ref(v___y_2710_);
lean_dec(v___y_2709_);
lean_dec(v___y_2708_);
lean_dec_ref(v___y_2707_);
return v_res_2719_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2723_; lean_object* v___x_2724_; 
v___x_2723_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__0));
v___x_2724_ = l_Lean_stringToMessageData(v___x_2723_);
return v___x_2724_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0(lean_object* v___x_2725_, lean_object* v___x_2726_, lean_object* v___f_2727_, lean_object* v___x_2728_, lean_object* v___f_2729_, lean_object* v_e_2730_, lean_object* v___y_2731_, lean_object* v___y_2732_, lean_object* v___y_2733_, lean_object* v___y_2734_, lean_object* v___y_2735_, lean_object* v___y_2736_, lean_object* v___y_2737_, lean_object* v___y_2738_, lean_object* v___y_2739_, lean_object* v___y_2740_, lean_object* v___y_2741_){
_start:
{
lean_object* v___x_2743_; 
v___x_2743_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_e_2730_, v___y_2732_);
if (lean_obj_tag(v___x_2743_) == 0)
{
lean_object* v_a_2744_; uint8_t v___x_2745_; 
v_a_2744_ = lean_ctor_get(v___x_2743_, 0);
lean_inc(v_a_2744_);
lean_dec_ref_known(v___x_2743_, 1);
v___x_2745_ = lean_unbox(v_a_2744_);
lean_dec(v_a_2744_);
if (v___x_2745_ == 0)
{
lean_object* v___x_2746_; lean_object* v___x_2747_; lean_object* v___x_2748_; lean_object* v___x_1454__overap_2749_; lean_object* v___x_2750_; 
v___x_2746_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__1);
lean_inc_ref(v_e_2730_);
v___x_2747_ = l_Lean_indentExpr(v_e_2730_);
v___x_2748_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2748_, 0, v___x_2746_);
lean_ctor_set(v___x_2748_, 1, v___x_2747_);
lean_inc_ref(v___x_2725_);
v___x_1454__overap_2749_ = l_Lean_throwError___redArg(v___x_2725_, v___x_2726_, v___x_2748_);
lean_inc(v___y_2741_);
lean_inc_ref(v___y_2740_);
lean_inc(v___y_2739_);
lean_inc_ref(v___y_2738_);
lean_inc(v___y_2737_);
lean_inc_ref(v___y_2736_);
lean_inc(v___y_2735_);
lean_inc_ref(v___y_2734_);
lean_inc(v___y_2733_);
lean_inc(v___y_2732_);
lean_inc_ref(v___y_2731_);
v___x_2750_ = lean_apply_12(v___x_1454__overap_2749_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_, v___y_2737_, v___y_2738_, v___y_2739_, v___y_2740_, v___y_2741_, lean_box(0));
if (lean_obj_tag(v___x_2750_) == 0)
{
lean_object* v___x_1457__overap_2751_; lean_object* v___x_2752_; 
lean_dec_ref_known(v___x_2750_, 1);
v___x_1457__overap_2751_ = l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg(v___f_2727_, v___x_2725_, v___x_2728_, v___f_2729_, v_e_2730_);
lean_inc(v___y_2741_);
lean_inc_ref(v___y_2740_);
lean_inc(v___y_2739_);
lean_inc_ref(v___y_2738_);
lean_inc(v___y_2737_);
lean_inc_ref(v___y_2736_);
lean_inc(v___y_2735_);
lean_inc_ref(v___y_2734_);
lean_inc(v___y_2733_);
lean_inc(v___y_2732_);
lean_inc_ref(v___y_2731_);
v___x_2752_ = lean_apply_12(v___x_1457__overap_2751_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_, v___y_2737_, v___y_2738_, v___y_2739_, v___y_2740_, v___y_2741_, lean_box(0));
return v___x_2752_;
}
else
{
lean_object* v_a_2753_; lean_object* v___x_2755_; uint8_t v_isShared_2756_; uint8_t v_isSharedCheck_2760_; 
lean_dec_ref(v_e_2730_);
lean_dec_ref(v___f_2729_);
lean_dec_ref(v___x_2728_);
lean_dec(v___f_2727_);
lean_dec_ref(v___x_2725_);
v_a_2753_ = lean_ctor_get(v___x_2750_, 0);
v_isSharedCheck_2760_ = !lean_is_exclusive(v___x_2750_);
if (v_isSharedCheck_2760_ == 0)
{
v___x_2755_ = v___x_2750_;
v_isShared_2756_ = v_isSharedCheck_2760_;
goto v_resetjp_2754_;
}
else
{
lean_inc(v_a_2753_);
lean_dec(v___x_2750_);
v___x_2755_ = lean_box(0);
v_isShared_2756_ = v_isSharedCheck_2760_;
goto v_resetjp_2754_;
}
v_resetjp_2754_:
{
lean_object* v___x_2758_; 
if (v_isShared_2756_ == 0)
{
v___x_2758_ = v___x_2755_;
goto v_reusejp_2757_;
}
else
{
lean_object* v_reuseFailAlloc_2759_; 
v_reuseFailAlloc_2759_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2759_, 0, v_a_2753_);
v___x_2758_ = v_reuseFailAlloc_2759_;
goto v_reusejp_2757_;
}
v_reusejp_2757_:
{
return v___x_2758_;
}
}
}
}
else
{
lean_object* v___x_1461__overap_2761_; lean_object* v___x_2762_; 
lean_dec_ref(v___x_2726_);
v___x_1461__overap_2761_ = l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg(v___f_2727_, v___x_2725_, v___x_2728_, v___f_2729_, v_e_2730_);
lean_inc(v___y_2741_);
lean_inc_ref(v___y_2740_);
lean_inc(v___y_2739_);
lean_inc_ref(v___y_2738_);
lean_inc(v___y_2737_);
lean_inc_ref(v___y_2736_);
lean_inc(v___y_2735_);
lean_inc_ref(v___y_2734_);
lean_inc(v___y_2733_);
lean_inc(v___y_2732_);
lean_inc_ref(v___y_2731_);
v___x_2762_ = lean_apply_12(v___x_1461__overap_2761_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_, v___y_2737_, v___y_2738_, v___y_2739_, v___y_2740_, v___y_2741_, lean_box(0));
return v___x_2762_;
}
}
else
{
lean_object* v_a_2763_; lean_object* v___x_2765_; uint8_t v_isShared_2766_; uint8_t v_isSharedCheck_2770_; 
lean_dec_ref(v_e_2730_);
lean_dec_ref(v___f_2729_);
lean_dec_ref(v___x_2728_);
lean_dec(v___f_2727_);
lean_dec_ref(v___x_2726_);
lean_dec_ref(v___x_2725_);
v_a_2763_ = lean_ctor_get(v___x_2743_, 0);
v_isSharedCheck_2770_ = !lean_is_exclusive(v___x_2743_);
if (v_isSharedCheck_2770_ == 0)
{
v___x_2765_ = v___x_2743_;
v_isShared_2766_ = v_isSharedCheck_2770_;
goto v_resetjp_2764_;
}
else
{
lean_inc(v_a_2763_);
lean_dec(v___x_2743_);
v___x_2765_ = lean_box(0);
v_isShared_2766_ = v_isSharedCheck_2770_;
goto v_resetjp_2764_;
}
v_resetjp_2764_:
{
lean_object* v___x_2768_; 
if (v_isShared_2766_ == 0)
{
v___x_2768_ = v___x_2765_;
goto v_reusejp_2767_;
}
else
{
lean_object* v_reuseFailAlloc_2769_; 
v_reuseFailAlloc_2769_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2769_, 0, v_a_2763_);
v___x_2768_ = v_reuseFailAlloc_2769_;
goto v_reusejp_2767_;
}
v_reusejp_2767_:
{
return v___x_2768_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___boxed(lean_object** _args){
lean_object* v___x_2771_ = _args[0];
lean_object* v___x_2772_ = _args[1];
lean_object* v___f_2773_ = _args[2];
lean_object* v___x_2774_ = _args[3];
lean_object* v___f_2775_ = _args[4];
lean_object* v_e_2776_ = _args[5];
lean_object* v___y_2777_ = _args[6];
lean_object* v___y_2778_ = _args[7];
lean_object* v___y_2779_ = _args[8];
lean_object* v___y_2780_ = _args[9];
lean_object* v___y_2781_ = _args[10];
lean_object* v___y_2782_ = _args[11];
lean_object* v___y_2783_ = _args[12];
lean_object* v___y_2784_ = _args[13];
lean_object* v___y_2785_ = _args[14];
lean_object* v___y_2786_ = _args[15];
lean_object* v___y_2787_ = _args[16];
lean_object* v___y_2788_ = _args[17];
_start:
{
lean_object* v_res_2789_; 
v_res_2789_ = l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0(v___x_2771_, v___x_2772_, v___f_2773_, v___x_2774_, v___f_2775_, v_e_2776_, v___y_2777_, v___y_2778_, v___y_2779_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_, v___y_2785_, v___y_2786_, v___y_2787_);
lean_dec(v___y_2787_);
lean_dec_ref(v___y_2786_);
lean_dec(v___y_2785_);
lean_dec_ref(v___y_2784_);
lean_dec(v___y_2783_);
lean_dec_ref(v___y_2782_);
lean_dec(v___y_2781_);
lean_dec_ref(v___y_2780_);
lean_dec(v___y_2779_);
lean_dec(v___y_2778_);
lean_dec_ref(v___y_2777_);
return v_res_2789_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__0(void){
_start:
{
lean_object* v___x_2790_; 
v___x_2790_ = l_instMonadEIO___redArg();
return v___x_2790_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__1(void){
_start:
{
lean_object* v___x_2791_; lean_object* v___x_2792_; 
v___x_2791_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__0, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__0_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__0);
v___x_2792_ = l_StateRefT_x27_instMonad___redArg(v___x_2791_);
return v___x_2792_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__7(void){
_start:
{
lean_object* v___x_2798_; lean_object* v___f_2799_; 
v___x_2798_ = l_Lean_instMonadExceptOfExceptionCoreM;
v___f_2799_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2799_, 0, v___x_2798_);
return v___f_2799_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__8(void){
_start:
{
lean_object* v___x_2800_; lean_object* v___f_2801_; 
v___x_2800_ = l_Lean_instMonadExceptOfExceptionCoreM;
v___f_2801_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2801_, 0, v___x_2800_);
return v___f_2801_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9(void){
_start:
{
lean_object* v___f_2802_; lean_object* v___f_2803_; lean_object* v___x_2804_; 
v___f_2802_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__8, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__8_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__8);
v___f_2803_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__7, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__7_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__7);
v___x_2804_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2804_, 0, v___f_2803_);
lean_ctor_set(v___x_2804_, 1, v___f_2802_);
return v___x_2804_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__10(void){
_start:
{
lean_object* v___x_2805_; lean_object* v___f_2806_; 
v___x_2805_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9);
v___f_2806_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2806_, 0, v___x_2805_);
return v___f_2806_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__11(void){
_start:
{
lean_object* v___x_2807_; lean_object* v___f_2808_; 
v___x_2807_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9);
v___f_2808_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2808_, 0, v___x_2807_);
return v___f_2808_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12(void){
_start:
{
lean_object* v___f_2809_; lean_object* v___f_2810_; lean_object* v___x_2811_; 
v___f_2809_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__11, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__11_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__11);
v___f_2810_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__10, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__10_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__10);
v___x_2811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2811_, 0, v___f_2810_);
lean_ctor_set(v___x_2811_, 1, v___f_2809_);
return v___x_2811_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__13(void){
_start:
{
lean_object* v___x_2812_; lean_object* v___f_2813_; 
v___x_2812_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12);
v___f_2813_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2813_, 0, v___x_2812_);
return v___f_2813_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__14(void){
_start:
{
lean_object* v___x_2814_; lean_object* v___f_2815_; 
v___x_2814_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12);
v___f_2815_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2815_, 0, v___x_2814_);
return v___f_2815_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15(void){
_start:
{
lean_object* v___f_2816_; lean_object* v___f_2817_; lean_object* v___x_2818_; 
v___f_2816_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__14, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__14_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__14);
v___f_2817_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__13, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__13_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__13);
v___x_2818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2818_, 0, v___f_2817_);
lean_ctor_set(v___x_2818_, 1, v___f_2816_);
return v___x_2818_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__16(void){
_start:
{
lean_object* v___x_2819_; lean_object* v___f_2820_; 
v___x_2819_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15);
v___f_2820_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2820_, 0, v___x_2819_);
return v___f_2820_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__17(void){
_start:
{
lean_object* v___x_2821_; lean_object* v___f_2822_; 
v___x_2821_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15);
v___f_2822_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2822_, 0, v___x_2821_);
return v___f_2822_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18(void){
_start:
{
lean_object* v___f_2823_; lean_object* v___f_2824_; lean_object* v___x_2825_; 
v___f_2823_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__17, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__17_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__17);
v___f_2824_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__16, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__16_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__16);
v___x_2825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2825_, 0, v___f_2824_);
lean_ctor_set(v___x_2825_, 1, v___f_2823_);
return v___x_2825_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__19(void){
_start:
{
lean_object* v___x_2826_; lean_object* v___f_2827_; 
v___x_2826_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18);
v___f_2827_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2827_, 0, v___x_2826_);
return v___f_2827_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__20(void){
_start:
{
lean_object* v___x_2828_; lean_object* v___f_2829_; 
v___x_2828_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18);
v___f_2829_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2829_, 0, v___x_2828_);
return v___f_2829_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21(void){
_start:
{
lean_object* v___f_2830_; lean_object* v___f_2831_; lean_object* v___x_2832_; 
v___f_2830_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__20, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__20_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__20);
v___f_2831_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__19, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__19_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__19);
v___x_2832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2832_, 0, v___f_2831_);
lean_ctor_set(v___x_2832_, 1, v___f_2830_);
return v___x_2832_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__22(void){
_start:
{
lean_object* v___x_2833_; lean_object* v___f_2834_; 
v___x_2833_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21);
v___f_2834_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2834_, 0, v___x_2833_);
return v___f_2834_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__23(void){
_start:
{
lean_object* v___x_2835_; lean_object* v___f_2836_; 
v___x_2835_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21);
v___f_2836_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2836_, 0, v___x_2835_);
return v___f_2836_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24(void){
_start:
{
lean_object* v___f_2837_; lean_object* v___f_2838_; lean_object* v___x_2839_; 
v___f_2837_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__23, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__23_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__23);
v___f_2838_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__22, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__22_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__22);
v___x_2839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2839_, 0, v___f_2838_);
lean_ctor_set(v___x_2839_, 1, v___f_2837_);
return v___x_2839_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__25(void){
_start:
{
lean_object* v___x_2840_; lean_object* v___f_2841_; 
v___x_2840_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24);
v___f_2841_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2841_, 0, v___x_2840_);
return v___f_2841_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__26(void){
_start:
{
lean_object* v___x_2842_; lean_object* v___f_2843_; 
v___x_2842_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24);
v___f_2843_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2843_, 0, v___x_2842_);
return v___f_2843_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27(void){
_start:
{
lean_object* v___f_2844_; lean_object* v___f_2845_; lean_object* v___x_2846_; 
v___f_2844_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__26, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__26_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__26);
v___f_2845_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__25, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__25_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__25);
v___x_2846_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2846_, 0, v___f_2845_);
lean_ctor_set(v___x_2846_, 1, v___f_2844_);
return v___x_2846_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__28(void){
_start:
{
lean_object* v___x_2847_; lean_object* v___f_2848_; 
v___x_2847_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27);
v___f_2848_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2848_, 0, v___x_2847_);
return v___f_2848_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__29(void){
_start:
{
lean_object* v___x_2849_; lean_object* v___f_2850_; 
v___x_2849_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27);
v___f_2850_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2850_, 0, v___x_2849_);
return v___f_2850_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30(void){
_start:
{
lean_object* v___f_2851_; lean_object* v___f_2852_; lean_object* v___x_2853_; 
v___f_2851_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__29, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__29_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__29);
v___f_2852_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__28, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__28_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__28);
v___x_2853_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2853_, 0, v___f_2852_);
lean_ctor_set(v___x_2853_, 1, v___f_2851_);
return v___x_2853_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__31(void){
_start:
{
lean_object* v___x_2854_; lean_object* v___f_2855_; 
v___x_2854_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30);
v___f_2855_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2855_, 0, v___x_2854_);
return v___f_2855_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__32(void){
_start:
{
lean_object* v___x_2856_; lean_object* v___f_2857_; 
v___x_2856_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30);
v___f_2857_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2857_, 0, v___x_2856_);
return v___f_2857_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__33(void){
_start:
{
lean_object* v___f_2858_; lean_object* v___f_2859_; lean_object* v___x_2860_; 
v___f_2858_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__32, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__32_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__32);
v___f_2859_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__31, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__31_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__31);
v___x_2860_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2860_, 0, v___f_2859_);
lean_ctor_set(v___x_2860_, 1, v___f_2858_);
return v___x_2860_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__37(void){
_start:
{
lean_object* v___x_2864_; lean_object* v___x_2865_; lean_object* v___x_2866_; lean_object* v___x_2867_; 
v___x_2864_ = l_Lean_Core_instMonadQuotationCoreM;
v___x_2865_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36));
v___x_2866_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__35));
v___x_2867_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_2866_, v___x_2865_, v___x_2864_);
return v___x_2867_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__38(void){
_start:
{
lean_object* v___x_2868_; lean_object* v___f_2869_; lean_object* v___f_2870_; lean_object* v___x_2871_; 
v___x_2868_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__37, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__37_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__37);
v___f_2869_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2870_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__34));
v___x_2871_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2870_, v___f_2869_, v___x_2868_);
return v___x_2871_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__39(void){
_start:
{
lean_object* v___x_2872_; lean_object* v___x_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; 
v___x_2872_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__38, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__38_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__38);
v___x_2873_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36));
v___x_2874_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__35));
v___x_2875_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_2874_, v___x_2873_, v___x_2872_);
return v___x_2875_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__40(void){
_start:
{
lean_object* v___x_2876_; lean_object* v___f_2877_; lean_object* v___f_2878_; lean_object* v___x_2879_; 
v___x_2876_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__39, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__39_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__39);
v___f_2877_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2878_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__34));
v___x_2879_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2878_, v___f_2877_, v___x_2876_);
return v___x_2879_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__41(void){
_start:
{
lean_object* v___x_2880_; lean_object* v___x_2881_; lean_object* v___x_2882_; lean_object* v___x_2883_; 
v___x_2880_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__40, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__40_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__40);
v___x_2881_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36));
v___x_2882_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__35));
v___x_2883_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_2882_, v___x_2881_, v___x_2880_);
return v___x_2883_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__42(void){
_start:
{
lean_object* v___x_2884_; lean_object* v___f_2885_; lean_object* v___f_2886_; lean_object* v___x_2887_; 
v___x_2884_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__41, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__41_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__41);
v___f_2885_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2886_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__34));
v___x_2887_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2886_, v___f_2885_, v___x_2884_);
return v___x_2887_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__43(void){
_start:
{
lean_object* v___x_2888_; lean_object* v___f_2889_; lean_object* v___f_2890_; lean_object* v___x_2891_; 
v___x_2888_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__42, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__42_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__42);
v___f_2889_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2890_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__34));
v___x_2891_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2890_, v___f_2889_, v___x_2888_);
return v___x_2891_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__44(void){
_start:
{
lean_object* v___x_2892_; lean_object* v___x_2893_; lean_object* v___x_2894_; lean_object* v___x_2895_; 
v___x_2892_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__43, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__43_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__43);
v___x_2893_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36));
v___x_2894_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__35));
v___x_2895_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_2894_, v___x_2893_, v___x_2892_);
return v___x_2895_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__45(void){
_start:
{
lean_object* v___x_2896_; lean_object* v___f_2897_; lean_object* v___f_2898_; lean_object* v___x_2899_; 
v___x_2896_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__44, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__44_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__44);
v___f_2897_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2898_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__34));
v___x_2899_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2898_, v___f_2897_, v___x_2896_);
return v___x_2899_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__48(void){
_start:
{
lean_object* v___x_2904_; lean_object* v___x_2905_; lean_object* v___f_2906_; 
v___x_2904_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36));
v___x_2905_ = l_Lean_Meta_instAddMessageContextMetaM;
v___f_2906_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2906_, 0, v___x_2905_);
lean_closure_set(v___f_2906_, 1, v___x_2904_);
return v___f_2906_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__49(void){
_start:
{
lean_object* v___f_2907_; lean_object* v___f_2908_; lean_object* v___f_2909_; 
v___f_2907_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2908_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__48, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__48_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__48);
v___f_2909_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2909_, 0, v___f_2908_);
lean_closure_set(v___f_2909_, 1, v___f_2907_);
return v___f_2909_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__50(void){
_start:
{
lean_object* v___x_2910_; lean_object* v___f_2911_; lean_object* v___f_2912_; 
v___x_2910_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36));
v___f_2911_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__49, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__49_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__49);
v___f_2912_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2912_, 0, v___f_2911_);
lean_closure_set(v___f_2912_, 1, v___x_2910_);
return v___f_2912_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__51(void){
_start:
{
lean_object* v___f_2913_; lean_object* v___f_2914_; lean_object* v___f_2915_; 
v___f_2913_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2914_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__50, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__50_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__50);
v___f_2915_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2915_, 0, v___f_2914_);
lean_closure_set(v___f_2915_, 1, v___f_2913_);
return v___f_2915_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__52(void){
_start:
{
lean_object* v___f_2916_; lean_object* v___f_2917_; lean_object* v___f_2918_; 
v___f_2916_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2917_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__51, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__51_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__51);
v___f_2918_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2918_, 0, v___f_2917_);
lean_closure_set(v___f_2918_, 1, v___f_2916_);
return v___f_2918_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__53(void){
_start:
{
lean_object* v___x_2919_; lean_object* v___f_2920_; lean_object* v___f_2921_; 
v___x_2919_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36));
v___f_2920_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__52, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__52_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__52);
v___f_2921_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2921_, 0, v___f_2920_);
lean_closure_set(v___f_2921_, 1, v___x_2919_);
return v___f_2921_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__54(void){
_start:
{
lean_object* v___f_2922_; lean_object* v___f_2923_; lean_object* v___f_2924_; 
v___f_2922_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2923_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__53, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__53_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__53);
v___f_2924_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2924_, 0, v___f_2923_);
lean_closure_set(v___f_2924_, 1, v___f_2922_);
return v___f_2924_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM(void){
_start:
{
lean_object* v___x_2925_; lean_object* v_toApplicative_2926_; lean_object* v_toFunctor_2927_; lean_object* v_toSeq_2928_; lean_object* v_toSeqLeft_2929_; lean_object* v_toSeqRight_2930_; lean_object* v___f_2931_; lean_object* v___f_2932_; lean_object* v___f_2933_; lean_object* v___f_2934_; lean_object* v___x_2935_; lean_object* v___f_2936_; lean_object* v___f_2937_; lean_object* v___f_2938_; lean_object* v___x_2939_; lean_object* v___x_2940_; lean_object* v___x_2941_; lean_object* v_toApplicative_2942_; lean_object* v___x_2944_; uint8_t v_isShared_2945_; uint8_t v_isSharedCheck_2995_; 
v___x_2925_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__1);
v_toApplicative_2926_ = lean_ctor_get(v___x_2925_, 0);
v_toFunctor_2927_ = lean_ctor_get(v_toApplicative_2926_, 0);
v_toSeq_2928_ = lean_ctor_get(v_toApplicative_2926_, 2);
v_toSeqLeft_2929_ = lean_ctor_get(v_toApplicative_2926_, 3);
v_toSeqRight_2930_ = lean_ctor_get(v_toApplicative_2926_, 4);
v___f_2931_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__2));
v___f_2932_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__3));
lean_inc_ref_n(v_toFunctor_2927_, 2);
v___f_2933_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2933_, 0, v_toFunctor_2927_);
v___f_2934_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2934_, 0, v_toFunctor_2927_);
v___x_2935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2935_, 0, v___f_2933_);
lean_ctor_set(v___x_2935_, 1, v___f_2934_);
lean_inc(v_toSeqRight_2930_);
v___f_2936_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2936_, 0, v_toSeqRight_2930_);
lean_inc(v_toSeqLeft_2929_);
v___f_2937_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2937_, 0, v_toSeqLeft_2929_);
lean_inc(v_toSeq_2928_);
v___f_2938_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2938_, 0, v_toSeq_2928_);
v___x_2939_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2939_, 0, v___x_2935_);
lean_ctor_set(v___x_2939_, 1, v___f_2931_);
lean_ctor_set(v___x_2939_, 2, v___f_2938_);
lean_ctor_set(v___x_2939_, 3, v___f_2937_);
lean_ctor_set(v___x_2939_, 4, v___f_2936_);
v___x_2940_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2940_, 0, v___x_2939_);
lean_ctor_set(v___x_2940_, 1, v___f_2932_);
v___x_2941_ = l_StateRefT_x27_instMonad___redArg(v___x_2940_);
v_toApplicative_2942_ = lean_ctor_get(v___x_2941_, 0);
v_isSharedCheck_2995_ = !lean_is_exclusive(v___x_2941_);
if (v_isSharedCheck_2995_ == 0)
{
lean_object* v_unused_2996_; 
v_unused_2996_ = lean_ctor_get(v___x_2941_, 1);
lean_dec(v_unused_2996_);
v___x_2944_ = v___x_2941_;
v_isShared_2945_ = v_isSharedCheck_2995_;
goto v_resetjp_2943_;
}
else
{
lean_inc(v_toApplicative_2942_);
lean_dec(v___x_2941_);
v___x_2944_ = lean_box(0);
v_isShared_2945_ = v_isSharedCheck_2995_;
goto v_resetjp_2943_;
}
v_resetjp_2943_:
{
lean_object* v_toFunctor_2946_; lean_object* v_toSeq_2947_; lean_object* v_toSeqLeft_2948_; lean_object* v_toSeqRight_2949_; lean_object* v___x_2951_; uint8_t v_isShared_2952_; uint8_t v_isSharedCheck_2993_; 
v_toFunctor_2946_ = lean_ctor_get(v_toApplicative_2942_, 0);
v_toSeq_2947_ = lean_ctor_get(v_toApplicative_2942_, 2);
v_toSeqLeft_2948_ = lean_ctor_get(v_toApplicative_2942_, 3);
v_toSeqRight_2949_ = lean_ctor_get(v_toApplicative_2942_, 4);
v_isSharedCheck_2993_ = !lean_is_exclusive(v_toApplicative_2942_);
if (v_isSharedCheck_2993_ == 0)
{
lean_object* v_unused_2994_; 
v_unused_2994_ = lean_ctor_get(v_toApplicative_2942_, 1);
lean_dec(v_unused_2994_);
v___x_2951_ = v_toApplicative_2942_;
v_isShared_2952_ = v_isSharedCheck_2993_;
goto v_resetjp_2950_;
}
else
{
lean_inc(v_toSeqRight_2949_);
lean_inc(v_toSeqLeft_2948_);
lean_inc(v_toSeq_2947_);
lean_inc(v_toFunctor_2946_);
lean_dec(v_toApplicative_2942_);
v___x_2951_ = lean_box(0);
v_isShared_2952_ = v_isSharedCheck_2993_;
goto v_resetjp_2950_;
}
v_resetjp_2950_:
{
lean_object* v___f_2953_; lean_object* v___f_2954_; lean_object* v___f_2955_; lean_object* v___f_2956_; lean_object* v___x_2957_; lean_object* v___f_2958_; lean_object* v___f_2959_; lean_object* v___f_2960_; lean_object* v___x_2962_; 
v___f_2953_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__4));
v___f_2954_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__5));
lean_inc_ref(v_toFunctor_2946_);
v___f_2955_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2955_, 0, v_toFunctor_2946_);
v___f_2956_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2956_, 0, v_toFunctor_2946_);
v___x_2957_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2957_, 0, v___f_2955_);
lean_ctor_set(v___x_2957_, 1, v___f_2956_);
v___f_2958_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2958_, 0, v_toSeqRight_2949_);
v___f_2959_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2959_, 0, v_toSeqLeft_2948_);
v___f_2960_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2960_, 0, v_toSeq_2947_);
if (v_isShared_2952_ == 0)
{
lean_ctor_set(v___x_2951_, 4, v___f_2958_);
lean_ctor_set(v___x_2951_, 3, v___f_2959_);
lean_ctor_set(v___x_2951_, 2, v___f_2960_);
lean_ctor_set(v___x_2951_, 1, v___f_2953_);
lean_ctor_set(v___x_2951_, 0, v___x_2957_);
v___x_2962_ = v___x_2951_;
goto v_reusejp_2961_;
}
else
{
lean_object* v_reuseFailAlloc_2992_; 
v_reuseFailAlloc_2992_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2992_, 0, v___x_2957_);
lean_ctor_set(v_reuseFailAlloc_2992_, 1, v___f_2953_);
lean_ctor_set(v_reuseFailAlloc_2992_, 2, v___f_2960_);
lean_ctor_set(v_reuseFailAlloc_2992_, 3, v___f_2959_);
lean_ctor_set(v_reuseFailAlloc_2992_, 4, v___f_2958_);
v___x_2962_ = v_reuseFailAlloc_2992_;
goto v_reusejp_2961_;
}
v_reusejp_2961_:
{
lean_object* v___x_2964_; 
if (v_isShared_2945_ == 0)
{
lean_ctor_set(v___x_2944_, 1, v___f_2954_);
lean_ctor_set(v___x_2944_, 0, v___x_2962_);
v___x_2964_ = v___x_2944_;
goto v_reusejp_2963_;
}
else
{
lean_object* v_reuseFailAlloc_2991_; 
v_reuseFailAlloc_2991_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2991_, 0, v___x_2962_);
lean_ctor_set(v_reuseFailAlloc_2991_, 1, v___f_2954_);
v___x_2964_ = v_reuseFailAlloc_2991_;
goto v_reusejp_2963_;
}
v_reusejp_2963_:
{
lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v___x_2967_; lean_object* v___x_2968_; lean_object* v___x_2969_; lean_object* v___x_2970_; lean_object* v___x_2971_; lean_object* v___x_2972_; lean_object* v_toApplicative_2973_; lean_object* v_toBind_2974_; lean_object* v_getCommRingState_2975_; lean_object* v_modifyCommRingState_2976_; lean_object* v_toPure_2977_; lean_object* v___f_2978_; lean_object* v___f_2979_; lean_object* v___x_2980_; lean_object* v___x_2981_; lean_object* v___x_2982_; lean_object* v___x_2983_; lean_object* v_toMonadRef_2984_; lean_object* v___f_2985_; lean_object* v___f_2986_; lean_object* v___f_2987_; lean_object* v___x_2988_; lean_object* v___x_2989_; lean_object* v___f_2990_; 
v___x_2965_ = l_StateRefT_x27_instMonad___redArg(v___x_2964_);
v___x_2966_ = l_ReaderT_instMonad___redArg(v___x_2965_);
v___x_2967_ = l_StateRefT_x27_instMonad___redArg(v___x_2966_);
v___x_2968_ = l_ReaderT_instMonad___redArg(v___x_2967_);
v___x_2969_ = l_ReaderT_instMonad___redArg(v___x_2968_);
v___x_2970_ = l_StateRefT_x27_instMonad___redArg(v___x_2969_);
v___x_2971_ = l_ReaderT_instMonad___redArg(v___x_2970_);
v___x_2972_ = l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM;
v_toApplicative_2973_ = lean_ctor_get(v___x_2971_, 0);
v_toBind_2974_ = lean_ctor_get(v___x_2971_, 1);
v_getCommRingState_2975_ = lean_ctor_get(v___x_2972_, 0);
v_modifyCommRingState_2976_ = lean_ctor_get(v___x_2972_, 1);
v_toPure_2977_ = lean_ctor_get(v_toApplicative_2973_, 1);
lean_inc(v_modifyCommRingState_2976_);
v___f_2978_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadOfMonadCommRingState___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2978_, 0, v_modifyCommRingState_2976_);
lean_inc(v_toPure_2977_);
v___f_2979_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadOfMonadCommRingState___redArg___lam__2), 2, 1);
lean_closure_set(v___f_2979_, 0, v_toPure_2977_);
lean_inc(v_toBind_2974_);
lean_inc(v_getCommRingState_2975_);
v___x_2980_ = lean_apply_4(v_toBind_2974_, lean_box(0), lean_box(0), v_getCommRingState_2975_, v___f_2979_);
v___x_2981_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2981_, 0, v___x_2980_);
lean_ctor_set(v___x_2981_, 1, v___f_2978_);
v___x_2982_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__33, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__33_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__33);
v___x_2983_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__45, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__45_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__45);
v_toMonadRef_2984_ = lean_ctor_get(v___x_2983_, 0);
v___f_2985_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__47));
v___f_2986_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___closed__0));
v___f_2987_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__54, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__54_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__54);
lean_inc_ref(v___x_2971_);
v___x_2988_ = l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg(v___f_2987_, v___x_2971_);
lean_inc_ref(v_toMonadRef_2984_);
v___x_2989_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2989_, 0, v___x_2982_);
lean_ctor_set(v___x_2989_, 1, v_toMonadRef_2984_);
lean_ctor_set(v___x_2989_, 2, v___x_2988_);
v___f_2990_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___boxed), 18, 5);
lean_closure_set(v___f_2990_, 0, v___x_2971_);
lean_closure_set(v___f_2990_, 1, v___x_2989_);
lean_closure_set(v___f_2990_, 2, v___f_2985_);
lean_closure_set(v___f_2990_, 3, v___x_2981_);
lean_closure_set(v___f_2990_, 4, v___f_2986_);
return v___f_2990_;
}
}
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__0(void){
_start:
{
lean_object* v___x_2997_; lean_object* v_n_2998_; 
v___x_2997_ = lean_unsigned_to_nat(1u);
v_n_2998_ = l_Lean_mkRawNatLit(v___x_2997_);
return v_n_2998_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg(lean_object* v_u_3012_, lean_object* v_type_3013_, lean_object* v_semiringInst_3014_, lean_object* v_a_3015_, lean_object* v_a_3016_, lean_object* v_a_3017_, lean_object* v_a_3018_, lean_object* v_a_3019_, lean_object* v_a_3020_){
_start:
{
lean_object* v_n_3022_; lean_object* v___x_3023_; lean_object* v___x_3024_; lean_object* v___x_3025_; lean_object* v___x_3026_; lean_object* v_ofNatInst_3027_; lean_object* v___x_3028_; lean_object* v___x_3029_; lean_object* v___x_3030_; lean_object* v___x_3031_; 
v_n_3022_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__0);
v___x_3023_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__5));
v___x_3024_ = lean_box(0);
v___x_3025_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3025_, 0, v_u_3012_);
lean_ctor_set(v___x_3025_, 1, v___x_3024_);
lean_inc_ref(v___x_3025_);
v___x_3026_ = l_Lean_mkConst(v___x_3023_, v___x_3025_);
lean_inc_ref(v_type_3013_);
v_ofNatInst_3027_ = l_Lean_mkApp3(v___x_3026_, v_type_3013_, v_semiringInst_3014_, v_n_3022_);
v___x_3028_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__7));
v___x_3029_ = l_Lean_mkConst(v___x_3028_, v___x_3025_);
v___x_3030_ = l_Lean_mkApp3(v___x_3029_, v_type_3013_, v_n_3022_, v_ofNatInst_3027_);
v___x_3031_ = l_Lean_Meta_Sym_canon(v___x_3030_, v_a_3015_, v_a_3016_, v_a_3017_, v_a_3018_, v_a_3019_, v_a_3020_);
if (lean_obj_tag(v___x_3031_) == 0)
{
lean_object* v_a_3032_; lean_object* v___x_3033_; 
v_a_3032_ = lean_ctor_get(v___x_3031_, 0);
lean_inc(v_a_3032_);
lean_dec_ref_known(v___x_3031_, 1);
v___x_3033_ = l_Lean_Meta_Sym_shareCommon(v_a_3032_, v_a_3015_, v_a_3016_, v_a_3017_, v_a_3018_, v_a_3019_, v_a_3020_);
return v___x_3033_;
}
else
{
return v___x_3031_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___boxed(lean_object* v_u_3034_, lean_object* v_type_3035_, lean_object* v_semiringInst_3036_, lean_object* v_a_3037_, lean_object* v_a_3038_, lean_object* v_a_3039_, lean_object* v_a_3040_, lean_object* v_a_3041_, lean_object* v_a_3042_, lean_object* v_a_3043_){
_start:
{
lean_object* v_res_3044_; 
v_res_3044_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg(v_u_3034_, v_type_3035_, v_semiringInst_3036_, v_a_3037_, v_a_3038_, v_a_3039_, v_a_3040_, v_a_3041_, v_a_3042_);
lean_dec(v_a_3042_);
lean_dec_ref(v_a_3041_);
lean_dec(v_a_3040_);
lean_dec_ref(v_a_3039_);
lean_dec(v_a_3038_);
lean_dec_ref(v_a_3037_);
return v_res_3044_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne(lean_object* v_u_3045_, lean_object* v_type_3046_, lean_object* v_semiringInst_3047_, lean_object* v_a_3048_, lean_object* v_a_3049_, lean_object* v_a_3050_, lean_object* v_a_3051_, lean_object* v_a_3052_, lean_object* v_a_3053_, lean_object* v_a_3054_, lean_object* v_a_3055_, lean_object* v_a_3056_, lean_object* v_a_3057_, lean_object* v_a_3058_){
_start:
{
lean_object* v___x_3060_; 
v___x_3060_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg(v_u_3045_, v_type_3046_, v_semiringInst_3047_, v_a_3053_, v_a_3054_, v_a_3055_, v_a_3056_, v_a_3057_, v_a_3058_);
return v___x_3060_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___boxed(lean_object* v_u_3061_, lean_object* v_type_3062_, lean_object* v_semiringInst_3063_, lean_object* v_a_3064_, lean_object* v_a_3065_, lean_object* v_a_3066_, lean_object* v_a_3067_, lean_object* v_a_3068_, lean_object* v_a_3069_, lean_object* v_a_3070_, lean_object* v_a_3071_, lean_object* v_a_3072_, lean_object* v_a_3073_, lean_object* v_a_3074_, lean_object* v_a_3075_){
_start:
{
lean_object* v_res_3076_; 
v_res_3076_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne(v_u_3061_, v_type_3062_, v_semiringInst_3063_, v_a_3064_, v_a_3065_, v_a_3066_, v_a_3067_, v_a_3068_, v_a_3069_, v_a_3070_, v_a_3071_, v_a_3072_, v_a_3073_, v_a_3074_);
lean_dec(v_a_3074_);
lean_dec_ref(v_a_3073_);
lean_dec(v_a_3072_);
lean_dec_ref(v_a_3071_);
lean_dec(v_a_3070_);
lean_dec_ref(v_a_3069_);
lean_dec(v_a_3068_);
lean_dec_ref(v_a_3067_);
lean_dec(v_a_3066_);
lean_dec(v_a_3065_);
lean_dec_ref(v_a_3064_);
return v_res_3076_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getOne___lam__0(lean_object* v_a_3077_, lean_object* v_s_3078_){
_start:
{
lean_object* v_toRing_3079_; lean_object* v_invFn_x3f_3080_; lean_object* v_divFn_x3f_3081_; lean_object* v_zpowFn_x3f_3082_; lean_object* v_semiringId_x3f_3083_; lean_object* v_commSemiringInst_3084_; lean_object* v_commRingInst_3085_; lean_object* v_noZeroDivInst_x3f_3086_; lean_object* v_fieldInst_x3f_3087_; lean_object* v_powIdentityInst_x3f_3088_; lean_object* v___x_3090_; uint8_t v_isShared_3091_; uint8_t v_isSharedCheck_3120_; 
v_toRing_3079_ = lean_ctor_get(v_s_3078_, 0);
v_invFn_x3f_3080_ = lean_ctor_get(v_s_3078_, 1);
v_divFn_x3f_3081_ = lean_ctor_get(v_s_3078_, 2);
v_zpowFn_x3f_3082_ = lean_ctor_get(v_s_3078_, 3);
v_semiringId_x3f_3083_ = lean_ctor_get(v_s_3078_, 4);
v_commSemiringInst_3084_ = lean_ctor_get(v_s_3078_, 5);
v_commRingInst_3085_ = lean_ctor_get(v_s_3078_, 6);
v_noZeroDivInst_x3f_3086_ = lean_ctor_get(v_s_3078_, 7);
v_fieldInst_x3f_3087_ = lean_ctor_get(v_s_3078_, 8);
v_powIdentityInst_x3f_3088_ = lean_ctor_get(v_s_3078_, 9);
v_isSharedCheck_3120_ = !lean_is_exclusive(v_s_3078_);
if (v_isSharedCheck_3120_ == 0)
{
v___x_3090_ = v_s_3078_;
v_isShared_3091_ = v_isSharedCheck_3120_;
goto v_resetjp_3089_;
}
else
{
lean_inc(v_powIdentityInst_x3f_3088_);
lean_inc(v_fieldInst_x3f_3087_);
lean_inc(v_noZeroDivInst_x3f_3086_);
lean_inc(v_commRingInst_3085_);
lean_inc(v_commSemiringInst_3084_);
lean_inc(v_semiringId_x3f_3083_);
lean_inc(v_zpowFn_x3f_3082_);
lean_inc(v_divFn_x3f_3081_);
lean_inc(v_invFn_x3f_3080_);
lean_inc(v_toRing_3079_);
lean_dec(v_s_3078_);
v___x_3090_ = lean_box(0);
v_isShared_3091_ = v_isSharedCheck_3120_;
goto v_resetjp_3089_;
}
v_resetjp_3089_:
{
lean_object* v_id_3092_; lean_object* v_type_3093_; lean_object* v_u_3094_; lean_object* v_ringInst_3095_; lean_object* v_semiringInst_3096_; lean_object* v_charInst_x3f_3097_; uint8_t v_symbolicChar_3098_; lean_object* v_addFn_x3f_3099_; lean_object* v_mulFn_x3f_3100_; lean_object* v_subFn_x3f_3101_; lean_object* v_negFn_x3f_3102_; lean_object* v_powFn_x3f_3103_; lean_object* v_intCastFn_x3f_3104_; lean_object* v_natCastFn_x3f_3105_; lean_object* v_natSMulFn_x3f_3106_; lean_object* v_intSMulFn_x3f_3107_; lean_object* v___x_3109_; uint8_t v_isShared_3110_; uint8_t v_isSharedCheck_3118_; 
v_id_3092_ = lean_ctor_get(v_toRing_3079_, 0);
v_type_3093_ = lean_ctor_get(v_toRing_3079_, 1);
v_u_3094_ = lean_ctor_get(v_toRing_3079_, 2);
v_ringInst_3095_ = lean_ctor_get(v_toRing_3079_, 3);
v_semiringInst_3096_ = lean_ctor_get(v_toRing_3079_, 4);
v_charInst_x3f_3097_ = lean_ctor_get(v_toRing_3079_, 5);
v_symbolicChar_3098_ = lean_ctor_get_uint8(v_toRing_3079_, sizeof(void*)*16);
v_addFn_x3f_3099_ = lean_ctor_get(v_toRing_3079_, 6);
v_mulFn_x3f_3100_ = lean_ctor_get(v_toRing_3079_, 7);
v_subFn_x3f_3101_ = lean_ctor_get(v_toRing_3079_, 8);
v_negFn_x3f_3102_ = lean_ctor_get(v_toRing_3079_, 9);
v_powFn_x3f_3103_ = lean_ctor_get(v_toRing_3079_, 10);
v_intCastFn_x3f_3104_ = lean_ctor_get(v_toRing_3079_, 11);
v_natCastFn_x3f_3105_ = lean_ctor_get(v_toRing_3079_, 12);
v_natSMulFn_x3f_3106_ = lean_ctor_get(v_toRing_3079_, 13);
v_intSMulFn_x3f_3107_ = lean_ctor_get(v_toRing_3079_, 14);
v_isSharedCheck_3118_ = !lean_is_exclusive(v_toRing_3079_);
if (v_isSharedCheck_3118_ == 0)
{
lean_object* v_unused_3119_; 
v_unused_3119_ = lean_ctor_get(v_toRing_3079_, 15);
lean_dec(v_unused_3119_);
v___x_3109_ = v_toRing_3079_;
v_isShared_3110_ = v_isSharedCheck_3118_;
goto v_resetjp_3108_;
}
else
{
lean_inc(v_intSMulFn_x3f_3107_);
lean_inc(v_natSMulFn_x3f_3106_);
lean_inc(v_natCastFn_x3f_3105_);
lean_inc(v_intCastFn_x3f_3104_);
lean_inc(v_powFn_x3f_3103_);
lean_inc(v_negFn_x3f_3102_);
lean_inc(v_subFn_x3f_3101_);
lean_inc(v_mulFn_x3f_3100_);
lean_inc(v_addFn_x3f_3099_);
lean_inc(v_charInst_x3f_3097_);
lean_inc(v_semiringInst_3096_);
lean_inc(v_ringInst_3095_);
lean_inc(v_u_3094_);
lean_inc(v_type_3093_);
lean_inc(v_id_3092_);
lean_dec(v_toRing_3079_);
v___x_3109_ = lean_box(0);
v_isShared_3110_ = v_isSharedCheck_3118_;
goto v_resetjp_3108_;
}
v_resetjp_3108_:
{
lean_object* v___x_3111_; lean_object* v___x_3113_; 
v___x_3111_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3111_, 0, v_a_3077_);
if (v_isShared_3110_ == 0)
{
lean_ctor_set(v___x_3109_, 15, v___x_3111_);
v___x_3113_ = v___x_3109_;
goto v_reusejp_3112_;
}
else
{
lean_object* v_reuseFailAlloc_3117_; 
v_reuseFailAlloc_3117_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_3117_, 0, v_id_3092_);
lean_ctor_set(v_reuseFailAlloc_3117_, 1, v_type_3093_);
lean_ctor_set(v_reuseFailAlloc_3117_, 2, v_u_3094_);
lean_ctor_set(v_reuseFailAlloc_3117_, 3, v_ringInst_3095_);
lean_ctor_set(v_reuseFailAlloc_3117_, 4, v_semiringInst_3096_);
lean_ctor_set(v_reuseFailAlloc_3117_, 5, v_charInst_x3f_3097_);
lean_ctor_set(v_reuseFailAlloc_3117_, 6, v_addFn_x3f_3099_);
lean_ctor_set(v_reuseFailAlloc_3117_, 7, v_mulFn_x3f_3100_);
lean_ctor_set(v_reuseFailAlloc_3117_, 8, v_subFn_x3f_3101_);
lean_ctor_set(v_reuseFailAlloc_3117_, 9, v_negFn_x3f_3102_);
lean_ctor_set(v_reuseFailAlloc_3117_, 10, v_powFn_x3f_3103_);
lean_ctor_set(v_reuseFailAlloc_3117_, 11, v_intCastFn_x3f_3104_);
lean_ctor_set(v_reuseFailAlloc_3117_, 12, v_natCastFn_x3f_3105_);
lean_ctor_set(v_reuseFailAlloc_3117_, 13, v_natSMulFn_x3f_3106_);
lean_ctor_set(v_reuseFailAlloc_3117_, 14, v_intSMulFn_x3f_3107_);
lean_ctor_set(v_reuseFailAlloc_3117_, 15, v___x_3111_);
lean_ctor_set_uint8(v_reuseFailAlloc_3117_, sizeof(void*)*16, v_symbolicChar_3098_);
v___x_3113_ = v_reuseFailAlloc_3117_;
goto v_reusejp_3112_;
}
v_reusejp_3112_:
{
lean_object* v___x_3115_; 
if (v_isShared_3091_ == 0)
{
lean_ctor_set(v___x_3090_, 0, v___x_3113_);
v___x_3115_ = v___x_3090_;
goto v_reusejp_3114_;
}
else
{
lean_object* v_reuseFailAlloc_3116_; 
v_reuseFailAlloc_3116_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3116_, 0, v___x_3113_);
lean_ctor_set(v_reuseFailAlloc_3116_, 1, v_invFn_x3f_3080_);
lean_ctor_set(v_reuseFailAlloc_3116_, 2, v_divFn_x3f_3081_);
lean_ctor_set(v_reuseFailAlloc_3116_, 3, v_zpowFn_x3f_3082_);
lean_ctor_set(v_reuseFailAlloc_3116_, 4, v_semiringId_x3f_3083_);
lean_ctor_set(v_reuseFailAlloc_3116_, 5, v_commSemiringInst_3084_);
lean_ctor_set(v_reuseFailAlloc_3116_, 6, v_commRingInst_3085_);
lean_ctor_set(v_reuseFailAlloc_3116_, 7, v_noZeroDivInst_x3f_3086_);
lean_ctor_set(v_reuseFailAlloc_3116_, 8, v_fieldInst_x3f_3087_);
lean_ctor_set(v_reuseFailAlloc_3116_, 9, v_powIdentityInst_x3f_3088_);
v___x_3115_ = v_reuseFailAlloc_3116_;
goto v_reusejp_3114_;
}
v_reusejp_3114_:
{
return v___x_3115_;
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_3121_, lean_object* v_i_3122_, lean_object* v_k_3123_){
_start:
{
lean_object* v___x_3124_; uint8_t v___x_3125_; 
v___x_3124_ = lean_array_get_size(v_keys_3121_);
v___x_3125_ = lean_nat_dec_lt(v_i_3122_, v___x_3124_);
if (v___x_3125_ == 0)
{
lean_dec(v_i_3122_);
return v___x_3125_;
}
else
{
lean_object* v_k_x27_3126_; size_t v___x_3127_; size_t v___x_3128_; uint8_t v___x_3129_; 
v_k_x27_3126_ = lean_array_fget_borrowed(v_keys_3121_, v_i_3122_);
v___x_3127_ = lean_ptr_addr(v_k_3123_);
v___x_3128_ = lean_ptr_addr(v_k_x27_3126_);
v___x_3129_ = lean_usize_dec_eq(v___x_3127_, v___x_3128_);
if (v___x_3129_ == 0)
{
lean_object* v___x_3130_; lean_object* v___x_3131_; 
v___x_3130_ = lean_unsigned_to_nat(1u);
v___x_3131_ = lean_nat_add(v_i_3122_, v___x_3130_);
lean_dec(v_i_3122_);
v_i_3122_ = v___x_3131_;
goto _start;
}
else
{
lean_dec(v_i_3122_);
return v___x_3125_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_3133_, lean_object* v_i_3134_, lean_object* v_k_3135_){
_start:
{
uint8_t v_res_3136_; lean_object* v_r_3137_; 
v_res_3136_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___redArg(v_keys_3133_, v_i_3134_, v_k_3135_);
lean_dec_ref(v_k_3135_);
lean_dec_ref(v_keys_3133_);
v_r_3137_ = lean_box(v_res_3136_);
return v_r_3137_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___redArg(lean_object* v_x_3138_, size_t v_x_3139_, lean_object* v_x_3140_){
_start:
{
if (lean_obj_tag(v_x_3138_) == 0)
{
lean_object* v_es_3141_; lean_object* v___x_3142_; size_t v___x_3143_; size_t v___x_3144_; lean_object* v_j_3145_; lean_object* v___x_3146_; 
v_es_3141_ = lean_ctor_get(v_x_3138_, 0);
v___x_3142_ = lean_box(2);
v___x_3143_ = ((size_t)31ULL);
v___x_3144_ = lean_usize_land(v_x_3139_, v___x_3143_);
v_j_3145_ = lean_usize_to_nat(v___x_3144_);
v___x_3146_ = lean_array_get_borrowed(v___x_3142_, v_es_3141_, v_j_3145_);
lean_dec(v_j_3145_);
switch(lean_obj_tag(v___x_3146_))
{
case 0:
{
lean_object* v_key_3147_; size_t v___x_3148_; size_t v___x_3149_; uint8_t v___x_3150_; 
v_key_3147_ = lean_ctor_get(v___x_3146_, 0);
v___x_3148_ = lean_ptr_addr(v_x_3140_);
v___x_3149_ = lean_ptr_addr(v_key_3147_);
v___x_3150_ = lean_usize_dec_eq(v___x_3148_, v___x_3149_);
return v___x_3150_;
}
case 1:
{
lean_object* v_node_3151_; size_t v___x_3152_; size_t v___x_3153_; 
v_node_3151_ = lean_ctor_get(v___x_3146_, 0);
v___x_3152_ = ((size_t)5ULL);
v___x_3153_ = lean_usize_shift_right(v_x_3139_, v___x_3152_);
v_x_3138_ = v_node_3151_;
v_x_3139_ = v___x_3153_;
goto _start;
}
default: 
{
uint8_t v___x_3155_; 
v___x_3155_ = 0;
return v___x_3155_;
}
}
}
else
{
lean_object* v_ks_3156_; lean_object* v___x_3157_; uint8_t v___x_3158_; 
v_ks_3156_ = lean_ctor_get(v_x_3138_, 0);
v___x_3157_ = lean_unsigned_to_nat(0u);
v___x_3158_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___redArg(v_ks_3156_, v___x_3157_, v_x_3140_);
return v___x_3158_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___redArg___boxed(lean_object* v_x_3159_, lean_object* v_x_3160_, lean_object* v_x_3161_){
_start:
{
size_t v_x_9775__boxed_3162_; uint8_t v_res_3163_; lean_object* v_r_3164_; 
v_x_9775__boxed_3162_ = lean_unbox_usize(v_x_3160_);
lean_dec(v_x_3160_);
v_res_3163_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___redArg(v_x_3159_, v_x_9775__boxed_3162_, v_x_3161_);
lean_dec_ref(v_x_3161_);
lean_dec_ref(v_x_3159_);
v_r_3164_ = lean_box(v_res_3163_);
return v_r_3164_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___redArg(lean_object* v_x_3165_, lean_object* v_x_3166_){
_start:
{
size_t v___x_3167_; size_t v___x_3168_; size_t v___x_3169_; uint64_t v___x_3170_; size_t v___x_3171_; uint8_t v___x_3172_; 
v___x_3167_ = lean_ptr_addr(v_x_3166_);
v___x_3168_ = ((size_t)3ULL);
v___x_3169_ = lean_usize_shift_right(v___x_3167_, v___x_3168_);
v___x_3170_ = lean_usize_to_uint64(v___x_3169_);
v___x_3171_ = lean_uint64_to_usize(v___x_3170_);
v___x_3172_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___redArg(v_x_3165_, v___x_3171_, v_x_3166_);
return v___x_3172_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___redArg___boxed(lean_object* v_x_3173_, lean_object* v_x_3174_){
_start:
{
uint8_t v_res_3175_; lean_object* v_r_3176_; 
v_res_3175_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___redArg(v_x_3173_, v_x_3174_);
lean_dec_ref(v_x_3174_);
lean_dec_ref(v_x_3173_);
v_r_3176_ = lean_box(v_res_3175_);
return v_r_3176_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getOne(lean_object* v_a_3177_, lean_object* v_a_3178_, lean_object* v_a_3179_, lean_object* v_a_3180_, lean_object* v_a_3181_, lean_object* v_a_3182_, lean_object* v_a_3183_, lean_object* v_a_3184_, lean_object* v_a_3185_, lean_object* v_a_3186_, lean_object* v_a_3187_){
_start:
{
lean_object* v_one_3190_; lean_object* v___y_3191_; lean_object* v___y_3192_; lean_object* v___y_3193_; lean_object* v___y_3194_; lean_object* v___y_3195_; lean_object* v___y_3196_; lean_object* v___y_3197_; lean_object* v___y_3198_; lean_object* v___y_3199_; lean_object* v___y_3200_; lean_object* v___y_3201_; lean_object* v___x_3241_; 
v___x_3241_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_3177_, v_a_3178_, v_a_3179_, v_a_3180_, v_a_3181_, v_a_3182_, v_a_3183_, v_a_3184_, v_a_3185_, v_a_3186_, v_a_3187_);
if (lean_obj_tag(v___x_3241_) == 0)
{
lean_object* v_a_3242_; lean_object* v_toRing_3243_; lean_object* v_one_x3f_3244_; 
v_a_3242_ = lean_ctor_get(v___x_3241_, 0);
lean_inc(v_a_3242_);
lean_dec_ref_known(v___x_3241_, 1);
v_toRing_3243_ = lean_ctor_get(v_a_3242_, 0);
lean_inc_ref(v_toRing_3243_);
lean_dec(v_a_3242_);
v_one_x3f_3244_ = lean_ctor_get(v_toRing_3243_, 15);
if (lean_obj_tag(v_one_x3f_3244_) == 1)
{
lean_object* v_val_3245_; 
lean_inc_ref(v_one_x3f_3244_);
lean_dec_ref(v_toRing_3243_);
v_val_3245_ = lean_ctor_get(v_one_x3f_3244_, 0);
lean_inc(v_val_3245_);
lean_dec_ref_known(v_one_x3f_3244_, 1);
v_one_3190_ = v_val_3245_;
v___y_3191_ = v_a_3177_;
v___y_3192_ = v_a_3178_;
v___y_3193_ = v_a_3179_;
v___y_3194_ = v_a_3180_;
v___y_3195_ = v_a_3181_;
v___y_3196_ = v_a_3182_;
v___y_3197_ = v_a_3183_;
v___y_3198_ = v_a_3184_;
v___y_3199_ = v_a_3185_;
v___y_3200_ = v_a_3186_;
v___y_3201_ = v_a_3187_;
goto v___jp_3189_;
}
else
{
lean_object* v_type_3246_; lean_object* v_u_3247_; lean_object* v_semiringInst_3248_; lean_object* v___x_3249_; 
v_type_3246_ = lean_ctor_get(v_toRing_3243_, 1);
lean_inc_ref(v_type_3246_);
v_u_3247_ = lean_ctor_get(v_toRing_3243_, 2);
lean_inc(v_u_3247_);
v_semiringInst_3248_ = lean_ctor_get(v_toRing_3243_, 4);
lean_inc_ref(v_semiringInst_3248_);
lean_dec_ref(v_toRing_3243_);
v___x_3249_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg(v_u_3247_, v_type_3246_, v_semiringInst_3248_, v_a_3182_, v_a_3183_, v_a_3184_, v_a_3185_, v_a_3186_, v_a_3187_);
if (lean_obj_tag(v___x_3249_) == 0)
{
lean_object* v_a_3250_; lean_object* v___f_3251_; lean_object* v___x_3252_; 
v_a_3250_ = lean_ctor_get(v___x_3249_, 0);
lean_inc_n(v_a_3250_, 2);
lean_dec_ref_known(v___x_3249_, 1);
v___f_3251_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_getOne___lam__0), 2, 1);
lean_closure_set(v___f_3251_, 0, v_a_3250_);
v___x_3252_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v___f_3251_, v_a_3177_, v_a_3183_);
if (lean_obj_tag(v___x_3252_) == 0)
{
lean_dec_ref_known(v___x_3252_, 1);
v_one_3190_ = v_a_3250_;
v___y_3191_ = v_a_3177_;
v___y_3192_ = v_a_3178_;
v___y_3193_ = v_a_3179_;
v___y_3194_ = v_a_3180_;
v___y_3195_ = v_a_3181_;
v___y_3196_ = v_a_3182_;
v___y_3197_ = v_a_3183_;
v___y_3198_ = v_a_3184_;
v___y_3199_ = v_a_3185_;
v___y_3200_ = v_a_3186_;
v___y_3201_ = v_a_3187_;
goto v___jp_3189_;
}
else
{
lean_object* v_a_3253_; lean_object* v___x_3255_; uint8_t v_isShared_3256_; uint8_t v_isSharedCheck_3260_; 
lean_dec(v_a_3250_);
v_a_3253_ = lean_ctor_get(v___x_3252_, 0);
v_isSharedCheck_3260_ = !lean_is_exclusive(v___x_3252_);
if (v_isSharedCheck_3260_ == 0)
{
v___x_3255_ = v___x_3252_;
v_isShared_3256_ = v_isSharedCheck_3260_;
goto v_resetjp_3254_;
}
else
{
lean_inc(v_a_3253_);
lean_dec(v___x_3252_);
v___x_3255_ = lean_box(0);
v_isShared_3256_ = v_isSharedCheck_3260_;
goto v_resetjp_3254_;
}
v_resetjp_3254_:
{
lean_object* v___x_3258_; 
if (v_isShared_3256_ == 0)
{
v___x_3258_ = v___x_3255_;
goto v_reusejp_3257_;
}
else
{
lean_object* v_reuseFailAlloc_3259_; 
v_reuseFailAlloc_3259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3259_, 0, v_a_3253_);
v___x_3258_ = v_reuseFailAlloc_3259_;
goto v_reusejp_3257_;
}
v_reusejp_3257_:
{
return v___x_3258_;
}
}
}
}
else
{
return v___x_3249_;
}
}
}
else
{
lean_object* v_a_3261_; lean_object* v___x_3263_; uint8_t v_isShared_3264_; uint8_t v_isSharedCheck_3268_; 
v_a_3261_ = lean_ctor_get(v___x_3241_, 0);
v_isSharedCheck_3268_ = !lean_is_exclusive(v___x_3241_);
if (v_isSharedCheck_3268_ == 0)
{
v___x_3263_ = v___x_3241_;
v_isShared_3264_ = v_isSharedCheck_3268_;
goto v_resetjp_3262_;
}
else
{
lean_inc(v_a_3261_);
lean_dec(v___x_3241_);
v___x_3263_ = lean_box(0);
v_isShared_3264_ = v_isSharedCheck_3268_;
goto v_resetjp_3262_;
}
v_resetjp_3262_:
{
lean_object* v___x_3266_; 
if (v_isShared_3264_ == 0)
{
v___x_3266_ = v___x_3263_;
goto v_reusejp_3265_;
}
else
{
lean_object* v_reuseFailAlloc_3267_; 
v_reuseFailAlloc_3267_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3267_, 0, v_a_3261_);
v___x_3266_ = v_reuseFailAlloc_3267_;
goto v_reusejp_3265_;
}
v_reusejp_3265_:
{
return v___x_3266_;
}
}
}
v___jp_3189_:
{
lean_object* v___x_3202_; 
v___x_3202_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v___y_3191_, v___y_3192_, v___y_3200_);
if (lean_obj_tag(v___x_3202_) == 0)
{
lean_object* v_a_3203_; lean_object* v___x_3205_; uint8_t v_isShared_3206_; uint8_t v_isSharedCheck_3232_; 
v_a_3203_ = lean_ctor_get(v___x_3202_, 0);
v_isSharedCheck_3232_ = !lean_is_exclusive(v___x_3202_);
if (v_isSharedCheck_3232_ == 0)
{
v___x_3205_ = v___x_3202_;
v_isShared_3206_ = v_isSharedCheck_3232_;
goto v_resetjp_3204_;
}
else
{
lean_inc(v_a_3203_);
lean_dec(v___x_3202_);
v___x_3205_ = lean_box(0);
v_isShared_3206_ = v_isSharedCheck_3232_;
goto v_resetjp_3204_;
}
v_resetjp_3204_:
{
lean_object* v_toRingState_3207_; lean_object* v_denote_3208_; uint8_t v___x_3209_; 
v_toRingState_3207_ = lean_ctor_get(v_a_3203_, 0);
lean_inc_ref(v_toRingState_3207_);
lean_dec(v_a_3203_);
v_denote_3208_ = lean_ctor_get(v_toRingState_3207_, 2);
lean_inc_ref(v_denote_3208_);
lean_dec_ref(v_toRingState_3207_);
v___x_3209_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___redArg(v_denote_3208_, v_one_3190_);
lean_dec_ref(v_denote_3208_);
if (v___x_3209_ == 0)
{
lean_object* v___x_3210_; lean_object* v___x_3211_; lean_object* v___x_3212_; 
lean_del_object(v___x_3205_);
v___x_3210_ = lean_unsigned_to_nat(0u);
v___x_3211_ = lean_box(0);
lean_inc_ref(v_one_3190_);
v___x_3212_ = lean_grind_internalize(v_one_3190_, v___x_3210_, v___x_3211_, v___y_3192_, v___y_3193_, v___y_3194_, v___y_3195_, v___y_3196_, v___y_3197_, v___y_3198_, v___y_3199_, v___y_3200_, v___y_3201_);
if (lean_obj_tag(v___x_3212_) == 0)
{
lean_object* v___x_3214_; uint8_t v_isShared_3215_; uint8_t v_isSharedCheck_3219_; 
v_isSharedCheck_3219_ = !lean_is_exclusive(v___x_3212_);
if (v_isSharedCheck_3219_ == 0)
{
lean_object* v_unused_3220_; 
v_unused_3220_ = lean_ctor_get(v___x_3212_, 0);
lean_dec(v_unused_3220_);
v___x_3214_ = v___x_3212_;
v_isShared_3215_ = v_isSharedCheck_3219_;
goto v_resetjp_3213_;
}
else
{
lean_dec(v___x_3212_);
v___x_3214_ = lean_box(0);
v_isShared_3215_ = v_isSharedCheck_3219_;
goto v_resetjp_3213_;
}
v_resetjp_3213_:
{
lean_object* v___x_3217_; 
if (v_isShared_3215_ == 0)
{
lean_ctor_set(v___x_3214_, 0, v_one_3190_);
v___x_3217_ = v___x_3214_;
goto v_reusejp_3216_;
}
else
{
lean_object* v_reuseFailAlloc_3218_; 
v_reuseFailAlloc_3218_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3218_, 0, v_one_3190_);
v___x_3217_ = v_reuseFailAlloc_3218_;
goto v_reusejp_3216_;
}
v_reusejp_3216_:
{
return v___x_3217_;
}
}
}
else
{
lean_object* v_a_3221_; lean_object* v___x_3223_; uint8_t v_isShared_3224_; uint8_t v_isSharedCheck_3228_; 
lean_dec_ref(v_one_3190_);
v_a_3221_ = lean_ctor_get(v___x_3212_, 0);
v_isSharedCheck_3228_ = !lean_is_exclusive(v___x_3212_);
if (v_isSharedCheck_3228_ == 0)
{
v___x_3223_ = v___x_3212_;
v_isShared_3224_ = v_isSharedCheck_3228_;
goto v_resetjp_3222_;
}
else
{
lean_inc(v_a_3221_);
lean_dec(v___x_3212_);
v___x_3223_ = lean_box(0);
v_isShared_3224_ = v_isSharedCheck_3228_;
goto v_resetjp_3222_;
}
v_resetjp_3222_:
{
lean_object* v___x_3226_; 
if (v_isShared_3224_ == 0)
{
v___x_3226_ = v___x_3223_;
goto v_reusejp_3225_;
}
else
{
lean_object* v_reuseFailAlloc_3227_; 
v_reuseFailAlloc_3227_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3227_, 0, v_a_3221_);
v___x_3226_ = v_reuseFailAlloc_3227_;
goto v_reusejp_3225_;
}
v_reusejp_3225_:
{
return v___x_3226_;
}
}
}
}
else
{
lean_object* v___x_3230_; 
if (v_isShared_3206_ == 0)
{
lean_ctor_set(v___x_3205_, 0, v_one_3190_);
v___x_3230_ = v___x_3205_;
goto v_reusejp_3229_;
}
else
{
lean_object* v_reuseFailAlloc_3231_; 
v_reuseFailAlloc_3231_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3231_, 0, v_one_3190_);
v___x_3230_ = v_reuseFailAlloc_3231_;
goto v_reusejp_3229_;
}
v_reusejp_3229_:
{
return v___x_3230_;
}
}
}
}
else
{
lean_object* v_a_3233_; lean_object* v___x_3235_; uint8_t v_isShared_3236_; uint8_t v_isSharedCheck_3240_; 
lean_dec_ref(v_one_3190_);
v_a_3233_ = lean_ctor_get(v___x_3202_, 0);
v_isSharedCheck_3240_ = !lean_is_exclusive(v___x_3202_);
if (v_isSharedCheck_3240_ == 0)
{
v___x_3235_ = v___x_3202_;
v_isShared_3236_ = v_isSharedCheck_3240_;
goto v_resetjp_3234_;
}
else
{
lean_inc(v_a_3233_);
lean_dec(v___x_3202_);
v___x_3235_ = lean_box(0);
v_isShared_3236_ = v_isSharedCheck_3240_;
goto v_resetjp_3234_;
}
v_resetjp_3234_:
{
lean_object* v___x_3238_; 
if (v_isShared_3236_ == 0)
{
v___x_3238_ = v___x_3235_;
goto v_reusejp_3237_;
}
else
{
lean_object* v_reuseFailAlloc_3239_; 
v_reuseFailAlloc_3239_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3239_, 0, v_a_3233_);
v___x_3238_ = v_reuseFailAlloc_3239_;
goto v_reusejp_3237_;
}
v_reusejp_3237_:
{
return v___x_3238_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getOne___boxed(lean_object* v_a_3269_, lean_object* v_a_3270_, lean_object* v_a_3271_, lean_object* v_a_3272_, lean_object* v_a_3273_, lean_object* v_a_3274_, lean_object* v_a_3275_, lean_object* v_a_3276_, lean_object* v_a_3277_, lean_object* v_a_3278_, lean_object* v_a_3279_, lean_object* v_a_3280_){
_start:
{
lean_object* v_res_3281_; 
v_res_3281_ = l_Lean_Meta_Grind_Arith_CommRing_getOne(v_a_3269_, v_a_3270_, v_a_3271_, v_a_3272_, v_a_3273_, v_a_3274_, v_a_3275_, v_a_3276_, v_a_3277_, v_a_3278_, v_a_3279_);
lean_dec(v_a_3279_);
lean_dec_ref(v_a_3278_);
lean_dec(v_a_3277_);
lean_dec_ref(v_a_3276_);
lean_dec(v_a_3275_);
lean_dec_ref(v_a_3274_);
lean_dec(v_a_3273_);
lean_dec_ref(v_a_3272_);
lean_dec(v_a_3271_);
lean_dec(v_a_3270_);
lean_dec_ref(v_a_3269_);
return v_res_3281_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0(lean_object* v_00_u03b2_3282_, lean_object* v_x_3283_, lean_object* v_x_3284_){
_start:
{
uint8_t v___x_3285_; 
v___x_3285_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___redArg(v_x_3283_, v_x_3284_);
return v___x_3285_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___boxed(lean_object* v_00_u03b2_3286_, lean_object* v_x_3287_, lean_object* v_x_3288_){
_start:
{
uint8_t v_res_3289_; lean_object* v_r_3290_; 
v_res_3289_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0(v_00_u03b2_3286_, v_x_3287_, v_x_3288_);
lean_dec_ref(v_x_3288_);
lean_dec_ref(v_x_3287_);
v_r_3290_ = lean_box(v_res_3289_);
return v_r_3290_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0(lean_object* v_00_u03b2_3291_, lean_object* v_x_3292_, size_t v_x_3293_, lean_object* v_x_3294_){
_start:
{
uint8_t v___x_3295_; 
v___x_3295_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___redArg(v_x_3292_, v_x_3293_, v_x_3294_);
return v___x_3295_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3296_, lean_object* v_x_3297_, lean_object* v_x_3298_, lean_object* v_x_3299_){
_start:
{
size_t v_x_9996__boxed_3300_; uint8_t v_res_3301_; lean_object* v_r_3302_; 
v_x_9996__boxed_3300_ = lean_unbox_usize(v_x_3298_);
lean_dec(v_x_3298_);
v_res_3301_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0(v_00_u03b2_3296_, v_x_3297_, v_x_9996__boxed_3300_, v_x_3299_);
lean_dec_ref(v_x_3299_);
lean_dec_ref(v_x_3297_);
v_r_3302_ = lean_box(v_res_3301_);
return v_r_3302_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3303_, lean_object* v_keys_3304_, lean_object* v_vals_3305_, lean_object* v_heq_3306_, lean_object* v_i_3307_, lean_object* v_k_3308_){
_start:
{
uint8_t v___x_3309_; 
v___x_3309_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___redArg(v_keys_3304_, v_i_3307_, v_k_3308_);
return v___x_3309_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_3310_, lean_object* v_keys_3311_, lean_object* v_vals_3312_, lean_object* v_heq_3313_, lean_object* v_i_3314_, lean_object* v_k_3315_){
_start:
{
uint8_t v_res_3316_; lean_object* v_r_3317_; 
v_res_3316_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1(v_00_u03b2_3310_, v_keys_3311_, v_vals_3312_, v_heq_3313_, v_i_3314_, v_k_3315_);
lean_dec_ref(v_k_3315_);
lean_dec_ref(v_vals_3312_);
lean_dec_ref(v_keys_3311_);
v_r_3317_ = lean_box(v_res_3316_);
return v_r_3317_;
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
