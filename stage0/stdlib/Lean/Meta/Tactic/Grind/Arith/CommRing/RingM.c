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
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_975_, lean_object* v_vals_976_, lean_object* v_k_977_, lean_object* v_miss_978_, size_t v_i_979_){
_start:
{
size_t v___x_980_; uint8_t v___x_981_; 
v___x_980_ = lean_array_size(v_keys_975_);
v___x_981_ = lean_usize_dec_lt(v_i_979_, v___x_980_);
if (v___x_981_ == 0)
{
lean_inc(v_miss_978_);
return v_miss_978_;
}
else
{
lean_object* v_key_982_; size_t v___x_983_; size_t v___x_984_; uint8_t v___x_985_; 
v_key_982_ = lean_array_uget_borrowed(v_keys_975_, v_i_979_);
v___x_983_ = lean_ptr_addr(v_k_977_);
v___x_984_ = lean_ptr_addr(v_key_982_);
v___x_985_ = lean_usize_dec_eq(v___x_983_, v___x_984_);
if (v___x_985_ == 0)
{
size_t v___x_986_; size_t v___x_987_; 
v___x_986_ = ((size_t)1ULL);
v___x_987_ = lean_usize_add(v_i_979_, v___x_986_);
v_i_979_ = v___x_987_;
goto _start;
}
else
{
lean_object* v___x_989_; lean_object* v___x_990_; 
v___x_989_ = lean_array_uget_borrowed(v_vals_976_, v_i_979_);
lean_inc(v___x_989_);
v___x_990_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_990_, 0, v___x_989_);
return v___x_990_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_991_, lean_object* v_vals_992_, lean_object* v_k_993_, lean_object* v_miss_994_, lean_object* v_i_995_){
_start:
{
size_t v_i_boxed_996_; lean_object* v_res_997_; 
v_i_boxed_996_ = lean_unbox_usize(v_i_995_);
lean_dec(v_i_995_);
v_res_997_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___redArg(v_keys_991_, v_vals_992_, v_k_993_, v_miss_994_, v_i_boxed_996_);
lean_dec(v_miss_994_);
lean_dec_ref(v_k_993_);
lean_dec_ref(v_vals_992_);
lean_dec_ref(v_keys_991_);
return v_res_997_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___redArg(lean_object* v_x_998_, size_t v_x_999_, lean_object* v_x_1000_){
_start:
{
if (lean_ptr_tag(v_x_998_) == 0)
{
lean_object* v_es_1001_; lean_object* v___x_1002_; size_t v___x_1003_; size_t v___x_1004_; lean_object* v_j_1005_; lean_object* v___x_1006_; 
v_es_1001_ = lean_ctor_get(v_x_998_, 0);
v___x_1002_ = lean_box(2);
v___x_1003_ = ((size_t)31ULL);
v___x_1004_ = lean_usize_land(v_x_999_, v___x_1003_);
v_j_1005_ = lean_usize_to_nat(v___x_1004_);
v___x_1006_ = lean_array_get_borrowed(v___x_1002_, v_es_1001_, v_j_1005_);
lean_dec(v_j_1005_);
switch(lean_obj_tag(v___x_1006_))
{
case 0:
{
lean_object* v_key_1007_; lean_object* v_val_1008_; size_t v___x_1009_; size_t v___x_1010_; uint8_t v___x_1011_; 
v_key_1007_ = lean_ctor_get(v___x_1006_, 0);
v_val_1008_ = lean_ctor_get(v___x_1006_, 1);
v___x_1009_ = lean_ptr_addr(v_x_1000_);
v___x_1010_ = lean_ptr_addr(v_key_1007_);
v___x_1011_ = lean_usize_dec_eq(v___x_1009_, v___x_1010_);
if (v___x_1011_ == 0)
{
lean_object* v___x_1012_; 
v___x_1012_ = lean_box(0);
return v___x_1012_;
}
else
{
lean_object* v___x_1013_; 
lean_inc(v_val_1008_);
v___x_1013_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1013_, 0, v_val_1008_);
return v___x_1013_;
}
}
case 1:
{
lean_object* v_node_1014_; size_t v___x_1015_; size_t v___x_1016_; 
v_node_1014_ = lean_ctor_get(v___x_1006_, 0);
v___x_1015_ = ((size_t)5ULL);
v___x_1016_ = lean_usize_shift_right(v_x_999_, v___x_1015_);
v_x_998_ = v_node_1014_;
v_x_999_ = v___x_1016_;
goto _start;
}
case 2:
{
lean_object* v___x_1018_; 
v___x_1018_ = lean_box(0);
return v___x_1018_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1019_; lean_object* v_vs_1020_; lean_object* v___x_1021_; size_t v_i_1022_; lean_object* v___x_1023_; 
v_ks_1019_ = lean_ctor_get(v_x_998_, 0);
v_vs_1020_ = lean_ctor_get(v_x_998_, 1);
v___x_1021_ = lean_box(0);
v_i_1022_ = ((size_t)0ULL);
v___x_1023_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___redArg(v_ks_1019_, v_vs_1020_, v_x_1000_, v___x_1021_, v_i_1022_);
return v___x_1023_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_1024_, lean_object* v_x_1025_, lean_object* v_x_1026_){
_start:
{
size_t v_x_672__boxed_1027_; lean_object* v_res_1028_; 
v_x_672__boxed_1027_ = lean_unbox_usize(v_x_1025_);
lean_dec(v_x_1025_);
v_res_1028_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___redArg(v_x_1024_, v_x_672__boxed_1027_, v_x_1026_);
lean_dec_ref(v_x_1026_);
lean_dec_ref(v_x_1024_);
return v_res_1028_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___redArg(lean_object* v_x_1029_, lean_object* v_x_1030_){
_start:
{
size_t v___x_1031_; size_t v___x_1032_; size_t v___x_1033_; uint64_t v___x_1034_; size_t v___x_1035_; lean_object* v___x_1036_; 
v___x_1031_ = lean_ptr_addr(v_x_1030_);
v___x_1032_ = ((size_t)3ULL);
v___x_1033_ = lean_usize_shift_right(v___x_1031_, v___x_1032_);
v___x_1034_ = lean_usize_to_uint64(v___x_1033_);
v___x_1035_ = lean_uint64_to_usize(v___x_1034_);
v___x_1036_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___redArg(v_x_1029_, v___x_1035_, v_x_1030_);
return v___x_1036_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___redArg___boxed(lean_object* v_x_1037_, lean_object* v_x_1038_){
_start:
{
lean_object* v_res_1039_; 
v_res_1039_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___redArg(v_x_1037_, v_x_1038_);
lean_dec_ref(v_x_1038_);
lean_dec_ref(v_x_1037_);
return v_res_1039_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___redArg(lean_object* v_e_1040_, lean_object* v_a_1041_, lean_object* v_a_1042_){
_start:
{
lean_object* v___x_1044_; 
v___x_1044_ = l_Lean_Meta_Grind_Arith_CommRing_get_x27___redArg(v_a_1041_, v_a_1042_);
if (lean_ptr_tag(v___x_1044_) == 0)
{
lean_object* v_a_1045_; lean_object* v___x_1047_; uint8_t v_isShared_1048_; uint8_t v_isSharedCheck_1054_; 
v_a_1045_ = lean_ctor_get(v___x_1044_, 0);
v_isSharedCheck_1054_ = !lean_is_exclusive(v___x_1044_);
if (v_isSharedCheck_1054_ == 0)
{
v___x_1047_ = v___x_1044_;
v_isShared_1048_ = v_isSharedCheck_1054_;
goto v_resetjp_1046_;
}
else
{
lean_inc(v_a_1045_);
lean_dec(v___x_1044_);
v___x_1047_ = lean_box(0);
v_isShared_1048_ = v_isSharedCheck_1054_;
goto v_resetjp_1046_;
}
v_resetjp_1046_:
{
lean_object* v_exprToRingId_1049_; lean_object* v___x_1050_; lean_object* v___x_1052_; 
v_exprToRingId_1049_ = lean_ctor_get(v_a_1045_, 1);
lean_inc_ref(v_exprToRingId_1049_);
lean_dec(v_a_1045_);
v___x_1050_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___redArg(v_exprToRingId_1049_, v_e_1040_);
lean_dec_ref(v_exprToRingId_1049_);
if (v_isShared_1048_ == 0)
{
lean_ctor_set(v___x_1047_, 0, v___x_1050_);
v___x_1052_ = v___x_1047_;
goto v_reusejp_1051_;
}
else
{
lean_object* v_reuseFailAlloc_1053_; 
v_reuseFailAlloc_1053_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1053_, 0, v___x_1050_);
v___x_1052_ = v_reuseFailAlloc_1053_;
goto v_reusejp_1051_;
}
v_reusejp_1051_:
{
return v___x_1052_;
}
}
}
else
{
lean_object* v_a_1055_; lean_object* v___x_1057_; uint8_t v_isShared_1058_; uint8_t v_isSharedCheck_1062_; 
v_a_1055_ = lean_ctor_get(v___x_1044_, 0);
v_isSharedCheck_1062_ = !lean_is_exclusive(v___x_1044_);
if (v_isSharedCheck_1062_ == 0)
{
v___x_1057_ = v___x_1044_;
v_isShared_1058_ = v_isSharedCheck_1062_;
goto v_resetjp_1056_;
}
else
{
lean_inc(v_a_1055_);
lean_dec(v___x_1044_);
v___x_1057_ = lean_box(0);
v_isShared_1058_ = v_isSharedCheck_1062_;
goto v_resetjp_1056_;
}
v_resetjp_1056_:
{
lean_object* v___x_1060_; 
if (v_isShared_1058_ == 0)
{
v___x_1060_ = v___x_1057_;
goto v_reusejp_1059_;
}
else
{
lean_object* v_reuseFailAlloc_1061_; 
v_reuseFailAlloc_1061_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1061_, 0, v_a_1055_);
v___x_1060_ = v_reuseFailAlloc_1061_;
goto v_reusejp_1059_;
}
v_reusejp_1059_:
{
return v___x_1060_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___redArg___boxed(lean_object* v_e_1063_, lean_object* v_a_1064_, lean_object* v_a_1065_, lean_object* v_a_1066_){
_start:
{
lean_object* v_res_1067_; 
v_res_1067_ = l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___redArg(v_e_1063_, v_a_1064_, v_a_1065_);
lean_dec_ref(v_a_1065_);
lean_dec(v_a_1064_);
lean_dec_ref(v_e_1063_);
return v_res_1067_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f(lean_object* v_e_1068_, lean_object* v_a_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_, lean_object* v_a_1073_, lean_object* v_a_1074_, lean_object* v_a_1075_, lean_object* v_a_1076_, lean_object* v_a_1077_, lean_object* v_a_1078_){
_start:
{
lean_object* v___x_1080_; 
v___x_1080_ = l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___redArg(v_e_1068_, v_a_1069_, v_a_1077_);
return v___x_1080_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___boxed(lean_object* v_e_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_, lean_object* v_a_1084_, lean_object* v_a_1085_, lean_object* v_a_1086_, lean_object* v_a_1087_, lean_object* v_a_1088_, lean_object* v_a_1089_, lean_object* v_a_1090_, lean_object* v_a_1091_, lean_object* v_a_1092_){
_start:
{
lean_object* v_res_1093_; 
v_res_1093_ = l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f(v_e_1081_, v_a_1082_, v_a_1083_, v_a_1084_, v_a_1085_, v_a_1086_, v_a_1087_, v_a_1088_, v_a_1089_, v_a_1090_, v_a_1091_);
lean_dec(v_a_1091_);
lean_dec_ref(v_a_1090_);
lean_dec(v_a_1089_);
lean_dec_ref(v_a_1088_);
lean_dec(v_a_1087_);
lean_dec_ref(v_a_1086_);
lean_dec(v_a_1085_);
lean_dec_ref(v_a_1084_);
lean_dec(v_a_1083_);
lean_dec(v_a_1082_);
lean_dec_ref(v_e_1081_);
return v_res_1093_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0(lean_object* v_00_u03b2_1094_, lean_object* v_x_1095_, lean_object* v_x_1096_){
_start:
{
lean_object* v___x_1097_; 
v___x_1097_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___redArg(v_x_1095_, v_x_1096_);
return v___x_1097_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0___boxed(lean_object* v_00_u03b2_1098_, lean_object* v_x_1099_, lean_object* v_x_1100_){
_start:
{
lean_object* v_res_1101_; 
v_res_1101_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0(v_00_u03b2_1098_, v_x_1099_, v_x_1100_);
lean_dec_ref(v_x_1100_);
lean_dec_ref(v_x_1099_);
return v_res_1101_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0(lean_object* v_00_u03b2_1102_, lean_object* v_x_1103_, size_t v_x_1104_, lean_object* v_x_1105_){
_start:
{
lean_object* v___x_1106_; 
v___x_1106_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___redArg(v_x_1103_, v_x_1104_, v_x_1105_);
return v___x_1106_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1107_, lean_object* v_x_1108_, lean_object* v_x_1109_, lean_object* v_x_1110_){
_start:
{
size_t v_x_793__boxed_1111_; lean_object* v_res_1112_; 
v_x_793__boxed_1111_ = lean_unbox_usize(v_x_1109_);
lean_dec(v_x_1109_);
v_res_1112_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0(v_00_u03b2_1107_, v_x_1108_, v_x_793__boxed_1111_, v_x_1110_);
lean_dec_ref(v_x_1110_);
lean_dec_ref(v_x_1108_);
return v_res_1112_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1113_, lean_object* v_keys_1114_, lean_object* v_vals_1115_, lean_object* v_heq_1116_, lean_object* v_k_1117_, lean_object* v_miss_1118_, size_t v_i_1119_){
_start:
{
lean_object* v___x_1120_; 
v___x_1120_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___redArg(v_keys_1114_, v_vals_1115_, v_k_1117_, v_miss_1118_, v_i_1119_);
return v___x_1120_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1121_, lean_object* v_keys_1122_, lean_object* v_vals_1123_, lean_object* v_heq_1124_, lean_object* v_k_1125_, lean_object* v_miss_1126_, lean_object* v_i_1127_){
_start:
{
size_t v_i_boxed_1128_; lean_object* v_res_1129_; 
v_i_boxed_1128_ = lean_unbox_usize(v_i_1127_);
lean_dec(v_i_1127_);
v_res_1129_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f_spec__0_spec__0_spec__1(v_00_u03b2_1121_, v_keys_1122_, v_vals_1123_, v_heq_1124_, v_k_1125_, v_miss_1126_, v_i_boxed_1128_);
lean_dec(v_miss_1126_);
lean_dec_ref(v_k_1125_);
lean_dec_ref(v_vals_1123_);
lean_dec_ref(v_keys_1122_);
return v_res_1129_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___redArg___lam__0(lean_object* v_toPure_1130_, lean_object* v_____do__lift_1131_){
_start:
{
lean_object* v_charInst_x3f_1135_; 
v_charInst_x3f_1135_ = lean_ctor_get(v_____do__lift_1131_, 5);
lean_inc(v_charInst_x3f_1135_);
lean_dec_ref(v_____do__lift_1131_);
if (lean_obj_tag(v_charInst_x3f_1135_) == 1)
{
lean_object* v_val_1136_; lean_object* v___x_1138_; uint8_t v_isShared_1139_; uint8_t v_isSharedCheck_1147_; 
v_val_1136_ = lean_ctor_get(v_charInst_x3f_1135_, 0);
v_isSharedCheck_1147_ = !lean_is_exclusive(v_charInst_x3f_1135_);
if (v_isSharedCheck_1147_ == 0)
{
v___x_1138_ = v_charInst_x3f_1135_;
v_isShared_1139_ = v_isSharedCheck_1147_;
goto v_resetjp_1137_;
}
else
{
lean_inc(v_val_1136_);
lean_dec(v_charInst_x3f_1135_);
v___x_1138_ = lean_box(0);
v_isShared_1139_ = v_isSharedCheck_1147_;
goto v_resetjp_1137_;
}
v_resetjp_1137_:
{
lean_object* v_snd_1140_; lean_object* v___x_1141_; uint8_t v___x_1142_; 
v_snd_1140_ = lean_ctor_get(v_val_1136_, 1);
lean_inc(v_snd_1140_);
lean_dec(v_val_1136_);
v___x_1141_ = lean_unsigned_to_nat(0u);
v___x_1142_ = lean_nat_dec_eq(v_snd_1140_, v___x_1141_);
if (v___x_1142_ == 0)
{
lean_object* v___x_1144_; 
if (v_isShared_1139_ == 0)
{
lean_ctor_set(v___x_1138_, 0, v_snd_1140_);
v___x_1144_ = v___x_1138_;
goto v_reusejp_1143_;
}
else
{
lean_object* v_reuseFailAlloc_1146_; 
v_reuseFailAlloc_1146_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1146_, 0, v_snd_1140_);
v___x_1144_ = v_reuseFailAlloc_1146_;
goto v_reusejp_1143_;
}
v_reusejp_1143_:
{
lean_object* v___x_1145_; 
v___x_1145_ = lean_apply_2(v_toPure_1130_, lean_box(0), v___x_1144_);
return v___x_1145_;
}
}
else
{
lean_dec(v_snd_1140_);
lean_del_object(v___x_1138_);
goto v___jp_1132_;
}
}
}
else
{
lean_dec(v_charInst_x3f_1135_);
goto v___jp_1132_;
}
v___jp_1132_:
{
lean_object* v___x_1133_; lean_object* v___x_1134_; 
v___x_1133_ = lean_box(0);
v___x_1134_ = lean_apply_2(v_toPure_1130_, lean_box(0), v___x_1133_);
return v___x_1134_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___redArg(lean_object* v_inst_1148_, lean_object* v_inst_1149_){
_start:
{
lean_object* v_toApplicative_1150_; lean_object* v_toBind_1151_; lean_object* v_getRing_1152_; lean_object* v_toPure_1153_; lean_object* v___f_1154_; lean_object* v___x_1155_; 
v_toApplicative_1150_ = lean_ctor_get(v_inst_1148_, 0);
lean_inc_ref(v_toApplicative_1150_);
v_toBind_1151_ = lean_ctor_get(v_inst_1148_, 1);
lean_inc(v_toBind_1151_);
lean_dec_ref(v_inst_1148_);
v_getRing_1152_ = lean_ctor_get(v_inst_1149_, 0);
lean_inc(v_getRing_1152_);
lean_dec_ref(v_inst_1149_);
v_toPure_1153_ = lean_ctor_get(v_toApplicative_1150_, 1);
lean_inc(v_toPure_1153_);
lean_dec_ref(v_toApplicative_1150_);
v___f_1154_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1154_, 0, v_toPure_1153_);
v___x_1155_ = lean_apply_4(v_toBind_1151_, lean_box(0), lean_box(0), v_getRing_1152_, v___f_1154_);
return v___x_1155_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f(lean_object* v_m_1156_, lean_object* v_inst_1157_, lean_object* v_inst_1158_){
_start:
{
lean_object* v___x_1159_; 
v___x_1159_ = l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___redArg(v_inst_1157_, v_inst_1158_);
return v___x_1159_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroCharInst_x3f___redArg___lam__0(lean_object* v_toPure_1160_, lean_object* v_____do__lift_1161_){
_start:
{
lean_object* v_charInst_x3f_1165_; 
v_charInst_x3f_1165_ = lean_ctor_get(v_____do__lift_1161_, 5);
lean_inc(v_charInst_x3f_1165_);
lean_dec_ref(v_____do__lift_1161_);
if (lean_obj_tag(v_charInst_x3f_1165_) == 1)
{
lean_object* v_val_1166_; lean_object* v_snd_1167_; lean_object* v___x_1168_; uint8_t v___x_1169_; 
v_val_1166_ = lean_ctor_get(v_charInst_x3f_1165_, 0);
v_snd_1167_ = lean_ctor_get(v_val_1166_, 1);
v___x_1168_ = lean_unsigned_to_nat(0u);
v___x_1169_ = lean_nat_dec_eq(v_snd_1167_, v___x_1168_);
if (v___x_1169_ == 0)
{
lean_object* v___x_1170_; 
v___x_1170_ = lean_apply_2(v_toPure_1160_, lean_box(0), v_charInst_x3f_1165_);
return v___x_1170_;
}
else
{
lean_dec_ref_known(v_charInst_x3f_1165_, 1);
goto v___jp_1162_;
}
}
else
{
lean_dec(v_charInst_x3f_1165_);
goto v___jp_1162_;
}
v___jp_1162_:
{
lean_object* v___x_1163_; lean_object* v___x_1164_; 
v___x_1163_ = lean_box(0);
v___x_1164_ = lean_apply_2(v_toPure_1160_, lean_box(0), v___x_1163_);
return v___x_1164_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroCharInst_x3f___redArg(lean_object* v_inst_1171_, lean_object* v_inst_1172_){
_start:
{
lean_object* v_toApplicative_1173_; lean_object* v_toBind_1174_; lean_object* v_getRing_1175_; lean_object* v_toPure_1176_; lean_object* v___f_1177_; lean_object* v___x_1178_; 
v_toApplicative_1173_ = lean_ctor_get(v_inst_1171_, 0);
lean_inc_ref(v_toApplicative_1173_);
v_toBind_1174_ = lean_ctor_get(v_inst_1171_, 1);
lean_inc(v_toBind_1174_);
lean_dec_ref(v_inst_1171_);
v_getRing_1175_ = lean_ctor_get(v_inst_1172_, 0);
lean_inc(v_getRing_1175_);
lean_dec_ref(v_inst_1172_);
v_toPure_1176_ = lean_ctor_get(v_toApplicative_1173_, 1);
lean_inc(v_toPure_1176_);
lean_dec_ref(v_toApplicative_1173_);
v___f_1177_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_nonzeroCharInst_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1177_, 0, v_toPure_1176_);
v___x_1178_ = lean_apply_4(v_toBind_1174_, lean_box(0), lean_box(0), v_getRing_1175_, v___f_1177_);
return v___x_1178_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroCharInst_x3f(lean_object* v_m_1179_, lean_object* v_inst_1180_, lean_object* v_inst_1181_){
_start:
{
lean_object* v___x_1182_; 
v___x_1182_ = l_Lean_Meta_Grind_Arith_CommRing_nonzeroCharInst_x3f___redArg(v_inst_1180_, v_inst_1181_);
return v___x_1182_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_charOneInst_x3f___redArg___lam__0(lean_object* v_toPure_1183_, lean_object* v_____do__lift_1184_){
_start:
{
lean_object* v_charInst_x3f_1188_; 
v_charInst_x3f_1188_ = lean_ctor_get(v_____do__lift_1184_, 5);
lean_inc(v_charInst_x3f_1188_);
lean_dec_ref(v_____do__lift_1184_);
if (lean_obj_tag(v_charInst_x3f_1188_) == 1)
{
lean_object* v_val_1189_; lean_object* v___x_1191_; uint8_t v_isShared_1192_; uint8_t v_isSharedCheck_1201_; 
v_val_1189_ = lean_ctor_get(v_charInst_x3f_1188_, 0);
v_isSharedCheck_1201_ = !lean_is_exclusive(v_charInst_x3f_1188_);
if (v_isSharedCheck_1201_ == 0)
{
v___x_1191_ = v_charInst_x3f_1188_;
v_isShared_1192_ = v_isSharedCheck_1201_;
goto v_resetjp_1190_;
}
else
{
lean_inc(v_val_1189_);
lean_dec(v_charInst_x3f_1188_);
v___x_1191_ = lean_box(0);
v_isShared_1192_ = v_isSharedCheck_1201_;
goto v_resetjp_1190_;
}
v_resetjp_1190_:
{
lean_object* v_fst_1193_; lean_object* v_snd_1194_; lean_object* v___x_1195_; uint8_t v___x_1196_; 
v_fst_1193_ = lean_ctor_get(v_val_1189_, 0);
lean_inc(v_fst_1193_);
v_snd_1194_ = lean_ctor_get(v_val_1189_, 1);
lean_inc(v_snd_1194_);
lean_dec(v_val_1189_);
v___x_1195_ = lean_unsigned_to_nat(1u);
v___x_1196_ = lean_nat_dec_eq(v_snd_1194_, v___x_1195_);
lean_dec(v_snd_1194_);
if (v___x_1196_ == 0)
{
lean_dec(v_fst_1193_);
lean_del_object(v___x_1191_);
goto v___jp_1185_;
}
else
{
lean_object* v___x_1198_; 
if (v_isShared_1192_ == 0)
{
lean_ctor_set(v___x_1191_, 0, v_fst_1193_);
v___x_1198_ = v___x_1191_;
goto v_reusejp_1197_;
}
else
{
lean_object* v_reuseFailAlloc_1200_; 
v_reuseFailAlloc_1200_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1200_, 0, v_fst_1193_);
v___x_1198_ = v_reuseFailAlloc_1200_;
goto v_reusejp_1197_;
}
v_reusejp_1197_:
{
lean_object* v___x_1199_; 
v___x_1199_ = lean_apply_2(v_toPure_1183_, lean_box(0), v___x_1198_);
return v___x_1199_;
}
}
}
}
else
{
lean_dec(v_charInst_x3f_1188_);
goto v___jp_1185_;
}
v___jp_1185_:
{
lean_object* v___x_1186_; lean_object* v___x_1187_; 
v___x_1186_ = lean_box(0);
v___x_1187_ = lean_apply_2(v_toPure_1183_, lean_box(0), v___x_1186_);
return v___x_1187_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_charOneInst_x3f___redArg(lean_object* v_inst_1202_, lean_object* v_inst_1203_){
_start:
{
lean_object* v_toApplicative_1204_; lean_object* v_toBind_1205_; lean_object* v_getRing_1206_; lean_object* v_toPure_1207_; lean_object* v___f_1208_; lean_object* v___x_1209_; 
v_toApplicative_1204_ = lean_ctor_get(v_inst_1202_, 0);
lean_inc_ref(v_toApplicative_1204_);
v_toBind_1205_ = lean_ctor_get(v_inst_1202_, 1);
lean_inc(v_toBind_1205_);
lean_dec_ref(v_inst_1202_);
v_getRing_1206_ = lean_ctor_get(v_inst_1203_, 0);
lean_inc(v_getRing_1206_);
lean_dec_ref(v_inst_1203_);
v_toPure_1207_ = lean_ctor_get(v_toApplicative_1204_, 1);
lean_inc(v_toPure_1207_);
lean_dec_ref(v_toApplicative_1204_);
v___f_1208_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_charOneInst_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1208_, 0, v_toPure_1207_);
v___x_1209_ = lean_apply_4(v_toBind_1205_, lean_box(0), lean_box(0), v_getRing_1206_, v___f_1208_);
return v___x_1209_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_charOneInst_x3f(lean_object* v_m_1210_, lean_object* v_inst_1211_, lean_object* v_inst_1212_){
_start:
{
lean_object* v___x_1213_; 
v___x_1213_ = l_Lean_Meta_Grind_Arith_CommRing_charOneInst_x3f___redArg(v_inst_1211_, v_inst_1212_);
return v___x_1213_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisorsInst_x3f(lean_object* v_a_1214_, lean_object* v_a_1215_, lean_object* v_a_1216_, lean_object* v_a_1217_, lean_object* v_a_1218_, lean_object* v_a_1219_, lean_object* v_a_1220_, lean_object* v_a_1221_, lean_object* v_a_1222_, lean_object* v_a_1223_, lean_object* v_a_1224_){
_start:
{
lean_object* v___x_1226_; 
v___x_1226_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_1214_, v_a_1215_, v_a_1216_, v_a_1217_, v_a_1218_, v_a_1219_, v_a_1220_, v_a_1221_, v_a_1222_, v_a_1223_, v_a_1224_);
if (lean_ptr_tag(v___x_1226_) == 0)
{
lean_object* v_a_1227_; lean_object* v___x_1229_; uint8_t v_isShared_1230_; uint8_t v_isSharedCheck_1235_; 
v_a_1227_ = lean_ctor_get(v___x_1226_, 0);
v_isSharedCheck_1235_ = !lean_is_exclusive(v___x_1226_);
if (v_isSharedCheck_1235_ == 0)
{
v___x_1229_ = v___x_1226_;
v_isShared_1230_ = v_isSharedCheck_1235_;
goto v_resetjp_1228_;
}
else
{
lean_inc(v_a_1227_);
lean_dec(v___x_1226_);
v___x_1229_ = lean_box(0);
v_isShared_1230_ = v_isSharedCheck_1235_;
goto v_resetjp_1228_;
}
v_resetjp_1228_:
{
lean_object* v_noZeroDivInst_x3f_1231_; lean_object* v___x_1233_; 
v_noZeroDivInst_x3f_1231_ = lean_ctor_get(v_a_1227_, 7);
lean_inc(v_noZeroDivInst_x3f_1231_);
lean_dec(v_a_1227_);
if (v_isShared_1230_ == 0)
{
lean_ctor_set(v___x_1229_, 0, v_noZeroDivInst_x3f_1231_);
v___x_1233_ = v___x_1229_;
goto v_reusejp_1232_;
}
else
{
lean_object* v_reuseFailAlloc_1234_; 
v_reuseFailAlloc_1234_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1234_, 0, v_noZeroDivInst_x3f_1231_);
v___x_1233_ = v_reuseFailAlloc_1234_;
goto v_reusejp_1232_;
}
v_reusejp_1232_:
{
return v___x_1233_;
}
}
}
else
{
lean_object* v_a_1236_; lean_object* v___x_1238_; uint8_t v_isShared_1239_; uint8_t v_isSharedCheck_1243_; 
v_a_1236_ = lean_ctor_get(v___x_1226_, 0);
v_isSharedCheck_1243_ = !lean_is_exclusive(v___x_1226_);
if (v_isSharedCheck_1243_ == 0)
{
v___x_1238_ = v___x_1226_;
v_isShared_1239_ = v_isSharedCheck_1243_;
goto v_resetjp_1237_;
}
else
{
lean_inc(v_a_1236_);
lean_dec(v___x_1226_);
v___x_1238_ = lean_box(0);
v_isShared_1239_ = v_isSharedCheck_1243_;
goto v_resetjp_1237_;
}
v_resetjp_1237_:
{
lean_object* v___x_1241_; 
if (v_isShared_1239_ == 0)
{
v___x_1241_ = v___x_1238_;
goto v_reusejp_1240_;
}
else
{
lean_object* v_reuseFailAlloc_1242_; 
v_reuseFailAlloc_1242_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1242_, 0, v_a_1236_);
v___x_1241_ = v_reuseFailAlloc_1242_;
goto v_reusejp_1240_;
}
v_reusejp_1240_:
{
return v___x_1241_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisorsInst_x3f___boxed(lean_object* v_a_1244_, lean_object* v_a_1245_, lean_object* v_a_1246_, lean_object* v_a_1247_, lean_object* v_a_1248_, lean_object* v_a_1249_, lean_object* v_a_1250_, lean_object* v_a_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_, lean_object* v_a_1254_, lean_object* v_a_1255_){
_start:
{
lean_object* v_res_1256_; 
v_res_1256_ = l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisorsInst_x3f(v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_, v_a_1250_, v_a_1251_, v_a_1252_, v_a_1253_, v_a_1254_);
lean_dec(v_a_1254_);
lean_dec_ref(v_a_1253_);
lean_dec(v_a_1252_);
lean_dec_ref(v_a_1251_);
lean_dec(v_a_1250_);
lean_dec_ref(v_a_1249_);
lean_dec(v_a_1248_);
lean_dec_ref(v_a_1247_);
lean_dec(v_a_1246_);
lean_dec(v_a_1245_);
lean_dec_ref(v_a_1244_);
return v_res_1256_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisors(lean_object* v_a_1257_, lean_object* v_a_1258_, lean_object* v_a_1259_, lean_object* v_a_1260_, lean_object* v_a_1261_, lean_object* v_a_1262_, lean_object* v_a_1263_, lean_object* v_a_1264_, lean_object* v_a_1265_, lean_object* v_a_1266_, lean_object* v_a_1267_){
_start:
{
lean_object* v___x_1269_; 
v___x_1269_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_1257_, v_a_1258_, v_a_1259_, v_a_1260_, v_a_1261_, v_a_1262_, v_a_1263_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_);
if (lean_ptr_tag(v___x_1269_) == 0)
{
lean_object* v_a_1270_; lean_object* v___x_1272_; uint8_t v_isShared_1273_; uint8_t v_isSharedCheck_1285_; 
v_a_1270_ = lean_ctor_get(v___x_1269_, 0);
v_isSharedCheck_1285_ = !lean_is_exclusive(v___x_1269_);
if (v_isSharedCheck_1285_ == 0)
{
v___x_1272_ = v___x_1269_;
v_isShared_1273_ = v_isSharedCheck_1285_;
goto v_resetjp_1271_;
}
else
{
lean_inc(v_a_1270_);
lean_dec(v___x_1269_);
v___x_1272_ = lean_box(0);
v_isShared_1273_ = v_isSharedCheck_1285_;
goto v_resetjp_1271_;
}
v_resetjp_1271_:
{
lean_object* v_noZeroDivInst_x3f_1274_; 
v_noZeroDivInst_x3f_1274_ = lean_ctor_get(v_a_1270_, 7);
lean_inc(v_noZeroDivInst_x3f_1274_);
lean_dec(v_a_1270_);
if (!lean_is_scalar(v_noZeroDivInst_x3f_1274_))
{
uint8_t v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1283_; 
lean_dec_ref_known(v_noZeroDivInst_x3f_1274_, 1);
v___x_1280_ = 1;
v___x_1281_ = lean_box(v___x_1280_);
if (v_isShared_1273_ == 0)
{
lean_ctor_set(v___x_1272_, 0, v___x_1281_);
v___x_1283_ = v___x_1272_;
goto v_reusejp_1282_;
}
else
{
lean_object* v_reuseFailAlloc_1284_; 
v_reuseFailAlloc_1284_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1284_, 0, v___x_1281_);
v___x_1283_ = v_reuseFailAlloc_1284_;
goto v_reusejp_1282_;
}
v_reusejp_1282_:
{
return v___x_1283_;
}
}
else
{
uint8_t v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1278_; 
v___x_1275_ = 0;
v___x_1276_ = lean_box(v___x_1275_);
if (v_isShared_1273_ == 0)
{
lean_ctor_set(v___x_1272_, 0, v___x_1276_);
v___x_1278_ = v___x_1272_;
goto v_reusejp_1277_;
}
else
{
lean_object* v_reuseFailAlloc_1279_; 
v_reuseFailAlloc_1279_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1279_, 0, v___x_1276_);
v___x_1278_ = v_reuseFailAlloc_1279_;
goto v_reusejp_1277_;
}
v_reusejp_1277_:
{
return v___x_1278_;
}
}
}
}
else
{
lean_object* v_a_1286_; lean_object* v___x_1288_; uint8_t v_isShared_1289_; uint8_t v_isSharedCheck_1293_; 
v_a_1286_ = lean_ctor_get(v___x_1269_, 0);
v_isSharedCheck_1293_ = !lean_is_exclusive(v___x_1269_);
if (v_isSharedCheck_1293_ == 0)
{
v___x_1288_ = v___x_1269_;
v_isShared_1289_ = v_isSharedCheck_1293_;
goto v_resetjp_1287_;
}
else
{
lean_inc(v_a_1286_);
lean_dec(v___x_1269_);
v___x_1288_ = lean_box(0);
v_isShared_1289_ = v_isSharedCheck_1293_;
goto v_resetjp_1287_;
}
v_resetjp_1287_:
{
lean_object* v___x_1291_; 
if (v_isShared_1289_ == 0)
{
v___x_1291_ = v___x_1288_;
goto v_reusejp_1290_;
}
else
{
lean_object* v_reuseFailAlloc_1292_; 
v_reuseFailAlloc_1292_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1292_, 0, v_a_1286_);
v___x_1291_ = v_reuseFailAlloc_1292_;
goto v_reusejp_1290_;
}
v_reusejp_1290_:
{
return v___x_1291_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisors___boxed(lean_object* v_a_1294_, lean_object* v_a_1295_, lean_object* v_a_1296_, lean_object* v_a_1297_, lean_object* v_a_1298_, lean_object* v_a_1299_, lean_object* v_a_1300_, lean_object* v_a_1301_, lean_object* v_a_1302_, lean_object* v_a_1303_, lean_object* v_a_1304_, lean_object* v_a_1305_){
_start:
{
lean_object* v_res_1306_; 
v_res_1306_ = l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisors(v_a_1294_, v_a_1295_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_, v_a_1300_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_);
lean_dec(v_a_1304_);
lean_dec_ref(v_a_1303_);
lean_dec(v_a_1302_);
lean_dec_ref(v_a_1301_);
lean_dec(v_a_1300_);
lean_dec_ref(v_a_1299_);
lean_dec(v_a_1298_);
lean_dec_ref(v_a_1297_);
lean_dec(v_a_1296_);
lean_dec(v_a_1295_);
lean_dec_ref(v_a_1294_);
return v_res_1306_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_hasChar(lean_object* v_a_1307_, lean_object* v_a_1308_, lean_object* v_a_1309_, lean_object* v_a_1310_, lean_object* v_a_1311_, lean_object* v_a_1312_, lean_object* v_a_1313_, lean_object* v_a_1314_, lean_object* v_a_1315_, lean_object* v_a_1316_, lean_object* v_a_1317_){
_start:
{
lean_object* v___x_1319_; 
v___x_1319_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_1307_, v_a_1308_, v_a_1309_, v_a_1310_, v_a_1311_, v_a_1312_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_, v_a_1317_);
if (lean_ptr_tag(v___x_1319_) == 0)
{
lean_object* v_a_1320_; lean_object* v___x_1322_; uint8_t v_isShared_1323_; uint8_t v_isSharedCheck_1336_; 
v_a_1320_ = lean_ctor_get(v___x_1319_, 0);
v_isSharedCheck_1336_ = !lean_is_exclusive(v___x_1319_);
if (v_isSharedCheck_1336_ == 0)
{
v___x_1322_ = v___x_1319_;
v_isShared_1323_ = v_isSharedCheck_1336_;
goto v_resetjp_1321_;
}
else
{
lean_inc(v_a_1320_);
lean_dec(v___x_1319_);
v___x_1322_ = lean_box(0);
v_isShared_1323_ = v_isSharedCheck_1336_;
goto v_resetjp_1321_;
}
v_resetjp_1321_:
{
lean_object* v_toRing_1324_; lean_object* v_charInst_x3f_1325_; 
v_toRing_1324_ = lean_ctor_get(v_a_1320_, 0);
lean_inc_ref(v_toRing_1324_);
lean_dec(v_a_1320_);
v_charInst_x3f_1325_ = lean_ctor_get(v_toRing_1324_, 5);
lean_inc(v_charInst_x3f_1325_);
lean_dec_ref(v_toRing_1324_);
if (!lean_is_scalar(v_charInst_x3f_1325_))
{
uint8_t v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1334_; 
lean_dec_ref_known(v_charInst_x3f_1325_, 1);
v___x_1331_ = 1;
v___x_1332_ = lean_box(v___x_1331_);
if (v_isShared_1323_ == 0)
{
lean_ctor_set(v___x_1322_, 0, v___x_1332_);
v___x_1334_ = v___x_1322_;
goto v_reusejp_1333_;
}
else
{
lean_object* v_reuseFailAlloc_1335_; 
v_reuseFailAlloc_1335_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1335_, 0, v___x_1332_);
v___x_1334_ = v_reuseFailAlloc_1335_;
goto v_reusejp_1333_;
}
v_reusejp_1333_:
{
return v___x_1334_;
}
}
else
{
uint8_t v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1329_; 
v___x_1326_ = 0;
v___x_1327_ = lean_box(v___x_1326_);
if (v_isShared_1323_ == 0)
{
lean_ctor_set(v___x_1322_, 0, v___x_1327_);
v___x_1329_ = v___x_1322_;
goto v_reusejp_1328_;
}
else
{
lean_object* v_reuseFailAlloc_1330_; 
v_reuseFailAlloc_1330_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1330_, 0, v___x_1327_);
v___x_1329_ = v_reuseFailAlloc_1330_;
goto v_reusejp_1328_;
}
v_reusejp_1328_:
{
return v___x_1329_;
}
}
}
}
else
{
lean_object* v_a_1337_; lean_object* v___x_1339_; uint8_t v_isShared_1340_; uint8_t v_isSharedCheck_1344_; 
v_a_1337_ = lean_ctor_get(v___x_1319_, 0);
v_isSharedCheck_1344_ = !lean_is_exclusive(v___x_1319_);
if (v_isSharedCheck_1344_ == 0)
{
v___x_1339_ = v___x_1319_;
v_isShared_1340_ = v_isSharedCheck_1344_;
goto v_resetjp_1338_;
}
else
{
lean_inc(v_a_1337_);
lean_dec(v___x_1319_);
v___x_1339_ = lean_box(0);
v_isShared_1340_ = v_isSharedCheck_1344_;
goto v_resetjp_1338_;
}
v_resetjp_1338_:
{
lean_object* v___x_1342_; 
if (v_isShared_1340_ == 0)
{
v___x_1342_ = v___x_1339_;
goto v_reusejp_1341_;
}
else
{
lean_object* v_reuseFailAlloc_1343_; 
v_reuseFailAlloc_1343_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1343_, 0, v_a_1337_);
v___x_1342_ = v_reuseFailAlloc_1343_;
goto v_reusejp_1341_;
}
v_reusejp_1341_:
{
return v___x_1342_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_hasChar___boxed(lean_object* v_a_1345_, lean_object* v_a_1346_, lean_object* v_a_1347_, lean_object* v_a_1348_, lean_object* v_a_1349_, lean_object* v_a_1350_, lean_object* v_a_1351_, lean_object* v_a_1352_, lean_object* v_a_1353_, lean_object* v_a_1354_, lean_object* v_a_1355_, lean_object* v_a_1356_){
_start:
{
lean_object* v_res_1357_; 
v_res_1357_ = l_Lean_Meta_Grind_Arith_CommRing_hasChar(v_a_1345_, v_a_1346_, v_a_1347_, v_a_1348_, v_a_1349_, v_a_1350_, v_a_1351_, v_a_1352_, v_a_1353_, v_a_1354_, v_a_1355_);
lean_dec(v_a_1355_);
lean_dec_ref(v_a_1354_);
lean_dec(v_a_1353_);
lean_dec_ref(v_a_1352_);
lean_dec(v_a_1351_);
lean_dec_ref(v_a_1350_);
lean_dec(v_a_1349_);
lean_dec_ref(v_a_1348_);
lean_dec(v_a_1347_);
lean_dec(v_a_1346_);
lean_dec_ref(v_a_1345_);
return v_res_1357_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__1(void){
_start:
{
lean_object* v___x_1359_; lean_object* v___x_1360_; 
v___x_1359_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__0));
v___x_1360_ = l_Lean_stringToMessageData(v___x_1359_);
return v___x_1360_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getCharInst(lean_object* v_a_1361_, lean_object* v_a_1362_, lean_object* v_a_1363_, lean_object* v_a_1364_, lean_object* v_a_1365_, lean_object* v_a_1366_, lean_object* v_a_1367_, lean_object* v_a_1368_, lean_object* v_a_1369_, lean_object* v_a_1370_, lean_object* v_a_1371_){
_start:
{
lean_object* v___x_1373_; 
v___x_1373_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_, v_a_1365_, v_a_1366_, v_a_1367_, v_a_1368_, v_a_1369_, v_a_1370_, v_a_1371_);
if (lean_ptr_tag(v___x_1373_) == 0)
{
lean_object* v_a_1374_; lean_object* v___x_1376_; uint8_t v_isShared_1377_; uint8_t v_isSharedCheck_1386_; 
v_a_1374_ = lean_ctor_get(v___x_1373_, 0);
v_isSharedCheck_1386_ = !lean_is_exclusive(v___x_1373_);
if (v_isSharedCheck_1386_ == 0)
{
v___x_1376_ = v___x_1373_;
v_isShared_1377_ = v_isSharedCheck_1386_;
goto v_resetjp_1375_;
}
else
{
lean_inc(v_a_1374_);
lean_dec(v___x_1373_);
v___x_1376_ = lean_box(0);
v_isShared_1377_ = v_isSharedCheck_1386_;
goto v_resetjp_1375_;
}
v_resetjp_1375_:
{
lean_object* v_toRing_1378_; lean_object* v_charInst_x3f_1379_; 
v_toRing_1378_ = lean_ctor_get(v_a_1374_, 0);
lean_inc_ref(v_toRing_1378_);
lean_dec(v_a_1374_);
v_charInst_x3f_1379_ = lean_ctor_get(v_toRing_1378_, 5);
lean_inc(v_charInst_x3f_1379_);
lean_dec_ref(v_toRing_1378_);
if (lean_obj_tag(v_charInst_x3f_1379_) == 1)
{
lean_object* v_val_1380_; lean_object* v___x_1382_; 
v_val_1380_ = lean_ctor_get(v_charInst_x3f_1379_, 0);
lean_inc(v_val_1380_);
lean_dec_ref_known(v_charInst_x3f_1379_, 1);
if (v_isShared_1377_ == 0)
{
lean_ctor_set(v___x_1376_, 0, v_val_1380_);
v___x_1382_ = v___x_1376_;
goto v_reusejp_1381_;
}
else
{
lean_object* v_reuseFailAlloc_1383_; 
v_reuseFailAlloc_1383_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1383_, 0, v_val_1380_);
v___x_1382_ = v_reuseFailAlloc_1383_;
goto v_reusejp_1381_;
}
v_reusejp_1381_:
{
return v___x_1382_;
}
}
else
{
lean_object* v___x_1384_; lean_object* v___x_1385_; 
lean_dec(v_charInst_x3f_1379_);
lean_del_object(v___x_1376_);
v___x_1384_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_getCharInst___closed__1);
v___x_1385_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing_spec__0___redArg(v___x_1384_, v_a_1368_, v_a_1369_, v_a_1370_, v_a_1371_);
return v___x_1385_;
}
}
}
else
{
lean_object* v_a_1387_; lean_object* v___x_1389_; uint8_t v_isShared_1390_; uint8_t v_isSharedCheck_1394_; 
v_a_1387_ = lean_ctor_get(v___x_1373_, 0);
v_isSharedCheck_1394_ = !lean_is_exclusive(v___x_1373_);
if (v_isSharedCheck_1394_ == 0)
{
v___x_1389_ = v___x_1373_;
v_isShared_1390_ = v_isSharedCheck_1394_;
goto v_resetjp_1388_;
}
else
{
lean_inc(v_a_1387_);
lean_dec(v___x_1373_);
v___x_1389_ = lean_box(0);
v_isShared_1390_ = v_isSharedCheck_1394_;
goto v_resetjp_1388_;
}
v_resetjp_1388_:
{
lean_object* v___x_1392_; 
if (v_isShared_1390_ == 0)
{
v___x_1392_ = v___x_1389_;
goto v_reusejp_1391_;
}
else
{
lean_object* v_reuseFailAlloc_1393_; 
v_reuseFailAlloc_1393_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1393_, 0, v_a_1387_);
v___x_1392_ = v_reuseFailAlloc_1393_;
goto v_reusejp_1391_;
}
v_reusejp_1391_:
{
return v___x_1392_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getCharInst___boxed(lean_object* v_a_1395_, lean_object* v_a_1396_, lean_object* v_a_1397_, lean_object* v_a_1398_, lean_object* v_a_1399_, lean_object* v_a_1400_, lean_object* v_a_1401_, lean_object* v_a_1402_, lean_object* v_a_1403_, lean_object* v_a_1404_, lean_object* v_a_1405_, lean_object* v_a_1406_){
_start:
{
lean_object* v_res_1407_; 
v_res_1407_ = l_Lean_Meta_Grind_Arith_CommRing_getCharInst(v_a_1395_, v_a_1396_, v_a_1397_, v_a_1398_, v_a_1399_, v_a_1400_, v_a_1401_, v_a_1402_, v_a_1403_, v_a_1404_, v_a_1405_);
lean_dec(v_a_1405_);
lean_dec_ref(v_a_1404_);
lean_dec(v_a_1403_);
lean_dec_ref(v_a_1402_);
lean_dec(v_a_1401_);
lean_dec_ref(v_a_1400_);
lean_dec(v_a_1399_);
lean_dec_ref(v_a_1398_);
lean_dec(v_a_1397_);
lean_dec(v_a_1396_);
lean_dec_ref(v_a_1395_);
return v_res_1407_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isField(lean_object* v_a_1408_, lean_object* v_a_1409_, lean_object* v_a_1410_, lean_object* v_a_1411_, lean_object* v_a_1412_, lean_object* v_a_1413_, lean_object* v_a_1414_, lean_object* v_a_1415_, lean_object* v_a_1416_, lean_object* v_a_1417_, lean_object* v_a_1418_){
_start:
{
lean_object* v___x_1420_; 
v___x_1420_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_1408_, v_a_1409_, v_a_1410_, v_a_1411_, v_a_1412_, v_a_1413_, v_a_1414_, v_a_1415_, v_a_1416_, v_a_1417_, v_a_1418_);
if (lean_ptr_tag(v___x_1420_) == 0)
{
lean_object* v_a_1421_; lean_object* v___x_1423_; uint8_t v_isShared_1424_; uint8_t v_isSharedCheck_1436_; 
v_a_1421_ = lean_ctor_get(v___x_1420_, 0);
v_isSharedCheck_1436_ = !lean_is_exclusive(v___x_1420_);
if (v_isSharedCheck_1436_ == 0)
{
v___x_1423_ = v___x_1420_;
v_isShared_1424_ = v_isSharedCheck_1436_;
goto v_resetjp_1422_;
}
else
{
lean_inc(v_a_1421_);
lean_dec(v___x_1420_);
v___x_1423_ = lean_box(0);
v_isShared_1424_ = v_isSharedCheck_1436_;
goto v_resetjp_1422_;
}
v_resetjp_1422_:
{
lean_object* v_fieldInst_x3f_1425_; 
v_fieldInst_x3f_1425_ = lean_ctor_get(v_a_1421_, 8);
lean_inc(v_fieldInst_x3f_1425_);
lean_dec(v_a_1421_);
if (!lean_is_scalar(v_fieldInst_x3f_1425_))
{
uint8_t v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1434_; 
lean_dec_ref_known(v_fieldInst_x3f_1425_, 1);
v___x_1431_ = 1;
v___x_1432_ = lean_box(v___x_1431_);
if (v_isShared_1424_ == 0)
{
lean_ctor_set(v___x_1423_, 0, v___x_1432_);
v___x_1434_ = v___x_1423_;
goto v_reusejp_1433_;
}
else
{
lean_object* v_reuseFailAlloc_1435_; 
v_reuseFailAlloc_1435_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1435_, 0, v___x_1432_);
v___x_1434_ = v_reuseFailAlloc_1435_;
goto v_reusejp_1433_;
}
v_reusejp_1433_:
{
return v___x_1434_;
}
}
else
{
uint8_t v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1429_; 
v___x_1426_ = 0;
v___x_1427_ = lean_box(v___x_1426_);
if (v_isShared_1424_ == 0)
{
lean_ctor_set(v___x_1423_, 0, v___x_1427_);
v___x_1429_ = v___x_1423_;
goto v_reusejp_1428_;
}
else
{
lean_object* v_reuseFailAlloc_1430_; 
v_reuseFailAlloc_1430_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1430_, 0, v___x_1427_);
v___x_1429_ = v_reuseFailAlloc_1430_;
goto v_reusejp_1428_;
}
v_reusejp_1428_:
{
return v___x_1429_;
}
}
}
}
else
{
lean_object* v_a_1437_; lean_object* v___x_1439_; uint8_t v_isShared_1440_; uint8_t v_isSharedCheck_1444_; 
v_a_1437_ = lean_ctor_get(v___x_1420_, 0);
v_isSharedCheck_1444_ = !lean_is_exclusive(v___x_1420_);
if (v_isSharedCheck_1444_ == 0)
{
v___x_1439_ = v___x_1420_;
v_isShared_1440_ = v_isSharedCheck_1444_;
goto v_resetjp_1438_;
}
else
{
lean_inc(v_a_1437_);
lean_dec(v___x_1420_);
v___x_1439_ = lean_box(0);
v_isShared_1440_ = v_isSharedCheck_1444_;
goto v_resetjp_1438_;
}
v_resetjp_1438_:
{
lean_object* v___x_1442_; 
if (v_isShared_1440_ == 0)
{
v___x_1442_ = v___x_1439_;
goto v_reusejp_1441_;
}
else
{
lean_object* v_reuseFailAlloc_1443_; 
v_reuseFailAlloc_1443_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1443_, 0, v_a_1437_);
v___x_1442_ = v_reuseFailAlloc_1443_;
goto v_reusejp_1441_;
}
v_reusejp_1441_:
{
return v___x_1442_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isField___boxed(lean_object* v_a_1445_, lean_object* v_a_1446_, lean_object* v_a_1447_, lean_object* v_a_1448_, lean_object* v_a_1449_, lean_object* v_a_1450_, lean_object* v_a_1451_, lean_object* v_a_1452_, lean_object* v_a_1453_, lean_object* v_a_1454_, lean_object* v_a_1455_, lean_object* v_a_1456_){
_start:
{
lean_object* v_res_1457_; 
v_res_1457_ = l_Lean_Meta_Grind_Arith_CommRing_isField(v_a_1445_, v_a_1446_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_, v_a_1451_, v_a_1452_, v_a_1453_, v_a_1454_, v_a_1455_);
lean_dec(v_a_1455_);
lean_dec_ref(v_a_1454_);
lean_dec(v_a_1453_);
lean_dec_ref(v_a_1452_);
lean_dec(v_a_1451_);
lean_dec_ref(v_a_1450_);
lean_dec(v_a_1449_);
lean_dec_ref(v_a_1448_);
lean_dec(v_a_1447_);
lean_dec(v_a_1446_);
lean_dec_ref(v_a_1445_);
return v_res_1457_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty___redArg(lean_object* v_a_1458_, lean_object* v_a_1459_, lean_object* v_a_1460_){
_start:
{
lean_object* v___x_1462_; 
v___x_1462_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v_a_1458_, v_a_1459_, v_a_1460_);
if (lean_ptr_tag(v___x_1462_) == 0)
{
lean_object* v_a_1463_; lean_object* v___x_1465_; uint8_t v_isShared_1466_; uint8_t v_isSharedCheck_1478_; 
v_a_1463_ = lean_ctor_get(v___x_1462_, 0);
v_isSharedCheck_1478_ = !lean_is_exclusive(v___x_1462_);
if (v_isSharedCheck_1478_ == 0)
{
v___x_1465_ = v___x_1462_;
v_isShared_1466_ = v_isSharedCheck_1478_;
goto v_resetjp_1464_;
}
else
{
lean_inc(v_a_1463_);
lean_dec(v___x_1462_);
v___x_1465_ = lean_box(0);
v_isShared_1466_ = v_isSharedCheck_1478_;
goto v_resetjp_1464_;
}
v_resetjp_1464_:
{
lean_object* v_queue_1467_; 
v_queue_1467_ = lean_ctor_get(v_a_1463_, 4);
lean_inc(v_queue_1467_);
lean_dec(v_a_1463_);
if (!lean_is_scalar(v_queue_1467_))
{
uint8_t v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1471_; 
lean_dec_ref_known(v_queue_1467_, 5);
v___x_1468_ = 0;
v___x_1469_ = lean_box(v___x_1468_);
if (v_isShared_1466_ == 0)
{
lean_ctor_set(v___x_1465_, 0, v___x_1469_);
v___x_1471_ = v___x_1465_;
goto v_reusejp_1470_;
}
else
{
lean_object* v_reuseFailAlloc_1472_; 
v_reuseFailAlloc_1472_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1472_, 0, v___x_1469_);
v___x_1471_ = v_reuseFailAlloc_1472_;
goto v_reusejp_1470_;
}
v_reusejp_1470_:
{
return v___x_1471_;
}
}
else
{
uint8_t v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1476_; 
v___x_1473_ = 1;
v___x_1474_ = lean_box(v___x_1473_);
if (v_isShared_1466_ == 0)
{
lean_ctor_set(v___x_1465_, 0, v___x_1474_);
v___x_1476_ = v___x_1465_;
goto v_reusejp_1475_;
}
else
{
lean_object* v_reuseFailAlloc_1477_; 
v_reuseFailAlloc_1477_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1477_, 0, v___x_1474_);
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
else
{
lean_object* v_a_1479_; lean_object* v___x_1481_; uint8_t v_isShared_1482_; uint8_t v_isSharedCheck_1486_; 
v_a_1479_ = lean_ctor_get(v___x_1462_, 0);
v_isSharedCheck_1486_ = !lean_is_exclusive(v___x_1462_);
if (v_isSharedCheck_1486_ == 0)
{
v___x_1481_ = v___x_1462_;
v_isShared_1482_ = v_isSharedCheck_1486_;
goto v_resetjp_1480_;
}
else
{
lean_inc(v_a_1479_);
lean_dec(v___x_1462_);
v___x_1481_ = lean_box(0);
v_isShared_1482_ = v_isSharedCheck_1486_;
goto v_resetjp_1480_;
}
v_resetjp_1480_:
{
lean_object* v___x_1484_; 
if (v_isShared_1482_ == 0)
{
v___x_1484_ = v___x_1481_;
goto v_reusejp_1483_;
}
else
{
lean_object* v_reuseFailAlloc_1485_; 
v_reuseFailAlloc_1485_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1485_, 0, v_a_1479_);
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
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty___redArg___boxed(lean_object* v_a_1487_, lean_object* v_a_1488_, lean_object* v_a_1489_, lean_object* v_a_1490_){
_start:
{
lean_object* v_res_1491_; 
v_res_1491_ = l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty___redArg(v_a_1487_, v_a_1488_, v_a_1489_);
lean_dec_ref(v_a_1489_);
lean_dec(v_a_1488_);
lean_dec_ref(v_a_1487_);
return v_res_1491_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty(lean_object* v_a_1492_, lean_object* v_a_1493_, lean_object* v_a_1494_, lean_object* v_a_1495_, lean_object* v_a_1496_, lean_object* v_a_1497_, lean_object* v_a_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_, lean_object* v_a_1501_, lean_object* v_a_1502_){
_start:
{
lean_object* v___x_1504_; 
v___x_1504_ = l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty___redArg(v_a_1492_, v_a_1493_, v_a_1501_);
return v___x_1504_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty___boxed(lean_object* v_a_1505_, lean_object* v_a_1506_, lean_object* v_a_1507_, lean_object* v_a_1508_, lean_object* v_a_1509_, lean_object* v_a_1510_, lean_object* v_a_1511_, lean_object* v_a_1512_, lean_object* v_a_1513_, lean_object* v_a_1514_, lean_object* v_a_1515_, lean_object* v_a_1516_){
_start:
{
lean_object* v_res_1517_; 
v_res_1517_ = l_Lean_Meta_Grind_Arith_CommRing_isQueueEmpty(v_a_1505_, v_a_1506_, v_a_1507_, v_a_1508_, v_a_1509_, v_a_1510_, v_a_1511_, v_a_1512_, v_a_1513_, v_a_1514_, v_a_1515_);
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
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg(lean_object* v_k_1518_, lean_object* v_t_1519_){
_start:
{
if (!lean_is_scalar(v_t_1519_))
{
lean_object* v_k_1520_; lean_object* v_v_1521_; lean_object* v_l_1522_; lean_object* v_r_1523_; lean_object* v___x_1525_; uint8_t v_isShared_1526_; uint8_t v_isSharedCheck_2177_; 
v_k_1520_ = lean_ctor_get(v_t_1519_, 1);
v_v_1521_ = lean_ctor_get(v_t_1519_, 2);
v_l_1522_ = lean_ctor_get(v_t_1519_, 3);
v_r_1523_ = lean_ctor_get(v_t_1519_, 4);
v_isSharedCheck_2177_ = !lean_is_exclusive(v_t_1519_);
if (v_isSharedCheck_2177_ == 0)
{
lean_object* v_unused_2178_; 
v_unused_2178_ = lean_ctor_get(v_t_1519_, 0);
lean_dec(v_unused_2178_);
v___x_1525_ = v_t_1519_;
v_isShared_1526_ = v_isSharedCheck_2177_;
goto v_resetjp_1524_;
}
else
{
lean_inc(v_r_1523_);
lean_inc(v_l_1522_);
lean_inc(v_v_1521_);
lean_inc(v_k_1520_);
lean_dec(v_t_1519_);
v___x_1525_ = lean_box(0);
v_isShared_1526_ = v_isSharedCheck_2177_;
goto v_resetjp_1524_;
}
v_resetjp_1524_:
{
uint8_t v___x_1527_; 
v___x_1527_ = l_Lean_Meta_Grind_Arith_CommRing_EqCnstr_compare(v_k_1518_, v_k_1520_);
switch(v___x_1527_)
{
case 0:
{
lean_object* v_impl_1528_; lean_object* v___x_1529_; 
v_impl_1528_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg(v_k_1518_, v_l_1522_);
v___x_1529_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_1528_))
{
if (!lean_is_scalar(v_r_1523_))
{
lean_object* v_size_1530_; lean_object* v_size_1531_; lean_object* v_k_1532_; lean_object* v_v_1533_; lean_object* v_l_1534_; lean_object* v_r_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; uint8_t v___x_1538_; 
v_size_1530_ = lean_ctor_get(v_impl_1528_, 0);
v_size_1531_ = lean_ctor_get(v_r_1523_, 0);
v_k_1532_ = lean_ctor_get(v_r_1523_, 1);
v_v_1533_ = lean_ctor_get(v_r_1523_, 2);
v_l_1534_ = lean_ctor_get(v_r_1523_, 3);
lean_inc(v_l_1534_);
v_r_1535_ = lean_ctor_get(v_r_1523_, 4);
v___x_1536_ = lean_unsigned_to_nat(3u);
v___x_1537_ = lean_nat_mul(v___x_1536_, v_size_1530_);
v___x_1538_ = lean_nat_dec_lt(v___x_1537_, v_size_1531_);
lean_dec(v___x_1537_);
if (v___x_1538_ == 0)
{
lean_object* v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1542_; 
lean_dec(v_l_1534_);
v___x_1539_ = lean_nat_add(v___x_1529_, v_size_1530_);
v___x_1540_ = lean_nat_add(v___x_1539_, v_size_1531_);
lean_dec(v___x_1539_);
if (v_isShared_1526_ == 0)
{
lean_ctor_set(v___x_1525_, 3, v_impl_1528_);
lean_ctor_set(v___x_1525_, 0, v___x_1540_);
v___x_1542_ = v___x_1525_;
goto v_reusejp_1541_;
}
else
{
lean_object* v_reuseFailAlloc_1543_; 
v_reuseFailAlloc_1543_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1543_, 0, v___x_1540_);
lean_ctor_set(v_reuseFailAlloc_1543_, 1, v_k_1520_);
lean_ctor_set(v_reuseFailAlloc_1543_, 2, v_v_1521_);
lean_ctor_set(v_reuseFailAlloc_1543_, 3, v_impl_1528_);
lean_ctor_set(v_reuseFailAlloc_1543_, 4, v_r_1523_);
v___x_1542_ = v_reuseFailAlloc_1543_;
goto v_reusejp_1541_;
}
v_reusejp_1541_:
{
return v___x_1542_;
}
}
else
{
lean_object* v___x_1545_; uint8_t v_isShared_1546_; uint8_t v_isSharedCheck_1607_; 
lean_inc(v_r_1535_);
lean_inc(v_v_1533_);
lean_inc(v_k_1532_);
lean_inc(v_size_1531_);
v_isSharedCheck_1607_ = !lean_is_exclusive(v_r_1523_);
if (v_isSharedCheck_1607_ == 0)
{
lean_object* v_unused_1608_; lean_object* v_unused_1609_; lean_object* v_unused_1610_; lean_object* v_unused_1611_; lean_object* v_unused_1612_; 
v_unused_1608_ = lean_ctor_get(v_r_1523_, 4);
lean_dec(v_unused_1608_);
v_unused_1609_ = lean_ctor_get(v_r_1523_, 3);
lean_dec(v_unused_1609_);
v_unused_1610_ = lean_ctor_get(v_r_1523_, 2);
lean_dec(v_unused_1610_);
v_unused_1611_ = lean_ctor_get(v_r_1523_, 1);
lean_dec(v_unused_1611_);
v_unused_1612_ = lean_ctor_get(v_r_1523_, 0);
lean_dec(v_unused_1612_);
v___x_1545_ = v_r_1523_;
v_isShared_1546_ = v_isSharedCheck_1607_;
goto v_resetjp_1544_;
}
else
{
lean_dec(v_r_1523_);
v___x_1545_ = lean_box(0);
v_isShared_1546_ = v_isSharedCheck_1607_;
goto v_resetjp_1544_;
}
v_resetjp_1544_:
{
lean_object* v_size_1547_; lean_object* v_k_1548_; lean_object* v_v_1549_; lean_object* v_l_1550_; lean_object* v_r_1551_; lean_object* v_size_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; uint8_t v___x_1555_; 
v_size_1547_ = lean_ctor_get(v_l_1534_, 0);
v_k_1548_ = lean_ctor_get(v_l_1534_, 1);
v_v_1549_ = lean_ctor_get(v_l_1534_, 2);
v_l_1550_ = lean_ctor_get(v_l_1534_, 3);
v_r_1551_ = lean_ctor_get(v_l_1534_, 4);
v_size_1552_ = lean_ctor_get(v_r_1535_, 0);
v___x_1553_ = lean_unsigned_to_nat(2u);
v___x_1554_ = lean_nat_mul(v___x_1553_, v_size_1552_);
v___x_1555_ = lean_nat_dec_lt(v_size_1547_, v___x_1554_);
lean_dec(v___x_1554_);
if (v___x_1555_ == 0)
{
lean_object* v___x_1557_; uint8_t v_isShared_1558_; uint8_t v_isSharedCheck_1583_; 
lean_inc(v_r_1551_);
lean_inc(v_l_1550_);
lean_inc(v_v_1549_);
lean_inc(v_k_1548_);
v_isSharedCheck_1583_ = !lean_is_exclusive(v_l_1534_);
if (v_isSharedCheck_1583_ == 0)
{
lean_object* v_unused_1584_; lean_object* v_unused_1585_; lean_object* v_unused_1586_; lean_object* v_unused_1587_; lean_object* v_unused_1588_; 
v_unused_1584_ = lean_ctor_get(v_l_1534_, 4);
lean_dec(v_unused_1584_);
v_unused_1585_ = lean_ctor_get(v_l_1534_, 3);
lean_dec(v_unused_1585_);
v_unused_1586_ = lean_ctor_get(v_l_1534_, 2);
lean_dec(v_unused_1586_);
v_unused_1587_ = lean_ctor_get(v_l_1534_, 1);
lean_dec(v_unused_1587_);
v_unused_1588_ = lean_ctor_get(v_l_1534_, 0);
lean_dec(v_unused_1588_);
v___x_1557_ = v_l_1534_;
v_isShared_1558_ = v_isSharedCheck_1583_;
goto v_resetjp_1556_;
}
else
{
lean_dec(v_l_1534_);
v___x_1557_ = lean_box(0);
v_isShared_1558_ = v_isSharedCheck_1583_;
goto v_resetjp_1556_;
}
v_resetjp_1556_:
{
lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v___y_1562_; lean_object* v___y_1563_; lean_object* v___y_1564_; lean_object* v___y_1573_; 
v___x_1559_ = lean_nat_add(v___x_1529_, v_size_1530_);
v___x_1560_ = lean_nat_add(v___x_1559_, v_size_1531_);
lean_dec(v_size_1531_);
if (!lean_is_scalar(v_l_1550_))
{
lean_object* v_size_1581_; 
v_size_1581_ = lean_ctor_get(v_l_1550_, 0);
lean_inc(v_size_1581_);
v___y_1573_ = v_size_1581_;
goto v___jp_1572_;
}
else
{
lean_object* v___x_1582_; 
v___x_1582_ = lean_unsigned_to_nat(0u);
v___y_1573_ = v___x_1582_;
goto v___jp_1572_;
}
v___jp_1561_:
{
lean_object* v___x_1565_; lean_object* v___x_1567_; 
v___x_1565_ = lean_nat_add(v___y_1563_, v___y_1564_);
lean_dec(v___y_1564_);
lean_dec(v___y_1563_);
if (v_isShared_1558_ == 0)
{
lean_ctor_set(v___x_1557_, 4, v_r_1535_);
lean_ctor_set(v___x_1557_, 3, v_r_1551_);
lean_ctor_set(v___x_1557_, 2, v_v_1533_);
lean_ctor_set(v___x_1557_, 1, v_k_1532_);
lean_ctor_set(v___x_1557_, 0, v___x_1565_);
v___x_1567_ = v___x_1557_;
goto v_reusejp_1566_;
}
else
{
lean_object* v_reuseFailAlloc_1571_; 
v_reuseFailAlloc_1571_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1571_, 0, v___x_1565_);
lean_ctor_set(v_reuseFailAlloc_1571_, 1, v_k_1532_);
lean_ctor_set(v_reuseFailAlloc_1571_, 2, v_v_1533_);
lean_ctor_set(v_reuseFailAlloc_1571_, 3, v_r_1551_);
lean_ctor_set(v_reuseFailAlloc_1571_, 4, v_r_1535_);
v___x_1567_ = v_reuseFailAlloc_1571_;
goto v_reusejp_1566_;
}
v_reusejp_1566_:
{
lean_object* v___x_1569_; 
if (v_isShared_1546_ == 0)
{
lean_ctor_set(v___x_1545_, 4, v___x_1567_);
lean_ctor_set(v___x_1545_, 3, v___y_1562_);
lean_ctor_set(v___x_1545_, 2, v_v_1549_);
lean_ctor_set(v___x_1545_, 1, v_k_1548_);
lean_ctor_set(v___x_1545_, 0, v___x_1560_);
v___x_1569_ = v___x_1545_;
goto v_reusejp_1568_;
}
else
{
lean_object* v_reuseFailAlloc_1570_; 
v_reuseFailAlloc_1570_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1570_, 0, v___x_1560_);
lean_ctor_set(v_reuseFailAlloc_1570_, 1, v_k_1548_);
lean_ctor_set(v_reuseFailAlloc_1570_, 2, v_v_1549_);
lean_ctor_set(v_reuseFailAlloc_1570_, 3, v___y_1562_);
lean_ctor_set(v_reuseFailAlloc_1570_, 4, v___x_1567_);
v___x_1569_ = v_reuseFailAlloc_1570_;
goto v_reusejp_1568_;
}
v_reusejp_1568_:
{
return v___x_1569_;
}
}
}
v___jp_1572_:
{
lean_object* v___x_1574_; lean_object* v___x_1576_; 
v___x_1574_ = lean_nat_add(v___x_1559_, v___y_1573_);
lean_dec(v___y_1573_);
lean_dec(v___x_1559_);
if (v_isShared_1526_ == 0)
{
lean_ctor_set(v___x_1525_, 4, v_l_1550_);
lean_ctor_set(v___x_1525_, 3, v_impl_1528_);
lean_ctor_set(v___x_1525_, 0, v___x_1574_);
v___x_1576_ = v___x_1525_;
goto v_reusejp_1575_;
}
else
{
lean_object* v_reuseFailAlloc_1580_; 
v_reuseFailAlloc_1580_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1580_, 0, v___x_1574_);
lean_ctor_set(v_reuseFailAlloc_1580_, 1, v_k_1520_);
lean_ctor_set(v_reuseFailAlloc_1580_, 2, v_v_1521_);
lean_ctor_set(v_reuseFailAlloc_1580_, 3, v_impl_1528_);
lean_ctor_set(v_reuseFailAlloc_1580_, 4, v_l_1550_);
v___x_1576_ = v_reuseFailAlloc_1580_;
goto v_reusejp_1575_;
}
v_reusejp_1575_:
{
lean_object* v___x_1577_; 
v___x_1577_ = lean_nat_add(v___x_1529_, v_size_1552_);
if (!lean_is_scalar(v_r_1551_))
{
lean_object* v_size_1578_; 
v_size_1578_ = lean_ctor_get(v_r_1551_, 0);
lean_inc(v_size_1578_);
v___y_1562_ = v___x_1576_;
v___y_1563_ = v___x_1577_;
v___y_1564_ = v_size_1578_;
goto v___jp_1561_;
}
else
{
lean_object* v___x_1579_; 
v___x_1579_ = lean_unsigned_to_nat(0u);
v___y_1562_ = v___x_1576_;
v___y_1563_ = v___x_1577_;
v___y_1564_ = v___x_1579_;
goto v___jp_1561_;
}
}
}
}
}
else
{
lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1593_; 
lean_del_object(v___x_1525_);
v___x_1589_ = lean_nat_add(v___x_1529_, v_size_1530_);
v___x_1590_ = lean_nat_add(v___x_1589_, v_size_1531_);
lean_dec(v_size_1531_);
v___x_1591_ = lean_nat_add(v___x_1589_, v_size_1547_);
lean_dec(v___x_1589_);
lean_inc_ref(v_impl_1528_);
if (v_isShared_1546_ == 0)
{
lean_ctor_set(v___x_1545_, 4, v_l_1534_);
lean_ctor_set(v___x_1545_, 3, v_impl_1528_);
lean_ctor_set(v___x_1545_, 2, v_v_1521_);
lean_ctor_set(v___x_1545_, 1, v_k_1520_);
lean_ctor_set(v___x_1545_, 0, v___x_1591_);
v___x_1593_ = v___x_1545_;
goto v_reusejp_1592_;
}
else
{
lean_object* v_reuseFailAlloc_1606_; 
v_reuseFailAlloc_1606_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1606_, 0, v___x_1591_);
lean_ctor_set(v_reuseFailAlloc_1606_, 1, v_k_1520_);
lean_ctor_set(v_reuseFailAlloc_1606_, 2, v_v_1521_);
lean_ctor_set(v_reuseFailAlloc_1606_, 3, v_impl_1528_);
lean_ctor_set(v_reuseFailAlloc_1606_, 4, v_l_1534_);
v___x_1593_ = v_reuseFailAlloc_1606_;
goto v_reusejp_1592_;
}
v_reusejp_1592_:
{
lean_object* v___x_1595_; uint8_t v_isShared_1596_; uint8_t v_isSharedCheck_1600_; 
v_isSharedCheck_1600_ = !lean_is_exclusive(v_impl_1528_);
if (v_isSharedCheck_1600_ == 0)
{
lean_object* v_unused_1601_; lean_object* v_unused_1602_; lean_object* v_unused_1603_; lean_object* v_unused_1604_; lean_object* v_unused_1605_; 
v_unused_1601_ = lean_ctor_get(v_impl_1528_, 4);
lean_dec(v_unused_1601_);
v_unused_1602_ = lean_ctor_get(v_impl_1528_, 3);
lean_dec(v_unused_1602_);
v_unused_1603_ = lean_ctor_get(v_impl_1528_, 2);
lean_dec(v_unused_1603_);
v_unused_1604_ = lean_ctor_get(v_impl_1528_, 1);
lean_dec(v_unused_1604_);
v_unused_1605_ = lean_ctor_get(v_impl_1528_, 0);
lean_dec(v_unused_1605_);
v___x_1595_ = v_impl_1528_;
v_isShared_1596_ = v_isSharedCheck_1600_;
goto v_resetjp_1594_;
}
else
{
lean_dec(v_impl_1528_);
v___x_1595_ = lean_box(0);
v_isShared_1596_ = v_isSharedCheck_1600_;
goto v_resetjp_1594_;
}
v_resetjp_1594_:
{
lean_object* v___x_1598_; 
if (v_isShared_1596_ == 0)
{
lean_ctor_set(v___x_1595_, 4, v_r_1535_);
lean_ctor_set(v___x_1595_, 3, v___x_1593_);
lean_ctor_set(v___x_1595_, 2, v_v_1533_);
lean_ctor_set(v___x_1595_, 1, v_k_1532_);
lean_ctor_set(v___x_1595_, 0, v___x_1590_);
v___x_1598_ = v___x_1595_;
goto v_reusejp_1597_;
}
else
{
lean_object* v_reuseFailAlloc_1599_; 
v_reuseFailAlloc_1599_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1599_, 0, v___x_1590_);
lean_ctor_set(v_reuseFailAlloc_1599_, 1, v_k_1532_);
lean_ctor_set(v_reuseFailAlloc_1599_, 2, v_v_1533_);
lean_ctor_set(v_reuseFailAlloc_1599_, 3, v___x_1593_);
lean_ctor_set(v_reuseFailAlloc_1599_, 4, v_r_1535_);
v___x_1598_ = v_reuseFailAlloc_1599_;
goto v_reusejp_1597_;
}
v_reusejp_1597_:
{
return v___x_1598_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_1613_; lean_object* v___x_1614_; lean_object* v___x_1616_; 
v_size_1613_ = lean_ctor_get(v_impl_1528_, 0);
v___x_1614_ = lean_nat_add(v___x_1529_, v_size_1613_);
if (v_isShared_1526_ == 0)
{
lean_ctor_set(v___x_1525_, 3, v_impl_1528_);
lean_ctor_set(v___x_1525_, 0, v___x_1614_);
v___x_1616_ = v___x_1525_;
goto v_reusejp_1615_;
}
else
{
lean_object* v_reuseFailAlloc_1617_; 
v_reuseFailAlloc_1617_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1617_, 0, v___x_1614_);
lean_ctor_set(v_reuseFailAlloc_1617_, 1, v_k_1520_);
lean_ctor_set(v_reuseFailAlloc_1617_, 2, v_v_1521_);
lean_ctor_set(v_reuseFailAlloc_1617_, 3, v_impl_1528_);
lean_ctor_set(v_reuseFailAlloc_1617_, 4, v_r_1523_);
v___x_1616_ = v_reuseFailAlloc_1617_;
goto v_reusejp_1615_;
}
v_reusejp_1615_:
{
return v___x_1616_;
}
}
}
else
{
if (!lean_is_scalar(v_r_1523_))
{
lean_object* v_l_1618_; 
v_l_1618_ = lean_ctor_get(v_r_1523_, 3);
lean_inc(v_l_1618_);
if (!lean_is_scalar(v_l_1618_))
{
lean_object* v_r_1619_; 
v_r_1619_ = lean_ctor_get(v_r_1523_, 4);
lean_inc(v_r_1619_);
if (!lean_is_scalar(v_r_1619_))
{
lean_object* v_size_1620_; lean_object* v_k_1621_; lean_object* v_v_1622_; lean_object* v___x_1624_; uint8_t v_isShared_1625_; uint8_t v_isSharedCheck_1635_; 
v_size_1620_ = lean_ctor_get(v_r_1523_, 0);
v_k_1621_ = lean_ctor_get(v_r_1523_, 1);
v_v_1622_ = lean_ctor_get(v_r_1523_, 2);
v_isSharedCheck_1635_ = !lean_is_exclusive(v_r_1523_);
if (v_isSharedCheck_1635_ == 0)
{
lean_object* v_unused_1636_; lean_object* v_unused_1637_; 
v_unused_1636_ = lean_ctor_get(v_r_1523_, 4);
lean_dec(v_unused_1636_);
v_unused_1637_ = lean_ctor_get(v_r_1523_, 3);
lean_dec(v_unused_1637_);
v___x_1624_ = v_r_1523_;
v_isShared_1625_ = v_isSharedCheck_1635_;
goto v_resetjp_1623_;
}
else
{
lean_inc(v_v_1622_);
lean_inc(v_k_1621_);
lean_inc(v_size_1620_);
lean_dec(v_r_1523_);
v___x_1624_ = lean_box(0);
v_isShared_1625_ = v_isSharedCheck_1635_;
goto v_resetjp_1623_;
}
v_resetjp_1623_:
{
lean_object* v_size_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1630_; 
v_size_1626_ = lean_ctor_get(v_l_1618_, 0);
v___x_1627_ = lean_nat_add(v___x_1529_, v_size_1620_);
lean_dec(v_size_1620_);
v___x_1628_ = lean_nat_add(v___x_1529_, v_size_1626_);
if (v_isShared_1625_ == 0)
{
lean_ctor_set(v___x_1624_, 4, v_l_1618_);
lean_ctor_set(v___x_1624_, 3, v_impl_1528_);
lean_ctor_set(v___x_1624_, 2, v_v_1521_);
lean_ctor_set(v___x_1624_, 1, v_k_1520_);
lean_ctor_set(v___x_1624_, 0, v___x_1628_);
v___x_1630_ = v___x_1624_;
goto v_reusejp_1629_;
}
else
{
lean_object* v_reuseFailAlloc_1634_; 
v_reuseFailAlloc_1634_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1634_, 0, v___x_1628_);
lean_ctor_set(v_reuseFailAlloc_1634_, 1, v_k_1520_);
lean_ctor_set(v_reuseFailAlloc_1634_, 2, v_v_1521_);
lean_ctor_set(v_reuseFailAlloc_1634_, 3, v_impl_1528_);
lean_ctor_set(v_reuseFailAlloc_1634_, 4, v_l_1618_);
v___x_1630_ = v_reuseFailAlloc_1634_;
goto v_reusejp_1629_;
}
v_reusejp_1629_:
{
lean_object* v___x_1632_; 
if (v_isShared_1526_ == 0)
{
lean_ctor_set(v___x_1525_, 4, v_r_1619_);
lean_ctor_set(v___x_1525_, 3, v___x_1630_);
lean_ctor_set(v___x_1525_, 2, v_v_1622_);
lean_ctor_set(v___x_1525_, 1, v_k_1621_);
lean_ctor_set(v___x_1525_, 0, v___x_1627_);
v___x_1632_ = v___x_1525_;
goto v_reusejp_1631_;
}
else
{
lean_object* v_reuseFailAlloc_1633_; 
v_reuseFailAlloc_1633_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1633_, 0, v___x_1627_);
lean_ctor_set(v_reuseFailAlloc_1633_, 1, v_k_1621_);
lean_ctor_set(v_reuseFailAlloc_1633_, 2, v_v_1622_);
lean_ctor_set(v_reuseFailAlloc_1633_, 3, v___x_1630_);
lean_ctor_set(v_reuseFailAlloc_1633_, 4, v_r_1619_);
v___x_1632_ = v_reuseFailAlloc_1633_;
goto v_reusejp_1631_;
}
v_reusejp_1631_:
{
return v___x_1632_;
}
}
}
}
else
{
lean_object* v_k_1638_; lean_object* v_v_1639_; lean_object* v___x_1641_; uint8_t v_isShared_1642_; uint8_t v_isSharedCheck_1662_; 
v_k_1638_ = lean_ctor_get(v_r_1523_, 1);
v_v_1639_ = lean_ctor_get(v_r_1523_, 2);
v_isSharedCheck_1662_ = !lean_is_exclusive(v_r_1523_);
if (v_isSharedCheck_1662_ == 0)
{
lean_object* v_unused_1663_; lean_object* v_unused_1664_; lean_object* v_unused_1665_; 
v_unused_1663_ = lean_ctor_get(v_r_1523_, 4);
lean_dec(v_unused_1663_);
v_unused_1664_ = lean_ctor_get(v_r_1523_, 3);
lean_dec(v_unused_1664_);
v_unused_1665_ = lean_ctor_get(v_r_1523_, 0);
lean_dec(v_unused_1665_);
v___x_1641_ = v_r_1523_;
v_isShared_1642_ = v_isSharedCheck_1662_;
goto v_resetjp_1640_;
}
else
{
lean_inc(v_v_1639_);
lean_inc(v_k_1638_);
lean_dec(v_r_1523_);
v___x_1641_ = lean_box(0);
v_isShared_1642_ = v_isSharedCheck_1662_;
goto v_resetjp_1640_;
}
v_resetjp_1640_:
{
lean_object* v_k_1643_; lean_object* v_v_1644_; lean_object* v___x_1646_; uint8_t v_isShared_1647_; uint8_t v_isSharedCheck_1658_; 
v_k_1643_ = lean_ctor_get(v_l_1618_, 1);
v_v_1644_ = lean_ctor_get(v_l_1618_, 2);
v_isSharedCheck_1658_ = !lean_is_exclusive(v_l_1618_);
if (v_isSharedCheck_1658_ == 0)
{
lean_object* v_unused_1659_; lean_object* v_unused_1660_; lean_object* v_unused_1661_; 
v_unused_1659_ = lean_ctor_get(v_l_1618_, 4);
lean_dec(v_unused_1659_);
v_unused_1660_ = lean_ctor_get(v_l_1618_, 3);
lean_dec(v_unused_1660_);
v_unused_1661_ = lean_ctor_get(v_l_1618_, 0);
lean_dec(v_unused_1661_);
v___x_1646_ = v_l_1618_;
v_isShared_1647_ = v_isSharedCheck_1658_;
goto v_resetjp_1645_;
}
else
{
lean_inc(v_v_1644_);
lean_inc(v_k_1643_);
lean_dec(v_l_1618_);
v___x_1646_ = lean_box(0);
v_isShared_1647_ = v_isSharedCheck_1658_;
goto v_resetjp_1645_;
}
v_resetjp_1645_:
{
lean_object* v___x_1648_; lean_object* v___x_1650_; 
v___x_1648_ = lean_unsigned_to_nat(3u);
if (v_isShared_1647_ == 0)
{
lean_ctor_set(v___x_1646_, 4, v_r_1619_);
lean_ctor_set(v___x_1646_, 3, v_r_1619_);
lean_ctor_set(v___x_1646_, 2, v_v_1521_);
lean_ctor_set(v___x_1646_, 1, v_k_1520_);
lean_ctor_set(v___x_1646_, 0, v___x_1529_);
v___x_1650_ = v___x_1646_;
goto v_reusejp_1649_;
}
else
{
lean_object* v_reuseFailAlloc_1657_; 
v_reuseFailAlloc_1657_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1657_, 0, v___x_1529_);
lean_ctor_set(v_reuseFailAlloc_1657_, 1, v_k_1520_);
lean_ctor_set(v_reuseFailAlloc_1657_, 2, v_v_1521_);
lean_ctor_set(v_reuseFailAlloc_1657_, 3, v_r_1619_);
lean_ctor_set(v_reuseFailAlloc_1657_, 4, v_r_1619_);
v___x_1650_ = v_reuseFailAlloc_1657_;
goto v_reusejp_1649_;
}
v_reusejp_1649_:
{
lean_object* v___x_1652_; 
if (v_isShared_1642_ == 0)
{
lean_ctor_set(v___x_1641_, 3, v_r_1619_);
lean_ctor_set(v___x_1641_, 0, v___x_1529_);
v___x_1652_ = v___x_1641_;
goto v_reusejp_1651_;
}
else
{
lean_object* v_reuseFailAlloc_1656_; 
v_reuseFailAlloc_1656_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1656_, 0, v___x_1529_);
lean_ctor_set(v_reuseFailAlloc_1656_, 1, v_k_1638_);
lean_ctor_set(v_reuseFailAlloc_1656_, 2, v_v_1639_);
lean_ctor_set(v_reuseFailAlloc_1656_, 3, v_r_1619_);
lean_ctor_set(v_reuseFailAlloc_1656_, 4, v_r_1619_);
v___x_1652_ = v_reuseFailAlloc_1656_;
goto v_reusejp_1651_;
}
v_reusejp_1651_:
{
lean_object* v___x_1654_; 
if (v_isShared_1526_ == 0)
{
lean_ctor_set(v___x_1525_, 4, v___x_1652_);
lean_ctor_set(v___x_1525_, 3, v___x_1650_);
lean_ctor_set(v___x_1525_, 2, v_v_1644_);
lean_ctor_set(v___x_1525_, 1, v_k_1643_);
lean_ctor_set(v___x_1525_, 0, v___x_1648_);
v___x_1654_ = v___x_1525_;
goto v_reusejp_1653_;
}
else
{
lean_object* v_reuseFailAlloc_1655_; 
v_reuseFailAlloc_1655_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1655_, 0, v___x_1648_);
lean_ctor_set(v_reuseFailAlloc_1655_, 1, v_k_1643_);
lean_ctor_set(v_reuseFailAlloc_1655_, 2, v_v_1644_);
lean_ctor_set(v_reuseFailAlloc_1655_, 3, v___x_1650_);
lean_ctor_set(v_reuseFailAlloc_1655_, 4, v___x_1652_);
v___x_1654_ = v_reuseFailAlloc_1655_;
goto v_reusejp_1653_;
}
v_reusejp_1653_:
{
return v___x_1654_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_1666_; 
v_r_1666_ = lean_ctor_get(v_r_1523_, 4);
lean_inc(v_r_1666_);
if (!lean_is_scalar(v_r_1666_))
{
lean_object* v_k_1667_; lean_object* v_v_1668_; lean_object* v___x_1670_; uint8_t v_isShared_1671_; uint8_t v_isSharedCheck_1679_; 
v_k_1667_ = lean_ctor_get(v_r_1523_, 1);
v_v_1668_ = lean_ctor_get(v_r_1523_, 2);
v_isSharedCheck_1679_ = !lean_is_exclusive(v_r_1523_);
if (v_isSharedCheck_1679_ == 0)
{
lean_object* v_unused_1680_; lean_object* v_unused_1681_; lean_object* v_unused_1682_; 
v_unused_1680_ = lean_ctor_get(v_r_1523_, 4);
lean_dec(v_unused_1680_);
v_unused_1681_ = lean_ctor_get(v_r_1523_, 3);
lean_dec(v_unused_1681_);
v_unused_1682_ = lean_ctor_get(v_r_1523_, 0);
lean_dec(v_unused_1682_);
v___x_1670_ = v_r_1523_;
v_isShared_1671_ = v_isSharedCheck_1679_;
goto v_resetjp_1669_;
}
else
{
lean_inc(v_v_1668_);
lean_inc(v_k_1667_);
lean_dec(v_r_1523_);
v___x_1670_ = lean_box(0);
v_isShared_1671_ = v_isSharedCheck_1679_;
goto v_resetjp_1669_;
}
v_resetjp_1669_:
{
lean_object* v___x_1672_; lean_object* v___x_1674_; 
v___x_1672_ = lean_unsigned_to_nat(3u);
if (v_isShared_1671_ == 0)
{
lean_ctor_set(v___x_1670_, 4, v_l_1618_);
lean_ctor_set(v___x_1670_, 2, v_v_1521_);
lean_ctor_set(v___x_1670_, 1, v_k_1520_);
lean_ctor_set(v___x_1670_, 0, v___x_1529_);
v___x_1674_ = v___x_1670_;
goto v_reusejp_1673_;
}
else
{
lean_object* v_reuseFailAlloc_1678_; 
v_reuseFailAlloc_1678_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1678_, 0, v___x_1529_);
lean_ctor_set(v_reuseFailAlloc_1678_, 1, v_k_1520_);
lean_ctor_set(v_reuseFailAlloc_1678_, 2, v_v_1521_);
lean_ctor_set(v_reuseFailAlloc_1678_, 3, v_l_1618_);
lean_ctor_set(v_reuseFailAlloc_1678_, 4, v_l_1618_);
v___x_1674_ = v_reuseFailAlloc_1678_;
goto v_reusejp_1673_;
}
v_reusejp_1673_:
{
lean_object* v___x_1676_; 
if (v_isShared_1526_ == 0)
{
lean_ctor_set(v___x_1525_, 4, v_r_1666_);
lean_ctor_set(v___x_1525_, 3, v___x_1674_);
lean_ctor_set(v___x_1525_, 2, v_v_1668_);
lean_ctor_set(v___x_1525_, 1, v_k_1667_);
lean_ctor_set(v___x_1525_, 0, v___x_1672_);
v___x_1676_ = v___x_1525_;
goto v_reusejp_1675_;
}
else
{
lean_object* v_reuseFailAlloc_1677_; 
v_reuseFailAlloc_1677_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1677_, 0, v___x_1672_);
lean_ctor_set(v_reuseFailAlloc_1677_, 1, v_k_1667_);
lean_ctor_set(v_reuseFailAlloc_1677_, 2, v_v_1668_);
lean_ctor_set(v_reuseFailAlloc_1677_, 3, v___x_1674_);
lean_ctor_set(v_reuseFailAlloc_1677_, 4, v_r_1666_);
v___x_1676_ = v_reuseFailAlloc_1677_;
goto v_reusejp_1675_;
}
v_reusejp_1675_:
{
return v___x_1676_;
}
}
}
}
else
{
lean_object* v_size_1683_; lean_object* v_k_1684_; lean_object* v_v_1685_; lean_object* v___x_1687_; uint8_t v_isShared_1688_; uint8_t v_isSharedCheck_1696_; 
v_size_1683_ = lean_ctor_get(v_r_1523_, 0);
v_k_1684_ = lean_ctor_get(v_r_1523_, 1);
v_v_1685_ = lean_ctor_get(v_r_1523_, 2);
v_isSharedCheck_1696_ = !lean_is_exclusive(v_r_1523_);
if (v_isSharedCheck_1696_ == 0)
{
lean_object* v_unused_1697_; lean_object* v_unused_1698_; 
v_unused_1697_ = lean_ctor_get(v_r_1523_, 4);
lean_dec(v_unused_1697_);
v_unused_1698_ = lean_ctor_get(v_r_1523_, 3);
lean_dec(v_unused_1698_);
v___x_1687_ = v_r_1523_;
v_isShared_1688_ = v_isSharedCheck_1696_;
goto v_resetjp_1686_;
}
else
{
lean_inc(v_v_1685_);
lean_inc(v_k_1684_);
lean_inc(v_size_1683_);
lean_dec(v_r_1523_);
v___x_1687_ = lean_box(0);
v_isShared_1688_ = v_isSharedCheck_1696_;
goto v_resetjp_1686_;
}
v_resetjp_1686_:
{
lean_object* v___x_1690_; 
if (v_isShared_1688_ == 0)
{
lean_ctor_set(v___x_1687_, 3, v_r_1666_);
v___x_1690_ = v___x_1687_;
goto v_reusejp_1689_;
}
else
{
lean_object* v_reuseFailAlloc_1695_; 
v_reuseFailAlloc_1695_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1695_, 0, v_size_1683_);
lean_ctor_set(v_reuseFailAlloc_1695_, 1, v_k_1684_);
lean_ctor_set(v_reuseFailAlloc_1695_, 2, v_v_1685_);
lean_ctor_set(v_reuseFailAlloc_1695_, 3, v_r_1666_);
lean_ctor_set(v_reuseFailAlloc_1695_, 4, v_r_1666_);
v___x_1690_ = v_reuseFailAlloc_1695_;
goto v_reusejp_1689_;
}
v_reusejp_1689_:
{
lean_object* v___x_1691_; lean_object* v___x_1693_; 
v___x_1691_ = lean_unsigned_to_nat(2u);
if (v_isShared_1526_ == 0)
{
lean_ctor_set(v___x_1525_, 4, v___x_1690_);
lean_ctor_set(v___x_1525_, 3, v_r_1666_);
lean_ctor_set(v___x_1525_, 0, v___x_1691_);
v___x_1693_ = v___x_1525_;
goto v_reusejp_1692_;
}
else
{
lean_object* v_reuseFailAlloc_1694_; 
v_reuseFailAlloc_1694_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1694_, 0, v___x_1691_);
lean_ctor_set(v_reuseFailAlloc_1694_, 1, v_k_1520_);
lean_ctor_set(v_reuseFailAlloc_1694_, 2, v_v_1521_);
lean_ctor_set(v_reuseFailAlloc_1694_, 3, v_r_1666_);
lean_ctor_set(v_reuseFailAlloc_1694_, 4, v___x_1690_);
v___x_1693_ = v_reuseFailAlloc_1694_;
goto v_reusejp_1692_;
}
v_reusejp_1692_:
{
return v___x_1693_;
}
}
}
}
}
}
else
{
lean_object* v___x_1700_; 
if (v_isShared_1526_ == 0)
{
lean_ctor_set(v___x_1525_, 3, v_r_1523_);
lean_ctor_set(v___x_1525_, 0, v___x_1529_);
v___x_1700_ = v___x_1525_;
goto v_reusejp_1699_;
}
else
{
lean_object* v_reuseFailAlloc_1701_; 
v_reuseFailAlloc_1701_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1701_, 0, v___x_1529_);
lean_ctor_set(v_reuseFailAlloc_1701_, 1, v_k_1520_);
lean_ctor_set(v_reuseFailAlloc_1701_, 2, v_v_1521_);
lean_ctor_set(v_reuseFailAlloc_1701_, 3, v_r_1523_);
lean_ctor_set(v_reuseFailAlloc_1701_, 4, v_r_1523_);
v___x_1700_ = v_reuseFailAlloc_1701_;
goto v_reusejp_1699_;
}
v_reusejp_1699_:
{
return v___x_1700_;
}
}
}
}
case 1:
{
lean_del_object(v___x_1525_);
lean_dec(v_v_1521_);
lean_dec(v_k_1520_);
if (!lean_is_scalar(v_l_1522_))
{
if (!lean_is_scalar(v_r_1523_))
{
lean_object* v_size_1702_; lean_object* v_k_1703_; lean_object* v_v_1704_; lean_object* v_l_1705_; lean_object* v_r_1706_; lean_object* v_size_1707_; lean_object* v_k_1708_; lean_object* v_v_1709_; lean_object* v_l_1710_; lean_object* v_r_1711_; lean_object* v___x_1712_; uint8_t v___x_1713_; 
v_size_1702_ = lean_ctor_get(v_l_1522_, 0);
v_k_1703_ = lean_ctor_get(v_l_1522_, 1);
v_v_1704_ = lean_ctor_get(v_l_1522_, 2);
v_l_1705_ = lean_ctor_get(v_l_1522_, 3);
v_r_1706_ = lean_ctor_get(v_l_1522_, 4);
lean_inc(v_r_1706_);
v_size_1707_ = lean_ctor_get(v_r_1523_, 0);
v_k_1708_ = lean_ctor_get(v_r_1523_, 1);
v_v_1709_ = lean_ctor_get(v_r_1523_, 2);
v_l_1710_ = lean_ctor_get(v_r_1523_, 3);
lean_inc(v_l_1710_);
v_r_1711_ = lean_ctor_get(v_r_1523_, 4);
v___x_1712_ = lean_unsigned_to_nat(1u);
v___x_1713_ = lean_nat_dec_lt(v_size_1702_, v_size_1707_);
if (v___x_1713_ == 0)
{
lean_object* v___x_1715_; uint8_t v_isShared_1716_; uint8_t v_isSharedCheck_1849_; 
lean_inc(v_l_1705_);
lean_inc(v_v_1704_);
lean_inc(v_k_1703_);
v_isSharedCheck_1849_ = !lean_is_exclusive(v_l_1522_);
if (v_isSharedCheck_1849_ == 0)
{
lean_object* v_unused_1850_; lean_object* v_unused_1851_; lean_object* v_unused_1852_; lean_object* v_unused_1853_; lean_object* v_unused_1854_; 
v_unused_1850_ = lean_ctor_get(v_l_1522_, 4);
lean_dec(v_unused_1850_);
v_unused_1851_ = lean_ctor_get(v_l_1522_, 3);
lean_dec(v_unused_1851_);
v_unused_1852_ = lean_ctor_get(v_l_1522_, 2);
lean_dec(v_unused_1852_);
v_unused_1853_ = lean_ctor_get(v_l_1522_, 1);
lean_dec(v_unused_1853_);
v_unused_1854_ = lean_ctor_get(v_l_1522_, 0);
lean_dec(v_unused_1854_);
v___x_1715_ = v_l_1522_;
v_isShared_1716_ = v_isSharedCheck_1849_;
goto v_resetjp_1714_;
}
else
{
lean_dec(v_l_1522_);
v___x_1715_ = lean_box(0);
v_isShared_1716_ = v_isSharedCheck_1849_;
goto v_resetjp_1714_;
}
v_resetjp_1714_:
{
lean_object* v___x_1717_; lean_object* v_tree_1718_; 
v___x_1717_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_1703_, v_v_1704_, v_l_1705_, v_r_1706_);
v_tree_1718_ = lean_ctor_get(v___x_1717_, 2);
if (!lean_is_scalar(v_tree_1718_))
{
lean_object* v_k_1719_; lean_object* v_v_1720_; lean_object* v_size_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; uint8_t v___x_1724_; 
lean_inc_ref(v_tree_1718_);
v_k_1719_ = lean_ctor_get(v___x_1717_, 0);
lean_inc(v_k_1719_);
v_v_1720_ = lean_ctor_get(v___x_1717_, 1);
lean_inc(v_v_1720_);
lean_dec_ref(v___x_1717_);
v_size_1721_ = lean_ctor_get(v_tree_1718_, 0);
v___x_1722_ = lean_unsigned_to_nat(3u);
v___x_1723_ = lean_nat_mul(v___x_1722_, v_size_1721_);
v___x_1724_ = lean_nat_dec_lt(v___x_1723_, v_size_1707_);
lean_dec(v___x_1723_);
if (v___x_1724_ == 0)
{
lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1728_; 
lean_dec(v_l_1710_);
v___x_1725_ = lean_nat_add(v___x_1712_, v_size_1721_);
v___x_1726_ = lean_nat_add(v___x_1725_, v_size_1707_);
lean_dec(v___x_1725_);
if (v_isShared_1716_ == 0)
{
lean_ctor_set(v___x_1715_, 4, v_r_1523_);
lean_ctor_set(v___x_1715_, 3, v_tree_1718_);
lean_ctor_set(v___x_1715_, 2, v_v_1720_);
lean_ctor_set(v___x_1715_, 1, v_k_1719_);
lean_ctor_set(v___x_1715_, 0, v___x_1726_);
v___x_1728_ = v___x_1715_;
goto v_reusejp_1727_;
}
else
{
lean_object* v_reuseFailAlloc_1729_; 
v_reuseFailAlloc_1729_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1729_, 0, v___x_1726_);
lean_ctor_set(v_reuseFailAlloc_1729_, 1, v_k_1719_);
lean_ctor_set(v_reuseFailAlloc_1729_, 2, v_v_1720_);
lean_ctor_set(v_reuseFailAlloc_1729_, 3, v_tree_1718_);
lean_ctor_set(v_reuseFailAlloc_1729_, 4, v_r_1523_);
v___x_1728_ = v_reuseFailAlloc_1729_;
goto v_reusejp_1727_;
}
v_reusejp_1727_:
{
return v___x_1728_;
}
}
else
{
lean_object* v___x_1731_; uint8_t v_isShared_1732_; uint8_t v_isSharedCheck_1784_; 
lean_inc(v_r_1711_);
lean_inc(v_v_1709_);
lean_inc(v_k_1708_);
lean_inc(v_size_1707_);
v_isSharedCheck_1784_ = !lean_is_exclusive(v_r_1523_);
if (v_isSharedCheck_1784_ == 0)
{
lean_object* v_unused_1785_; lean_object* v_unused_1786_; lean_object* v_unused_1787_; lean_object* v_unused_1788_; lean_object* v_unused_1789_; 
v_unused_1785_ = lean_ctor_get(v_r_1523_, 4);
lean_dec(v_unused_1785_);
v_unused_1786_ = lean_ctor_get(v_r_1523_, 3);
lean_dec(v_unused_1786_);
v_unused_1787_ = lean_ctor_get(v_r_1523_, 2);
lean_dec(v_unused_1787_);
v_unused_1788_ = lean_ctor_get(v_r_1523_, 1);
lean_dec(v_unused_1788_);
v_unused_1789_ = lean_ctor_get(v_r_1523_, 0);
lean_dec(v_unused_1789_);
v___x_1731_ = v_r_1523_;
v_isShared_1732_ = v_isSharedCheck_1784_;
goto v_resetjp_1730_;
}
else
{
lean_dec(v_r_1523_);
v___x_1731_ = lean_box(0);
v_isShared_1732_ = v_isSharedCheck_1784_;
goto v_resetjp_1730_;
}
v_resetjp_1730_:
{
lean_object* v_size_1733_; lean_object* v_k_1734_; lean_object* v_v_1735_; lean_object* v_l_1736_; lean_object* v_r_1737_; lean_object* v_size_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; uint8_t v___x_1741_; 
v_size_1733_ = lean_ctor_get(v_l_1710_, 0);
v_k_1734_ = lean_ctor_get(v_l_1710_, 1);
v_v_1735_ = lean_ctor_get(v_l_1710_, 2);
v_l_1736_ = lean_ctor_get(v_l_1710_, 3);
v_r_1737_ = lean_ctor_get(v_l_1710_, 4);
v_size_1738_ = lean_ctor_get(v_r_1711_, 0);
v___x_1739_ = lean_unsigned_to_nat(2u);
v___x_1740_ = lean_nat_mul(v___x_1739_, v_size_1738_);
v___x_1741_ = lean_nat_dec_lt(v_size_1733_, v___x_1740_);
lean_dec(v___x_1740_);
if (v___x_1741_ == 0)
{
lean_object* v___x_1743_; uint8_t v_isShared_1744_; uint8_t v_isSharedCheck_1769_; 
lean_inc(v_r_1737_);
lean_inc(v_l_1736_);
lean_inc(v_v_1735_);
lean_inc(v_k_1734_);
v_isSharedCheck_1769_ = !lean_is_exclusive(v_l_1710_);
if (v_isSharedCheck_1769_ == 0)
{
lean_object* v_unused_1770_; lean_object* v_unused_1771_; lean_object* v_unused_1772_; lean_object* v_unused_1773_; lean_object* v_unused_1774_; 
v_unused_1770_ = lean_ctor_get(v_l_1710_, 4);
lean_dec(v_unused_1770_);
v_unused_1771_ = lean_ctor_get(v_l_1710_, 3);
lean_dec(v_unused_1771_);
v_unused_1772_ = lean_ctor_get(v_l_1710_, 2);
lean_dec(v_unused_1772_);
v_unused_1773_ = lean_ctor_get(v_l_1710_, 1);
lean_dec(v_unused_1773_);
v_unused_1774_ = lean_ctor_get(v_l_1710_, 0);
lean_dec(v_unused_1774_);
v___x_1743_ = v_l_1710_;
v_isShared_1744_ = v_isSharedCheck_1769_;
goto v_resetjp_1742_;
}
else
{
lean_dec(v_l_1710_);
v___x_1743_ = lean_box(0);
v_isShared_1744_ = v_isSharedCheck_1769_;
goto v_resetjp_1742_;
}
v_resetjp_1742_:
{
lean_object* v___x_1745_; lean_object* v___x_1746_; lean_object* v___y_1748_; lean_object* v___y_1749_; lean_object* v___y_1750_; lean_object* v___y_1759_; 
v___x_1745_ = lean_nat_add(v___x_1712_, v_size_1721_);
v___x_1746_ = lean_nat_add(v___x_1745_, v_size_1707_);
lean_dec(v_size_1707_);
if (!lean_is_scalar(v_l_1736_))
{
lean_object* v_size_1767_; 
v_size_1767_ = lean_ctor_get(v_l_1736_, 0);
lean_inc(v_size_1767_);
v___y_1759_ = v_size_1767_;
goto v___jp_1758_;
}
else
{
lean_object* v___x_1768_; 
v___x_1768_ = lean_unsigned_to_nat(0u);
v___y_1759_ = v___x_1768_;
goto v___jp_1758_;
}
v___jp_1747_:
{
lean_object* v___x_1751_; lean_object* v___x_1753_; 
v___x_1751_ = lean_nat_add(v___y_1749_, v___y_1750_);
lean_dec(v___y_1750_);
lean_dec(v___y_1749_);
if (v_isShared_1744_ == 0)
{
lean_ctor_set(v___x_1743_, 4, v_r_1711_);
lean_ctor_set(v___x_1743_, 3, v_r_1737_);
lean_ctor_set(v___x_1743_, 2, v_v_1709_);
lean_ctor_set(v___x_1743_, 1, v_k_1708_);
lean_ctor_set(v___x_1743_, 0, v___x_1751_);
v___x_1753_ = v___x_1743_;
goto v_reusejp_1752_;
}
else
{
lean_object* v_reuseFailAlloc_1757_; 
v_reuseFailAlloc_1757_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1757_, 0, v___x_1751_);
lean_ctor_set(v_reuseFailAlloc_1757_, 1, v_k_1708_);
lean_ctor_set(v_reuseFailAlloc_1757_, 2, v_v_1709_);
lean_ctor_set(v_reuseFailAlloc_1757_, 3, v_r_1737_);
lean_ctor_set(v_reuseFailAlloc_1757_, 4, v_r_1711_);
v___x_1753_ = v_reuseFailAlloc_1757_;
goto v_reusejp_1752_;
}
v_reusejp_1752_:
{
lean_object* v___x_1755_; 
if (v_isShared_1732_ == 0)
{
lean_ctor_set(v___x_1731_, 4, v___x_1753_);
lean_ctor_set(v___x_1731_, 3, v___y_1748_);
lean_ctor_set(v___x_1731_, 2, v_v_1735_);
lean_ctor_set(v___x_1731_, 1, v_k_1734_);
lean_ctor_set(v___x_1731_, 0, v___x_1746_);
v___x_1755_ = v___x_1731_;
goto v_reusejp_1754_;
}
else
{
lean_object* v_reuseFailAlloc_1756_; 
v_reuseFailAlloc_1756_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1756_, 0, v___x_1746_);
lean_ctor_set(v_reuseFailAlloc_1756_, 1, v_k_1734_);
lean_ctor_set(v_reuseFailAlloc_1756_, 2, v_v_1735_);
lean_ctor_set(v_reuseFailAlloc_1756_, 3, v___y_1748_);
lean_ctor_set(v_reuseFailAlloc_1756_, 4, v___x_1753_);
v___x_1755_ = v_reuseFailAlloc_1756_;
goto v_reusejp_1754_;
}
v_reusejp_1754_:
{
return v___x_1755_;
}
}
}
v___jp_1758_:
{
lean_object* v___x_1760_; lean_object* v___x_1762_; 
v___x_1760_ = lean_nat_add(v___x_1745_, v___y_1759_);
lean_dec(v___y_1759_);
lean_dec(v___x_1745_);
if (v_isShared_1716_ == 0)
{
lean_ctor_set(v___x_1715_, 4, v_l_1736_);
lean_ctor_set(v___x_1715_, 3, v_tree_1718_);
lean_ctor_set(v___x_1715_, 2, v_v_1720_);
lean_ctor_set(v___x_1715_, 1, v_k_1719_);
lean_ctor_set(v___x_1715_, 0, v___x_1760_);
v___x_1762_ = v___x_1715_;
goto v_reusejp_1761_;
}
else
{
lean_object* v_reuseFailAlloc_1766_; 
v_reuseFailAlloc_1766_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1766_, 0, v___x_1760_);
lean_ctor_set(v_reuseFailAlloc_1766_, 1, v_k_1719_);
lean_ctor_set(v_reuseFailAlloc_1766_, 2, v_v_1720_);
lean_ctor_set(v_reuseFailAlloc_1766_, 3, v_tree_1718_);
lean_ctor_set(v_reuseFailAlloc_1766_, 4, v_l_1736_);
v___x_1762_ = v_reuseFailAlloc_1766_;
goto v_reusejp_1761_;
}
v_reusejp_1761_:
{
lean_object* v___x_1763_; 
v___x_1763_ = lean_nat_add(v___x_1712_, v_size_1738_);
if (!lean_is_scalar(v_r_1737_))
{
lean_object* v_size_1764_; 
v_size_1764_ = lean_ctor_get(v_r_1737_, 0);
lean_inc(v_size_1764_);
v___y_1748_ = v___x_1762_;
v___y_1749_ = v___x_1763_;
v___y_1750_ = v_size_1764_;
goto v___jp_1747_;
}
else
{
lean_object* v___x_1765_; 
v___x_1765_ = lean_unsigned_to_nat(0u);
v___y_1748_ = v___x_1762_;
v___y_1749_ = v___x_1763_;
v___y_1750_ = v___x_1765_;
goto v___jp_1747_;
}
}
}
}
}
else
{
lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1779_; 
v___x_1775_ = lean_nat_add(v___x_1712_, v_size_1721_);
v___x_1776_ = lean_nat_add(v___x_1775_, v_size_1707_);
lean_dec(v_size_1707_);
v___x_1777_ = lean_nat_add(v___x_1775_, v_size_1733_);
lean_dec(v___x_1775_);
if (v_isShared_1732_ == 0)
{
lean_ctor_set(v___x_1731_, 4, v_l_1710_);
lean_ctor_set(v___x_1731_, 3, v_tree_1718_);
lean_ctor_set(v___x_1731_, 2, v_v_1720_);
lean_ctor_set(v___x_1731_, 1, v_k_1719_);
lean_ctor_set(v___x_1731_, 0, v___x_1777_);
v___x_1779_ = v___x_1731_;
goto v_reusejp_1778_;
}
else
{
lean_object* v_reuseFailAlloc_1783_; 
v_reuseFailAlloc_1783_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1783_, 0, v___x_1777_);
lean_ctor_set(v_reuseFailAlloc_1783_, 1, v_k_1719_);
lean_ctor_set(v_reuseFailAlloc_1783_, 2, v_v_1720_);
lean_ctor_set(v_reuseFailAlloc_1783_, 3, v_tree_1718_);
lean_ctor_set(v_reuseFailAlloc_1783_, 4, v_l_1710_);
v___x_1779_ = v_reuseFailAlloc_1783_;
goto v_reusejp_1778_;
}
v_reusejp_1778_:
{
lean_object* v___x_1781_; 
if (v_isShared_1716_ == 0)
{
lean_ctor_set(v___x_1715_, 4, v_r_1711_);
lean_ctor_set(v___x_1715_, 3, v___x_1779_);
lean_ctor_set(v___x_1715_, 2, v_v_1709_);
lean_ctor_set(v___x_1715_, 1, v_k_1708_);
lean_ctor_set(v___x_1715_, 0, v___x_1776_);
v___x_1781_ = v___x_1715_;
goto v_reusejp_1780_;
}
else
{
lean_object* v_reuseFailAlloc_1782_; 
v_reuseFailAlloc_1782_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1782_, 0, v___x_1776_);
lean_ctor_set(v_reuseFailAlloc_1782_, 1, v_k_1708_);
lean_ctor_set(v_reuseFailAlloc_1782_, 2, v_v_1709_);
lean_ctor_set(v_reuseFailAlloc_1782_, 3, v___x_1779_);
lean_ctor_set(v_reuseFailAlloc_1782_, 4, v_r_1711_);
v___x_1781_ = v_reuseFailAlloc_1782_;
goto v_reusejp_1780_;
}
v_reusejp_1780_:
{
return v___x_1781_;
}
}
}
}
}
}
else
{
lean_object* v___x_1791_; uint8_t v_isShared_1792_; uint8_t v_isSharedCheck_1843_; 
lean_inc(v_r_1711_);
lean_inc(v_v_1709_);
lean_inc(v_k_1708_);
lean_inc(v_size_1707_);
v_isSharedCheck_1843_ = !lean_is_exclusive(v_r_1523_);
if (v_isSharedCheck_1843_ == 0)
{
lean_object* v_unused_1844_; lean_object* v_unused_1845_; lean_object* v_unused_1846_; lean_object* v_unused_1847_; lean_object* v_unused_1848_; 
v_unused_1844_ = lean_ctor_get(v_r_1523_, 4);
lean_dec(v_unused_1844_);
v_unused_1845_ = lean_ctor_get(v_r_1523_, 3);
lean_dec(v_unused_1845_);
v_unused_1846_ = lean_ctor_get(v_r_1523_, 2);
lean_dec(v_unused_1846_);
v_unused_1847_ = lean_ctor_get(v_r_1523_, 1);
lean_dec(v_unused_1847_);
v_unused_1848_ = lean_ctor_get(v_r_1523_, 0);
lean_dec(v_unused_1848_);
v___x_1791_ = v_r_1523_;
v_isShared_1792_ = v_isSharedCheck_1843_;
goto v_resetjp_1790_;
}
else
{
lean_dec(v_r_1523_);
v___x_1791_ = lean_box(0);
v_isShared_1792_ = v_isSharedCheck_1843_;
goto v_resetjp_1790_;
}
v_resetjp_1790_:
{
if (!lean_is_scalar(v_l_1710_))
{
if (!lean_is_scalar(v_r_1711_))
{
lean_object* v_k_1793_; lean_object* v_v_1794_; lean_object* v_size_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1799_; 
lean_inc(v_tree_1718_);
v_k_1793_ = lean_ctor_get(v___x_1717_, 0);
lean_inc(v_k_1793_);
v_v_1794_ = lean_ctor_get(v___x_1717_, 1);
lean_inc(v_v_1794_);
lean_dec_ref(v___x_1717_);
v_size_1795_ = lean_ctor_get(v_l_1710_, 0);
v___x_1796_ = lean_nat_add(v___x_1712_, v_size_1707_);
lean_dec(v_size_1707_);
v___x_1797_ = lean_nat_add(v___x_1712_, v_size_1795_);
if (v_isShared_1792_ == 0)
{
lean_ctor_set(v___x_1791_, 4, v_l_1710_);
lean_ctor_set(v___x_1791_, 3, v_tree_1718_);
lean_ctor_set(v___x_1791_, 2, v_v_1794_);
lean_ctor_set(v___x_1791_, 1, v_k_1793_);
lean_ctor_set(v___x_1791_, 0, v___x_1797_);
v___x_1799_ = v___x_1791_;
goto v_reusejp_1798_;
}
else
{
lean_object* v_reuseFailAlloc_1803_; 
v_reuseFailAlloc_1803_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1803_, 0, v___x_1797_);
lean_ctor_set(v_reuseFailAlloc_1803_, 1, v_k_1793_);
lean_ctor_set(v_reuseFailAlloc_1803_, 2, v_v_1794_);
lean_ctor_set(v_reuseFailAlloc_1803_, 3, v_tree_1718_);
lean_ctor_set(v_reuseFailAlloc_1803_, 4, v_l_1710_);
v___x_1799_ = v_reuseFailAlloc_1803_;
goto v_reusejp_1798_;
}
v_reusejp_1798_:
{
lean_object* v___x_1801_; 
if (v_isShared_1716_ == 0)
{
lean_ctor_set(v___x_1715_, 4, v_r_1711_);
lean_ctor_set(v___x_1715_, 3, v___x_1799_);
lean_ctor_set(v___x_1715_, 2, v_v_1709_);
lean_ctor_set(v___x_1715_, 1, v_k_1708_);
lean_ctor_set(v___x_1715_, 0, v___x_1796_);
v___x_1801_ = v___x_1715_;
goto v_reusejp_1800_;
}
else
{
lean_object* v_reuseFailAlloc_1802_; 
v_reuseFailAlloc_1802_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1802_, 0, v___x_1796_);
lean_ctor_set(v_reuseFailAlloc_1802_, 1, v_k_1708_);
lean_ctor_set(v_reuseFailAlloc_1802_, 2, v_v_1709_);
lean_ctor_set(v_reuseFailAlloc_1802_, 3, v___x_1799_);
lean_ctor_set(v_reuseFailAlloc_1802_, 4, v_r_1711_);
v___x_1801_ = v_reuseFailAlloc_1802_;
goto v_reusejp_1800_;
}
v_reusejp_1800_:
{
return v___x_1801_;
}
}
}
else
{
lean_object* v_k_1804_; lean_object* v_v_1805_; lean_object* v_k_1806_; lean_object* v_v_1807_; lean_object* v___x_1809_; uint8_t v_isShared_1810_; uint8_t v_isSharedCheck_1821_; 
lean_dec(v_size_1707_);
v_k_1804_ = lean_ctor_get(v___x_1717_, 0);
lean_inc(v_k_1804_);
v_v_1805_ = lean_ctor_get(v___x_1717_, 1);
lean_inc(v_v_1805_);
lean_dec_ref(v___x_1717_);
v_k_1806_ = lean_ctor_get(v_l_1710_, 1);
v_v_1807_ = lean_ctor_get(v_l_1710_, 2);
v_isSharedCheck_1821_ = !lean_is_exclusive(v_l_1710_);
if (v_isSharedCheck_1821_ == 0)
{
lean_object* v_unused_1822_; lean_object* v_unused_1823_; lean_object* v_unused_1824_; 
v_unused_1822_ = lean_ctor_get(v_l_1710_, 4);
lean_dec(v_unused_1822_);
v_unused_1823_ = lean_ctor_get(v_l_1710_, 3);
lean_dec(v_unused_1823_);
v_unused_1824_ = lean_ctor_get(v_l_1710_, 0);
lean_dec(v_unused_1824_);
v___x_1809_ = v_l_1710_;
v_isShared_1810_ = v_isSharedCheck_1821_;
goto v_resetjp_1808_;
}
else
{
lean_inc(v_v_1807_);
lean_inc(v_k_1806_);
lean_dec(v_l_1710_);
v___x_1809_ = lean_box(0);
v_isShared_1810_ = v_isSharedCheck_1821_;
goto v_resetjp_1808_;
}
v_resetjp_1808_:
{
lean_object* v___x_1811_; lean_object* v___x_1813_; 
v___x_1811_ = lean_unsigned_to_nat(3u);
if (v_isShared_1810_ == 0)
{
lean_ctor_set(v___x_1809_, 4, v_r_1711_);
lean_ctor_set(v___x_1809_, 3, v_r_1711_);
lean_ctor_set(v___x_1809_, 2, v_v_1805_);
lean_ctor_set(v___x_1809_, 1, v_k_1804_);
lean_ctor_set(v___x_1809_, 0, v___x_1712_);
v___x_1813_ = v___x_1809_;
goto v_reusejp_1812_;
}
else
{
lean_object* v_reuseFailAlloc_1820_; 
v_reuseFailAlloc_1820_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1820_, 0, v___x_1712_);
lean_ctor_set(v_reuseFailAlloc_1820_, 1, v_k_1804_);
lean_ctor_set(v_reuseFailAlloc_1820_, 2, v_v_1805_);
lean_ctor_set(v_reuseFailAlloc_1820_, 3, v_r_1711_);
lean_ctor_set(v_reuseFailAlloc_1820_, 4, v_r_1711_);
v___x_1813_ = v_reuseFailAlloc_1820_;
goto v_reusejp_1812_;
}
v_reusejp_1812_:
{
lean_object* v___x_1815_; 
if (v_isShared_1792_ == 0)
{
lean_ctor_set(v___x_1791_, 3, v_r_1711_);
lean_ctor_set(v___x_1791_, 0, v___x_1712_);
v___x_1815_ = v___x_1791_;
goto v_reusejp_1814_;
}
else
{
lean_object* v_reuseFailAlloc_1819_; 
v_reuseFailAlloc_1819_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1819_, 0, v___x_1712_);
lean_ctor_set(v_reuseFailAlloc_1819_, 1, v_k_1708_);
lean_ctor_set(v_reuseFailAlloc_1819_, 2, v_v_1709_);
lean_ctor_set(v_reuseFailAlloc_1819_, 3, v_r_1711_);
lean_ctor_set(v_reuseFailAlloc_1819_, 4, v_r_1711_);
v___x_1815_ = v_reuseFailAlloc_1819_;
goto v_reusejp_1814_;
}
v_reusejp_1814_:
{
lean_object* v___x_1817_; 
if (v_isShared_1716_ == 0)
{
lean_ctor_set(v___x_1715_, 4, v___x_1815_);
lean_ctor_set(v___x_1715_, 3, v___x_1813_);
lean_ctor_set(v___x_1715_, 2, v_v_1807_);
lean_ctor_set(v___x_1715_, 1, v_k_1806_);
lean_ctor_set(v___x_1715_, 0, v___x_1811_);
v___x_1817_ = v___x_1715_;
goto v_reusejp_1816_;
}
else
{
lean_object* v_reuseFailAlloc_1818_; 
v_reuseFailAlloc_1818_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1818_, 0, v___x_1811_);
lean_ctor_set(v_reuseFailAlloc_1818_, 1, v_k_1806_);
lean_ctor_set(v_reuseFailAlloc_1818_, 2, v_v_1807_);
lean_ctor_set(v_reuseFailAlloc_1818_, 3, v___x_1813_);
lean_ctor_set(v_reuseFailAlloc_1818_, 4, v___x_1815_);
v___x_1817_ = v_reuseFailAlloc_1818_;
goto v_reusejp_1816_;
}
v_reusejp_1816_:
{
return v___x_1817_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_1711_))
{
lean_object* v_k_1825_; lean_object* v_v_1826_; lean_object* v___x_1827_; lean_object* v___x_1829_; 
lean_dec(v_size_1707_);
v_k_1825_ = lean_ctor_get(v___x_1717_, 0);
lean_inc(v_k_1825_);
v_v_1826_ = lean_ctor_get(v___x_1717_, 1);
lean_inc(v_v_1826_);
lean_dec_ref(v___x_1717_);
v___x_1827_ = lean_unsigned_to_nat(3u);
if (v_isShared_1792_ == 0)
{
lean_ctor_set(v___x_1791_, 4, v_l_1710_);
lean_ctor_set(v___x_1791_, 2, v_v_1826_);
lean_ctor_set(v___x_1791_, 1, v_k_1825_);
lean_ctor_set(v___x_1791_, 0, v___x_1712_);
v___x_1829_ = v___x_1791_;
goto v_reusejp_1828_;
}
else
{
lean_object* v_reuseFailAlloc_1833_; 
v_reuseFailAlloc_1833_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1833_, 0, v___x_1712_);
lean_ctor_set(v_reuseFailAlloc_1833_, 1, v_k_1825_);
lean_ctor_set(v_reuseFailAlloc_1833_, 2, v_v_1826_);
lean_ctor_set(v_reuseFailAlloc_1833_, 3, v_l_1710_);
lean_ctor_set(v_reuseFailAlloc_1833_, 4, v_l_1710_);
v___x_1829_ = v_reuseFailAlloc_1833_;
goto v_reusejp_1828_;
}
v_reusejp_1828_:
{
lean_object* v___x_1831_; 
if (v_isShared_1716_ == 0)
{
lean_ctor_set(v___x_1715_, 4, v_r_1711_);
lean_ctor_set(v___x_1715_, 3, v___x_1829_);
lean_ctor_set(v___x_1715_, 2, v_v_1709_);
lean_ctor_set(v___x_1715_, 1, v_k_1708_);
lean_ctor_set(v___x_1715_, 0, v___x_1827_);
v___x_1831_ = v___x_1715_;
goto v_reusejp_1830_;
}
else
{
lean_object* v_reuseFailAlloc_1832_; 
v_reuseFailAlloc_1832_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1832_, 0, v___x_1827_);
lean_ctor_set(v_reuseFailAlloc_1832_, 1, v_k_1708_);
lean_ctor_set(v_reuseFailAlloc_1832_, 2, v_v_1709_);
lean_ctor_set(v_reuseFailAlloc_1832_, 3, v___x_1829_);
lean_ctor_set(v_reuseFailAlloc_1832_, 4, v_r_1711_);
v___x_1831_ = v_reuseFailAlloc_1832_;
goto v_reusejp_1830_;
}
v_reusejp_1830_:
{
return v___x_1831_;
}
}
}
else
{
lean_object* v_k_1834_; lean_object* v_v_1835_; lean_object* v___x_1837_; 
v_k_1834_ = lean_ctor_get(v___x_1717_, 0);
lean_inc(v_k_1834_);
v_v_1835_ = lean_ctor_get(v___x_1717_, 1);
lean_inc(v_v_1835_);
lean_dec_ref(v___x_1717_);
if (v_isShared_1792_ == 0)
{
lean_ctor_set(v___x_1791_, 3, v_r_1711_);
v___x_1837_ = v___x_1791_;
goto v_reusejp_1836_;
}
else
{
lean_object* v_reuseFailAlloc_1842_; 
v_reuseFailAlloc_1842_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1842_, 0, v_size_1707_);
lean_ctor_set(v_reuseFailAlloc_1842_, 1, v_k_1708_);
lean_ctor_set(v_reuseFailAlloc_1842_, 2, v_v_1709_);
lean_ctor_set(v_reuseFailAlloc_1842_, 3, v_r_1711_);
lean_ctor_set(v_reuseFailAlloc_1842_, 4, v_r_1711_);
v___x_1837_ = v_reuseFailAlloc_1842_;
goto v_reusejp_1836_;
}
v_reusejp_1836_:
{
lean_object* v___x_1838_; lean_object* v___x_1840_; 
v___x_1838_ = lean_unsigned_to_nat(2u);
if (v_isShared_1716_ == 0)
{
lean_ctor_set(v___x_1715_, 4, v___x_1837_);
lean_ctor_set(v___x_1715_, 3, v_r_1711_);
lean_ctor_set(v___x_1715_, 2, v_v_1835_);
lean_ctor_set(v___x_1715_, 1, v_k_1834_);
lean_ctor_set(v___x_1715_, 0, v___x_1838_);
v___x_1840_ = v___x_1715_;
goto v_reusejp_1839_;
}
else
{
lean_object* v_reuseFailAlloc_1841_; 
v_reuseFailAlloc_1841_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1841_, 0, v___x_1838_);
lean_ctor_set(v_reuseFailAlloc_1841_, 1, v_k_1834_);
lean_ctor_set(v_reuseFailAlloc_1841_, 2, v_v_1835_);
lean_ctor_set(v_reuseFailAlloc_1841_, 3, v_r_1711_);
lean_ctor_set(v_reuseFailAlloc_1841_, 4, v___x_1837_);
v___x_1840_ = v_reuseFailAlloc_1841_;
goto v_reusejp_1839_;
}
v_reusejp_1839_:
{
return v___x_1840_;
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
lean_object* v___x_1856_; uint8_t v_isShared_1857_; uint8_t v_isSharedCheck_2007_; 
lean_inc(v_r_1711_);
lean_inc(v_v_1709_);
lean_inc(v_k_1708_);
v_isSharedCheck_2007_ = !lean_is_exclusive(v_r_1523_);
if (v_isSharedCheck_2007_ == 0)
{
lean_object* v_unused_2008_; lean_object* v_unused_2009_; lean_object* v_unused_2010_; lean_object* v_unused_2011_; lean_object* v_unused_2012_; 
v_unused_2008_ = lean_ctor_get(v_r_1523_, 4);
lean_dec(v_unused_2008_);
v_unused_2009_ = lean_ctor_get(v_r_1523_, 3);
lean_dec(v_unused_2009_);
v_unused_2010_ = lean_ctor_get(v_r_1523_, 2);
lean_dec(v_unused_2010_);
v_unused_2011_ = lean_ctor_get(v_r_1523_, 1);
lean_dec(v_unused_2011_);
v_unused_2012_ = lean_ctor_get(v_r_1523_, 0);
lean_dec(v_unused_2012_);
v___x_1856_ = v_r_1523_;
v_isShared_1857_ = v_isSharedCheck_2007_;
goto v_resetjp_1855_;
}
else
{
lean_dec(v_r_1523_);
v___x_1856_ = lean_box(0);
v_isShared_1857_ = v_isSharedCheck_2007_;
goto v_resetjp_1855_;
}
v_resetjp_1855_:
{
lean_object* v___x_1858_; lean_object* v_tree_1859_; 
v___x_1858_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_1708_, v_v_1709_, v_l_1710_, v_r_1711_);
v_tree_1859_ = lean_ctor_get(v___x_1858_, 2);
lean_inc(v_tree_1859_);
if (!lean_is_scalar(v_tree_1859_))
{
lean_object* v_k_1860_; lean_object* v_v_1861_; lean_object* v_size_1862_; lean_object* v___x_1863_; lean_object* v___x_1864_; uint8_t v___x_1865_; 
v_k_1860_ = lean_ctor_get(v___x_1858_, 0);
lean_inc(v_k_1860_);
v_v_1861_ = lean_ctor_get(v___x_1858_, 1);
lean_inc(v_v_1861_);
lean_dec_ref(v___x_1858_);
v_size_1862_ = lean_ctor_get(v_tree_1859_, 0);
v___x_1863_ = lean_unsigned_to_nat(3u);
v___x_1864_ = lean_nat_mul(v___x_1863_, v_size_1862_);
v___x_1865_ = lean_nat_dec_lt(v___x_1864_, v_size_1702_);
lean_dec(v___x_1864_);
if (v___x_1865_ == 0)
{
lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1869_; 
lean_dec(v_r_1706_);
v___x_1866_ = lean_nat_add(v___x_1712_, v_size_1702_);
v___x_1867_ = lean_nat_add(v___x_1866_, v_size_1862_);
lean_dec(v___x_1866_);
if (v_isShared_1857_ == 0)
{
lean_ctor_set(v___x_1856_, 4, v_tree_1859_);
lean_ctor_set(v___x_1856_, 3, v_l_1522_);
lean_ctor_set(v___x_1856_, 2, v_v_1861_);
lean_ctor_set(v___x_1856_, 1, v_k_1860_);
lean_ctor_set(v___x_1856_, 0, v___x_1867_);
v___x_1869_ = v___x_1856_;
goto v_reusejp_1868_;
}
else
{
lean_object* v_reuseFailAlloc_1870_; 
v_reuseFailAlloc_1870_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1870_, 0, v___x_1867_);
lean_ctor_set(v_reuseFailAlloc_1870_, 1, v_k_1860_);
lean_ctor_set(v_reuseFailAlloc_1870_, 2, v_v_1861_);
lean_ctor_set(v_reuseFailAlloc_1870_, 3, v_l_1522_);
lean_ctor_set(v_reuseFailAlloc_1870_, 4, v_tree_1859_);
v___x_1869_ = v_reuseFailAlloc_1870_;
goto v_reusejp_1868_;
}
v_reusejp_1868_:
{
return v___x_1869_;
}
}
else
{
lean_object* v___x_1872_; uint8_t v_isShared_1873_; uint8_t v_isSharedCheck_1936_; 
lean_inc(v_l_1705_);
lean_inc(v_v_1704_);
lean_inc(v_k_1703_);
lean_inc(v_size_1702_);
v_isSharedCheck_1936_ = !lean_is_exclusive(v_l_1522_);
if (v_isSharedCheck_1936_ == 0)
{
lean_object* v_unused_1937_; lean_object* v_unused_1938_; lean_object* v_unused_1939_; lean_object* v_unused_1940_; lean_object* v_unused_1941_; 
v_unused_1937_ = lean_ctor_get(v_l_1522_, 4);
lean_dec(v_unused_1937_);
v_unused_1938_ = lean_ctor_get(v_l_1522_, 3);
lean_dec(v_unused_1938_);
v_unused_1939_ = lean_ctor_get(v_l_1522_, 2);
lean_dec(v_unused_1939_);
v_unused_1940_ = lean_ctor_get(v_l_1522_, 1);
lean_dec(v_unused_1940_);
v_unused_1941_ = lean_ctor_get(v_l_1522_, 0);
lean_dec(v_unused_1941_);
v___x_1872_ = v_l_1522_;
v_isShared_1873_ = v_isSharedCheck_1936_;
goto v_resetjp_1871_;
}
else
{
lean_dec(v_l_1522_);
v___x_1872_ = lean_box(0);
v_isShared_1873_ = v_isSharedCheck_1936_;
goto v_resetjp_1871_;
}
v_resetjp_1871_:
{
lean_object* v_size_1874_; lean_object* v_size_1875_; lean_object* v_k_1876_; lean_object* v_v_1877_; lean_object* v_l_1878_; lean_object* v_r_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; uint8_t v___x_1882_; 
v_size_1874_ = lean_ctor_get(v_l_1705_, 0);
v_size_1875_ = lean_ctor_get(v_r_1706_, 0);
v_k_1876_ = lean_ctor_get(v_r_1706_, 1);
v_v_1877_ = lean_ctor_get(v_r_1706_, 2);
v_l_1878_ = lean_ctor_get(v_r_1706_, 3);
v_r_1879_ = lean_ctor_get(v_r_1706_, 4);
v___x_1880_ = lean_unsigned_to_nat(2u);
v___x_1881_ = lean_nat_mul(v___x_1880_, v_size_1874_);
v___x_1882_ = lean_nat_dec_lt(v_size_1875_, v___x_1881_);
lean_dec(v___x_1881_);
if (v___x_1882_ == 0)
{
lean_object* v___x_1884_; uint8_t v_isShared_1885_; uint8_t v_isSharedCheck_1920_; 
lean_inc(v_r_1879_);
lean_inc(v_l_1878_);
lean_inc(v_v_1877_);
lean_inc(v_k_1876_);
lean_del_object(v___x_1872_);
v_isSharedCheck_1920_ = !lean_is_exclusive(v_r_1706_);
if (v_isSharedCheck_1920_ == 0)
{
lean_object* v_unused_1921_; lean_object* v_unused_1922_; lean_object* v_unused_1923_; lean_object* v_unused_1924_; lean_object* v_unused_1925_; 
v_unused_1921_ = lean_ctor_get(v_r_1706_, 4);
lean_dec(v_unused_1921_);
v_unused_1922_ = lean_ctor_get(v_r_1706_, 3);
lean_dec(v_unused_1922_);
v_unused_1923_ = lean_ctor_get(v_r_1706_, 2);
lean_dec(v_unused_1923_);
v_unused_1924_ = lean_ctor_get(v_r_1706_, 1);
lean_dec(v_unused_1924_);
v_unused_1925_ = lean_ctor_get(v_r_1706_, 0);
lean_dec(v_unused_1925_);
v___x_1884_ = v_r_1706_;
v_isShared_1885_ = v_isSharedCheck_1920_;
goto v_resetjp_1883_;
}
else
{
lean_dec(v_r_1706_);
v___x_1884_ = lean_box(0);
v_isShared_1885_ = v_isSharedCheck_1920_;
goto v_resetjp_1883_;
}
v_resetjp_1883_:
{
lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___y_1889_; lean_object* v___y_1890_; lean_object* v___y_1891_; lean_object* v___x_1908_; lean_object* v___y_1910_; 
v___x_1886_ = lean_nat_add(v___x_1712_, v_size_1702_);
lean_dec(v_size_1702_);
v___x_1887_ = lean_nat_add(v___x_1886_, v_size_1862_);
lean_dec(v___x_1886_);
v___x_1908_ = lean_nat_add(v___x_1712_, v_size_1874_);
if (!lean_is_scalar(v_l_1878_))
{
lean_object* v_size_1918_; 
v_size_1918_ = lean_ctor_get(v_l_1878_, 0);
lean_inc(v_size_1918_);
v___y_1910_ = v_size_1918_;
goto v___jp_1909_;
}
else
{
lean_object* v___x_1919_; 
v___x_1919_ = lean_unsigned_to_nat(0u);
v___y_1910_ = v___x_1919_;
goto v___jp_1909_;
}
v___jp_1888_:
{
lean_object* v___x_1892_; lean_object* v___x_1894_; 
v___x_1892_ = lean_nat_add(v___y_1889_, v___y_1891_);
lean_dec(v___y_1891_);
lean_dec(v___y_1889_);
lean_inc_ref(v_tree_1859_);
if (v_isShared_1885_ == 0)
{
lean_ctor_set(v___x_1884_, 4, v_tree_1859_);
lean_ctor_set(v___x_1884_, 3, v_r_1879_);
lean_ctor_set(v___x_1884_, 2, v_v_1861_);
lean_ctor_set(v___x_1884_, 1, v_k_1860_);
lean_ctor_set(v___x_1884_, 0, v___x_1892_);
v___x_1894_ = v___x_1884_;
goto v_reusejp_1893_;
}
else
{
lean_object* v_reuseFailAlloc_1907_; 
v_reuseFailAlloc_1907_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1907_, 0, v___x_1892_);
lean_ctor_set(v_reuseFailAlloc_1907_, 1, v_k_1860_);
lean_ctor_set(v_reuseFailAlloc_1907_, 2, v_v_1861_);
lean_ctor_set(v_reuseFailAlloc_1907_, 3, v_r_1879_);
lean_ctor_set(v_reuseFailAlloc_1907_, 4, v_tree_1859_);
v___x_1894_ = v_reuseFailAlloc_1907_;
goto v_reusejp_1893_;
}
v_reusejp_1893_:
{
lean_object* v___x_1896_; uint8_t v_isShared_1897_; uint8_t v_isSharedCheck_1901_; 
v_isSharedCheck_1901_ = !lean_is_exclusive(v_tree_1859_);
if (v_isSharedCheck_1901_ == 0)
{
lean_object* v_unused_1902_; lean_object* v_unused_1903_; lean_object* v_unused_1904_; lean_object* v_unused_1905_; lean_object* v_unused_1906_; 
v_unused_1902_ = lean_ctor_get(v_tree_1859_, 4);
lean_dec(v_unused_1902_);
v_unused_1903_ = lean_ctor_get(v_tree_1859_, 3);
lean_dec(v_unused_1903_);
v_unused_1904_ = lean_ctor_get(v_tree_1859_, 2);
lean_dec(v_unused_1904_);
v_unused_1905_ = lean_ctor_get(v_tree_1859_, 1);
lean_dec(v_unused_1905_);
v_unused_1906_ = lean_ctor_get(v_tree_1859_, 0);
lean_dec(v_unused_1906_);
v___x_1896_ = v_tree_1859_;
v_isShared_1897_ = v_isSharedCheck_1901_;
goto v_resetjp_1895_;
}
else
{
lean_dec(v_tree_1859_);
v___x_1896_ = lean_box(0);
v_isShared_1897_ = v_isSharedCheck_1901_;
goto v_resetjp_1895_;
}
v_resetjp_1895_:
{
lean_object* v___x_1899_; 
if (v_isShared_1897_ == 0)
{
lean_ctor_set(v___x_1896_, 4, v___x_1894_);
lean_ctor_set(v___x_1896_, 3, v___y_1890_);
lean_ctor_set(v___x_1896_, 2, v_v_1877_);
lean_ctor_set(v___x_1896_, 1, v_k_1876_);
lean_ctor_set(v___x_1896_, 0, v___x_1887_);
v___x_1899_ = v___x_1896_;
goto v_reusejp_1898_;
}
else
{
lean_object* v_reuseFailAlloc_1900_; 
v_reuseFailAlloc_1900_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1900_, 0, v___x_1887_);
lean_ctor_set(v_reuseFailAlloc_1900_, 1, v_k_1876_);
lean_ctor_set(v_reuseFailAlloc_1900_, 2, v_v_1877_);
lean_ctor_set(v_reuseFailAlloc_1900_, 3, v___y_1890_);
lean_ctor_set(v_reuseFailAlloc_1900_, 4, v___x_1894_);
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
v___jp_1909_:
{
lean_object* v___x_1911_; lean_object* v___x_1913_; 
v___x_1911_ = lean_nat_add(v___x_1908_, v___y_1910_);
lean_dec(v___y_1910_);
lean_dec(v___x_1908_);
if (v_isShared_1857_ == 0)
{
lean_ctor_set(v___x_1856_, 4, v_l_1878_);
lean_ctor_set(v___x_1856_, 3, v_l_1705_);
lean_ctor_set(v___x_1856_, 2, v_v_1704_);
lean_ctor_set(v___x_1856_, 1, v_k_1703_);
lean_ctor_set(v___x_1856_, 0, v___x_1911_);
v___x_1913_ = v___x_1856_;
goto v_reusejp_1912_;
}
else
{
lean_object* v_reuseFailAlloc_1917_; 
v_reuseFailAlloc_1917_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1917_, 0, v___x_1911_);
lean_ctor_set(v_reuseFailAlloc_1917_, 1, v_k_1703_);
lean_ctor_set(v_reuseFailAlloc_1917_, 2, v_v_1704_);
lean_ctor_set(v_reuseFailAlloc_1917_, 3, v_l_1705_);
lean_ctor_set(v_reuseFailAlloc_1917_, 4, v_l_1878_);
v___x_1913_ = v_reuseFailAlloc_1917_;
goto v_reusejp_1912_;
}
v_reusejp_1912_:
{
lean_object* v___x_1914_; 
v___x_1914_ = lean_nat_add(v___x_1712_, v_size_1862_);
if (!lean_is_scalar(v_r_1879_))
{
lean_object* v_size_1915_; 
v_size_1915_ = lean_ctor_get(v_r_1879_, 0);
lean_inc(v_size_1915_);
v___y_1889_ = v___x_1914_;
v___y_1890_ = v___x_1913_;
v___y_1891_ = v_size_1915_;
goto v___jp_1888_;
}
else
{
lean_object* v___x_1916_; 
v___x_1916_ = lean_unsigned_to_nat(0u);
v___y_1889_ = v___x_1914_;
v___y_1890_ = v___x_1913_;
v___y_1891_ = v___x_1916_;
goto v___jp_1888_;
}
}
}
}
}
else
{
lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1931_; 
v___x_1926_ = lean_nat_add(v___x_1712_, v_size_1702_);
lean_dec(v_size_1702_);
v___x_1927_ = lean_nat_add(v___x_1926_, v_size_1862_);
lean_dec(v___x_1926_);
v___x_1928_ = lean_nat_add(v___x_1712_, v_size_1862_);
v___x_1929_ = lean_nat_add(v___x_1928_, v_size_1875_);
lean_dec(v___x_1928_);
if (v_isShared_1857_ == 0)
{
lean_ctor_set(v___x_1856_, 4, v_tree_1859_);
lean_ctor_set(v___x_1856_, 3, v_r_1706_);
lean_ctor_set(v___x_1856_, 2, v_v_1861_);
lean_ctor_set(v___x_1856_, 1, v_k_1860_);
lean_ctor_set(v___x_1856_, 0, v___x_1929_);
v___x_1931_ = v___x_1856_;
goto v_reusejp_1930_;
}
else
{
lean_object* v_reuseFailAlloc_1935_; 
v_reuseFailAlloc_1935_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1935_, 0, v___x_1929_);
lean_ctor_set(v_reuseFailAlloc_1935_, 1, v_k_1860_);
lean_ctor_set(v_reuseFailAlloc_1935_, 2, v_v_1861_);
lean_ctor_set(v_reuseFailAlloc_1935_, 3, v_r_1706_);
lean_ctor_set(v_reuseFailAlloc_1935_, 4, v_tree_1859_);
v___x_1931_ = v_reuseFailAlloc_1935_;
goto v_reusejp_1930_;
}
v_reusejp_1930_:
{
lean_object* v___x_1933_; 
if (v_isShared_1873_ == 0)
{
lean_ctor_set(v___x_1872_, 4, v___x_1931_);
lean_ctor_set(v___x_1872_, 0, v___x_1927_);
v___x_1933_ = v___x_1872_;
goto v_reusejp_1932_;
}
else
{
lean_object* v_reuseFailAlloc_1934_; 
v_reuseFailAlloc_1934_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1934_, 0, v___x_1927_);
lean_ctor_set(v_reuseFailAlloc_1934_, 1, v_k_1703_);
lean_ctor_set(v_reuseFailAlloc_1934_, 2, v_v_1704_);
lean_ctor_set(v_reuseFailAlloc_1934_, 3, v_l_1705_);
lean_ctor_set(v_reuseFailAlloc_1934_, 4, v___x_1931_);
v___x_1933_ = v_reuseFailAlloc_1934_;
goto v_reusejp_1932_;
}
v_reusejp_1932_:
{
return v___x_1933_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_l_1705_))
{
lean_object* v___x_1943_; uint8_t v_isShared_1944_; uint8_t v_isSharedCheck_1965_; 
lean_inc_ref(v_l_1705_);
lean_inc(v_v_1704_);
lean_inc(v_k_1703_);
lean_inc(v_size_1702_);
v_isSharedCheck_1965_ = !lean_is_exclusive(v_l_1522_);
if (v_isSharedCheck_1965_ == 0)
{
lean_object* v_unused_1966_; lean_object* v_unused_1967_; lean_object* v_unused_1968_; lean_object* v_unused_1969_; lean_object* v_unused_1970_; 
v_unused_1966_ = lean_ctor_get(v_l_1522_, 4);
lean_dec(v_unused_1966_);
v_unused_1967_ = lean_ctor_get(v_l_1522_, 3);
lean_dec(v_unused_1967_);
v_unused_1968_ = lean_ctor_get(v_l_1522_, 2);
lean_dec(v_unused_1968_);
v_unused_1969_ = lean_ctor_get(v_l_1522_, 1);
lean_dec(v_unused_1969_);
v_unused_1970_ = lean_ctor_get(v_l_1522_, 0);
lean_dec(v_unused_1970_);
v___x_1943_ = v_l_1522_;
v_isShared_1944_ = v_isSharedCheck_1965_;
goto v_resetjp_1942_;
}
else
{
lean_dec(v_l_1522_);
v___x_1943_ = lean_box(0);
v_isShared_1944_ = v_isSharedCheck_1965_;
goto v_resetjp_1942_;
}
v_resetjp_1942_:
{
if (!lean_is_scalar(v_r_1706_))
{
lean_object* v_k_1945_; lean_object* v_v_1946_; lean_object* v_size_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1951_; 
v_k_1945_ = lean_ctor_get(v___x_1858_, 0);
lean_inc(v_k_1945_);
v_v_1946_ = lean_ctor_get(v___x_1858_, 1);
lean_inc(v_v_1946_);
lean_dec_ref(v___x_1858_);
v_size_1947_ = lean_ctor_get(v_r_1706_, 0);
v___x_1948_ = lean_nat_add(v___x_1712_, v_size_1702_);
lean_dec(v_size_1702_);
v___x_1949_ = lean_nat_add(v___x_1712_, v_size_1947_);
if (v_isShared_1857_ == 0)
{
lean_ctor_set(v___x_1856_, 4, v_tree_1859_);
lean_ctor_set(v___x_1856_, 3, v_r_1706_);
lean_ctor_set(v___x_1856_, 2, v_v_1946_);
lean_ctor_set(v___x_1856_, 1, v_k_1945_);
lean_ctor_set(v___x_1856_, 0, v___x_1949_);
v___x_1951_ = v___x_1856_;
goto v_reusejp_1950_;
}
else
{
lean_object* v_reuseFailAlloc_1955_; 
v_reuseFailAlloc_1955_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1955_, 0, v___x_1949_);
lean_ctor_set(v_reuseFailAlloc_1955_, 1, v_k_1945_);
lean_ctor_set(v_reuseFailAlloc_1955_, 2, v_v_1946_);
lean_ctor_set(v_reuseFailAlloc_1955_, 3, v_r_1706_);
lean_ctor_set(v_reuseFailAlloc_1955_, 4, v_tree_1859_);
v___x_1951_ = v_reuseFailAlloc_1955_;
goto v_reusejp_1950_;
}
v_reusejp_1950_:
{
lean_object* v___x_1953_; 
if (v_isShared_1944_ == 0)
{
lean_ctor_set(v___x_1943_, 4, v___x_1951_);
lean_ctor_set(v___x_1943_, 0, v___x_1948_);
v___x_1953_ = v___x_1943_;
goto v_reusejp_1952_;
}
else
{
lean_object* v_reuseFailAlloc_1954_; 
v_reuseFailAlloc_1954_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1954_, 0, v___x_1948_);
lean_ctor_set(v_reuseFailAlloc_1954_, 1, v_k_1703_);
lean_ctor_set(v_reuseFailAlloc_1954_, 2, v_v_1704_);
lean_ctor_set(v_reuseFailAlloc_1954_, 3, v_l_1705_);
lean_ctor_set(v_reuseFailAlloc_1954_, 4, v___x_1951_);
v___x_1953_ = v_reuseFailAlloc_1954_;
goto v_reusejp_1952_;
}
v_reusejp_1952_:
{
return v___x_1953_;
}
}
}
else
{
lean_object* v_k_1956_; lean_object* v_v_1957_; lean_object* v___x_1958_; lean_object* v___x_1960_; 
lean_dec(v_size_1702_);
v_k_1956_ = lean_ctor_get(v___x_1858_, 0);
lean_inc(v_k_1956_);
v_v_1957_ = lean_ctor_get(v___x_1858_, 1);
lean_inc(v_v_1957_);
lean_dec_ref(v___x_1858_);
v___x_1958_ = lean_unsigned_to_nat(3u);
if (v_isShared_1857_ == 0)
{
lean_ctor_set(v___x_1856_, 4, v_r_1706_);
lean_ctor_set(v___x_1856_, 3, v_r_1706_);
lean_ctor_set(v___x_1856_, 2, v_v_1957_);
lean_ctor_set(v___x_1856_, 1, v_k_1956_);
lean_ctor_set(v___x_1856_, 0, v___x_1712_);
v___x_1960_ = v___x_1856_;
goto v_reusejp_1959_;
}
else
{
lean_object* v_reuseFailAlloc_1964_; 
v_reuseFailAlloc_1964_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1964_, 0, v___x_1712_);
lean_ctor_set(v_reuseFailAlloc_1964_, 1, v_k_1956_);
lean_ctor_set(v_reuseFailAlloc_1964_, 2, v_v_1957_);
lean_ctor_set(v_reuseFailAlloc_1964_, 3, v_r_1706_);
lean_ctor_set(v_reuseFailAlloc_1964_, 4, v_r_1706_);
v___x_1960_ = v_reuseFailAlloc_1964_;
goto v_reusejp_1959_;
}
v_reusejp_1959_:
{
lean_object* v___x_1962_; 
if (v_isShared_1944_ == 0)
{
lean_ctor_set(v___x_1943_, 4, v___x_1960_);
lean_ctor_set(v___x_1943_, 0, v___x_1958_);
v___x_1962_ = v___x_1943_;
goto v_reusejp_1961_;
}
else
{
lean_object* v_reuseFailAlloc_1963_; 
v_reuseFailAlloc_1963_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1963_, 0, v___x_1958_);
lean_ctor_set(v_reuseFailAlloc_1963_, 1, v_k_1703_);
lean_ctor_set(v_reuseFailAlloc_1963_, 2, v_v_1704_);
lean_ctor_set(v_reuseFailAlloc_1963_, 3, v_l_1705_);
lean_ctor_set(v_reuseFailAlloc_1963_, 4, v___x_1960_);
v___x_1962_ = v_reuseFailAlloc_1963_;
goto v_reusejp_1961_;
}
v_reusejp_1961_:
{
return v___x_1962_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_1706_))
{
lean_object* v___x_1972_; uint8_t v_isShared_1973_; uint8_t v_isSharedCheck_1995_; 
lean_inc(v_l_1705_);
lean_inc(v_v_1704_);
lean_inc(v_k_1703_);
v_isSharedCheck_1995_ = !lean_is_exclusive(v_l_1522_);
if (v_isSharedCheck_1995_ == 0)
{
lean_object* v_unused_1996_; lean_object* v_unused_1997_; lean_object* v_unused_1998_; lean_object* v_unused_1999_; lean_object* v_unused_2000_; 
v_unused_1996_ = lean_ctor_get(v_l_1522_, 4);
lean_dec(v_unused_1996_);
v_unused_1997_ = lean_ctor_get(v_l_1522_, 3);
lean_dec(v_unused_1997_);
v_unused_1998_ = lean_ctor_get(v_l_1522_, 2);
lean_dec(v_unused_1998_);
v_unused_1999_ = lean_ctor_get(v_l_1522_, 1);
lean_dec(v_unused_1999_);
v_unused_2000_ = lean_ctor_get(v_l_1522_, 0);
lean_dec(v_unused_2000_);
v___x_1972_ = v_l_1522_;
v_isShared_1973_ = v_isSharedCheck_1995_;
goto v_resetjp_1971_;
}
else
{
lean_dec(v_l_1522_);
v___x_1972_ = lean_box(0);
v_isShared_1973_ = v_isSharedCheck_1995_;
goto v_resetjp_1971_;
}
v_resetjp_1971_:
{
lean_object* v_k_1974_; lean_object* v_v_1975_; lean_object* v_k_1976_; lean_object* v_v_1977_; lean_object* v___x_1979_; uint8_t v_isShared_1980_; uint8_t v_isSharedCheck_1991_; 
v_k_1974_ = lean_ctor_get(v___x_1858_, 0);
lean_inc(v_k_1974_);
v_v_1975_ = lean_ctor_get(v___x_1858_, 1);
lean_inc(v_v_1975_);
lean_dec_ref(v___x_1858_);
v_k_1976_ = lean_ctor_get(v_r_1706_, 1);
v_v_1977_ = lean_ctor_get(v_r_1706_, 2);
v_isSharedCheck_1991_ = !lean_is_exclusive(v_r_1706_);
if (v_isSharedCheck_1991_ == 0)
{
lean_object* v_unused_1992_; lean_object* v_unused_1993_; lean_object* v_unused_1994_; 
v_unused_1992_ = lean_ctor_get(v_r_1706_, 4);
lean_dec(v_unused_1992_);
v_unused_1993_ = lean_ctor_get(v_r_1706_, 3);
lean_dec(v_unused_1993_);
v_unused_1994_ = lean_ctor_get(v_r_1706_, 0);
lean_dec(v_unused_1994_);
v___x_1979_ = v_r_1706_;
v_isShared_1980_ = v_isSharedCheck_1991_;
goto v_resetjp_1978_;
}
else
{
lean_inc(v_v_1977_);
lean_inc(v_k_1976_);
lean_dec(v_r_1706_);
v___x_1979_ = lean_box(0);
v_isShared_1980_ = v_isSharedCheck_1991_;
goto v_resetjp_1978_;
}
v_resetjp_1978_:
{
lean_object* v___x_1981_; lean_object* v___x_1983_; 
v___x_1981_ = lean_unsigned_to_nat(3u);
if (v_isShared_1980_ == 0)
{
lean_ctor_set(v___x_1979_, 4, v_l_1705_);
lean_ctor_set(v___x_1979_, 3, v_l_1705_);
lean_ctor_set(v___x_1979_, 2, v_v_1704_);
lean_ctor_set(v___x_1979_, 1, v_k_1703_);
lean_ctor_set(v___x_1979_, 0, v___x_1712_);
v___x_1983_ = v___x_1979_;
goto v_reusejp_1982_;
}
else
{
lean_object* v_reuseFailAlloc_1990_; 
v_reuseFailAlloc_1990_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1990_, 0, v___x_1712_);
lean_ctor_set(v_reuseFailAlloc_1990_, 1, v_k_1703_);
lean_ctor_set(v_reuseFailAlloc_1990_, 2, v_v_1704_);
lean_ctor_set(v_reuseFailAlloc_1990_, 3, v_l_1705_);
lean_ctor_set(v_reuseFailAlloc_1990_, 4, v_l_1705_);
v___x_1983_ = v_reuseFailAlloc_1990_;
goto v_reusejp_1982_;
}
v_reusejp_1982_:
{
lean_object* v___x_1985_; 
if (v_isShared_1857_ == 0)
{
lean_ctor_set(v___x_1856_, 4, v_l_1705_);
lean_ctor_set(v___x_1856_, 3, v_l_1705_);
lean_ctor_set(v___x_1856_, 2, v_v_1975_);
lean_ctor_set(v___x_1856_, 1, v_k_1974_);
lean_ctor_set(v___x_1856_, 0, v___x_1712_);
v___x_1985_ = v___x_1856_;
goto v_reusejp_1984_;
}
else
{
lean_object* v_reuseFailAlloc_1989_; 
v_reuseFailAlloc_1989_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1989_, 0, v___x_1712_);
lean_ctor_set(v_reuseFailAlloc_1989_, 1, v_k_1974_);
lean_ctor_set(v_reuseFailAlloc_1989_, 2, v_v_1975_);
lean_ctor_set(v_reuseFailAlloc_1989_, 3, v_l_1705_);
lean_ctor_set(v_reuseFailAlloc_1989_, 4, v_l_1705_);
v___x_1985_ = v_reuseFailAlloc_1989_;
goto v_reusejp_1984_;
}
v_reusejp_1984_:
{
lean_object* v___x_1987_; 
if (v_isShared_1973_ == 0)
{
lean_ctor_set(v___x_1972_, 4, v___x_1985_);
lean_ctor_set(v___x_1972_, 3, v___x_1983_);
lean_ctor_set(v___x_1972_, 2, v_v_1977_);
lean_ctor_set(v___x_1972_, 1, v_k_1976_);
lean_ctor_set(v___x_1972_, 0, v___x_1981_);
v___x_1987_ = v___x_1972_;
goto v_reusejp_1986_;
}
else
{
lean_object* v_reuseFailAlloc_1988_; 
v_reuseFailAlloc_1988_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1988_, 0, v___x_1981_);
lean_ctor_set(v_reuseFailAlloc_1988_, 1, v_k_1976_);
lean_ctor_set(v_reuseFailAlloc_1988_, 2, v_v_1977_);
lean_ctor_set(v_reuseFailAlloc_1988_, 3, v___x_1983_);
lean_ctor_set(v_reuseFailAlloc_1988_, 4, v___x_1985_);
v___x_1987_ = v_reuseFailAlloc_1988_;
goto v_reusejp_1986_;
}
v_reusejp_1986_:
{
return v___x_1987_;
}
}
}
}
}
}
else
{
lean_object* v_k_2001_; lean_object* v_v_2002_; lean_object* v___x_2003_; lean_object* v___x_2005_; 
v_k_2001_ = lean_ctor_get(v___x_1858_, 0);
lean_inc(v_k_2001_);
v_v_2002_ = lean_ctor_get(v___x_1858_, 1);
lean_inc(v_v_2002_);
lean_dec_ref(v___x_1858_);
v___x_2003_ = lean_unsigned_to_nat(2u);
if (v_isShared_1857_ == 0)
{
lean_ctor_set(v___x_1856_, 4, v_r_1706_);
lean_ctor_set(v___x_1856_, 3, v_l_1522_);
lean_ctor_set(v___x_1856_, 2, v_v_2002_);
lean_ctor_set(v___x_1856_, 1, v_k_2001_);
lean_ctor_set(v___x_1856_, 0, v___x_2003_);
v___x_2005_ = v___x_1856_;
goto v_reusejp_2004_;
}
else
{
lean_object* v_reuseFailAlloc_2006_; 
v_reuseFailAlloc_2006_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2006_, 0, v___x_2003_);
lean_ctor_set(v_reuseFailAlloc_2006_, 1, v_k_2001_);
lean_ctor_set(v_reuseFailAlloc_2006_, 2, v_v_2002_);
lean_ctor_set(v_reuseFailAlloc_2006_, 3, v_l_1522_);
lean_ctor_set(v_reuseFailAlloc_2006_, 4, v_r_1706_);
v___x_2005_ = v_reuseFailAlloc_2006_;
goto v_reusejp_2004_;
}
v_reusejp_2004_:
{
return v___x_2005_;
}
}
}
}
}
}
}
else
{
return v_l_1522_;
}
}
else
{
return v_r_1523_;
}
}
case 2:
{
lean_object* v_impl_2013_; lean_object* v___x_2014_; 
v_impl_2013_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg(v_k_1518_, v_r_1523_);
v___x_2014_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_2013_))
{
if (!lean_is_scalar(v_l_1522_))
{
lean_object* v_size_2015_; lean_object* v_size_2016_; lean_object* v_k_2017_; lean_object* v_v_2018_; lean_object* v_l_2019_; lean_object* v_r_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; uint8_t v___x_2023_; 
v_size_2015_ = lean_ctor_get(v_impl_2013_, 0);
v_size_2016_ = lean_ctor_get(v_l_1522_, 0);
v_k_2017_ = lean_ctor_get(v_l_1522_, 1);
v_v_2018_ = lean_ctor_get(v_l_1522_, 2);
v_l_2019_ = lean_ctor_get(v_l_1522_, 3);
v_r_2020_ = lean_ctor_get(v_l_1522_, 4);
lean_inc(v_r_2020_);
v___x_2021_ = lean_unsigned_to_nat(3u);
v___x_2022_ = lean_nat_mul(v___x_2021_, v_size_2015_);
v___x_2023_ = lean_nat_dec_lt(v___x_2022_, v_size_2016_);
lean_dec(v___x_2022_);
if (v___x_2023_ == 0)
{
lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2027_; 
lean_dec(v_r_2020_);
v___x_2024_ = lean_nat_add(v___x_2014_, v_size_2016_);
v___x_2025_ = lean_nat_add(v___x_2024_, v_size_2015_);
lean_dec(v___x_2024_);
if (v_isShared_1526_ == 0)
{
lean_ctor_set(v___x_1525_, 4, v_impl_2013_);
lean_ctor_set(v___x_1525_, 0, v___x_2025_);
v___x_2027_ = v___x_1525_;
goto v_reusejp_2026_;
}
else
{
lean_object* v_reuseFailAlloc_2028_; 
v_reuseFailAlloc_2028_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2028_, 0, v___x_2025_);
lean_ctor_set(v_reuseFailAlloc_2028_, 1, v_k_1520_);
lean_ctor_set(v_reuseFailAlloc_2028_, 2, v_v_1521_);
lean_ctor_set(v_reuseFailAlloc_2028_, 3, v_l_1522_);
lean_ctor_set(v_reuseFailAlloc_2028_, 4, v_impl_2013_);
v___x_2027_ = v_reuseFailAlloc_2028_;
goto v_reusejp_2026_;
}
v_reusejp_2026_:
{
return v___x_2027_;
}
}
else
{
lean_object* v___x_2030_; uint8_t v_isShared_2031_; uint8_t v_isSharedCheck_2094_; 
lean_inc(v_l_2019_);
lean_inc(v_v_2018_);
lean_inc(v_k_2017_);
lean_inc(v_size_2016_);
v_isSharedCheck_2094_ = !lean_is_exclusive(v_l_1522_);
if (v_isSharedCheck_2094_ == 0)
{
lean_object* v_unused_2095_; lean_object* v_unused_2096_; lean_object* v_unused_2097_; lean_object* v_unused_2098_; lean_object* v_unused_2099_; 
v_unused_2095_ = lean_ctor_get(v_l_1522_, 4);
lean_dec(v_unused_2095_);
v_unused_2096_ = lean_ctor_get(v_l_1522_, 3);
lean_dec(v_unused_2096_);
v_unused_2097_ = lean_ctor_get(v_l_1522_, 2);
lean_dec(v_unused_2097_);
v_unused_2098_ = lean_ctor_get(v_l_1522_, 1);
lean_dec(v_unused_2098_);
v_unused_2099_ = lean_ctor_get(v_l_1522_, 0);
lean_dec(v_unused_2099_);
v___x_2030_ = v_l_1522_;
v_isShared_2031_ = v_isSharedCheck_2094_;
goto v_resetjp_2029_;
}
else
{
lean_dec(v_l_1522_);
v___x_2030_ = lean_box(0);
v_isShared_2031_ = v_isSharedCheck_2094_;
goto v_resetjp_2029_;
}
v_resetjp_2029_:
{
lean_object* v_size_2032_; lean_object* v_size_2033_; lean_object* v_k_2034_; lean_object* v_v_2035_; lean_object* v_l_2036_; lean_object* v_r_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; uint8_t v___x_2040_; 
v_size_2032_ = lean_ctor_get(v_l_2019_, 0);
v_size_2033_ = lean_ctor_get(v_r_2020_, 0);
v_k_2034_ = lean_ctor_get(v_r_2020_, 1);
v_v_2035_ = lean_ctor_get(v_r_2020_, 2);
v_l_2036_ = lean_ctor_get(v_r_2020_, 3);
v_r_2037_ = lean_ctor_get(v_r_2020_, 4);
v___x_2038_ = lean_unsigned_to_nat(2u);
v___x_2039_ = lean_nat_mul(v___x_2038_, v_size_2032_);
v___x_2040_ = lean_nat_dec_lt(v_size_2033_, v___x_2039_);
lean_dec(v___x_2039_);
if (v___x_2040_ == 0)
{
lean_object* v___x_2042_; uint8_t v_isShared_2043_; uint8_t v_isSharedCheck_2069_; 
lean_inc(v_r_2037_);
lean_inc(v_l_2036_);
lean_inc(v_v_2035_);
lean_inc(v_k_2034_);
v_isSharedCheck_2069_ = !lean_is_exclusive(v_r_2020_);
if (v_isSharedCheck_2069_ == 0)
{
lean_object* v_unused_2070_; lean_object* v_unused_2071_; lean_object* v_unused_2072_; lean_object* v_unused_2073_; lean_object* v_unused_2074_; 
v_unused_2070_ = lean_ctor_get(v_r_2020_, 4);
lean_dec(v_unused_2070_);
v_unused_2071_ = lean_ctor_get(v_r_2020_, 3);
lean_dec(v_unused_2071_);
v_unused_2072_ = lean_ctor_get(v_r_2020_, 2);
lean_dec(v_unused_2072_);
v_unused_2073_ = lean_ctor_get(v_r_2020_, 1);
lean_dec(v_unused_2073_);
v_unused_2074_ = lean_ctor_get(v_r_2020_, 0);
lean_dec(v_unused_2074_);
v___x_2042_ = v_r_2020_;
v_isShared_2043_ = v_isSharedCheck_2069_;
goto v_resetjp_2041_;
}
else
{
lean_dec(v_r_2020_);
v___x_2042_ = lean_box(0);
v_isShared_2043_ = v_isSharedCheck_2069_;
goto v_resetjp_2041_;
}
v_resetjp_2041_:
{
lean_object* v___x_2044_; lean_object* v___x_2045_; lean_object* v___y_2047_; lean_object* v___y_2048_; lean_object* v___y_2049_; lean_object* v___x_2057_; lean_object* v___y_2059_; 
v___x_2044_ = lean_nat_add(v___x_2014_, v_size_2016_);
lean_dec(v_size_2016_);
v___x_2045_ = lean_nat_add(v___x_2044_, v_size_2015_);
lean_dec(v___x_2044_);
v___x_2057_ = lean_nat_add(v___x_2014_, v_size_2032_);
if (!lean_is_scalar(v_l_2036_))
{
lean_object* v_size_2067_; 
v_size_2067_ = lean_ctor_get(v_l_2036_, 0);
lean_inc(v_size_2067_);
v___y_2059_ = v_size_2067_;
goto v___jp_2058_;
}
else
{
lean_object* v___x_2068_; 
v___x_2068_ = lean_unsigned_to_nat(0u);
v___y_2059_ = v___x_2068_;
goto v___jp_2058_;
}
v___jp_2046_:
{
lean_object* v___x_2050_; lean_object* v___x_2052_; 
v___x_2050_ = lean_nat_add(v___y_2048_, v___y_2049_);
lean_dec(v___y_2049_);
lean_dec(v___y_2048_);
if (v_isShared_2043_ == 0)
{
lean_ctor_set(v___x_2042_, 4, v_impl_2013_);
lean_ctor_set(v___x_2042_, 3, v_r_2037_);
lean_ctor_set(v___x_2042_, 2, v_v_1521_);
lean_ctor_set(v___x_2042_, 1, v_k_1520_);
lean_ctor_set(v___x_2042_, 0, v___x_2050_);
v___x_2052_ = v___x_2042_;
goto v_reusejp_2051_;
}
else
{
lean_object* v_reuseFailAlloc_2056_; 
v_reuseFailAlloc_2056_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2056_, 0, v___x_2050_);
lean_ctor_set(v_reuseFailAlloc_2056_, 1, v_k_1520_);
lean_ctor_set(v_reuseFailAlloc_2056_, 2, v_v_1521_);
lean_ctor_set(v_reuseFailAlloc_2056_, 3, v_r_2037_);
lean_ctor_set(v_reuseFailAlloc_2056_, 4, v_impl_2013_);
v___x_2052_ = v_reuseFailAlloc_2056_;
goto v_reusejp_2051_;
}
v_reusejp_2051_:
{
lean_object* v___x_2054_; 
if (v_isShared_2031_ == 0)
{
lean_ctor_set(v___x_2030_, 4, v___x_2052_);
lean_ctor_set(v___x_2030_, 3, v___y_2047_);
lean_ctor_set(v___x_2030_, 2, v_v_2035_);
lean_ctor_set(v___x_2030_, 1, v_k_2034_);
lean_ctor_set(v___x_2030_, 0, v___x_2045_);
v___x_2054_ = v___x_2030_;
goto v_reusejp_2053_;
}
else
{
lean_object* v_reuseFailAlloc_2055_; 
v_reuseFailAlloc_2055_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2055_, 0, v___x_2045_);
lean_ctor_set(v_reuseFailAlloc_2055_, 1, v_k_2034_);
lean_ctor_set(v_reuseFailAlloc_2055_, 2, v_v_2035_);
lean_ctor_set(v_reuseFailAlloc_2055_, 3, v___y_2047_);
lean_ctor_set(v_reuseFailAlloc_2055_, 4, v___x_2052_);
v___x_2054_ = v_reuseFailAlloc_2055_;
goto v_reusejp_2053_;
}
v_reusejp_2053_:
{
return v___x_2054_;
}
}
}
v___jp_2058_:
{
lean_object* v___x_2060_; lean_object* v___x_2062_; 
v___x_2060_ = lean_nat_add(v___x_2057_, v___y_2059_);
lean_dec(v___y_2059_);
lean_dec(v___x_2057_);
if (v_isShared_1526_ == 0)
{
lean_ctor_set(v___x_1525_, 4, v_l_2036_);
lean_ctor_set(v___x_1525_, 3, v_l_2019_);
lean_ctor_set(v___x_1525_, 2, v_v_2018_);
lean_ctor_set(v___x_1525_, 1, v_k_2017_);
lean_ctor_set(v___x_1525_, 0, v___x_2060_);
v___x_2062_ = v___x_1525_;
goto v_reusejp_2061_;
}
else
{
lean_object* v_reuseFailAlloc_2066_; 
v_reuseFailAlloc_2066_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2066_, 0, v___x_2060_);
lean_ctor_set(v_reuseFailAlloc_2066_, 1, v_k_2017_);
lean_ctor_set(v_reuseFailAlloc_2066_, 2, v_v_2018_);
lean_ctor_set(v_reuseFailAlloc_2066_, 3, v_l_2019_);
lean_ctor_set(v_reuseFailAlloc_2066_, 4, v_l_2036_);
v___x_2062_ = v_reuseFailAlloc_2066_;
goto v_reusejp_2061_;
}
v_reusejp_2061_:
{
lean_object* v___x_2063_; 
v___x_2063_ = lean_nat_add(v___x_2014_, v_size_2015_);
if (!lean_is_scalar(v_r_2037_))
{
lean_object* v_size_2064_; 
v_size_2064_ = lean_ctor_get(v_r_2037_, 0);
lean_inc(v_size_2064_);
v___y_2047_ = v___x_2062_;
v___y_2048_ = v___x_2063_;
v___y_2049_ = v_size_2064_;
goto v___jp_2046_;
}
else
{
lean_object* v___x_2065_; 
v___x_2065_ = lean_unsigned_to_nat(0u);
v___y_2047_ = v___x_2062_;
v___y_2048_ = v___x_2063_;
v___y_2049_ = v___x_2065_;
goto v___jp_2046_;
}
}
}
}
}
else
{
lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; lean_object* v___x_2080_; 
lean_del_object(v___x_1525_);
v___x_2075_ = lean_nat_add(v___x_2014_, v_size_2016_);
lean_dec(v_size_2016_);
v___x_2076_ = lean_nat_add(v___x_2075_, v_size_2015_);
lean_dec(v___x_2075_);
v___x_2077_ = lean_nat_add(v___x_2014_, v_size_2015_);
v___x_2078_ = lean_nat_add(v___x_2077_, v_size_2033_);
lean_dec(v___x_2077_);
lean_inc_ref(v_impl_2013_);
if (v_isShared_2031_ == 0)
{
lean_ctor_set(v___x_2030_, 4, v_impl_2013_);
lean_ctor_set(v___x_2030_, 3, v_r_2020_);
lean_ctor_set(v___x_2030_, 2, v_v_1521_);
lean_ctor_set(v___x_2030_, 1, v_k_1520_);
lean_ctor_set(v___x_2030_, 0, v___x_2078_);
v___x_2080_ = v___x_2030_;
goto v_reusejp_2079_;
}
else
{
lean_object* v_reuseFailAlloc_2093_; 
v_reuseFailAlloc_2093_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2093_, 0, v___x_2078_);
lean_ctor_set(v_reuseFailAlloc_2093_, 1, v_k_1520_);
lean_ctor_set(v_reuseFailAlloc_2093_, 2, v_v_1521_);
lean_ctor_set(v_reuseFailAlloc_2093_, 3, v_r_2020_);
lean_ctor_set(v_reuseFailAlloc_2093_, 4, v_impl_2013_);
v___x_2080_ = v_reuseFailAlloc_2093_;
goto v_reusejp_2079_;
}
v_reusejp_2079_:
{
lean_object* v___x_2082_; uint8_t v_isShared_2083_; uint8_t v_isSharedCheck_2087_; 
v_isSharedCheck_2087_ = !lean_is_exclusive(v_impl_2013_);
if (v_isSharedCheck_2087_ == 0)
{
lean_object* v_unused_2088_; lean_object* v_unused_2089_; lean_object* v_unused_2090_; lean_object* v_unused_2091_; lean_object* v_unused_2092_; 
v_unused_2088_ = lean_ctor_get(v_impl_2013_, 4);
lean_dec(v_unused_2088_);
v_unused_2089_ = lean_ctor_get(v_impl_2013_, 3);
lean_dec(v_unused_2089_);
v_unused_2090_ = lean_ctor_get(v_impl_2013_, 2);
lean_dec(v_unused_2090_);
v_unused_2091_ = lean_ctor_get(v_impl_2013_, 1);
lean_dec(v_unused_2091_);
v_unused_2092_ = lean_ctor_get(v_impl_2013_, 0);
lean_dec(v_unused_2092_);
v___x_2082_ = v_impl_2013_;
v_isShared_2083_ = v_isSharedCheck_2087_;
goto v_resetjp_2081_;
}
else
{
lean_dec(v_impl_2013_);
v___x_2082_ = lean_box(0);
v_isShared_2083_ = v_isSharedCheck_2087_;
goto v_resetjp_2081_;
}
v_resetjp_2081_:
{
lean_object* v___x_2085_; 
if (v_isShared_2083_ == 0)
{
lean_ctor_set(v___x_2082_, 4, v___x_2080_);
lean_ctor_set(v___x_2082_, 3, v_l_2019_);
lean_ctor_set(v___x_2082_, 2, v_v_2018_);
lean_ctor_set(v___x_2082_, 1, v_k_2017_);
lean_ctor_set(v___x_2082_, 0, v___x_2076_);
v___x_2085_ = v___x_2082_;
goto v_reusejp_2084_;
}
else
{
lean_object* v_reuseFailAlloc_2086_; 
v_reuseFailAlloc_2086_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2086_, 0, v___x_2076_);
lean_ctor_set(v_reuseFailAlloc_2086_, 1, v_k_2017_);
lean_ctor_set(v_reuseFailAlloc_2086_, 2, v_v_2018_);
lean_ctor_set(v_reuseFailAlloc_2086_, 3, v_l_2019_);
lean_ctor_set(v_reuseFailAlloc_2086_, 4, v___x_2080_);
v___x_2085_ = v_reuseFailAlloc_2086_;
goto v_reusejp_2084_;
}
v_reusejp_2084_:
{
return v___x_2085_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_2100_; lean_object* v___x_2101_; lean_object* v___x_2103_; 
v_size_2100_ = lean_ctor_get(v_impl_2013_, 0);
v___x_2101_ = lean_nat_add(v___x_2014_, v_size_2100_);
if (v_isShared_1526_ == 0)
{
lean_ctor_set(v___x_1525_, 4, v_impl_2013_);
lean_ctor_set(v___x_1525_, 0, v___x_2101_);
v___x_2103_ = v___x_1525_;
goto v_reusejp_2102_;
}
else
{
lean_object* v_reuseFailAlloc_2104_; 
v_reuseFailAlloc_2104_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2104_, 0, v___x_2101_);
lean_ctor_set(v_reuseFailAlloc_2104_, 1, v_k_1520_);
lean_ctor_set(v_reuseFailAlloc_2104_, 2, v_v_1521_);
lean_ctor_set(v_reuseFailAlloc_2104_, 3, v_l_1522_);
lean_ctor_set(v_reuseFailAlloc_2104_, 4, v_impl_2013_);
v___x_2103_ = v_reuseFailAlloc_2104_;
goto v_reusejp_2102_;
}
v_reusejp_2102_:
{
return v___x_2103_;
}
}
}
else
{
if (!lean_is_scalar(v_l_1522_))
{
lean_object* v_l_2105_; 
v_l_2105_ = lean_ctor_get(v_l_1522_, 3);
if (!lean_is_scalar(v_l_2105_))
{
lean_object* v_r_2106_; 
lean_inc_ref(v_l_2105_);
v_r_2106_ = lean_ctor_get(v_l_1522_, 4);
lean_inc(v_r_2106_);
if (!lean_is_scalar(v_r_2106_))
{
lean_object* v_size_2107_; lean_object* v_k_2108_; lean_object* v_v_2109_; lean_object* v___x_2111_; uint8_t v_isShared_2112_; uint8_t v_isSharedCheck_2122_; 
v_size_2107_ = lean_ctor_get(v_l_1522_, 0);
v_k_2108_ = lean_ctor_get(v_l_1522_, 1);
v_v_2109_ = lean_ctor_get(v_l_1522_, 2);
v_isSharedCheck_2122_ = !lean_is_exclusive(v_l_1522_);
if (v_isSharedCheck_2122_ == 0)
{
lean_object* v_unused_2123_; lean_object* v_unused_2124_; 
v_unused_2123_ = lean_ctor_get(v_l_1522_, 4);
lean_dec(v_unused_2123_);
v_unused_2124_ = lean_ctor_get(v_l_1522_, 3);
lean_dec(v_unused_2124_);
v___x_2111_ = v_l_1522_;
v_isShared_2112_ = v_isSharedCheck_2122_;
goto v_resetjp_2110_;
}
else
{
lean_inc(v_v_2109_);
lean_inc(v_k_2108_);
lean_inc(v_size_2107_);
lean_dec(v_l_1522_);
v___x_2111_ = lean_box(0);
v_isShared_2112_ = v_isSharedCheck_2122_;
goto v_resetjp_2110_;
}
v_resetjp_2110_:
{
lean_object* v_size_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2117_; 
v_size_2113_ = lean_ctor_get(v_r_2106_, 0);
v___x_2114_ = lean_nat_add(v___x_2014_, v_size_2107_);
lean_dec(v_size_2107_);
v___x_2115_ = lean_nat_add(v___x_2014_, v_size_2113_);
if (v_isShared_2112_ == 0)
{
lean_ctor_set(v___x_2111_, 4, v_impl_2013_);
lean_ctor_set(v___x_2111_, 3, v_r_2106_);
lean_ctor_set(v___x_2111_, 2, v_v_1521_);
lean_ctor_set(v___x_2111_, 1, v_k_1520_);
lean_ctor_set(v___x_2111_, 0, v___x_2115_);
v___x_2117_ = v___x_2111_;
goto v_reusejp_2116_;
}
else
{
lean_object* v_reuseFailAlloc_2121_; 
v_reuseFailAlloc_2121_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2121_, 0, v___x_2115_);
lean_ctor_set(v_reuseFailAlloc_2121_, 1, v_k_1520_);
lean_ctor_set(v_reuseFailAlloc_2121_, 2, v_v_1521_);
lean_ctor_set(v_reuseFailAlloc_2121_, 3, v_r_2106_);
lean_ctor_set(v_reuseFailAlloc_2121_, 4, v_impl_2013_);
v___x_2117_ = v_reuseFailAlloc_2121_;
goto v_reusejp_2116_;
}
v_reusejp_2116_:
{
lean_object* v___x_2119_; 
if (v_isShared_1526_ == 0)
{
lean_ctor_set(v___x_1525_, 4, v___x_2117_);
lean_ctor_set(v___x_1525_, 3, v_l_2105_);
lean_ctor_set(v___x_1525_, 2, v_v_2109_);
lean_ctor_set(v___x_1525_, 1, v_k_2108_);
lean_ctor_set(v___x_1525_, 0, v___x_2114_);
v___x_2119_ = v___x_1525_;
goto v_reusejp_2118_;
}
else
{
lean_object* v_reuseFailAlloc_2120_; 
v_reuseFailAlloc_2120_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2120_, 0, v___x_2114_);
lean_ctor_set(v_reuseFailAlloc_2120_, 1, v_k_2108_);
lean_ctor_set(v_reuseFailAlloc_2120_, 2, v_v_2109_);
lean_ctor_set(v_reuseFailAlloc_2120_, 3, v_l_2105_);
lean_ctor_set(v_reuseFailAlloc_2120_, 4, v___x_2117_);
v___x_2119_ = v_reuseFailAlloc_2120_;
goto v_reusejp_2118_;
}
v_reusejp_2118_:
{
return v___x_2119_;
}
}
}
}
else
{
lean_object* v_k_2125_; lean_object* v_v_2126_; lean_object* v___x_2128_; uint8_t v_isShared_2129_; uint8_t v_isSharedCheck_2137_; 
v_k_2125_ = lean_ctor_get(v_l_1522_, 1);
v_v_2126_ = lean_ctor_get(v_l_1522_, 2);
v_isSharedCheck_2137_ = !lean_is_exclusive(v_l_1522_);
if (v_isSharedCheck_2137_ == 0)
{
lean_object* v_unused_2138_; lean_object* v_unused_2139_; lean_object* v_unused_2140_; 
v_unused_2138_ = lean_ctor_get(v_l_1522_, 4);
lean_dec(v_unused_2138_);
v_unused_2139_ = lean_ctor_get(v_l_1522_, 3);
lean_dec(v_unused_2139_);
v_unused_2140_ = lean_ctor_get(v_l_1522_, 0);
lean_dec(v_unused_2140_);
v___x_2128_ = v_l_1522_;
v_isShared_2129_ = v_isSharedCheck_2137_;
goto v_resetjp_2127_;
}
else
{
lean_inc(v_v_2126_);
lean_inc(v_k_2125_);
lean_dec(v_l_1522_);
v___x_2128_ = lean_box(0);
v_isShared_2129_ = v_isSharedCheck_2137_;
goto v_resetjp_2127_;
}
v_resetjp_2127_:
{
lean_object* v___x_2130_; lean_object* v___x_2132_; 
v___x_2130_ = lean_unsigned_to_nat(3u);
if (v_isShared_2129_ == 0)
{
lean_ctor_set(v___x_2128_, 3, v_r_2106_);
lean_ctor_set(v___x_2128_, 2, v_v_1521_);
lean_ctor_set(v___x_2128_, 1, v_k_1520_);
lean_ctor_set(v___x_2128_, 0, v___x_2014_);
v___x_2132_ = v___x_2128_;
goto v_reusejp_2131_;
}
else
{
lean_object* v_reuseFailAlloc_2136_; 
v_reuseFailAlloc_2136_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2136_, 0, v___x_2014_);
lean_ctor_set(v_reuseFailAlloc_2136_, 1, v_k_1520_);
lean_ctor_set(v_reuseFailAlloc_2136_, 2, v_v_1521_);
lean_ctor_set(v_reuseFailAlloc_2136_, 3, v_r_2106_);
lean_ctor_set(v_reuseFailAlloc_2136_, 4, v_r_2106_);
v___x_2132_ = v_reuseFailAlloc_2136_;
goto v_reusejp_2131_;
}
v_reusejp_2131_:
{
lean_object* v___x_2134_; 
if (v_isShared_1526_ == 0)
{
lean_ctor_set(v___x_1525_, 4, v___x_2132_);
lean_ctor_set(v___x_1525_, 3, v_l_2105_);
lean_ctor_set(v___x_1525_, 2, v_v_2126_);
lean_ctor_set(v___x_1525_, 1, v_k_2125_);
lean_ctor_set(v___x_1525_, 0, v___x_2130_);
v___x_2134_ = v___x_1525_;
goto v_reusejp_2133_;
}
else
{
lean_object* v_reuseFailAlloc_2135_; 
v_reuseFailAlloc_2135_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2135_, 0, v___x_2130_);
lean_ctor_set(v_reuseFailAlloc_2135_, 1, v_k_2125_);
lean_ctor_set(v_reuseFailAlloc_2135_, 2, v_v_2126_);
lean_ctor_set(v_reuseFailAlloc_2135_, 3, v_l_2105_);
lean_ctor_set(v_reuseFailAlloc_2135_, 4, v___x_2132_);
v___x_2134_ = v_reuseFailAlloc_2135_;
goto v_reusejp_2133_;
}
v_reusejp_2133_:
{
return v___x_2134_;
}
}
}
}
}
else
{
lean_object* v_r_2141_; 
v_r_2141_ = lean_ctor_get(v_l_1522_, 4);
lean_inc(v_r_2141_);
if (!lean_is_scalar(v_r_2141_))
{
lean_object* v_k_2142_; lean_object* v_v_2143_; lean_object* v___x_2145_; uint8_t v_isShared_2146_; uint8_t v_isSharedCheck_2166_; 
lean_inc(v_l_2105_);
v_k_2142_ = lean_ctor_get(v_l_1522_, 1);
v_v_2143_ = lean_ctor_get(v_l_1522_, 2);
v_isSharedCheck_2166_ = !lean_is_exclusive(v_l_1522_);
if (v_isSharedCheck_2166_ == 0)
{
lean_object* v_unused_2167_; lean_object* v_unused_2168_; lean_object* v_unused_2169_; 
v_unused_2167_ = lean_ctor_get(v_l_1522_, 4);
lean_dec(v_unused_2167_);
v_unused_2168_ = lean_ctor_get(v_l_1522_, 3);
lean_dec(v_unused_2168_);
v_unused_2169_ = lean_ctor_get(v_l_1522_, 0);
lean_dec(v_unused_2169_);
v___x_2145_ = v_l_1522_;
v_isShared_2146_ = v_isSharedCheck_2166_;
goto v_resetjp_2144_;
}
else
{
lean_inc(v_v_2143_);
lean_inc(v_k_2142_);
lean_dec(v_l_1522_);
v___x_2145_ = lean_box(0);
v_isShared_2146_ = v_isSharedCheck_2166_;
goto v_resetjp_2144_;
}
v_resetjp_2144_:
{
lean_object* v_k_2147_; lean_object* v_v_2148_; lean_object* v___x_2150_; uint8_t v_isShared_2151_; uint8_t v_isSharedCheck_2162_; 
v_k_2147_ = lean_ctor_get(v_r_2141_, 1);
v_v_2148_ = lean_ctor_get(v_r_2141_, 2);
v_isSharedCheck_2162_ = !lean_is_exclusive(v_r_2141_);
if (v_isSharedCheck_2162_ == 0)
{
lean_object* v_unused_2163_; lean_object* v_unused_2164_; lean_object* v_unused_2165_; 
v_unused_2163_ = lean_ctor_get(v_r_2141_, 4);
lean_dec(v_unused_2163_);
v_unused_2164_ = lean_ctor_get(v_r_2141_, 3);
lean_dec(v_unused_2164_);
v_unused_2165_ = lean_ctor_get(v_r_2141_, 0);
lean_dec(v_unused_2165_);
v___x_2150_ = v_r_2141_;
v_isShared_2151_ = v_isSharedCheck_2162_;
goto v_resetjp_2149_;
}
else
{
lean_inc(v_v_2148_);
lean_inc(v_k_2147_);
lean_dec(v_r_2141_);
v___x_2150_ = lean_box(0);
v_isShared_2151_ = v_isSharedCheck_2162_;
goto v_resetjp_2149_;
}
v_resetjp_2149_:
{
lean_object* v___x_2152_; lean_object* v___x_2154_; 
v___x_2152_ = lean_unsigned_to_nat(3u);
if (v_isShared_2151_ == 0)
{
lean_ctor_set(v___x_2150_, 4, v_l_2105_);
lean_ctor_set(v___x_2150_, 3, v_l_2105_);
lean_ctor_set(v___x_2150_, 2, v_v_2143_);
lean_ctor_set(v___x_2150_, 1, v_k_2142_);
lean_ctor_set(v___x_2150_, 0, v___x_2014_);
v___x_2154_ = v___x_2150_;
goto v_reusejp_2153_;
}
else
{
lean_object* v_reuseFailAlloc_2161_; 
v_reuseFailAlloc_2161_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2161_, 0, v___x_2014_);
lean_ctor_set(v_reuseFailAlloc_2161_, 1, v_k_2142_);
lean_ctor_set(v_reuseFailAlloc_2161_, 2, v_v_2143_);
lean_ctor_set(v_reuseFailAlloc_2161_, 3, v_l_2105_);
lean_ctor_set(v_reuseFailAlloc_2161_, 4, v_l_2105_);
v___x_2154_ = v_reuseFailAlloc_2161_;
goto v_reusejp_2153_;
}
v_reusejp_2153_:
{
lean_object* v___x_2156_; 
if (v_isShared_2146_ == 0)
{
lean_ctor_set(v___x_2145_, 4, v_l_2105_);
lean_ctor_set(v___x_2145_, 2, v_v_1521_);
lean_ctor_set(v___x_2145_, 1, v_k_1520_);
lean_ctor_set(v___x_2145_, 0, v___x_2014_);
v___x_2156_ = v___x_2145_;
goto v_reusejp_2155_;
}
else
{
lean_object* v_reuseFailAlloc_2160_; 
v_reuseFailAlloc_2160_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2160_, 0, v___x_2014_);
lean_ctor_set(v_reuseFailAlloc_2160_, 1, v_k_1520_);
lean_ctor_set(v_reuseFailAlloc_2160_, 2, v_v_1521_);
lean_ctor_set(v_reuseFailAlloc_2160_, 3, v_l_2105_);
lean_ctor_set(v_reuseFailAlloc_2160_, 4, v_l_2105_);
v___x_2156_ = v_reuseFailAlloc_2160_;
goto v_reusejp_2155_;
}
v_reusejp_2155_:
{
lean_object* v___x_2158_; 
if (v_isShared_1526_ == 0)
{
lean_ctor_set(v___x_1525_, 4, v___x_2156_);
lean_ctor_set(v___x_1525_, 3, v___x_2154_);
lean_ctor_set(v___x_1525_, 2, v_v_2148_);
lean_ctor_set(v___x_1525_, 1, v_k_2147_);
lean_ctor_set(v___x_1525_, 0, v___x_2152_);
v___x_2158_ = v___x_1525_;
goto v_reusejp_2157_;
}
else
{
lean_object* v_reuseFailAlloc_2159_; 
v_reuseFailAlloc_2159_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2159_, 0, v___x_2152_);
lean_ctor_set(v_reuseFailAlloc_2159_, 1, v_k_2147_);
lean_ctor_set(v_reuseFailAlloc_2159_, 2, v_v_2148_);
lean_ctor_set(v_reuseFailAlloc_2159_, 3, v___x_2154_);
lean_ctor_set(v_reuseFailAlloc_2159_, 4, v___x_2156_);
v___x_2158_ = v_reuseFailAlloc_2159_;
goto v_reusejp_2157_;
}
v_reusejp_2157_:
{
return v___x_2158_;
}
}
}
}
}
}
else
{
lean_object* v___x_2170_; lean_object* v___x_2172_; 
v___x_2170_ = lean_unsigned_to_nat(2u);
if (v_isShared_1526_ == 0)
{
lean_ctor_set(v___x_1525_, 4, v_r_2141_);
lean_ctor_set(v___x_1525_, 0, v___x_2170_);
v___x_2172_ = v___x_1525_;
goto v_reusejp_2171_;
}
else
{
lean_object* v_reuseFailAlloc_2173_; 
v_reuseFailAlloc_2173_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2173_, 0, v___x_2170_);
lean_ctor_set(v_reuseFailAlloc_2173_, 1, v_k_1520_);
lean_ctor_set(v_reuseFailAlloc_2173_, 2, v_v_1521_);
lean_ctor_set(v_reuseFailAlloc_2173_, 3, v_l_1522_);
lean_ctor_set(v_reuseFailAlloc_2173_, 4, v_r_2141_);
v___x_2172_ = v_reuseFailAlloc_2173_;
goto v_reusejp_2171_;
}
v_reusejp_2171_:
{
return v___x_2172_;
}
}
}
}
else
{
lean_object* v___x_2175_; 
if (v_isShared_1526_ == 0)
{
lean_ctor_set(v___x_1525_, 4, v_l_1522_);
lean_ctor_set(v___x_1525_, 0, v___x_2014_);
v___x_2175_ = v___x_1525_;
goto v_reusejp_2174_;
}
else
{
lean_object* v_reuseFailAlloc_2176_; 
v_reuseFailAlloc_2176_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2176_, 0, v___x_2014_);
lean_ctor_set(v_reuseFailAlloc_2176_, 1, v_k_1520_);
lean_ctor_set(v_reuseFailAlloc_2176_, 2, v_v_1521_);
lean_ctor_set(v_reuseFailAlloc_2176_, 3, v_l_1522_);
lean_ctor_set(v_reuseFailAlloc_2176_, 4, v_l_1522_);
v___x_2175_ = v_reuseFailAlloc_2176_;
goto v_reusejp_2174_;
}
v_reusejp_2174_:
{
return v___x_2175_;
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
return v_t_1519_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg___boxed(lean_object* v_k_2179_, lean_object* v_t_2180_){
_start:
{
lean_object* v_res_2181_; 
v_res_2181_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg(v_k_2179_, v_t_2180_);
lean_dec_ref(v_k_2179_);
return v_res_2181_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg___lam__0(lean_object* v_val_2182_, lean_object* v_s_2183_){
_start:
{
lean_object* v_toRingState_2184_; lean_object* v_denoteEntries_2185_; lean_object* v_nextId_2186_; lean_object* v_steps_2187_; lean_object* v_queue_2188_; lean_object* v_basis_2189_; lean_object* v_diseqs_2190_; uint8_t v_recheck_2191_; lean_object* v_invSet_2192_; lean_object* v_powIdentityVarCount_2193_; lean_object* v_numEq0_x3f_2194_; uint8_t v_numEq0Updated_2195_; lean_object* v___x_2197_; uint8_t v_isShared_2198_; uint8_t v_isSharedCheck_2203_; 
v_toRingState_2184_ = lean_ctor_get(v_s_2183_, 0);
v_denoteEntries_2185_ = lean_ctor_get(v_s_2183_, 1);
v_nextId_2186_ = lean_ctor_get(v_s_2183_, 2);
v_steps_2187_ = lean_ctor_get(v_s_2183_, 3);
v_queue_2188_ = lean_ctor_get(v_s_2183_, 4);
v_basis_2189_ = lean_ctor_get(v_s_2183_, 5);
v_diseqs_2190_ = lean_ctor_get(v_s_2183_, 6);
v_recheck_2191_ = lean_ctor_get_uint8(v_s_2183_, sizeof(void*)*10);
v_invSet_2192_ = lean_ctor_get(v_s_2183_, 7);
v_powIdentityVarCount_2193_ = lean_ctor_get(v_s_2183_, 8);
v_numEq0_x3f_2194_ = lean_ctor_get(v_s_2183_, 9);
v_numEq0Updated_2195_ = lean_ctor_get_uint8(v_s_2183_, sizeof(void*)*10 + 1);
v_isSharedCheck_2203_ = !lean_is_exclusive(v_s_2183_);
if (v_isSharedCheck_2203_ == 0)
{
v___x_2197_ = v_s_2183_;
v_isShared_2198_ = v_isSharedCheck_2203_;
goto v_resetjp_2196_;
}
else
{
lean_inc(v_numEq0_x3f_2194_);
lean_inc(v_powIdentityVarCount_2193_);
lean_inc(v_invSet_2192_);
lean_inc(v_diseqs_2190_);
lean_inc(v_basis_2189_);
lean_inc(v_queue_2188_);
lean_inc(v_steps_2187_);
lean_inc(v_nextId_2186_);
lean_inc(v_denoteEntries_2185_);
lean_inc(v_toRingState_2184_);
lean_dec(v_s_2183_);
v___x_2197_ = lean_box(0);
v_isShared_2198_ = v_isSharedCheck_2203_;
goto v_resetjp_2196_;
}
v_resetjp_2196_:
{
lean_object* v___x_2199_; lean_object* v___x_2201_; 
v___x_2199_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg(v_val_2182_, v_queue_2188_);
if (v_isShared_2198_ == 0)
{
lean_ctor_set(v___x_2197_, 4, v___x_2199_);
v___x_2201_ = v___x_2197_;
goto v_reusejp_2200_;
}
else
{
lean_object* v_reuseFailAlloc_2202_; 
v_reuseFailAlloc_2202_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v_reuseFailAlloc_2202_, 0, v_toRingState_2184_);
lean_ctor_set(v_reuseFailAlloc_2202_, 1, v_denoteEntries_2185_);
lean_ctor_set(v_reuseFailAlloc_2202_, 2, v_nextId_2186_);
lean_ctor_set(v_reuseFailAlloc_2202_, 3, v_steps_2187_);
lean_ctor_set(v_reuseFailAlloc_2202_, 4, v___x_2199_);
lean_ctor_set(v_reuseFailAlloc_2202_, 5, v_basis_2189_);
lean_ctor_set(v_reuseFailAlloc_2202_, 6, v_diseqs_2190_);
lean_ctor_set(v_reuseFailAlloc_2202_, 7, v_invSet_2192_);
lean_ctor_set(v_reuseFailAlloc_2202_, 8, v_powIdentityVarCount_2193_);
lean_ctor_set(v_reuseFailAlloc_2202_, 9, v_numEq0_x3f_2194_);
lean_ctor_set_uint8(v_reuseFailAlloc_2202_, sizeof(void*)*10, v_recheck_2191_);
lean_ctor_set_uint8(v_reuseFailAlloc_2202_, sizeof(void*)*10 + 1, v_numEq0Updated_2195_);
v___x_2201_ = v_reuseFailAlloc_2202_;
goto v_reusejp_2200_;
}
v_reusejp_2200_:
{
return v___x_2201_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg___lam__0___boxed(lean_object* v_val_2204_, lean_object* v_s_2205_){
_start:
{
lean_object* v_res_2206_; 
v_res_2206_ = l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg___lam__0(v_val_2204_, v_s_2205_);
lean_dec_ref(v_val_2204_);
return v_res_2206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg(lean_object* v_a_2207_, lean_object* v_a_2208_, lean_object* v_a_2209_){
_start:
{
lean_object* v___x_2211_; 
v___x_2211_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v_a_2207_, v_a_2208_, v_a_2209_);
if (lean_ptr_tag(v___x_2211_) == 0)
{
lean_object* v_a_2212_; lean_object* v___x_2214_; uint8_t v_isShared_2215_; uint8_t v_isSharedCheck_2251_; 
v_a_2212_ = lean_ctor_get(v___x_2211_, 0);
v_isSharedCheck_2251_ = !lean_is_exclusive(v___x_2211_);
if (v_isSharedCheck_2251_ == 0)
{
v___x_2214_ = v___x_2211_;
v_isShared_2215_ = v_isSharedCheck_2251_;
goto v_resetjp_2213_;
}
else
{
lean_inc(v_a_2212_);
lean_dec(v___x_2211_);
v___x_2214_ = lean_box(0);
v_isShared_2215_ = v_isSharedCheck_2251_;
goto v_resetjp_2213_;
}
v_resetjp_2213_:
{
lean_object* v_queue_2216_; lean_object* v___x_2217_; 
v_queue_2216_ = lean_ctor_get(v_a_2212_, 4);
lean_inc(v_queue_2216_);
lean_dec(v_a_2212_);
v___x_2217_ = l_Std_DTreeMap_Internal_Impl_minKey_x3f___redArg(v_queue_2216_);
lean_dec(v_queue_2216_);
if (lean_obj_tag(v___x_2217_) == 1)
{
lean_object* v_val_2218_; lean_object* v___f_2219_; lean_object* v___x_2220_; 
lean_del_object(v___x_2214_);
v_val_2218_ = lean_ctor_get(v___x_2217_, 0);
lean_inc(v_val_2218_);
v___f_2219_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2219_, 0, v_val_2218_);
v___x_2220_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(v___f_2219_, v_a_2207_, v_a_2208_);
if (lean_ptr_tag(v___x_2220_) == 0)
{
lean_object* v___x_2221_; lean_object* v___x_2222_; 
lean_dec_ref_known(v___x_2220_, 1);
v___x_2221_ = lean_unsigned_to_nat(1u);
v___x_2222_ = l_Lean_Meta_Grind_Arith_CommRing_incSteps___redArg(v___x_2221_, v_a_2208_);
if (lean_ptr_tag(v___x_2222_) == 0)
{
lean_object* v___x_2224_; uint8_t v_isShared_2225_; uint8_t v_isSharedCheck_2229_; 
v_isSharedCheck_2229_ = !lean_is_exclusive(v___x_2222_);
if (v_isSharedCheck_2229_ == 0)
{
lean_object* v_unused_2230_; 
v_unused_2230_ = lean_ctor_get(v___x_2222_, 0);
lean_dec(v_unused_2230_);
v___x_2224_ = v___x_2222_;
v_isShared_2225_ = v_isSharedCheck_2229_;
goto v_resetjp_2223_;
}
else
{
lean_dec(v___x_2222_);
v___x_2224_ = lean_box(0);
v_isShared_2225_ = v_isSharedCheck_2229_;
goto v_resetjp_2223_;
}
v_resetjp_2223_:
{
lean_object* v___x_2227_; 
if (v_isShared_2225_ == 0)
{
lean_ctor_set(v___x_2224_, 0, v___x_2217_);
v___x_2227_ = v___x_2224_;
goto v_reusejp_2226_;
}
else
{
lean_object* v_reuseFailAlloc_2228_; 
v_reuseFailAlloc_2228_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2228_, 0, v___x_2217_);
v___x_2227_ = v_reuseFailAlloc_2228_;
goto v_reusejp_2226_;
}
v_reusejp_2226_:
{
return v___x_2227_;
}
}
}
else
{
lean_object* v_a_2231_; lean_object* v___x_2233_; uint8_t v_isShared_2234_; uint8_t v_isSharedCheck_2238_; 
lean_dec_ref_known(v___x_2217_, 1);
v_a_2231_ = lean_ctor_get(v___x_2222_, 0);
v_isSharedCheck_2238_ = !lean_is_exclusive(v___x_2222_);
if (v_isSharedCheck_2238_ == 0)
{
v___x_2233_ = v___x_2222_;
v_isShared_2234_ = v_isSharedCheck_2238_;
goto v_resetjp_2232_;
}
else
{
lean_inc(v_a_2231_);
lean_dec(v___x_2222_);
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
lean_object* v_a_2239_; lean_object* v___x_2241_; uint8_t v_isShared_2242_; uint8_t v_isSharedCheck_2246_; 
lean_dec_ref_known(v___x_2217_, 1);
v_a_2239_ = lean_ctor_get(v___x_2220_, 0);
v_isSharedCheck_2246_ = !lean_is_exclusive(v___x_2220_);
if (v_isSharedCheck_2246_ == 0)
{
v___x_2241_ = v___x_2220_;
v_isShared_2242_ = v_isSharedCheck_2246_;
goto v_resetjp_2240_;
}
else
{
lean_inc(v_a_2239_);
lean_dec(v___x_2220_);
v___x_2241_ = lean_box(0);
v_isShared_2242_ = v_isSharedCheck_2246_;
goto v_resetjp_2240_;
}
v_resetjp_2240_:
{
lean_object* v___x_2244_; 
if (v_isShared_2242_ == 0)
{
v___x_2244_ = v___x_2241_;
goto v_reusejp_2243_;
}
else
{
lean_object* v_reuseFailAlloc_2245_; 
v_reuseFailAlloc_2245_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2245_, 0, v_a_2239_);
v___x_2244_ = v_reuseFailAlloc_2245_;
goto v_reusejp_2243_;
}
v_reusejp_2243_:
{
return v___x_2244_;
}
}
}
}
else
{
lean_object* v___x_2247_; lean_object* v___x_2249_; 
lean_dec(v___x_2217_);
v___x_2247_ = lean_box(0);
if (v_isShared_2215_ == 0)
{
lean_ctor_set(v___x_2214_, 0, v___x_2247_);
v___x_2249_ = v___x_2214_;
goto v_reusejp_2248_;
}
else
{
lean_object* v_reuseFailAlloc_2250_; 
v_reuseFailAlloc_2250_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2250_, 0, v___x_2247_);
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
else
{
lean_object* v_a_2252_; lean_object* v___x_2254_; uint8_t v_isShared_2255_; uint8_t v_isSharedCheck_2259_; 
v_a_2252_ = lean_ctor_get(v___x_2211_, 0);
v_isSharedCheck_2259_ = !lean_is_exclusive(v___x_2211_);
if (v_isSharedCheck_2259_ == 0)
{
v___x_2254_ = v___x_2211_;
v_isShared_2255_ = v_isSharedCheck_2259_;
goto v_resetjp_2253_;
}
else
{
lean_inc(v_a_2252_);
lean_dec(v___x_2211_);
v___x_2254_ = lean_box(0);
v_isShared_2255_ = v_isSharedCheck_2259_;
goto v_resetjp_2253_;
}
v_resetjp_2253_:
{
lean_object* v___x_2257_; 
if (v_isShared_2255_ == 0)
{
v___x_2257_ = v___x_2254_;
goto v_reusejp_2256_;
}
else
{
lean_object* v_reuseFailAlloc_2258_; 
v_reuseFailAlloc_2258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2258_, 0, v_a_2252_);
v___x_2257_ = v_reuseFailAlloc_2258_;
goto v_reusejp_2256_;
}
v_reusejp_2256_:
{
return v___x_2257_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg___boxed(lean_object* v_a_2260_, lean_object* v_a_2261_, lean_object* v_a_2262_, lean_object* v_a_2263_){
_start:
{
lean_object* v_res_2264_; 
v_res_2264_ = l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg(v_a_2260_, v_a_2261_, v_a_2262_);
lean_dec_ref(v_a_2262_);
lean_dec(v_a_2261_);
lean_dec_ref(v_a_2260_);
return v_res_2264_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f(lean_object* v_a_2265_, lean_object* v_a_2266_, lean_object* v_a_2267_, lean_object* v_a_2268_, lean_object* v_a_2269_, lean_object* v_a_2270_, lean_object* v_a_2271_, lean_object* v_a_2272_, lean_object* v_a_2273_, lean_object* v_a_2274_, lean_object* v_a_2275_){
_start:
{
lean_object* v___x_2277_; 
v___x_2277_ = l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___redArg(v_a_2265_, v_a_2266_, v_a_2274_);
return v___x_2277_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f___boxed(lean_object* v_a_2278_, lean_object* v_a_2279_, lean_object* v_a_2280_, lean_object* v_a_2281_, lean_object* v_a_2282_, lean_object* v_a_2283_, lean_object* v_a_2284_, lean_object* v_a_2285_, lean_object* v_a_2286_, lean_object* v_a_2287_, lean_object* v_a_2288_, lean_object* v_a_2289_){
_start:
{
lean_object* v_res_2290_; 
v_res_2290_ = l_Lean_Meta_Grind_Arith_CommRing_getNext_x3f(v_a_2278_, v_a_2279_, v_a_2280_, v_a_2281_, v_a_2282_, v_a_2283_, v_a_2284_, v_a_2285_, v_a_2286_, v_a_2287_, v_a_2288_);
lean_dec(v_a_2288_);
lean_dec_ref(v_a_2287_);
lean_dec(v_a_2286_);
lean_dec_ref(v_a_2285_);
lean_dec(v_a_2284_);
lean_dec_ref(v_a_2283_);
lean_dec(v_a_2282_);
lean_dec_ref(v_a_2281_);
lean_dec(v_a_2280_);
lean_dec(v_a_2279_);
lean_dec_ref(v_a_2278_);
return v_res_2290_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0(lean_object* v_00_u03b2_2291_, lean_object* v_k_2292_, lean_object* v_t_2293_, lean_object* v_h_2294_){
_start:
{
lean_object* v___x_2295_; 
v___x_2295_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___redArg(v_k_2292_, v_t_2293_);
return v___x_2295_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0___boxed(lean_object* v_00_u03b2_2296_, lean_object* v_k_2297_, lean_object* v_t_2298_, lean_object* v_h_2299_){
_start:
{
lean_object* v_res_2300_; 
v_res_2300_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_CommRing_getNext_x3f_spec__0(v_00_u03b2_2296_, v_k_2297_, v_t_2298_, v_h_2299_);
lean_dec_ref(v_k_2297_);
return v_res_2300_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_x_2301_, lean_object* v_x_2302_, lean_object* v_x_2303_, lean_object* v_x_2304_){
_start:
{
lean_object* v_ks_2305_; lean_object* v_vs_2306_; lean_object* v___x_2308_; uint8_t v_isShared_2309_; uint8_t v_isSharedCheck_2332_; 
v_ks_2305_ = lean_ctor_get(v_x_2301_, 0);
v_vs_2306_ = lean_ctor_get(v_x_2301_, 1);
v_isSharedCheck_2332_ = !lean_is_exclusive(v_x_2301_);
if (v_isSharedCheck_2332_ == 0)
{
v___x_2308_ = v_x_2301_;
v_isShared_2309_ = v_isSharedCheck_2332_;
goto v_resetjp_2307_;
}
else
{
lean_inc(v_vs_2306_);
lean_inc(v_ks_2305_);
lean_dec(v_x_2301_);
v___x_2308_ = lean_box(0);
v_isShared_2309_ = v_isSharedCheck_2332_;
goto v_resetjp_2307_;
}
v_resetjp_2307_:
{
lean_object* v___x_2310_; uint8_t v___x_2311_; 
v___x_2310_ = lean_array_get_size(v_ks_2305_);
v___x_2311_ = lean_nat_dec_lt(v_x_2302_, v___x_2310_);
if (v___x_2311_ == 0)
{
lean_object* v___x_2312_; lean_object* v___x_2313_; lean_object* v___x_2315_; 
lean_dec(v_x_2302_);
v___x_2312_ = lean_array_push(v_ks_2305_, v_x_2303_);
v___x_2313_ = lean_array_push(v_vs_2306_, v_x_2304_);
if (v_isShared_2309_ == 0)
{
lean_ctor_set(v___x_2308_, 1, v___x_2313_);
lean_ctor_set(v___x_2308_, 0, v___x_2312_);
v___x_2315_ = v___x_2308_;
goto v_reusejp_2314_;
}
else
{
lean_object* v_reuseFailAlloc_2316_; 
v_reuseFailAlloc_2316_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2316_, 0, v___x_2312_);
lean_ctor_set(v_reuseFailAlloc_2316_, 1, v___x_2313_);
v___x_2315_ = v_reuseFailAlloc_2316_;
goto v_reusejp_2314_;
}
v_reusejp_2314_:
{
return v___x_2315_;
}
}
else
{
lean_object* v_k_x27_2317_; size_t v___x_2318_; size_t v___x_2319_; uint8_t v___x_2320_; 
v_k_x27_2317_ = lean_array_fget_borrowed(v_ks_2305_, v_x_2302_);
v___x_2318_ = lean_ptr_addr(v_x_2303_);
v___x_2319_ = lean_ptr_addr(v_k_x27_2317_);
v___x_2320_ = lean_usize_dec_eq(v___x_2318_, v___x_2319_);
if (v___x_2320_ == 0)
{
lean_object* v___x_2322_; 
if (v_isShared_2309_ == 0)
{
v___x_2322_ = v___x_2308_;
goto v_reusejp_2321_;
}
else
{
lean_object* v_reuseFailAlloc_2326_; 
v_reuseFailAlloc_2326_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2326_, 0, v_ks_2305_);
lean_ctor_set(v_reuseFailAlloc_2326_, 1, v_vs_2306_);
v___x_2322_ = v_reuseFailAlloc_2326_;
goto v_reusejp_2321_;
}
v_reusejp_2321_:
{
lean_object* v___x_2323_; lean_object* v___x_2324_; 
v___x_2323_ = lean_unsigned_to_nat(1u);
v___x_2324_ = lean_nat_add(v_x_2302_, v___x_2323_);
lean_dec(v_x_2302_);
v_x_2301_ = v___x_2322_;
v_x_2302_ = v___x_2324_;
goto _start;
}
}
else
{
lean_object* v___x_2327_; lean_object* v___x_2328_; lean_object* v___x_2330_; 
v___x_2327_ = lean_array_fset(v_ks_2305_, v_x_2302_, v_x_2303_);
v___x_2328_ = lean_array_fset(v_vs_2306_, v_x_2302_, v_x_2304_);
lean_dec(v_x_2302_);
if (v_isShared_2309_ == 0)
{
lean_ctor_set(v___x_2308_, 1, v___x_2328_);
lean_ctor_set(v___x_2308_, 0, v___x_2327_);
v___x_2330_ = v___x_2308_;
goto v_reusejp_2329_;
}
else
{
lean_object* v_reuseFailAlloc_2331_; 
v_reuseFailAlloc_2331_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2331_, 0, v___x_2327_);
lean_ctor_set(v_reuseFailAlloc_2331_, 1, v___x_2328_);
v___x_2330_ = v_reuseFailAlloc_2331_;
goto v_reusejp_2329_;
}
v_reusejp_2329_:
{
return v___x_2330_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1___redArg(lean_object* v_n_2333_, lean_object* v_k_2334_, lean_object* v_v_2335_){
_start:
{
lean_object* v___x_2336_; lean_object* v___x_2337_; 
v___x_2336_ = lean_unsigned_to_nat(0u);
v___x_2337_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1_spec__2___redArg(v_n_2333_, v___x_2336_, v_k_2334_, v_v_2335_);
return v___x_2337_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_2338_; 
v___x_2338_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_2338_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg(lean_object* v_x_2339_, size_t v_x_2340_, size_t v_x_2341_, lean_object* v_x_2342_, lean_object* v_x_2343_){
_start:
{
if (lean_ptr_tag(v_x_2339_) == 0)
{
lean_object* v_es_2344_; size_t v___x_2345_; size_t v___x_2346_; lean_object* v_j_2347_; lean_object* v___x_2348_; uint8_t v___x_2349_; 
v_es_2344_ = lean_ctor_get(v_x_2339_, 0);
v___x_2345_ = ((size_t)31ULL);
v___x_2346_ = lean_usize_land(v_x_2340_, v___x_2345_);
v_j_2347_ = lean_usize_to_nat(v___x_2346_);
v___x_2348_ = lean_array_get_size(v_es_2344_);
v___x_2349_ = lean_nat_dec_lt(v_j_2347_, v___x_2348_);
if (v___x_2349_ == 0)
{
lean_dec(v_j_2347_);
lean_dec(v_x_2343_);
lean_dec_ref(v_x_2342_);
return v_x_2339_;
}
else
{
lean_object* v___x_2351_; uint8_t v_isShared_2352_; uint8_t v_isSharedCheck_2391_; 
lean_inc_ref(v_es_2344_);
v_isSharedCheck_2391_ = !lean_is_exclusive(v_x_2339_);
if (v_isSharedCheck_2391_ == 0)
{
lean_object* v_unused_2392_; 
v_unused_2392_ = lean_ctor_get(v_x_2339_, 0);
lean_dec(v_unused_2392_);
v___x_2351_ = v_x_2339_;
v_isShared_2352_ = v_isSharedCheck_2391_;
goto v_resetjp_2350_;
}
else
{
lean_dec(v_x_2339_);
v___x_2351_ = lean_box(0);
v_isShared_2352_ = v_isSharedCheck_2391_;
goto v_resetjp_2350_;
}
v_resetjp_2350_:
{
lean_object* v_xs_2353_; lean_object* v_v_2354_; lean_object* v___x_2355_; lean_object* v_xs_x27_2356_; lean_object* v___y_2358_; 
v_xs_2353_ = lean_ensure_exclusive_array(v_es_2344_);
v_v_2354_ = lean_array_fget_borrowed(v_xs_2353_, v_j_2347_);
v___x_2355_ = lean_box(0);
v_xs_x27_2356_ = lean_array_fset_exclusive_no_dec(v_xs_2353_, v_j_2347_, v___x_2355_);
switch(lean_obj_tag(v_v_2354_))
{
case 0:
{
lean_object* v_key_2363_; lean_object* v_val_2364_; lean_object* v___x_2366_; uint8_t v_isShared_2367_; uint8_t v_isSharedCheck_2376_; 
v_key_2363_ = lean_ctor_get(v_v_2354_, 0);
v_val_2364_ = lean_ctor_get(v_v_2354_, 1);
v_isSharedCheck_2376_ = !lean_is_exclusive(v_v_2354_);
if (v_isSharedCheck_2376_ == 0)
{
v___x_2366_ = v_v_2354_;
v_isShared_2367_ = v_isSharedCheck_2376_;
goto v_resetjp_2365_;
}
else
{
lean_inc(v_val_2364_);
lean_inc(v_key_2363_);
lean_dec(v_v_2354_);
v___x_2366_ = lean_box(0);
v_isShared_2367_ = v_isSharedCheck_2376_;
goto v_resetjp_2365_;
}
v_resetjp_2365_:
{
size_t v___x_2368_; size_t v___x_2369_; uint8_t v___x_2370_; 
v___x_2368_ = lean_ptr_addr(v_x_2342_);
v___x_2369_ = lean_ptr_addr(v_key_2363_);
v___x_2370_ = lean_usize_dec_eq(v___x_2368_, v___x_2369_);
if (v___x_2370_ == 0)
{
lean_object* v___x_2371_; lean_object* v___x_2372_; 
lean_del_object(v___x_2366_);
v___x_2371_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_2363_, v_val_2364_, v_x_2342_, v_x_2343_);
v___x_2372_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2372_, 0, v___x_2371_);
v___y_2358_ = v___x_2372_;
goto v___jp_2357_;
}
else
{
lean_object* v___x_2374_; 
lean_dec(v_val_2364_);
lean_dec(v_key_2363_);
if (v_isShared_2367_ == 0)
{
lean_ctor_set(v___x_2366_, 1, v_x_2343_);
lean_ctor_set(v___x_2366_, 0, v_x_2342_);
v___x_2374_ = v___x_2366_;
goto v_reusejp_2373_;
}
else
{
lean_object* v_reuseFailAlloc_2375_; 
v_reuseFailAlloc_2375_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2375_, 0, v_x_2342_);
lean_ctor_set(v_reuseFailAlloc_2375_, 1, v_x_2343_);
v___x_2374_ = v_reuseFailAlloc_2375_;
goto v_reusejp_2373_;
}
v_reusejp_2373_:
{
v___y_2358_ = v___x_2374_;
goto v___jp_2357_;
}
}
}
}
case 1:
{
lean_object* v_node_2377_; lean_object* v___x_2379_; uint8_t v_isShared_2380_; uint8_t v_isSharedCheck_2389_; 
v_node_2377_ = lean_ctor_get(v_v_2354_, 0);
v_isSharedCheck_2389_ = !lean_is_exclusive(v_v_2354_);
if (v_isSharedCheck_2389_ == 0)
{
v___x_2379_ = v_v_2354_;
v_isShared_2380_ = v_isSharedCheck_2389_;
goto v_resetjp_2378_;
}
else
{
lean_inc(v_node_2377_);
lean_dec(v_v_2354_);
v___x_2379_ = lean_box(0);
v_isShared_2380_ = v_isSharedCheck_2389_;
goto v_resetjp_2378_;
}
v_resetjp_2378_:
{
size_t v___x_2381_; size_t v___x_2382_; size_t v___x_2383_; size_t v___x_2384_; lean_object* v___x_2385_; lean_object* v___x_2387_; 
v___x_2381_ = ((size_t)5ULL);
v___x_2382_ = lean_usize_shift_right(v_x_2340_, v___x_2381_);
v___x_2383_ = ((size_t)1ULL);
v___x_2384_ = lean_usize_add(v_x_2341_, v___x_2383_);
v___x_2385_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg(v_node_2377_, v___x_2382_, v___x_2384_, v_x_2342_, v_x_2343_);
if (v_isShared_2380_ == 0)
{
lean_ctor_set(v___x_2379_, 0, v___x_2385_);
v___x_2387_ = v___x_2379_;
goto v_reusejp_2386_;
}
else
{
lean_object* v_reuseFailAlloc_2388_; 
v_reuseFailAlloc_2388_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2388_, 0, v___x_2385_);
v___x_2387_ = v_reuseFailAlloc_2388_;
goto v_reusejp_2386_;
}
v_reusejp_2386_:
{
v___y_2358_ = v___x_2387_;
goto v___jp_2357_;
}
}
}
case 2:
{
lean_object* v___x_2390_; 
v___x_2390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2390_, 0, v_x_2342_);
lean_ctor_set(v___x_2390_, 1, v_x_2343_);
v___y_2358_ = v___x_2390_;
goto v___jp_2357_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2357_:
{
lean_object* v___x_2359_; lean_object* v___x_2361_; 
v___x_2359_ = lean_array_fset(v_xs_x27_2356_, v_j_2347_, v___y_2358_);
lean_dec(v_j_2347_);
if (v_isShared_2352_ == 0)
{
lean_ctor_set(v___x_2351_, 0, v___x_2359_);
v___x_2361_ = v___x_2351_;
goto v_reusejp_2360_;
}
else
{
lean_object* v_reuseFailAlloc_2362_; 
v_reuseFailAlloc_2362_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2362_, 0, v___x_2359_);
v___x_2361_ = v_reuseFailAlloc_2362_;
goto v_reusejp_2360_;
}
v_reusejp_2360_:
{
return v___x_2361_;
}
}
}
}
}
else
{
lean_object* v_ks_2393_; lean_object* v_vs_2394_; lean_object* v___x_2396_; uint8_t v_isShared_2397_; uint8_t v_isSharedCheck_2412_; 
v_ks_2393_ = lean_ctor_get(v_x_2339_, 0);
v_vs_2394_ = lean_ctor_get(v_x_2339_, 1);
v_isSharedCheck_2412_ = !lean_is_exclusive(v_x_2339_);
if (v_isSharedCheck_2412_ == 0)
{
v___x_2396_ = v_x_2339_;
v_isShared_2397_ = v_isSharedCheck_2412_;
goto v_resetjp_2395_;
}
else
{
lean_inc(v_vs_2394_);
lean_inc(v_ks_2393_);
lean_dec(v_x_2339_);
v___x_2396_ = lean_box(0);
v_isShared_2397_ = v_isSharedCheck_2412_;
goto v_resetjp_2395_;
}
v_resetjp_2395_:
{
lean_object* v___x_2399_; 
if (v_isShared_2397_ == 0)
{
v___x_2399_ = v___x_2396_;
goto v_reusejp_2398_;
}
else
{
lean_object* v_reuseFailAlloc_2411_; 
v_reuseFailAlloc_2411_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2411_, 0, v_ks_2393_);
lean_ctor_set(v_reuseFailAlloc_2411_, 1, v_vs_2394_);
v___x_2399_ = v_reuseFailAlloc_2411_;
goto v_reusejp_2398_;
}
v_reusejp_2398_:
{
lean_object* v_newNode_2400_; size_t v___x_2401_; uint8_t v___x_2402_; 
v_newNode_2400_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1___redArg(v___x_2399_, v_x_2342_, v_x_2343_);
v___x_2401_ = ((size_t)7ULL);
v___x_2402_ = lean_usize_dec_le(v___x_2401_, v_x_2341_);
if (v___x_2402_ == 0)
{
lean_object* v___x_2403_; lean_object* v___x_2404_; uint8_t v___x_2405_; 
v___x_2403_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_2400_);
v___x_2404_ = lean_unsigned_to_nat(4u);
v___x_2405_ = lean_nat_dec_lt(v___x_2403_, v___x_2404_);
lean_dec(v___x_2403_);
if (v___x_2405_ == 0)
{
lean_object* v_ks_2406_; lean_object* v_vs_2407_; lean_object* v___x_2408_; lean_object* v___x_2409_; lean_object* v___x_2410_; 
v_ks_2406_ = lean_ctor_get(v_newNode_2400_, 0);
lean_inc_ref(v_ks_2406_);
v_vs_2407_ = lean_ctor_get(v_newNode_2400_, 1);
lean_inc_ref(v_vs_2407_);
lean_dec_ref(v_newNode_2400_);
v___x_2408_ = lean_unsigned_to_nat(0u);
v___x_2409_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg___closed__0);
v___x_2410_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2___redArg(v_x_2341_, v_ks_2406_, v_vs_2407_, v___x_2408_, v___x_2409_);
lean_dec_ref(v_vs_2407_);
lean_dec_ref(v_ks_2406_);
return v___x_2410_;
}
else
{
return v_newNode_2400_;
}
}
else
{
return v_newNode_2400_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2___redArg(size_t v_depth_2413_, lean_object* v_keys_2414_, lean_object* v_vals_2415_, lean_object* v_i_2416_, lean_object* v_entries_2417_){
_start:
{
lean_object* v___x_2418_; uint8_t v___x_2419_; 
v___x_2418_ = lean_array_get_size(v_keys_2414_);
v___x_2419_ = lean_nat_dec_lt(v_i_2416_, v___x_2418_);
if (v___x_2419_ == 0)
{
lean_dec(v_i_2416_);
return v_entries_2417_;
}
else
{
lean_object* v_k_2420_; lean_object* v_v_2421_; size_t v___x_2422_; size_t v___x_2423_; size_t v___x_2424_; uint64_t v___x_2425_; size_t v_h_2426_; size_t v___x_2427_; lean_object* v___x_2428_; size_t v___x_2429_; size_t v___x_2430_; size_t v___x_2431_; size_t v_h_2432_; lean_object* v___x_2433_; lean_object* v___x_2434_; 
v_k_2420_ = lean_array_fget_borrowed(v_keys_2414_, v_i_2416_);
v_v_2421_ = lean_array_fget_borrowed(v_vals_2415_, v_i_2416_);
v___x_2422_ = lean_ptr_addr(v_k_2420_);
v___x_2423_ = ((size_t)3ULL);
v___x_2424_ = lean_usize_shift_right(v___x_2422_, v___x_2423_);
v___x_2425_ = lean_usize_to_uint64(v___x_2424_);
v_h_2426_ = lean_uint64_to_usize(v___x_2425_);
v___x_2427_ = ((size_t)5ULL);
v___x_2428_ = lean_unsigned_to_nat(1u);
v___x_2429_ = ((size_t)1ULL);
v___x_2430_ = lean_usize_sub(v_depth_2413_, v___x_2429_);
v___x_2431_ = lean_usize_mul(v___x_2427_, v___x_2430_);
v_h_2432_ = lean_usize_shift_right(v_h_2426_, v___x_2431_);
v___x_2433_ = lean_nat_add(v_i_2416_, v___x_2428_);
lean_dec(v_i_2416_);
lean_inc(v_v_2421_);
lean_inc(v_k_2420_);
v___x_2434_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg(v_entries_2417_, v_h_2432_, v_depth_2413_, v_k_2420_, v_v_2421_);
v_i_2416_ = v___x_2433_;
v_entries_2417_ = v___x_2434_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_2436_, lean_object* v_keys_2437_, lean_object* v_vals_2438_, lean_object* v_i_2439_, lean_object* v_entries_2440_){
_start:
{
size_t v_depth_boxed_2441_; lean_object* v_res_2442_; 
v_depth_boxed_2441_ = lean_unbox_usize(v_depth_2436_);
lean_dec(v_depth_2436_);
v_res_2442_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2___redArg(v_depth_boxed_2441_, v_keys_2437_, v_vals_2438_, v_i_2439_, v_entries_2440_);
lean_dec_ref(v_vals_2438_);
lean_dec_ref(v_keys_2437_);
return v_res_2442_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg___boxed(lean_object* v_x_2443_, lean_object* v_x_2444_, lean_object* v_x_2445_, lean_object* v_x_2446_, lean_object* v_x_2447_){
_start:
{
size_t v_x_6077__boxed_2448_; size_t v_x_6078__boxed_2449_; lean_object* v_res_2450_; 
v_x_6077__boxed_2448_ = lean_unbox_usize(v_x_2444_);
lean_dec(v_x_2444_);
v_x_6078__boxed_2449_ = lean_unbox_usize(v_x_2445_);
lean_dec(v_x_2445_);
v_res_2450_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg(v_x_2443_, v_x_6077__boxed_2448_, v_x_6078__boxed_2449_, v_x_2446_, v_x_2447_);
return v_res_2450_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0___redArg(lean_object* v_x_2451_, lean_object* v_x_2452_, lean_object* v_x_2453_){
_start:
{
size_t v___x_2454_; size_t v___x_2455_; size_t v___x_2456_; uint64_t v___x_2457_; size_t v___x_2458_; size_t v___x_2459_; lean_object* v___x_2460_; 
v___x_2454_ = lean_ptr_addr(v_x_2452_);
v___x_2455_ = ((size_t)3ULL);
v___x_2456_ = lean_usize_shift_right(v___x_2454_, v___x_2455_);
v___x_2457_ = lean_usize_to_uint64(v___x_2456_);
v___x_2458_ = lean_uint64_to_usize(v___x_2457_);
v___x_2459_ = ((size_t)1ULL);
v___x_2460_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg(v_x_2451_, v___x_2458_, v___x_2459_, v_x_2452_, v_x_2453_);
return v___x_2460_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___lam__0(lean_object* v_e_2461_, lean_object* v_ringId_2462_, lean_object* v_s_2463_){
_start:
{
lean_object* v_rings_2464_; lean_object* v_exprToRingId_2465_; lean_object* v_semirings_2466_; lean_object* v_exprToSemiringId_2467_; lean_object* v_ncRings_2468_; lean_object* v_exprToNCRingId_2469_; lean_object* v_ncSemirings_2470_; lean_object* v_exprToNCSemiringId_2471_; lean_object* v_steps_2472_; uint8_t v_reportedMaxDegreeIssue_2473_; lean_object* v___x_2475_; uint8_t v_isShared_2476_; uint8_t v_isSharedCheck_2481_; 
v_rings_2464_ = lean_ctor_get(v_s_2463_, 0);
v_exprToRingId_2465_ = lean_ctor_get(v_s_2463_, 1);
v_semirings_2466_ = lean_ctor_get(v_s_2463_, 2);
v_exprToSemiringId_2467_ = lean_ctor_get(v_s_2463_, 3);
v_ncRings_2468_ = lean_ctor_get(v_s_2463_, 4);
v_exprToNCRingId_2469_ = lean_ctor_get(v_s_2463_, 5);
v_ncSemirings_2470_ = lean_ctor_get(v_s_2463_, 6);
v_exprToNCSemiringId_2471_ = lean_ctor_get(v_s_2463_, 7);
v_steps_2472_ = lean_ctor_get(v_s_2463_, 8);
v_reportedMaxDegreeIssue_2473_ = lean_ctor_get_uint8(v_s_2463_, sizeof(void*)*9);
v_isSharedCheck_2481_ = !lean_is_exclusive(v_s_2463_);
if (v_isSharedCheck_2481_ == 0)
{
v___x_2475_ = v_s_2463_;
v_isShared_2476_ = v_isSharedCheck_2481_;
goto v_resetjp_2474_;
}
else
{
lean_inc(v_steps_2472_);
lean_inc(v_exprToNCSemiringId_2471_);
lean_inc(v_ncSemirings_2470_);
lean_inc(v_exprToNCRingId_2469_);
lean_inc(v_ncRings_2468_);
lean_inc(v_exprToSemiringId_2467_);
lean_inc(v_semirings_2466_);
lean_inc(v_exprToRingId_2465_);
lean_inc(v_rings_2464_);
lean_dec(v_s_2463_);
v___x_2475_ = lean_box(0);
v_isShared_2476_ = v_isSharedCheck_2481_;
goto v_resetjp_2474_;
}
v_resetjp_2474_:
{
lean_object* v___x_2477_; lean_object* v___x_2479_; 
v___x_2477_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0___redArg(v_exprToRingId_2465_, v_e_2461_, v_ringId_2462_);
if (v_isShared_2476_ == 0)
{
lean_ctor_set(v___x_2475_, 1, v___x_2477_);
v___x_2479_ = v___x_2475_;
goto v_reusejp_2478_;
}
else
{
lean_object* v_reuseFailAlloc_2480_; 
v_reuseFailAlloc_2480_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_2480_, 0, v_rings_2464_);
lean_ctor_set(v_reuseFailAlloc_2480_, 1, v___x_2477_);
lean_ctor_set(v_reuseFailAlloc_2480_, 2, v_semirings_2466_);
lean_ctor_set(v_reuseFailAlloc_2480_, 3, v_exprToSemiringId_2467_);
lean_ctor_set(v_reuseFailAlloc_2480_, 4, v_ncRings_2468_);
lean_ctor_set(v_reuseFailAlloc_2480_, 5, v_exprToNCRingId_2469_);
lean_ctor_set(v_reuseFailAlloc_2480_, 6, v_ncSemirings_2470_);
lean_ctor_set(v_reuseFailAlloc_2480_, 7, v_exprToNCSemiringId_2471_);
lean_ctor_set(v_reuseFailAlloc_2480_, 8, v_steps_2472_);
lean_ctor_set_uint8(v_reuseFailAlloc_2480_, sizeof(void*)*9, v_reportedMaxDegreeIssue_2473_);
v___x_2479_ = v_reuseFailAlloc_2480_;
goto v_reusejp_2478_;
}
v_reusejp_2478_:
{
return v___x_2479_;
}
}
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___closed__1(void){
_start:
{
lean_object* v___x_2483_; lean_object* v___x_2484_; 
v___x_2483_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___closed__0));
v___x_2484_ = l_Lean_stringToMessageData(v___x_2483_);
return v___x_2484_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg(lean_object* v_e_2485_, lean_object* v_a_2486_, lean_object* v_a_2487_, lean_object* v_a_2488_, lean_object* v_a_2489_, lean_object* v_a_2490_, lean_object* v_a_2491_, lean_object* v_a_2492_, lean_object* v_a_2493_){
_start:
{
lean_object* v_ringId_2498_; lean_object* v___f_2499_; lean_object* v___x_2500_; 
v_ringId_2498_ = lean_ctor_get(v_a_2486_, 0);
lean_inc(v_ringId_2498_);
lean_inc_ref(v_e_2485_);
v___f_2499_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2499_, 0, v_e_2485_);
lean_closure_set(v___f_2499_, 1, v_ringId_2498_);
v___x_2500_ = l_Lean_Meta_Grind_Arith_CommRing_getTermRingId_x3f___redArg(v_e_2485_, v_a_2487_, v_a_2492_);
if (lean_ptr_tag(v___x_2500_) == 0)
{
lean_object* v_a_2501_; 
v_a_2501_ = lean_ctor_get(v___x_2500_, 0);
lean_inc(v_a_2501_);
lean_dec_ref_known(v___x_2500_, 1);
if (lean_obj_tag(v_a_2501_) == 1)
{
lean_object* v_val_2502_; uint8_t v___x_2503_; 
lean_dec_ref(v___f_2499_);
v_val_2502_ = lean_ctor_get(v_a_2501_, 0);
lean_inc(v_val_2502_);
lean_dec_ref_known(v_a_2501_, 1);
v___x_2503_ = lean_nat_dec_eq(v_val_2502_, v_ringId_2498_);
lean_dec(v_val_2502_);
if (v___x_2503_ == 0)
{
lean_object* v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; 
v___x_2504_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___closed__1);
v___x_2505_ = l_Lean_indentExpr(v_e_2485_);
v___x_2506_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2506_, 0, v___x_2504_);
lean_ctor_set(v___x_2506_, 1, v___x_2505_);
v___x_2507_ = l_Lean_Meta_Sym_getConfig___redArg(v_a_2488_);
if (lean_ptr_tag(v___x_2507_) == 0)
{
lean_object* v_a_2508_; uint8_t v_verbose_2509_; 
v_a_2508_ = lean_ctor_get(v___x_2507_, 0);
lean_inc(v_a_2508_);
lean_dec_ref_known(v___x_2507_, 1);
v_verbose_2509_ = lean_ctor_get_uint8(v_a_2508_, 0);
lean_dec(v_a_2508_);
if (v_verbose_2509_ == 0)
{
lean_dec_ref_known(v___x_2506_, 2);
goto v___jp_2495_;
}
else
{
lean_object* v___x_2510_; 
v___x_2510_ = l_Lean_Meta_Sym_reportIssue(v___x_2506_, v_a_2488_, v_a_2489_, v_a_2490_, v_a_2491_, v_a_2492_, v_a_2493_);
if (lean_ptr_tag(v___x_2510_) == 0)
{
lean_dec_ref_known(v___x_2510_, 1);
goto v___jp_2495_;
}
else
{
return v___x_2510_;
}
}
}
else
{
lean_object* v_a_2511_; lean_object* v___x_2513_; uint8_t v_isShared_2514_; uint8_t v_isSharedCheck_2518_; 
lean_dec_ref_known(v___x_2506_, 2);
v_a_2511_ = lean_ctor_get(v___x_2507_, 0);
v_isSharedCheck_2518_ = !lean_is_exclusive(v___x_2507_);
if (v_isSharedCheck_2518_ == 0)
{
v___x_2513_ = v___x_2507_;
v_isShared_2514_ = v_isSharedCheck_2518_;
goto v_resetjp_2512_;
}
else
{
lean_inc(v_a_2511_);
lean_dec(v___x_2507_);
v___x_2513_ = lean_box(0);
v_isShared_2514_ = v_isSharedCheck_2518_;
goto v_resetjp_2512_;
}
v_resetjp_2512_:
{
lean_object* v___x_2516_; 
if (v_isShared_2514_ == 0)
{
v___x_2516_ = v___x_2513_;
goto v_reusejp_2515_;
}
else
{
lean_object* v_reuseFailAlloc_2517_; 
v_reuseFailAlloc_2517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2517_, 0, v_a_2511_);
v___x_2516_ = v_reuseFailAlloc_2517_;
goto v_reusejp_2515_;
}
v_reusejp_2515_:
{
return v___x_2516_;
}
}
}
}
else
{
lean_dec_ref(v_e_2485_);
goto v___jp_2495_;
}
}
else
{
lean_object* v___x_2519_; lean_object* v___x_2520_; 
lean_dec(v_a_2501_);
lean_dec_ref(v_e_2485_);
v___x_2519_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
v___x_2520_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_2519_, v___f_2499_, v_a_2487_);
return v___x_2520_;
}
}
else
{
lean_object* v_a_2521_; lean_object* v___x_2523_; uint8_t v_isShared_2524_; uint8_t v_isSharedCheck_2528_; 
lean_dec_ref(v___f_2499_);
lean_dec_ref(v_e_2485_);
v_a_2521_ = lean_ctor_get(v___x_2500_, 0);
v_isSharedCheck_2528_ = !lean_is_exclusive(v___x_2500_);
if (v_isSharedCheck_2528_ == 0)
{
v___x_2523_ = v___x_2500_;
v_isShared_2524_ = v_isSharedCheck_2528_;
goto v_resetjp_2522_;
}
else
{
lean_inc(v_a_2521_);
lean_dec(v___x_2500_);
v___x_2523_ = lean_box(0);
v_isShared_2524_ = v_isSharedCheck_2528_;
goto v_resetjp_2522_;
}
v_resetjp_2522_:
{
lean_object* v___x_2526_; 
if (v_isShared_2524_ == 0)
{
v___x_2526_ = v___x_2523_;
goto v_reusejp_2525_;
}
else
{
lean_object* v_reuseFailAlloc_2527_; 
v_reuseFailAlloc_2527_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2527_, 0, v_a_2521_);
v___x_2526_ = v_reuseFailAlloc_2527_;
goto v_reusejp_2525_;
}
v_reusejp_2525_:
{
return v___x_2526_;
}
}
}
v___jp_2495_:
{
lean_object* v___x_2496_; lean_object* v___x_2497_; 
v___x_2496_ = lean_box(0);
v___x_2497_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2497_, 0, v___x_2496_);
return v___x_2497_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg___boxed(lean_object* v_e_2529_, lean_object* v_a_2530_, lean_object* v_a_2531_, lean_object* v_a_2532_, lean_object* v_a_2533_, lean_object* v_a_2534_, lean_object* v_a_2535_, lean_object* v_a_2536_, lean_object* v_a_2537_, lean_object* v_a_2538_){
_start:
{
lean_object* v_res_2539_; 
v_res_2539_ = l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg(v_e_2529_, v_a_2530_, v_a_2531_, v_a_2532_, v_a_2533_, v_a_2534_, v_a_2535_, v_a_2536_, v_a_2537_);
lean_dec(v_a_2537_);
lean_dec_ref(v_a_2536_);
lean_dec(v_a_2535_);
lean_dec_ref(v_a_2534_);
lean_dec(v_a_2533_);
lean_dec_ref(v_a_2532_);
lean_dec(v_a_2531_);
lean_dec_ref(v_a_2530_);
return v_res_2539_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermRingId(lean_object* v_e_2540_, lean_object* v_a_2541_, lean_object* v_a_2542_, lean_object* v_a_2543_, lean_object* v_a_2544_, lean_object* v_a_2545_, lean_object* v_a_2546_, lean_object* v_a_2547_, lean_object* v_a_2548_, lean_object* v_a_2549_, lean_object* v_a_2550_, lean_object* v_a_2551_){
_start:
{
lean_object* v___x_2553_; 
v___x_2553_ = l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg(v_e_2540_, v_a_2541_, v_a_2542_, v_a_2546_, v_a_2547_, v_a_2548_, v_a_2549_, v_a_2550_, v_a_2551_);
return v___x_2553_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___boxed(lean_object* v_e_2554_, lean_object* v_a_2555_, lean_object* v_a_2556_, lean_object* v_a_2557_, lean_object* v_a_2558_, lean_object* v_a_2559_, lean_object* v_a_2560_, lean_object* v_a_2561_, lean_object* v_a_2562_, lean_object* v_a_2563_, lean_object* v_a_2564_, lean_object* v_a_2565_, lean_object* v_a_2566_){
_start:
{
lean_object* v_res_2567_; 
v_res_2567_ = l_Lean_Meta_Grind_Arith_CommRing_setTermRingId(v_e_2554_, v_a_2555_, v_a_2556_, v_a_2557_, v_a_2558_, v_a_2559_, v_a_2560_, v_a_2561_, v_a_2562_, v_a_2563_, v_a_2564_, v_a_2565_);
lean_dec(v_a_2565_);
lean_dec_ref(v_a_2564_);
lean_dec(v_a_2563_);
lean_dec_ref(v_a_2562_);
lean_dec(v_a_2561_);
lean_dec_ref(v_a_2560_);
lean_dec(v_a_2559_);
lean_dec_ref(v_a_2558_);
lean_dec(v_a_2557_);
lean_dec(v_a_2556_);
lean_dec_ref(v_a_2555_);
return v_res_2567_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0(lean_object* v_00_u03b2_2568_, lean_object* v_x_2569_, lean_object* v_x_2570_, lean_object* v_x_2571_){
_start:
{
lean_object* v___x_2572_; 
v___x_2572_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0___redArg(v_x_2569_, v_x_2570_, v_x_2571_);
return v___x_2572_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0(lean_object* v_00_u03b2_2573_, lean_object* v_x_2574_, size_t v_x_2575_, size_t v_x_2576_, lean_object* v_x_2577_, lean_object* v_x_2578_){
_start:
{
lean_object* v___x_2579_; 
v___x_2579_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___redArg(v_x_2574_, v_x_2575_, v_x_2576_, v_x_2577_, v_x_2578_);
return v___x_2579_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2580_, lean_object* v_x_2581_, lean_object* v_x_2582_, lean_object* v_x_2583_, lean_object* v_x_2584_, lean_object* v_x_2585_){
_start:
{
size_t v_x_6365__boxed_2586_; size_t v_x_6366__boxed_2587_; lean_object* v_res_2588_; 
v_x_6365__boxed_2586_ = lean_unbox_usize(v_x_2582_);
lean_dec(v_x_2582_);
v_x_6366__boxed_2587_ = lean_unbox_usize(v_x_2583_);
lean_dec(v_x_2583_);
v_res_2588_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0(v_00_u03b2_2580_, v_x_2581_, v_x_6365__boxed_2586_, v_x_6366__boxed_2587_, v_x_2584_, v_x_2585_);
return v_res_2588_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2589_, lean_object* v_n_2590_, lean_object* v_k_2591_, lean_object* v_v_2592_){
_start:
{
lean_object* v___x_2593_; 
v___x_2593_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1___redArg(v_n_2590_, v_k_2591_, v_v_2592_);
return v___x_2593_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_2594_, size_t v_depth_2595_, lean_object* v_keys_2596_, lean_object* v_vals_2597_, lean_object* v_heq_2598_, lean_object* v_i_2599_, lean_object* v_entries_2600_){
_start:
{
lean_object* v___x_2601_; 
v___x_2601_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2___redArg(v_depth_2595_, v_keys_2596_, v_vals_2597_, v_i_2599_, v_entries_2600_);
return v___x_2601_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_2602_, lean_object* v_depth_2603_, lean_object* v_keys_2604_, lean_object* v_vals_2605_, lean_object* v_heq_2606_, lean_object* v_i_2607_, lean_object* v_entries_2608_){
_start:
{
size_t v_depth_boxed_2609_; lean_object* v_res_2610_; 
v_depth_boxed_2609_ = lean_unbox_usize(v_depth_2603_);
lean_dec(v_depth_2603_);
v_res_2610_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__2(v_00_u03b2_2602_, v_depth_boxed_2609_, v_keys_2604_, v_vals_2605_, v_heq_2606_, v_i_2607_, v_entries_2608_);
lean_dec_ref(v_vals_2605_);
lean_dec_ref(v_keys_2604_);
return v_res_2610_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_2611_, lean_object* v_x_2612_, lean_object* v_x_2613_, lean_object* v_x_2614_, lean_object* v_x_2615_){
_start:
{
lean_object* v___x_2616_; 
v___x_2616_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermRingId_spec__0_spec__0_spec__1_spec__2___redArg(v_x_2612_, v_x_2613_, v_x_2614_, v_x_2615_);
return v___x_2616_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__0(lean_object* v_e_2617_, lean_object* v___f_2618_, lean_object* v___f_2619_, lean_object* v_size_2620_, lean_object* v_s_2621_){
_start:
{
lean_object* v_vars_2622_; lean_object* v_varMap_2623_; lean_object* v_denote_2624_; lean_object* v_natCastSet_2625_; lean_object* v_natCasts_2626_; uint8_t v_hasIntCast_2627_; lean_object* v___x_2629_; uint8_t v_isShared_2630_; uint8_t v_isSharedCheck_2636_; 
v_vars_2622_ = lean_ctor_get(v_s_2621_, 0);
v_varMap_2623_ = lean_ctor_get(v_s_2621_, 1);
v_denote_2624_ = lean_ctor_get(v_s_2621_, 2);
v_natCastSet_2625_ = lean_ctor_get(v_s_2621_, 3);
v_natCasts_2626_ = lean_ctor_get(v_s_2621_, 4);
v_hasIntCast_2627_ = lean_ctor_get_uint8(v_s_2621_, sizeof(void*)*5);
v_isSharedCheck_2636_ = !lean_is_exclusive(v_s_2621_);
if (v_isSharedCheck_2636_ == 0)
{
v___x_2629_ = v_s_2621_;
v_isShared_2630_ = v_isSharedCheck_2636_;
goto v_resetjp_2628_;
}
else
{
lean_inc(v_natCasts_2626_);
lean_inc(v_natCastSet_2625_);
lean_inc(v_denote_2624_);
lean_inc(v_varMap_2623_);
lean_inc(v_vars_2622_);
lean_dec(v_s_2621_);
v___x_2629_ = lean_box(0);
v_isShared_2630_ = v_isSharedCheck_2636_;
goto v_resetjp_2628_;
}
v_resetjp_2628_:
{
lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___x_2634_; 
lean_inc_ref(v_e_2617_);
v___x_2631_ = l_Lean_PersistentArray_push___redArg(v_vars_2622_, v_e_2617_);
v___x_2632_ = l_Lean_PersistentHashMap_insert___redArg(v___f_2618_, v___f_2619_, v_varMap_2623_, v_e_2617_, v_size_2620_);
if (v_isShared_2630_ == 0)
{
lean_ctor_set(v___x_2629_, 1, v___x_2632_);
lean_ctor_set(v___x_2629_, 0, v___x_2631_);
v___x_2634_ = v___x_2629_;
goto v_reusejp_2633_;
}
else
{
lean_object* v_reuseFailAlloc_2635_; 
v_reuseFailAlloc_2635_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2635_, 0, v___x_2631_);
lean_ctor_set(v_reuseFailAlloc_2635_, 1, v___x_2632_);
lean_ctor_set(v_reuseFailAlloc_2635_, 2, v_denote_2624_);
lean_ctor_set(v_reuseFailAlloc_2635_, 3, v_natCastSet_2625_);
lean_ctor_set(v_reuseFailAlloc_2635_, 4, v_natCasts_2626_);
lean_ctor_set_uint8(v_reuseFailAlloc_2635_, sizeof(void*)*5, v_hasIntCast_2627_);
v___x_2634_ = v_reuseFailAlloc_2635_;
goto v_reusejp_2633_;
}
v_reusejp_2633_:
{
return v___x_2634_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__1(lean_object* v_toPure_2637_, lean_object* v_size_2638_, lean_object* v_____r_2639_){
_start:
{
lean_object* v___x_2640_; 
v___x_2640_ = lean_apply_2(v_toPure_2637_, lean_box(0), v_size_2638_);
return v___x_2640_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__2(lean_object* v_e_2641_, lean_object* v_inst_2642_, lean_object* v_toBind_2643_, lean_object* v___f_2644_, lean_object* v_____r_2645_){
_start:
{
lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; 
v___x_2646_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
v___x_2647_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_SolverExtension_markTerm___boxed), 14, 3);
lean_closure_set(v___x_2647_, 0, lean_box(0));
lean_closure_set(v___x_2647_, 1, v___x_2646_);
lean_closure_set(v___x_2647_, 2, v_e_2641_);
v___x_2648_ = lean_apply_2(v_inst_2642_, lean_box(0), v___x_2647_);
v___x_2649_ = lean_apply_4(v_toBind_2643_, lean_box(0), lean_box(0), v___x_2648_, v___f_2644_);
return v___x_2649_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__3(lean_object* v_inst_2650_, lean_object* v_e_2651_, lean_object* v_toBind_2652_, lean_object* v___f_2653_, lean_object* v_____r_2654_){
_start:
{
lean_object* v___x_2655_; lean_object* v___x_2656_; 
v___x_2655_ = lean_apply_1(v_inst_2650_, v_e_2651_);
v___x_2656_ = lean_apply_4(v_toBind_2652_, lean_box(0), lean_box(0), v___x_2655_, v___f_2653_);
return v___x_2656_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__4(lean_object* v___f_2657_, lean_object* v___f_2658_, lean_object* v_e_2659_, lean_object* v_toPure_2660_, lean_object* v_inst_2661_, lean_object* v_toBind_2662_, lean_object* v_inst_2663_, lean_object* v_modifyRingState_2664_, lean_object* v_s_2665_){
_start:
{
lean_object* v_vars_2666_; lean_object* v_varMap_2667_; lean_object* v___x_2668_; 
v_vars_2666_ = lean_ctor_get(v_s_2665_, 0);
lean_inc_ref(v_vars_2666_);
v_varMap_2667_ = lean_ctor_get(v_s_2665_, 1);
lean_inc_ref(v_varMap_2667_);
lean_dec_ref(v_s_2665_);
lean_inc_ref(v_e_2659_);
lean_inc_ref(v___f_2658_);
lean_inc_ref(v___f_2657_);
v___x_2668_ = l_Lean_PersistentHashMap_find_x3f___redArg(v___f_2657_, v___f_2658_, v_varMap_2667_, v_e_2659_);
lean_dec_ref(v_varMap_2667_);
if (lean_obj_tag(v___x_2668_) == 1)
{
lean_object* v_val_2669_; lean_object* v___x_2670_; 
lean_dec_ref(v_vars_2666_);
lean_dec(v_modifyRingState_2664_);
lean_dec(v_inst_2663_);
lean_dec(v_toBind_2662_);
lean_dec(v_inst_2661_);
lean_dec_ref(v_e_2659_);
lean_dec_ref(v___f_2658_);
lean_dec_ref(v___f_2657_);
v_val_2669_ = lean_ctor_get(v___x_2668_, 0);
lean_inc(v_val_2669_);
lean_dec_ref_known(v___x_2668_, 1);
v___x_2670_ = lean_apply_2(v_toPure_2660_, lean_box(0), v_val_2669_);
return v___x_2670_;
}
else
{
lean_object* v_size_2671_; lean_object* v___f_2672_; lean_object* v___f_2673_; lean_object* v___f_2674_; lean_object* v___f_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; 
lean_dec(v___x_2668_);
v_size_2671_ = lean_ctor_get(v_vars_2666_, 2);
lean_inc_n(v_size_2671_, 2);
lean_dec_ref(v_vars_2666_);
lean_inc_ref_n(v_e_2659_, 2);
v___f_2672_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__0), 5, 4);
lean_closure_set(v___f_2672_, 0, v_e_2659_);
lean_closure_set(v___f_2672_, 1, v___f_2657_);
lean_closure_set(v___f_2672_, 2, v___f_2658_);
lean_closure_set(v___f_2672_, 3, v_size_2671_);
v___f_2673_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2673_, 0, v_toPure_2660_);
lean_closure_set(v___f_2673_, 1, v_size_2671_);
lean_inc_n(v_toBind_2662_, 2);
v___f_2674_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__2), 5, 4);
lean_closure_set(v___f_2674_, 0, v_e_2659_);
lean_closure_set(v___f_2674_, 1, v_inst_2661_);
lean_closure_set(v___f_2674_, 2, v_toBind_2662_);
lean_closure_set(v___f_2674_, 3, v___f_2673_);
v___f_2675_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__3), 5, 4);
lean_closure_set(v___f_2675_, 0, v_inst_2663_);
lean_closure_set(v___f_2675_, 1, v_e_2659_);
lean_closure_set(v___f_2675_, 2, v_toBind_2662_);
lean_closure_set(v___f_2675_, 3, v___f_2674_);
v___x_2676_ = lean_apply_1(v_modifyRingState_2664_, v___f_2672_);
v___x_2677_ = lean_apply_4(v_toBind_2662_, lean_box(0), lean_box(0), v___x_2676_, v___f_2675_);
return v___x_2677_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg(lean_object* v_inst_2680_, lean_object* v_inst_2681_, lean_object* v_inst_2682_, lean_object* v_inst_2683_, lean_object* v_e_2684_){
_start:
{
lean_object* v_toApplicative_2685_; lean_object* v_toBind_2686_; lean_object* v_getRingState_2687_; lean_object* v_modifyRingState_2688_; lean_object* v_toPure_2689_; lean_object* v___f_2690_; lean_object* v___f_2691_; lean_object* v___f_2692_; lean_object* v___x_2693_; 
v_toApplicative_2685_ = lean_ctor_get(v_inst_2681_, 0);
lean_inc_ref(v_toApplicative_2685_);
v_toBind_2686_ = lean_ctor_get(v_inst_2681_, 1);
lean_inc_n(v_toBind_2686_, 2);
lean_dec_ref(v_inst_2681_);
v_getRingState_2687_ = lean_ctor_get(v_inst_2682_, 0);
lean_inc(v_getRingState_2687_);
v_modifyRingState_2688_ = lean_ctor_get(v_inst_2682_, 1);
lean_inc(v_modifyRingState_2688_);
lean_dec_ref(v_inst_2682_);
v_toPure_2689_ = lean_ctor_get(v_toApplicative_2685_, 1);
lean_inc(v_toPure_2689_);
lean_dec_ref(v_toApplicative_2685_);
v___f_2690_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___closed__0));
v___f_2691_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___closed__1));
v___f_2692_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg___lam__4), 9, 8);
lean_closure_set(v___f_2692_, 0, v___f_2690_);
lean_closure_set(v___f_2692_, 1, v___f_2691_);
lean_closure_set(v___f_2692_, 2, v_e_2684_);
lean_closure_set(v___f_2692_, 3, v_toPure_2689_);
lean_closure_set(v___f_2692_, 4, v_inst_2680_);
lean_closure_set(v___f_2692_, 5, v_toBind_2686_);
lean_closure_set(v___f_2692_, 6, v_inst_2683_);
lean_closure_set(v___f_2692_, 7, v_modifyRingState_2688_);
v___x_2693_ = lean_apply_4(v_toBind_2686_, lean_box(0), lean_box(0), v_getRingState_2687_, v___f_2692_);
return v___x_2693_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkVarCore(lean_object* v_m_2694_, lean_object* v_inst_2695_, lean_object* v_inst_2696_, lean_object* v_inst_2697_, lean_object* v_inst_2698_, lean_object* v_e_2699_){
_start:
{
lean_object* v___x_2700_; 
v___x_2700_ = l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg(v_inst_2695_, v_inst_2696_, v_inst_2697_, v_inst_2698_, v_e_2699_);
return v___x_2700_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___lam__0(lean_object* v_e_2701_, lean_object* v___y_2702_, lean_object* v___y_2703_, lean_object* v___y_2704_, lean_object* v___y_2705_, lean_object* v___y_2706_, lean_object* v___y_2707_, lean_object* v___y_2708_, lean_object* v___y_2709_, lean_object* v___y_2710_, lean_object* v___y_2711_, lean_object* v___y_2712_){
_start:
{
lean_object* v___x_2714_; 
v___x_2714_ = l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg(v_e_2701_, v___y_2702_, v___y_2703_, v___y_2707_, v___y_2708_, v___y_2709_, v___y_2710_, v___y_2711_, v___y_2712_);
return v___x_2714_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___lam__0___boxed(lean_object* v_e_2715_, lean_object* v___y_2716_, lean_object* v___y_2717_, lean_object* v___y_2718_, lean_object* v___y_2719_, lean_object* v___y_2720_, lean_object* v___y_2721_, lean_object* v___y_2722_, lean_object* v___y_2723_, lean_object* v___y_2724_, lean_object* v___y_2725_, lean_object* v___y_2726_, lean_object* v___y_2727_){
_start:
{
lean_object* v_res_2728_; 
v_res_2728_ = l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___lam__0(v_e_2715_, v___y_2716_, v___y_2717_, v___y_2718_, v___y_2719_, v___y_2720_, v___y_2721_, v___y_2722_, v___y_2723_, v___y_2724_, v___y_2725_, v___y_2726_);
lean_dec(v___y_2726_);
lean_dec_ref(v___y_2725_);
lean_dec(v___y_2724_);
lean_dec_ref(v___y_2723_);
lean_dec(v___y_2722_);
lean_dec_ref(v___y_2721_);
lean_dec(v___y_2720_);
lean_dec_ref(v___y_2719_);
lean_dec(v___y_2718_);
lean_dec(v___y_2717_);
lean_dec_ref(v___y_2716_);
return v_res_2728_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2732_; lean_object* v___x_2733_; 
v___x_2732_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__0));
v___x_2733_ = l_Lean_stringToMessageData(v___x_2732_);
return v___x_2733_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0(lean_object* v___x_2734_, lean_object* v___x_2735_, lean_object* v___f_2736_, lean_object* v___x_2737_, lean_object* v___f_2738_, lean_object* v_e_2739_, lean_object* v___y_2740_, lean_object* v___y_2741_, lean_object* v___y_2742_, lean_object* v___y_2743_, lean_object* v___y_2744_, lean_object* v___y_2745_, lean_object* v___y_2746_, lean_object* v___y_2747_, lean_object* v___y_2748_, lean_object* v___y_2749_, lean_object* v___y_2750_){
_start:
{
lean_object* v___x_2752_; 
v___x_2752_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_e_2739_, v___y_2741_);
if (lean_ptr_tag(v___x_2752_) == 0)
{
lean_object* v_a_2753_; uint8_t v___x_2754_; 
v_a_2753_ = lean_ctor_get(v___x_2752_, 0);
lean_inc(v_a_2753_);
lean_dec_ref_known(v___x_2752_, 1);
v___x_2754_ = lean_unbox(v_a_2753_);
lean_dec(v_a_2753_);
if (v___x_2754_ == 0)
{
lean_object* v___x_2755_; lean_object* v___x_2756_; lean_object* v___x_2757_; lean_object* v___x_1339__overap_2758_; lean_object* v___x_2759_; 
v___x_2755_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___closed__1);
lean_inc_ref(v_e_2739_);
v___x_2756_ = l_Lean_indentExpr(v_e_2739_);
v___x_2757_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2757_, 0, v___x_2755_);
lean_ctor_set(v___x_2757_, 1, v___x_2756_);
lean_inc_ref(v___x_2734_);
v___x_1339__overap_2758_ = l_Lean_throwError___redArg(v___x_2734_, v___x_2735_, v___x_2757_);
lean_inc(v___y_2750_);
lean_inc_ref(v___y_2749_);
lean_inc(v___y_2748_);
lean_inc_ref(v___y_2747_);
lean_inc(v___y_2746_);
lean_inc_ref(v___y_2745_);
lean_inc(v___y_2744_);
lean_inc_ref(v___y_2743_);
lean_inc(v___y_2742_);
lean_inc(v___y_2741_);
lean_inc_ref(v___y_2740_);
v___x_2759_ = lean_apply_12(v___x_1339__overap_2758_, v___y_2740_, v___y_2741_, v___y_2742_, v___y_2743_, v___y_2744_, v___y_2745_, v___y_2746_, v___y_2747_, v___y_2748_, v___y_2749_, v___y_2750_, lean_box(0));
if (lean_obj_tag(v___x_2759_) == 0)
{
lean_object* v___x_1342__overap_2760_; lean_object* v___x_2761_; 
lean_dec_ref_known(v___x_2759_, 1);
v___x_1342__overap_2760_ = l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg(v___f_2736_, v___x_2734_, v___x_2737_, v___f_2738_, v_e_2739_);
lean_inc(v___y_2750_);
lean_inc_ref(v___y_2749_);
lean_inc(v___y_2748_);
lean_inc_ref(v___y_2747_);
lean_inc(v___y_2746_);
lean_inc_ref(v___y_2745_);
lean_inc(v___y_2744_);
lean_inc_ref(v___y_2743_);
lean_inc(v___y_2742_);
lean_inc(v___y_2741_);
lean_inc_ref(v___y_2740_);
v___x_2761_ = lean_apply_12(v___x_1342__overap_2760_, v___y_2740_, v___y_2741_, v___y_2742_, v___y_2743_, v___y_2744_, v___y_2745_, v___y_2746_, v___y_2747_, v___y_2748_, v___y_2749_, v___y_2750_, lean_box(0));
return v___x_2761_;
}
else
{
lean_object* v_a_2762_; lean_object* v___x_2764_; uint8_t v_isShared_2765_; uint8_t v_isSharedCheck_2769_; 
lean_dec_ref(v_e_2739_);
lean_dec_ref(v___f_2738_);
lean_dec_ref(v___x_2737_);
lean_dec(v___f_2736_);
lean_dec_ref(v___x_2734_);
v_a_2762_ = lean_ctor_get(v___x_2759_, 0);
v_isSharedCheck_2769_ = !lean_is_exclusive(v___x_2759_);
if (v_isSharedCheck_2769_ == 0)
{
v___x_2764_ = v___x_2759_;
v_isShared_2765_ = v_isSharedCheck_2769_;
goto v_resetjp_2763_;
}
else
{
lean_inc(v_a_2762_);
lean_dec(v___x_2759_);
v___x_2764_ = lean_box(0);
v_isShared_2765_ = v_isSharedCheck_2769_;
goto v_resetjp_2763_;
}
v_resetjp_2763_:
{
lean_object* v___x_2767_; 
if (v_isShared_2765_ == 0)
{
v___x_2767_ = v___x_2764_;
goto v_reusejp_2766_;
}
else
{
lean_object* v_reuseFailAlloc_2768_; 
v_reuseFailAlloc_2768_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2768_, 0, v_a_2762_);
v___x_2767_ = v_reuseFailAlloc_2768_;
goto v_reusejp_2766_;
}
v_reusejp_2766_:
{
return v___x_2767_;
}
}
}
}
else
{
lean_object* v___x_1346__overap_2770_; lean_object* v___x_2771_; 
lean_dec_ref(v___x_2735_);
v___x_1346__overap_2770_ = l_Lean_Meta_Grind_Arith_CommRing_mkVarCore___redArg(v___f_2736_, v___x_2734_, v___x_2737_, v___f_2738_, v_e_2739_);
lean_inc(v___y_2750_);
lean_inc_ref(v___y_2749_);
lean_inc(v___y_2748_);
lean_inc_ref(v___y_2747_);
lean_inc(v___y_2746_);
lean_inc_ref(v___y_2745_);
lean_inc(v___y_2744_);
lean_inc_ref(v___y_2743_);
lean_inc(v___y_2742_);
lean_inc(v___y_2741_);
lean_inc_ref(v___y_2740_);
v___x_2771_ = lean_apply_12(v___x_1346__overap_2770_, v___y_2740_, v___y_2741_, v___y_2742_, v___y_2743_, v___y_2744_, v___y_2745_, v___y_2746_, v___y_2747_, v___y_2748_, v___y_2749_, v___y_2750_, lean_box(0));
return v___x_2771_;
}
}
else
{
lean_object* v_a_2772_; lean_object* v___x_2774_; uint8_t v_isShared_2775_; uint8_t v_isSharedCheck_2779_; 
lean_dec_ref(v_e_2739_);
lean_dec_ref(v___f_2738_);
lean_dec_ref(v___x_2737_);
lean_dec(v___f_2736_);
lean_dec_ref(v___x_2735_);
lean_dec_ref(v___x_2734_);
v_a_2772_ = lean_ctor_get(v___x_2752_, 0);
v_isSharedCheck_2779_ = !lean_is_exclusive(v___x_2752_);
if (v_isSharedCheck_2779_ == 0)
{
v___x_2774_ = v___x_2752_;
v_isShared_2775_ = v_isSharedCheck_2779_;
goto v_resetjp_2773_;
}
else
{
lean_inc(v_a_2772_);
lean_dec(v___x_2752_);
v___x_2774_ = lean_box(0);
v_isShared_2775_ = v_isSharedCheck_2779_;
goto v_resetjp_2773_;
}
v_resetjp_2773_:
{
lean_object* v___x_2777_; 
if (v_isShared_2775_ == 0)
{
v___x_2777_ = v___x_2774_;
goto v_reusejp_2776_;
}
else
{
lean_object* v_reuseFailAlloc_2778_; 
v_reuseFailAlloc_2778_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2778_, 0, v_a_2772_);
v___x_2777_ = v_reuseFailAlloc_2778_;
goto v_reusejp_2776_;
}
v_reusejp_2776_:
{
return v___x_2777_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___boxed(lean_object** _args){
lean_object* v___x_2780_ = _args[0];
lean_object* v___x_2781_ = _args[1];
lean_object* v___f_2782_ = _args[2];
lean_object* v___x_2783_ = _args[3];
lean_object* v___f_2784_ = _args[4];
lean_object* v_e_2785_ = _args[5];
lean_object* v___y_2786_ = _args[6];
lean_object* v___y_2787_ = _args[7];
lean_object* v___y_2788_ = _args[8];
lean_object* v___y_2789_ = _args[9];
lean_object* v___y_2790_ = _args[10];
lean_object* v___y_2791_ = _args[11];
lean_object* v___y_2792_ = _args[12];
lean_object* v___y_2793_ = _args[13];
lean_object* v___y_2794_ = _args[14];
lean_object* v___y_2795_ = _args[15];
lean_object* v___y_2796_ = _args[16];
lean_object* v___y_2797_ = _args[17];
_start:
{
lean_object* v_res_2798_; 
v_res_2798_ = l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0(v___x_2780_, v___x_2781_, v___f_2782_, v___x_2783_, v___f_2784_, v_e_2785_, v___y_2786_, v___y_2787_, v___y_2788_, v___y_2789_, v___y_2790_, v___y_2791_, v___y_2792_, v___y_2793_, v___y_2794_, v___y_2795_, v___y_2796_);
lean_dec(v___y_2796_);
lean_dec_ref(v___y_2795_);
lean_dec(v___y_2794_);
lean_dec_ref(v___y_2793_);
lean_dec(v___y_2792_);
lean_dec_ref(v___y_2791_);
lean_dec(v___y_2790_);
lean_dec_ref(v___y_2789_);
lean_dec(v___y_2788_);
lean_dec(v___y_2787_);
lean_dec_ref(v___y_2786_);
return v_res_2798_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__0(void){
_start:
{
lean_object* v___x_2799_; 
v___x_2799_ = l_instMonadEIO___redArg();
return v___x_2799_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__1(void){
_start:
{
lean_object* v___x_2800_; lean_object* v___x_2801_; 
v___x_2800_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__0, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__0_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__0);
v___x_2801_ = l_StateRefT_x27_instMonad___redArg(v___x_2800_);
return v___x_2801_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__7(void){
_start:
{
lean_object* v___x_2807_; lean_object* v___f_2808_; 
v___x_2807_ = l_Lean_instMonadExceptOfExceptionCoreM;
v___f_2808_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2808_, 0, v___x_2807_);
return v___f_2808_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__8(void){
_start:
{
lean_object* v___x_2809_; lean_object* v___f_2810_; 
v___x_2809_ = l_Lean_instMonadExceptOfExceptionCoreM;
v___f_2810_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2810_, 0, v___x_2809_);
return v___f_2810_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9(void){
_start:
{
lean_object* v___f_2811_; lean_object* v___f_2812_; lean_object* v___x_2813_; 
v___f_2811_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__8, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__8_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__8);
v___f_2812_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__7, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__7_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__7);
v___x_2813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2813_, 0, v___f_2812_);
lean_ctor_set(v___x_2813_, 1, v___f_2811_);
return v___x_2813_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__10(void){
_start:
{
lean_object* v___x_2814_; lean_object* v___f_2815_; 
v___x_2814_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9);
v___f_2815_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2815_, 0, v___x_2814_);
return v___f_2815_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__11(void){
_start:
{
lean_object* v___x_2816_; lean_object* v___f_2817_; 
v___x_2816_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__9);
v___f_2817_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2817_, 0, v___x_2816_);
return v___f_2817_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12(void){
_start:
{
lean_object* v___f_2818_; lean_object* v___f_2819_; lean_object* v___x_2820_; 
v___f_2818_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__11, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__11_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__11);
v___f_2819_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__10, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__10_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__10);
v___x_2820_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2820_, 0, v___f_2819_);
lean_ctor_set(v___x_2820_, 1, v___f_2818_);
return v___x_2820_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__13(void){
_start:
{
lean_object* v___x_2821_; lean_object* v___f_2822_; 
v___x_2821_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12);
v___f_2822_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2822_, 0, v___x_2821_);
return v___f_2822_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__14(void){
_start:
{
lean_object* v___x_2823_; lean_object* v___f_2824_; 
v___x_2823_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__12);
v___f_2824_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2824_, 0, v___x_2823_);
return v___f_2824_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15(void){
_start:
{
lean_object* v___f_2825_; lean_object* v___f_2826_; lean_object* v___x_2827_; 
v___f_2825_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__14, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__14_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__14);
v___f_2826_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__13, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__13_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__13);
v___x_2827_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2827_, 0, v___f_2826_);
lean_ctor_set(v___x_2827_, 1, v___f_2825_);
return v___x_2827_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__16(void){
_start:
{
lean_object* v___x_2828_; lean_object* v___f_2829_; 
v___x_2828_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15);
v___f_2829_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2829_, 0, v___x_2828_);
return v___f_2829_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__17(void){
_start:
{
lean_object* v___x_2830_; lean_object* v___f_2831_; 
v___x_2830_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__15);
v___f_2831_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2831_, 0, v___x_2830_);
return v___f_2831_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18(void){
_start:
{
lean_object* v___f_2832_; lean_object* v___f_2833_; lean_object* v___x_2834_; 
v___f_2832_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__17, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__17_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__17);
v___f_2833_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__16, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__16_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__16);
v___x_2834_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2834_, 0, v___f_2833_);
lean_ctor_set(v___x_2834_, 1, v___f_2832_);
return v___x_2834_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__19(void){
_start:
{
lean_object* v___x_2835_; lean_object* v___f_2836_; 
v___x_2835_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18);
v___f_2836_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2836_, 0, v___x_2835_);
return v___f_2836_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__20(void){
_start:
{
lean_object* v___x_2837_; lean_object* v___f_2838_; 
v___x_2837_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__18);
v___f_2838_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2838_, 0, v___x_2837_);
return v___f_2838_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21(void){
_start:
{
lean_object* v___f_2839_; lean_object* v___f_2840_; lean_object* v___x_2841_; 
v___f_2839_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__20, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__20_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__20);
v___f_2840_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__19, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__19_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__19);
v___x_2841_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2841_, 0, v___f_2840_);
lean_ctor_set(v___x_2841_, 1, v___f_2839_);
return v___x_2841_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__22(void){
_start:
{
lean_object* v___x_2842_; lean_object* v___f_2843_; 
v___x_2842_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21);
v___f_2843_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2843_, 0, v___x_2842_);
return v___f_2843_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__23(void){
_start:
{
lean_object* v___x_2844_; lean_object* v___f_2845_; 
v___x_2844_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__21);
v___f_2845_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2845_, 0, v___x_2844_);
return v___f_2845_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24(void){
_start:
{
lean_object* v___f_2846_; lean_object* v___f_2847_; lean_object* v___x_2848_; 
v___f_2846_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__23, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__23_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__23);
v___f_2847_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__22, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__22_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__22);
v___x_2848_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2848_, 0, v___f_2847_);
lean_ctor_set(v___x_2848_, 1, v___f_2846_);
return v___x_2848_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__25(void){
_start:
{
lean_object* v___x_2849_; lean_object* v___f_2850_; 
v___x_2849_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24);
v___f_2850_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2850_, 0, v___x_2849_);
return v___f_2850_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__26(void){
_start:
{
lean_object* v___x_2851_; lean_object* v___f_2852_; 
v___x_2851_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__24);
v___f_2852_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2852_, 0, v___x_2851_);
return v___f_2852_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27(void){
_start:
{
lean_object* v___f_2853_; lean_object* v___f_2854_; lean_object* v___x_2855_; 
v___f_2853_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__26, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__26_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__26);
v___f_2854_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__25, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__25_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__25);
v___x_2855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2855_, 0, v___f_2854_);
lean_ctor_set(v___x_2855_, 1, v___f_2853_);
return v___x_2855_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__28(void){
_start:
{
lean_object* v___x_2856_; lean_object* v___f_2857_; 
v___x_2856_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27);
v___f_2857_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2857_, 0, v___x_2856_);
return v___f_2857_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__29(void){
_start:
{
lean_object* v___x_2858_; lean_object* v___f_2859_; 
v___x_2858_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__27);
v___f_2859_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2859_, 0, v___x_2858_);
return v___f_2859_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30(void){
_start:
{
lean_object* v___f_2860_; lean_object* v___f_2861_; lean_object* v___x_2862_; 
v___f_2860_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__29, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__29_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__29);
v___f_2861_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__28, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__28_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__28);
v___x_2862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2862_, 0, v___f_2861_);
lean_ctor_set(v___x_2862_, 1, v___f_2860_);
return v___x_2862_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__31(void){
_start:
{
lean_object* v___x_2863_; lean_object* v___f_2864_; 
v___x_2863_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30);
v___f_2864_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2864_, 0, v___x_2863_);
return v___f_2864_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__32(void){
_start:
{
lean_object* v___x_2865_; lean_object* v___f_2866_; 
v___x_2865_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__30);
v___f_2866_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2866_, 0, v___x_2865_);
return v___f_2866_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__33(void){
_start:
{
lean_object* v___f_2867_; lean_object* v___f_2868_; lean_object* v___x_2869_; 
v___f_2867_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__32, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__32_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__32);
v___f_2868_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__31, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__31_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__31);
v___x_2869_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2869_, 0, v___f_2868_);
lean_ctor_set(v___x_2869_, 1, v___f_2867_);
return v___x_2869_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__37(void){
_start:
{
lean_object* v___x_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; lean_object* v___x_2876_; 
v___x_2873_ = l_Lean_Core_instMonadQuotationCoreM;
v___x_2874_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36));
v___x_2875_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__35));
v___x_2876_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_2875_, v___x_2874_, v___x_2873_);
return v___x_2876_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__38(void){
_start:
{
lean_object* v___x_2877_; lean_object* v___f_2878_; lean_object* v___f_2879_; lean_object* v___x_2880_; 
v___x_2877_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__37, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__37_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__37);
v___f_2878_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2879_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__34));
v___x_2880_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2879_, v___f_2878_, v___x_2877_);
return v___x_2880_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__39(void){
_start:
{
lean_object* v___x_2881_; lean_object* v___x_2882_; lean_object* v___x_2883_; lean_object* v___x_2884_; 
v___x_2881_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__38, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__38_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__38);
v___x_2882_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36));
v___x_2883_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__35));
v___x_2884_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_2883_, v___x_2882_, v___x_2881_);
return v___x_2884_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__40(void){
_start:
{
lean_object* v___x_2885_; lean_object* v___f_2886_; lean_object* v___f_2887_; lean_object* v___x_2888_; 
v___x_2885_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__39, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__39_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__39);
v___f_2886_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2887_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__34));
v___x_2888_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2887_, v___f_2886_, v___x_2885_);
return v___x_2888_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__41(void){
_start:
{
lean_object* v___x_2889_; lean_object* v___x_2890_; lean_object* v___x_2891_; lean_object* v___x_2892_; 
v___x_2889_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__40, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__40_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__40);
v___x_2890_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36));
v___x_2891_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__35));
v___x_2892_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_2891_, v___x_2890_, v___x_2889_);
return v___x_2892_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__42(void){
_start:
{
lean_object* v___x_2893_; lean_object* v___f_2894_; lean_object* v___f_2895_; lean_object* v___x_2896_; 
v___x_2893_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__41, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__41_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__41);
v___f_2894_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2895_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__34));
v___x_2896_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2895_, v___f_2894_, v___x_2893_);
return v___x_2896_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__43(void){
_start:
{
lean_object* v___x_2897_; lean_object* v___f_2898_; lean_object* v___f_2899_; lean_object* v___x_2900_; 
v___x_2897_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__42, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__42_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__42);
v___f_2898_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2899_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__34));
v___x_2900_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2899_, v___f_2898_, v___x_2897_);
return v___x_2900_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__44(void){
_start:
{
lean_object* v___x_2901_; lean_object* v___x_2902_; lean_object* v___x_2903_; lean_object* v___x_2904_; 
v___x_2901_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__43, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__43_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__43);
v___x_2902_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36));
v___x_2903_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__35));
v___x_2904_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_2903_, v___x_2902_, v___x_2901_);
return v___x_2904_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__45(void){
_start:
{
lean_object* v___x_2905_; lean_object* v___f_2906_; lean_object* v___f_2907_; lean_object* v___x_2908_; 
v___x_2905_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__44, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__44_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__44);
v___f_2906_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2907_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__34));
v___x_2908_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2907_, v___f_2906_, v___x_2905_);
return v___x_2908_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__48(void){
_start:
{
lean_object* v___x_2913_; lean_object* v___x_2914_; lean_object* v___f_2915_; 
v___x_2913_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36));
v___x_2914_ = l_Lean_Meta_instAddMessageContextMetaM;
v___f_2915_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2915_, 0, v___x_2914_);
lean_closure_set(v___f_2915_, 1, v___x_2913_);
return v___f_2915_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__49(void){
_start:
{
lean_object* v___f_2916_; lean_object* v___f_2917_; lean_object* v___f_2918_; 
v___f_2916_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2917_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__48, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__48_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__48);
v___f_2918_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2918_, 0, v___f_2917_);
lean_closure_set(v___f_2918_, 1, v___f_2916_);
return v___f_2918_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__50(void){
_start:
{
lean_object* v___x_2919_; lean_object* v___f_2920_; lean_object* v___f_2921_; 
v___x_2919_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36));
v___f_2920_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__49, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__49_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__49);
v___f_2921_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2921_, 0, v___f_2920_);
lean_closure_set(v___f_2921_, 1, v___x_2919_);
return v___f_2921_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__51(void){
_start:
{
lean_object* v___f_2922_; lean_object* v___f_2923_; lean_object* v___f_2924_; 
v___f_2922_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2923_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__50, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__50_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__50);
v___f_2924_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2924_, 0, v___f_2923_);
lean_closure_set(v___f_2924_, 1, v___f_2922_);
return v___f_2924_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__52(void){
_start:
{
lean_object* v___f_2925_; lean_object* v___f_2926_; lean_object* v___f_2927_; 
v___f_2925_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2926_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__51, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__51_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__51);
v___f_2927_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2927_, 0, v___f_2926_);
lean_closure_set(v___f_2927_, 1, v___f_2925_);
return v___f_2927_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__53(void){
_start:
{
lean_object* v___x_2928_; lean_object* v___f_2929_; lean_object* v___f_2930_; 
v___x_2928_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__36));
v___f_2929_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__52, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__52_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__52);
v___f_2930_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2930_, 0, v___f_2929_);
lean_closure_set(v___f_2930_, 1, v___x_2928_);
return v___f_2930_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__54(void){
_start:
{
lean_object* v___f_2931_; lean_object* v___f_2932_; lean_object* v___f_2933_; 
v___f_2931_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__6));
v___f_2932_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__53, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__53_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__53);
v___f_2933_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2933_, 0, v___f_2932_);
lean_closure_set(v___f_2933_, 1, v___f_2931_);
return v___f_2933_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM(void){
_start:
{
lean_object* v___x_2934_; lean_object* v_toApplicative_2935_; lean_object* v_toFunctor_2936_; lean_object* v_toSeq_2937_; lean_object* v_toSeqLeft_2938_; lean_object* v_toSeqRight_2939_; lean_object* v___f_2940_; lean_object* v___f_2941_; lean_object* v___f_2942_; lean_object* v___f_2943_; lean_object* v___x_2944_; lean_object* v___f_2945_; lean_object* v___f_2946_; lean_object* v___f_2947_; lean_object* v___x_2948_; lean_object* v___x_2949_; lean_object* v___x_2950_; lean_object* v_toApplicative_2951_; lean_object* v___x_2953_; uint8_t v_isShared_2954_; uint8_t v_isSharedCheck_3004_; 
v___x_2934_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__1);
v_toApplicative_2935_ = lean_ctor_get(v___x_2934_, 0);
v_toFunctor_2936_ = lean_ctor_get(v_toApplicative_2935_, 0);
v_toSeq_2937_ = lean_ctor_get(v_toApplicative_2935_, 2);
v_toSeqLeft_2938_ = lean_ctor_get(v_toApplicative_2935_, 3);
v_toSeqRight_2939_ = lean_ctor_get(v_toApplicative_2935_, 4);
v___f_2940_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__2));
v___f_2941_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__3));
lean_inc_ref_n(v_toFunctor_2936_, 2);
v___f_2942_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2942_, 0, v_toFunctor_2936_);
v___f_2943_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2943_, 0, v_toFunctor_2936_);
v___x_2944_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2944_, 0, v___f_2942_);
lean_ctor_set(v___x_2944_, 1, v___f_2943_);
lean_inc(v_toSeqRight_2939_);
v___f_2945_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2945_, 0, v_toSeqRight_2939_);
lean_inc(v_toSeqLeft_2938_);
v___f_2946_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2946_, 0, v_toSeqLeft_2938_);
lean_inc(v_toSeq_2937_);
v___f_2947_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2947_, 0, v_toSeq_2937_);
v___x_2948_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2948_, 0, v___x_2944_);
lean_ctor_set(v___x_2948_, 1, v___f_2940_);
lean_ctor_set(v___x_2948_, 2, v___f_2947_);
lean_ctor_set(v___x_2948_, 3, v___f_2946_);
lean_ctor_set(v___x_2948_, 4, v___f_2945_);
v___x_2949_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2949_, 0, v___x_2948_);
lean_ctor_set(v___x_2949_, 1, v___f_2941_);
v___x_2950_ = l_StateRefT_x27_instMonad___redArg(v___x_2949_);
v_toApplicative_2951_ = lean_ctor_get(v___x_2950_, 0);
v_isSharedCheck_3004_ = !lean_is_exclusive(v___x_2950_);
if (v_isSharedCheck_3004_ == 0)
{
lean_object* v_unused_3005_; 
v_unused_3005_ = lean_ctor_get(v___x_2950_, 1);
lean_dec(v_unused_3005_);
v___x_2953_ = v___x_2950_;
v_isShared_2954_ = v_isSharedCheck_3004_;
goto v_resetjp_2952_;
}
else
{
lean_inc(v_toApplicative_2951_);
lean_dec(v___x_2950_);
v___x_2953_ = lean_box(0);
v_isShared_2954_ = v_isSharedCheck_3004_;
goto v_resetjp_2952_;
}
v_resetjp_2952_:
{
lean_object* v_toFunctor_2955_; lean_object* v_toSeq_2956_; lean_object* v_toSeqLeft_2957_; lean_object* v_toSeqRight_2958_; lean_object* v___x_2960_; uint8_t v_isShared_2961_; uint8_t v_isSharedCheck_3002_; 
v_toFunctor_2955_ = lean_ctor_get(v_toApplicative_2951_, 0);
v_toSeq_2956_ = lean_ctor_get(v_toApplicative_2951_, 2);
v_toSeqLeft_2957_ = lean_ctor_get(v_toApplicative_2951_, 3);
v_toSeqRight_2958_ = lean_ctor_get(v_toApplicative_2951_, 4);
v_isSharedCheck_3002_ = !lean_is_exclusive(v_toApplicative_2951_);
if (v_isSharedCheck_3002_ == 0)
{
lean_object* v_unused_3003_; 
v_unused_3003_ = lean_ctor_get(v_toApplicative_2951_, 1);
lean_dec(v_unused_3003_);
v___x_2960_ = v_toApplicative_2951_;
v_isShared_2961_ = v_isSharedCheck_3002_;
goto v_resetjp_2959_;
}
else
{
lean_inc(v_toSeqRight_2958_);
lean_inc(v_toSeqLeft_2957_);
lean_inc(v_toSeq_2956_);
lean_inc(v_toFunctor_2955_);
lean_dec(v_toApplicative_2951_);
v___x_2960_ = lean_box(0);
v_isShared_2961_ = v_isSharedCheck_3002_;
goto v_resetjp_2959_;
}
v_resetjp_2959_:
{
lean_object* v___f_2962_; lean_object* v___f_2963_; lean_object* v___f_2964_; lean_object* v___f_2965_; lean_object* v___x_2966_; lean_object* v___f_2967_; lean_object* v___f_2968_; lean_object* v___f_2969_; lean_object* v___x_2971_; 
v___f_2962_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__4));
v___f_2963_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__5));
lean_inc_ref(v_toFunctor_2955_);
v___f_2964_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2964_, 0, v_toFunctor_2955_);
v___f_2965_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2965_, 0, v_toFunctor_2955_);
v___x_2966_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2966_, 0, v___f_2964_);
lean_ctor_set(v___x_2966_, 1, v___f_2965_);
v___f_2967_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2967_, 0, v_toSeqRight_2958_);
v___f_2968_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2968_, 0, v_toSeqLeft_2957_);
v___f_2969_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2969_, 0, v_toSeq_2956_);
if (v_isShared_2961_ == 0)
{
lean_ctor_set(v___x_2960_, 4, v___f_2967_);
lean_ctor_set(v___x_2960_, 3, v___f_2968_);
lean_ctor_set(v___x_2960_, 2, v___f_2969_);
lean_ctor_set(v___x_2960_, 1, v___f_2962_);
lean_ctor_set(v___x_2960_, 0, v___x_2966_);
v___x_2971_ = v___x_2960_;
goto v_reusejp_2970_;
}
else
{
lean_object* v_reuseFailAlloc_3001_; 
v_reuseFailAlloc_3001_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3001_, 0, v___x_2966_);
lean_ctor_set(v_reuseFailAlloc_3001_, 1, v___f_2962_);
lean_ctor_set(v_reuseFailAlloc_3001_, 2, v___f_2969_);
lean_ctor_set(v_reuseFailAlloc_3001_, 3, v___f_2968_);
lean_ctor_set(v_reuseFailAlloc_3001_, 4, v___f_2967_);
v___x_2971_ = v_reuseFailAlloc_3001_;
goto v_reusejp_2970_;
}
v_reusejp_2970_:
{
lean_object* v___x_2973_; 
if (v_isShared_2954_ == 0)
{
lean_ctor_set(v___x_2953_, 1, v___f_2963_);
lean_ctor_set(v___x_2953_, 0, v___x_2971_);
v___x_2973_ = v___x_2953_;
goto v_reusejp_2972_;
}
else
{
lean_object* v_reuseFailAlloc_3000_; 
v_reuseFailAlloc_3000_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3000_, 0, v___x_2971_);
lean_ctor_set(v_reuseFailAlloc_3000_, 1, v___f_2963_);
v___x_2973_ = v_reuseFailAlloc_3000_;
goto v_reusejp_2972_;
}
v_reusejp_2972_:
{
lean_object* v___x_2974_; lean_object* v___x_2975_; lean_object* v___x_2976_; lean_object* v___x_2977_; lean_object* v___x_2978_; lean_object* v___x_2979_; lean_object* v___x_2980_; lean_object* v___x_2981_; lean_object* v_toApplicative_2982_; lean_object* v_toBind_2983_; lean_object* v_getCommRingState_2984_; lean_object* v_modifyCommRingState_2985_; lean_object* v_toPure_2986_; lean_object* v___f_2987_; lean_object* v___f_2988_; lean_object* v___x_2989_; lean_object* v___x_2990_; lean_object* v___x_2991_; lean_object* v___x_2992_; lean_object* v_toMonadRef_2993_; lean_object* v___f_2994_; lean_object* v___f_2995_; lean_object* v___f_2996_; lean_object* v___x_2997_; lean_object* v___x_2998_; lean_object* v___f_2999_; 
v___x_2974_ = l_StateRefT_x27_instMonad___redArg(v___x_2973_);
v___x_2975_ = l_ReaderT_instMonad___redArg(v___x_2974_);
v___x_2976_ = l_StateRefT_x27_instMonad___redArg(v___x_2975_);
v___x_2977_ = l_ReaderT_instMonad___redArg(v___x_2976_);
v___x_2978_ = l_ReaderT_instMonad___redArg(v___x_2977_);
v___x_2979_ = l_StateRefT_x27_instMonad___redArg(v___x_2978_);
v___x_2980_ = l_ReaderT_instMonad___redArg(v___x_2979_);
v___x_2981_ = l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateRingM;
v_toApplicative_2982_ = lean_ctor_get(v___x_2980_, 0);
v_toBind_2983_ = lean_ctor_get(v___x_2980_, 1);
v_getCommRingState_2984_ = lean_ctor_get(v___x_2981_, 0);
v_modifyCommRingState_2985_ = lean_ctor_get(v___x_2981_, 1);
v_toPure_2986_ = lean_ctor_get(v_toApplicative_2982_, 1);
lean_inc(v_modifyCommRingState_2985_);
v___f_2987_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadOfMonadCommRingState___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2987_, 0, v_modifyCommRingState_2985_);
lean_inc(v_toPure_2986_);
v___f_2988_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadOfMonadCommRingState___redArg___lam__2), 2, 1);
lean_closure_set(v___f_2988_, 0, v_toPure_2986_);
lean_inc(v_toBind_2983_);
lean_inc(v_getCommRingState_2984_);
v___x_2989_ = lean_apply_4(v_toBind_2983_, lean_box(0), lean_box(0), v_getCommRingState_2984_, v___f_2988_);
v___x_2990_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2990_, 0, v___x_2989_);
lean_ctor_set(v___x_2990_, 1, v___f_2987_);
v___x_2991_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__33, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__33_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__33);
v___x_2992_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__45, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__45_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__45);
v_toMonadRef_2993_ = lean_ctor_get(v___x_2992_, 0);
v___f_2994_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__47));
v___f_2995_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___closed__0));
v___f_2996_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__54, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__54_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___closed__54);
lean_inc_ref(v___x_2980_);
v___x_2997_ = l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg(v___f_2996_, v___x_2980_);
lean_inc_ref(v_toMonadRef_2993_);
v___x_2998_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2998_, 0, v___x_2991_);
lean_ctor_set(v___x_2998_, 1, v_toMonadRef_2993_);
lean_ctor_set(v___x_2998_, 2, v___x_2997_);
v___f_2999_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___boxed), 18, 5);
lean_closure_set(v___f_2999_, 0, v___x_2980_);
lean_closure_set(v___f_2999_, 1, v___x_2998_);
lean_closure_set(v___f_2999_, 2, v___f_2994_);
lean_closure_set(v___f_2999_, 3, v___x_2990_);
lean_closure_set(v___f_2999_, 4, v___f_2995_);
return v___f_2999_;
}
}
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__0(void){
_start:
{
lean_object* v___x_3006_; lean_object* v_n_3007_; 
v___x_3006_ = lean_unsigned_to_nat(1u);
v_n_3007_ = l_Lean_mkRawNatLit(v___x_3006_);
return v_n_3007_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg(lean_object* v_u_3021_, lean_object* v_type_3022_, lean_object* v_semiringInst_3023_, lean_object* v_a_3024_, lean_object* v_a_3025_, lean_object* v_a_3026_, lean_object* v_a_3027_, lean_object* v_a_3028_, lean_object* v_a_3029_){
_start:
{
lean_object* v_n_3031_; lean_object* v___x_3032_; lean_object* v___x_3033_; lean_object* v___x_3034_; lean_object* v___x_3035_; lean_object* v_ofNatInst_3036_; lean_object* v___x_3037_; lean_object* v___x_3038_; lean_object* v___x_3039_; lean_object* v___x_3040_; 
v_n_3031_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__0);
v___x_3032_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__5));
v___x_3033_ = lean_box(0);
v___x_3034_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3034_, 0, v_u_3021_);
lean_ctor_set(v___x_3034_, 1, v___x_3033_);
lean_inc_ref(v___x_3034_);
v___x_3035_ = l_Lean_mkConst(v___x_3032_, v___x_3034_);
lean_inc_ref(v_type_3022_);
v_ofNatInst_3036_ = l_Lean_mkApp3(v___x_3035_, v_type_3022_, v_semiringInst_3023_, v_n_3031_);
v___x_3037_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___closed__7));
v___x_3038_ = l_Lean_mkConst(v___x_3037_, v___x_3034_);
v___x_3039_ = l_Lean_mkApp3(v___x_3038_, v_type_3022_, v_n_3031_, v_ofNatInst_3036_);
v___x_3040_ = l_Lean_Meta_Sym_canon(v___x_3039_, v_a_3024_, v_a_3025_, v_a_3026_, v_a_3027_, v_a_3028_, v_a_3029_);
if (lean_ptr_tag(v___x_3040_) == 0)
{
lean_object* v_a_3041_; lean_object* v___x_3042_; 
v_a_3041_ = lean_ctor_get(v___x_3040_, 0);
lean_inc(v_a_3041_);
lean_dec_ref_known(v___x_3040_, 1);
v___x_3042_ = l_Lean_Meta_Sym_shareCommon(v_a_3041_, v_a_3024_, v_a_3025_, v_a_3026_, v_a_3027_, v_a_3028_, v_a_3029_);
return v___x_3042_;
}
else
{
return v___x_3040_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg___boxed(lean_object* v_u_3043_, lean_object* v_type_3044_, lean_object* v_semiringInst_3045_, lean_object* v_a_3046_, lean_object* v_a_3047_, lean_object* v_a_3048_, lean_object* v_a_3049_, lean_object* v_a_3050_, lean_object* v_a_3051_, lean_object* v_a_3052_){
_start:
{
lean_object* v_res_3053_; 
v_res_3053_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg(v_u_3043_, v_type_3044_, v_semiringInst_3045_, v_a_3046_, v_a_3047_, v_a_3048_, v_a_3049_, v_a_3050_, v_a_3051_);
lean_dec(v_a_3051_);
lean_dec_ref(v_a_3050_);
lean_dec(v_a_3049_);
lean_dec_ref(v_a_3048_);
lean_dec(v_a_3047_);
lean_dec_ref(v_a_3046_);
return v_res_3053_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne(lean_object* v_u_3054_, lean_object* v_type_3055_, lean_object* v_semiringInst_3056_, lean_object* v_a_3057_, lean_object* v_a_3058_, lean_object* v_a_3059_, lean_object* v_a_3060_, lean_object* v_a_3061_, lean_object* v_a_3062_, lean_object* v_a_3063_, lean_object* v_a_3064_, lean_object* v_a_3065_, lean_object* v_a_3066_, lean_object* v_a_3067_){
_start:
{
lean_object* v___x_3069_; 
v___x_3069_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg(v_u_3054_, v_type_3055_, v_semiringInst_3056_, v_a_3062_, v_a_3063_, v_a_3064_, v_a_3065_, v_a_3066_, v_a_3067_);
return v___x_3069_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___boxed(lean_object* v_u_3070_, lean_object* v_type_3071_, lean_object* v_semiringInst_3072_, lean_object* v_a_3073_, lean_object* v_a_3074_, lean_object* v_a_3075_, lean_object* v_a_3076_, lean_object* v_a_3077_, lean_object* v_a_3078_, lean_object* v_a_3079_, lean_object* v_a_3080_, lean_object* v_a_3081_, lean_object* v_a_3082_, lean_object* v_a_3083_, lean_object* v_a_3084_){
_start:
{
lean_object* v_res_3085_; 
v_res_3085_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne(v_u_3070_, v_type_3071_, v_semiringInst_3072_, v_a_3073_, v_a_3074_, v_a_3075_, v_a_3076_, v_a_3077_, v_a_3078_, v_a_3079_, v_a_3080_, v_a_3081_, v_a_3082_, v_a_3083_);
lean_dec(v_a_3083_);
lean_dec_ref(v_a_3082_);
lean_dec(v_a_3081_);
lean_dec_ref(v_a_3080_);
lean_dec(v_a_3079_);
lean_dec_ref(v_a_3078_);
lean_dec(v_a_3077_);
lean_dec_ref(v_a_3076_);
lean_dec(v_a_3075_);
lean_dec(v_a_3074_);
lean_dec_ref(v_a_3073_);
return v_res_3085_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getOne___lam__0(lean_object* v_a_3086_, lean_object* v_s_3087_){
_start:
{
lean_object* v_toRing_3088_; lean_object* v_invFn_x3f_3089_; lean_object* v_divFn_x3f_3090_; lean_object* v_zpowFn_x3f_3091_; lean_object* v_semiringId_x3f_3092_; lean_object* v_commSemiringInst_3093_; lean_object* v_commRingInst_3094_; lean_object* v_noZeroDivInst_x3f_3095_; lean_object* v_fieldInst_x3f_3096_; lean_object* v_powIdentityInst_x3f_3097_; lean_object* v___x_3099_; uint8_t v_isShared_3100_; uint8_t v_isSharedCheck_3129_; 
v_toRing_3088_ = lean_ctor_get(v_s_3087_, 0);
v_invFn_x3f_3089_ = lean_ctor_get(v_s_3087_, 1);
v_divFn_x3f_3090_ = lean_ctor_get(v_s_3087_, 2);
v_zpowFn_x3f_3091_ = lean_ctor_get(v_s_3087_, 3);
v_semiringId_x3f_3092_ = lean_ctor_get(v_s_3087_, 4);
v_commSemiringInst_3093_ = lean_ctor_get(v_s_3087_, 5);
v_commRingInst_3094_ = lean_ctor_get(v_s_3087_, 6);
v_noZeroDivInst_x3f_3095_ = lean_ctor_get(v_s_3087_, 7);
v_fieldInst_x3f_3096_ = lean_ctor_get(v_s_3087_, 8);
v_powIdentityInst_x3f_3097_ = lean_ctor_get(v_s_3087_, 9);
v_isSharedCheck_3129_ = !lean_is_exclusive(v_s_3087_);
if (v_isSharedCheck_3129_ == 0)
{
v___x_3099_ = v_s_3087_;
v_isShared_3100_ = v_isSharedCheck_3129_;
goto v_resetjp_3098_;
}
else
{
lean_inc(v_powIdentityInst_x3f_3097_);
lean_inc(v_fieldInst_x3f_3096_);
lean_inc(v_noZeroDivInst_x3f_3095_);
lean_inc(v_commRingInst_3094_);
lean_inc(v_commSemiringInst_3093_);
lean_inc(v_semiringId_x3f_3092_);
lean_inc(v_zpowFn_x3f_3091_);
lean_inc(v_divFn_x3f_3090_);
lean_inc(v_invFn_x3f_3089_);
lean_inc(v_toRing_3088_);
lean_dec(v_s_3087_);
v___x_3099_ = lean_box(0);
v_isShared_3100_ = v_isSharedCheck_3129_;
goto v_resetjp_3098_;
}
v_resetjp_3098_:
{
lean_object* v_id_3101_; lean_object* v_type_3102_; lean_object* v_u_3103_; lean_object* v_ringInst_3104_; lean_object* v_semiringInst_3105_; lean_object* v_charInst_x3f_3106_; uint8_t v_symbolicChar_3107_; lean_object* v_addFn_x3f_3108_; lean_object* v_mulFn_x3f_3109_; lean_object* v_subFn_x3f_3110_; lean_object* v_negFn_x3f_3111_; lean_object* v_powFn_x3f_3112_; lean_object* v_intCastFn_x3f_3113_; lean_object* v_natCastFn_x3f_3114_; lean_object* v_natSMulFn_x3f_3115_; lean_object* v_intSMulFn_x3f_3116_; lean_object* v___x_3118_; uint8_t v_isShared_3119_; uint8_t v_isSharedCheck_3127_; 
v_id_3101_ = lean_ctor_get(v_toRing_3088_, 0);
v_type_3102_ = lean_ctor_get(v_toRing_3088_, 1);
v_u_3103_ = lean_ctor_get(v_toRing_3088_, 2);
v_ringInst_3104_ = lean_ctor_get(v_toRing_3088_, 3);
v_semiringInst_3105_ = lean_ctor_get(v_toRing_3088_, 4);
v_charInst_x3f_3106_ = lean_ctor_get(v_toRing_3088_, 5);
v_symbolicChar_3107_ = lean_ctor_get_uint8(v_toRing_3088_, sizeof(void*)*16);
v_addFn_x3f_3108_ = lean_ctor_get(v_toRing_3088_, 6);
v_mulFn_x3f_3109_ = lean_ctor_get(v_toRing_3088_, 7);
v_subFn_x3f_3110_ = lean_ctor_get(v_toRing_3088_, 8);
v_negFn_x3f_3111_ = lean_ctor_get(v_toRing_3088_, 9);
v_powFn_x3f_3112_ = lean_ctor_get(v_toRing_3088_, 10);
v_intCastFn_x3f_3113_ = lean_ctor_get(v_toRing_3088_, 11);
v_natCastFn_x3f_3114_ = lean_ctor_get(v_toRing_3088_, 12);
v_natSMulFn_x3f_3115_ = lean_ctor_get(v_toRing_3088_, 13);
v_intSMulFn_x3f_3116_ = lean_ctor_get(v_toRing_3088_, 14);
v_isSharedCheck_3127_ = !lean_is_exclusive(v_toRing_3088_);
if (v_isSharedCheck_3127_ == 0)
{
lean_object* v_unused_3128_; 
v_unused_3128_ = lean_ctor_get(v_toRing_3088_, 15);
lean_dec(v_unused_3128_);
v___x_3118_ = v_toRing_3088_;
v_isShared_3119_ = v_isSharedCheck_3127_;
goto v_resetjp_3117_;
}
else
{
lean_inc(v_intSMulFn_x3f_3116_);
lean_inc(v_natSMulFn_x3f_3115_);
lean_inc(v_natCastFn_x3f_3114_);
lean_inc(v_intCastFn_x3f_3113_);
lean_inc(v_powFn_x3f_3112_);
lean_inc(v_negFn_x3f_3111_);
lean_inc(v_subFn_x3f_3110_);
lean_inc(v_mulFn_x3f_3109_);
lean_inc(v_addFn_x3f_3108_);
lean_inc(v_charInst_x3f_3106_);
lean_inc(v_semiringInst_3105_);
lean_inc(v_ringInst_3104_);
lean_inc(v_u_3103_);
lean_inc(v_type_3102_);
lean_inc(v_id_3101_);
lean_dec(v_toRing_3088_);
v___x_3118_ = lean_box(0);
v_isShared_3119_ = v_isSharedCheck_3127_;
goto v_resetjp_3117_;
}
v_resetjp_3117_:
{
lean_object* v___x_3120_; lean_object* v___x_3122_; 
v___x_3120_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3120_, 0, v_a_3086_);
if (v_isShared_3119_ == 0)
{
lean_ctor_set(v___x_3118_, 15, v___x_3120_);
v___x_3122_ = v___x_3118_;
goto v_reusejp_3121_;
}
else
{
lean_object* v_reuseFailAlloc_3126_; 
v_reuseFailAlloc_3126_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_3126_, 0, v_id_3101_);
lean_ctor_set(v_reuseFailAlloc_3126_, 1, v_type_3102_);
lean_ctor_set(v_reuseFailAlloc_3126_, 2, v_u_3103_);
lean_ctor_set(v_reuseFailAlloc_3126_, 3, v_ringInst_3104_);
lean_ctor_set(v_reuseFailAlloc_3126_, 4, v_semiringInst_3105_);
lean_ctor_set(v_reuseFailAlloc_3126_, 5, v_charInst_x3f_3106_);
lean_ctor_set(v_reuseFailAlloc_3126_, 6, v_addFn_x3f_3108_);
lean_ctor_set(v_reuseFailAlloc_3126_, 7, v_mulFn_x3f_3109_);
lean_ctor_set(v_reuseFailAlloc_3126_, 8, v_subFn_x3f_3110_);
lean_ctor_set(v_reuseFailAlloc_3126_, 9, v_negFn_x3f_3111_);
lean_ctor_set(v_reuseFailAlloc_3126_, 10, v_powFn_x3f_3112_);
lean_ctor_set(v_reuseFailAlloc_3126_, 11, v_intCastFn_x3f_3113_);
lean_ctor_set(v_reuseFailAlloc_3126_, 12, v_natCastFn_x3f_3114_);
lean_ctor_set(v_reuseFailAlloc_3126_, 13, v_natSMulFn_x3f_3115_);
lean_ctor_set(v_reuseFailAlloc_3126_, 14, v_intSMulFn_x3f_3116_);
lean_ctor_set(v_reuseFailAlloc_3126_, 15, v___x_3120_);
lean_ctor_set_uint8(v_reuseFailAlloc_3126_, sizeof(void*)*16, v_symbolicChar_3107_);
v___x_3122_ = v_reuseFailAlloc_3126_;
goto v_reusejp_3121_;
}
v_reusejp_3121_:
{
lean_object* v___x_3124_; 
if (v_isShared_3100_ == 0)
{
lean_ctor_set(v___x_3099_, 0, v___x_3122_);
v___x_3124_ = v___x_3099_;
goto v_reusejp_3123_;
}
else
{
lean_object* v_reuseFailAlloc_3125_; 
v_reuseFailAlloc_3125_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3125_, 0, v___x_3122_);
lean_ctor_set(v_reuseFailAlloc_3125_, 1, v_invFn_x3f_3089_);
lean_ctor_set(v_reuseFailAlloc_3125_, 2, v_divFn_x3f_3090_);
lean_ctor_set(v_reuseFailAlloc_3125_, 3, v_zpowFn_x3f_3091_);
lean_ctor_set(v_reuseFailAlloc_3125_, 4, v_semiringId_x3f_3092_);
lean_ctor_set(v_reuseFailAlloc_3125_, 5, v_commSemiringInst_3093_);
lean_ctor_set(v_reuseFailAlloc_3125_, 6, v_commRingInst_3094_);
lean_ctor_set(v_reuseFailAlloc_3125_, 7, v_noZeroDivInst_x3f_3095_);
lean_ctor_set(v_reuseFailAlloc_3125_, 8, v_fieldInst_x3f_3096_);
lean_ctor_set(v_reuseFailAlloc_3125_, 9, v_powIdentityInst_x3f_3097_);
v___x_3124_ = v_reuseFailAlloc_3125_;
goto v_reusejp_3123_;
}
v_reusejp_3123_:
{
return v___x_3124_;
}
}
}
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_3130_, lean_object* v_k_3131_, uint8_t v_miss_3132_, size_t v_i_3133_){
_start:
{
size_t v___x_3134_; uint8_t v___x_3135_; 
v___x_3134_ = lean_array_size(v_keys_3130_);
v___x_3135_ = lean_usize_dec_lt(v_i_3133_, v___x_3134_);
if (v___x_3135_ == 0)
{
return v_miss_3132_;
}
else
{
lean_object* v_key_3136_; size_t v___x_3137_; size_t v___x_3138_; uint8_t v___x_3139_; 
v_key_3136_ = lean_array_uget_borrowed(v_keys_3130_, v_i_3133_);
v___x_3137_ = lean_ptr_addr(v_k_3131_);
v___x_3138_ = lean_ptr_addr(v_key_3136_);
v___x_3139_ = lean_usize_dec_eq(v___x_3137_, v___x_3138_);
if (v___x_3139_ == 0)
{
size_t v___x_3140_; size_t v___x_3141_; 
v___x_3140_ = ((size_t)1ULL);
v___x_3141_ = lean_usize_add(v_i_3133_, v___x_3140_);
v_i_3133_ = v___x_3141_;
goto _start;
}
else
{
return v___x_3139_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_3143_, lean_object* v_k_3144_, lean_object* v_miss_3145_, lean_object* v_i_3146_){
_start:
{
uint8_t v_miss_boxed_3147_; size_t v_i_boxed_3148_; uint8_t v_res_3149_; lean_object* v_r_3150_; 
v_miss_boxed_3147_ = lean_unbox(v_miss_3145_);
v_i_boxed_3148_ = lean_unbox_usize(v_i_3146_);
lean_dec(v_i_3146_);
v_res_3149_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___redArg(v_keys_3143_, v_k_3144_, v_miss_boxed_3147_, v_i_boxed_3148_);
lean_dec_ref(v_k_3144_);
lean_dec_ref(v_keys_3143_);
v_r_3150_ = lean_box(v_res_3149_);
return v_r_3150_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___redArg(lean_object* v_x_3151_, size_t v_x_3152_, lean_object* v_x_3153_){
_start:
{
if (lean_ptr_tag(v_x_3151_) == 0)
{
lean_object* v_es_3154_; lean_object* v___x_3155_; size_t v___x_3156_; size_t v___x_3157_; lean_object* v_j_3158_; lean_object* v___x_3159_; 
v_es_3154_ = lean_ctor_get(v_x_3151_, 0);
v___x_3155_ = lean_box(2);
v___x_3156_ = ((size_t)31ULL);
v___x_3157_ = lean_usize_land(v_x_3152_, v___x_3156_);
v_j_3158_ = lean_usize_to_nat(v___x_3157_);
v___x_3159_ = lean_array_get_borrowed(v___x_3155_, v_es_3154_, v_j_3158_);
lean_dec(v_j_3158_);
switch(lean_obj_tag(v___x_3159_))
{
case 0:
{
lean_object* v_key_3160_; size_t v___x_3161_; size_t v___x_3162_; uint8_t v___x_3163_; 
v_key_3160_ = lean_ctor_get(v___x_3159_, 0);
v___x_3161_ = lean_ptr_addr(v_x_3153_);
v___x_3162_ = lean_ptr_addr(v_key_3160_);
v___x_3163_ = lean_usize_dec_eq(v___x_3161_, v___x_3162_);
return v___x_3163_;
}
case 1:
{
lean_object* v_node_3164_; size_t v___x_3165_; size_t v___x_3166_; 
v_node_3164_ = lean_ctor_get(v___x_3159_, 0);
v___x_3165_ = ((size_t)5ULL);
v___x_3166_ = lean_usize_shift_right(v_x_3152_, v___x_3165_);
v_x_3151_ = v_node_3164_;
v_x_3152_ = v___x_3166_;
goto _start;
}
case 2:
{
uint8_t v___x_3168_; 
v___x_3168_ = 0;
return v___x_3168_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_3169_; uint8_t v___x_3170_; size_t v_i_3171_; uint8_t v___x_3172_; 
v_ks_3169_ = lean_ctor_get(v_x_3151_, 0);
v___x_3170_ = 0;
v_i_3171_ = ((size_t)0ULL);
v___x_3172_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___redArg(v_ks_3169_, v_x_3153_, v___x_3170_, v_i_3171_);
return v___x_3172_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___redArg___boxed(lean_object* v_x_3173_, lean_object* v_x_3174_, lean_object* v_x_3175_){
_start:
{
size_t v_x_8320__boxed_3176_; uint8_t v_res_3177_; lean_object* v_r_3178_; 
v_x_8320__boxed_3176_ = lean_unbox_usize(v_x_3174_);
lean_dec(v_x_3174_);
v_res_3177_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___redArg(v_x_3173_, v_x_8320__boxed_3176_, v_x_3175_);
lean_dec_ref(v_x_3175_);
lean_dec_ref(v_x_3173_);
v_r_3178_ = lean_box(v_res_3177_);
return v_r_3178_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___redArg(lean_object* v_x_3179_, lean_object* v_x_3180_){
_start:
{
size_t v___x_3181_; size_t v___x_3182_; size_t v___x_3183_; uint64_t v___x_3184_; size_t v___x_3185_; uint8_t v___x_3186_; 
v___x_3181_ = lean_ptr_addr(v_x_3180_);
v___x_3182_ = ((size_t)3ULL);
v___x_3183_ = lean_usize_shift_right(v___x_3181_, v___x_3182_);
v___x_3184_ = lean_usize_to_uint64(v___x_3183_);
v___x_3185_ = lean_uint64_to_usize(v___x_3184_);
v___x_3186_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___redArg(v_x_3179_, v___x_3185_, v_x_3180_);
return v___x_3186_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___redArg___boxed(lean_object* v_x_3187_, lean_object* v_x_3188_){
_start:
{
uint8_t v_res_3189_; lean_object* v_r_3190_; 
v_res_3189_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___redArg(v_x_3187_, v_x_3188_);
lean_dec_ref(v_x_3188_);
lean_dec_ref(v_x_3187_);
v_r_3190_ = lean_box(v_res_3189_);
return v_r_3190_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getOne(lean_object* v_a_3191_, lean_object* v_a_3192_, lean_object* v_a_3193_, lean_object* v_a_3194_, lean_object* v_a_3195_, lean_object* v_a_3196_, lean_object* v_a_3197_, lean_object* v_a_3198_, lean_object* v_a_3199_, lean_object* v_a_3200_, lean_object* v_a_3201_){
_start:
{
lean_object* v_one_3204_; lean_object* v___y_3205_; lean_object* v___y_3206_; lean_object* v___y_3207_; lean_object* v___y_3208_; lean_object* v___y_3209_; lean_object* v___y_3210_; lean_object* v___y_3211_; lean_object* v___y_3212_; lean_object* v___y_3213_; lean_object* v___y_3214_; lean_object* v___y_3215_; lean_object* v___x_3255_; 
v___x_3255_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_3191_, v_a_3192_, v_a_3193_, v_a_3194_, v_a_3195_, v_a_3196_, v_a_3197_, v_a_3198_, v_a_3199_, v_a_3200_, v_a_3201_);
if (lean_ptr_tag(v___x_3255_) == 0)
{
lean_object* v_a_3256_; lean_object* v_toRing_3257_; lean_object* v_one_x3f_3258_; 
v_a_3256_ = lean_ctor_get(v___x_3255_, 0);
lean_inc(v_a_3256_);
lean_dec_ref_known(v___x_3255_, 1);
v_toRing_3257_ = lean_ctor_get(v_a_3256_, 0);
lean_inc_ref(v_toRing_3257_);
lean_dec(v_a_3256_);
v_one_x3f_3258_ = lean_ctor_get(v_toRing_3257_, 15);
if (lean_obj_tag(v_one_x3f_3258_) == 1)
{
lean_object* v_val_3259_; 
lean_inc_ref(v_one_x3f_3258_);
lean_dec_ref(v_toRing_3257_);
v_val_3259_ = lean_ctor_get(v_one_x3f_3258_, 0);
lean_inc(v_val_3259_);
lean_dec_ref_known(v_one_x3f_3258_, 1);
v_one_3204_ = v_val_3259_;
v___y_3205_ = v_a_3191_;
v___y_3206_ = v_a_3192_;
v___y_3207_ = v_a_3193_;
v___y_3208_ = v_a_3194_;
v___y_3209_ = v_a_3195_;
v___y_3210_ = v_a_3196_;
v___y_3211_ = v_a_3197_;
v___y_3212_ = v_a_3198_;
v___y_3213_ = v_a_3199_;
v___y_3214_ = v_a_3200_;
v___y_3215_ = v_a_3201_;
goto v___jp_3203_;
}
else
{
lean_object* v_type_3260_; lean_object* v_u_3261_; lean_object* v_semiringInst_3262_; lean_object* v___x_3263_; 
v_type_3260_ = lean_ctor_get(v_toRing_3257_, 1);
lean_inc_ref(v_type_3260_);
v_u_3261_ = lean_ctor_get(v_toRing_3257_, 2);
lean_inc(v_u_3261_);
v_semiringInst_3262_ = lean_ctor_get(v_toRing_3257_, 4);
lean_inc_ref(v_semiringInst_3262_);
lean_dec_ref(v_toRing_3257_);
v___x_3263_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM_0__Lean_Meta_Grind_Arith_CommRing_mkOne___redArg(v_u_3261_, v_type_3260_, v_semiringInst_3262_, v_a_3196_, v_a_3197_, v_a_3198_, v_a_3199_, v_a_3200_, v_a_3201_);
if (lean_ptr_tag(v___x_3263_) == 0)
{
lean_object* v_a_3264_; lean_object* v___f_3265_; lean_object* v___x_3266_; 
v_a_3264_ = lean_ctor_get(v___x_3263_, 0);
lean_inc_n(v_a_3264_, 2);
lean_dec_ref_known(v___x_3263_, 1);
v___f_3265_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_getOne___lam__0), 2, 1);
lean_closure_set(v___f_3265_, 0, v_a_3264_);
v___x_3266_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v___f_3265_, v_a_3191_, v_a_3197_);
if (lean_ptr_tag(v___x_3266_) == 0)
{
lean_dec_ref_known(v___x_3266_, 1);
v_one_3204_ = v_a_3264_;
v___y_3205_ = v_a_3191_;
v___y_3206_ = v_a_3192_;
v___y_3207_ = v_a_3193_;
v___y_3208_ = v_a_3194_;
v___y_3209_ = v_a_3195_;
v___y_3210_ = v_a_3196_;
v___y_3211_ = v_a_3197_;
v___y_3212_ = v_a_3198_;
v___y_3213_ = v_a_3199_;
v___y_3214_ = v_a_3200_;
v___y_3215_ = v_a_3201_;
goto v___jp_3203_;
}
else
{
lean_object* v_a_3267_; lean_object* v___x_3269_; uint8_t v_isShared_3270_; uint8_t v_isSharedCheck_3274_; 
lean_dec(v_a_3264_);
v_a_3267_ = lean_ctor_get(v___x_3266_, 0);
v_isSharedCheck_3274_ = !lean_is_exclusive(v___x_3266_);
if (v_isSharedCheck_3274_ == 0)
{
v___x_3269_ = v___x_3266_;
v_isShared_3270_ = v_isSharedCheck_3274_;
goto v_resetjp_3268_;
}
else
{
lean_inc(v_a_3267_);
lean_dec(v___x_3266_);
v___x_3269_ = lean_box(0);
v_isShared_3270_ = v_isSharedCheck_3274_;
goto v_resetjp_3268_;
}
v_resetjp_3268_:
{
lean_object* v___x_3272_; 
if (v_isShared_3270_ == 0)
{
v___x_3272_ = v___x_3269_;
goto v_reusejp_3271_;
}
else
{
lean_object* v_reuseFailAlloc_3273_; 
v_reuseFailAlloc_3273_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3273_, 0, v_a_3267_);
v___x_3272_ = v_reuseFailAlloc_3273_;
goto v_reusejp_3271_;
}
v_reusejp_3271_:
{
return v___x_3272_;
}
}
}
}
else
{
return v___x_3263_;
}
}
}
else
{
lean_object* v_a_3275_; lean_object* v___x_3277_; uint8_t v_isShared_3278_; uint8_t v_isSharedCheck_3282_; 
v_a_3275_ = lean_ctor_get(v___x_3255_, 0);
v_isSharedCheck_3282_ = !lean_is_exclusive(v___x_3255_);
if (v_isSharedCheck_3282_ == 0)
{
v___x_3277_ = v___x_3255_;
v_isShared_3278_ = v_isSharedCheck_3282_;
goto v_resetjp_3276_;
}
else
{
lean_inc(v_a_3275_);
lean_dec(v___x_3255_);
v___x_3277_ = lean_box(0);
v_isShared_3278_ = v_isSharedCheck_3282_;
goto v_resetjp_3276_;
}
v_resetjp_3276_:
{
lean_object* v___x_3280_; 
if (v_isShared_3278_ == 0)
{
v___x_3280_ = v___x_3277_;
goto v_reusejp_3279_;
}
else
{
lean_object* v_reuseFailAlloc_3281_; 
v_reuseFailAlloc_3281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3281_, 0, v_a_3275_);
v___x_3280_ = v_reuseFailAlloc_3281_;
goto v_reusejp_3279_;
}
v_reusejp_3279_:
{
return v___x_3280_;
}
}
}
v___jp_3203_:
{
lean_object* v___x_3216_; 
v___x_3216_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v___y_3205_, v___y_3206_, v___y_3214_);
if (lean_ptr_tag(v___x_3216_) == 0)
{
lean_object* v_a_3217_; lean_object* v___x_3219_; uint8_t v_isShared_3220_; uint8_t v_isSharedCheck_3246_; 
v_a_3217_ = lean_ctor_get(v___x_3216_, 0);
v_isSharedCheck_3246_ = !lean_is_exclusive(v___x_3216_);
if (v_isSharedCheck_3246_ == 0)
{
v___x_3219_ = v___x_3216_;
v_isShared_3220_ = v_isSharedCheck_3246_;
goto v_resetjp_3218_;
}
else
{
lean_inc(v_a_3217_);
lean_dec(v___x_3216_);
v___x_3219_ = lean_box(0);
v_isShared_3220_ = v_isSharedCheck_3246_;
goto v_resetjp_3218_;
}
v_resetjp_3218_:
{
lean_object* v_toRingState_3221_; lean_object* v_denote_3222_; uint8_t v___x_3223_; 
v_toRingState_3221_ = lean_ctor_get(v_a_3217_, 0);
lean_inc_ref(v_toRingState_3221_);
lean_dec(v_a_3217_);
v_denote_3222_ = lean_ctor_get(v_toRingState_3221_, 2);
lean_inc_ref(v_denote_3222_);
lean_dec_ref(v_toRingState_3221_);
v___x_3223_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___redArg(v_denote_3222_, v_one_3204_);
lean_dec_ref(v_denote_3222_);
if (v___x_3223_ == 0)
{
lean_object* v___x_3224_; lean_object* v___x_3225_; lean_object* v___x_3226_; 
lean_del_object(v___x_3219_);
v___x_3224_ = lean_unsigned_to_nat(0u);
v___x_3225_ = lean_box(0);
lean_inc_ref(v_one_3204_);
v___x_3226_ = lean_grind_internalize(v_one_3204_, v___x_3224_, v___x_3225_, v___y_3206_, v___y_3207_, v___y_3208_, v___y_3209_, v___y_3210_, v___y_3211_, v___y_3212_, v___y_3213_, v___y_3214_, v___y_3215_);
if (lean_ptr_tag(v___x_3226_) == 0)
{
lean_object* v___x_3228_; uint8_t v_isShared_3229_; uint8_t v_isSharedCheck_3233_; 
v_isSharedCheck_3233_ = !lean_is_exclusive(v___x_3226_);
if (v_isSharedCheck_3233_ == 0)
{
lean_object* v_unused_3234_; 
v_unused_3234_ = lean_ctor_get(v___x_3226_, 0);
lean_dec(v_unused_3234_);
v___x_3228_ = v___x_3226_;
v_isShared_3229_ = v_isSharedCheck_3233_;
goto v_resetjp_3227_;
}
else
{
lean_dec(v___x_3226_);
v___x_3228_ = lean_box(0);
v_isShared_3229_ = v_isSharedCheck_3233_;
goto v_resetjp_3227_;
}
v_resetjp_3227_:
{
lean_object* v___x_3231_; 
if (v_isShared_3229_ == 0)
{
lean_ctor_set(v___x_3228_, 0, v_one_3204_);
v___x_3231_ = v___x_3228_;
goto v_reusejp_3230_;
}
else
{
lean_object* v_reuseFailAlloc_3232_; 
v_reuseFailAlloc_3232_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3232_, 0, v_one_3204_);
v___x_3231_ = v_reuseFailAlloc_3232_;
goto v_reusejp_3230_;
}
v_reusejp_3230_:
{
return v___x_3231_;
}
}
}
else
{
lean_object* v_a_3235_; lean_object* v___x_3237_; uint8_t v_isShared_3238_; uint8_t v_isSharedCheck_3242_; 
lean_dec_ref(v_one_3204_);
v_a_3235_ = lean_ctor_get(v___x_3226_, 0);
v_isSharedCheck_3242_ = !lean_is_exclusive(v___x_3226_);
if (v_isSharedCheck_3242_ == 0)
{
v___x_3237_ = v___x_3226_;
v_isShared_3238_ = v_isSharedCheck_3242_;
goto v_resetjp_3236_;
}
else
{
lean_inc(v_a_3235_);
lean_dec(v___x_3226_);
v___x_3237_ = lean_box(0);
v_isShared_3238_ = v_isSharedCheck_3242_;
goto v_resetjp_3236_;
}
v_resetjp_3236_:
{
lean_object* v___x_3240_; 
if (v_isShared_3238_ == 0)
{
v___x_3240_ = v___x_3237_;
goto v_reusejp_3239_;
}
else
{
lean_object* v_reuseFailAlloc_3241_; 
v_reuseFailAlloc_3241_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3241_, 0, v_a_3235_);
v___x_3240_ = v_reuseFailAlloc_3241_;
goto v_reusejp_3239_;
}
v_reusejp_3239_:
{
return v___x_3240_;
}
}
}
}
else
{
lean_object* v___x_3244_; 
if (v_isShared_3220_ == 0)
{
lean_ctor_set(v___x_3219_, 0, v_one_3204_);
v___x_3244_ = v___x_3219_;
goto v_reusejp_3243_;
}
else
{
lean_object* v_reuseFailAlloc_3245_; 
v_reuseFailAlloc_3245_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3245_, 0, v_one_3204_);
v___x_3244_ = v_reuseFailAlloc_3245_;
goto v_reusejp_3243_;
}
v_reusejp_3243_:
{
return v___x_3244_;
}
}
}
}
else
{
lean_object* v_a_3247_; lean_object* v___x_3249_; uint8_t v_isShared_3250_; uint8_t v_isSharedCheck_3254_; 
lean_dec_ref(v_one_3204_);
v_a_3247_ = lean_ctor_get(v___x_3216_, 0);
v_isSharedCheck_3254_ = !lean_is_exclusive(v___x_3216_);
if (v_isSharedCheck_3254_ == 0)
{
v___x_3249_ = v___x_3216_;
v_isShared_3250_ = v_isSharedCheck_3254_;
goto v_resetjp_3248_;
}
else
{
lean_inc(v_a_3247_);
lean_dec(v___x_3216_);
v___x_3249_ = lean_box(0);
v_isShared_3250_ = v_isSharedCheck_3254_;
goto v_resetjp_3248_;
}
v_resetjp_3248_:
{
lean_object* v___x_3252_; 
if (v_isShared_3250_ == 0)
{
v___x_3252_ = v___x_3249_;
goto v_reusejp_3251_;
}
else
{
lean_object* v_reuseFailAlloc_3253_; 
v_reuseFailAlloc_3253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3253_, 0, v_a_3247_);
v___x_3252_ = v_reuseFailAlloc_3253_;
goto v_reusejp_3251_;
}
v_reusejp_3251_:
{
return v___x_3252_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getOne___boxed(lean_object* v_a_3283_, lean_object* v_a_3284_, lean_object* v_a_3285_, lean_object* v_a_3286_, lean_object* v_a_3287_, lean_object* v_a_3288_, lean_object* v_a_3289_, lean_object* v_a_3290_, lean_object* v_a_3291_, lean_object* v_a_3292_, lean_object* v_a_3293_, lean_object* v_a_3294_){
_start:
{
lean_object* v_res_3295_; 
v_res_3295_ = l_Lean_Meta_Grind_Arith_CommRing_getOne(v_a_3283_, v_a_3284_, v_a_3285_, v_a_3286_, v_a_3287_, v_a_3288_, v_a_3289_, v_a_3290_, v_a_3291_, v_a_3292_, v_a_3293_);
lean_dec(v_a_3293_);
lean_dec_ref(v_a_3292_);
lean_dec(v_a_3291_);
lean_dec_ref(v_a_3290_);
lean_dec(v_a_3289_);
lean_dec_ref(v_a_3288_);
lean_dec(v_a_3287_);
lean_dec_ref(v_a_3286_);
lean_dec(v_a_3285_);
lean_dec(v_a_3284_);
lean_dec_ref(v_a_3283_);
return v_res_3295_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0(lean_object* v_00_u03b2_3296_, lean_object* v_x_3297_, lean_object* v_x_3298_){
_start:
{
uint8_t v___x_3299_; 
v___x_3299_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___redArg(v_x_3297_, v_x_3298_);
return v___x_3299_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0___boxed(lean_object* v_00_u03b2_3300_, lean_object* v_x_3301_, lean_object* v_x_3302_){
_start:
{
uint8_t v_res_3303_; lean_object* v_r_3304_; 
v_res_3303_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0(v_00_u03b2_3300_, v_x_3301_, v_x_3302_);
lean_dec_ref(v_x_3302_);
lean_dec_ref(v_x_3301_);
v_r_3304_ = lean_box(v_res_3303_);
return v_r_3304_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0(lean_object* v_00_u03b2_3305_, lean_object* v_x_3306_, size_t v_x_3307_, lean_object* v_x_3308_){
_start:
{
uint8_t v___x_3309_; 
v___x_3309_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___redArg(v_x_3306_, v_x_3307_, v_x_3308_);
return v___x_3309_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3310_, lean_object* v_x_3311_, lean_object* v_x_3312_, lean_object* v_x_3313_){
_start:
{
size_t v_x_8541__boxed_3314_; uint8_t v_res_3315_; lean_object* v_r_3316_; 
v_x_8541__boxed_3314_ = lean_unbox_usize(v_x_3312_);
lean_dec(v_x_3312_);
v_res_3315_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0(v_00_u03b2_3310_, v_x_3311_, v_x_8541__boxed_3314_, v_x_3313_);
lean_dec_ref(v_x_3313_);
lean_dec_ref(v_x_3311_);
v_r_3316_ = lean_box(v_res_3315_);
return v_r_3316_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3317_, lean_object* v_keys_3318_, lean_object* v_vals_3319_, lean_object* v_heq_3320_, lean_object* v_k_3321_, uint8_t v_miss_3322_, size_t v_i_3323_){
_start:
{
uint8_t v___x_3324_; 
v___x_3324_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___redArg(v_keys_3318_, v_k_3321_, v_miss_3322_, v_i_3323_);
return v___x_3324_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_3325_, lean_object* v_keys_3326_, lean_object* v_vals_3327_, lean_object* v_heq_3328_, lean_object* v_k_3329_, lean_object* v_miss_3330_, lean_object* v_i_3331_){
_start:
{
uint8_t v_miss_boxed_3332_; size_t v_i_boxed_3333_; uint8_t v_res_3334_; lean_object* v_r_3335_; 
v_miss_boxed_3332_ = lean_unbox(v_miss_3330_);
v_i_boxed_3333_ = lean_unbox_usize(v_i_3331_);
lean_dec(v_i_3331_);
v_res_3334_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_CommRing_getOne_spec__0_spec__0_spec__1(v_00_u03b2_3325_, v_keys_3326_, v_vals_3327_, v_heq_3328_, v_k_3329_, v_miss_boxed_3332_, v_i_boxed_3333_);
lean_dec_ref(v_k_3329_);
lean_dec_ref(v_vals_3327_);
lean_dec_ref(v_keys_3326_);
v_r_3335_ = lean_box(v_res_3334_);
return v_r_3335_;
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
